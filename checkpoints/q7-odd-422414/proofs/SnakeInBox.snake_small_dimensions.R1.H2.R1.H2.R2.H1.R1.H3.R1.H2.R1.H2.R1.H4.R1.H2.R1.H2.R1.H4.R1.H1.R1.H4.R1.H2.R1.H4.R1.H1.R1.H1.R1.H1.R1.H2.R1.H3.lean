import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s2481674 : Store4 := (node (node (node (node (node (node (lf 141838208024582) (lf 133056342933606) (lf 141838208024582) (lf 141838208024582)) (lf 11611234445) (lf 132505178595473) (lf 136905641320629)) (node (lf 927837190347636870) (lf 12685058227) (lf 66526963769417) (lf 3260709)) (node (lf 84628054252200188107210760) (lf 12550758555) (lf 53332555800609) (lf 3252619)) (node (lf 106113677861009) (lf 5436416071) (lf 15772442795) (lf 113261375242286))) (node (node (lf 7305658333200028598407) (lf 96768768688294) (lf 120410953392339) (lf 136905641238713)) (node (lf 7674638256168252833928) (lf 101717107859607) (lf 136904298930377) (lf 3440955)) (node (lf 7969822190145161576596) (lf 103916399665309) (lf 194620672491619) (lf 83572547584016)) (node (lf 10847144907794660253702) (lf 12175328513094859710474) (lf 1135037413930401964) (lf 105565599039546))) (node (node (lf 5033517067) (lf 106114751783057) (lf 5973385237) (lf 1794235)) (node (lf 1220629) (lf 66524816023577) (lf 121510733373595) (lf 3342667)) (node (lf 981886983818403986) (lf 1441187618913386528) (lf 1044962122311188646) (lf 126454038577176)) (node (lf 12416524455) (lf 14832738507) (lf 7584194609) (lf 133053792796736))) (node (node (lf 112710479093899) (lf 11289920813158069854226) (lf 1540279456911376406) (lf 3293443)) (node (lf 100615582834835) (lf 136902151184537) (lf 123709890977949) (lf 3539297)) (node (lf 18143888220177) (lf 14228750536) (lf 1117020816129196200) (lf 136349911810076)) (node (lf 129204361732267) (lf 114363102478478) (lf 1666395641519816786) (lf 136353804124246)))) (node (node (node (node (lf 9799024774) (lf 133056611369066) (lf 9799024774) (lf 9799024774)) (lf 15906250925) (lf 132506252353737) (lf 139104664330421)) (node (lf 97317584773263) (lf 12416622741) (lf 123709622509781) (lf 3244331)) (node (lf 101715631349911) (lf 35738222026781) (lf 1585320401323032608) (lf 3449251)) (node (lf 864779649611399312) (lf 14564270279) (lf 1941613) (lf 131953073193006))) (node (node (lf 92919001391241) (lf 1450033) (lf 133604958691475) (lf 136905574121656)) (node (lf 3422773267) (lf 101167352135830) (lf 9150593986187843240136) (lf 3375425)) (node (lf 1269787) (lf 139101174472885) (lf 16242262243) (lf 123154966773776)) (node (lf 100616656707719) (lf 120410282221707) (lf 925775) (lf 123157785346106))) (node (node (lf 13624254603) (lf 132504104607917) (lf 14295916693) (lf 1711436585663037500)) (node (lf 99516339626131) (lf 136901614297269) (lf 1810525) (lf 3490135)) (node (lf 51129505521691) (lf 106115557105825) (lf 1908841) (lf 136349643374616)) (node (lf 11879653513) (lf 15906513101) (lf 132507057856721) (lf 123159127523406))) (node (node (lf 918828891648401546) (lf 102816485367955) (lf 119311441649815) (lf 3514795)) (node (lf 118209782161559) (lf 9150418326558640242840) (lf 123709890928797) (lf 3211625)) (node (lf 53328528777233) (lf 118211393167559) (lf 7315742763) (lf 1523770)) (node (lf 129204361715851) (lf 53331750412305) (lf 16443662563) (lf 128657491050586)))) (node (node (node (node (lf 10134560903) (lf 136355548954736) (lf 10134560903) (lf 10134560903)) (lf 8707709976289488486540) (lf 8855446076609906966728) (lf 1135041812513849524)) (node (lf 114910844559501) (lf 16443154581) (lf 136904298930391) (lf 3277107)) (node (lf 119309428007063) (lf 68723570860061) (lf 123709622460577) (lf 3219847)) (node (lf 368681) (lf 15638077641) (lf 132507057873101) (lf 113261912113206))) (node (node (lf 756688309946753158) (lf 35737416572945) (lf 1089990970954121427) (lf 2072811)) (node (lf 14161191059) (lf 1515577) (lf 1794139) (lf 3522881)) (node (lf 50031738707987) (lf 139100905971869) (lf 7047274567) (lf 1245208)) (node (lf 127005338427527) (lf 981897982156300426) (lf 876591) (lf 133053390143546))) (node (node (lf 11476885643) (lf 132503030800529) (lf 16443482325) (lf 16980549853)) (node (lf 117110136316053) (lf 101717107875993) (lf 68725718605901) (lf 3440987)) (node (lf 121508719730837) (lf 106115489988768) (lf 132506789404841) (lf 102265050841116)) (node (lf 15637749897) (lf 15906480269) (lf 132506990739664) (lf 133054732320846))) (node (node (lf 113809185431691) (lf 837769598330101906) (lf 118761685926038) (lf 3375385)) (node (lf 963853893275631750) (lf 1414163272303001626) (lf 139103053717661) (lf 3211631)) (node (lf 53330676293657) (lf 118210990497927) (lf 7181459499) (lf 1785946)) (node (lf 1053944578930204810) (lf 123709085573325) (lf 133605898215603) (lf 126458870415456)))) (node (node (node (lf 13355835527) (lf 97318524510375) (lf 1728595) (lf 1693419988130267192)) (node (lf 6493974569610265067656) (lf 1396146674501828630) (lf 136903762043033) (lf 3506487)) (node (lf 101715631349897) (lf 106115557187765) (lf 123709555343520) (lf 3441021)) (node (lf 1482925) (lf 15638012041) (lf 139104396091565) (lf 126456051843126))) (node (node (lf 2885787659) (lf 132503030849709) (lf 1089990970954113170) (lf 1990875)) (node (lf 12013756563) (lf 66524279136281) (lf 1558295504352788506) (lf 3293509)) (node (lf 102814874558603) (lf 9298023808193998979228) (lf 128108608643239) (lf 113259898847256)) (node (lf 1035927981128999046) (lf 5167996941) (lf 13503521123394619293742) (lf 119859653066816))) (node (node (lf 42333143965709) (lf 8855301943827363070096) (lf 1761367) (lf 16980353213)) (node (lf 1237015) (lf 136902151184565) (lf 68725987057693) (lf 3408225)) (node (lf 8117414157133615939724) (lf 178126521466952) (lf 136905372803241) (lf 123155772080156)) (node (lf 58827831861259) (lf 114912858300559) (lf 132506722107568) (lf 123159664394326))) (node (node (lf 113811198697611) (lf 1482805) (lf 1777753) (lf 3522845)) (node (lf 1253401) (lf 12685107379) (lf 9298167940976811344028) (lf 3424627)) (node (lf 123705863938201) (lf 127008023044231) (lf 15906726091) (lf 1966192)) (node (lf 3288702989) (lf 132505178595529) (lf 68727597867061) (lf 136354475212896))))) (node (node (node (node (node (lf 1138823) (lf 136354877866086) (lf 1138823) (lf 1138823)) (lf 15906218155) (lf 132506252353741) (lf 139104933028053)) (node (lf 1187857) (lf 12148170901) (lf 53332287234073) (lf 3309861)) (node (lf 84122774184073) (lf 846779546229620890) (lf 1585320401323098192) (lf 3375481)) (node (lf 123705863905425) (lf 4899528713) (lf 129207851638955) (lf 123156980039726))) (node (node (lf 84122371432583) (lf 96768768688270) (lf 133605092925651) (lf 136905641107641)) (node (lf 1204243) (lf 100617327796375) (lf 123709622395033) (lf 3506491)) (node (lf 7969822186296669536392) (lf 103916399599773) (lf 133606435250403) (lf 85771570872336)) (node (lf 100617059377319) (lf 120410416455883) (lf 1135039063399170220) (lf 113262180548666))) (node (node (lf 9597722763) (lf 132504104607919) (lf 14564368595) (lf 1135040162709586106)) (node (lf 10182981059645284720658) (lf 66524279021593) (lf 14698569931) (lf 3359063)) (node (lf 981886983818403978) (lf 1441187618644951072) (lf 1044962122311188646) (lf 128653061865496)) (node (lf 11342766217) (lf 15906480331) (lf 7584161873) (lf 136352327729216))) (node (node (lf 95118293082253) (lf 102816619602099) (lf 1540278906820018198) (lf 3326211)) (node (lf 118207768879251) (lf 136901614182553) (lf 121510733455517) (lf 3195235)) (node (lf 35736342732825) (lf 1630279) (lf 1117024664621220008) (lf 138548935098396)) (node (lf 102815948431499) (lf 114363102445710) (lf 1666395641519816754) (lf 138552827412566)))) (node (node (node (node (lf 2617434119) (lf 136355146301546) (lf 2617434119) (lf 2617434119)) (lf 12684992653) (lf 123709085524113) (lf 1135043461982863572)) (node (lf 114909770817679) (lf 16443187381) (lf 136903762043093) (lf 3309867)) (node (lf 119307817394327) (lf 68723839311931) (lf 1585320401054597152) (lf 3506553)) (node (lf 1008894837687255184) (lf 15638012103) (lf 68727060930667) (lf 138550143057966))) (node (node (lf 110511187435657) (lf 35737416622097) (lf 133605361377491) (lf 136905573990584)) (node (lf 10134659219) (lf 828762948696850582) (lf 8265118743802991411352) (lf 3408193)) (node (lf 32437539397651) (lf 106115557073053) (lf 1892455) (lf 126453501706256)) (node (lf 127005875314855) (lf 129207314800843) (lf 925743) (lf 126456320278586))) (node (node (lf 10403045515) (lf 132503030833297) (lf 14832836821) (lf 1711436585662906428)) (node (lf 117108525670547) (lf 106115288719529) (lf 68725987057755) (lf 3539287)) (node (lf 85837127663781805736280084) (lf 106115288670369) (lf 13282160193960348811304) (lf 138548666662936)) (node (lf 15637815465) (lf 14027432077) (lf 132507057856689) (lf 126457662455886))) (node (node (lf 918828892453707914) (lf 102816619585683) (lf 118211661586583) (lf 3547567)) (node (lf 118209782145171) (lf 9150449853405299277976) (lf 139103322218701) (lf 3342697)) (node (lf 53330676293661) (lf 127007486189767) (lf 59930565173323) (lf 1572928)) (node (lf 837765199746654346) (lf 53331750395921) (lf 16443662515) (lf 131956025983066)))) (node (node (node (node (lf 11208302727) (lf 138554572243056) (lf 11208302727) (lf 11208302727)) (lf 1433647) (lf 8265082710607389065360) (lf 1135043461982617780)) (node (lf 114909770817673) (lf 9002857885867424759956) (lf 123709622509721) (lf 3359031)) (node (lf 119307817394325) (lf 68723839311925) (lf 123709823844560) (lf 3375485)) (node (lf 160532187676712) (lf 14027399305) (lf 132507057873069) (lf 117659958689846))) (node (node (lf 900812294115631238) (lf 62126769446929) (lf 981902380739747986) (lf 2072795)) (node (lf 10403111059) (lf 35737953558569) (lf 1558296054712647754) (lf 3547567)) (node (lf 50031738707979) (lf 139100905906333) (lf 6913024071) (lf 100065759117336)) (node (lf 127005875298439) (lf 1053962173263995018) (lf 843855) (lf 136351925076026))) (node (node (lf 13624369291) (lf 132504104607889) (lf 14832803989) (lf 16980549821)) (node (lf 117110136348821) (lf 136901614297257) (lf 68725718605853) (lf 3490139)) (node (lf 6936696433977169445004) (lf 106115221553312) (lf 136904835915977) (lf 105563585773596)) (node (lf 8560118009301034123400) (lf 8707854109071898132620) (lf 132506990739632) (lf 136353267253326))) (node (node (lf 96216999387271) (lf 1089971177462849682) (lf 972895731106496662) (lf 3424537)) (node (lf 963870386017198226) (lf 1414163272302936090) (lf 139103053652125) (lf 3285391)) (node (lf 53330676293649) (lf 127008023109831) (lf 15906726115) (lf 1835104)) (node (lf 3288703019) (lf 132505178595533) (lf 1099011914909499570) (lf 128657893703776)))) (node (node (node (lf 11208417415) (lf 97318524510351) (lf 63228026200147) (lf 1693419988130136120)) (node (lf 7674566190327676371080) (lf 1396146674501730326) (lf 136904298930389) (lf 3522871)) (node (lf 119309428072601) (lf 106115557187757) (lf 1013430876934635680) (lf 3506557)) (node (lf 12081004712) (lf 8560262142083443769480) (lf 132507057627309) (lf 128655075131446))) (node (node (lf 5033271307) (lf 106114751783081) (lf 1744981) (lf 1990843)) (node (lf 14161240211) (lf 35737953542169) (lf 121510733439179) (lf 3342661)) (node (lf 120407060603019) (lf 1581121) (lf 128108608413863) (lf 117657945423896)) (node (lf 3825606697) (lf 7315529805) (lf 1974385) (lf 123158187999296))) (node (node (lf 86321394720907) (lf 1466419) (lf 48934106587159) (lf 139104664527069)) (node (lf 47830433718279) (lf 136901614280857) (lf 123709890978005) (lf 3440993)) (node (lf 8117414155484147122316) (lf 1679561) (lf 132506789159081) (lf 126454307012636)) (node (lf 10994736874783114616842) (lf 114912858267791) (lf 1085497268139327664) (lf 126458199326806))) (node (node (lf 113811198697607) (lf 3825639475) (lf 66526963769431) (lf 3178789)) (node (lf 48932092846101) (lf 12685107371) (lf 9298167940976811278492) (lf 3506547)) (node (lf 106113677893777) (lf 963883583378350214) (lf 15906726059) (lf 1982578)) (node (lf 7315267629) (lf 114912858284177) (lf 13724918087124272185396) (lf 138553498501216))))) (node (node (node (node (node (lf 1204359) (lf 138553901154406) (lf 1204359) (lf 1204359)) (lf 12685025453) (lf 123709085556881) (lf 139104933028021)) (node (lf 114908697059469) (lf 16443154611) (lf 66526963769369) (lf 3326245)) (node (lf 101715094462613) (lf 1548349) (lf 12986944727638820388896) (lf 3408249)) (node (lf 123708011454617) (lf 7047094345) (lf 15772246187) (lf 126455514972206))) (node (node (lf 92919001325703) (lf 96768768655502) (lf 118211795902611) (lf 136904835801273)) (node (lf 5570207763) (lf 828762948696850582) (lf 136904298930329) (lf 3522875)) (node (lf 7969822190145161576584) (lf 139100906021021) (lf 15705358563) (lf 1179664)) (node (lf 96218610196615) (lf 129206509478091) (lf 925803) (lf 117660227125306))) (node (node (lf 10403029131) (lf 132503030849681) (lf 14832804051) (lf 2072701)) (node (lf 86321931657363) (lf 106115288719541) (lf 14698569883) (lf 3408215)) (node (lf 981886983751221386) (lf 106115557171377) (lf 127558852591782) (lf 131951596797976)) (node (lf 15637749927) (lf 13758980237) (lf 7584161841) (lf 138551351017536))) (node (node (lf 112710479126669) (lf 100617462112403) (lf 119311441748167) (lf 3350935)) (node (lf 100615582834823) (lf 7084382990303170461848) (lf 121510733389981) (lf 3260771)) (node (lf 53328528777241) (lf 56630687948871) (lf 1925227) (lf 1425454)) (node (lf 102816082649227) (lf 113813011087502) (lf 1666395641519685682) (lf 123159932829786)))) (node (node (node (node (lf 4764917767) (lf 138554169589866) (lf 4764917767) (lf 4764917767)) (lf 15906349229) (lf 132505178546321) (lf 1135043461982863540)) (node (lf 114910844559503) (lf 12685058197) (lf 119311441764505) (lf 3326251)) (node (lf 101715094462601) (lf 68723570860085) (lf 123709890961617) (lf 3539321)) (node (lf 1008911880453062800) (lf 13490512009) (lf 13429734148749316948012) (lf 102266795671606))) (node (node (lf 110512261177481) (lf 62126769446959) (lf 120410953375891) (lf 136904768684216)) (node (lf 10403094675) (lf 101167352037526) (lf 9150562459341049888920) (lf 3440961)) (node (lf 32437539397643) (lf 139101174472877) (lf 7047274595) (lf 138548129792016)) (node (lf 100617059360903) (lf 120410416439435) (lf 876647) (lf 128655343566906))) (node (node (lf 11476787339) (lf 106114751733905) (lf 16443449557) (lf 1711436585126035516)) (node (lf 99516339658901) (lf 106115288719513) (lf 53332555816989) (lf 3359067)) (node (lf 85837127663781805736280076) (lf 106115490054320) (lf 136905372803303) (lf 1277980)) (node (lf 12416524425) (lf 15906611405) (lf 132507057660081) (lf 128656685744206))) (node (node (lf 918828892453732493) (lf 133603213631667) (lf 118761685926086) (lf 3383707)) (node (lf 118209782145159) (lf 1531963) (lf 123709890863261) (lf 3244397)) (node (lf 35736342700049) (lf 113812943986823) (lf 59930564976683) (lf 1687630)) (node (lf 1053944579064430763) (lf 53331750363153) (lf 134706483585203) (lf 136354072559706)))) (node (node (node (node (lf 10134610055) (lf 138554706460786) (lf 10134610055) (lf 10134610055)) (lf 26941189349415) (lf 8855378520966094717072) (lf 2039929)) (node (lf 114910844559497) (lf 1499191) (lf 136903762043081) (lf 3408183)) (node (lf 119307280490633) (lf 68723839311917) (lf 123709823844512) (lf 3391869)) (node (lf 1417385) (lf 15638143177) (lf 130307900154029) (lf 119858981978166))) (node (node (lf 900812294652502150) (lf 106114751783085) (lf 1089988771796639890) (lf 2072763)) (node (lf 12013723795) (lf 35737953558553) (lf 1558296054712647706) (lf 3178821)) (node (lf 102814874558611) (lf 9298023808194401697964) (lf 6913024039) (lf 102264782405656)) (node (lf 819750800968704134) (lf 1053962173398212746) (lf 843823) (lf 138550948364346))) (node (node (lf 13624500363) (lf 7084346957107568115856) (lf 16443416725) (lf 16980484317)) (node (lf 954862087250813074) (lf 136901614297241) (lf 68725987057749) (lf 3318163)) (node (lf 8117288054694580748428) (lf 869298094524989600) (lf 136904835915945) (lf 113260167282716)) (node (lf 1400875) (lf 1695823) (lf 1085497268139327664) (lf 138552290541646))) (node (node (lf 113809185431687) (lf 1089973376486105234) (lf 118761685827734) (lf 3391773)) (node (lf 963870386017198214) (lf 1414162721943142426) (lf 9298167940976811344076) (lf 3359091)) (node (lf 88521223381137) (lf 118211393151111) (lf 130307900334283) (lf 1884262)) (node (lf 3020251149) (lf 114912858316945) (lf 2007157) (lf 131956428636256)))) (node (node (node (lf 13355901063) (lf 97318524477583) (lf 63228026216531) (lf 1693419987324829752)) (node (lf 7674638256168252850316) (lf 101717107957927) (lf 123709622493337) (lf 3359035)) (node (lf 6789122479188201341064) (lf 106115557187741) (lf 1859683) (lf 3539325)) (node (lf 1368103) (lf 1663051) (lf 1135039063399415980) (lf 133053121708086))) (node (node (lf 2885902347) (lf 97318524493969) (lf 7852433491) (lf 1925339)) (node (lf 14161436819) (lf 66524816023605) (lf 14832853203) (lf 3342663)) (node (lf 120409073868947) (lf 1441187618913452080) (lf 127558852821190) (lf 119856968712216)) (node (lf 7046832169) (lf 7315628109) (lf 7584194665) (lf 126456722931776))) (node (node (lf 112709673787531) (lf 63225878470707) (lf 1540279456911474758) (lf 139104664395965)) (node (lf 47832447000599) (lf 106115288604825) (lf 123709890977997) (lf 3490145)) (node (lf 8117414157133615890572) (lf 1745097) (lf 1117024664621465768) (lf 128653330300956)) (node (lf 102816082665643) (lf 114363102478534) (lf 1990771) (lf 131955757547606))) (node (node (lf 783705509597364358) (lf 3825639445) (lf 53332287348761) (lf 3195173)) (node (lf 48932092911641) (lf 12685107355) (lf 9298154428528259072156) (lf 3539315)) (node (lf 123705863938193) (lf 1035941177416278150) (lf 130307900137643) (lf 2031736)) (node (lf 11879686315) (lf 132506252353743) (lf 139104933028083) (lf 128658296356966))))) (node (node (node (node (node (lf 1204363) (lf 131957099724906) (lf 1204363) (lf 1204363)) (lf 11879686285) (lf 132505178579089) (lf 136905641074869)) (node (lf 88520417992841) (lf 12685090997) (lf 66526426767385) (lf 3309863)) (node (lf 119307280507029) (lf 35738222026797) (lf 1585320401323098144) (lf 3424633)) (node (lf 123708011454609) (lf 14027399367) (lf 1062978719843958954) (lf 128654538260526))) (node (node (lf 110511187370119) (lf 96218677297294) (lf 120410819158163) (lf 136905574121688)) (node (lf 1812127763) (lf 101167352135846) (lf 136903761928345) (lf 3350935)) (node (lf 7969822190145161560200) (lf 106115557138589) (lf 16242229475) (lf 105562780467216)) (node (lf 127005338443943) (lf 113813212455051) (lf 925799) (lf 119859250413626))) (node (node (lf 11476770955) (lf 106114751766673) (lf 16443416787) (lf 1711436585663037532)) (node (lf 117108257235091) (lf 101717107974297) (lf 990912328639266970) (lf 3424599)) (node (lf 33537319477275) (lf 106115557171361) (lf 127008761233574) (lf 133051108442136)) (node (lf 12416589993) (lf 14832771277) (lf 7583965233) (lf 119860592590926))) (node (node (lf 918820095555379338) (lf 133602945179827) (lf 119311441748119) (lf 3449251)) (node (lf 118207768879239) (lf 9150449853405433594024) (lf 139103322218709) (lf 3309923)) (node (lf 35736342732817) (lf 12027736546106405347334) (lf 7315742795) (lf 1490998)) (node (lf 129205167055019) (lf 1712209) (lf 1666395090623021106) (lf 126458467762266)))) (node (node (node (node (lf 9597689991) (lf 133057014022256) (lf 9597689991) (lf 9597689991)) (lf 15906218125) (lf 132506252353681) (lf 1117027414004367540)) (node (lf 97316510998665) (lf 16443220149) (lf 123709622509769) (lf 3162419)) (node (lf 119307280507017) (lf 68723570860077) (lf 123709890896033) (lf 3187075)) (node (lf 1008911880453030032) (lf 14564335817) (lf 139104396091627) (lf 105565330604086))) (node (node (lf 110512261243017) (lf 35737416605713) (lf 133605092909203) (lf 2072819)) (node (lf 12013707411) (lf 100617260679318) (lf 9150593986187708924056) (lf 3506497)) (node (lf 50031738724379) (lf 139101174472861) (lf 57731273482279) (lf 85772107743256)) (node (lf 127005875364007) (lf 129206509461643) (lf 876623) (lf 131953878499386))) (node (node (lf 13624270987) (lf 132504104607913) (lf 14564368533) (lf 16980549869)) (node (lf 117108525703317) (lf 136902151184567) (lf 68725718605909) (lf 3391835)) (node (lf 121506572181645) (lf 106115490054304) (lf 132506789404873) (lf 100066027552796)) (node (lf 15637881001) (lf 14832738445) (lf 132506789224625) (lf 131955220676686))) (node (node (lf 96216999387275) (lf 133602945163411) (lf 972895731106496662) (lf 3277077)) (node (lf 819738705199775878) (lf 1414163272303001642) (lf 139103322218653) (lf 3309933)) (node (lf 53328528744465) (lf 127008023060679) (lf 7181459531) (lf 1753174)) (node (lf 1053937981860438154) (lf 62128917192721) (lf 16309313715) (lf 138553095848026)))) (node (node (node (node (lf 11208351879) (lf 138555109113976) (lf 11208351879) (lf 11208351879)) (lf 3154468903) (lf 8855446076609772716176) (lf 1693419988130267224)) (node (lf 114910844690577) (lf 1396146674501828646) (lf 119311441666201) (lf 3424567)) (node (lf 119309428007061) (lf 68723839311901) (lf 123709823778976) (lf 3416479)) (node (lf 1482921) (lf 14564270217) (lf 139104396091597) (lf 123157516910646))) (node (node (lf 1138699) (lf 97318524526737) (lf 1089990970819895442) (lf 1990891)) (node (lf 14161207443) (lf 66524816023607) (lf 1558296054712582170) (lf 3195205)) (node (lf 120407060603027) (lf 9298010295745849426076) (lf 128108608643271) (lf 105563317338136)) (node (lf 1035923583082487942) (lf 1679437) (lf 647215) (lf 113262583201856))) (node (node (lf 7453250302387237781643) (lf 8855234388183685070992) (lf 9003002018649834406036) (lf 16980484285)) (node (lf 954862087519248530) (lf 106115288703129) (lf 68725987057741) (lf 3375457)) (node (lf 8117414157133615939732) (lf 630857) (lf 136905372803273) (lf 119857237147676)) (node (lf 58827831894059) (lf 114912858300615) (lf 132506990543024) (lf 119861129461846))) (node (node (lf 113811198713999) (lf 1089973376620322962) (lf 118211594469526) (lf 3490077)) (node (lf 963870385950048390) (lf 103916399648939) (lf 8265136760400524181660) (lf 3391859)) (node (lf 106113677893785) (lf 127007486173319) (lf 130307900334251) (lf 1917034)) (node (lf 7315234859) (lf 123709085573321) (lf 68727597867123) (lf 133055940280416)))) (node (node (node (lf 13356032135) (lf 96218744414351) (lf 63228026183699) (lf 136905641238745)) (node (lf 7674638256168252850312) (lf 101717107957911) (lf 136903762026649) (lf 3391803)) (node (lf 7969714099905612644488) (lf 139101174472891) (lf 63229100089443) (lf 3383707)) (node (lf 56628540137479) (lf 58829979639883) (lf 1080994218401956012) (lf 136351656640566))) (node (node (lf 5033385995) (lf 132503030849705) (lf 6241853525) (lf 1925307)) (node (lf 7748434236364146507923) (lf 66524816023593) (lf 14832853195) (lf 3162443)) (node (lf 120409073868939) (lf 1441187618913452064) (lf 127558852821158) (lf 123155503644696)) (node (lf 11879653543) (lf 14027432139) (lf 7584194641) (lf 128655746220096))) (node (node (lf 95118293049483) (lf 11289668611578937106450) (lf 1540279456911474710) (lf 1139544861982818492)) (node (lf 47832446984199) (lf 136902151184553) (lf 139103322218715) (lf 3514795)) (node (lf 1318945) (lf 1745101) (lf 1080992019110232232) (lf 131951865233436)) (node (lf 96218878664843) (lf 936862535504150670) (lf 64329148424243) (lf 133055269191766))) (node (node (lf 927820697673220230) (lf 12416622771) (lf 66526426882073) (lf 3227941)) (node (lf 84628054252200188107210772) (lf 12550824107) (lf 1843297) (lf 3309941)) (node (lf 123708011454621) (lf 1035945575462789254) (lf 15772442827) (lf 2064508)) (node (lf 12684992683) (lf 123709085573265) (lf 136905641320661) (lf 131956831289446))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xf8240cc38f06c1 0x2240dc3e5070e 0x16ac3c2481d81ce 0x16d43c447858ffe) (w 0x1d023c2c7850b4e 0xfd41f0481f890a 0x1ac2411c0771043 0x20961a186b18cd6)) (q (w 0x209e3be84850e61 0x207e401881f0fe1 0x1ab4414c7090e0d 0xd0c416c6191057) (w 0x20c624b8360905f 0x1c1c419c7090db5 0x20de30d850b106b 0x1c0a41cc0150011))) (q (q (w 0x1c7c36b483b8e3e 0x1a7638f869c907b 0xfbc392483f8dae 0x20ec34948418ef2) (w 0x210e1c885629077 0xf8a422c1c50ac5 0xefc40c4847802a 0xd82425c3e31093)) (q (w 0xd82426c3f507f6 0x79c113484f874e 0x1d940f3876890a3 0x2156073847490a7) (w 0x1ffe2d285ad0ffd 0x1f9a425c84b07c9 0xf8a42bc7d706e6 0x1c3c347485987fe)))) (q (q (q (w 0x9860c982610cf6 0x158233dc2b7052d 0xf72347c38b0a76 0xc2c19e485b874e) (w 0x184e145861290bb 0x217e2ec83c90ba5 0x21861c3838f08e9 0xe1c1be83f306c1)) (q (w 0x219613f827090c7 0x1742433c69d0d51 0x110c42448698b1e 0x21ae0d7853e9093) (w 0x66a436c4990c59 0x1c5c36c486f85ae 0xff428c48718e2a 0x21d6336871290e7))) (q (q (w 0x1b7243bc2d10239 0x21e635786dd8dbe 0x93c1a9487b8a12 0x21fe204851890fb) (w 0x1aaa34bc6670d2d 0xd04440c7150e2e 0x4dc09d80089107 0x4d409c8008910b)) (q (w 0x222638f86cc910f 0x19a4351488b8dae 0x1a7e38b869e911b 0x1c4a446c88d0da5) (w 0x21ec1a0488f9112 0x19bc37986809123 0x1dca061c0c30326 0xfdc1b0466f8a12))))) (q (q (q (q (w 0x146427584e70d03 0xdcc1ee48938a2a 0x1a0626e8680912b 0xd8427583f10a2d) (w 0x225e44984a3093a 0x226627584e706c1 0x20c244dc2dd10dd 0x1c0a04831891a)) (q (w 0xfc41b041418286 0x227638f86928287 0x1aa244fc82b0c35 0x19a434c48a1913a) (w 0x1b0e38f86c28cd3 0x77c11148a38e06 0x229e11a8350914b 0x6bc15748a9865a))) (q (q (w 0x1e4c23d879e9157 0x1b0c36b48ad8f2e 0x1c5638b8714915f 0x1fe2458c4990c55) (w 0x22ce3cb87bb056e 0x1e2c45ac2350335 0x22dc11d878a916f 0x1ad635a83588f17)) (q (w 0x1e2e3c585ab1025 0x22de3bc85a90ed9 0x22e62d585b50a95 0x19960c986650d09) (w 0xd02342c23b1169 0x79400448b590f2 0x22f621684709177 0xd3245fc1e70441)))) (q (q (q (w 0x1a7c34a48c18486 0x23161d680089187 0x1b3a463c4091131 0x232e36288c98e2e) (w 0x17f431348cd896a 0x1f742a687da919f 0x1dec20e877091a3 0xa3c0e5819a91a7)) (q (w 0x2356102862b0c5a 0xcb446bc24906a1 0xd4c25288d491b3 0x23561668185069e) (w 0xa34229815101ad 0xf74027807c82a3 0xf041b048db87c6 0xa9a46ec51707ba))) (q (q (w 0xfc446e48df8502 0x546055815091c3 0x237e0d788df0d09 0x1de4471c5a50eed) (w 0x239e0d7854491cb 0x154474c1af044d 0x1e41f183e106fe 0x23b62d9876c91d7)) (q (w 0x10743f348ef8eea 0x16bc3bb48f19002 0x1d8a47ac76d11e7 0x234a47bc30b0612) (w 0x882469c6410c76 0xff411c85d70406 0x23bc2a688b691f3 0x23f614180d691f7)))))) (q (q (q (q (q (w 0x1e447fc1e50445 0x240e43185d89203 0x161a482c23910bd 0x16561d281e10b2a) (w 0x1234483c42508e1 0x174c1c885609213 0x169c403490b8bae 0x17ac13a490d8b5a)) (q (w 0x8ec112490f850a 0xe542ec49118346 0xefc20b4913871e 0x24561f183e5071e) (w 0x1e2640385b10f11 0x1e242d585a50f0d 0x1e0c2d887f28f0f 0x1fec26987e48f07))) (q (q (w 0x153c1cd47898eb2 0xd7c20b491787f2 0xddc1f1491986ba 0xc440eb82f29237) (w 0x6540cc82e8923b 0x24861158342923f 0x1bd237cc7090df1 0x248e354871f8e3e)) (q (w 0x17642e983c90b41 0x249e2b085d8924b 0x242c2d0835b0792 0x9560e382549253) (w 0x24ae3258881067d 0x1d4496c0710011 0x24c638b8694925f 0x21d437a49338dee)))) (q (q (q (w 0x21d60e7839a8deb 0x1c6249ac287066d 0x199e383864b0cce 0x191c383c7150e09) (w 0x7f40cd49378c32 0x24ee0e3819a9273 0x1bda49ec5f70ef9 0xadc3df46f78e2e)) (q (w 0x24f43bf493f9016 0x25061c3837e927b 0x17924a1c01d07c5 0x20ec30e49458bee) (w 0x25041f049478536 0x7f40f8494187ca 0x1d224a4c227044a 0xd324a5c2b5056e))) (q (q (w 0x65c4a6c24f066e 0x89c3b2494f832a 0x254e1fc836092a3 0x1a924aac0b30011) (w 0x1a74389466b8cd6 0x255e1d583e48d4b 0xa5a4acc8350c39 0xadc3b548c39186)) (q (w 0x2576226860e92b7 0x257e0ff82050445 0xbc24b0c1bf0445 0xb2c1a6496384ba) (w 0x259e2e6859e92cb 0x1f5235fc70f0d7d 0x136c340470f8bee 0x25a61fe85128d03))))) (q (q (q (q (w 0x74a1cbc3970141 0x19324b5c38d0716 0xae43e1458b8b16 0xda4244836092db) (w 0xf924b7c47708e2 0x13741b0497186e6 0x25d6188875292e7 0xf724bbc44b06c1)) (q (w 0x212423a497986d2 0x175c0e585609093 0x11341b0497b8ba2 0x1224247836092fb) (w 0x26061ba847692ff 0x1b3a4c1c4a106c1 0x65417546cf9262 0x26164bf84749263))) (q (q (w 0x18424c3c44506c1 0x2626313862d0516 0x186a4b9c4db12e5 0x73c2af498b88fe) (w 0x50a4c6c6270c56 0xff41ee414387ee 0xaa40e081b6931f 0xa1c1a84991855e)) (q (w 0x1c4c326499386a6 0xa041a7466d8cda 0x17c1958152932b 0x265e204836080bf) (w 0x266628c83c70a29 0x266e1a98205069d 0x267628b838f0a29 0xd824b5c96b06fd)))) (q (q (q (w 0x22d4283402d805a 0x13e41af84fa916b 0x13ee0e0819a89f3 0xf7242ac83110a9) (w 0x73c315499f8756 0x3b400449a18c4e 0x99415449a381d6 0x61c2028516934b)) (q (w 0x12d43678298934f 0xcfa367c41d04ba 0x227c19f49a9862e 0x14540be8414913f) (w 0x26ae1af835d0a26 0x1b324d6c3cd0b41 0x174a336c4b30cda 0x15342ec46cd849e))) (q (q (w 0x1184457850a935f 0x26ce0bb834e9363 0x26d6251849d06c1 0x26de11485490bb1) (w 0x26e616083430c3a 0x265a4c1c49b1305 0x8244d649978806 0x66a4ddc5d90ba2)) (q (w 0x6c40d3800903be 0x174c2cd8360937b 0x18dc21b49bf9226 0x3c01a49c18c7a) (w 0x11da4e1c0a1013a 0x132c25b49c586e6 0x25864b08226938f 0x27261f1801711b5))))))) (q (q (q (q (q (q (w 0x272e029804b07c1 0x273625a888b0a0d 0xe8433186a70d81 0x19a436449cf8002) (w 0x66a4e8c2990cd3 0xb7c0cd49d38b26 0x1b1c419850693ab 0x6ac2a8853e8d8f)) (q (w 0x275e12683529067 0xd624ecc1bf036d 0x20f434946bb8d76 0x20f6440864c8d27) (w 0x22061858171067e 0x26c24edc5c90c4d 0x1b224eec0dd02e2 0xebc00446c98dbe))) (q (q (w 0x1a6e359869a93bf 0x2786236801d08e1 0x278e1f0801907b9 0xf924f2c31105e1) (w 0xff44f149e7803a 0x27ae0c2834e93d3 0x27b64f0837d08d9 0x27be1ee89e306fd)) (q (w 0x6da4f8c4910a25 0x27ce15382a90036 0x27d61e683c90a25 0x66a4fbc9db0a25) (w 0x2dc15449f985a6 0x14fc0e0862c93f7 0x6ac29f49fd8aaa 0x280616d819a93ff)))) (q (q (q (w 0x14f429f801f06f5 0x28161bb85469407 0x211629e88450a8d 0xf8a503c54d0c4d) (w 0xe944f74a09802e 0x28361b081431417 0x192a507c1c50abd 0x22bc2814a118bea)) (q (w 0x1ae41ac4a1388c2 0x285624889ec8d73 0x1b4a50bc5590335 0x9240cd46d38dbe) (w 0x145c22585189433 0x28762c183e49437 0x11b250fc0b50011 0x15342e84a2186e6))) (q (q (w 0x2896167862a9447 0x242247ec0af11f9 0xdac48b490981c6 0x237e1a288de922f) (w 0x23824d5c4e91355 0x11f44ee48e186b6 0x1986330800093bb 0x64a000c6630001)) (q (w 0x19fc0c946638cfa 0x64e34181928cfb 0x16e21acc6b706b1 0x1c5c33a45b98de2) (w 0x19ce38486728ceb 0x19e233bc6df0ced 0x1c4437146798d66 0x198e38886628cff))))) (q (q (q (q (w 0x19f21acc71106b1 0x1bcc372467d8e02 0x198636a86608d07 0x1a32359c6d50d71) (w 0x1a9c000468d8d4e 0x1a3e0e2868e8003 0x23aa353c3c912cd 0xf0428946b78006)) (q (w 0x1b561b183dc8d73 0x16841048195124d 0x2792371c97b0dbf 0x8140cd46e5825e) (w 0x1bce184833e8de3 0x2642380c3cd0bad 0x66a384c005016e 0x228c22f4711849e))) (q (q (w 0x92438847178c36 0x23ae1d189ee8e23 0xeca493c59712f5 0xf8c1ee8967809e) (w 0x176410485a09323 0xc5433249e58ba2 0x28a62ff8a06944f 0xd02515c32b06a1)) (q (w 0x2dc2194a2d907a 0x10140be8516945f 0x20ac30e4a3189da 0x8a42a48a338686) (w 0x26ea51ac5d70ba2 0x8a45164a378a9a 0x15342e885d90b12 0x28e60df82a6945b)))) (q (q (q (w 0x28a251dc37908ed 0x223c25a4a3d8936 0x1c5e06e8716911f 0x192a4eac2d913a9) (w 0x223e188812f111e 0x12cc2f0856b0c8d 0x177c25a456b8e2a 0x192a2efc64b0dca)) (q (w 0x17dc26983171106 0x28fe06e845e9107 0x1c5a520c0170011 0x199c30d47178572) (w 0x17dc26983170ccf 0x163435986ee9487 0x198c374854a8ddf 0x291629985e08cc7))) (q (q (w 0x66a447c4d3111d 0x81412b4a47864e 0xd42524c353069e 0x280a525c2490636) (w 0x4bc2ef4a4d8a9a 0x2f438445df89a6 0x1b4637c86d08e13 0x293e2a4819d0a7d)) (q (w 0x13ce27884f306c1 0x10da528c171067d 0x294e23a846d016e 0x14f22c6c6ed0b19) (w 0x94c1a846ed8a9e 0xe2c1c385d094ab 0x175c1c885d294af 0x296e133819a94b3)))))) (q (q (q (q (q (w 0x148252ec3310335 0xf1404d4a5f8dce 0x28ee0768a3a94c3 0x192c531c8710a0d) (w 0xcfc43c850694cb 0x29a601481d294cf 0x29ae2a3838b0a7d 0x11d2536c3e70ba1)) (q (w 0xa041394a6f86f2 0xe3c1ca886894e3 0x39c071800890d3 0x29d64cb851694e7) (w 0xd3c0928151024d 0x29d4244851482a3 0x29e628e85e094ef 0x29ee1ae838714a5))) (q (q (w 0x29f61ae836f14a5 0x29fe1ad854f13c9 0x35a540c26d054d 0x2a0e09281270156) (w 0x2a1627284e306c1 0x18a2543c25306a5 0xcfc32582b10bea 0x1b8436c86b10e2a)) (q (w 0x28b651683e70a12 0x1a2633e868903b5 0xd32516c54d1459 0x21c43264a89859e) (w 0x6d2545c50910e3 0x2a3629f853d003e 0xabc156827f04e9 0x2a462ab8360951f)))) (q (q (q (w 0x122e24a848b06c1 0x280a549c5530a79 0xd8254ac53d0712 0x262254bc4a7093e) (w 0x15345038a9988a2 0x112c1e388189537 0xd742ab89889033 0x2a7e2c885d0953b)) (q (w 0xcfa550c2e10c59 0xc2c1a04aa38616 0x18141648628954b 0xd741c88988954f) (w 0x2aae164862a9553 0x18b2556c28f0c21 0x71c3164aaf85a6 0x2ac62c785590ba6))) (q (q (w 0x66a559c0290249 0x65c3084ab58c0a 0xc2c45a4ab78abe 0x2aee131819a9573) (w 0x2af615682a90356 0x175a54fc997153d 0x18045554abf87ce 0x2b0612585da9557)) (q (w 0x29fa561c30b1459 0xcac5234ac5871e 0x2b2616a862a958f 0xd32565c0630131) (w 0xe7436a4acd8636 0x177e18885de8dab 0x222422e86d50965 0x16441b046d58d86))))) (q (q (q (q (w 0x2b461b9853c959f 0x273c35e835706cd 0x3401f80a70002 0x117c22e84b3096a) (w 0x36303862a8003 0xfe1ba884708e9 0xd82053c07107c9 0x1afc1d04367888e)) (q (w 0x15340db46b58d6a 0x11f451f46bd8ab2 0x185c2de86468d7f 0x107400045bd8bee) (w 0xd741b48a528003 0x1c5441485bc908f 0x140e28186d90db6 0x16f630e85c50685))) (q (q (w 0x28fe2f1825b0551 0x2fa569c0eb1389 0x17dc3254ad5818e 0x2b6641a850695af) (w 0x170c32387070c2d 0x140e2fb85030b7e 0x98236ac41d0da9 0x4fc004427b84f6)) (q (w 0xb3c1a74707827a 0x1acc37f85fa95b7 0x1ace1e089768bf7 0x11c237fc38b07b9) (w 0x208256ec42f01d6 0xf0c2e84821874a 0xfcc2a6889515bf 0x2b8e1d283dc95c3)))) (q (q (q (w 0x27924a9c3f312a5 0x2b961b083f90aae 0x282a4bcc3f912f1 0x20943704a0b86b6) (w 0x2b9e0e385d8904b 0xdcc44a896707c5 0xd6c1af84a892cf 0x19342c485d495d3)) (q (w 0x2bb61ca84a895d7 0x1b7a577c3691321 0x8341a846df8786 0x2b7e56f89e495e3) (w 0x279236fc6df12f5 0x18e431b89910716 0x261a579c3f906b6 0x22240004af58782))) (q (q (w 0x628386d70d86 0x281257bc54d15a1 0xddc2a24af98366 0x10da57ec1b315f7) (w 0x2dc5104aff8886 0x2712580c37308ea 0x2112581c0bb0166 0x66a582c53d072a)) (q (w 0x1b2437d4b078516 0x2c2e2cc819a9613 0x2c362aa82e30c59 0x6d2549c36b1525) (w 0xf241b04b0f837e 0x2c4e1b683e29623 0x117258ac41d08bd 0x17dc44f4b17883a)))))))) (q (q (q (q (q (q (q (w 0x12cc4658462913f 0x2c6e44682f29633 0xd6c1c488691321 0x2c76228836090d3) (w 0x226258fc88b0a09 0x2c8628c85170942 0x2c8e1b083cd0ba1 0x2752592c0dd0d9d)) (q (w 0x153429e4b278b32 0x2cae1f889829653 0x1742596c2df0c59 0x21c42834b2f8c3e) (w 0x2cc618c819a90e3 0x18a4599c44d0c21 0x2cde26c8a64966b 0x2ce626c816914c9))) (q (q (w 0x12d259dc3c500d1 0x2dc0044b3d825e 0xdd423a4b3f8036 0x1e6c2d787909683) (w 0x2ae62658ab89687 0x110413e80a50185 0x12d40dd81f901f6 0xcfc1a0814d0296)) (q (w 0x1b5c35886791112 0x11d2052c3090dc2 0x136445a40c38926 0xb043cf40fb862e) (w 0x132c43d8aa48297 0x7e6188864c8377 0xdd423a84431095 0x20f4552427d9302)))) (q (q (q (w 0x12141608a668883 0xc8c190819a8cf3 0xaf4189833e8f3f 0x13b42748360907b) (w 0x208a5a2c51314cf 0x8745874b47874a 0x13344e64b0f802e 0x2d2e03982249693)) (q (w 0x88a5a6c30b15ad 0x8e411145cd8b9a 0x2d4603c83e4969f 0x89a5a9c4430865) (w 0x23325aac9610372 0x89a466cb17083a 0x2a7c4c14b57803e 0x69c29f4b598936))) (q (q (w 0x2d762bd85d696b7 0x28ba55fc589157d 0xefc1d94a2f8886 0x12e4465845c96bf) (w 0x2d861ff85168973 0x2d8e12682dd06a5 0xc9c5b2c2d7069d 0x28ae1238a2a96cf)) (q (w 0x2da6064813502ad 0x2b60ac80ad02b9 0x8825b5c1c50371 0xc6c5984b6d834e) (w 0x2dc610285d696df 0x1411a824700f9 0x12c0044b73800e 0x25243b24b758166))))) (q (q (q (q (w 0x2de60b4874c96ef 0x1dda5bdc6390ef5 0x1a942c54b7d8c7a 0xf7a2c5c311123a) (w 0xf8a48ec37500ea 0x189a5bfc37500ea 0x8943b24a999532 0x262455b898c9703)) (q (w 0x1e403d8008956f 0x11d25c2c7651707 0x251a5c3c46d167e 0x14f42a38549033a) (w 0x65411c890a9713 0x2e361df84129717 0xf8a5afcb5f07c5 0xe241be48499092))) (q (q (w 0xab25c7c47708e2 0x7140da4b91835e 0x24d20dac53d0a8e 0x110c23a4b938b26) (w 0xbc25cac3751302 0xdcc2a348c39186 0x2e661b78360972f 0xaa25cdc3730369)) (q (w 0x6dc0cb81c104ea 0xa143144b9d951e 0x2e8612e85e4973f 0xa5a5d1c3c7082d) (w 0x21244e24ba584ba 0x2b32424c37312e2 0xe2c23a4ba78492 0x19745564ba9872a)))) (q (q (q (w 0x2e7400b8a8e8cbb 0x5c00c8546955b 0x2eb612d89449757 0x2bba5d7c4af08e1) (w 0x2a92577c35b10c2 0x153429f4bb18456 0x17dc24286669767 0x146427481428ccf)) (q (w 0x2ede2bf83b2976b 0x2b3a5dcc36b1131 0xf041d94acf9226 0x2ef61c5837e9777) (w 0x260c31584510a25 0xe241bf4bbf86c2 0x2f0e2ab85d09783 0x1dfa4e8c9d10d7d))) (q (q (w 0x141a5e2c7710996 0x71c3144bc789b2 0x1dac0b5874c9793 0x8840ff81f09797) (w 0x8840258a40979b 0x2dbc1a84a418446 0xc0c31d8272979f 0x2f4e11c8a4097a3)) (q (w 0x223a5eac2fb0441 0x2f6620e8bd78bee 0xdea56ccad90c35 0x148c2a3437b94d6) (w 0x2f7620e888e97b7 0x2f7e0e381c10441 0x47a5f0c4450865 0x7844a44027804e)))))) (q (q (q (q (q (w 0x16645c54be3844e 0x132c266876297cb 0x2ea65d4856097cf 0x11da5f4c9970bb1) (w 0x9fc1574beb87b6 0x1ea4266875097db 0x2fc62c785d297df 0xaba5f9c42f171d)) (q (w 0x10dc5d74bf5835a 0x66a5d7c35b06be 0x2fe61658bf7858a 0x2f9c3ab84d90fdd) (w 0x1c3e38787d097cf 0x2f425fdc63f03dd 0x2c525fec303016a 0xf2c03546c78d8e))) (q (q (w 0xd3a5ffc099013e 0xf3c0344c018632 0xd6c1ae84fc9807 0x1e265f38788980b) (w 0xd4a4cecc051339 0x79c4924be785be 0x6c41124c078442 0x6945a54c099756)) (q (w 0x7740f280090336 0x302e0378008834b 0x6941118c0d80e6 0x18ec294853e834b) (w 0x18bc3bd4c0f8c7e 0x101420583609823 0x5400d82249827 0x305e101819a982b)))) (q (q (q (w 0x8fc60cc2390335 0x161c31b85269837 0x1d940d78774983b 0x283a60fc5b10b5a) (w 0x18a43158c21872a 0xd74507862c9847 0x283e6118611089a 0x7c2612c35f0825)) (q (w 0x6545ef8225009a 0x47a5efc1c70382 0x265c53f4c278056 0x15342e94a7f86ba) (w 0x5c441285069853 0xac416c87310ed6 0x189c3148479152e 0x2b9a412c4c90c0a))) (q (q (w 0x30b640c8c2b8ab2 0x1dd2617c9970a25 0x70429f8c318b5a 0x2ac431687770a52) (w 0x26864d085fd0ab2 0x27de44c89f70cbd 0x18c4619c5ad0eed 0x281c61bc775186b)) (q (w 0x26864d0819b0c0a 0x18a261cc54d186d 0x8a44124c3b850e 0x165c4c187730bb2) (w 0x209640c85d11032 0x66c61686510c51 0x209661c89a1104a 0x17442ec864f1791))))) (q (q (q (q (w 0x30b62d887769793 0x30fe3b28c3d8c62 0x16c43b24c419836 0x1ddc3148bdf1887) (w 0x2fc42cb83610c06 0x2f241c78c410ba6 0x30e44d086350336 0x181461d865e9793)) (q (w 0x37412e89d09877 0x1dc43b382b1083a 0x18cc55386290ef6 0x1dcc30287690c5e) (w 0x2a5c4c1876f0e62 0x2f2461d85970916 0x18d44d08c39104a 0x26864608764904b))) (q (q (w 0x50a4e8c40d06c1 0x1c543624bc9888e 0x30e60f087648d8b 0x10dc529800506f9) (w 0x73c1ca85629877 0x27143ba4c418c4a 0x31163bc88b70b4e 0x1c5a623c5550a7d)) (q (w 0x14c0a2471788fe 0x128447589829893 0xffc03b83e09897 0x313e31b88e4989b) (w 0x1ddc627854d1861 0xb3c5664c318c6e 0xdfc1e0899098a3 0xccc32f4c5393de)))) (q (q (q (w 0x107458c4c5589e6 0x316600f8b8698af 0x18b262dc20d1215 0x11fc39f4c5d859e) (w 0x11f43fc4c5f88f6 0x1cea3a4cc5f0e92 0xd4a62fc7d9090a 0x2f413a4c618596)) (q (w 0x88a2f6c2850bda 0x318e1c8855f0b9e 0x1d263a48c5f0fc1 0xaa262fc285054d) (w 0x3ac00445ed8bda 0x8d4196834c98cb 0x31a6026822098cf 0xab415380b504e9))) (q (q (w 0x31b60d1819a98d7 0x83411081af1215 0x1dba637c19503fe 0x892638c47b08e2) (w 0x26d443f4c6998d2 0x18dc3bd4c7386b6 0x18a42268ace98eb 0xa9a567c62d124a)) (q (w 0x179a17ccc6b05f2 0x31de20e8b151612 0x31e60e581c50449 0x318e5de8c6307c5) (w 0x31ee1ad83b31035 0x18b263ec5591249 0x1b0263fc46d0716 0xe34019468d8d1a))))))) (q (q (q (q (q (q (w 0x1c940b987728d83 0x320e024806a9903 0x50a642c60706c1 0x1462244c5170912) (w 0x3340934c8792fe 0xc240b588909913 0xd6c1af84aa9123 0x1a9e10486a69917)) (q (w 0x1972517c467145d 0x12459d465d88a2 0x3206640876a9677 0x2d8a5b3c17716cd) (w 0xc845b44b638302 0x32361fc8bc296d3 0x2fd2647c1e1169d 0xe3c53d4bf581da))) (q (q (w 0x21a61c7886894f7 0x238263fc49518fd 0x5ac07d48e186be 0x31f60ca8c7c81f7) (w 0x3d2475c35b11d5 0x211a079c0f3000a 0x5c433c40f5892a 0x25864b08c628cf3)) (q (w 0x167a052c12f0149 0x13041d9459f8406 0x6b454744c180a6 0x324618b892a98c7) (w 0x2daa649c91f0699 0xd3264ac01f0a76 0x66c64bc2c50652 0x1f541f4872c9933)))) (q (q (q (w 0x1c8c1f487549937 0x327e10181f0993b 0x327a650c57d00aa 0x1dc264fc22118d2) (w 0xb141a64ca38c72 0x329e563819b194b 0x30ba654c9831449 0x32b64cf8cab980a)) (q (w 0xaa2657c0f10551 0x140db4cb18502 0xa0417c8cb384ea 0x17d420c85f2996b) (w 0x32e61ed8546996f 0x2eaa65dc50b0ee5 0x1b7465d4cbd8bde 0x6bc0d1890a9977))) (q (q (w 0x330600a82ac997f 0x66a661c1af1845 0x330c1564cc5865a 0xd8c1ce84b8998f) (w 0x14452044b987c2 0x332e2c085289993 0x333629f8a6b0ac5 0x1c92667cbdd0ee1)) (q (w 0x145a668c773030e 0x10542894cd38d66 0x33561ae835f088a 0x1dc2651cca30ef5) (w 0x1dc1f14cd78c7a 0x336e147862899b3 0xa9a66ec0790011 0xa141544cdf84ca))))) (q (q (q (q (w 0x2c5c3b84ce18c52 0x3396563834e99c7 0x151a673c31115ad 0xebc4a0437b86f6) (w 0x18dc2924ce98006 0x33b61f386e299d7 0x11c2677c3db00fd 0x5403f4cf1888e)) (q (w 0x882679c22518d2 0xc144604cf583c2 0x33e61cc803499ef 0x33ee20083fd0315) (w 0xc0a67ec24918a1 0x2fee00380b317f6 0x259267fc63f0a51 0x3a41544965849e))) (q (q (w 0x15de2bb85d29a03 0x3c2681c4bb08d9 0x8d45664d05803a 0x341e2238610959b) (w 0x66a684c1a316dd 0x114455b4d0b8c0e 0x157c1c886fe9a1b 0x343e00f83e28dff)) (q (w 0x1da2688c0290335 0x28443154d138c7e 0x345612282229423 0xab268bc63b0ef5) (w 0x2aec1544d19803a 0x3c268dc01b0352 0x545ba4d1d88d2 0x2d460a800896eb)))) (q (q (q (w 0x348617f82ae9a3f 0x11c423b838912ed 0x348e289877292ef 0x3192692c47f1629) (w 0x5c6604bf597ea 0xe441c7862c98cb 0x124425280f08723 0x9b413186109983)) (q (w 0x34a62cd85d69a4f 0x9ac18180b30551 0x34b607487309a57 0xa9a697c0eb0551) (w 0x1541f04d31835e 0x1bd456b4d33809a 0x34de1fe85d89a6b 0x156469ccb3518b9))) (q (q (w 0x34f62d387749a77 0x1dec69fc6370eed 0x350e599862c9a83 0xb7c2aa8d458c52) (w 0xb740c283529a8f 0x11fc06e89469a93 0x97414c49478572 0x27e616489f89a97)) (q (w 0x35362da85b10ff9 0x353e1a682491049 0x20926a8c54d1519 0x18a26a7cd4f065a) (w 0x2c9c6a745fd8bfa 0x354e44c8514964f 0xd1c2e985570c4a 0x27da6aacd4f068a)))))) (q (q (q (q (q (w 0x355e31085570c4a 0x189c32f850d0ba1 0x174c1a585149ab3 0x355c6ac86230ca2) (w 0x30ba6aacd4f1aaa 0x260c31386030cb6 0x146a32dcd550b2e 0x17244fb8899068e)) (q (w 0x260c32d86210aae 0x196e6a78d550b2e 0x62a4fbc9d51a9d 0x6e462a82250116) (w 0x6e46344d55800a 0x2c943ed4d578012 0x4bc2228d5713c2 0x1e64264875b09ee))) (q (q (w 0x20043a08c550fce 0x1b2435f87589ab3 0x352c3678699025e 0x882367c0dd083a) (w 0x14126adc19d03aa 0x1f9434c847d0dba 0x1dbc06e86cf1a96 0x11f458f84b49abb)) (q (w 0x1e4c3cb841d025e 0x2c7e6ae87950e9e 0x4bc25a86d10bcd 0x1cec20e825d0a3e) (w 0x1cf439987430e5e 0x11144f0877b163e 0x35646ab8c5506c2 0xf1c26483e714b2)))) (q (q (q (w 0x22bc282451f8bae 0x141606e847d162a 0x1e946ab898713c1 0x1cd43c687a70a0a) (w 0x355428f87b10f52 0x13241e3835102be 0x197c31886330eca 0x153431283e70c6a)) (q (w 0x174c52c85d70c42 0xb7c17082cf0562 0x18bc124865b1a9e 0x147e59389f7065a) (w 0x141636785050f51 0x1d02367c5b50fb5 0x16d43f346d18b6a 0x141636786d10a0a))) (q (q (w 0x14143cd85ad0f31 0x13dc22289ed0ef6 0xf9c264817b0802 0x31540c5815f078e) (w 0x175c1a8854d0c4a 0x18cc32885d314b2 0xb3c15886350c62 0x92432d8d4f05c2)) (q (w 0x2c9c4fb832d0c5e 0x18842e944f78a3e 0x92419684f70cbe 0x13de6a78b2713ee) (w 0x174c32f8249160d 0x2a346a645058d9a 0x147e5fb87650a52 0x5740ab804500d1))))) (q (q (q (q (w 0x71c121851e8cb7 0x70429f8d4c8d9f 0x147e29487650a3e 0x2b441b18b170f25) (w 0x16b43c887990a7a 0x2e943cd87950b5e 0x1b5c36186e10d36 0x2b443d2473b8a16)) (q (w 0x16b406e87a30f56 0x1b8434d829b0b5e 0x1eb439a878d0a16 0x1cee0af82b10e76) (w 0x1f444008ad10fbd 0xa6c2d785ad01ba 0x1cec3ce88090e8e 0x14a428586e10d36))) (q (q (w 0x1d0239dc15f0562 0x16bc2d6873915a2 0x1e4e29484850e86 0x16b43e98ad1103d) (w 0x31623cec7490b5e 0x1e7440547df8006 0x14a439d87490f26 0x16bc3e4473b833a)) (q (w 0x1f7c0dc879395a2 0x88a3cec4790e92 0xc00b87df83e2 0xd8c58b87d8930f) (w 0x261c0dc853d0f26 0x2e9434c86c90f3a 0x1fcc3fb87e50f2e 0x67416b873b0f52)))) (q (q (q (w 0x2fe45ef8c9f0336 0x147e15885290a3e 0x1d9239dc12f0e99 0xff447a4793985a) (w 0xd441f3851f0f3b 0x14142cc86cf0bb2 0x18cc31a863109ee 0x195c2e945058c5e)) (q (w 0x2fe2367c3450a3f 0x141432a85d30492 0x35343b249878d9e 0x90c4c38a8d13ef) (w 0x141432a86cd0ba6 0x18bc31885290d9e 0x141428f834c8a0b 0x147e194834e8a0b))) (q (q (w 0x14162828243187d 0x184a366c4010bb1 0x8b41a046cf889a 0xbc401e81da845b) (w 0xb3c153403d85de 0x2a3620e8ba0930f 0x2c7e2db85b10f99 0xd42593c24106a1)) (q (w 0x6644984ba1848e 0x2c6e58d84b69263 0x66a513c313144d 0x1aea5fcc237047a) (w 0xab226ac4d709aa 0x177463544d781ca 0x28160d88a048d77 0x246a0d0c00b0341))))))))) (q (q (q (q (q (q (q (q (w 0x7a41114c5980ea 0x23fe03788fe9a9f 0x88a6aac4cb0a11 0xeb459f4d5780f2) (w 0x1c41d683e09ab3 0xeae1d589e89abb 0x175a6afc54d0c51 0x12943154d618b22)) (q (w 0x311e0d38c469ac7 0x24922c6c67d0b19 0x175a33ecc290406 0x103c2ec4d65881e) (w 0x35a61ff85189acf 0x146428a84e91825 0x2b926b5ca31136a 0x15b425b4d6d89b6))) (q (q (w 0x28f44cb456d8c9a 0x23ae1f888ea9adf 0x18aa6b8c3fd135d 0x35526b9c60105b2) (w 0x304c28c43ef87de 0x35d61f889b49aab 0x35de140827f1181 0x35e61cc83930bb1)) (q (w 0x2daa6bdc0c501ed 0x169c3ed4d7d802e 0x36060a185129aff 0x14526c1c55717d1) (w 0x304a6c2ca750936 0x361e28a8517093a 0x3626354869d12c5 0x2e8e40d8ba307c1)))) (q (q (q (w 0x2f7a4f5c2d713d5 0xd825f8c1cf17e2 0x175c4898d8b879a 0x363e16c834e9b1b) (w 0x50c6c8c9830a31 0x260a274c4e909da 0x364e28b851909da 0x175a6cac60312a5)) (q (w 0x61c5b04d978b1e 0x366e2258d8c9b33 0x28626cec4790a25 0xd3c4f5835105ba) (w 0x17642cd8a9093d7 0x101c4e84a918bae 0x9ea6cfca9113a3 0x9ee17982ef0152))) (q (q (w 0x347a6d0c0630139 0x6bc5c882a718d2 0x308c1428a0e9a3f 0x2fc611f8bf09b47) (w 0x369663481f10441 0x27fa6d3c0e10011 0x10342ec4da9839e 0x129c3164dab8a9e)) (q (w 0xa9a253c2d50aa6 0x14626d6c281050e 0x363628b8a1b1b1a 0x361a6d7c1a318d5) (w 0x2b3c2e94d878306 0x36c65d0819a959f 0xb3c2a6824313e5 0x1ffc48687fc9b67))))) (q (q (q (q (w 0x24365e285068fff 0x1d926dac5510d99 0x8c41a14db79482 0x132c32542b38566) (w 0x36ee31b88f49b73 0x36f610682051851 0x89a6cfc24b1b3d 0x16dc3e44dbf80f6)) (q (w 0x16bc2d287ce9b83 0xe661cc80329b87 0xa4a6e2c5ab0ef1 0xe5425541138226) (w 0x371e31586290896 0x10042ac82510bb1 0x372e11b82229b93 0x52c3994dcd83ba))) (q (q (w 0x25b439b414b9296 0x37439847339296 0x1ce42d787429297 0x8f40d1822492db) (w 0x373e16d862a847b 0x369a6e8c2c70335 0x16ac3e74dd381ca 0x156c2ec47cf8b6e)) (q (w 0x375e1e384129bab 0x1d526ecc5b70ed9 0x31aa6edc7c7025e 0x15343164ddd8356) (w 0x36861258da09bbf 0x5626f0cabb13e5 0x289c26a4de380c6 0xc002814489ab)))) (q (q (q (w 0x1e142918786944f 0x379e2008da09bcb 0x18aa6f4c3050421 0x1940aa4c85990a) (w 0x37b6301862a9bd7 0x5526f1c3331bc5 0x4726f7c4e3019e 0x7146354df1819a)) (q (w 0x33419881569be7 0x29b62a48a6c9beb 0x3402559c2d11565 0x36d26fbc2c704ce) (w 0x16c04d4db584a2 0x349e693862a9bf3 0x5ae0b581730e45 0x3616d8a970019))) (q (q (w 0x37ee16d86010c55 0x37f615b847b0c39 0x1f4a6ffc81902a9 0x482700c791056e) (w 0x572701c49f019e 0x16445114e05819e 0x97420e85e69c0f 0x174c10689249c13)) (q (w 0x203426587e89c17 0xcd410581549c1b 0x384602d80089c1f 0x1982709c6011abd) (w 0x18a2098c1310266 0x254c7034e158c02 0x1534316849f152e 0x8342e94e0785aa)))))) (q (q (q (q (q (w 0x38665d287689c2f 0x3316662871106a1 0xf4a70dc18106a1 0x2dba047c095011e) (w 0x2d9270ec34f049e 0x66412b4b658652 0x6045434257832e 0x2de65bc87249c3f)) (q (w 0x2e82710c4cd0e99 0x16d43ba4e238636 0x389e56389b29c4b 0x1cc2714c2490699) (w 0x5943a64e2b82e2 0x94c0c541658e62 0x1f4a716c34f069a 0x1eca717c739090a))) (q (q (w 0x121440b4e31890a 0x38c439a4e338e96 0x38d626c87609c63 0x38de3aa84d90fa9) (w 0x1f8a71cc47d0e61 0x205a71dc74b08fa 0x33ec2eb4e359c6a 0x72c5408d389c7b)) (q (w 0x2a061658197037e 0x1c9471fc16f0e61 0x390e165887c9c83 0x352722cdad18d5) (w 0x3560a9815908a6 0xa9c15481b301e1 0x91c1aa4e4793e6 0x5ec5434e4982f6)))) (q (q (q (w 0xb14515819a950f 0xdac4e44ce599ca 0x181c15389530956 0x2a1c69c8c5d050a) (w 0x392e1678d5f0a9a 0x38b2726c17b14a9 0x153469c828f1c96 0x2716c2cf1abe)) (q (w 0x1f9c40288010996 0x393e22684709c97 0xd32724c32b1c91 0x175a728c2491c2e) (w 0x259e4b388950786 0x39240bd8a47069d 0x39265828474948f 0x3172515c17b1455))) (q (q (w 0x394e2a68ae10916 0x131a72ac07112e1 0x338469c4e578276 0x35fc3ee4e59859e) (w 0x39261b98e489aff 0x2252053c3af014d 0x210c5108a7d1ab2 0xdcc5688b05108a)) (q (w 0x343c5ce4845999a 0x2e7253eca8f155a 0x1c263848a8f003e 0x3782556c1971bb9) (w 0xbe2582c2cf19fa 0x93c1a681970356 0x65c69d4b9d8596 0x111c5294d0f8596))))) (q (q (q (q (w 0x11d269dc3731442 0xcb47144d5986e6 0x27cc0df834c9bbb 0x2fbc3d34de1854e) (w 0x2574678860e97df 0x29541658ac699e3 0x10ac3bd4e29950e 0x12ac5798e2c8857)) (q (w 0x357c7298c5d089a 0x84c71282cf0a9a 0x37146ec80f909fe 0x38b62a8892495e7) (w 0x30b2729c195049e 0xd5c45c4e5b8c6e 0xb0c332858d0dd6 0x185c30d830f061a))) (q (q (w 0x1c54414864b0c8e 0x2f1428386d90db6 0x12143bf85650c7a 0x396c3bd893d185a) (w 0x16ec579877d0ed2 0x38fc71487248587 0x3e4161815f02ca 0x30b2161cc3d1b8a)) (q (w 0xb0e161830d8c7e 0xc3e0bb8ac706a9 0x3964147810b15b5 0x15346af8c5d1a72) (w 0x163607089a486af 0x2a22323c54d18b9 0x23f212bc257051e 0x340423881210892)))) (q (q (q (w 0x283c635464b81d2 0x1bae00f81b68ccb 0x22e64f98cb318d5 0x2ab41618e270e61) (w 0xd5c6e248fd9cb6 0xbcc02086b486af 0x223c20d848107d6 0x2ce4284873b138e)) (q (w 0x18f43928b790ee2 0x1b743bb87791c3e 0x16c42d5866b1112 0x1c74389871b0b6e) (w 0xd5c3be893d15ae 0x23f43a684d90622 0xb0c3988e5b0ef6 0x10671287690efe))) (q (q (w 0xb0c02082cd0e61 0x72c29f4041987a 0x11ec59c42c38356 0x1d6c39587db0bee) (w 0x48a1abc8051002 0xc34020441b8892 0x1ad60ca894c8083 0x113622684690955)) (q (w 0x1c6e2da85b71c95 0x1f6e64d84d91939 0x1d163a2847d0fb9 0x1f7639a847d0f49) (w 0x223e1248e1706a1 0x26404e83930069 0x235e19588d6806b 0x33e2260c3c10981))))))) (q (q (q (q (q (q (w 0xb2467048fd83a2 0x269605a8bfa929b 0x36ca4e3c1971a8d 0x13dc6874a0f8ab2) (w 0x2ce61438cb095e7 0x360a5fdc44319a9 0x5d46b54c9b86ba 0x32c61678d38993b)) (q (w 0x141a554c38f1551 0x30923edc50b0fb6 0x4bc5a44c2586ba 0x32ce2cc85d69693) (w 0x147a630c24d18c1 0xb2c6f9451f858a 0xbba66acba9032e 0x1bdc2b54ce183ee))) (q (q (w 0x1043b9456b9192 0x33e623f87308def 0x18fc31e8ccf0ed1 0x1dfc3a6893d0eee) (w 0x15fc2a34ccf8b62 0x333c3bd4d0f9392 0x1bdc0bf8ccf8ede 0x84c31b87829a73)) (q (w 0x30f472d8d388f07 0x15345ac8646987b 0x16ac7128c2d0ef2 0x1e1a61ec6f7187a) (w 0xb146004d398c62 0x12b2600ca4b0336 0x29226a3c5191436 0x4bc3b14d6b955a)))) (q (q (q (w 0x360e31f87868ec7 0x2fda6d9c9b50a31 0x2fde1a783510492 0x2b1c6674df39c86) (w 0x37cc6e28c3d1c86 0x29d2667cc3d1b8a 0x29d628a849d893a 0x81418c8a810335)) (q (w 0x1042d587f49503 0x65c0e58cb09be7 0x291e52383369c2f 0xf3c47080810135) (w 0x1c6548c13134e 0x235431488fd1c8e 0x14ec167862b0936 0x36b44f986290366))) (q (q (w 0x29245238281051e 0x2a0410282131be6 0xb3c1a98e1715b6 0x18a21e7cccf187a) (w 0xb3c140828f141e 0x32c42a688b891fb 0x2a0470b83cf11fa 0x333c1678adb06a6)) (q (w 0x1f9a1e7cc3d0426 0xd962308b1506ca 0x22e61e782131a71 0x22e446c8e430335) (w 0xf3e61e83cf0a3e 0x22e661e82cb069d 0xf3c10986370f0d 0x30f445c8bf7148f))))) (q (q (q (q (w 0x162e097858a9173 0xe5e28c83971385 0x8143478dad0335 0x286c6cd89bb11ba) (w 0x29fc43983fd0a2e 0x390c3c18d4d163e 0x10445c8a470c6e 0xf3a3c1c3cf187a)) (q (w 0x145a1e7c7830c5e 0x8ec3b2478389be 0x291e0d182f89173 0x22e41a681970eca) (w 0x22fa45cc2cb079e 0x9ac00448bf8346 0x2fde0d78ccc84d7 0x1d9445c85290ffe))) (q (q (w 0x169c7254c3d879e 0x339c3d74cb18b52 0x32c440788130ebe 0x1e2428386d90e2a) (w 0x57c6588778999f 0x1fc2658cd7f0e92 0x32c470bc7f50b4e 0x1e9423d87a89c53)) (q (w 0x333e6678d7e8f4b 0x333e667847b1afd 0x1f943d48bd90eb1 0x333c3fd87d90fee) (w 0x18f40af8e291366 0x169c40147d98aca 0x1f6631f87d91022 0x385c2b2863d1961)))) (q (q (q (w 0x1f6661e87d9059a 0x243fbc079116d 0xd2c0cd8c6519be 0x16044748221046a) (w 0x30f43ec81af199a 0x1f6645c83cf0eca 0x1d92401cd3d0ef1 0x2f66294881197ee)) (q (w 0xa9c63280b501e1 0x23a4110834b1722 0x1d940d78bf70b02 0x1f640c2880317b2) (w 0xbe23ecc8b9079e 0x1d9245cc1af1b5a 0xd244018bd99a3e 0x1f661e787d9068e))) (q (q (w 0x30f640685ad1009 0x2002658cc1f0eed 0x882404c8090b5a 0x66c10185931962) (w 0x230412182c51216 0xf3c3ec89650eca 0x151c1ed837a999f 0x80c6658bab0bae)) (q (w 0xb1411082250336 0x1d9446081af0486 0x1f641e78965199e 0x1d945238b6e999f) (w 0x333c18c8347079e 0x38dc38a81f89aff 0x16cc36c87a30eaa 0x1f220fcc3570fb6)))))) (q (q (q (q (q (w 0x1f523e4c7f10b66 0xd5c0fc87db8b66 0x38d443841f98f92 0xcda1abc7f9102e) (w 0x23ba3e4c20d1b5a 0x21c6111857d1282 0x62c438807711dd 0x83449487c9035a)) (q (w 0xf3c3b283491216 0x333c1a38d7f129e 0x291c0cd47c98fb2 0x22e43e483270656) (w 0x333c1a383cf0eca 0xa946328da68f93 0x2502438c22518d2 0x22523c2230afa))) (q (q (w 0x7e452380790b1a 0xc141ab8871035a 0x83419b89290b12 0xca0fcc8b91216) (w 0x1e447743579af2 0x3842bd82230012 0x21c40d683570246 0x35dc14681f908f2)) (q (w 0x242c10683371252 0x1f240c08177129e 0xd246bf87651172 0x57c1e78ccf068e) (w 0x1a3c2ec41f98fb2 0x1fc1d98cfb131e 0x19042cd83030096 0x18fc65f81ad053a)))) (q (q (q (w 0x66c0ee82210446 0x5fc4b288c1194a 0xa361218187030a 0x1fc4c78cfb0dbd) (w 0xbdc1528c1512d6 0x24941108c690ab6 0x22e445f81a31222 0xa341a3831b16de)) (q (w 0x90c0c3818502fe 0x263c25f8c2e851b 0x1b8c347835d1226 0x1762152ccfb0bb2) (w 0x1fc4c78cfb177a 0x894634857d18ca 0x244c65542f78442 0x1a3c2b0899f06ba))) (q (q (w 0x32ba1a4ccfb0bb2 0x15ec111807f000e 0x35dc17b81ad0692 0x242c10683371252) (w 0x333c1a388b9129e 0x61c3b28243051a 0x1f640fc817f030a 0xb141a741f9879e)) (q (w 0x8ec0cd88df051b 0x2de43b942f7846a 0x1d9417b8802868f 0x33a225fc1f9079e) (w 0x169c3bc457d80f2 0x6bc66582208dbf 0xd4c165880317ee 0x7e41e78765097e))))) (q (q (q (q (w 0x1f264c9819a897f 0x1f6672187650486 0x9241a88c6f0ec9 0xf3c0fc84bf0fb2) (w 0x12fe31b87fe83f3 0x1f8e3fd847b0fc5 0x229a438cc4f03f1 0x31a45e648a78656)) (q (w 0x22e617b81af06a2 0x23044a78c5b1251 0x7146d248bf8486 0x1eaa46fc9251252) (w 0x1d724b2c7ad0b5a 0x1fa23adc75b0b5a 0x327a3f3c7e70b5a 0x90c46f8b8b1962))) (q (q (w 0x18dc1e7863b0eca 0xaba4b5c1f910e2 0x6bc1128c15197a 0x32ec385499f8486) (w 0x1c2c30e877c8e17 0x267c03f88f90e92 0x7fc1a8815f0116 0x7c42a483e70562)) (q (w 0x8942e985d71a3e 0x6bc64f822118d2 0x25ac31d87650486 0x7e44388637079e) (w 0x22fc19588de8e17 0x18ec3b282431182 0x90c68f48f98c6e 0x1c2c16688f90eca)))) (q (q (q (w 0x7e61e781f910e2 0x31b2385cdc50ec9 0x2b3415482ad04c6 0x25ae37b876490e3) (w 0x2f3660e821b07c1 0x36ba20ac4150a31 0x8d41a64c5b832e 0x5fc3b94c6d8656)) (q (w 0x39240e2884498df 0x23d40e2cad1172e 0x200c31f88458a52 0x16ac3b24cab83f2) (w 0x32ee1658aac995f 0xa9c63287f7143d 0x23a4110834b1722 0x6bc5fb85290b02))) (q (q (w 0x200c6558cbb195e 0x134c2c54cab8ef2 0x1da43bb874d0ee2 0x18ec3b286390b17) (w 0x1dfc3bc8cab0c6e 0x17bc11d8ccc997b 0x32fe0d782a71a3e 0x31a42f789a3055d)) (q (w 0x32fc165834b17ee 0x7e46558cbd035e 0x266420a4cab9006 0x2af42a1836f08d2) (w 0x81452481ab0396 0x66c126834f06a6 0x14a40e287650dee 0x7e4401863f0632)))))))) (q (q (q (q (q (q (q (w 0x32ac1a78353040a 0x277c72a89a2882b 0x2ce469787870f9e 0x391419b81b30502) (w 0x81420a8d6b0eca 0x200c0fc834f06a6 0xa844c244159956 0x150e1b9854511c2)) (q (w 0x1fd42a1899d0ac5 0x1e1c31e85ab0f9e 0x105416587650082 0x1056655880303f2) (w 0x158e3bf858b0ef1 0x18ec3b286370c72 0x7fc49a4415882a 0xd4c1a8822105f6))) (q (q (w 0x32ac20a81af05ee 0x18fc47a44159006 0x18ec29481c50b17 0x238640181f90c7e) (w 0x1d940208c6f0829 0x200c42281f8930b 0x105c1508bae908b 0xd442a1854516e6)) (q (w 0xf74195884314f6 0x7142bf819b12e2 0x18f416682c506e6 0x32ec6b588450f9e) (w 0x105447089850eca 0x66a0e2c1f91006 0x712146cac7051a 0x10544018cbb19ca)))) (q (q (q (w 0x2e620e2c98511c2 0x1e4a20ac4751332 0x347a0e2c1c50c6e 0x268a2a1c2cb0476) (w 0xbdc1a58b910fee 0x14a42c088e90442 0x7e40d7854317ee 0x268a17bc1c51006)) (q (w 0xabc45c834b18d2 0x148c2f7863b197e 0x6bc2a18bf705ee 0x71640181f9038a) (w 0xbde16684930c95 0x263a1a5ce250ec9 0xff44e4458186e6 0x2fa22f7c373172e))) (q (q (w 0x17bc58f47f78842 0x343c4c745ef8a52 0x339a421c37307fa 0x210c3b6484589a6) (w 0x61c421c5b70bde 0x7141a581f912d6 0x2e7460048b98eca 0x175c107893491c3)) (q (w 0x36ac20783531386 0xbdc4218a5504a6 0x22e45ce88e10ee6 0x1040e281f90696) (w 0xa3646b828c85ef 0xd2c45c8b9d05ee 0x1ad217bc765038a 0x353235ac1970596))))) (q (q (q (q (w 0xbdc3b288438c6e 0xe7c2c0876c9173 0x1cec2698b1b073a 0x1ddc3b881d70622) (w 0x25ac3b4874d0efe 0x31bc0ebc6370eca 0x75a1cfc7650082 0x18e41cf828d0c72)) (q (w 0x18dc45c863b1ca6 0x75e0e281f905ee 0x1f2a146cc330ee9 0x18fc14642f78b5e) (w 0x335404585d8873f 0xb3415082230316 0x237c45f8c9f0406 0xb3612186b51216))) (q (q (w 0x34bc6808c0b0315 0x88c6bb82c5035a 0x164c2bd819b0442 0x90c35a890b059a) (w 0x7140fc81d7073e 0x33543fb8b8e859b 0x166c0d682a1054a 0x190c46f88bf193e)) (q (w 0x61412186b51216 0x16063ed8804854b 0x15ec110834911dd 0x242c1668185054a) (w 0x7140eb82430d6a 0x2faa152c39f03f2 0x21841b084130842 0x88c1508cd50bb2)))) (q (q (q (w 0x31b4101859b193e 0x90c32188df1716 0xd261658c5a859b 0x5ec1668593194d) (w 0xd2448582a502fe 0x75c12181f9073e 0x2bc43ec42a5838a 0xe7c1a4890b054a)) (q (w 0x7140eb82430426 0x108c72785f2854b 0x2ea42ec886106c2 0x166c64f82a1053a) (w 0x149446f82cb1716 0xa9431b863b11f2 0x75c121821303f2 0x2eac03f429d838a))) (q (q (w 0x2b4a152cccb172e 0x2403f82cb885e 0xd4404582a5133e 0x66c60b81ff0bae) (w 0x31a42a18d1f058a 0xa740d78221044a 0x7e40e281d70486 0x7120ebc635038b)) (q (w 0x28e44f941f99a72 0x1d340b08724853b 0x8f40cd41618e62 0x71431887fe854b) (w 0xb363d287b2858b 0xd4a2a1ccf90ef9 0x1cec3b8459b8476 0x147e28f8cc48f4b)))))) (q (q (q (q (q (w 0x7143b286311a99 0x18bc1a4819a8fb3 0x1f641218be5192e 0x75e0e281d7058a) (w 0x2fda162c32d1741 0x18bc31a85290692 0x7140eb863103f2 0x25ac0c385ee83f3)) (q (w 0x1d941e786310c5e 0x147c0e281d703f2 0x7e40e2862f173a 0x22c677434983ae) (w 0x89446c8cb30032 0x325c0cd854718d2 0x14a41a48243035e 0x18c40fc862f173a))) (q (q (w 0x31a20e2c1c503ae 0x9bc69741d78346 0xd260378d4e83f3 0xd21e7c0eb1179) (w 0x1daa01ac2230402 0x5bc39342019c56 0x1e840b8873482df 0x132c5318db88a3f)) (q (w 0xabc05e8a8e8bdf 0x1f6e0388ce88fb3 0x1fde03883af07c1 0x55a0b7c16f0e6d) (w 0xac2798de314ba 0x5d408e48618052 0x314430411d818a 0x22e61d283d290c3)))) (q (q (q (w 0x16f245ec47918e1 0x1b8436d86b11052 0x171c2e18a328b7b 0x26a2dec5bd0a16) (w 0x2b7442345c38056 0x22fe484883106c2 0x68c144811705d5 0x7e456e82af017e)) (q (w 0xbae075826f085e 0x1b3e2f9862f0d9d 0x1efa036c3f300d9 0x345246fc7bd0b5a) (w 0x18c43bf48e180de 0x26160c7815691f3 0x1e41f085cd0b0d 0x173647781e9075e))) (q (q (w 0x200c293834b051a 0x249e4938360933b 0x7ec13d85690d11 0xcfc326883d057e) (w 0xc2c358866b0e2a 0x237c37086d91572 0x1dfc0fdc4cb0a0e 0x1d0a13dc29508f6)) (q (w 0xa32344c81f0b5a 0x26764ce899f8c6e 0x22f20ebc23f03ad 0x1dbc69684750e12) (w 0x1c6e23d871a8e13 0x20142fb830b0bdd 0x1ef43d588011387 0x1c224e4c7650b6a))))) (q (q (q (q (w 0x1d942b286310e36 0x18c44e4848508f2 0x18dc4fb81c5073e 0xf0c4bd470993ee) (w 0x1c6e4c883dd06b6 0x20a458b85310c2d 0x141c36b86db0d86 0x1ec43da85f70996)) (q (w 0x17824e4c47b0f56 0x141c36b871f127a 0x14ce20e8533178a 0x2c5c36186d71219) (w 0x14ce3b7847b0a66 0x11ec29989c30f79 0xe7c0e2876f1392 0x14ce14686310ef6))) (q (q (w 0x186c29682b1147d 0x1b6c38f88290c2e 0x17dc283852d8dae 0x1ec43da890d8996) (w 0x24f429649c38f56 0x2012296c50701d6 0x1c5429687bd169a 0x3ac4e185070db2)) (q (w 0x3582296c1c5178a 0x1d1c48488bf12a6 0x132c11486790fa2 0x205455c830b0b66) (w 0x14b43e088011012 0x14b607581c51386 0x19e61af83f3124d 0x9940cd8bf118b5)))) (q (q (q (w 0x1094238844f017e 0x1f2c577867906c2 0x18c461a87fd0b5e 0x200c1cf852d17ca) (w 0x1c244ce800901d6 0x164c2ea452d8a66 0xb1c3d6819b0472 0x1eac71888630b5a)) (q (w 0x17dc185892a8cf3 0x30f446f87d18996 0x22fc2ca819a9003 0x165639b87b7058e) (w 0x66c3ea8905117d 0x16543e88e33058e 0x20122cac2b1090a 0x16542d987bd0fa2))) (q (q (w 0xac429381c51002 0x8e438a8aea8b2b 0xb1c19f819b0d56 0x1d1c43184cb0616) (w 0x7142ca87c1102a 0x11e423a84851006 0x1a222cac2b101d6 0x16545f286311ba2)) (q (w 0x34bc0d1868f0cf2 0x11d421280bd0fb2 0x14b423c8485117a 0x13fc299800901d6) (w 0x200c384899d073e 0x14ce160898a8a5b 0x27322cac63712c9 0xc2c09985ef196e))))))) (q (q (q (q (q (q (w 0x149461e827b1c1a 0x16b431b86798bba 0x9bc3b5876f0426 0xe7c4ce85950012) (w 0x714384852d0c5e 0x4cc0ec82f28d1f 0x1b8413d86790cd6 0x132c18585070c6e)) (q (w 0x9bc3b5868f100a 0x84c0e2876f0012 0x14b42ca862f0bba 0x4ce1cf899d0e12) (w 0x4ca0ecc2eb0011 0x14b40ec876f08f6 0x4ce0e2899d0e12 0x76611f81a30441))) (q (q (w 0x1efa099c1330ee1 0x299213dc7c50c62 0x202461e82eb8bee 0x165632081328a5b) (w 0x1d94099863d1a99 0x1a3e31e88de8cf3 0x25041f0842112a5 0x1f4605e89fa8e13)) (q (w 0x1f34384c0790e11 0x1f2a3ecc5ad0b66 0x1f643fe85af0e12 0x18f426387d10012) (w 0x83c106815a8e13 0x3142c6819b1716 0x1d0c3e6820f918a 0x1f4631e85ad0b66)))) (q (q (q (w 0x1d042d7820f0f95 0x316c38487d10ffa 0x136415882c10eb6 0xc2c296889f0992) (w 0x18f434789651012 0x200c09985950cf2 0x4cc31e8c3d038a 0x1c7c5d68d00841f)) (q (w 0x2a940cd86a9058e 0x15411182290472 0x3742296c1d7009e 0x240c25e87090472) (w 0x11d420c84210a5a 0x1a2407488bd1752 0x18f44b28809187a 0x1dbc1e7800903ae))) (q (q (w 0x83c23c847b090a 0x13fc0e286790d1e 0x83e2ca81331006 0x83e10786330265) (w 0x12f61c4838d0245 0x4ce0998639041d 0x1ff2107c2291549 0xb41cd42f785ee)) (q (w 0x254c1ee402d8ab6 0xe7e1cf86428a5b 0x1d6a2adc3e71395 0x8a461e88df01f6) (w 0x4ec6a687651482 0x2cda2cac00700a2 0x237c3ad85f711ee 0x4dc4048c3d12ca))))) (q (q (q (q (w 0x165638385950012 0x24ac0c682b10c95 0x17dc18584d911c2 0x237c3ad86890eca) (w 0x35344048c3d12ca 0x121427f80510276 0x11e40e2847b0ede 0x11ec3b783cf0012)) (q (w 0xe7c383859508f2 0xe7e0998803038a 0x17341a543cf8c7e 0x1656293839f1006) (w 0xbcc15f81f304c1 0x1ac4335833f05e2 0x141c17585f90dc2 0x2ae418584cb0bde))) (q (q (w 0x1f0448687c483e7 0x7cc4e142618f7a 0x4a4130877f052a 0x165400480b30146) (w 0x1dc409981c5079e 0x22f405d81448147 0x4cc2ca80a312aa 0x28e1cf863d079e)) (q (w 0xbdc2d685b30f99 0x9860c7865a83e7 0x2502051cc370145 0xdfa15fc0530096) (w 0x18ec05142f7897a 0x2415f81f2873f 0xd741af8cec879f 0x17d41588613106e)))) (q (q (q (w 0x2cc05d85f30552 0x11ec31783cf0172 0x28c09988030ede 0x7ec4b243cf8a4a) (w 0xde01b87e7187a 0x7ee0cd8df71c65 0x237c0f9855b0375 0xdc0fd87e712ca)) (q (w 0x75c1118bd30452 0xa54004804b00a2 0x84c1e785dd0266 0x200c05189f70c5e) (w 0x34ba01bc1c5073e 0x2ec56e81fb8d9e 0x4cc1e780370172 0x28c31c85250146))) (q (q (w 0x1c8201bc0a30c6e 0x1fda051c17302e2 0xeb41ee41338802 0x27420081f2873f) (w 0x57c02d806f0692 0x71464082451796 0x2ef42ea43cf89fe 0x20841f188bf148e)) (q (w 0xa3447780770802 0x13fc64082450402 0x200c1a583cf0012 0x1c9a01bc1c5006e) (w 0x5a60b5875302d2 0xa320b5c0771a29 0x357201bc0370c7a 0x544a443cf8802)))))) (q (q (q (q (q (w 0x18e4320863d151e 0x1dfa25ec0050006 0x6b425e455b8c66 0x6b403d8948897b) (w 0x173629485468b2b 0x145ca84371301 0x151462082aa8bab 0xbba2f7cb970be2)) (q (w 0x13c1f145f990ce 0x192e5a281888c27 0x19e634288a50335 0xfc40a1842312dd) (w 0x1a3e2d287788d13 0x1da2367c2230ec9 0x6bc3b2470791ee 0x1c8658080088e13))) (q (q (w 0x2ab2393c4210285 0x248c2f047c19b52 0x79e0f387648f97 0x25fa3e6c6b110b9) (w 0x8cc39247d1874a 0x1f9e4a5876e8fb3 0x352a400c2210ec9 0x34344c648099076)) (q (w 0x58c0b68722902b 0x11be1b8846e8e47 0x24aa25dc4bb0a25 0x18b431382b10bea) (w 0x22962a68a9490c7 0x14fc45ec1bf18f9 0x18b245fcd510a9a 0x27f42a6860705ca)))) (q (q (q (w 0x265413848e1940e 0x11442f9427190ca 0x299c28a4865888a 0x240e0f28b5491ef) (w 0x24d2482c3b307c9 0x24361a98351123e 0x1fba399c7330f1d 0x16bc3db47638ec6)) (q (w 0x16a440349278f7e 0x327c2eb48079b86 0x6400a8474926b 0x20342d787d492ab) (w 0x26560b6873092df 0x1c424cece410ee5 0x73c0cd49c396ce 0x27ee1938d8e9393))) (q (q (w 0x2e22519c8070ed9 0xd7427a4a398572 0x18045034a3f86b6 0x1cfc0b68728948f) (w 0x93c5f340a38146 0x1fa42d787c682db 0x175c2ac89d294bb 0xac450849d38bb2)) (q (w 0x1c061e387009423 0x298e1e383cd12f5 0x66a532c2531325 0x156455749fb93f6) (w 0x2ab60bf8d92952b 0x166a569c7131b71 0x229c0cd859b85ba 0x1d92575c17716ce))))) (q (q (q (q (w 0x102c28c4aef9722 0x102c0c1851895e3 0x2ce61b88854966f 0x8925a6cbcb0ee5) (w 0x9146d54b73848a 0x314071811e9713 0x28c0b787ba9717 0x5be10087728147)) (q (w 0x66a578c18715e1 0x2d965b288a916c6 0x2e3e0af8b271339 0x22625ccc17b164d) (w 0x239c3b24b9d891e 0x2e8652a899c91cf 0x1dac39881630e99 0x2ea60ca8e2c82c7))) (q (q (w 0x14625a5c1b11695 0x6c42a34bab8926 0x5dc174437986f2 0x111422589ec975b) (w 0x1d340b38724975f 0x28be51782a8977b 0x57c28c840f1779 0x27b45d78c3a97a7)) (q (w 0x1c3c3e949ed9b76 0x1f4c2d7880a8e1f 0x211435286e4975f 0xbc43528ad6908b) (w 0x1a965fa82ae85e3 0x357c2a685991a85 0x25cc4f64be79852 0x2cd42ac8b2c93db)))) (q (q (q (w 0x13dc0cb855905be 0x1f9e3f3876685bf 0x2cb624883fd1895 0x1d92517ca2f0be5) (w 0x7c68c4b358486 0x66a5f8c3e317d7 0xc5dd4a47948e 0x2c6a5ddcc5313de)) (q (w 0x3c1cd4b1b825e 0x32d44f940198032 0x5c0dc4b05960a 0x2cb44b989688373) (w 0x2cf2600cc9b1ae2 0x35f41114c0b911a 0x17b45124c358442 0x111420a45ed859e))) (q (q (w 0x377c1458d06882b 0x16c0aa4c37940e 0x18fc45e8c0e9877 0x21e428548bd8a9a) (w 0xac41148bd89897 0x8b61a0822d067e 0x314e1648c5f0c55 0x8841bd81e10a51)) (q (w 0x11c2638c2371696 0x3a42498515082a 0x325e03883e2882b 0x34ba653c1830829) (w 0x3ac4834cab84ca 0x2d060768b40920f 0x18b4315855706cd 0x32d60e38c5a86cf)))))))))) (q (q (q (q (q (q (w 0x357a65bc1fd1275 0x3c262fc2c918be 0x271265dc003000e 0x16645b84cbd885a) (w 0x15441688a6896e3 0x180c50342d18356 0x288c10489ae94d3 0x24866258920997f)) (q (w 0x49a625c5931851 0x333e0aa8cc59032 0x335608f88190141 0x712672c09102b9) (w 0x1c46fc4ce798ba 0x33260038cc899db 0x3732677c1ad10a1 0x36fc66e4cf980de))) (q (q (w 0x2d7e5af83e49a03 0x1b61f0806d00ad 0x34942fb88a31315 0x343e0d785469a1b) (w 0x262a68ac3fd197d 0x2c24231498b8bee 0x3466412877c9613 0x350e2a68b59140d)) (q (w 0x2642647cc8f0335 0x288c5054bb99772 0x353e646895306c2 0x217e32f861f10bd) (w 0x1e3e39b80dd0f1d 0x230a0a5c14b0e65 0x21fc6a9473384ba 0x49400d8d7a9abb)))) (q (q (q (w 0xa443681d3024e 0x156454a825105c6 0x27f4558852883a7 0x367a171c559119e) (w 0x233e2cc8c550c06 0x2c7a4edc9db0cbd 0x30a411c87810c62 0x1814171819b0b32)) (q (w 0x32fc0cd4781940e 0xb8c302878112a6 0x2ad2171ca0714d2 0x18b431385991856) (w 0x156458547818ba2 0x285c3c049fd8f02 0x18c411c89f68f03 0x1e064fe87810bae))) (q (q (w 0xb8c3c081991049 0x1abc36e866e8f03 0xc14640876b067e 0x1fc42d687f28cdf) (w 0x1abc36e850913fb 0xff41f3866e942f 0x254a337c7810802 0x1e0433782b11bda)) (q (w 0x29a6184875a8cdf 0x9ee3de85ad04f5 0xcfc13d47bd94d2 0x285c15889650f7a) (w 0x180c31a86310c56 0x32041f3864512a6 0x276a13dc40107fa 0xfe44a984f30c06))))) (q (q (q (q (w 0xb8c3c0866f04f6 0x1dc41998e2084f7 0x18cc30a8d190ee6 0x13246ca89db07fa) (w 0x1dcc266877085c7 0xb8c13d466f8e9a 0xc482427b8f02 0x1db2171c6bd003e)) (q (w 0xe1c29e47bd84f6 0x38043db49059406 0xe8434681da93b7 0xe860f08dca83b7) (w 0x24440d18c6900fd 0x280e18e8b988d1b 0x27a50bc4010bad 0x29d2534c0730046))) (q (q (w 0x21da53acc7314ce 0x141a012c02501ca 0x2146ff48778996 0x2a562a885d8810b) (w 0x2ac603284070141 0x35a55ac0c502a9 0xa1c66d40d788a6 0x2e6616c8e149617)) (q (w 0x6e611181b90441 0x226459bc4a3166d 0x336e0d88dbe9857 0x8942ec83db0a81) (w 0x340668082268a83 0x29d20dec1bd0cc5 0x1524417466382f2 0x20be2eb85d10452)))) (q (q (q (w 0x29d66af8b331bbd 0x1a426b0cb0f07c5 0x159c25b46838d06 0x25645e346918c9a) (w 0x35c616b88c09ad7 0x26e26bcc3c107b9 0x2c524dcc6a90e06 0x35ee23e850b115e)) (q (w 0x1aca6becd9b0a2d 0xe261f083e30712 0x27c64f8849113d9 0x21c00781190061) (w 0xe6c2a283e30382 0x154c1b585190c5a 0x71c634400f8942 0x21e1c48d688063))) (q (q (w 0xffc28b83ff00ee 0x1ecc15b87a086d7 0xffc2518cd28737 0x14dc2c345459ad2) (w 0x37141258a9f03d6 0x282c571863f0eca 0x124c1ff8a1b0a8a 0x361c6b489b5079a)) (q (w 0x1d94616836b00e2 0x15141ff83e106d6 0xdae11c876483d7 0x242e0ca85991215) (w 0x22ce158834d1165 0xb3c56d8a8106a5 0x334e11f8b6c9503 0x2a8a6bfc6691a95)))))) (q (q (q (q (q (w 0x35ea450cd4b1142 0x1ea439a87b101ba 0xe542af47b18f4e 0x353e2c88d4e9b1f) (w 0x2982035c04300d5 0x5d46134a61877e 0x26ae4d58410984f 0x33926c9c13502a5)) (q (w 0x6040504ce5812e 0x366e40c8d9a9b4f 0x36a62488d6301e1 0x9b46a281cb18d1) (w 0x36ae151829f04c6 0x238e3bc863f11c5 0xe546934daf94ea 0x9b46a2855f06ba))) (q (q (w 0x882693c29f04c6 0x36bc6938c199832 0xa7c131826d1b56 0x3062693c1e50546) (w 0x89a0ecc26303b2 0x17343fe42ff85fe 0x17362da85b10c7e 0x1d9260cc3c51905)) (q (w 0x319415182ff0b9a 0x9b4135829f003a 0x17362da876484d7 0x1dd40cd81e303b2) (w 0x98c6a28a750ab2 0x9b414f826b0546 0x2a5c07841e38c6a 0x23c422f429f8916)))) (q (q (q (w 0x144448a48f18b66 0x1d143fa4a7587c6 0x320e22384368e8b 0x1de2135cd2704d5) (w 0x320c3154d278b52 0x36a43154dab95fe 0x36be5e287729b53 0x36e60af80991901)) (q (w 0x14a2540c6351501 0x370e5cb8971075e 0xdfa0f1c1e31b05 0xf2c1ef437f88d2) (w 0x18d413581e29b97 0xb4c2ac8d4483c7 0xab455e8da284d7 0x9b40cd82d304d6))) (q (q (w 0x2672131c1e304c6 0x32fa135c15f14ca 0xb24709426d9ade 0x18045178aaa94cb) (w 0x28ba555c2c904ce 0x9041a94abd8c3e 0x11826f1c1871adf 0x2c4c5064ded81ba)) (q (w 0x23a415f4b138286 0x347453a42bf80a2 0x3d44b04d1d8216 0x90468e8ce7156e) (w 0x71400d81af043a 0x319c2f58da29bef 0x2e440d182850336 0xb3c15682a9198e))))) (q (w 0x68c6d245eb838a 0x2fd43b74df98336 0xb3c68f84be97eb 0xa3c33244bf838a) (w 0x12fc7228cc30ca6 0x7141678d1f069a 0x97f 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,19109802627395240610011181250073182240),(6,1121513418895302809),(7,9187519003930297753801),(12,8560262142083443318919),(18,6752269527285920596103),(19,65289410570967669760229511),(22,4888595568657767060404891605606545),(24,833262149673730187),(26,3570137421548684402711922130141318),(27,9150620989088540336225),(30,777516413555760094553181634604),(31,972895730972352647),(32,106115153797167),(47,58337054090517623562469515),(53,918828892453724301),(54,40047192331988312521137636160897663115),(66,537329149327595157081480634511),(67,68010231751066003384180878),(71,71334740848004539675189385),(81,1008911879848984609),(82,874013476387037888069861900317),(83,1058459725174284427),(86,8117414157133615882380),(97,1013428126947156118),(106,465519862336850895076083253388),(107,995394484165582994),(121,117659959230615),(122,9187568539678377894089),(125,4612122915974116933661),(137,604180330333784201347477020825),(142,55616380669045303061651592),(152,1824007880823758854),(153,1085496716705276043),(160,119859250954395),(161,123709286916303),(165,1116998272919207993),(168,66801121396443998319747208),(176,85772108693537),(177,105563586494497),(178,85772108308513),(180,864776900026572833),(181,1085481321395208337),(182,1121528811319795872),(183,123158188458017),(201,222104838832168),(208,10847144907794660253719),(210,6899893028269067485329),(218,8523413684433464967302),(220,8486322025807343861928),(221,309514329630138468605683433504),(222,33853797224871843798065196),(226,16644579511),(233,616566985314505794458559389841),(235,1085468127255666827),(236,72844680538322124993282214),(237,262466865186225998015146319882),(241,1121499123834839191),(243,129205167022126),(245,8301967175609681649809),(249,15705358542),(252,1094492919300546707),(253,5030639288877022623496438497558675),(256,105563317608481),(263,11806713413031996907552),(278,96722588789153246367678496),(286,824254950418817166),(298,7084382987553988771984),(299,616568195125877223662843969680),(304,37222846517228019213326997614924824720),(305,9298280512273448853676),(309,8892339555959554900001),(310,9187573055923462873261),(312,7121280982050149761170),(317,76473745654660274002067534),(318,968387729405624455),(326,1917158),(334,8486331036855090684078),(335,9187455941986816770182),(338,6752319075129433923726),(345,11806208971389213605905),(351,529900905477604360850783690886),(353,1040455771018895529),(354,1139516820207960209),(357,8966158069548157690003),(358,9150593984536695742522),(360,72846303851798961763590289),(367,1121529364297031849),(369,41377110008946352954966460263096967310),(373,309521584070576447957808676896),(376,309521584070553912365539541018),(379,569517102945257196904988704902),(380,8929075413172348158118),(383,842271548354379918),(390,1531951),(391,7121271971551621914777),(419,123155772473377),(420,1058442681200550027),(421,1884334),(427,8892123369431062618246),(428,216059672625224),(434,846820508149126327687409426454),(435,9187564034978970435768),(437,132503030833198),(444,1040455773166362759),(445,8523413693231168536710),(447,8486479664990051819654),(452,995414828620832910),(456,136903225057464),(459,557135888315051691075982991500),(460,1049431081818857606),(461,9150449853946866901047),(463,986402681496584331),(464,1058442131310518414),(469,8892389113150192607367),(487,1085487920612253835),(503,106390084321065885076029457),(522,8523409190179753427097),(525,65289853522526062416937096),(533,120410953375858),(544,309517654212968340240143351840),(550,74054971570132142487961751),(567,7969961829224621981831),(580,8302025744398761451680),(581,136903762043084),(590,8892344074405005230233),(595,1121523314298642585),(604,4219253764885110406635521900691482),(605,8302021240249109840075),(606,120408805597319),(607,8855306452375531028655),(608,128657693171867),(618,37782510950181813489213480),(619,828762947891437703),(628,9187491980133442781341),(633,139103053611165),(635,139104932995265),(636,1135030266232520860),(637,101716906573991),(641,37783396492999085485949016),(642,139104396050625),(655,7084387477404552478753),(662,1085484072322023622),(665,13872496542762008059929),(672,596757225156504630374375481510),(673,136349643120727),(674,8301967189903332810897),(685,1794172),(689,76171182126839190646915119),(693,1032479775976032704315389599826),(694,7708172341677700124820318760296474),(699,8892389116999019921579),(702,8671005660219421614219),(704,138553901826172),(709,1687739),(710,828762948898070675),(714,70729798237272470224715911),(717,869290946692645017),(719,1080994218401956011),(732,14462751815227515977774),(734,36574175444400737622622240),(737,62871558931738411075223692),(742,1425511),(746,8929206034605582499975),(751,940939013525403965817992208413),(757,1080970025723355286),(758,75263602214816145382760598),(759,330794342172799683370721218246018749218966),(764,1445688469694595114),(765,36272091640008665385730100),(766,1139547611231748280),(777,936862535571259531),(803,9187564043225643098295),(805,557138307347426673832609644688),(813,544755279439118145865691332752),(814,134706416558269),(816,222652312666118),(817,132506251927705),(818,5111783787408652625982233968566452),(819,309521584070576447955929595929),(820,2810167),(821,3547451),(822,37782916774058281973399612),(823,123159933321309),(825,3449113),(826,3416349),(827,3514653),(828,7121253956603356496011),(829,11437526296992653131814),(830,623997044324487282614945054891),(831,3219811),(832,1013431426891784399),(833,2908467),(834,106114953126063),(836,8966131047950527881366),(838,510089633608674139846841860230),(839,1966187),(840,940939006552453628518105317402),(841,2892087),(843,3449143),(845,3547447),(846,3383611),(847,3416379),(850,7932924208295196278922),(851,130307833077937),(856,3547457),(857,121510599155912),(858,76171218835662160956563612),(859,64685206127272410331078795),(860,1013428677374484683),(861,6863017558368784269427),(862,9187564044322335940742),(863,12618009843415447429145),(864,896308694488260742),(865,3383639),(866,3121495),(867,284755528881373903497283764246),(868,3514711),(870,1085495067438088337),(871,96768432914478),(872,126454038126616),(873,3514715),(874,1022601344229814078840305811543),(878,3514721),(879,1966183),(881,623996742093032377856596476104),(882,11585118278274758623261),(885,1035937327380496551),(886,1085494518957547718),(887,33853944816845430664527916),(888,103915929870504),(889,11806208973589243494429),(890,3121523),(891,123158255820847),(892,3449203),(895,8855486620551492485288),(896,132505983885488),(899,1135009371148263485),(900,127005875298350),(901,1966254),(903,9298276038911934242894),(904,132504104632497),(906,3416445),(907,4464634531228745654297),(909,614091105900292572028834799814),(911,3383667),(912,8523368657784717525126),(913,702640711069343769),(915,8302021239699354034383),(921,34758831188952601950732314),(925,85768014356507),(930,8855446079355061403737),(932,1117015867252736089),(941,128658296766492),(945,9298140883638609731611),(960,9335174030109896736846),(961,1139534415481405600),(962,16108011694),(963,16108044462),(964,1135030266030686301),(965,9298239983175136059516),(967,7084369463005371957271),(969,1917102),(974,132506856464593),(975,103916399558813),(978,119857236893723),(984,40213690672043000916755063430053290016),(990,9335174030109896605774),(992,8929264587446643253417),(996,869291496649851040),(997,1445719259778662482),(998,15975443353523980795952),(999,16107814959),(1000,8670983143871089336523),(1004,79172421034033),(1005,8671005660219421368459),(1006,7896044216647773003834),(1007,70729023428980979902038154),(1009,9298167937122211668057),(1011,117659959230487),(1019,1058460275534078091),(1023,16108044518),(1024,96768433111086),(1025,1966310),(1027,131957100494927),(1028,13909362977973501091862),(1032,74962256293718160435380270),(1034,623997044361407791259945992392),(1036,14832836817),(1037,113813011112078),(1038,968358042658816138),(1039,9150621011629736509529),(1040,1058459725644046478),(1041,932357836364963985),(1042,139104932995244),(1043,136349643186265),(1044,3449209),(1045,3088705),(1046,1445722008624889912),(1047,596758433233301089616807788576),(1048,119311441690777),(1049,1085494518957400233),(1050,3088737),(1051,36574286124865180886564896),(1052,83022926962826),(1053,3088695),(1054,11806479223652350337056),(1055,2892091),(1056,131951059804241),(1057,16309338159),(1058,37783396492986988307562525),(1059,8929206035155875651785),(1060,1040449725315334286),(1061,977397681265098894),(1062,116562259992721),(1063,954876934080757899),(1064,1058448728514674830),(1065,129204092354606),(1066,968386083359498375),(1067,8043712770668483002454),(1068,1013423728900579470),(1069,936862535705477259),(1070,11806479192865622130736),(1071,5132066196709925222530981815615664),(1072,626446022704158281875865084041),(1073,616564265231213465769741877280),(1074,1094498969097773234),(1075,2629947),(1076,9335137988668561154249),(1077,1044962122311065775),(1078,1121523864993988761),(1079,869296444452176025),(1080,7121285486749557317782),(1081,1085491219751624864),(1082,65289669010057027776749704),(1083,12987070831177367224352),(1084,2892097),(1085,1445708812874547232),(1086,1085473625417785504),(1087,1085491219751575712),(1088,309517654397557380915957006361),(1089,309521584070549411513952895005),(1090,120407060603014),(1091,102814874558598),(1092,3383643),(1093,2892123),(1094,2842939),(1095,1085495066498539680),(1096,29319845686888028321480733),(1097,1139534415280070816),(1098,1040449725382910154),(1099,1139534414675706009),(1100,139103322218696),(1101,106115288629401),(1102,3383607),(1103,309521584070535900715876286496),(1104,309519768837001462063827255318),(1105,3088727),(1106,75264524642109967430238414),(1107,869290946961080477),(1108,1139516820342284448),(1109,1040432131183337622),(1110,9150593984536427307062),(1111,2892119),(1112,1121530462063755417),(1113,74961665804228828026634297),(1114,29319845722916825407553568),(1115,1966286),(1116,71335294317884045920936076),(1117,842269349062525062),(1118,9298280541963484094633),(1119,623997044324487282064853745838),(1120,1085473625686343855),(1121,18136064262251954405949466),(1122,986402131471908998),(1123,1139543211977187537),(1124,3416411),(1125,2842967),(1126,34760011924706101771681818),(1127,76473745654651475627057297),(1128,9187528005075795230806),(1129,12550070355),(1130,1121520015226888345),(1131,1085473624679514269),(1132,1139543209829310624),(1133,7674777888649368436870),(1134,68009899709672679297040544),(1135,128658297061440),(1136,5050916748232006472816148891484312),(1137,1966267),(1138,1966314),(1139,1044962120432017454),(1140,1040432130981970062),(1141,8486515704233438339277),(1142,1687655),(1143,1884366),(1144,846824135369770900105581944854),(1145,1917007),(1146,1917134),(1147,1013428676837245085),(1148,1925244),(1149,16712016078),(1150,75264524470952838343073969),(1151,842269899086766219),(1152,932347939015483531),(1153,69520134529876093897367686),(1154,8560329705974331482318),(1155,972895731307700371),(1156,118211795427475),(1157,9335169526511208628397),(1158,5111781296717240300404234865836184),(1159,134702658117778),(1160,869295345141883022),(1161,132505715417264),(1162,72543814295617704243101838),(1163,8892371093803075444872),(1164,1080987070167130256),(1165,1040445877024571527),(1166,7933036814230610911367),(1167,1116994424628682904),(1168,240186966941167111731060932625),(1169,3039553),(1170,9298244509318241452204),(1171,128656686448704),(1172,623996742093032377854448730280),(1173,37783211921949166198521888),(1174,932325396946477190),(1175,113809252556943),(1176,1116998273120706712),(1177,3039543),(1178,72846414644858892733243558),(1179,37783396497499936804012088),(1180,98967926169768),(1181,101716906614956),(1182,138555109056627),(1183,9150639008432972570679),(1184,8486466158039661658246),(1185,936862532081139847),(1186,13651153631026661179442),(1187,4464580488031405129753),(1188,8633913992245169733770),(1189,83568722632727),(1190,1121523862846480534),(1191,76171218835662161023672476),(1192,93469629595694),(1193,132505379938511),(1194,118761685377159),(1195,1058466322848465038),(1196,1589837195895308344),(1197,105561236906039),(1198,1117027414004408500),(1199,103915594293390),(1200,576949579437753854169768378502),(1201,11585073225236054728730),(1202,128658297012282),(1203,596757829619378413292138127536),(1204,1085491220020134095),(1205,123158255820974),(1206,128656686120984),(1207,138554170261628),(1208,1040449725315760270),(1209,123709890977992),(1210,7084252354570109820987),(1211,995413729243398294),(1212,1085485721589465289),(1213,9150670557827942711496),(1214,134704738697416),(1215,123709622509772),(1216,968389382498336903),(1217,136904298930380),(1218,4543804502870635766708869174296720),(1219,1121502422369714342),(1220,9298280542513307254996),(1221,113643639274792352479641625),(1222,9187577558973267247304),(1223,1085491219147604166),(1224,8634058125577939419334),(1225,106115020226720),(1226,83567246057489),(1227,132506252378321),(1228,123709555318944),(1229,106115221528736),(1230,123155504037921),(1231,1990886),(1232,1085473625686343726),(1233,118209782145162),(1234,6936818040514165268627),(1235,1013430876196315281),(1236,11806479192865420607517),(1237,594276508710496062912792690845),(1238,1135037413930541228),(1239,1121528813870252208),(1240,29319698144468883111936022),(1241,869298094524833945),(1242,123709622419609),(1243,132505110650929),(1244,1020135437826175646525613670425),(1245,9298244509318241820880),(1246,8523206506205483950226),(1247,8892375597952793968813),(1248,129206845071506),(1249,1085473624947925145),(1250,1040449725517127830),(1251,9298280542513239957673),(1252,128105521250476),(1253,114363102093451),(1254,29319845736440270149648410),(1255,32039412254177976394006534),(1256,132505379938449),(1257,9187564045424129376432),(1258,136902151184556),(1259,869295894494970001),(1260,1035925232752582790),(1261,9150512907648506642489),(1262,29319661219450040407744537),(1263,1058459725509836934),(1264,118761685926023),(1265,114363102478471),(1266,9298244509318241714380),(1267,932356183674699911),(1268,1085491219147604103),(1269,8892344059559652098201),(1270,69521536658088626178605256),(1271,8486466158589753508040),(1272,75264118786712700137881800),(1273,8486331036855090659496),(1274,130307229155533),(1275,15705358510),(1276,136901614297260),(1277,9187347838004714799261),(1278,128658297323616),(1279,1044962122311065769),(1280,1121498023584923801),(1281,869297544165040273),(1282,1040455772629491847),(1283,1121530463808970968),(1284,936862535235461255),(1285,8671005660219488985293),(1286,71032878418060948539039944),(1287,75264524651099022461124785),(1288,114857140314784724117061689),(1289,29319845722928921377816598),(1290,75264118786712700272099528),(1291,1085497266461343889),(1292,1085473625149415592),(1293,123709354016928),(1294,8670992145571644792974),(1295,98416425255046),(1296,1040450275608510671),(1297,1121528814205984976),(1298,1121530462130938039),(1299,119859250946183),(1300,9187573055923462799573),(1301,106114483200145),(1302,5050916748228279694518374927663136),(1303,604188189753717388217981264050),(1304,123708816728209),(1305,16108044494),(1306,596758433233301074223644999712),(1307,76171514199766513923891408),(1308,571996609764109550677863374870),(1309,1040449725516931207),(1310,9187573055923462873301),(1311,1135030266232520905),(1312,792729753094414482),(1313,309521584070549424159477661725),(1314,13651113095330674655303),(1315,75264598474125007253766312),(1316,72542670448848202592682128),(1317,1085473625619144864),(1318,75264524642109967228846280),(1319,127008760471591),(1320,11806353092076122865689),(1321,8929206035155875692742),(1322,1085473625686147217),(1323,132506990485703),(1324,132506990485680),(1325,1094475326778867880),(1326,128657491869786),(1327,222108463186019),(1328,7564079388915934544008),(1329,9150670554528803823816),(1330,9187573055923462529205),(1331,123709890822301),(1332,62870636662092568835793031),(1333,127008761258150),(1334,132506989699153),(1335,1040450275608019079),(1336,1089975025887764626),(1337,118207768879242),(1338,72543555996159725750321294),(1339,1085491220020125856),(1340,1666456664482406482),(1341,1089990971021205705),(1342,4908912639373555927299068930474130),(1343,9298244509318174744777),(1344,1121502422638190752),(1345,534854176828936409132123234440),(1346,121510733349021),(1347,1085473625417687185),(1348,1121502422705299632),(1349,37782916796576829731733536),(1350,111829918476942290041921591),(1351,8929061901822569136274),(1352,9187564032779745624237),(1353,1121523315976560841),(1354,1085494517749383337),(1355,136903761952921),(1356,9298280542513307295960),(1357,76171514204273961841959128),(1358,9298280542513911234761),(1359,8892389116998885998797),(1360,1121523865061171353),(1361,11806479192865622130720),(1362,11806479192865622065184),(1363,1139547610493149365),(1364,1135044011537080521),(1365,9187573047676252905653),(1366,1121520016233603229),(1367,1121523865061089449),(1368,72845344589573134576918664),(1369,65288746528717261354746001),(1370,66496823744058005826723980),(1371,623997044361407791259610415304),(1372,309514329630174497402702397472),(1373,842273747646120104),(1374,5050921700596626533153960816468146),(1375,132502963200081),(1376,8892393620597372199057),(1377,5050916748228279694518374927654944),(1378,9298244509318174679241),(1379,106115557032093),(1380,1121530462130856089),(1381,53199119357155448965939336),(1382,869297544769167533),(1383,76171514199765411257778348),(1384,1044962122311327951),(1385,15200680130468276559932),(1386,64383048328715367900954771),(1387,14020088512500852293692),(1388,36574286124867380446691360),(1389,1121502422705299616),(1390,1094493471136735379),(1391,9298244509318241714379),(1392,9187564043225576104141),(1393,1058460275534569670),(1394,76171514199766512648708300),(1395,1085495067505270953),(1396,1117015867454570701),(1397,106114617417881),(1398,9150634522432981614804),(1399,1040432681274490926),(1400,1013428676904624273),(1401,9187568552321285021865),(1402,121510196502728),(1403,9187564043226314367183),(1404,1040455772629557383),(1405,1044962121035858055),(1406,1044962121035997319),(1407,1089990971155439762),(1408,1040450275608486035),(1409,1040449725315375251),(1410,41377130308686209539849217613772472488),(1411,134702590951592),(1412,1670883296013762582),(1413,136904768463029),(1414,1121523315305160857),(1415,100067437764751),(1416,130306356682952),(1417,581901340000755290431814746247),(1418,12618090910408166268950),(1419,12618090910408166268998),(1420,27808651550416138681237526),(1421,27808651491857247890653213),(1422,134705007132872),(1423,15705161775),(1424,1139547610023592096),(1425,8892375600151817486536),(1426,2332704912893443004169322554933273),(1427,869298093920878737),(1428,1121528813870399686),(1429,1121520016837714127),(1430,75264524637605818181296335),(1431,9187582063123053093072),(1432,869298644482097320),(1433,1135041812513890484),(1434,132504104607790),(1435,123708548259985),(1436,968386083560824967),(1437,111611974123661),(1438,12765561280206010277917),(1439,116009685147786),(1440,972895730905047175),(1441,128656686366774),(1442,1013428677374443677),(1443,1058459725644292241),(1444,29319808829438023770046493),(1445,1040428282691068039),(1446,123158188490785),(1447,1085463729074946190),(1448,932356186829086859),(1449,981904030141407378),(1450,8486322025257252274310),(1451,896312544523829383),(1452,9187564045425740357849),(1453,1044962122311000233),(1454,1085496716772638891),(1455,8634058125027579117706),(1456,1013430876330262673),(1457,106114214731921),(1458,9334921792243121725585),(1459,106115020071065),(1460,8117409665079062012051),(1461,1049465169229701254),(1462,1040428282691272873),(1463,106115557187752),(1464,1139543210836074669),(1465,1085463728604979342),(1466,10403111055),(1467,8633913987295756763182),(1468,85771571437601),(1469,1794162),(1470,1794154),(1471,968388282986668167),(1472,96768164479022),(1473,113811198722191),(1474,113809252540462),(1475,972895730300936330),(1476,1085494517279613073),(1477,65289927079803932852248712),(1478,8265082710607321956496),(1479,8265010643115799937057),(1480,1040432681274695830),(1481,623994626325278580724026777756),(1482,968391031765778567),(1483,1040455773166624934),(1484,1121529913448865973),(1485,69823804979453883109982342),(1486,1139534415615697111),(1487,1121523862913589427),(1488,72846045642424522569351201),(1489,72543814313632103021019278),(1490,11437499272096421175334),(1491,1085473625619234989),(1492,9298244509318174343337),(1493,1013428127618302105),(1494,614076596982460083579682824349),(1495,136355147006072),(1496,96718677547955175890878481),(1497,1121528813870399654),(1498,8302030247448095752349),(1499,1022436975872401546),(1500,5132029055486026288220689879654604),(1501,579425459774628592790428836040),(1502,85771571175457),(1503,9187491972986416201912),(1504,1035947225669755014),(1505,1121528814205796553),(1506,138553095626845),(1507,12987070831177165439005),(1508,1103505617925578959),(1509,105563586043937),(1510,584378731421040985658298343599),(1511,869297544232239264),(1512,56826413423925238221193362),(1513,8892344072201887555617),(1514,851283145722814630),(1515,37783396492986989851140125),(1516,1040432681274703918),(1517,1094503917571063974),(1518,37783212025546253091168285),(1519,1053944579802652841),(1520,995415378779332754),(1521,6862977020473640075402),(1522,9335169526511208620205),(1523,616567288468577138173910843565),(1524,1085495068646342832),(1525,109413756493959),(1526,833266548525547670),(1527,8265123232005697019962),(1528,7674777880953391005831),(1529,73450730012249808406995078),(1530,6752310067928769839190),(1531,74962256293718160435437736),(1532,98967926202513),(1533,8855450582408893153424),(1534,56826413423925238221193367),(1535,435806883542358030672054009992),(1536,9187564039927309656240),(1537,995390085313699978),(1538,1135028616763613340),(1539,623994626140594960057253593254),(1540,1040455770549117063),(1541,11621863147636018077725),(1542,96217066512527),(1543,127558852501670),(1544,2072690),(1545,123709286916241),(1546,96768768532615),(1547,130304208887976),(1548,111611974221965),(1549,132503232192687),(1550,1062978720112394410),(1551,12282290283),(1552,1080992019110371495),(1553,9187577558973266985127),(1554,1008923428546789520),(1555,65289410557456870878118033),(1556,1121528814205984944),(1557,1139534415615172753),(1558,1916975),(1559,1085491220020134100),(1560,16712098025),(1561,1917031),(1562,8597218666330316988586),(1563,76171514204273961841918163),(1564,129204227498030),(1565,66496823744058005491163275),(1566,138554170458236),(1567,2072750),(1568,131957033476281),(1569,1425515),(1570,131955825459350),(1571,1121523315976298665),(1572,981896331680506002),(1573,9187564045425672847533),(1574,1013423729169260689),(1575,1990896),(1576,9187347846252058771629),(1577,1121515066753458342),(1578,9335151509361906786461),(1579,34760011924705551143452694),(1580,1040445877024596103),(1581,8929061902373466005673),(1582,1121523865061171383),(1583,9187564043223428407462),(1584,869295344739156113),(1585,73146875099735434166681735),(1586,101167351849095),(1587,1139516820946280621),(1588,96768768655499),(1589,8929061902373466046630),(1590,869295894897729693),(1591,106113677893728),(1592,599232802376341099175820443793),(1593,1085491218744606873),(1594,1925234),(1595,34760233285634986286137366),(1596,128104850071694),(1597,8634058125027780444298),(1598,9298280541963685331113),(1599,1121514518809747640),(1600,123158188392481),(1601,1103514964244193426),(1602,9187451438390478045365),(1603,1013428127618662560),(1604,65288783476248604570755208),(1605,1008925627905581208),(1606,1121528814205788361),(1607,8892389088408227872910),(1608,37783211921949165929889821),(1609,74960522106096258035064984),(1610,128106460790951),(1611,936862535235281035),(1612,9334921796642242134184),(1613,1121528813467541680),(1614,123705595469969),(1615,8744810635517526139046),(1616,130305752514731),(1617,933978),(1618,869298094457921712),(1619,8523409190179753369745),(1620,9187577550725185020087),(1621,968375087236817043),(1622,343044673616602386927390417769985681703068),(1623,1425521),(1624,15704973479),(1625,1139543210835968173),(1626,8929061901823307538601),(1627,101716906614955),(1628,8523413690482456576143),(1629,117657945956491),(1630,8523382168583599734931),(1631,1121528813870252205),(1632,9187491977930661314694),(1633,75264635363083714307678375),(1634,66800863101481375130353800),(1635,75264635363083714307678358),(1636,96768768565387),(1637,16242204843),(1638,9150666051479267508390),(1639,4239479217460481894408915371786376),(1640,106113677393936),(1641,1085494515534741673),(1642,4482848325663525781442146834940040),(1643,1925210),(1644,936862535235526801),(1645,1040445325121503367),(1646,932341339932188806),(1647,828762948898177171),(1648,11585046203638290464813),(1649,12618554794363924963398),(1650,66498631664601462463430801),(1651,127557845917879),(1652,8671005660219421343883),(1653,16309338339),(1654,62871780292669494613074056),(1655,8670811988390866698375),(1656,9150688575523980214422),(1657,7600851288121161212048),(1658,1058442681200779430),(1659,1085473625417834557),(1660,842269349196734603),(1661,8892272009660383592600),(1662,9187564022332975931565),(1663,16242204859),(1664,932341341542989970),(1665,8154447287659701821638),(1666,963879731866034322),(1667,1135041812513841332),(1668,7121294495598079500455),(1669,1121531011685253288),(1670,309521584070549423609117614102),(1671,1040455772025577647),(1672,810742501195522185),(1673,1925178),(1674,9187564043226247192749),(1675,1532018),(1676,139104395559032),(1677,6899911046515666509959),(1678,4868315633421302453559258541834374),(1679,1040432681274704047),(1680,842273747109200022),(1681,120960776274016),(1682,103367622207080622914215958),(1683,1966159),(1684,1085481873164337325),(1685,6936818046012461760659),(1686,118209782145048),(1687,968375087236792467),(1688,1040432681274720431),(1689,114363102224523),(1690,13688047119174080364604),(1691,1085495068646301872),(1692,16980508846),(1693,74055635715979087561023695),(1694,1884273),(1695,1990762),(1696,933994),(1697,9187577559523358728417),(1698,9298280542513306992820),(1699,74961702814824861019668632),(1700,1013416030842986649),(1701,11437499272096421175318),(1702,15705358383),(1703,75264524660117768534352077),(1704,75264524642109965081100456),(1705,1139534415280013472),(1706,1013428677642551441),(1707,932341891634380939),(1708,1040450275608486038),(1709,96768767647783),(1710,1139543211977146528),(1711,1121530463808970936),(1712,7674777888649905578151),(1713,1121530462734844057),(1714,1085497267669303441),(1715,1085495068646047889),(1716,1013428677307007121),(1717,309521583664748076135027572765),(1718,5111783787106199787650937825910988),(1719,869295894897623185),(1720,8892199941622327533721),(1721,1121529912375124149),(1722,1013429227197423769),(1723,1085473625216540847),(1724,995409880751382726),(1725,284755528844462396549617623062),(1726,8892344072755133939872),(1727,12654984380961251581974),(1728,1013430876934668495),(1729,16107659438),(1730,1121528813467697312),(1731,123709823328401),(1732,11843327642267988451354),(1733,130306960687304),(1734,1085491219214500000),(1735,1080992019110371496),(1736,1121520016233693344),(1737,56826413324833400558870668),(1738,9335174032310597722319),(1739,1139543212648169648),(1740,1013430876330533009),(1741,132505983983792),(1742,123709823778905),(1743,1121528812594897041),(1744,72845455256526777952116878),(1745,623997044361407791257462661287),(1746,8633913992795529773222),(1747,62871263855890825760309384),(1748,75264635295529717749399686),(1749,9187568539678109270162),(1750,103916131229862),(1751,138553499271261),(1752,7121289988149154676881),(1753,1013424279059169433),(1754,1085494517682217105),(1755,792727003308638254),(1756,67706930240855147390500897),(1757,1990862),(1758,1121528813870096557),(1759,932341341542989959),(1760,123159127523375),(1761,73148535450834849361936523),(1762,1966127),(1763,75264635291046463315312792),(1764,1121528812259319953),(1765,7637875395503328444557),(1766,842269349196734606),(1767,1121530462130839705),(1768,833266547921584281),(1769,100615582834826),(1770,1085481872895901865),(1771,8265136755452319170704),(1772,1687599),(1773,8043708243427744768027),(1774,1139543209829400749),(1775,1121528813870317752),(1776,69520355917831526730317998),(1777,1013416031379906705),(1778,133606770761902),(1779,72845418363038630533013646),(1780,8707655931444491026493),(1781,66498483964537087903039633),(1782,12617969311017995788313),(1783,66196547657538609962229900),(1784,55617266144289887205113992),(1785,1080987068824739887),(1786,76472675473257231524511897),(1787,1544936613016643447204419362015669195183458639222794281106),(1788,70729023460508926341406892),(1789,1121529912375025817),(1790,113643491624268673533354039),(1793,75263491412736369298186390),(1794,66498779238544706291048588),(1795,75264524660127114047447193),(1796,111829881506892948957519927),(1797,9298244509318241558704),(1799,41875144472763757057525538908229812372),(1800,707145415577936006),(1804,11437819058456290058278),(1805,869298093987930257),(1806,8892199941072773062816),(1807,1085473625417654417),(1809,869297544030847121),(1810,1884207),(1811,869295894427836569),(1813,83569393803297),(1815,9150512885652569923662),(1816,9150422813660022513722),(1820,83569393999959),(1821,9298122867041077305433),(1822,72846488427326089379152024),(1825,1085473625350676640),(1826,8929075414271926919334),(1830,1085473625686122641),(1832,1085495066498629805),(1833,9298244509318174482601),(1835,8117553796212875042955),(1836,76171514204269011489185942)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2481674,get4 s2481674 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2481674 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x25846738bc11095 0x37dc46286fe9783 0x2f046978d1d19ce 0x1994147860715b6) (w 0x6bc6618219043a 0x714167801b0546 0x3472332c23b0482 0x337237fca75003a)) (q (w 0x2b6c62986ff002a 0x261c7228c6b016a 0x9040e282cf0cca 0x151c5cb8d048ccb) (w 0x2a9c08583950abe 0x31ac05a8adb18a6 0x71416789871c8a 0x1a122afc6310a52))) (q (q (w 0x19942af8cc30c0a 0x157e11d81c5059e 0x261c66186010d09 0x8ec11a855f14b6) (w 0xb3c2f5876d097e 0x347467344bf838a 0xd841d383e50a76 0xf8a2afc01b0012)) (q (w 0x158a1dfc3e5077e 0x14ec67384ab02fe 0x157c07580e1077e 0x17fc2f48a9306c2) (w 0x18e43178637038a 0x18a429c8a2e81d7 0xb3c31c80eb144a 0x3ae1518765038a)))) (q (q (q (w 0x2894314853b14e9 0x2cca2afc1c5059e 0x2f7446845639a72 0x1fac3af880f0f5e) (w 0x1e1c31e85ab0f16 0x180c223817f1442 0xf8c1df8361082e 0x158c67385530a76)) (q (w 0x2b6c075855f0bea 0x14ac0cd8205048e 0x714167829d037e 0x1faa2b1c2a30eca) (w 0x204c468863d17ba 0x1e1c3af880f0f5e 0x17fc51085e98b56 0x17d41df8361088e))) (q (q (w 0x339c51285530a76 0xcac196852b0eca 0x17ae0e282cf069a 0x126c2af80eb0c21) (w 0x17ac1a6832d030e 0x158c1a981ab0336 0x1043b981c5059e 0x31bc19b40eb8eca)) (q (w 0x308c0ca86530357 0xd4c1a680eb13e6 0x1040e282cf0ac6 0x2922075c2a30eca) (w 0x71416782570abe 0x21c6cc4257832e 0x16ac3fa818707fe 0x3ac0cb81b704ae))))) (q (q (q (q (w 0x21e00d87650082 0x194c1a981950355 0x37844ec89f31846 0x6c3b28041059e) (w 0x2f2451040eb8546 0x33046d48cbb112a 0x1c027877311aa 0x6ae00d82cf00fa)) (q (w 0x3784611828f01d5 0x1d9402082cf0356 0x22456d40eb8546 0x10466841ab9512) (w 0x145c3b942578106 0x264c04683dd0d66 0x28941ca853b04ae 0x65c0db828f1616))) (q (q (w 0x6ac00d87650082 0x2360e2808701d6 0x334463086f106a5 0x3ac04181ab011a) (w 0x1040e282cf010e 0x7442540838eca 0x28946d4849b18ca 0xb3c37b8087921e)) (q (w 0x20c0e28987016a 0xb3c04340838eca 0x21e3b980b5038a 0x71424885ed08e1) (w 0xd4c0df8a48811b 0x28942fa85e8816b 0x2d446d817f0a22 0x6cc295808d0eca)))) (q (q (q (w 0x18dc6d18e590a76 0xab43c386310552 0x2360e282cf0106 0x61c1ff8a1b11b9) (w 0x39642a9853b011a 0x1e1c31886371b46 0xb3c04182a9055a 0x1d940208773038a)) (q (w 0x261a041c4bf0eda 0x99c6b98b991842 0x261c04382ac811b 0x1060e28041059e) (w 0x25346af85cf14f9 0xa8c1328267050a 0x11a446d4087859e 0x2d64a9810b01e2))) (q (q (w 0x1f41f0857915bd 0x254c51180b5000e 0x6c3238d5f0c0e 0x21c154829d141e) (w 0x27ca043c2cf04a6 0x2a24140828f1abe 0xb8a043c2cf010e 0x319431b863907e6)) (q (w 0x83435e8b050bae 0x2a240cd8e511b7a 0xd4a05aca19059e 0x2d40438adb11fa) (w 0x1d9402081c5059e 0x1bac50440418106 0x18dc63e4087836e 0x10412781c505be)))))) (q (q (q (q (q (w 0x21a444c40418106 0xff444987830a2e 0x10427b81c4816b 0x2862020c76d0106) (w 0x390c56d835311fa 0xb3c0e240eb859e 0x6ae6338c98830f 0xdfc67d8cd90315)) (q (w 0xaa42ab8a250216 0x2c2c1478327035a 0xd4c4608dad1aee 0x71412181871a3e) (w 0x6fe6188642836f 0x115452080b30245 0x341c308865d098e 0x2a5c51281bf0c72))) (q (q (w 0xd5c1f983d9183a 0x1dc03d85d71c7a 0x39440ff895f041a 0x7140db819b18da) (w 0xd4c68f88c10356 0xbe20dbc243030e 0x6540d18df90c6e 0x61c46081b7032e)) (q (w 0x163c6fc41b78486 0x6fe12181970d6a 0xd74489838b1959 0x34dc2c88ca90ac2) (w 0x190a12bc3fd0bae 0x24a46008a25157a 0x35dc14782570a4a 0x8340df81ab0336)))) (q (q (q (w 0xff469b817f0bae 0x23041a98d1f036e 0x104121876d030e 0x20e31a80418106) (w 0x1ffa0c3cdf30ec9 0x2b3413182a7035e 0x71416781870c7e 0x2ada041c0410106)) (q (w 0x33046d580f118fe 0x181c10c86411a56 0xc64652808d0c0a 0x330c0d681af0336) (w 0x21c40f182a70346 0x71416788d5159a 0x1046c180830082 0x2360f182ac8107))) (q (q (w 0x1020c3c2cf130e 0x42c22641ab8c76 0x357c5948ac51982 0xa7429489a50c8e) (w 0xc64652863f1182 0xaa40d58af30336 0x61c67e82631a36 0x1041678a8109ee)) (q (w 0x14b2020c1c50106 0x288421189530c26 0x8fc0cd408386e6 0x6ae23d8506830f) (w 0x1762046c08d054d 0x122c13d41b78ab2 0x325c46d41bf87aa 0x95e0d4808683c7))))) (q (q (q (q (w 0x93612682dd06a9 0x201a132cbbd0ed5 0xd7c54f429d87aa 0xb8e27b87bc8547) (w 0x932007c3f7001d 0xb1c2c6424d8302 0xb4612882d085f3 0x1e021abc35b1671)) (q (w 0x18d445e437f87aa 0x7ae0c181ea87b3 0x298a018c1c10061 0x12c15f444d86b6) (w 0x78e00181e2857f 0x74a016c35d0059 0x165c42f41d382ea 0x157e1ae89aa897f))) (q (q (w 0x271201ac1950069 0x14e42c345638bde 0x2d3c0278c1d0ba6 0x8e40f082210b26) (w 0x16362aa89fe8a73 0x2f9a01bc615006d 0xc15f458f8332 0xb6206802c857f)) (q (w 0xd22afc35f0abd 0xdcc2b14035846e 0x17a611d868c8ac7 0x2b622f5c54d159d) (w 0x1dcc3be85ed88f6 0x18164ad87668bdf 0x190e40d8b1107c1 0x1d92323c17f0a29)))) (q (q (q (w 0x2d3c3b246539bf2 0x8d44af83508cbb 0x1df420e89448ccb 0x68c3b2468d8ee2) (w 0x1ad666585468347 0x1d92375cd270081 0x2cc454446f18b6e 0x230237fc1c518a2)) (q (w 0xb3c04686eb1a12 0x1e064b5875f838a 0x2e322f5cdbd0bd5 0x175c2c383b1080e) (w 0x155c2c981e10a72 0x1041ea8d450336 0x149c16f863d09ee 0x1bac1218d1f0c6e))) (q (q (w 0x71416786f70eca 0x1041ea819903e6 0x1bdc3b282431a3e 0xec637581c5059e) (w 0xaa437b8bf50ec9 0x193229cc1c5059e 0x1e243bf88f10d8a 0xd7c2d086370c7a)) (q (w 0x162429c84590956 0x62c037808b0bae 0x289406c84790216 0x2c2c14782a90aae) (w 0x13dc02083371aee 0xd4c46083051a3e 0x1e0437b87650486 0xec437581c5059e))))))) (q (q (q (q (q (q (w 0xc9c2f4819a8217 0xf54632810b150e 0x1bdc3b288c10082 0xec40e282cf0dd6) (w 0x66c47d8b0a8217 0xf541d8810b1222 0x1bdc3b288c10082 0x42e0e282cf0dd6)) (q (w 0x14444cb85ff1449 0x9d40cd820d0bae 0x1d7c460810b1aee 0xb3c375824306a6) (w 0x100c1b34275838a 0x330407889f1142a 0x1fc00382750552 0x378c64d8d1f0bd2))) (q (q (w 0x1bac02083d50486 0xb3c632810b11aa 0x3ac0e24275838a 0x90c37840eb8dd6) (w 0x2d3a193c6eb0082 0x2a240ff86eb04ea 0x1bc41d8c1c5064e 0x98a020c041066e)) (q (w 0x71437584f719fa 0x13dc140817f0082 0x42c07583271512 0x1762020c1c50dd6) (w 0x3ac3758c5d0a22 0x98e0e283270216 0x14440038b5d03e1 0xa3c1118a251b52)))) (q (q (q (w 0x1af437f819b04ea 0x3ac37582630ab2 0x6c1938a890216 0xb3c02082a9054e) (w 0xec44f940eb838a 0x1042f580eb032a 0x1bac27b83271512 0xd9a020c1c5059e)) (q (w 0x1cf2075c007053e 0x142423e8e3b0996 0x1ea2085c4590a16 0x256443b41c58a3e) (w 0x504022815c84c7 0x383c0ab4045828a 0x9d60bb88a68283 0x1da43bf81bb0ed5))) (q (q (w 0x7840dc428f8ee2 0xb3e0258144853f 0xc9e002800700fd 0xd9e0af81591699) (w 0x1e321d8c6050ef9 0xe1c209439b8736 0x147e15b8aa28807 0x14e63b587d90ef1)) (q (w 0x38c08e428f851e 0x1af64188b8a8bd3 0x2fa362c4cb0fa9 0xb6c45846eb81c6) (w 0x11602281568def 0xd1a362c6c50f8d 0x110237fc99d16ce 0x7a468044418616))))) (q (q (q (q (w 0x34c40d780e1143e 0xff4699475f9722 0x3c58e85128f03 0xff41518d4316b2) (w 0x96c45542a38a9a 0x177428e85270bce 0xbe0178a828a4f 0x2c8a3c1ca971541)) (q (w 0x1ca23c5c44b1032 0x5a43ac87bb02ce 0x5a611f81b682cf 0x6de39882c10ef9) (w 0xda44a9861312f1 0xc7c19281628c27 0x23944298220864b 0x1ca60e081cf180e))) (q (q (w 0x1e3617681950426 0x16cc3ba8a9511c9 0xa43c68127010a 0x166c5a680c5026a) (w 0x21603b876d02be 0x69404282fb0445 0x1e365fc86350c7e 0x1cc03780850011)) (q (w 0x33140ab40858c7e 0x89409a80c50382 0x2fe4014809f034a 0x2d343c680850383) (w 0x57c5fc859b0c6a 0x6540e08bfe810b 0x2fe40d280070052 0x70403b88f48383)))) (q (q (q (w 0x327419c41c18c7e 0x2142cd81950382 0x23d2042c63502be 0x190451883b3189a) (w 0x57c0038b2702c6 0xce61a8816e8383 0x1dcc0b7831d02c9 0x378c394819a8f1b)) (q (w 0x84c18c831b0482 0x69c14642ed85da 0x2fe45ea879f0c7e 0x1e3417681630642) (w 0x70419c42ed864a 0xa345a588ff0012 0x54a0e0c2ed02be 0x79402d83030506))) (q (q (w 0x91447242ed8272 0x70631f81c1064b 0x90419cc59b179d 0x15162a28c4c8e53) (w 0x1dc6e68c190139 0x2d342c583ff189a 0x1e360af81c10e52 0x2160e081970109)) (q (w 0x1e340f58245116d 0x57c0e08729169a 0x1ca60628d9283d7 0x2fe40cd81a500c6) (w 0x285c34741a58f3e 0x1ddc5b489ad11ea 0x20640ab478d8332 0x3054111811f0602)))))) (q (q (q (q (q (w 0x24039802314d2 0xbb4066863f0f1a 0x70431f81a5064a 0x2140f5879f02be) (w 0x103c2af40858c6a 0x321c4bf83ff1826 0x15b417941a59462 0x1d3439d81c18622)) (q (w 0x7ae2898b450992 0x16d43b28bcd0519 0x144c4fa83c10e02 0x282c14642ed8eea) (w 0x1dea176c2ed0922 0xec4e743ff933e 0x53425b841f0772 0x19dc36986f90bce))) (q (q (w 0x1a8c3508535033e 0x1cec18886e51186 0x159431f876904ba 0x1dc431582b1051a) (w 0x2d144b984510e9a 0xffc2ee8a9d06c2 0xdfc264815f0efe 0xbb44c1851310e6)) (q (w 0xee3ba83d50ece 0x2e0a0cfcc1b13a5 0xbb64f783e11956 0xb2417683a5177d) (w 0x1dd42e6803b033e 0x67e597865e8077 0x26ea0f5c1eb0ed1 0x17ca176c5d10caa)))) (q (q (q (w 0x2b7413781f90c46 0x10bc165852503f6 0x310a0fccadd04de 0x7e63bb81f91706) (w 0x1dac3a681631351 0xdfe2a2816283f7 0x9b43c58aaf0335 0xee66278a650a9a)) (q (w 0x107e2a6878b1535 0x8b435486d5116d 0x129440c876f02c6 0x1dc426484790922) (w 0x1043b5831712e6 0x1dec3bf8a670e9a 0x22641dc841f0ef2 0x222438a85de845b))) (q (q (w 0x7ec35486ab0d3a 0x1da463582b105aa 0x1d940d7863f18a6 0x1043a688e50b56) (w 0x107c11687790ef6 0x299c4b987710772 0x7ea116c8990efe 0xee63b587310582)) (q (w 0x1c943b2822b1105 0x10546538b9102be 0x8ae020876b01d2 0x15bc290868304bd) (w 0x12d425985e10152 0x1dc420e868d17ae 0x8ac3b740a98efa 0x1dc415882bd0152))))) (q (q (q (q (w 0x1c7c44482950a56 0xc5c3be8ad70e26 0x1de2054c0410ed6 0x8a42e28bbd1ace) (w 0x186419e833f0a92 0x20a41dc80a90457 0x2b5c38e87190d62 0x1043b58317127a)) (q (w 0x2a63be877f0e9a 0x347c69882671835 0x313c1588c4304bf 0x8b4054877b1a7e) (w 0x13244b9889914ce 0x97c1638c1a857b 0xff43b2863b126a 0x18dc6dd8c1f0b62))) (q (q (w 0x2a43bd8d3f189e 0x25cc44c8a67045a 0x2c6c3b444158992 0x19342b385690c76) (w 0x10540fd86ab0e2a 0x2a43bd8d3f057a 0x1043b58317045a 0x1dfc4b987710992)) (q (w 0x2a6533874d1132 0x1a74444871503d5 0x1aac31d847903d7 0x2ef419e8a350d52) (w 0xf0438088230452 0xff44b98771079a 0xc5c62785b10eca 0x299c44c877f0e9a)))) (q (q (q (w 0x1aa40f586aa83f7 0x112c5e989a90c76 0x1df41d881fb06c2 0x1d343b883fd146e) (w 0x22643bf863714ce 0x2a469f833b189e 0x7ae31b88f512e6 0x1c0449a8c951321)) (q (w 0x36ec2d887650486 0x18ec6dd83fd1376 0x34fc054889912e6 0x313c0f5876b0c6e) (w 0x50c44a843083d7 0x7ee4b9844515ea 0x258a116c4911441 0xc4439d8b3d111a))) (q (q (w 0x58c2528d68857b 0x1da219dc15f177a 0x1dbc31f841d057a 0x2112116c74d045a) (w 0x1df468982bd84ba 0x1dc426481fb045a 0x1d9c533874d12e6 0x1dfc05481eb0ef6)) (q (w 0x8b647288b71132 0x10561218d370b15 0x61420e87170e61 0x7ec51088730ede) (w 0x10543b285b70eda 0x186423c876b0a92 0x1da449e861b0456 0x1d340548767057a)))))))) (q (q (q (q (q (q (q (w 0x1ac44b9877114ce 0x2b5c38c88290e3a 0x107c3be84c90ef6 0x22643bf822d03d6) (w 0x61470e835283f7 0xac41d882b90e62 0x1d9220ac77d0ece 0xd44186c243061a)) (q (w 0x15242c489368a6b 0x1c5a2a2c5d90bae 0xc342a24567883a 0xc5c3b585350a1e) (w 0x1da420a81fb060a 0x107c3be893d057a 0x1d9c0f5877b045a 0x25cc3b884c90152))) (q (q (w 0x299c3a688990efe 0x7ae12185cc8153 0x1dfc264850f0a8a 0x24f43be80a90eea) (w 0x23ba0fdc77b1132 0x264c17481cf1a6e 0x1dd40fd81eb06a6 0x1df439882b90152)) (q (w 0x58c64841eb8ece 0x1b7a0fdc74d0ed6 0x1cc415c81fb03d6 0x1dd43bf8a670992) (w 0x226449e877d0152 0x27aa0f5c7670ef6 0x35240cd41fb830a 0x292c0fd83190e22)))) (q (q (q (w 0x21cc47741fb830a 0x290c648847902be 0x1de420a81fb0ed6 0xaf43b481eb0b4e) (w 0x25cc3b884c90ece 0x1dd4533874d0efe 0x226449e877d0152 0x374c09141eb8ef6)) (q (w 0x34dc2b081d103ae 0x114c5e988830452 0x11341588361136a 0x1ac441483b90456) (w 0x1c7438c87650ef2 0x2b5c2da88ef0b4e 0x7ac020876b062e 0x1dc4264877d127a))) (q (q (w 0x1d3444c877f12e6 0x2a43ba877b14ce 0x7ee16a8d6283d7 0xa32115c0a91005) (w 0xff401d422d8152 0xee054822d11de 0x23ba0f5c22b03d6 0x362c4bd422b8152)) (q (w 0x2a411583fd1436 0x18dc371422b8076 0x2a401d897b079a 0x8ac0f5850f1132) (w 0x2a60f58c4f0077 0xb744da802f1131 0x13ac27384ef032e 0x8ae6ec8764805f))))) (q (q (q (q (w 0x1d92116c63111c9 0x8e41fe830d963e 0xc5e2898631045a 0x28ca18cc7cf0ec9) (w 0xe2c31882ed108e 0x137c44c8a7b14a6 0xc5e317831709ce 0x47a1c5c3090e99)) (q (w 0x27a1dcc1250512 0xc243db406b80d6 0x14cc39e44158eaa 0x11363eb87b90fda) (w 0x1c82273c47910ed 0xfc44a83e3009e 0x2fe07980be807f 0x107458a88cb1679))) (q (q (w 0x143e0028bf281e7 0x26ba299c5dd1539 0x353a29acc290792 0x2cdc4b9456986be) (w 0x7460e883988adb 0x2d421ccc2d509ad 0x17dc54644d7875e 0x162e020876a8adf)) (q (w 0x33ba2e2c04102dd 0x33fc57c45e780f6 0xe5443946778c76 0x32022aec55d0ac2) (w 0x2cac28a46838082 0x265439246df89d2 0x19de33b834a8dc7 0x2d7c00e82ff055d)))) (q (q (q (w 0x19dc03d81ad0bce 0x2aea17fc6410006 0xabe15682af039e 0x66a2f3c63b19fd) (w 0x6b400182ff17c6 0x22d43b9467780f6 0x1d12388c7890e0e 0x1c5e38887750b4e)) (q (w 0x35459d8dcb00d1 0x255c19a8a270e2e 0x2bf45f585fd031e 0x71c11f8cb5047a) (w 0x162c02086770396 0xbfc4a48be3000a 0x6b411282290006 0xa9a06ac5c500f6))) (q (q (w 0x6b406a82c9173e 0x25c04881528397 0x314c57c8d8e8123 0x96404883df0b06) (w 0x1ec1128dbf0082 0xa0c5f58dad032e 0x25e0d682c9054e 0x25c5b98dc71309)) (q (w 0xa146d68be30082 0x255c51382a70506 0x1ec0d6894917d6 0xbfc00180d50592) (w 0x1c4471c8772812f 0x1dbc2c581cb012e 0x255c2e282250452 0x252406a82c917d6)))))) (q (q (q (q (q (w 0x1ec00181ad05fe 0xbfc03d89490c62 0x6b41cc8003035a 0xf1c1e089e2812f) (w 0x18ac22a836081ab 0xefc54b81230722 0x25c16a80e5010e 0x7c0d481b3002e)) (q (w 0x2bf2009c3990026 0x1ebc3d581978a9a 0x1c2a0e5c5ab0b6a 0xddc4ab819700f6) (w 0x8f657c86390a52 0x268c53785630ba9 0xf9212cc1b30006 0xecc4c8841700ea))) (q (q (w 0xc00984ab06be 0x96457e855306ee 0x3792141c197047a 0x65c6208af9198e) (w 0x246c00a8afd0c3e 0x6cc5ed82831656 0x379457c428386ee 0x65c11e8259012e)) (q (w 0x144c06a89908723 0xf9403d8de481ab 0xe4406a83f10766 0xddc0d98bdb0506) (w 0x65c11e800315f2 0x784629819a81ab 0x2bf42aa81b31b7e 0x1c2c57c80d50a52)))) (q (q (q (w 0x1c2a0d9c1971656 0x9640d981e1812e 0x7820d9c197047a 0x65e0cb823d04b2) (w 0x78622881fb0311 0x260c50d8513168a 0x65c5718c5906c2 0x154c06a85290366)) (q (w 0x1041bb8afd15f2 0xb5407282a881ab 0x1416a8d63121e 0x6ce002890e832f) (w 0xaaa0fdc14317e1 0x6cc0fd8015002e 0x6432541b38bfe 0x2eea00cc51900ea))) (q (q (w 0x2c4c0fdc00318f6 0x188c31085130032 0x1042ff81430366 0x1e1200cc19701aa) (w 0x2fac312894915be 0xf8c4f18513003e 0x354589862f03f6 0x353200fc1430006)) (q (w 0x1d9406a84a1141a 0x1e120d9c01f00f6 0x144c0c48a670aae 0x1ec0d986270a32) (w 0x1040a1801f00ea 0x7e00c819701aa 0x26344f486370765 0x7c1ae835f0936))))) (q (q (q (q (w 0x6600c80d50006 0x279a00fc00518c5 0x36fc00f89490b0a 0x626001807b035a) (w 0x1d942da80d50ee9 0x6600c8189032f 0x640c4c4911681 0x6431e87fe8033)) (q (w 0x35b20d9c2ff01aa 0x2cb44b4827b11d6 0xbfc00c81b30756 0x35402083d50312) (w 0x62600a89428033 0xb4c0438843151d 0x1d9417f800501aa 0x21e0c48019012e))) (q (q (w 0x62404382570559 0x21e00c809701aa 0xe8c57181f915fd 0x260413e89e30916) (w 0x21c5a080ed06ea 0x122c5a04087800a 0x1fc20d9c08707e6 0x11f436841f98b6a)) (q (w 0x20120fdc1f90ede 0x353439586311762 0x1ac420081cb0b6a 0x7ec0fc850b0dc2) (w 0x4c04b87650b8a 0x640d982ff0b16 0x4e04383e701aa 0x37a2043c0ed04f9)))) (q (q (q (w 0x3561a1833f0452 0x2454010809507c5 0x25c5a080ed06ea 0x6403d81ad044a) (w 0x2472009c1970026 0xdd442a884d14c2 0x2e540af802300ea 0xb1c6f8401981ca)) (q (w 0x47c2258ce4812b 0x81404d884d019e 0x12a204bcacb00c6 0x2acc01080cf06da) (w 0x25c0cd81a9004a 0x8c00c8b4d012a 0x1040af868300ea 0x1c6a00cc0e50026))) (q (q (w 0xc2ca402592a6 0x6600c85c4812b 0x25e00180791205 0xe9c02e8d3300ad) (w 0x333202ec0711396 0x7a0cbc53f039e 0x35d428a41a981ca 0x171c54541b38a2e)) (q (w 0x21e455141cb8b82 0x2e5c2e78d6083f3 0xd820fdc37315a2 0x124428c423d877e) (w 0x1564573862c84af 0x204c119872c84b3 0x8f61b9823c8467 0x2a3a141c88b0965))))))) (q (q (q (q (q (q (w 0xdec002801d1a42 0x12ca154cccb0d6a 0x36f461a42ab8da6 0xf6c201436d83fe) (w 0x22c31d85290a7a 0x7745258b4f0372 0x176449283c9032a 0x2f421bac0410ba6)) (q (w 0x5c03f83270096 0x77418d8221169e 0x66a00bc0410332 0x230218dcb6f1ae2) (w 0x394c0e78c3505f6 0xdd402083918636 0x2e9c18d4017802e 0x17ba18dcc7d05c2))) (q (q (w 0x12c43c4877b127a 0x1dec49e856a8733 0x18ec322877711a6 0x18ec1cc876e8747) (w 0xac4084811b1ab2 0x1040ee8acd186a 0xce40bb815f06ea 0x5c1c886450636)) (q (w 0x5e32283750082 0x2c02131c48504c5 0x17b456c876f08f2 0x132c13187470bee) (w 0xdcc10f8b5e8637 0x98c3984391972e 0x230415887730efa 0xdd42a4818b063a)))) (q (q (q (w 0x5e322815f002e 0x6e446081dd13a9 0x5c63e854d16de 0x5e32283750082) (w 0xd4c4c98a4b1391 0xc6c2d78e2e863b 0x1d0c39780091ad6 0x18ec3b9877d04c6)) (q (w 0x15244ea89291696 0x60447f8a0302be 0x73c18e82b1002e 0x30d218dc64506ea) (w 0xc6c0ee891f0a9a 0xc7400b81810082 0x7ca0c0c64506ea 0x2dbc7298c7900ee))) (q (q (w 0xc7400b81811182 0x69200bc64506ea 0x11ec5e3418182fa 0x14544d38982834b) (w 0xb0424289208637 0x35f4439417182e2 0xdd624285bc8583 0x15440d3823f0a81)) (q (w 0x5e12180168733 0xa6a1d5c2191249 0x1640ed43bf8572 0xbcc25b81f50072) (w 0x19d434f88c9029a 0x16623f8dec8073 0x6ca0a6c2db0525 0xe2428c41db830a))))) (q (q (q (q (w 0xa4e13f88aa83eb 0x100e1f2805516bd 0x166a20bc54d0cf9 0xe140de449b82ee) (w 0x6b40d78036870b 0x89464a83e28943 0x12ae65e80088953 0x14f2254c4a90bb1)) (q (w 0x26bc2a684b387b6 0x25fc1f88ae2896f 0x366c43f8a6687e3 0x26bc69b89048a83) (w 0x6146d945538a9a 0x15662e58c348aab 0x7c400480e11261 0x36f419a45638082))) (q (q (w 0x5240a38ad68ad7 0x382c6498924828f 0x184a0a4c0410486 0x33ac432459586ba) (w 0x171e1b9803e8b8b 0x284455145ed87fa 0x356c17745ef8616 0x1a6c33585fd974a)) (q (w 0x18c44b6461384ba 0x9143664621816a 0x18961988a3e8c47 0x116e280845b0969) (w 0xbba25ace2b0e7d 0x85612e8ba5042a 0x1fb2317c4df1771 0x118c20e873d08fe)))) (q (q (q (w 0x2e7453b446388c2 0x226424e447f9aba 0xbb224ecc731aba 0x22743384637872a) (w 0x304c25283968c73 0xff416043979aaa 0x18ee1fe83e08583 0xb6616c8b0b069d)) (q (w 0x6546ee8bad11b1 0xd3e27b80410332 0x285a325c28b0cbd 0xc74705467184a6) (w 0x143c3bd431d86a2 0x54c6018b688a1f 0x66409a83210192 0x99419c81608ceb))) (q (q (w 0x18ba19cc15f0cea 0x32fc523462f89d6 0x19de60280a88ceb 0x9940af8d69116d) (w 0x2a46c3467d969a 0x19f425182650d07 0x1a0a33ec163169a 0x9940af868398e6)) (q (w 0x19f65a6867d02c6 0x1a4646487150d21 0x1e3a0b4c1690ec9 0x1cda35ac0dd096a) (w 0x99c5fc44b5896a 0x1da2368cd311a3e 0x1c463b5877f10ba 0xf2c32d47178d62)))))) (q (q (q (q (q (w 0x196e144828702ba 0x33d238dcd0f0ec9 0x2a1472b47218472 0x1b1456c472b875a) (w 0x99c3bd46c58e1e 0x1806300877a84cf 0x1dea2f9c5f30ef5 0x177430545238a46)) (q (w 0x183e2ee860e8c17 0x14a2308c5dd0c21 0x17c43bd45298bba 0x9ce2ee82728be3) (w 0x1dea21bc5dd086d 0x10a43bd44238846 0x10c62ee84308853 0x10e221ac5dd0869))) (q (q (w 0x10bc3bd44398bba 0x9de2ee8276885f 0x1dea306c5dd0c19 0x9bc3bd45ff8bfe) (w 0x1c3e2ee895c84df 0x294a396c5dd1311 0x28a43bd472f8bba 0x1cee51e877a8e6f)) (q (w 0x29ea39fc5dd1551 0x177407a47458bba 0x1d1e2ee8a8e81eb 0x332a3c6c5dd1531) (w 0x17744e3478f8bba 0x1ebe6dd877a8f57 0x33c23decc4f0ef5 0x177469d47c78bba)))) (q (q (q (w 0x1f662ee8c5a8faf 0x1dea2eac5dd0ba9 0x17743e046898d12 0x1fae2ee8a708f83) (w 0xb7a3f8c5dd1029 0x177461b42df8bba 0x163e2ee858e8feb 0x31c2402c5dd1969)) (q (w 0x177468348078bba 0x1ec62ee87b0901f 0x1dea409cb990ef5 0x17746a2481594ca) (w 0x9b6136877a9047 0x2bfa041c0830ef5 0x17746e148438bba 0x211e2ee8c82908b))) (q (q (w 0x1dea429caab0ef5 0x17740f542cb8596 0x107e2ee841e83d7 0x6a200fc5dd003d) (w 0x177415441a98bba 0x97e12f877a8553 0x1dea2e2c5c50ef5 0x37ec3bd46758cea)) (q (w 0x1b46368877a90ab 0x361a2eec5dd0d89 0x17ac460456d8ada 0x10da2f5c4f70486) (w 0x90c18e46c597f6 0x11c4212872c863b 0x4bc26981c08ef7 0x217e60586e48383))))) (q (q (q (q (w 0x21963d185af0f59 0x1aa4438c89d1a95 0x21fe2458a0690f3 0x1fb2445c1af0551) (w 0x2492446c7e508f6 0x1041218c6916d6 0x20fc28448938006 0x326064815a907f)) (q (w 0x105a458c2b119ed 0x276a45ecbb30432 0xeac29f48c58b5e 0x327c2e5853e8757) (w 0x232e069815a9193 0x214a468c57b11e9 0xa32429c8150a4a 0x11e469148d38af6))) (q (q (w 0x1c1436c8617034a 0x1d343b784d30746 0x1dc468b877f127a 0x1df460b80c90672) (w 0x234c1c888bd1752 0xbec49285290a92 0x2418086411a2e 0x7c40f780770436)) (q (w 0xf4469983e113c6 0x26b42d083f30786 0x7be46882030af6 0x1a5c0a6867b0fd9) (w 0xbbc39e86a101a2 0x1e54184825d13ba 0x1e9c3ab87e50f72 0x2d24052850881a3)))) (q (q (q (w 0x1fe43e18761099a 0x22bc58b40a58f66 0x536266847b0356 0x1e5c09783090e65) (w 0x5343d488b30f76 0x19ec3348b16829b 0x1d643a9825d08f6 0x2940a687510e9e)) (q (w 0x1a6c5d240a5883a 0x2c5c3b386cb0f62 0x357c23c8a970562 0x59c06880a505c6) (w 0x26f43b782771196 0xf540ea8971035e 0x195432b86331822 0x14400385970c9e))) (q (q (w 0xf9c3218781008e 0x1341f283630802 0x6742e485051942 0x234469986a718d2) (w 0x7bc31a81ed03e2 0xbca052c57b0406 0x4bc18484cd107e 0x59c4fe875b12ca)) (q (w 0x18e407f40d18ed6 0x1d0c14d848501ff 0x536405879b0fe6 0x1d0440f80ff0535) (w 0x3640a685ad0f32 0x33c0af84710296 0x37e4060844f0892 0x306465815b02b2))))))))) (q (q (q (q (q (q (q (q (w 0x3443f485ad10ad 0x250422c81bf0182 0x1414634819d014a 0xf9c20085c90d4e) (w 0x34cc3c083e50c86 0xc0288047009a 0x165c0f881ed1942 0x18d431986570caa)) (q (w 0x80c2bd81d503de 0x34cc0f8404d91a2 0x167c2ce83c90c6a 0x15ec10188d1009a) (w 0x2b40a28158809b 0x18c431a8da4814b 0x197a068c7650183 0x13ac57440ff9032))) (q (q (w 0x5361028334828b 0x191a0d5c89b06a9 0x321a0dfc17f0912 0x6fc53384ed07ee) (w 0x2ed428a41bf82fe 0x8a42c4844083db 0x80e2e0864883df 0x9de35587150c91)) (q (w 0xbce0bf86df1559 0xf7a19cc4a314cd 0x285c64a85a10786 0x1dc11284010d9a) (w 0xf462068ac08747 0x219454689331a95 0xcc1258a1714ba 0x48409380d90022)))) (q (q (q (w 0xa540cc82e70ede 0x2c542264011832a 0x1a6444e86c90e06 0x7143a486b51a96) (w 0xa543b7815f0022 0x13042968b1e8023 0x59c3b2865f02a6 0x92c11c8205040e)) (q (w 0x23642cc8a5914ae 0xd74307835d02be 0x18cc2cc81990022 0x460af8d5d11b2) (w 0x29640e2c24b1901 0x57c46c859907ef 0x101c12585d6881b 0x183c1b08c5502ce))) (q (q (w 0x57c46c85990332 0x122662a8b4c889b 0x44206844d08aa 0x57c6ae88d90b32) (w 0x23642cc84888023 0x442fa815f1aba 0x23642cc8d5d07ee 0xbb432f401182be)) (q (w 0x31541998395071e 0xbb60cc870f0b32 0x112c0a2863706c1 0x265c57641459032) (w 0x57c46c8b4c871f 0x249c3918620872b 0xe541fe840f136a 0x174c5b8838f06be))))) (q (q (q (q (w 0xbb40a2865f040a 0x16640cc80110e1e 0x18d4318815f11b2 0x5161998b4c8023) (w 0x512008c0111821 0x5160af847f065a 0xe3e008815f08fd 0x2d3403180ad0089)) (q (w 0x1c3c22a87d7184a 0x2b60af81990cbe 0x113405684f11699 0x18d46598a591216) (w 0x23642cc8c11038a 0x18cc0088145071e 0x57c46c83b102be 0x231c5904011852a))) (q (q (w 0x2d32056c15f1b0a 0xf420a2c01109ee 0x32042cc88cf0aae 0x2b400884f7028a) (w 0x8e418640ad8022 0x187c0cf89bf12a6 0x5162cc865f0c06 0x65461482391aa1)) (q (w 0xb8c1ea81f3033f 0xa543188529028a 0x51619985991822 0xb8c1ea863103e5) (w 0x7143288a06838b 0x32340f941c5828a 0x206465f84f30c62 0x5162cc8145038a)))) (q (q (q (w 0x7160a2863105d9 0x13cc176ca570dd9 0xc362cc86310a52 0x20da1c7ca2111e9) (w 0x198c1f387a9059a 0x1e841cd8735105e 0x142c5368616872b 0x1c0c37d86dd08f6)) (q (w 0x25a447a43d18e3e 0xe5454683d10ee6 0x18d405682950ace 0x17d431881c5069e) (w 0xccc186865f028a 0x18cc3b884590b32 0xd3c1c7876e869f 0x183c22381c50c62))) (q (q (w 0xc3432f81450332 0x5143be85990666 0x7145f289f6838b 0x51660881450c62) (w 0x183c1b087010cbd 0x7162cc8a590332 0x11ec3b8841d1399 0x1da433787a50ee6)) (q (w 0x712186c76f0efa 0x1f1c238865f088a 0x61408d8109061a 0x18d46088ddd05d2) (w 0x13dc196824911b2 0x16640ca8199052a 0x7160a280ad0c66 0x1bca196c41b08e1)))))) (q (q (q (q (q (w 0x1d3444e89270d52 0x304412e86310532 0x2744418832c8667 0x101c432833301b2) (w 0x92c50b85d70126 0x5140568599031a 0x24e3188635038a 0xcb653781d10659)) (q (w 0xcb406c83330ed1 0x175c2e985ed132e 0x124c18b8d651216 0x51405685990126) (w 0xa540cc82e70c6a 0xc32049c1c5032a 0x166411c85d70f3a 0x18d40a280ad0c66))) (q (q (w 0x30fc04986311822 0x24e14a81c50762 0x10546ed8d890de5 0x219449383178eaa) (w 0x310c11c85d719f6 0x2b431985990b5e 0x18c46088635028a 0x71414a80930296)) (q (w 0x1bcc1848d88865b 0x1d743df87ad025e 0x52c19683338fd2 0x2b431982950126) (w 0x304431a81c5028a 0x1e944b140938c62 0x304431981450716 0x1aa4379874c865b)))) (q (q (q (w 0xa540a5832d0d3a 0x1dac0568145038a 0x18c4432432d838a 0x18721a7c635065a) (w 0x1b6c2e988290a92 0x38c462185070472 0xd3c05a8bef0f52 0x52c199832d0f66)) (q (w 0x2b43198599052a 0x304431a81c5028a 0x197a196c0930c62 0x17d4484812701ae) (w 0x1864182876f08f2 0xcc19f8dfd0c3a 0x1b6c60486b11052 0x15242848c430dc2))) (q (q (w 0x174c50b83e712a6 0x16644858a590bae 0x18c46088529015a 0x1ecc0ca819905ce) (w 0xa540e2839b0f42 0x1ea4319814517de 0x18d4049832d093a 0xcb611c8c428127)) (q (w 0x18d4196809310c9 0x16bc18b40938c62 0xd3e3188926862f 0xa541a788c5062d) (w 0x7140a280ad0c66 0xc3218bc0931822 0x14a403382110722 0x8460ef8d5680cf))))) (q (q (q (q (w 0x67434b83b11749 0x7fc4b182210d42 0x1d941088067060a 0xff41f987a50b62) (w 0x242c2eb8317142e 0x166414a8093065a 0x7140a280ad0c66 0x19e3188c110c6a)) (q (w 0x18cc033893f0665 0x18d40e28145015a 0x12fa033c6311822 0x6e454b8d9b03fe) (w 0x16cc3b282e30472 0x1ff415a87431a9a 0x18cc0ca87bf0666 0x18d40e28145015a))) (q (q (w 0x30442948067033e 0x24e14a85990c62 0x16bc171861f01fd 0x24c14a806706da) (w 0x310c2cc85d30bae 0x19e049832d0126 0xa5a049c6dd0a11 0x192a056c2990342)) (q (w 0x175c60d8cdf1b5a 0x6bc68788c907b6 0x30442948b830c6a 0x11e423d8d2281ff) (w 0x1dac30285cf146a 0x874121876f0a7e 0x1814461414583f6 0xc1419883290f4a)))) (q (q (q (w 0x254c0ce86090cbe 0x18cc0a285d70182 0xe640cd8c1104ba 0x3063b380671a32) (w 0x17620a2c5c90965 0x2c3c0a289910a76 0x18cc31a85971192 0x32020a2cc110a52)) (q (w 0x57c05a81a18dfe 0x19c0cd81450182 0x1dc07f87690ece 0x304429486350732) (w 0x2d3419883668183 0x2f0c01281f281ff 0x13cc4e882ed14ae 0x304429486550c66))) (q (q (w 0x29545a684f10c62 0x960d0815f0cb2 0x51612580630141 0x5140cd82511ba9) (w 0x13cc4e8802b004a 0x13c40af8c8102de 0xd840158da6804b 0x175a0a2c25313a2)) (q (w 0x7161298597078e 0xd5409383291a21 0x7ce22584531136 0xd840a2802b00d5) (w 0x1dcc0b281f313a2 0x57c1a381c504a6 0x1043b384f70022 0xcbc5d0406b969a))))))) (q (q (q (q (q (q (w 0x1aa0a2c15f00d6 0x270c0d54025804a 0xcbc0a287670022 0x57c012804109ee) (w 0x46277822d00d6 0x3f4079402582c6 0x1da409780dd164a 0x102c643876f0c6a)) (q (w 0x1cc43b881610e9a 0x57c26f84eb03d6 0x1043b380110992 0x5943b94025804a) (w 0x46008802500d7 0x236445488970631 0x9941a3801102be 0xe4c4378150804b))) (q (q (w 0x994008815f005e 0x15541a3850d004a 0xd1c27582651132 0x30ac00840258022) (w 0x91429a4011804a 0x29a4708809c804b 0x2e944998e08805f 0x3f669a856e81e7)) (q (w 0x10c2097c25d0bf9 0x24c37d4145888a 0x55431280328127 0x66c0668c8902a6) (w 0x281a0a8c04703be 0x8fc11c8ddf160e 0x6ae20e86be82cb 0xcfa0c3c1871465)))) (q (q (q (w 0x152430c41c5856e 0x229429941f38bee 0x25d43e2421d949a 0x90c4d742978e0e) (w 0xc3604a803685c7 0xc5e132855502c1 0xa3a196c92d1901 0x2e0c1a5432f9822)) (q (w 0x18f421c4333816e 0x2dc62187771a82 0x1fd448c89c0869f 0x5c43be84ff0c62) (w 0x22541f387251a5a 0x1d943b58009009e 0xccc00a834f08ce 0xdb602080b71706))) (q (q (w 0x14a21c5caf71b89 0x5c43be838b06da 0x13c44a83e71a5a 0xccc00a834f0012) (w 0x1d9439280410ed6 0xcba0b8c0b71706 0x5c42158d170106 0xd3c233889507ce)) (q (w 0x1043b581730666 0x2e0c004804f0e4a 0x150a041c0b7002a 0x5c60048dd30026) (w 0x5ce6e98ce90519 0x3ae1af80eb1231 0x2c620b9c33302e5 0x18c41fe87711b5e))))) (q (q (q (q (w 0x14c41f18957073a 0x1de430e828d07ca 0x6dc36185a70e06 0x7400a845f0efa) (w 0x32ec07881710026 0x2dc20c80d902e6 0x1dbc3ba80410ed6 0xb5436880ea82e7)) (q (w 0x2fe2075cdd301ca 0x26c46d78c8101fe 0x3ac3be847b1426 0x894201804706c6) (w 0x1adc0d788e907ce 0x1dbc02080d9057e 0xd745f087731ba6 0x2dc21c8c750866))) (q (q (w 0x310c6a040eb82e6 0x3fc03c80ea81ff 0x3ae05b8dd30872 0x14fc2d285cf0ef1) (w 0x34cc3bb8b7b0f1e 0x23a46e980eb03d2 0x2dc5c181af044a 0x287404a42bf82e6)) (q (w 0x3c417f801d140a 0x2dc5c188e9057e 0x228c30e42bf82e6 0x1df40db854908be) (w 0x3c40b8801315fa 0x2dc20c80d91976 0x5cc3b780410ed6 0x1e040f488e481e3)))) (q (q (q (w 0x25a20b8cb8311d2 0x1de421a843909b6 0x1d9462185ab1a82 0x2df45a942ff82e2) (w 0x2dc0b882ff1886 0xbfe0788dd302e6 0x11ec1b183e71361 0x32043be83e507c2)) (q (w 0x1de40998e070106 0x36462185ab0eee 0x1dcc0b9876f0082 0x3ac1d682bf0eca) (w 0x3ae0788dd305fe 0x1ef42ca803b185d 0x119c05b8b410012 0xe7c39740f181d6))) (q (q (w 0x24235814301e2 0x2dc07584671682 0x16ac0b8876481e3 0x11144b487791006) (w 0x119c5a0800901e2 0x18aa078c0b701d6 0x5c64c688450542 0x6dc1ba417380e2)) (q (w 0x20c0b842a18efa 0x1dac3bc82a102e6 0x1040b787731a5a 0xd74211844701d2) (w 0x2dc5a0800901e2 0x14220b8c0eb08ce 0x1d3426681738506 0x12402983e702aa)))))) (q (q (q (q (q (w 0x63c1f283e3073a 0x2423584190106 0x1dcc05b84671682 0x3a402080f102de) (w 0x10843b884450892 0x100464b428381d6 0x2d04004846b0506 0x5c405b80eb08ce)) (q (w 0x1654427852c82e3 0xa0c1d788e48507 0x119c5a0800902e2 0xa0e075846b016e) (w 0x3c43b9808307c9 0x20e075846b0506 0x3c6038884d07bd 0x240b882830106))) (q (q (w 0x3ac2338b4108d6 0x277c6a64083816e 0x124029815481d7 0x5c60ba8c3a80a7) (w 0xf92141c7e3102d 0x3dc00a801d0986 0x1e82150c083016e 0xeca14bc2970e0e)) (q (w 0xd7c00a83e518ea 0xa8421c80030866 0x20c05b80f7003a 0xf9c1ce81728543) (w 0x5400e818907ca 0x62605b8b8282e7 0x1dcc3b88bc502e5 0x1064077899d0c62)))) (q (q (q (w 0x5520b9c0b70106 0x24f453c42bf82ee 0x1dd438f8a07036a 0x246428485b50dae) (w 0x135c1ee876507ce 0x1dcc5e28009075e 0x6d6423872f0832 0xf940258043057d)) (q (w 0x32041a38009075e 0x10c31881b48087 0x2dc041817301ce 0x31d439784450892) (w 0x10e150846708d6 0x5ce15080b71039 0x16146df8b970f09 0x100400a83e5176e))) (q (q (w 0x10c0b980ef16fe 0xd7c59f8083016e 0x31d4233846b0e5e 0x11ac02180a70542) (w 0x20e2021c63d0542 0x11ac1f280a7816e 0x2d443c341738542 0x1084235852d02e6)) (q (w 0x5ce26180430542 0x23920dac0430519 0xfc021842312a6 0xa840da846b08ce) (w 0x23940fd8d56807f 0x6c5cd8b830806 0xfc2948b97170e 0x119c04180b7036a))))) (q (q (q (q (w 0x5cc02182a108d6 0x57c0298b4c8037 0x1242e18360807f 0x213403880f1074e) (w 0x2d7c39383e28087 0x6c150846b0312 0x50c25d83de8093 0x1ae41d940538842)) (q (w 0xff46e2408387be 0x1d94029808301e3 0x119c05b80491072 0x12600d82a108d6) (w 0x1c2c1f28585044d 0x12405383e307fa 0x6c150846b167e 0x78c07887648093))) (q (q (w 0xa8400d804908d6 0xf8c1fe88e480a7 0x12402984d700f2 0x6e150846b0036) (w 0x1265158b670335 0x31a404c81c3061d 0x226c02381770482 0x166c0a8404783be)) (q (w 0x1440ef889b008e 0xc0208a2116aa 0x1e40df801b02ee 0x11a4246884a808f) (w 0x126c44d830e80a7 0x20e0bb88d70486 0x15440d872b008d 0x1e40298a2116aa)))) (q (q (q (w 0x11e00d80030082 0x574124804b1745 0x226c103824702a6 0x5dc4d98351020a) (w 0x31d429285f280ab 0xd4c1278784814f 0x154195889b0336 0x11c0df817716ce)) (q (w 0x3dc00d8a2101de 0x12202ac0410006 0x3ac3b2404996c6 0x288402a80ef008e) (w 0x10400180f70036 0x5dc667885a808f 0x12c029405580c2 0x444087883100aa))) (q (q (w 0x3dc0238469020e 0x11e020800301de 0xd4c5b386850631 0x166c18c405382ee) (w 0x3bc088805280ab 0x14e02380410006 0x4340bb81c906a5 0x186020800301de)) (q (w 0x389a05bc4370f5d 0xc077810d00c2 0x17c44d40618082 0x3bc0bb8061024e) (w 0x14e02980410006 0xc6202fc1771335 0xd5402f819b0476 0x334082804702ee)))))))) (q (q (q (q (q (q (w 0x10400180ef00a6 0x11c0bb805480a7 0x2b1c020800301de 0x2d9c342405380a6) (w 0x1443e787650446 0x3bc02380530096 0x1d92023c0030082 0xb7443e404b964e)) (q (w 0x235c44d405382ee 0x11c029c0531c4e 0x10400180ef02ee 0x15613a819a808f) (w 0xa0a02fc0471039 0x18630c861d0bee 0x3ae1af84e5016d 0x54a077c2491a51))) (q (q (w 0x3741df40f1819a 0xd4418f831c81ef 0x343447c41058486 0x145c1fe88e50f7a) (w 0x3632083c17f0e62 0x1ef407f83f90486 0x2a4277877f1a1a 0x3fe398817f020e)) (q (w 0x1dac388830b0405 0x1da438c86ad0c8a 0x76c3f380fe820f 0x116447181070082) (w 0x3fe45b87790bee 0x1dbc0df863f020d 0x134c6d7874d01fe 0x13242fb86450962)))) (q (q (q (w 0x335c3bc88e5116e 0x14e41a040ff91ca 0x1f9c6bd41078ed6 0xe2086c7310ede) (w 0x134c0e087a50622 0x175c1e188308073 0x3562087c5c7112a 0x122c088ca210036)) (q (w 0x2d6a0b9cae102a3 0x6262a88b6d0aee 0x90c2f58c4b13a9 0x70e2488110836b) (w 0x144a0e4c23f0449 0x139c2f741db8c5e 0x44440c889483c7 0x8fe3e888948407))) (q (q (w 0x175a0e4c1a70391 0xda4287424993a2 0x1b8a13ac42f08ee 0xa860b781630302) (w 0x25da15fc42515a9 0xa7a17fc4f5088a 0x1b8c3b5429f832a 0xa3e420828e861f)) (q (w 0x31d440643198ee6 0x142a18ec2131886 0x3094396431f88f6 0xc44175432f935e) (w 0x337c35d433389b2 0x2e2c0e68120869f 0x736062849302f2 0xa721aac8ab0ec9))))) (q (q (q (q (w 0x21e4379429d8c7e 0xdb620e885e86bb 0xdd6265887b1545 0x5e40f683390365) (w 0x321c275851682f3 0x11e00380468367 0x196a138c04104e1 0x126c02a43398332)) (q (w 0x30631880c080ab 0xd0a1c5c0411219 0x210c4e2438f8562 0x173c1f043918222) (w 0x6bc03c886b18d2 0x14a43bb83ad1886 0x1e44fb439596f6 0xc22c89410737))) (q (q (w 0xe541cd439f875a 0x8a46588c688737 0x1d944fe84d91122 0x237c6a68c3d0eb6) (w 0x254c210872b12ca 0x10431d83e107ce 0xe541cf876f12f2 0x18f4320839b075a)) (q (w 0xe6e31e88e4872b 0x9921cac633072a 0xdfe0af8b4d06fe 0x25c4001805116a9) (w 0xe7e1ca8079075a 0x237c3ad889113f9 0x1cac26384c912ca 0x206c4a988930842)))) (q (q (q (w 0x25c31e83e107ce 0xe7c5aa81df0c66 0xc1d68971072a 0x18f43ff822900f2) (w 0x25e03c83ad12e2 0x25cc0a18421098d 0xeb403c83e11036 0x325449287fe874f)) (q (w 0x77c1d3809718d2 0xe7c31e863316aa 0xeb44b88b510006 0x24aa04bc39500f2) (w 0x1d3449e877309b2 0x77e1d8876b0efe 0x77a1cfc9b10ee5 0xdfc5bd8633052e))) (q (q (w 0x77e1ca813f0276 0x11e454b87e7073d 0x2d441b181df02ca 0xfcc001894107ce) (w 0x4ec1bf8cc911ca 0xe5404b876f0c7a 0x18ec1d6807907c2 0x1e431e83ad11ca)) (q (w 0x77c12188e483bf 0x24920efc63d1992 0x31a4108839f992a 0x2d441ca839b0486) (w 0xe6e1d686330c7a 0x1df21cfc39f18d1 0xb34141825d128a 0x1b2c37e845d115a)))))) (q (q (q (q (q (w 0x48c0a542838ede 0x1fd414187170562 0x34c20c801b0886 0x173c1d5806d0e56) (w 0xd8c0cd839f0452 0x1904319839516a2 0x254c31e8b7b0a52 0x25040e4803307c2)) (q (w 0x18ec001881b012e 0xeb40ef83cf0736 0x8e4108401b80f2 0x6e31e88e50036) (w 0xc5a036c63d0f26 0x25e270868109ba 0x28ea069c07b04f9 0x317a0a5c5250be2))) (q (q (w 0x59419741c9835e 0x1dc5b941df8a9a 0x1cc5b94239835e 0x5431f801e84fb) (w 0x262c3bf401598ea 0x89449d82ac803f 0x6b40018be317da 0x6b400a8851055a)) (q (w 0x1cc400f877c8507 0xd943b6401f8ede 0x66c1548c5308f2 0x7c0098805097a) (w 0x1aa435686c31052 0x1dbc0018be30686 0x3b407282250452 0x2144113828301b2)))) (q (q (q (w 0x2a9200fc1ad002a 0xaa42c0830b0bf2 0x75400982a704b6 0x1da400f82b1036e) (w 0xa0c07680e5044e 0x5442882250452 0x22da00fc58b035a 0x7c1878b7310b2)) (q (w 0xa0c072801d0082 0x31d431881ad002a 0x7e6c48340802b 0x3b63e982b90e71) (w 0x264c2ec81cf05d1 0x2b1a0d6c24306a6 0x23bc47a8e4d0312 0x9041128077116e))) (q (q (w 0x39340d38ac68313 0x1f220e7c8b711de 0x3e40d881a7006a 0xd612081cf00ee) (w 0x10044c989d30359 0x1dd414685a70ef2 0x9040c481cf006a 0x5bc4ce806b0082)) (q (w 0xd607c84ff02be 0x36d42c9826b0335 0x1de43ba8253142e 0x5bc4ce87770eda) (w 0x16ac2db8c4301f2 0x13fc01a87650b6a 0x26740af8052806b 0x2bac3b2405389fe))))) (w 0x14c3bc85ab01f3 0xc4c4ff133a 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,19109802627395240610011181250073182240),(6,1121513418895302809),(7,1121523315909451977),(8,9335065932719696273441),(9,136903090692231),(10,1058469619772547207),(11,596757829361011390874142089307),(12,1008920128266493985),(13,120410416210059),(15,284745856294081232413839851546),(18,9187564043224904753297),(19,65289410570967669760229511),(22,72845750544066088493457553),(23,4219177005349784175430670144905358),(24,101716571005067),(26,6509830169),(27,1035928528602734689),(28,312071160099040055815744616784466520139430761427345425),(29,132506252452040),(30,777516413555760094553181634604),(31,67707963380147953391984673),(32,1581239),(33,64080706283422559432220811),(34,544759510679549847462585991314),(35,106113409409163),(36,106113409425553),(37,869298092914122798),(38,1941675),(41,8892199924577413636129),(42,869293695874343065),(44,12618117929805699014681),(46,936862535705043083),(47,7932969232745121374354),(48,7626810007714493832351594782195768),(51,139104395567159),(53,123155772538913),(54,14698537099),(65,1085473624813707417),(66,102816082436129),(67,968387731620216967),(70,1121499123901980838),(71,71334740848004539675189385),(72,63173310847859545213141137),(73,1670888794243072032),(74,8634008573885799587975),(75,8302030249097363062817),(81,1008911879848984609),(82,544759510679549847462585925770),(83,1099004767009914994),(84,15101305032),(86,767611684168065468537604784168),(90,1139543211977072800),(91,981901281160970386),(95,529901812135089093925043077267),(96,76473450461721297398653071),(97,1013428126947156118),(100,66497856869814173953056908),(104,1139507474292064302),(105,968387731083411591),(106,792352958149339777467081490464),(107,995394484165582994),(117,8154411253364453253266),(118,9150512885651294593079),(119,1085481873164476589),(120,56826191963904516446953612),(121,284755831075917288663650066470),(122,9187460451637516640371),(123,11437526309087280939033),(124,106113409425454),(125,4612122915974116933661),(126,2535600816705977789725482202652727),(127,126946066059707925521997880),(130,8892384591956231446688),(131,11806997176647462387744),(133,871585958027008451779867836448),(134,529893348547263388981547106336),(135,72846303995931744575815833),(136,127008090284239),(137,604180330333784201347477020825),(142,55616380669045303061651592),(151,6369444191570174390306302847287351),(152,1824007880823758854),(153,1085496716705276043),(160,5111711971772808855189187672096916),(161,123709286916303),(162,995415378779332723),(163,114852565094406978030247963),(164,623996742093032378955101233304),(165,70730536237639808068935794),(166,9298023808194401697969),(168,1121523315238363340),(176,85772108693537),(177,105563586494497),(178,9187564043225642967215),(179,1008911880117420065),(180,1121528812326428718),(181,1085481321395208337),(182,1121528811319795872),(183,123158188458017),(184,66496713050082214595928203),(185,1121528813870309583),(188,123708950945945),(192,123709487816849),(195,8634004066987234681004),(196,869281049409757217),(201,222104838832168),(203,9150666051479267647654),(207,75264524664630714949877933),(208,123157450194977),(209,100616656707630),(210,106390084357094681826557981),(212,6863013050369298194547),(213,103367400765086945107173401),(214,614091104940895227216301129880),(217,1139534415212970144),(218,9187564045425672986799),(219,136349642924089),(220,8486322025807343861928),(221,309514329630138468605683433504),(222,33853797224871843798065196),(223,1013428127551463581),(224,940939013525403961419945697309),(225,1121523315909517519),(226,11806461178467179749408),(228,9187564043223428407471),(229,37783101264017565484982304),(230,68010010214469245141696659),(232,128102769434758),(233,75264524574524632911257745),(235,1085468127255666827),(236,72844680538322124993282214),(237,76473192207307014848250063),(239,41875732783973081929155758403452272755),(240,5050877131127955068161976922505360),(241,517287690242628605853346771535619414253600),(243,129205167022126),(245,123709890822259),(246,1013428677307007133),(247,71635385522569407101362208),(249,13873000950870357991480),(250,8302030243050049241230),(252,13023964301730452537376),(253,72846304045475188767637681),(256,105563317608481),(257,1040453024387555530),(263,11806713413031996907552),(264,932341891634405515),(266,6369444173129812637842476311650351),(270,623997044324473768516387455091),(277,1687726),(278,2072816),(281,9298239956233342165041),(284,8892371088853662294161),(286,8523364152535823220878),(287,71032915311550745426919631),(292,1085497266796888209),(294,869298093518168209),(298,7084382987553988771984),(299,1121520016703488160),(300,1121528812863619241),(303,8892371076209278574706),(304,37222846517228019213326997614924824720),(305,309521583664748077784295014425),(306,105563586428961),(307,100617462112370),(310,9187564043226246914162),(311,100617327632498),(312,869296994677686418),(313,819754100241612915),(314,8486470658337264525426),(315,1445724207648178236),(317,76473745654660274002067534),(318,1085463728604979335),(326,1917158),(327,623994323392653745829706473504),(329,8523229028602338467990),(331,1135012671697158205),(334,16107659343),(335,8671005642625155195053),(336,968379483202002977),(337,9187564045425673248975),(338,6752319075129433923726),(341,1932094823784398922),(343,8597025012095827361942),(345,11806208971389213605905),(350,37783396492986988307603485),(351,64987621918987124745617555),(352,1085491219147391136),(353,1040455771018895529),(354,1139516820207960209),(357,8523364149785433104498),(359,981886983751221391),(360,8892371075658583056529),(364,1121523863517569184),(367,1121528811319795827),(369,9187564043225106227375),(373,309521584070576447957808676896),(374,1085497268072366281),(376,309521584070553912365539541018),(377,1121520016166494365),(379,569517102945257196904988704902),(380,100617461899411),(383,76170591772482038731997334),(390,579425459257975626493840007265),(391,105563317993505),(396,623994323614131771605886566432),(397,9187491979582747443345),(398,138546787532847),(399,12987052816778589241376),(402,128654740152465),(403,113259563843727),(406,67707483715237151939543073),(409,309521584070576445756839034909),(412,66498631651092862805975184),(413,75263934238194521875161121),(419,123155772473377),(420,1058442681200550027),(421,1884334),(423,6863017558367844589683),(426,1040432131183132718),(427,118210990121095),(428,216059672625224),(430,284745856257174233466464870422),(435,67707963330606158870315041),(437,132503030833198),(438,309519769833269774274917711901),(442,309514329630138468605683499040),(444,1040455773166362759),(445,8523413693231168536710),(447,932350687727288353),(450,33853797224876791600390188),(452,995414828620832910),(453,623996740321928744308330168472),(455,1441253589946597408),(456,69823509831548701609443443),(459,616562149463684912947823517836),(460,8892371099300633370793),(464,1058442131310518414),(465,5111763977948954719381432126767249),(472,136352328237113),(476,7969808679346279465096),(492,1121528813870080169),(503,106390084321065885076029457),(504,8670983143871089336518),(511,1884274),(513,8634058125027579355278),(523,76171514199766513923522731),(527,76171514199764863985188979),(532,117112149532786),(535,118211661160562),(539,981901281160478835),(544,37782916774043986778521632),(557,856683826994317094600625569815),(561,846825948315481241548315213846),(567,7969961829224621981831),(581,136903762043084),(592,824254950284402785),(595,1121523314298642585),(596,72845455409661261185933454),(597,69823546725036849028481158),(602,1008911879848075288),(603,75264524642109966758838415),(604,4219253764885110406635521900691482),(618,37782510950181813489213480),(619,1058459725174530187),(628,9187491980133442781341),(633,139103053611165),(635,139104932995265),(636,1135030266232520860),(637,101716906573991),(641,37783396492999085485949016),(642,139104396050625),(655,96718677800160054364004384),(657,129208120270962),(659,111834013960417611940257874),(660,15705333875),(662,1085484072322023622),(665,9298280541962477576307),(666,1121528813870227632),(668,131954281414705),(672,8892344074952009580701),(673,136349643120727),(674,596749969571990183645884940344),(681,75264524642109967967109296),(684,72846525437937515333279914),(685,1794172),(686,74961998034796980729086112),(687,8855410050012112601245),(689,5030616993865876554747850454548614),(691,36574286205931623916429337),(692,9187564045424532250829),(693,623997044324473749823011897524),(694,123709756219537),(702,8671005660219421614219),(709,1499200),(710,1121523315976364201),(711,75264524642086874934255731),(717,869290946692645017),(732,14462751815227515977774),(734,36574175444400737622622240),(738,1035949424625729650),(742,1425511),(746,8043748803866770071667),(750,343045836346250665029640582780883600605216),(751,940939013525403965817992208413),(755,1859771),(756,64986551913254707258335368),(757,9187564043224099520687),(758,8892371098751481864399),(765,36272091640008665385730100),(767,136905641074802),(768,136905640812658),(770,105565331071033),(773,1135043461982617715),(774,1135043461982355571),(776,1135041810500321395),(777,1072109273214080734491128037431),(785,1085495067438080145),(797,1085491219147604110),(809,70729023460508926341382190),(814,1085462629361762350),(816,222652312666118),(817,132506251927705),(818,869290946961080462),(819,309521584070576447955929595929),(821,3547451),(822,37782916774058281973399612),(824,1085497266461483153),(825,3449113),(826,75264524642104469267742834),(827,1135030815988334748),(828,7121253956603356496011),(829,11437526296992653131814),(830,12886179873),(831,3219811),(833,1085491215993086097),(836,8302003222002040750194),(838,111834788881267204559659058),(839,1966187),(840,126035128862779262621941786),(841,2892087),(845,3547447),(846,3383611),(847,3416379),(850,7932924208295196278922),(856,3547457),(857,121510599155912),(859,64685206127272410331078795),(862,64987289796530653948436616),(864,896308694488260742),(865,3383639),(866,594279228978066643760893263987),(867,284755528881373903497283764246),(868,3514711),(871,96768432914478),(873,3514715),(874,1022601344229814078840305811543),(878,3514721),(881,83572547919905),(882,11585118278274758623261),(885,64987511238522682488291475),(887,33853944816845430664527916),(888,1425487),(889,11806208973589243494429),(890,3121523),(891,1121530462063730841),(892,3449203),(900,127005875298350),(906,3416445),(907,15976015380504168038448),(909,1040455772025577518),(911,3383667),(912,1085496714558021798),(916,56826413324833400894414988),(918,9298280537014675341427),(921,34758831188952601950732314),(923,9187564043225643262066),(925,9187564043226247241842),(927,1135044009322422387),(930,981902930294153331),(931,6863013045421294633075),(932,1117015867252736089),(943,581901641567992283501677453446),(945,9298140883638609731611),(957,623997043992364815143595565171),(961,1121523864255864985),(964,1135030266030686301),(965,1085495068377948360),(966,9298280537015010918515),(967,15235113075),(975,103916399558813),(978,119857236893723),(981,9298280536463375671411),(983,1687666),(990,1966194),(992,8523413677836462268531),(997,1445719259778662482),(998,15975443353523980795952),(999,16107814959),(1004,6863017558368448749683),(1005,8671005660219421368459),(1006,7896044216647773003834),(1007,70729023428980979902038154),(1011,117659959230487),(1013,851280397144834163),(1016,623997044287575774020696080499),(1018,76171514199764863649734771),(1019,1058460275534078091),(1023,16108044518),(1024,96768433111086),(1025,1966310),(1027,571992983282041853086264336499),(1028,13909362977973501091862),(1031,1135041810433212531),(1032,74962256293718160435380270),(1033,1121523863517569138),(1034,9187564043223428407410),(1040,1058459725644046478),(1041,9298280537012527595635),(1042,139104932995244),(1043,136349643186265),(1044,3449209),(1045,3088705),(1046,1445722008624889912),(1047,596758433233301089616807788576),(1048,119311441690777),(1049,1085494518957400233),(1050,3088737),(1051,36574286124865180886564896),(1053,3088695),(1054,11806479223652350337056),(1056,131951059804241),(1060,1040449725315334286),(1062,116562259992721),(1065,75264524655616365983866994),(1066,1121515066619011186),(1070,11806479192865622130736),(1071,37782326473739374294351901),(1072,626446022704158281875865084041),(1073,616564265231213465769741877280),(1074,128656686399546),(1075,2629947),(1076,9335137988668561154249),(1077,1044962122311065775),(1078,1121523864993988761),(1080,15237528551280588808214),(1081,1085491219751624864),(1082,65289669010057027776749704),(1083,12987070831177367224352),(1087,9187577559523090161868),(1088,309517654397557380915957006361),(1089,309521584070549411513952895005),(1090,120407060603014),(1091,102814874558598),(1092,3383643),(1093,69823362217050522825089139),(1094,9150593986729276547159),(1095,1085495066498539680),(1098,1040449725382910154),(1100,139103322218696),(1102,3383607),(1103,309521584070535900715876286496),(1104,309519768837001462063827255318),(1107,869290946961080477),(1109,1040432131183337622),(1112,1085473624812920889),(1114,29319845722916825407553568),(1115,1966286),(1116,71335294317884045920936076),(1117,842269349062525062),(1118,623997044324487282064853688491),(1119,623997044324487282064853745838),(1120,1085473625686343855),(1124,596758736424482141547269578918),(1125,66498779238556251163148428),(1126,34760011924706101771681818),(1136,5050916748232006472816148891484312),(1137,1966267),(1138,1966314),(1139,1044962120432017454),(1140,1040432130981970062),(1142,1687655),(1143,1884366),(1145,1917007),(1146,1917134),(1147,1013428676837245085),(1148,1925244),(1152,932347939015483531),(1155,972895731307700371),(1156,118211795427475),(1161,132505715417264),(1162,72543814295617704243101838),(1163,8892371093803075444872),(1169,3039553),(1170,9298244509318241452204),(1171,128656686448704),(1173,37783211921949166198521888),(1175,113809252556943),(1176,1116998273120706712),(1178,72846414644858892733243558),(1180,98967926169768),(1182,138555109056627),(1184,8486466158039661658246),(1187,4464580488031405129753),(1188,8633913992245169733770),(1189,83568722632727),(1191,76171218835662161023672476),(1192,93469629595694),(1193,132505379938511),(1194,118761685377159),(1195,1058466322848465038),(1200,576949579437753854169768378502),(1201,11585073225236054728730),(1203,596757829619378413292138127536),(1204,1085491220020134095),(1206,128656686120984),(1207,138554170261628),(1214,134704738697416),(1215,123709622509772),(1217,136904298930380),(1223,1085491219147604166),(1224,8634058125577939419334),(1225,106115020226720),(1227,132506252378321),(1228,123709555318944),(1230,123155504037921),(1232,1085473625686343726),(1235,1013430876196315281),(1239,1121528813870252208),(1242,123709622419609),(1243,132505110650929),(1244,1020135437826175646525613670425),(1250,1040449725517127830),(1254,29319845736440270149648410),(1256,132505379938449),(1258,136902151184556),(1259,869295894494970001),(1264,118761685926023),(1266,9298244509318241714380),(1270,69521536658088626178605256),(1276,136901614297260),(1277,9187347838004714799261),(1280,1121498023584923801),(1282,1040455772629491847),(1283,1121530463808970968),(1285,8671005660219488985293),(1291,1085497266461343889),(1293,123709354016928),(1295,98416425255046),(1297,1121528814205984976),(1302,5050916748228279694518374927663136),(1306,596758433233301074223644999712),(1307,76171514199766513923891408),(1308,571996609764109550677863374870),(1314,13651113095330674655303),(1318,75264524642109967228846280),(1319,127008760471591),(1320,11806353092076122865689),(1322,1085473625686147217),(1327,222108463186019),(1331,123709890822301),(1333,127008761258150),(1337,118207768879242),(1339,1085491220020125856),(1343,9298244509318174744777),(1346,121510733349021),(1350,111829918476942290041921591),(1352,9187564032779745624237),(1353,1121523315976560841),(1355,136903761952921),(1361,11806479192865622130720),(1362,11806479192865622065184),(1363,1139547610493149365),(1368,72845344589573134576918664),(1370,66496823744058005826723980),(1372,309514329630174497402702397472),(1373,842273747646120104),(1375,132502963200081),(1377,5050916748228279694518374927654944),(1379,106115557032093),(1380,1121530462130856089),(1383,76171514199765411257778348),(1384,1044962122311327951),(1385,15200680130468276559932),(1387,14020088512500852293692),(1388,36574286124867380446691360),(1391,9298244509318241714379),(1393,1058460275534569670),(1394,76171514199766512648708300),(1396,1117015867454570701),(1397,106114617417881),(1399,1040432681274490926),(1400,1013428676904624273),(1405,1044962121035858055),(1409,1040449725315375251),(1412,1670883296013762582),(1413,136904768463029),(1414,1121523315305160857),(1415,100067437764751),(1418,12618090910408166268950),(1419,12618090910408166268998),(1423,15705161775),(1427,869298093920878737),(1428,1121528813870399686),(1429,1121520016837714127),(1434,132504104607790),(1435,123708548259985),(1441,128656686366774),(1442,1013428677374443677),(1443,1058459725644292241),(1445,1040428282691068039),(1446,123158188490785),(1450,8486322025257252274310),(1451,896312544523829383),(1452,9187564045425740357849),(1454,1085496716772638891),(1456,1013430876330262673),(1458,9334921792243121725585),(1462,1040428282691272873),(1463,106115557187752),(1465,1085463728604979342),(1466,10403111055),(1467,8633913987295756763182),(1468,85771571437601),(1469,1794162),(1470,1794154),(1472,96768164479022),(1473,113811198722191),(1474,113809252540462),(1475,972895730300936330),(1476,1085494517279613073),(1477,65289927079803932852248712),(1479,8265010643115799937057),(1480,1040432681274695830),(1481,623994626325278580724026777756),(1483,1040455773166624934),(1485,69823804979453883109982342),(1490,11437499272096421175334),(1493,1013428127618302105),(1495,136355147006072),(1497,1121528813870399654),(1506,138553095626845),(1507,12987070831177165439005),(1509,105563586043937),(1510,584378731421040985658298343599),(1515,37783396492986989851140125),(1516,1040432681274703918),(1519,1053944579802652841),(1524,1085495068646342832),(1531,74962256293718160435437736),(1532,98967926202513),(1534,56826413423925238221193367),(1538,1135028616763613340),(1540,1040455770549117063),(1542,96217066512527),(1543,127558852501670),(1544,2072690),(1549,132503232192687),(1554,1008923428546789520),(1555,65289410557456870878118033),(1556,1121528814205984944),(1558,1916975),(1559,1085491220020134100),(1561,1917031),(1562,8597218666330316988586),(1564,129204227498030),(1569,1425515),(1570,131955825459350),(1571,1121523315976298665),(1572,981896331680506002),(1573,9187564045425672847533),(1574,1013423729169260689),(1579,34760011924705551143452694),(1580,1040445877024596103),(1588,96768768655499),(1593,1085491218744606873),(1594,1925234),(1595,34760233285634986286137366),(1596,128104850071694),(1598,9298280541963685331113),(1600,123158188392481),(1602,9187451438390478045365),(1603,1013428127618662560),(1605,1008925627905581208),(1606,1121528814205788361),(1607,8892389088408227872910),(1608,37783211921949165929889821),(1610,128106460790951),(1613,1121528813467541680),(1615,8744810635517526139046),(1617,933978),(1623,1425521),(1627,101716906614955),(1628,8523413690482456576143),(1629,117657945956491),(1631,1121528813870252205),(1641,1085494515534741673),(1642,4482848325663525781442146834940040),(1643,1925210),(1645,1040445325121503367),(1648,11585046203638290464813),(1649,12618554794363924963398),(1650,66498631664601462463430801),(1654,62871780292669494613074056),(1657,7600851288121161212048),(1660,842269349196734603),(1665,8154447287659701821638),(1669,1121531011685253288),(1674,9187564043226247192749),(1675,1532018),(1676,139104395559032),(1679,1040432681274704047),(1682,103367622207080622914215958),(1683,1966159),(1688,1040432681274720431),(1691,1085495068646301872),(1694,1884273),(1697,9187577559523358728417),(1699,74961702814824861019668632),(1701,11437499272096421175318),(1705,1139534415280013472),(1711,1121530463808970936),(1716,1013428677307007121),(1719,869295894897623185),(1720,8892199941622327533721),(1723,1085473625216540847),(1724,995409880751382726),(1727,12654984380961251581974),(1728,1013430876934668495),(1730,1121528813467697312),(1734,1085491219214500000),(1736,1121520016233693344),(1738,9335174032310597722319),(1739,1139543212648169648),(1741,132505983983792),(1742,123709823778905),(1743,1121528812594897041),(1744,72845455256526777952116878),(1746,8633913992795529773222),(1750,103916131229862),(1751,138553499271261),(1752,7121289988149154676881),(1754,1085494517682217105),(1755,792727003308638254),(1756,67706930240855147390500897),(1758,1121528813870096557),(1760,123159127523375),(1762,1966127),(1764,1121528812259319953),(1767,1121530462130839705),(1768,833266547921584281),(1769,100615582834826),(1771,8265136755452319170704),(1772,1687599),(1775,1121528813870317752),(1777,1013416031379906705),(1779,72845418363038630533013646),(1781,66498483964537087903039633),(1783,66196547657538609962229900),(1786,76472675473257231524511897),(1793,75263491412736369298186390),(1794,66498779238544706291048588),(1796,111829881506892948957519927),(1804,11437819058456290058278),(1805,869298093987930257),(1807,1085473625417654417),(1809,869297544030847121),(1810,1884207),(1815,9150512885652569923662),(1820,83569393999959),(1822,72846488427326089379152024),(1833,9298244509318174482601)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2481674 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x73e17782170ec9 0x2c220c4c18916f1 0x14742918e09083a 0x13fc0c48c8084d7) (w 0x100462c80088507 0x140415541338266 0x14747048c770df6 0x39c3b7841d0a8e)) (q (w 0x9743b8839d01b2 0x1d9c4ab83e50042 0x641bb80230362 0x31d427f8035096a) (w 0x16ac3b280850ed2 0x2c5a010c2830ef2 0x1bec36486d308b6 0x9ae28e826b1c12))) (q (q (w 0x161c31883a10b45 0x1dbc3b3812904d6 0xdcc474877100ae 0x16c03683af06c6) (w 0x8400484d703d2 0x2f2c63a80850ed2 0x4cc3bc85ab0eca 0xa0c49782831042)) (q (w 0x9141a480088043 0x1d9414185a90ef2 0x2d2c010876d0b6e 0x16a43b28779048a) (w 0xa0c010876d0b6e 0x2fe41988ce48043 0x57c01740579796 0x32046068bcb0402)))) (q (q (q (w 0x74c685402f89fe 0x27440174133940e 0x1b1a017c4ff1902 0x202430d41d38996) (w 0x3dc527861c8403 0x1b2c361869b0e06 0x14a451c836308c2 0x3de15c80dd0c7a)) (q (w 0x9ae6a5864110c9 0x1c0c30d85f712dd 0x28e41b9826b113a 0x3dc3b786330572) (w 0x6c255426b8a52 0xde413580d911ea 0x6e07b876f0a52 0x21fa07bc52f0bc5))) (q (q (w 0x163c567426b8a6a 0x122c6ef42a78a9a 0xa2c13542a98a6a 0xa4c5c842a98552) (w 0x258c43381c48527 0xab61d087648557 0x8de11b82351901 0xb3607380230771)) (q (w 0x1d92017c245005d 0xd439843179ade 0x93c44a855c865f 0x123c248878b0d66) (w 0xff44398a771b1a 0xcc615e874c849f 0x189c236853b0441 0x2bc44f68451088a))))) (q (q (q (q (w 0x12441cb831b1ad2 0xe2c0ca81ff0416 0x2c9c1438241066e 0x57c04281811bc6) (w 0x102c4bf8d528417 0x57c10581b3080a 0xd4412188b68367 0x150453b420b837e)) (q (w 0x82c563823b116e 0x57c0d98161037e 0x1dca0d9c32f0ee6 0x269a105c181065e) (w 0xc6e247897f0152 0xc6c28a8af10151 0x57c105806b0637 0x13843a28c868417))) (q (q (w 0x57c3d78a6709da 0x82c4ce8161037e 0xcbc53b87ce865f 0x82c0b0899d037e) (w 0x5860af81b30eca 0x2e2c362805f08e5 0x299c3d783870726 0x138428c81bf0cc6)) (q (w 0x19da02fc4930a2a 0x17c24985150022 0x22da008c15f02c2 0x124c28a8011012e) (w 0x2a2008c15f02c2 0x124c28a801118e6 0x9c2008c15f02c2 0x44407185c51a2e)))) (q (q (q (w 0x14543d786890286 0x58400884930a32 0x460af831b02be 0x36c2024c04902c1) (w 0x17e0b0824d02be 0x16943bc8a170f5d 0x73a04bcc750eee 0x1a6c3358ba5025e)) (q (w 0x25c12e8ad70e3a 0x8343bf876909b2 0x66c3be82c51c46 0xac416e82e1068a) (w 0x584020876702be 0x443b9805f060a 0x178a024c0490e9a 0x1df449e8ad70dea))) (q (q (w 0x57c123835280bf 0x275c0cd40978092 0x126024809702be 0x58402482d71c3d) (w 0x1240af8992812f 0x1241208cae8093 0x1dca024c0970ef2 0x39c01340118022)) (q (w 0x6240084027892e 0x11e430d40118092 0x14e02983468093 0x25e04f83cb0131) (w 0x21d204fc181061d 0x18c1b0819b06e2 0x255404d412f80ca 0x32020b0c15f0046)))))) (q (q (q (q (q (w 0x440af81610a32 0x62628c816e82c3 0x586008815f02c2 0x626008815f0311) (w 0x146c533814f004d 0x47c067812e804f 0x320401182cd024a 0x5840c480e7004e)) (q (w 0x2d32013c01102be 0x440af80270a32 0x1db403986f0804f 0x57c011809b00ea) (w 0x32045a6883100ca 0x9e01384930022 0x5bc039c09f02c5 0x9e008802700eb))) (q (q (w 0x3204132849311ed 0xe4c008815f061e 0x6040b1412f804e 0x4bc011814f82de) (w 0x4403940238022 0x89465b822680e7 0x299c05b846e825f 0x33c0a1851509c2)) (q (w 0x39c08f8027000a 0x8c0af80730926 0x2dc06b8514816f 0x39c24983b9023e) (w 0x8c002815f00e6 0x10dc68b80a480e7 0x140018367098a 0x66c10283cb13c2)))) (q (q (q (w 0x25c1668125038e 0x33c4aa835706c2 0x5bc01180e7023e 0x446408027169a) (w 0xd84075807302be 0x2134002835713c2 0x57c073811f019e 0x32045a6816f0046)) (q (w 0xe013801100e6 0x12344e8884d116d 0x1cc0b78c810006 0x131a001c011004e) (w 0x1a3a002c42d026e 0x53419a820d0492 0x5c46f78159019a 0x16c31e813b0eee))) (q (q (w 0xc0af80050012 0x446408b4d02de 0xbc3b240058c8a 0x1dcc2d485b70ef2) (w 0x138c008876d1902 0xc004800500da 0x309a011c011169a 0x38c0628a851062)) (q (w 0x5bc00284e50046 0x156c0088c81169a 0x564066814c800b 0x340c011c05b02e2) (w 0xac04d8099070e 0xea46f7883106c2 0x5bc0af805b009e 0x19140088c81169a))))) (q (q (q (q (w 0x2a1401586bc804f 0xa040a0402f89ca 0x10b4375802f02ae 0x57c0138009018a) (w 0x32045a6816f0006 0x156c44286450022 0xc0088b4d000a 0x57c2498514800b)) (q (w 0x4404f800509c2 0x15b41324027800a 0x14013801102c6 0x9e42683e0800b) (w 0x14543d7874514cd 0x13e4bf802f83da 0x1ce00881810cf9 0x124c002815f005d))) (q (q (w 0x44039830f04ca 0xf2c55a8436805f 0x22039c35f078e 0xbfc48380cf02e2) (w 0xc0af807306c2 0x5bc0748c81169a 0x23a437840978022 0x2ec00482cf00a2)) (q (w 0x16bc3bb8c75012e 0xdf43b680050c8a 0x119401783870006 0x26631888f2812f) (w 0x25e3b680970efe 0x27e24689d11a4d 0x5bc074809708e2 0x44017876d1902)))) (q (q (q (w 0x320404f816e812f 0x296008809f8eda 0x1c7c3898daf15ad 0x106412e85f70bca) (w 0x2de185847118ea 0x38c06bc0210ee5 0x143b4816f016e 0x2de008877f0ece)) (q (w 0xd8420885930265 0x53461440e78792 0x33c2af828b008a 0x1cb4436878d0c4e) (w 0x2d340b7800502be 0x349a075c011005e 0x38c63a80eb0a9a 0x2dc3be80e70eda))) (q (q (w 0xc1be8097014a 0x5bc5a68c81070e 0x10da073c02f0022 0x10441af80730176) (w 0x39c2388c750fea 0x5bc0af80b70efa 0xe1c001837d169a 0x440028097014a)) (q (w 0x1ce3b688f3005e 0x1ce03980990ed9 0x25e008802f013d 0x16bc3ba80d70eed) (w 0x44017876d0b66 0x26407184748133 0xbc0b78073012e 0x1ce008876b0022))))))) (q (q (q (q (q (q (w 0x200a04bc0110ed5 0x17fc05340998222 0x10044188098813f 0x440b78c8107ea) (w 0x3202017c02f00e6 0x440af830f1756 0xbc0af851880e7 0x2960b587648133)) (q (w 0x1582053c0770ec9 0x91403b85d918f2 0x169c2da87790eca 0x35e01b8772816f) (w 0x1ca073c42f08e1 0x2de3ba802f016e 0xac67686bd0011 0x2645a680b706b6))) (q (q (w 0x1cc001801102be 0xc9404e40b7805e 0x57c1a58077168e 0x125c246836100ca) (w 0x124c5a6802f00e6 0x1cc0a78011016e 0x1d92039c02f0022 0x1cc47740b7981a)) (q (w 0x2845fc85cc80e7 0x3ae02d80cd0206 0xa40cd8de70d1d 0x1c43fb8ced0eee) (w 0x32045a6816f02be 0x2407180e680e3 0xc3d7885500e2 0x57c12b816f0932)))) (q (q (q (w 0x367c50040e78022 0x38c06289090242 0x181c37b41038932 0x1fdc038805d15ca) (w 0x1fc46e481030012 0x2d3400180f509e6 0x95c0b784991902 0x23b4073801102be)) (q (w 0x2ec6f5405d8eea 0x314484847106c2 0x1fdc619407181c6 0x23bc07a80710012) (w 0x1dd46408b4d0006 0x95c02e816f0932 0xbc039801102be 0x23c1b040e7800a))) (q (q (w 0x5746248209019e 0xac0a680230336 0x16c676809d0052 0x5bc0af8009065a) (w 0x1c2047cc81169a 0x27207ac0e304ea 0x1140b8814d059e 0x57c075404580b6)) (q (w 0x26c16780228207 0x11d41be838d0142 0x23c02d80450206 0x304442a80f50012) (w 0x14001805d01ce 0x12643ba8c81169a 0x57c017825702de 0x1dea011c0730022))))) (q (q (q (q (w 0x16bc3bb85870a6e 0x27404088ab05ce 0xa1c0cd814d03fe 0xa405d80bd02a6) (w 0x2e2c23884750242 0x8c017800302be 0x1db406280e3000e 0x9146cd40458022)) (q (w 0x80c3b685a90ef2 0x1ebc022805d8de2 0xf341e082030eda 0x2424279836100ca) (w 0x125c61340458046 0x349c2c8877680e7 0x23e3b680818b5e 0x1dfc2a485f70c2d))) (q (q (w 0x20a41228d970bb6 0x1d9c4b186a11a4e 0xed42db87651156 0x1db43d7808f07a6) (w 0x2c0c18287690efa 0x11e424c81290172 0x194038815502ba 0x57c0398361008a)) (q (w 0x38c003802f000a 0x1606280231212 0x73406186c11715 0x57c0028c810926) (w 0x19f407180030022 0x8447a40058022 0x8c08880050ee6 0x1d92022c0110132)))) (q (q (q (w 0x9143b2407197f2 0x2840e3812480e7 0x1bc115408f8052 0xc0028009065a) (w 0x4402284931902 0x16c01f83d280df 0x17201fcc81169a 0x454040803f0d66)) (q (w 0x1bc11e809b0eda 0x3204004836100b6 0x124c2468497169a 0x440af8005008a) (w 0x1d4011802f0006 0xc840a940058022 0x33e46214023819a 0x1ca4004863f0eee))) (q (q (w 0xc0af80630646 0x32045a6816f000a 0x944558402f8022 0x57c418803f91c6) (w 0x5bc017819b0052 0x445a680051902 0x5bc014803e808b 0x2d34640802f0336)) (q (w 0xfe002801102be 0x36e42db832d0ed9 0x49c01881c70eca 0x5bc014800702be) (w 0xda402140319902 0x23c07587748087 0x33c1b0838706de 0x11401f80030062)))))) (q (q (q (q (q (w 0x8c640802f0336 0x140b78b4d0272 0xa7202ec01102be 0x10c3b6805d005a) (w 0xfc01880cf06c2 0x66c6408003008a 0x5bc5a681390046 0xbc0af80050022)) (q (w 0x17a40e38cd4805b 0x8c0aa819b0052 0x2409a80e3018a 0x14001815f005a) (w 0x446408b4d02de 0x9a415f4023805e 0x309c01483610336 0x1af409a80e3018a))) (q (q (w 0x16c03280091062 0x2d34640802f0046 0xc008815f02de 0x35a41324003800a) (w 0x57c15081790926 0x8e04b80030022 0x1ebc1328b3703d5 0x25c15084930a2a)) (q (w 0x8c001815f0022 0x8c320804e8047 0xa8424985191332 0xc002801102be) (w 0x5c3b24003812e 0x22f425b8222800b 0x1a6c14c40118486 0x1fbc07d87e4802f)))) (q (q (q (w 0x1d92011c7570f72 0xf9c51a402983ba 0xbe185889e805b 0x21da018cd7f1629) (w 0x291458b403f83f2 0x132c20e85f70002 0x21dc36b871f0d86 0x1e9c0e987b48087)) (q (w 0x8d414f40458f52 0x1f045fb404f8082 0x187441d8ba480bb 0x1534311406f8a92) (w 0x20623d804280eb 0x1df41d885bd0ef1 0x4bc5c8408f8ed6 0x158c13788aa812f))) (q (q (w 0xa4c04b40998012 0x20cc0cd4097835e 0x884352878f04fe 0x1c8412283491a3e) (w 0xc9c3a3409b835e 0x347c4038dd0813b 0x28612281af05a2 0x31a4445809b00fd)) (q (w 0x1fe0d782250442 0x2d2c1108c750131 0x9140d7825f18d2 0xff411f85ec8133) (w 0x1e4428f87d48137 0x2ee3db87a30fa6 0x30e37e86b10681 0x2642066c4b907c5))))) (q (q (q (q (w 0x100c47440e39af2 0x39e04a800900f2 0x25a41e184791469 0xff4071898f1322) (w 0x2a94415861681c7 0x175c2e882290a92 0x26dc30b40eb8bee 0x1c643588829154a)) (q (w 0x3ac2c486490e3a 0x39a075c5f70616 0x1ba073c3730596 0x2e5c5688479033a) (w 0x36841d1406f8222 0x3d62008077048a 0x1dc294858311d1 0x1dba07dcc4d00ba))) (q (q (w 0x40e23c847b0222 0xdcc1f841158b7a 0x25c3b2411f8222 0x32ec6d680f08243) (w 0x25c5fc805100b6 0x6bc112894911d2 0x27404b405180ee 0x20d430c405b835e)) (q (w 0xc4c26a81bd0a12 0x1d9204bc8370902 0xadc037405d80ba 0xd3c004409d8ece) (w 0x2643b240f1835e 0x496349829a8133 0xc3a093c82d067d 0x4e60af817916c2)))) (q (q (q (w 0xda067c0cf02b5 0xc343b24087810e 0x50613b833e8277 0x1d920a1cd9d01d5) (w 0x2543b240d381a6 0x53e1228a16812b 0x1ee01b807b010d 0x19d2043c6630e95)) (q (w 0xb6c314415584b2 0x1b6428441578c02 0x5861d082a482b3 0x9ac245880f08e1) (w 0x125429941638a6a 0x5c616987d882d7 0x1f429685750ce1 0x175422180071736))) (q (q (w 0x10442489c50722 0x12ba003c3730222 0x27142218953021e 0x35c203ec1111226) (w 0x4445f410f8652 0x4627b80410a52 0x66a0c0c4d310bd 0x8ec12082350342)) (q (w 0x2d520c4c15f06a6 0x12a20d0c3e516ae 0x8020d7c40100ee 0x6ce24285f70572) (w 0x71e17588b115b1 0x90c69b8b5d1869 0x17320e6c3fd0082 0x1040bf82f3035a)))))))) (q (q (q (q (q (q (q (w 0x19943ef41ad87fa 0x13ea0e7c0770482 0x8941d083171326 0x74e10980770482) (w 0x2c9c5ef82870cf1 0x1d9418b8077039e 0x73e0988a5e80ef 0x1c943bc83ef0efd)) (q (w 0x2db40cd41dd8ee2 0x19c12181f11326 0x1ddc14688e51886 0x6920f5c06d0c7a) (w 0x184c3a6876f0dc2 0xc14563877d00de 0xd4429480110562 0x394c1218b7b06a6))) (q (q (w 0x1ddc14688e51886 0x1dfc3b987690c7a 0x1eac4fd41a583d6 0x44423c85030efa) (w 0x1d3457588a7021a 0x19ac44487150bbe 0x77437086d70db2 0x1dd43b281d31082)) (q (w 0x1ef43bc85a70b56 0x7ae3bf87710082 0x1df42cd86670e61 0xac44ea819b060a) (w 0x90c1a9899306a2 0x1dd42da8765009e 0xc14290805e83db 0x90c2dc83510cfe)))) (q (q (q (w 0x1dfc2b28213036a 0x1cc202fc52b0b76 0x36402381b314e6 0x1dc415e874d000e) (w 0x1c040876e800f 0x15943b8876907aa 0x43c18e38800f 0x5cc2a6876f0ad2)) (q (w 0x14ac02f80070efa 0x1dc41ea825d03da 0x1da40f5877f0aca 0x6943188daf18ea) (w 0xf9c0ac40078ee6 0x13343bf85d70d22 0x1e943a68067041a 0x2f7c1828ac70336))) (q (q (w 0x90c1a9899306a2 0x1c3bb88e51886 0x6943b887730ed2 0x23bc003c0410ece) (w 0x17e00388b6808f 0x1d340e38083104d 0x24f42db82bd0eca 0x1dfc3b88daf0efa)) (q (w 0x1772040c7690eda 0x20e3e98e2f01da 0x18c431e80070101 0xb640cd408180be) (w 0x3b60b6854d111e 0x17c07680810ee5 0x1c47a4047808e 0x1c3d74047808e))))) (q (q (q (q (w 0x1e0208767008e 0xcc42818177104d 0x2c462240478efa 0x80c581815b0156) (w 0xe9457183cb1706 0x4441b98151122a 0x5ec5638841021a 0x1d943b9804102ee)) (q (w 0x1de42d387750b56 0x7745a3815080bf 0x1a8c20e86dd0ede 0x17c3a686e510be) (w 0x1dfc5e280470f56 0x169c3b287750c62 0x97431e87710b56 0x1c3b487730ef2))) (q (q (w 0x11e3de88b711ca 0x71c02fc63d1b5d 0x1dfc3be893d104e 0x230416f8ac68103) (w 0x1c0bb808113aa 0x1d9402780470c62 0x335a027c7750b6a 0x1dfc040c74d057a)) (q (w 0x142455f864c8157 0x1a8c34e86dd0e26 0x253c0dc81d505de 0xc44055877d05c2) (w 0x13c3a6818b09b2 0x1dfc3b4800704ba 0x1d9412181af0c62 0x1dd42da804711de)))) (q (q (q (w 0x2b62027cc750082 0x24f441382b900be 0x17e3988c750efa 0x2f143b7847d0001) (w 0x1db431e81730ee2 0x17c0da87650b6e 0x11c00381770e62 0x31d429586310aca)) (q (w 0x2ac3be4001809e 0x18c43b4800118ea 0x1dc41b6876e80bf 0x16dc3b6863d02e6) (w 0x136402f81b50eca 0x31d412e80010e9a 0x1da4318877f009e 0x7dc3774001808e))) (q (q (w 0x1d2c0d587ee809f 0x2ae000828c80bf 0x1dbc4a385490a09 0x30440ce852900de) (w 0x310c47a82431b4a 0x1c0bb87310572 0x1da405580010eee 0x1be02380671a32)) (q (w 0x69c0cd810f0315 0x23d41218da5035e 0x1c020806f1886 0x19c05580010eee) (w 0xe43b8406f808e 0x2dec33588890e2a 0xccc37086d70db2 0x16c41ea874d178e)))))) (q (q (q (q (q (w 0x6c5bd40398efa 0xae42a482630ee2 0xe40bb87310292 0x1dfc003877d0206) (w 0x1c943b480ab00de 0x310c0238243035e 0x1e02080010eee 0x252c085819d0249)) (q (w 0xf9c15882e1193e 0x17ac6148b7b0ede 0x1c008817305c6 0x1bc3bb8c430486) (w 0x23d402380010156 0x3dc30c40018002 0x1e12e85f7174a 0x1d92000c0010ee5))) (q (q (w 0x6b427e401b8482 0x286c28b8a0b136a 0xe61fe824f10e6 0x1d92003c00718e9) (w 0x23bc3ba85b5039a 0xff42b48d90808f 0x11e023828c80df 0x1dba055c0011006)) (q (w 0x5e40df87310ace 0x18f43b88331116e 0x1da4318877f127a 0x1d92058cc750efa) (w 0x6c43b240ed83d2 0x4360f2876481ef 0x1d92087c21f0ec9 0x86c3b2407980f2)))) (q (q (q (w 0x52610c8764824b 0x1d920acc9010ec9 0x84c12a416d8d6e 0x5ee5a3876482ef) (w 0x1d920d2cc1b0ec9 0x23a43b241a798d2 0x6b64b087648357 0x1d920d8c86b0ec9)) (q (w 0x2f343b241b39aee 0x6fe2be87648373 0x1d920e3c1d70ec9 0x24d43b241cd971e) (w 0x776623876483af 0x1d920f2c3790ec9 0x1a943b241e99712 0x7b6647876483d7))) (q (q (w 0x1d920f8cc350ec9 0x334c3b241f79ae2 0x80666d876483f3 0x1d92102cd310ec9) (w 0x2143b241d983b2 0x82e3af8764810b 0x1d92106c5270ec9 0x30243b242138732)) (q (w 0x6a60d487648433 0x1d9210dcb730ec9 0x184c3b2421f8ab2 0x88e12f87648443) (w 0x1d92112c7210ec9 0x22ec3b242278942 0x15602a87648457 0x1d9211acb650ec9))))) (q (q (q (q (w 0x5943b240c18182 0x8ee502876482cb 0x1d92012c0250ec9 0x8443b24187830e) (w 0x8f646487648423 0x1d9211fc8bd0ec9 0x36943b24105820a 0x6d60da87648483)) (q (w 0x1d92121c37f0ec9 0x8e43b241df83be 0x7260e487648473 0x1d9203ac0750ec9) (w 0x8dc3b2412f825e 0x91613e8764846f 0x1d92123c2930ec9 0x15c3b24015802a))) (q (q (w 0x6be0d7876480af 0x1d9202dc05b0ec9 0x5c43b2416182c2 0x1fe03f876482e3) (w 0x1d92124ccf30ec9 0x6843b240f181e2 0x28605087648343 0x1d9207dc0fb0ec9)) (q (w 0x1ec3b240e781ce 0x6260c4876480f7 0x1d920e9c1d30ec9 0x53c3b240f581ea) (w 0x1460288764829f 0xa0a126c0030edd 0x57c2da88ef03a6 0x24f454641d38eea)))) (q (q (q (w 0x1dcc0e98000849f 0x57c03b805283a7 0x74c14640538ee6 0x51c26c82f080ef) (w 0x8843a6877f0e3a 0x1cc418280f9046a 0xa0c01a801b0096 0x73200dc25d02be)) (q (w 0xb844ea806b0656 0x624158801b0efa 0x31d400087690ee6 0x239402988f48037) (w 0x2e4a00dc01b0002 0x36d450b8353158e 0xa0c3b6825314aa 0x18c42d587790b6e))) (q (q (w 0x1dcc00d800102be 0x600d8c2d00ee 0x6e28e8e090a45 0x602080010ecd) (w 0x204c0cd40358162 0x1dfa025c54d04da 0x1dbc20e874d0302 0x47c3b882f30c62)) (q (w 0x9743ba863d006a 0x1ef447288b70b4e 0xd600087690ef2 0x1dd40af863d0071) (w 0xd400080ab11de 0x2a463987308073 0x1dc43b785170ace 0x431e811f07fa))))))) (q (q (q (q (q (q (w 0x12428a4053806a 0x1024110803b0e1a 0xd446c682b1060a 0x1db42db8b3506a6) (w 0x1da401a800100a6 0x1240bf80808093 0x18c43bf893d0072 0xe63be87690002)) (q (w 0x251c1e1897f0edd 0xec398898f12d2 0x153c0c2819d192a 0x176416081d70a92) (w 0x16c41fe8b350bae 0x104146877711ea 0x31d2024c0350002 0xe63be80490072))) (q (q (w 0x1260da82a31bb1 0x394c025801111e9 0xe402384f70092 0x1043b38001006a) (w 0x4609881928003 0x36bc49580fd0499 0xd63bf830b0ee2 0x1dac3b4893d0c7a)) (q (w 0x1df414a83b10c62 0xc7a01ccc750002 0x1a016c47b005a 0x1ab444e871f1052) (w 0x18c43bf851f0d52 0xec43b587750ed2 0x1b8a003c2950002 0x90c160866300e6)))) (q (q (q (w 0x1dac69e877911de 0x401c800702be 0x145a003c7750b6a 0x1c3be403983ea) (w 0x11e000876a800f 0x4e2024c5bf0375 0x682025c15f09d2 0x14e1d7807901da)) (q (w 0xfcc1d281b90bad 0x29cc069406b8b22 0x338203bc9090012 0xeec040c6ef0d3a) (w 0xfc44086a90906 0xc2c15a8a5106ea 0x1dcc5e287710e62 0x18f43bf80770ed6))) (q (q (w 0x40b583610876 0x97431885bb0aca 0x1c401806b0ed2 0x78a029c29500a6) (w 0x1a7436e86a90e26 0xfac02740778d46 0x1c940dd844107da 0x87c0f8814f0452)) (q (w 0x1b1a027c1d50b76 0x1dbc23c8a970fce 0xd8421d804e8157 0xbbc055853310c6) (w 0x1dcc6d7877100ee 0x18f43bf876b0616 0xa54000806b00a6 0x1c40186310aca))))) (q (q (q (q (w 0x13e712876904ba 0x1cd43ee80dd0089 0x5a022c7a90ede 0x1d2c36582b501ba) (w 0x13c63a401780be 0x14e03981ae809f 0x13c712805f9902 0x13e00082951006)) (q (w 0x326a03bcc050075 0x1dc5338c8d03de 0x18c43b4876b0efe 0x13241fe8d9102be) (w 0x18f4035898312d2 0x40038803009e 0xc03740079c4a 0x1c477404f82be))) (q (q (w 0xad406e88a0800f 0x1de033882480df 0x23a055c6630e61 0x1dbc3be877308f6) (w 0x11e404787728163 0xa54058408f8222 0x1c14a808f0002 0x22da047c8b70002)) (q (w 0x23e0478007023e 0x1dfc12789230a3d 0x1dbc31e87710c62 0x43b4876b0efa) (w 0x35fc692408f811e 0xbbc433833c8163 0x25445c081d50452 0x3cc0e7873281a7)))) (q (q (q (w 0x34e12e80d3033a 0x218404883890771 0x15a048c0c51bea 0x4a406683fb09e6) (w 0x9340af80710122 0xbd202bc0c5014e 0x148434f86e70262 0x7545d280f30d2a)) (q (w 0x15c5c086cf033a 0x36406f80d3060a 0x93420e80a704ba 0x1df449e803480af) (w 0x1dc40188057006b 0x11ec45b80210c7a 0x32040b78b4d0ee6 0x23c126852b0aca))) (q (q (w 0x1da414a877d0c0a 0x8600080070ed6 0xc2c07e86f901fd 0xc63be877f049e) (w 0x1dc401884ef0271 0x1df4302824d0c7a 0x90c45b876b052a 0x43b48021116e)) (q (w 0xbc47c4021811e 0x1df430281030063 0x1c3b58769052a 0x18f401a40578002) (w 0xa543be86050c62 0xef404040358ed6 0x24ac354843f090e 0x147c185802f0282)))))) (q (q (q (q (q (w 0x1cc4318877f127a 0x1df42dd85650cc6 0x64401e408184ba 0x1984343868b015a) (w 0x227434e867b0016 0xaac354812d0256 0x1d3418486f306ba 0x1df429585650102)) (q (w 0x7a46a3400b84ba 0xc0af86e3081e 0x198c3418264807b 0xd4005815f007a) (w 0x1df430287690ed6 0x840008007052a 0x1fbc06e80b08017 0x85442e4021810e))) (q (q (w 0xc2c358869b0cd6 0x2066e2800a806b 0x15e3b980570ed9 0x1a7417782170cf5) (w 0x1f54354830b113a 0x16dc14a80010176 0x2c2db8056810f 0xa5c3b182aa80af)) (q (w 0x8615b80010042 0xc2c0a184c91255 0x18f43b780210bee 0x18c4043811f07fa) (w 0x1c15b876904ba 0x15c02380810016 0x1bf434640218efa 0x1dac3bf80350c7a)))) (q (q (q (w 0x93412e82950c0a 0x843b4877d0c62 0x2e63a800b0002 0x43d0801b0f71) (w 0x72c0614021800e 0x1dc4265801b0ef2 0x1dfc3b9830b0ede 0x340cd40358ed6)) (q (w 0x12202bc73d001b 0x1de46d7866d0396 0x1bc02b841d0ee6 0x43b5877f0616) (w 0x126318863d0016 0xd84024800d02dd 0xe742bf81dd1526 0x1c00581510ede))) (q (q (w 0x373a024c7690002 0x5c3fd4057952e 0x5c0378730802f 0xd840cd860700ae) (w 0xd43b581dd1526 0x18f412e81510ede 0x1da400086310016 0x2c340064035800e)) (q (w 0x5bc0538027152e 0x402480351902 0x3645b800b000e 0x5ec013c0010631) (w 0x3204318863d001a 0x22dc006800102f6 0x2c34500400d9b8a 0x11401aca971bbe))))) (q (q (q (q (w 0x5cc2b4863d0c62 0x126003800b001a 0x1dfc3b98daf1585 0x18f431880010ed6) (w 0x15e003800d0016 0x403a8c810092 0x126005800d000e 0x15340ef81330e59)) (q (w 0x2062658ac280eb 0x1d202bc0570ed1 0x5bc5a68025152e 0x402480571902) (w 0x2c003800d0c62 0x15a401a816e804b 0x9402b8dd90006 0x2c0038001001a))) (q (q (w 0x960538026801b 0x3414780a70559 0x1dcc00086310c7a 0x1ac406a40499b8a) (w 0x14246ef86e10562 0x1e9c02284cb152e 0x43d087a90f6a 0x15a42c986310c7a)) (q (w 0x81c65f83e702e6 0x2c0248c4b03fa 0x24a022c00d000e 0x1f143dc80210996) (w 0xe3a010c0010f76 0x2a5c37e8ddf0d62 0x9743f780170036 0x1cf40678788802f)))) (q (q (q (w 0x1f9200dcac30102 0x4a438f801b1c12 0x1bc552801f0d52 0x11401080170616) (w 0x81c3b7841f0a3a 0x1cfc4a9819f0452 0x36f40b9856907ce 0x18f465f85931896)) (q (w 0x1c00582950092 0x22dc00bc00d0c62 0x1e2445a8dc08037 0x1dbc0ae8021052e) (w 0xb9424c811b022e 0x1cb430884791abe 0x81c20f8c250c7a 0x67c114836b0496))) (q (q (w 0x312c6de83e70e7e 0x6c2a68cbf0b26 0x2c14a8001002e 0x6540cc8631000e) (w 0x29c3674017801a 0x461c8c81046e 0x59a00dc017001a 0x81c20f80a31c0a)) (q (w 0x36f439f89530802 0x6c6e28cbf1896 0x18c4003800b0002 0x6e00b815f001a) (w 0x45c6af401f916e 0x30940ae86110e5a 0x81c20f80a302ce 0x312c6de873f0496))))))))) (q (q (q (q (q (q (q (q (w 0x6c00f854d197e 0x340cc801702be 0x18c4003800b0002 0x5e40c0874c801b) (w 0x1bc3b88731083a 0x70c3b7804711f2 0x1c005800d0c7a 0x90a00bc76904ba)) (q (w 0x1de42d5801b8096 0x2c00680170002 0x3400580070546 0x77200fc8b7002f) (w 0x312c614819b0ae6 0x350c6ef828b02ca 0x7c2a6800d16b2 0x5c6ec80070016))) (q (q (w 0xc2c083400798ea 0x1c472400b8efe 0xe0418381bc801b 0x142c17783430c3a) (w 0x1a7c354870319c6 0x22742b886c90dba 0x3cc13c86990d2a 0x84c0ce819b1c32)) (q (w 0x3403385bb01a2 0x1ddc2d683b104ba 0x14a404e876f0206 0xa543b4877d008e) (w 0x23d414686330ee2 0x264200bc001000e 0xb41b183e70b2e 0x1b0c36e8ce30a16)))) (q (q (q (w 0x8a41a186a90d5e 0x14c6408633002e 0xa3404e81030ede 0x1dcc1d8877d11ea) (w 0x340238001052a 0x5e3b480070a52 0x1cc43f388711371 0x11e451a8597136a)) (q (w 0xa341fe809d03b6 0x14a4006804711ea 0xec400b8769000e 0x7e000877d052a) (w 0x7c0af80b511e9 0x304400b8007001a 0x5c0038c2c802f 0x5c03b800c802f))) (q (q (w 0x7e1b58a90802f 0x3632010c0170efd 0xa32016c40f00e6 0x198c1324045800e) (w 0x58a02bc03d0093 0x124415488e10212 0x15342a982a717d2 0x1df40f9853e80cf)) (q (w 0x22744148ba5033a 0x11455186a90d5a 0xa541d880070a52 0x11c00b877f0002) (w 0x3d447a406f8ed2 0x30b40af8c81169a 0x1c14a806f00eb 0x1de0008017001a))))) (q (q (q (q (w 0x23d4081803f1945 0xa541d8877d0ee6 0x1dc0008045000e 0x1d402387690042) (w 0x340038017052a 0x16405540218002 0xdcc0e0876f0e9a 0x1b0c444871506c6)) (q (w 0x1aac3b880e30d3a 0x23d45518b7b0d52 0x1df43b587770efe 0x11400b82950762) (w 0x1c0108001001a 0x90a02cc76900de 0x1dac01e88f50cc6 0x840008045001a))) (q (q (w 0x1c6168059000e 0xf61eb84c68043 0xf202cc0f715f5 0xf8201ec953084e) (w 0x15344d78adf161e 0x2409b803c80df 0x1dfc040877100da 0x11c02c87690ee6)) (q (w 0x2a4c20f854d0a7a 0x842948bb300de 0x1c0068017008a 0x1364516403d852a) (w 0x343da87a90ea2 0x5c14b8021008a 0x136456140598002 0x1643bf87730e9a)))) (q (q (q (w 0x340108017007a 0x1cda01ec047008a 0xf9c4a9810b093e 0x66c0ab8c8a80b3) (w 0x32fc0aa816913ca 0x65413040758a9a 0xa5419c856b05ca 0x840228017001a)) (q (w 0x1dca03bc001031e 0x1abc36e8b7b00b2 0xac403b8297067e 0x112c24f844f1abe) (w 0xfcc4a987370bfe 0x1dbc023803d00ea 0xa54000817300a6 0x340108007002e))) (q (q (w 0xf600388f5008a 0x3414a800100bd 0x1ddc2d7876d007a 0xf60038c2d000e) (w 0x357c36582b10e2d 0x66c4a5860108c2 0x1dbc68a800102d2 0x129423c822902e6)) (q (w 0xd8c69b8a370a26 0x14a42a68adf131e 0xf41fe806f1766 0x1140068295002e) (w 0x50202cc0070042 0x357c18582b50bea 0xc743df87ad0e86 0x14a402c85b102ee)))))) (q (q (q (q (q (w 0x18ec2528bb30112 0x144c037858902be 0x288c51b851715be 0x468a83fd1a6e) (w 0x15340038017052a 0xf400680450042 0x12440b2806680b3 0x14a420f821d1b0a)) (q (w 0xe0c2fd405f94fe 0x19240808461087a 0x1b0c38a867308be 0x2a9435486ab0d5a) (w 0xad406e815f0616 0x9e42c4876f12da 0xedc23c8491094a 0x61c5118a370a2e))) (q (q (w 0x265c1b0822902ca 0x17c136873b124a 0x2c7c4b7892710ca 0x153401e8a7f00b2) (w 0x5c02280210c2a 0x414a8007001a 0x1df409d8772800f 0x82a006c0070ece)) (q (w 0xac40db8aef01ca 0x1dac3b98115002f 0x1c3b387790efa 0x1d9a010c8030002) (w 0x1c010852900ba 0x1d9a010c7bd1006 0x844329403d800e 0x1660388026808b)))) (q (q (q (w 0x3b449c82c901e1 0x1c240b881ab1702 0x29c31e802680bf 0x200c01e801300be) (w 0x9e472822d0042 0xb54102826700b1 0x4845c08b771976 0x1c2463a8b7b01ce)) (q (w 0x9c401803d1822 0x30445bd80250042 0xbe40b04021804e 0x32040b78009014e) (w 0x4012c1bf0032 0x1c01087670006 0xb1c10540278ffe 0x32040b780a702c2))) (q (q (w 0x1445a640598032 0x164001815f1902 0x14600080070ece 0x1f2a010c021004e) (w 0x14743b8800b083a 0x18f449e876901f6 0x162c0008c7500ba 0x8408f876f0c62)) (q (w 0xd0a005c803007a 0x832013caa30466 0x32c2a3815b16ea 0x1c245a28d8107b6) (w 0x2cac45c4067970a 0x81c10480671306 0x30e43a68801029a 0x1dc40cd841d0bbe))))) (q (q (q (q (w 0x1c7c38a877f0152 0x1aa4355869d1112 0xac41648769004e 0x5c4053807901e2) (w 0x3c31e8c7500be 0x542c580010016 0x8408f876f0c62 0x2394401803d0e12)) (q (w 0xac43e686fc8017 0x14e428e820b0bc2 0x17449e841d0dc6 0x18f43b8877f01f6) (w 0x18c43b4801b18ea 0x9340108001002a 0x1c00587670b16 0x335a005c8e51006))) (q (q (w 0x11ec318877f0086 0xf41ea807b0ede 0x3012007c77d0aca 0x24ac0db863d0cc6) (w 0xc2c0a184c90076 0xff4318877f127a 0x1dac3b4800f0ee6 0x3e00580010efa)) (q (w 0x560b5848b1909 0x5ac245890706c1 0x18a44be862c8043 0x16142bc81ad191a) (w 0x7b416480151282 0x5603586310026 0xf400580211709 0x74406381228043)))) (q (q (q (w 0xbe407088230c22 0x9e16a8a971592 0x8bc06d82bb0021 0x1b1c01f89cd0462) (w 0x9c398847d1572 0x36bc3928b85083a 0x1dbc3b5877f0ee2 0x18c400980010042)) (q (w 0x54053863d00d6 0x2c01e800f02e2 0xd82008c7730ed2 0x14cc4b48b4503c2) (w 0x441fe89831b22 0x1ac0b88015014e 0x2c000800f0c62 0x3e1ff828d007a))) (q (q (w 0x71c0cd836b0089 0x10a404f40118016 0x7c0b4819a802b 0x214c137801512a6) (w 0x36ba00acc7516f6 0x24ac23c84c912d2 0x7e3bf830b005e 0x1da449e863d002e)) (q (w 0x2c318858b0efa 0x49a00bc03d001e 0x24f4078830b0562 0x162c319806d0efe) (w 0x14a40d88549012a 0x1df4007803d002e 0xbe43a440218ed2 0x3040d28a351132))))))) (q (q (q (q (q (q (w 0x162c00581d7047a 0x1df43848a6b172e 0x3c01e871b07b6 0x9c49e801e804f) (w 0x2ddc07880090562 0x14a404a858b0016 0x3c01e8709002e 0x7e01087690efa)) (q (w 0x860d385cf02d9 0x6c45cb8a6b003e 0x1c2400580170a52 0x312a00bc03d001e) (w 0x2ecc0cd852906d6 0x5c0e48171003f 0xf400787090016 0x1dcc1b180e2802f))) (q (q (w 0x374c2a1887708c2 0x24137835501b2 0x31d411182b10b16 0x30443bf87710efa) (w 0x4841638cba804f 0x1b7401380790022 0x2a8c35486af0d86 0xac42c587690efe)) (q (w 0x39c3b780950446 0x5c63a8c1116f6 0x9e007803d0016 0x239c09783db197d) (w 0x9c2a681c913f2 0x3c38480170446 0x35a007c00b007a 0x26d437140178032)))) (q (q (q (w 0xff401688731416 0x57c3be876b002e 0x128c01d40178006 0xb443985170dc6) (w 0x5c006876b07fa 0x3c3b3815f0016 0x162006c001000e 0x5e2c5823900ae)) (q (w 0x14400cc03b0a2d 0x29ac0108b7707b6 0x5c294871b0362 0x2c000800d0e12) (w 0x3c3b3800302be 0x13c0124017800e 0x2c000828d0006 0x1c0078767002e))) (q (q (w 0x1c240e4801e8043 0x2c00b81710042 0x6200bc0070ece 0x57c02883fd14fe) (w 0x3400b8c751822 0x22006c00b001e 0x4400d8051002a 0x4c63a8b7b10a6)) (q (w 0x3c3b38017001a 0x2e00380010016 0xc2c175400d9c4a 0x18c431e877f178a) (w 0x1dac3b9810318ea 0x4006877d0ed2 0x150c331874c801f 0x18c43bf80eb17ae))))) (q (q (q (q (w 0x18f43b78771083a 0x16ac3bc83fd0136 0x1df43b4876b18ea 0x3c000800b001a) (w 0x2a007c00b185a 0x1b5456940118b56 0x1dfc5e2893d0616 0x18f408187710c62)) (q (w 0x1df464087730802 0x3c126876b0ed2 0x443bc800d18ea 0x1c4c56b40158002) (w 0x1dc4264830b0daa 0x18f428b877f08f2 0x541fe863110e6 0x1df463a80110ef2))) (q (q (w 0x57c000876b0ed2 0x2c616800f049a 0x466e2800a801f 0xbdc4268ae306c1) (w 0x4740628e030056 0x4c3ed800901c2 0x32045a6800302be 0xcea009c16f05aa)) (q (w 0x197a00ac0470096 0x166465f8dbd1b2a 0x18c4294858d0336 0x2a9c31988690f16) (w 0x5e2a683d504f6 0x2b0c2d88b7d1b5d 0x1dcc3b580170efe 0x1dc4040877e802f)))) (q (q (q (w 0x3400b8b7b1822 0x43b4876b0ee6 0x44005803d001e 0x341518c2c802f) (w 0x44005800f002e 0x1dd40098c328017 0x194585815c801b 0x1e2c01a819b0522)) (q (w 0x32fc2538ddf1abe 0x10046e4800d0a9a 0x5bc5a68c8105aa 0x3c008803d0002) (w 0x2c00a800b02be 0x22dc005c00f0002 0x3e1138244801b 0x54a008c00b11dd))) (q (q (w 0x2dc03180b9015e 0xb1c0cd81ff03d6 0x20040508b81034e 0x2c113807317b2) (w 0x1c3b382d10efa 0x2c3b685b7001a 0x3400886630ee6 0x4c00587ae8027)) (q (w 0x209c01882408027 0x1c2404c87731262 0x1df4016807317b2 0x1d9c3b581b70ed2) (w 0x16dc00680070002 0x2c3b680130022 0x9046cb877e8027 0x86c498802f0116)))))) (q (q (q (q (q (w 0x1cc5ec87090132 0x1da400387670efa 0x34000876b036e 0x1dcc41380110b6e) (w 0x1db4009817502fa 0x52c0f240138016 0xc9c63a81a70012 0x4841aa805b034a)) (q (w 0x3400580e9048e 0x5600387670e12 0x1ac4124820f0efd 0x23d4370805b0c62) (w 0x543b7831f0f5e 0x1df4331877307d2 0x2c3b6876b0ed2 0x1c2400680130e4a))) (q (q (w 0x4400380010ece 0x92402d8c10802b 0xd0c55182290efe 0x43b587690016) (w 0x5e00387670e12 0x1bbc37481910a95 0x504268848706b2 0x2b5c01784cf0c32)) (q (w 0x1dfc49e87710616 0x23d42d786310c7a 0x1dac3b4877d0b76 0x4295800b0eda) (w 0x1c5441487af001a 0x5c00cc6ab0d5a 0x1dac00a81b70e62 0x400880130016)))) (q (q (q (w 0x4e005876d0b6e 0x1a0a007c00f006d 0x3e00787730306 0x1dfc3b882291105) (w 0x6a4318863d00fe 0x3400587af11ea 0x1d34008876b0efa 0x1c00087670026)) (q (w 0x1cc400c86f2802b 0x2c0088015036e 0x4c3a6876b0ed2 0x2c3b685b70002) (w 0x560248c808027 0x1d9c3be800d001e 0x3e00980070002 0x40b7802d061d))) (q (q (w 0x26200bc15f001a 0x54006800b0142 0x1d9c0068017001e 0x4c00180070002) (w 0x6005876d0b6e 0x5c429482250335 0xf40d881c90e12 0x442db800d0a9a)) (q (w 0xe005876d0002 0x69460884171001 0x16dc40a8c750e12 0x443b3876d0006) (w 0x4006800b000e 0x2001c6350003 0x9a400040078c82 0x3631f80008017))))) (q (q (q (q (w 0x2007c1e70001 0x4f40004011827e 0x5617e80008027 0x200bc3010001) (w 0xc0c0004019826a 0x7e68b80008037 0x2010c2fb0001 0x43400040258052)) (q (w 0xa60ac8000804f 0x2015cb6f0001 0x303c000402f97fa 0xd655d80008063) (w 0x201bc5e70001 0x1e7c000403b910e 0xfe1ec8000807b 0x2021c08d0001))) (q (q (w 0x214000404583b2 0x160028000808f 0x2025c2af0001 0x414000404f8456) (w 0x11e0238c808003 0x14616981a30085 0x31f44ea802b1341 0x341464057966a)) (q (w 0x66c164804280b3 0x16e0288025021e 0x1fac139827f0699 0xb4024830e80bb) (w 0x13dc02b402d82be 0x15e00688f48093 0x4600980110011 0x3242009c00d11c9)))) (q (q (q (w 0x1dc43bf893d09a6 0x17e3a6876b0762 0x232c1018145017d 0xfcc4a983b300d2) (w 0x3c02c80531c7a 0x1340038027004a 0x2d0c2d7808280c7 0x19620787730eee)) (q (w 0x104c6eb83cb02b5 0x251c4b640678316 0x2e1c3b78b43175e 0x67429d80670a22) (w 0x18c03283271702 0x1342eb8219009e 0x15242a78289000e 0x24941a681f70366))) (q (q (w 0x459a819b0056 0x4c02c80031ca6 0x3c2948027004a 0x2e5c087840280c7) (w 0x100a032c00f06e6 0x19e0078b810a76 0x175c033810f1971 0x19e012800f124a)) (q (w 0x1f9a034c88d0045 0x1a462b80d90772 0x1dbc574818d0f12 0x12b408d811280d3) (w 0x3240348039185e 0xf141af83c10c16 0x173c1f0839d0766 0x524201803106c6)))))))) (q (q (q (q (q (w 0xcc0338229024a 0x13401082ed00ca 0x18c0138003000e 0x94109819b00a6) (w 0x3c294823b009e 0x13c00580590026 0x164109819b0476 0x3c29480250026)) (q (w 0x11a005c00f11ea 0x860af8001005a 0x2e009800f0016 0x24f43a684d31255) (w 0x1dac1d887710efe 0x1c182802b007a 0x4c0fc80030036 0xd82019c00b00b2))) (q (q (w 0x115c48b895301de 0x386c08d84f9064e 0xba408c818500aa 0x2f4057819b0c1a) (w 0x6cc367834d000e 0x459a805d0056 0x16400981f90006 0x1f2015c00d0016)) (q (w 0x259c01483fd143e 0x23d402c81e503f6 0x342948033000e 0xe1404b40298026) (w 0xacc30c8773062a 0x198c41e81c50686 0x1c7c39886b10e06 0x1c9434685670dfa)))) (q (q (q (w 0xec43b8877f127a 0x16429587670ed6 0x1df43b7825b0b76 0xa447a805f014a) (w 0xc019802b000e 0x84006800b0026 0x2e00f8013001a 0x8040084017802e)) (q (w 0xff42a2401180b2 0x24f43a6800509a6 0x268415887710efe 0x3401d801500be) (w 0xc00880590402 0x2c00b80130efa 0x1d34441876a800b 0x2cd401d87710efe))) (q (q (w 0x4400180050452 0x4c00582010efa 0x1602b8059002e 0x2008c02d1901) (w 0x646db4001801a 0xb40088b4d00e6 0x140af80130002 0x600f80170016)) (q (w 0x20440cb82c317b1 0x16400080370e12 0x30bc03087e0800b 0xd7c1e08463095a) (w 0x1ab41d986c31052 0x173c1a183e10d52 0x440338229024a 0xac411c8007009a))))) (q (q (q (w 0x7ac06c837b01c2 0xd8c00e8009040a 0x29ac01a85490096 0x14a4419853f0e36) (w 0x1040078025004e 0x1400187090b16 0x20ba004c0590002 0x14fc49e85cf0b96)) (q (w 0x81400882b1006e 0x2004022877d00e6 0x1c242c580410012 0x16400080050006) (w 0x2cc6db4001803e 0x12dc5268163005e 0x36f41b5865d0e7e 0x8fc01f819b197e))) (q (q (w 0x34001801f0a52 0x9fc6af400580b2 0x1e244664009850a 0x1bc1fe876f0046) (w 0x4a401d88f502e6 0x59423c80090036 0x2c2c49280490452 0xd8c07b80050332)) (w 0x1c5948031047e 0x7c2a6800d0a52 0x16400080030026 0x7))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,2031662),(1,1490990),(6,235),(9,240),(33,136901547188390),(40,136901479964718),(44,230),(45,1121496924005982254),(151,833264898251276334),(437,132503030833198),(900,127005875298350),(1024,96768433111086),(1558,1916975)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2481674 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (w 0x2004009836b0335 0x10c164812f00b6 0x4001870900a2 0x34616400180b2) (w 0x2 0x0 0x0 0x0))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1.H3 := by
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
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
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
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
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
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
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
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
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
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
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
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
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
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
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
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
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
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2308 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2319 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2321 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2945 := (m.upC 56 1 [57, 60, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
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
  have Z3124 := (m.sepC 60 (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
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
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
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
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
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
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h15 h55 h59 h79 h95 h123 h125 h128
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u119 := (R u55 Z2806 55)
  have u61 := (R u125 Z3124 125)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u55 Z3234 55) 63)
  have u47 := (R u63 (R u55 Z3244 55) 63)
  have u31 := (R u63 (R u55 Z3245 55) 63)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3961 u15 15) u79 79)
  have u81 := (R (R Z3962 u15 15) u79 79)
  have u33 := (R (R Z3967 u15 15) u79 79)
  have u97 := (R (R Z3968 u15 15) u79 79)
  have u50 := (R (R Z3973 u15 15) u79 79)
  have u114 := (R (R Z3974 u15 15) u79 79)
  have good : Claims4 f s2481674 := ⟨⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z4155,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,(R u82 Z1108 82),Z2047,Z2995⟩,⟨(R Z352 u79 79),(R u82 Z1319 82),Z2240,Z3493⟩,⟨Z590,(R u125 Z1493 125),Z2448,Z3854⟩,⟨Z820,(R u34 Z1800 34),(R u125 Z2744 125),Z4022⟩⟩,⟨⟨Z139,(R (R Z1177 u95 95) u119 119),Z2091,Z3112⟩,⟨Z405,Z1375,Z2266,Z3593⟩,⟨Z614,Z1532,(R (R (R Z2511 u17 17) u33 33) u50 50),Z3895⟩,⟨(R Z940 u17 17),(R Z1875 u33 33),(R Z2804 u114 114),Z4050⟩⟩,⟨⟨(R u1 Z213 1),Z1216,(R u34 Z2132 34),(R u127 (R u125 Z3166 125) 127)⟩,⟨Z459,Z1413,Z2311,Z3670⟩,⟨(R Z667 u79 79),(R (R Z1630 u31 31) u64 64),(R Z2643 u119 119),Z3934⟩,⟨(R u82 Z998 82),(R u98 Z1936 98),(R u55 Z2863 55),Z4076⟩⟩,⟨⟨Z282,(R Z1259 u17 17),(R (R Z2195 u47 47) u59 59),Z3325⟩,⟨Z541,Z1439,Z2359,Z3764⟩,⟨Z788,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R Z2697 u114 114),Z3959⟩,⟨Z1053,(R (R Z2008 u111 111) u119 119),(R (R Z2933 u59 59) u61 61),Z4122⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z4159,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,(R u82 Z1115 82),Z2054,Z3010⟩,⟨Z387,(R u82 Z1328 82),Z2250,Z3521⟩,⟨Z597,Z1503,(R (R Z2459 u47 47) u64 64),Z3861⟩,⟨(R Z824 u79 79),(R u98 Z1827 98),Z2753,Z4030⟩⟩,⟨⟨Z184,Z1182,Z2100,(R (R Z3119 u123 123) u128 128)⟩,⟨(R u1 Z423 1),(R (R Z1390 u95 95) u123 123),Z2270,Z3614⟩,⟨Z618,Z1539,(R (R (R Z2539 u81 81) u97 97) u114 114),Z3909⟩,⟨Z951,Z1887,(R u63 (R u55 Z2814 55) 63),Z4056⟩⟩,⟨⟨(R u65 Z227 65),Z1223,(R u98 Z2152 98),(R (R Z3199 u61 61) u64 64)⟩,⟨Z491,Z1424,Z2329,Z3722⟩,⟨Z675,Z1646,Z2647,Z3938⟩,⟨(R u82 Z1008 82),(R u98 Z1943 98),Z2897,Z4105⟩⟩,⟨⟨(R Z296 u66 66),Z1267,Z2205,Z3337⟩,⟨Z548,Z1444,Z2368,Z3794⟩,⟨Z792,Z1777,(R u55 Z2704 55),(R (R Z3965 u15 15) u79 79)⟩,⟨Z1065,Z2020,(R u125 Z2943 125),Z4128⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z4163,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1126,Z2058,(R Z3016 u114 114)⟩,⟨Z395,(R u82 Z1334 82),Z2255,Z3559⟩,⟨Z601,Z1510,Z2479,Z3868⟩,⟨(R u18 Z890 18),(R u98 Z1837 98),Z2782,Z4038⟩⟩,⟨⟨(R Z188 u66 66),Z1199,(R Z2111 u97 97),(R u127 (R u125 Z3152 125) 127)⟩,⟨(R u65 Z441 65),Z1394,Z2276,Z3619⟩,⟨Z637,Z1545,(R u55 Z2600 55),(R (R Z3919 u15 15) u79 79)⟩,⟨Z962,(R Z1900 u97 97),(R u63 (R u55 Z2821 55) 63),Z4062⟩⟩,⟨⟨(R u65 Z237 65),Z1227,(R u98 Z2160 98),(R u125 Z3209 125)⟩,⟨Z501,Z1428,Z2337,Z3737⟩,⟨Z716,(R (R Z1656 u95 95) u128 128),Z2680,Z3945⟩,⟨(R u82 Z1012 82),(R u98 Z1950 98),(R (R Z2906 u119 119) u128 128),Z4111⟩⟩,⟨⟨Z330,(R Z1282 u81 81),(R (R Z2219 u111 111) u123 123),Z3432⟩,⟨(R Z560 u79 79),(R (R Z1470 u31 31) u61 61),Z2374,Z3820⟩,⟨Z796,Z1781,(R u55 Z2713 55),(R (R Z3971 u15 15) u79 79)⟩,⟨(R Z1074 u81 81),Z2039,Z2958,Z4135⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z1156,Z2064,(R (R Z3093 u59 59) u64 64)⟩,⟨Z400,(R (R Z1364 u31 31) u59 59),Z2259,Z3578⟩,⟨Z608,Z1527,(R (R Z2486 u111 111) u128 128),Z3876⟩,⟨(R u82 Z910 82),(R u98 Z1841 98),Z2794,Z4044⟩⟩,⟨⟨(R u1 Z200 1),Z1212,(R Z2116 u97 97),(R u127 (R u125 Z3162 125) 127)⟩,⟨(R u65 Z449 65),Z1404,(R (R Z2302 u47 47) u61 61),Z3639⟩,⟨Z652,Z1552,Z2624,Z3928⟩,⟨(R Z967 u81 81),(R u34 Z1912 34),(R u55 Z2829 55),Z4069⟩⟩,⟨⟨Z262,Z1234,Z2170,(R u125 Z3213 125)⟩,⟨Z512,Z1433,Z2345,Z3759⟩,⟨Z721,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2691,Z3952⟩,⟨Z1043,Z1988,(R (R Z2910 u119 119) u128 128),Z4115⟩⟩,⟨⟨Z342,Z1288,Z2223,Z3458⟩,⟨Z565,(R u125 Z1480 125),Z2378,Z3837⟩,⟨Z816,Z1792,(R u125 Z2734 125),(R (R Z3977 u15 15) u79 79)⟩,⟨(R u18 Z1088 18),Z2043,Z2978,Z4139⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4156,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u82 Z1109 82),Z2051,Z3003⟩,⟨Z353,(R u82 Z1322 82),Z2241,Z3495⟩,⟨Z593,(R Z1494 u95 95),(R (R Z2456 u47 47) u64 64),Z3858⟩,⟨Z821,(R u34 Z1803 34),Z2745,Z4025⟩⟩,⟨⟨Z172,(R (R Z1179 u95 95) u119 119),Z2093,Z3113⟩,⟨Z406,Z1381,Z2267,Z3595⟩,⟨Z615,Z1534,Z2525,Z3896⟩,⟨Z948,Z1880,(R Z2805 u114 114),Z4053⟩⟩,⟨⟨(R u65 Z221 65),Z1217,(R u98 Z2145 98),(R u125 Z3175 125)⟩,⟨(R Z483 u2 2),Z1414,(R u125 Z2319 125),Z3716⟩,⟨(R Z668 u79 79),(R (R Z1631 u31 31) u64 64),(R Z2644 u123 123),Z3935⟩,⟨(R u82 Z999 82),(R u98 Z1937 98),(R u55 Z2865 55),Z4077⟩⟩,⟨⟨Z287,Z1262,(R (R Z2196 u47 47) u59 59),Z3327⟩,⟨Z542,Z1440,Z2362,Z3767⟩,⟨Z789,Z1746,(R Z2699 u114 114),Z3960⟩,⟨Z1057,(R (R Z2009 u111 111) u119 119),(R (R Z2934 u59 59) u61 61),Z4123⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4160,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u82 Z1119 82),Z2055,(R Z3012 u114 114)⟩,⟨Z388,(R u82 Z1329 82),Z2252,Z3524⟩,⟨Z598,Z1504,(R (R Z2460 u47 47) u64 64),Z3863⟩,⟨(R Z825 u79 79),(R u98 Z1828 98),Z2755,Z4033⟩⟩,⟨⟨Z185,Z1190,Z2102,(R (R Z3120 u123 123) u128 128)⟩,⟨(R u65 Z434 65),(R Z1391 u123 123),Z2271,Z3615⟩,⟨Z624,Z1540,Z2594,Z3912⟩,⟨Z952,Z1892,(R u63 (R u55 Z2815 55) 63),Z4059⟩⟩,⟨⟨(R u65 Z231 65),Z1224,(R u98 Z2154 98),(R (R Z3200 u61 61) u64 64)⟩,⟨Z492,Z1425,Z2332,Z3724⟩,⟨Z694,Z1649,(R Z2670 u50 50),Z3939⟩,⟨(R u82 Z1009 82),(R u98 Z1944 98),Z2898,Z4108⟩⟩,⟨⟨(R Z298 u66 66),Z1273,Z2211,Z3339⟩,⟨Z554,Z1446,Z2369,Z3800⟩,⟨Z793,Z1778,Z2706,(R (R Z3966 u15 15) u79 79)⟩,⟨(R Z1070 u81 81),Z2026,(R u125 Z2945 125),Z4129⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z4164,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1129,Z2059,(R Z3017 u114 114)⟩,⟨Z397,Z1337,Z2256,Z3572⟩,⟨Z604,Z1513,(R (R Z2482 u111 111) u128 128),Z3873⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u98 Z1838 98),Z2783,Z4039⟩⟩,⟨⟨(R Z190 u66 66),Z1202,(R Z2112 u97 97),(R u127 (R u125 Z3153 125) 127)⟩,⟨(R u65 Z443 65),Z1399,(R (R Z2297 u47 47) u61 61),Z3620⟩,⟨Z638,Z1546,(R u55 Z2606 55),Z3923⟩,⟨Z963,(R Z1903 u97 97),(R u63 (R u55 Z2823 55) 63),Z4063⟩⟩,⟨⟨(R u65 Z238 65),Z1228,(R u98 Z2161 98),(R u125 Z3210 125)⟩,⟨Z504,Z1429,Z2339,Z3739⟩,⟨Z718,(R (R Z1657 u95 95) u128 128),Z2681,Z3946⟩,⟨Z1021,Z1955,(R (R Z2907 u119 119) u128 128),Z4112⟩⟩,⟨⟨Z332,(R Z1285 u81 81),(R Z2220 u123 123),Z3434⟩,⟨(R Z561 u79 79),(R (R Z1471 u31 31) u61 61),Z2375,Z3823⟩,⟨Z797,Z1789,(R u125 Z2731 125),(R (R Z3972 u15 15) u79 79)⟩,⟨(R u18 Z1077 18),Z2040,(R Z2962 u123 123),Z4136⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z1158,Z2070,(R (R Z3094 u59 59) u64 64)⟩,⟨Z401,(R (R Z1366 u31 31) u59 59),Z2261,Z3579⟩,⟨Z610,Z1528,(R Z2487 u128 128),Z3878⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z1850,Z2795,Z4045⟩⟩,⟨⟨(R u1 Z201 1),Z1213,Z2117,(R u127 (R u125 Z3163 125) 127)⟩,⟨(R u65 Z450 65),Z1406,Z2307,Z3641⟩,⟨Z653,Z1606,Z2630,Z3929⟩,⟨(R u18 Z981 18),(R u34 Z1917 34),Z2859,Z4070⟩⟩,⟨⟨Z275,Z1235,Z2174,Z3220⟩,⟨Z521,Z1436,Z2356,Z3760⟩,⟨Z722,(R u98 Z1735 98),Z2692,Z3955⟩,⟨(R Z1046 u17 17),Z1991,(R Z2911 u128 128),Z4118⟩⟩,⟨⟨Z345,(R u18 Z1290 18),Z2229,Z3488⟩,⟨Z581,(R u125 Z1482 125),Z2379,Z3840⟩,⟨Z817,(R Z1794 u97 97),(R u125 Z2735 125),(R (R Z3978 u15 15) u79 79)⟩,⟨(R u18 Z1089 18),Z2044,(R Z2989 u50 50),Z4140⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4157,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u82 Z1113 82),Z2052,Z3004⟩,⟨Z383,(R u82 Z1323 82),Z2242,Z3496⟩,⟨Z594,Z1500,(R Z2457 u47 47),Z3859⟩,⟨Z822,(R u34 Z1811 34),(R u125 Z2746 125),Z4028⟩⟩,⟨⟨Z175,(R (R Z1180 u95 95) u119 119),Z2094,Z3117⟩,⟨(R u1 Z415 1),(R Z1388 u95 95),Z2268,Z3596⟩,⟨Z616,Z1536,(R (R (R Z2537 u81 81) u97 97) u114 114),(R (R Z3897 u15 15) u79 79)⟩,⟨Z949,Z1881,(R u63 (R u55 Z2808 55) 63),Z4054⟩⟩,⟨⟨(R u65 Z225 65),Z1218,(R u98 Z2148 98),Z3177⟩,⟨Z486,Z1421,(R u125 Z2321 125),Z3718⟩,⟨(R Z670 u79 79),Z1643,(R (R Z2645 u119 119) u123 123),Z3936⟩,⟨(R u82 Z1000 82),(R u98 Z1938 98),(R u55 Z2866 55),Z4078⟩⟩,⟨⟨Z288,Z1264,Z2198,Z3328⟩,⟨Z546,Z1441,Z2364,Z3771⟩,⟨Z790,Z1763,Z2700,(R (R Z3963 u15 15) u79 79)⟩,⟨Z1063,(R (R Z2010 u111 111) u119 119),(R (R Z2935 u59 59) u61 61),Z4124⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4161,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u82 Z1120 82),Z2056,(R Z3013 u114 114)⟩,⟨Z389,(R u82 Z1331 82),Z2253,Z3525⟩,⟨Z599,Z1507,Z2472,Z3864⟩,⟨(R Z827 u79 79),(R u98 Z1829 98),(R Z2776 u50 50),Z4034⟩⟩,⟨⟨Z186,Z1191,Z2103,(R (R Z3122 u123 123) u128 128)⟩,⟨(R u65 Z437 65),(R (R Z1392 u95 95) u123 123),Z2273,Z3616⟩,⟨Z626,Z1541,(R u55 Z2595 55),Z3917⟩,⟨Z960,Z1893,(R u63 (R u55 Z2817 55) 63),Z4060⟩⟩,⟨⟨(R u65 Z232 65),Z1225,(R u98 Z2157 98),(R (R Z3201 u61 61) u64 64)⟩,⟨Z497,Z1426,Z2333,Z3733⟩,⟨Z695,(R (R Z1654 u95 95) u128 128),Z2678,(R (R Z3940 u15 15) u79 79)⟩,⟨(R u82 Z1010 82),(R u98 Z1948 98),Z2901,Z4109⟩⟩,⟨⟨(R Z299 u66 66),Z1274,(R (R Z2217 u111 111) u123 123),Z3341⟩,⟨Z558,Z1447,Z2370,Z3813⟩,⟨Z794,Z1779,Z2710,(R (R Z3969 u15 15) u79 79)⟩,⟨(R Z1071 u81 81),Z2029,Z2948,Z4131⟩⟩⟩,⟨⟨⟨⟨(R u65 Z125 65),Z4166,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1130,Z2060,Z3071⟩,⟨Z398,Z1341,Z2257,Z3574⟩,⟨Z606,Z1515,(R (R Z2484 u111 111) u128 128),Z3874⟩,⟨(R u82 Z906 82),(R u98 Z1839 98),Z2789,Z4040⟩⟩,⟨⟨(R Z191 u66 66),Z1210,(R Z2114 u97 97),(R u127 (R u125 Z3154 125) 127)⟩,⟨(R u65 Z446 65),Z1400,(R (R Z2299 u47 47) u61 61),Z3632⟩,⟨Z650,Z1548,(R u55 Z2607 55),Z3924⟩,⟨(R Z964 u81 81),(R Z1904 u97 97),(R u63 (R u55 Z2824 55) 63),Z4064⟩⟩,⟨⟨(R u65 Z239 65),Z1229,(R u98 Z2163 98),(R u125 Z3211 125)⟩,⟨(R Z509 u66 66),Z1430,Z2341,Z3756⟩,⟨Z719,(R Z1658 u128 128),Z2682,Z3949⟩,⟨Z1023,Z1958,(R Z2908 u119 119),Z4113⟩⟩,⟨⟨Z333,(R Z1286 u81 81),(R (R Z2221 u111 111) u123 123),Z3452⟩,⟨(R Z563 u79 79),(R (R Z1473 u31 31) u61 61),Z2376,Z3833⟩,⟨Z814,Z1790,Z2732,(R (R Z3975 u15 15) u79 79)⟩,⟨(R u18 Z1082 18),Z2041,Z2965,Z4137⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z1161,Z2076,(R (R Z3096 u59 59) u64 64)⟩,⟨Z403,Z1369,Z2262,Z3589⟩,⟨Z612,Z1529,Z2488,Z3879⟩,⟨Z917,Z1852,(R Z2801 u114 114),Z4047⟩⟩,⟨⟨(R u1 Z211 1),Z1214,(R u34 Z2125 34),(R u127 (R u125 Z3164 125) 127)⟩,⟨(R u65 Z452 65),Z1407,(R u125 Z2308 125),Z3651⟩,⟨Z663,(R (R Z1628 u31 31) u64 64),(R (R Z2641 u119 119) u123 123),Z3930⟩,⟨(R u18 Z983 18),(R u34 Z1922 34),(R u55 Z2860 55),Z4073⟩⟩,⟨⟨Z277,Z1248,(R (R Z2191 u47 47) u59 59),Z3222⟩,⟨Z522,Z1437,Z2357,Z3762⟩,⟨Z723,(R u98 Z1736 98),(R Z2695 u114 114),Z3956⟩,⟨Z1051,(R (R Z2005 u111 111) u119 119),Z2912,Z4120⟩⟩,⟨⟨(R Z347 u79 79),(R u18 Z1302 18),Z2230,Z3489⟩,⟨Z584,(R u125 Z1483 125),Z2380,Z3841⟩,⟨Z818,(R Z1795 u97 97),Z2736,(R (R Z3979 u15 15) u79 79)⟩,⟨(R u82 Z1103 82),Z2045,Z2992,Z4153⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z4158,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u82 Z1114 82),Z2053,Z3007⟩,⟨Z384,(R u82 Z1325 82),Z2243,Z3505⟩,⟨Z595,Z1502,(R (R Z2458 u47 47) u64 64),Z3860⟩,⟨Z823,(R u98 Z1826 98),(R Z2749 u119 119),Z4029⟩⟩,⟨⟨Z176,(R (R Z1181 u95 95) u119 119),Z2097,(R (R Z3118 u123 123) u128 128)⟩,⟨(R u1 Z417 1),(R (R Z1389 u95 95) u123 123),Z2269,Z3613⟩,⟨Z617,Z1538,(R (R (R Z2538 u81 81) u97 97) u114 114),Z3903⟩,⟨Z950,Z1882,(R u63 (R u55 Z2811 55) 63),Z4055⟩⟩,⟨⟨(R u65 Z226 65),Z1222,(R u98 Z2151 98),(R (R Z3198 u61 61) u64 64)⟩,⟨Z489,Z1423,(R Z2324 u111 111),Z3719⟩,⟨Z674,Z1644,(R (R Z2646 u119 119) u123 123),Z3937⟩,⟨(R u82 Z1007 82),(R u98 Z1942 98),(R u55 Z2869 55),Z4104⟩⟩,⟨⟨(R Z295 u66 66),Z1265,Z2200,Z3333⟩,⟨Z547,Z1442,Z2367,Z3773⟩,⟨Z791,(R Z1769 u33 33),(R u55 Z2703 55),(R (R Z3964 u15 15) u79 79)⟩,⟨Z1064,Z2011,(R (R Z2938 u59 59) u61 61),Z4127⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z4162,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u82 Z1121 82),Z2057,(R Z3015 u114 114)⟩,⟨Z391,(R u82 Z1332 82),Z2254,Z3553⟩,⟨Z600,Z1509,Z2476,Z3866⟩,⟨(R Z828 u79 79),(R u98 Z1836 98),Z2781,Z4035⟩⟩,⟨⟨Z187,Z1196,Z2106,(R u127 (R u125 Z3151 125) 127)⟩,⟨(R u65 Z440 65),(R (R Z1393 u95 95) u123 123),Z2275,Z3618⟩,⟨Z628,Z1542,Z2598,Z3918⟩,⟨Z961,Z1894,(R u63 (R u55 Z2820 55) 63),Z4061⟩⟩,⟨⟨(R u65 Z233 65),Z1226,(R u98 Z2158 98),(R u125 Z3208 125)⟩,⟨Z498,Z1427,Z2335,Z3735⟩,⟨Z715,(R (R Z1655 u95 95) u128 128),Z2679,Z3944⟩,⟨(R u82 Z1011 82),(R u98 Z1949 98),Z2904,Z4110⟩⟩,⟨⟨Z329,Z1277,(R Z2218 u111 111),Z3417⟩,⟨(R Z559 u79 79),(R (R Z1469 u31 31) u61 61),Z2371,Z3816⟩,⟨Z795,Z1780,(R u55 Z2712 55),(R (R Z3970 u15 15) u79 79)⟩,⟨(R Z1072 u81 81),Z2031,(R u125 Z2956 125),Z4132⟩⟩⟩,⟨⟨⟨⟨(R u65 Z126 65),Z4167,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u55 Z1142 55),Z2063,(R (R Z3092 u59 59) u64 64)⟩,⟨Z399,(R (R Z1363 u31 31) u59 59),Z2258,Z3575⟩,⟨Z607,Z1516,(R (R Z2485 u111 111) u128 128),Z3875⟩,⟨(R u82 Z907 82),(R u98 Z1840 98),Z2793,Z4041⟩⟩,⟨⟨Z194,Z1211,(R Z2115 u97 97),(R u127 (R u125 Z3161 125) 127)⟩,⟨(R u65 Z447 65),Z1401,(R (R Z2300 u47 47) u61 61),Z3633⟩,⟨Z651,Z1551,Z2623,Z3925⟩,⟨(R Z966 u81 81),Z1905,(R u63 (R u55 Z2826 55) 63),Z4067⟩⟩,⟨⟨Z244,Z1231,Z2166,(R u125 Z3212 125)⟩,⟨(R Z510 u66 66),Z1432,Z2343,Z3758⟩,⟨Z720,(R u34 Z1719 34),Z2690,Z3951⟩,⟨Z1038,Z1985,(R (R Z2909 u119 119) u128 128),Z4114⟩⟩,⟨⟨Z336,(R Z1287 u81 81),(R (R Z2222 u111 111) u123 123),Z3456⟩,⟨(R Z564 u79 79),Z1478,Z2377,Z3835⟩,⟨Z815,Z1791,Z2733,(R (R Z3976 u15 15) u79 79)⟩,⟨(R u18 Z1083 18),Z2042,Z2966,Z4138⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z1167,Z2083,Z3111⟩,⟨Z404,Z1370,Z2265,Z3591⟩,⟨Z613,Z1530,Z2499,Z3881⟩,⟨Z937,Z1866,(R Z2802 u114 114),Z4048⟩⟩,⟨⟨(R u1 Z212 1),Z1215,(R u34 Z2128 34),(R u127 (R u125 Z3165 125) 127)⟩,⟨Z455,Z1412,(R u125 Z2310 125),Z3661⟩,⟨Z664,(R (R Z1629 u31 31) u64 64),(R (R Z2642 u119 119) u123 123),Z3931⟩,⟨(R u82 Z997 82),(R u98 Z1932 98),(R u55 Z2862 55),Z4074⟩⟩,⟨⟨Z281,(R Z1256 u17 17),(R (R Z2193 u47 47) u59 59),(R Z3229 u128 128)⟩,⟨Z532,Z1438,Z2358,Z3763⟩,⟨Z777,(R u98 Z1739 98),(R Z2696 u114 114),Z3957⟩,⟨Z1052,(R Z2006 u111 111),Z2922,Z4121⟩⟩,⟨⟨(R Z348 u79 79),(R u82 Z1316 82),Z2233,Z3491⟩,⟨Z588,(R u125 Z1491 125),Z2435,Z3848⟩,⟨Z819,(R Z1796 u97 97),(R u125 Z2743 125),(R (R Z3980 u15 15) u79 79)⟩,⟨(R u82 Z1107 82),Z2046,Z2994,Z4154⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
