import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s2332530 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 1515577) (lf 139103053717661) (lf 3473751)) (node (lf 6493974569610265067656) (lf 1646729) (lf 1117024664621220008) (lf 3539327)) (node (lf 121508719730837) (lf 1080987069697327248) (lf 66528306159669) (lf 121508719730837)) (node (lf 11544125578) (lf 66526426882073) (lf 3260675) (lf 11544125578))) (node (node (lf 13745036271623) (lf 172626681348122) (lf 106390194929471084095537184) (lf 3359079)) (node (lf 86321931657363) (lf 129206375243915) (lf 62129722712141) (lf 138548935098396)) (node (lf 53328528777233) (lf 120410953375891) (lf 1117027414004367540) (lf 53328528777233)) (node (lf 8707709976289488486540) (lf 136904298930377) (lf 3293473) (lf 8707709976289488486540))) (node (node (lf 13624270987) (lf 1745097) (lf 16242262243) (lf 3342701)) (node (lf 14429642887) (lf 1941709) (lf 139104396091565) (lf 128657491050586)) (node (lf 12081004712) (lf 14295916693) (lf 1121530463204868280) (lf 12081004712)) (node (lf 434227) (lf 121510733439179) (lf 3473719) (lf 434227))) (node (node (lf 5301723147) (lf 118211393151111) (lf 66527500755017) (lf 3252619)) (node (lf 6107127819) (lf 15101190345) (lf 1990771) (lf 6107127819)) (node (lf 7046897705) (lf 12617996332616565440534) (lf 139104597409980) (lf 7046897705)) (node (lf 12148170901) (lf 68725987057693) (lf 3260741) (lf 12148170901)))) (node (node (node (lf 9799024774) (lf 11511308765289616048152) (lf 9298167940976811344028) (lf 3440987)) (node (lf 3422773267) (lf 1663051) (lf 1630362445917470794) (lf 136349106503696)) (node (lf 8117414157133615939724) (lf 63227623530515) (lf 13724936101522781667380) (lf 8117414157133615939724)) (node (lf 4094009387) (lf 123709622509781) (lf 3416479) (lf 4094009387))) (node (node (lf 110512261177481) (lf 4094009373) (lf 123709890961569) (lf 3506535)) (node (lf 954862087250813074) (lf 129207314768011) (lf 68727060930637) (lf 1835104)) (node (lf 10805813393) (lf 981902380739747986) (lf 70926621122649) (lf 10805813393)) (node (lf 166029477330958) (lf 9150593986187843240136) (lf 3260709) (lf 166029477330958))) (node (node (lf 7453250302387237781643) (lf 47834058006599) (lf 1612345848116297766) (lf 3482023)) (node (lf 48932092911641) (lf 43435743043599) (lf 1974385) (lf 126458870415456)) (node (lf 6912548903) (lf 16443482325) (lf 68727329366109) (lf 6912548903)) (node (lf 942131) (lf 120960977617098) (lf 3359035) (lf 942131))) (node (node (lf 9731956871) (lf 1035941177416278150) (lf 13282196222757367775272) (lf 3187075)) (node (lf 14698127515) (lf 15101190289) (lf 1666395641519685682) (lf 14698127515)) (node (lf 15637749927) (lf 118761685926086) (lf 1139544861982818492) (lf 15637749927)) (node (lf 16443187381) (lf 139103322218715) (lf 3244363) (lf 16443187381)))) (node (node (node (lf 13355786375) (lf 136351858458792) (lf 6510338135) (lf 3375457)) (node (lf 14161191059) (lf 50033081278475) (lf 130307900334283) (lf 123155503644696)) (node (lf 1319063) (lf 12470512451469814947858) (lf 136905641320629) (lf 1319063)) (node (lf 11879686315) (lf 136904298930391) (lf 3547567) (lf 11879686315))) (node (node (lf 1812062219) (lf 139100905971869) (lf 1859683) (lf 3359083)) (node (lf 5838659603) (lf 1053962173263995018) (lf 13429788193594314162220) (lf 1982578)) (node (lf 15100813457) (lf 1744981) (lf 13872528070710125199416) (lf 15100813457)) (node (lf 7583703085) (lf 1794139) (lf 3408175) (lf 7583703085))) (node (node (lf 95117487743115) (lf 56630151012359) (lf 127558852821190) (lf 3424627)) (node (lf 7969822190145161576596) (lf 12322848423038629232654) (lf 13577380161132188991536) (lf 131956831289446)) (node (lf 6912532487) (lf 1761367) (lf 14020102025498824900700) (lf 6912532487)) (node (lf 1482805) (lf 990912328639266970) (lf 3506491) (lf 1482805))) (node (node (lf 927820697673220230) (lf 7047028807) (lf 132506789404841) (lf 3416479)) (node (lf 981870491076804746) (lf 16174915729) (lf 133605898215603) (lf 981870491076804746)) (node (lf 12416524425) (lf 118761685827734) (lf 8658067569) (lf 12416524425)) (node (lf 3825623079) (lf 139103053766861) (lf 3440975) (lf 3825623079)))) (node (node (node (lf 11208417415) (lf 3422904347) (lf 6376054863) (lf 3162467)) (node (lf 12013756563) (lf 129206509478091) (lf 129758144315562) (lf 119857237147676)) (node (lf 87971266216078) (lf 133605361361107) (lf 139104933028021) (lf 87971266216078)) (node (lf 11879686285) (lf 136903762043033) (lf 3277083) (lf 11879686285))) (node (node (lf 5033385995) (lf 630857) (lf 194621209395299) (lf 3506539)) (node (lf 10268893319) (lf 1679563) (lf 139104127639757) (lf 123159664394326)) (node (lf 160532187676712) (lf 7852499029) (lf 136904835801273) (lf 160532187676712)) (node (lf 132503030800529) (lf 12765570287955625001034) (lf 3522863) (lf 132503030800529))) (node (node (lf 112711552868493) (lf 127008023060679) (lf 1908841) (lf 3178869)) (node (lf 1946378259) (lf 113813011087502) (lf 16175177961) (lf 138555109113976)) (node (lf 3825541159) (lf 47834326425623) (lf 139104664527069) (lf 3825541159)) (node (lf 7852204085) (lf 53332555816989) (lf 3547567) (lf 7852204085))) (node (node (lf 10035244966473436872712) (lf 15638012103) (lf 136905372803273) (lf 3408255)) (node (lf 51131384569883) (lf 16175079569) (lf 1099011914909499570) (lf 51131384569883)) (node (lf 368683) (lf 48934106603545) (lf 8657969249) (lf 368683)) (node (lf 170428060811302) (lf 123709890928797) (lf 3162451) (lf 170428060811302))))) (node (node (node (node (lf 1138823) (lf 8120639541) (lf 139103053652125) (lf 3490135)) (node (lf 1204243) (lf 15638143177) (lf 1925227) (lf 1179664)) (node (lf 6936696433977169445004) (lf 1080987069697294480) (lf 68727597867093) (lf 6936696433977169445004)) (node (lf 15704883371) (lf 66526963769429) (lf 3293443) (lf 15704883371))) (node (node (lf 84122371432583) (lf 1548349) (lf 12987084341976450695200) (lf 3408231)) (node (lf 117108525670547) (lf 129207314800843) (lf 62129722712109) (lf 1687630)) (node (lf 53328528744465) (lf 133605092909203) (lf 1135041812513849524) (lf 53328528744465)) (node (lf 2886000655) (lf 123709622395033) (lf 3178789) (lf 2886000655))) (node (node (lf 11476885643) (lf 1745101) (lf 1892455) (lf 3285391)) (node (lf 963853893275631750) (lf 1679501) (lf 1080994218401956012) (lf 133055537627226)) (node (lf 1368103) (lf 14832836821) (lf 136904768684216) (lf 1368103)) (node (lf 7717953587) (lf 121510733439131) (lf 3522871) (lf 7717953587))) (node (node (lf 5301723143) (lf 127007486173319) (lf 66527500754985) (lf 3375481)) (node (lf 10404368996933625331722) (lf 16174932169) (lf 63228563054643) (lf 10404368996933625331722)) (node (lf 11879653543) (lf 119311441748167) (lf 139104597278908) (lf 11879653543)) (node (lf 16443154611) (lf 105181121517887267174711324) (lf 3293509) (lf 16443154611)))) (node (node (node (lf 1543626759) (lf 136901614280857) (lf 9298167940976811278492) (lf 3490139)) (node (lf 5570256915) (lf 50033081294923) (lf 1630362445917470762) (lf 138548129792016)) (node (lf 8117414155484147122316) (lf 63228026216531) (lf 13724936103172250435636) (lf 8117414155484147122316)) (node (lf 4094042157) (lf 136903762043093) (lf 3449251) (lf 4094042157))) (node (node (lf 900812294115631238) (lf 8389107757) (lf 15101304993) (lf 3211625)) (node (lf 954862087519248530) (lf 1053962173398221003) (lf 68727060930605) (lf 1884262)) (node (lf 15100813469) (lf 1089988771796639890) (lf 66528306077785) (lf 15100813469)) (node (lf 166029074677774) (lf 8265118743802991411352) (lf 3309861) (lf 166029074677774))) (node (node (lf 15944059559947) (lf 56630151028807) (lf 1612345848116068390) (lf 3539313)) (node (lf 101715631349911) (lf 1504253957890457670) (lf 70926084186217) (lf 136354475212896)) (node (lf 319495) (lf 14832803989) (lf 68727329366077) (lf 319495)) (node (lf 133602810945683) (lf 990912328639266970) (lf 3391803) (lf 133602810945683))) (node (node (lf 13892722831) (lf 1035945575462789254) (lf 13282196226605859799080) (lf 3219847)) (node (lf 120407060603019) (lf 16174932113) (lf 1666395090623021106) (lf 120407060603019)) (node (lf 12416589993) (lf 972895731106496662) (lf 1056863) (lf 12416589993)) (node (lf 12685058197) (lf 123709890977949) (lf 3342667) (lf 12685058197)))) (node (node (node (lf 10134610055) (lf 4094058539) (lf 6510338127) (lf 3440993)) (node (lf 10403111059) (lf 12175328513094859710474) (lf 130307900137643) (lf 131951596797976)) (node (lf 1269911) (lf 120410953392339) (lf 139104664576213) (lf 1269911)) (node (lf 12684992683) (lf 123709622509721) (lf 3383707) (lf 12684992683))) (node (node (lf 2885804043) (lf 139100905906333) (lf 63229100089443) (lf 3391851)) (node (lf 5838659591) (lf 6241755211) (lf 139104396091627) (lf 2031736)) (node (lf 123705863938201) (lf 7852433491) (lf 13872528070710125068344) (lf 123705863938201)) (node (lf 7583703081) (lf 51133398278219) (lf 3440943) (lf 7583703081))) (node (node (lf 95118293049483) (lf 56630687883271) (lf 127558852821158) (lf 3473779)) (node (lf 7969822190145161576584) (lf 13893198023) (lf 1657386792527921200) (lf 133056342933606)) (node (lf 127004935774343) (lf 48934106587207) (lf 14020102025498824900668) (lf 127004935774343)) (node (lf 4094074931) (lf 120410617757850) (lf 3522875) (lf 4094074931))) (node (node (lf 1187857) (lf 7047159881) (lf 136904835915977) (lf 3473789)) (node (lf 1286173) (lf 16175079625) (lf 134156727894226) (lf 1286173)) (node (lf 15637881001) (lf 118211594469526) (lf 8658067553) (lf 15637881001)) (node (lf 3825623063) (lf 121510733389981) (lf 3457359) (lf 3825623063)))) (node (node (node (lf 13355901063) (lf 172627352502314) (lf 1843297) (lf 3260771)) (node (lf 14161240211) (lf 113813212455051) (lf 129207784521898) (lf 123155772080156)) (node (lf 1318945) (lf 120410819158163) (lf 136905641074869) (lf 1318945)) (node (lf 15906250925) (lf 136904298930389) (lf 3178785) (lf 15906250925))) (node (node (lf 9597722763) (lf 696393) (lf 133606435250403) (lf 3539307)) (node (lf 14429659287) (lf 14832738507) (lf 139104127639725) (lf 136353804124246)) (node (lf 1417385) (lf 14564368595) (lf 136905574121688) (lf 1417385)) (node (lf 97318323159184) (lf 12765570287955625000986) (lf 3359031) (lf 97318323159184))) (node (node (lf 112711552966797) (lf 118210990497927) (lf 66528037642343) (lf 3277173)) (node (lf 1946378251) (lf 15101190349) (lf 16175177905) (lf 1946378251)) (node (lf 7046766631) (lf 12617996333166656897094) (lf 139104664395965) (lf 7046766631)) (node (lf 7852236853) (lf 68725718605853) (lf 3178821) (lf 7852236853))) (node (node (lf 9731956877) (lf 13490512009) (lf 136905372803241) (lf 3441023)) (node (lf 51131384602653) (lf 1080987069697327304) (lf 133605831098546) (lf 51131384602653)) (node (lf 7181017131) (lf 53332287348809) (lf 3162371) (lf 7181017131)) (node (lf 170428060811286) (lf 139103322218701) (lf 3359063) (lf 170428060811286))))) (node (node (node (node (lf 1204359) (lf 8120639529) (lf 9298167940976811344076) (lf 3359067)) (node (lf 1812127763) (lf 14564270217) (lf 59930565173323) (lf 119856431841296)) (node (lf 8117288054694580748428) (lf 1728595) (lf 68727597867061) (lf 8117288054694580748428)) (node (lf 15704875146) (lf 66526963769417) (lf 3326211) (lf 15704875146))) (node (node (lf 92919001391241) (lf 4094074909) (lf 12987084341976450662432) (lf 3424615)) (node (lf 117108525703317) (lf 120410416439435) (lf 68726792478797) (lf 1753174)) (node (lf 1297054836503805968) (lf 133605361344659) (lf 1135043461982617780) (lf 1297054836503805968)) (node (lf 166029477363750) (lf 136904298930329) (lf 3195173) (lf 166029477363750))) (node (node (lf 13624369291) (lf 14228750536) (lf 57731273482279) (lf 3375473)) (node (lf 1253401) (lf 15906611405) (lf 1135037413930401964) (lf 136354072559706)) (node (lf 335911) (lf 16443449557) (lf 1121530463204868280) (lf 335911)) (node (lf 63225475784723) (lf 121510733373595) (lf 3211577) (lf 63225475784723))) (node (node (lf 9961593089371192508422) (lf 127008023044231) (lf 66528037642313) (lf 3424633)) (node (lf 10537361555) (lf 13893181585) (lf 1666395641519816786) (lf 10537361555)) (node (lf 12416524455) (lf 119311441748119) (lf 139104060407996) (lf 12416524455)) (node (lf 12685090997) (lf 123709890978005) (lf 3342661) (lf 12685090997)))) (node (node (node (lf 4764852231) (lf 136901614182553) (lf 9298154428528259072156) (lf 3244381)) (node (lf 10403094675) (lf 58829174317131) (lf 1630362445917274154) (lf 1245208)) (node (lf 8117414157133615890572) (lf 50033618214931) (lf 139104933028083) (lf 8117414157133615890572)) (node (lf 7315267629) (lf 119311441764505) (lf 3482023) (lf 7315267629))) (node (node (lf 900812294652502150) (lf 8389107741) (lf 15101272225) (lf 3309929)) (node (lf 1237015) (lf 981897982156300426) (lf 68726792233005) (lf 1917034)) (node (lf 10805780625) (lf 1089990970819895442) (lf 70926621024345) (lf 10805780625)) (node (lf 1450033) (lf 9150562459341049888920) (lf 3326245) (lf 1450033))) (node (node (lf 42333143965709) (lf 56630687948871) (lf 1612345298024710182) (lf 3359091)) (node (lf 6789122479188201341064) (lf 1504253957890457614) (lf 62129722695729) (lf 138553498501216)) (node (lf 843815) (lf 16443416725) (lf 68727329235005) (lf 843815)) (node (lf 12081062034) (lf 120960977617050) (lf 3440955) (lf 12081062034))) (node (node (lf 13892706443) (lf 1646665) (lf 136905372803303) (lf 3375485)) (node (lf 14698111123) (lf 16175079629) (lf 134706483716307) (lf 14698111123)) (node (lf 11879653513) (lf 118761685926038) (lf 25636634718) (lf 11879653513)) (node (lf 16443220149) (lf 139103053766869) (lf 3359055) (lf 16443220149)))) (node (node (node (lf 11208351879) (lf 4094058523) (lf 6376087639) (lf 3490145)) (node (lf 12013723795) (lf 12175328519691929477130) (lf 129758144512202) (lf 136349643374616)) (node (lf 1269903) (lf 133605092925651) (lf 139104664576181) (lf 1269903)) (node (lf 15906218155) (lf 136903762043081) (lf 3211535) (lf 15906218155))) (node (node (lf 5033287691) (lf 103915929829532) (lf 194620672491619) (lf 3441003)) (node (lf 10268893331) (lf 7315497035) (lf 132507057873101) (lf 2064508)) (node (lf 123705863938193) (lf 6241853525) (lf 13872528070709319761976) (lf 123705863938193)) (node (lf 7583703057) (lf 51133398278171) (lf 3457327) (lf 7583703057))) (node (node (lf 95118293082253) (lf 118211393167559) (lf 127558852591782) (lf 3506547)) (node (lf 7969822190145161560200) (lf 13893197967) (lf 1657395039200706608) (lf 131957099724906)) (node (lf 11275657350) (lf 48934106587159) (lf 14020102025498824769596) (lf 11275657350)) (node (lf 7852171315) (lf 1810525) (lf 3309885) (lf 7852171315))) (node (node (lf 26940249612303) (lf 1646791) (lf 136904835915945) (lf 3359103)) (node (lf 33537319477275) (lf 15101141137) (lf 134156727894194) (lf 33537319477275)) (node (lf 15637749897) (lf 1777753) (lf 8658034801) (lf 15637749897)) (node (lf 3825524759) (lf 139103053766813) (lf 3490127) (lf 3825524759)))) (node (node (node (lf 13356032135) (lf 172627352502298) (lf 53332555800609) (lf 3309923)) (node (lf 14161436819) (lf 129207314784459) (lf 1941613) (lf 128653330300956)) (node (lf 18143888220177) (lf 133604958691475) (lf 139104664330421) (lf 18143888220177)) (node (lf 12684992653) (lf 123709622493337) (lf 3244321) (lf 12684992653))) (node (node (lf 13624254603) (lf 178126521466952) (lf 15705358563) (lf 3178861)) (node (lf 118207768879239) (lf 15906480331) (lf 130307900154029) (lf 123159932829786)) (node (lf 1482921) (lf 14832804051) (lf 136905574121656) (lf 1482921)) (node (lf 131953275011240) (lf 12765570287955624935450) (lf 3408183) (lf 131953275011240))) (node (node (lf 1171471) (lf 127007083520135) (lf 62129454243913) (lf 3309941)) (node (lf 6107144219) (lf 16174932173) (lf 16175145137) (lf 6107144219)) (node (lf 3825606697) (lf 12617996333166656897046) (lf 139104127525053) (lf 3825606697)) (node (lf 12416622771) (lf 68725987057749) (lf 3195205) (lf 12416622771))) (node (node (lf 11879456909) (lf 1777865) (lf 132506789159081) (lf 3473791)) (node (lf 86322065875085) (lf 1008919579920498832) (lf 2007157) (lf 86322065875085)) (node (lf 352267) (lf 66526963769431) (lf 3187075) (lf 352267)) (node (lf 170428060712982) (lf 123709890863261) (lf 3408215) (lf 170428060712982))))) (node (node (node (node (lf 1204363) (lf 8120639513) (lf 8265136760400524181660) (lf 3391835)) (node (lf 3422740499) (lf 15638012041) (lf 59930564976683) (lf 123154966773776)) (node (lf 8117414157133615939732) (lf 50033618231379) (lf 13724918087124272185396) (lf 8117414157133615939732)) (node (lf 1417261) (lf 66526963769369) (lf 3350935) (lf 1417261))) (node (node (lf 110511187435657) (lf 8389107765) (lf 15101305049) (lf 3457383)) (node (lf 810733705035423890) (lf 129206509461643) (lf 68726792478765) (lf 1785946)) (node (lf 10805813401) (lf 1089990970954121427) (lf 2039929) (lf 10805813401)) (node (lf 166029477363726) (lf 136903761928345) (lf 3227941) (lf 166029477363726))) (node (node (lf 13624500363) (lf 1630279) (lf 1612345848116297798) (lf 3457393)) (node (lf 31338296188951) (lf 1695823) (lf 1135039063399170220) (lf 138553095848026)) (node (lf 6912548903) (lf 14564368533) (lf 2072701) (lf 6912548903)) (node (lf 417811) (lf 120410684874907) (lf 3277113) (lf 417811))) (node (node (lf 9731956875) (lf 963883583378350214) (lf 66528037642281) (lf 3449251)) (node (lf 10537361547) (lf 16175079631) (lf 1666395641519816754) (lf 10537361547)) (node (lf 11342766217) (lf 118211661586583) (lf 1139544861982818492) (lf 11342766217)) (node (lf 12416622741) (lf 123709890977997) (lf 3162443) (lf 12416622741)))) (node (node (node (lf 4764917767) (lf 101716906541208) (lf 6510338139) (lf 3318163)) (node (lf 12013707411) (lf 58829979639883) (lf 1630361895557480490) (lf 117657945423896)) (node (lf 1319067) (lf 63227757748243) (lf 136905641320661) (lf 1319067)) (node (lf 7315365933) (lf 123709622509769) (lf 3514795) (lf 7315365933))) (node (node (lf 900812294652559497) (lf 11658900734476825231388) (lf 123709823844512) (lf 3342697)) (node (lf 5838675991) (lf 1053955576194228362) (lf 13429788191944845393964) (lf 1966192)) (node (lf 15100813465) (lf 1089990970954113170) (lf 13872528070710125199448) (lf 15100813465)) (node (lf 3288702993) (lf 9150593986187708924056) (lf 3359023) (lf 3288702993))) (node (node (lf 86321394720907) (lf 47834057990151) (lf 128108608643271) (lf 3391859)) (node (lf 7969714099905612644488) (lf 1504253957890424846) (lf 1657395039200706664) (lf 128658296356966)) (node (lf 6912532487) (lf 9003002018649834406036) (lf 68726792364093) (lf 6912532487)) (node (lf 16241819827) (lf 120960977551514) (lf 3473723) (lf 16241819827))) (node (node (lf 13892706439) (lf 5973286983) (lf 132506789404873) (lf 3391869)) (node (lf 14698111115) (lf 15101173905) (lf 134706483585203) (lf 14698111115)) (node (lf 15637815465) (lf 972895731106496662) (lf 8658067577) (lf 15637815465)) (node (lf 16443154581) (lf 121510733455517) (lf 3408207) (lf 16443154581)))) (node (node (node (lf 13355835527) (lf 4093992987) (lf 6376087631) (lf 3514795)) (node (lf 14161207443) (lf 120410416455883) (lf 129758144512170) (lf 1277980)) (node (lf 1237135) (lf 118211795902611) (lf 139104933028053) (lf 1237135)) (node (lf 12685025453) (lf 119311441666201) (lf 3522833) (lf 12685025453))) (node (node (lf 2885902347) (lf 138551150149804) (lf 194621209362531) (lf 3457387)) (node (lf 118207768879251) (lf 7315628109) (lf 132507057873069) (lf 119860592590926)) (node (lf 123705863905425) (lf 7852466261) (lf 136905641238745) (lf 123705863905425)) (node (lf 132503030833297) (lf 51133398212635) (lf 3506479) (lf 132503030833297))) (node (node (lf 112710479126669) (lf 127007486189767) (lf 127008761233574) (lf 3539315)) (node (lf 1269787) (lf 113813078204559) (lf 1657395039200673840) (lf 136355548954736)) (node (lf 15436406918) (lf 48934106488855) (lf 14020102025498287898684) (lf 15436406918)) (node (lf 4094107701) (lf 68725987057755) (lf 3350935) (lf 4094107701))) (node (node (lf 10035244966473436872716) (lf 14564270279) (lf 128108608430249) (lf 3383707)) (node (lf 51129505521691) (lf 16174882961) (lf 134156727763122) (lf 51129505521691)) (node (lf 1400875) (lf 53332287348821) (lf 8658034785) (lf 1400875)) (node (lf 3422871575) (lf 139103322218709) (lf 3539279) (lf 3422871575)))) (node (node (node (lf 7305658333200028598407) (lf 172627352436762) (lf 12987084341976450695256) (lf 3342691)) (node (lf 7748434236364146507923) (lf 120410282221707) (lf 68727060930667) (lf 136349911810076)) (node (lf 53328528777241) (lf 133605361377491) (lf 1135043461982863540) (lf 53328528777241)) (node (lf 15906349229) (lf 136903762026649) (lf 3277089) (lf 15906349229))) (node (node (lf 11476787339) (lf 1679561) (lf 16242229475) (lf 3244397)) (node (lf 14429642899) (lf 1810637) (lf 139104396091597) (lf 126458467762266)) (node (lf 1482925) (lf 16443416787) (lf 136905573990584) (lf 1482925)) (node (lf 1466419) (lf 12765570287405265141786) (lf 3424567) (lf 1466419))) (node (node (lf 5301739535) (lf 127008023109831) (lf 62129454243881) (lf 3342709)) (node (lf 6107127827) (lf 13893214353) (lf 132506990739632) (lf 6107127827)) (node (lf 7046832169) (lf 12617996333166656798742) (lf 139104597410012) (lf 7046832169)) (node (lf 12685058227) (lf 68725987057741) (lf 3227973) (lf 12685058227))) (node (node (lf 11879587985) (lf 1908937) (lf 1080992019110232232) (lf 3506559)) (node (lf 103914386186389) (lf 1080977173958426768) (lf 68727597867123) (lf 103914386186389)) (node (lf 876587) (lf 53332287348761) (lf 3195139) (lf 876587)) (node (lf 170427658059798) (lf 139103322218653) (lf 3424599) (lf 170427658059798))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1a0a36dc31f06d1 0x104c16546dd836a 0x1b8613e82448dbf 0xda2371c27505b1) (w 0x1b7426b46e5848e 0x16ce33385b28dcf 0x1142374c6670cc9 0xe5c12246eb8876)) (q (w 0x199433386128ddb 0x14ba309c533084a 0x19d42b6466588b6 0x19dc33a46ef8b26) (w 0x1bc62b686110ceb 0x19dc2e446f3884a 0x1bd62c686268b93 0x15b433ac6750cc5))) (q (q (w 0x1be615183c88def 0x1b8237dc1690901 0xa6c00446fd8572 0xa6e12a8261048a) (w 0x91237fc6770c89 0x18fa380c2df05ca 0x8f425785df0cc2 0x1c0e0a681a4895f)) (q (w 0x15b2382c4ed0929 0xc94158467f8cfe 0x2f41b847078012 0x1c2637e82d8817b) (w 0x69a373c45b0dcd 0x89c2a9470b82fe 0x1342386c56f0a0a 0xdc2268c1b308ce)))) (q (q (q (w 0x1882387c27504fa 0x7740e646218dfe 0x64c0ca85608e23 0x1aa41f486b48e27) (w 0xcec37e47158d4e 0xf3c1e6842f0e2f 0x1c6e28684f68e33 0x1c761c980bb019d)) (q (w 0x33a38fc5930cd9 0x18521cbc0bb072e 0x19242f947218c2e 0x17d630b85f48be7) (w 0x162c2df45b78b6e 0x181633b86048e47 0x172a2e8c58f0ba1 0x174430547258ce2))) (q (q (w 0x1816302866c8ba3 0x16b411e85870bc9 0x1ca617082448e4f 0x1cae21783fb07ee) (w 0x15b2396c3e70e51 0xb6c122467b8cf6 0x1cac1d1839d0e5f 0xfec1fb82448e63)) (q (w 0x1cd615286a28e67 0x1cde1f88297079d 0x16d2376c38d0dd9 0x4bc38e47398b1a) (w 0x1aa420886a48e3b 0x1cf639786a28e77 0x3b439fc0ef0011 0x17fe33385fe8e83))))) (q (q (q (q (w 0x192a2fdc6770bf5 0x19f2325c4d70b22 0x16d62b685b50c92 0x16442dc47438352) (w 0x1d1e2ff85f08e8b 0x19ba3a4c3f10489 0x19ac2d2474b8ce2 0x108a2d2c1390b8a)) (q (w 0x9122c7c58f0c2a 0x176c11e45c587ca 0x4e42c385ac8c2b 0x16b604b83cc8b0f) (w 0xb623a6c50d0a7d 0x1b4004474f86ce 0x1c942de47518d46 0x1d5628684f48ea7))) (q (q (w 0x17b23abc43b092d 0xbcc39945ed8cee 0x181e33886068eb3 0x9123adc56f0d65) (w 0x145c23c875d85da 0x1d86312844a8ebf 0x1aca3b1c50d0a75 0x1d7435747658aea)) (q (w 0x162e2c587608ebb 0x1d8635485770d65 0x6a42d9c5b30b7d 0x199c2f845bf83fa) (w 0x1da63a382ce8ecf 0x1afa3b5c2a50791 0x112a35fc6d30616 0x1da41af46d388b6)))) (q (q (q (w 0x42a3b4c6a50d46 0xdb23b6c4030466 0x1dc61c6876f862e 0x1af23b9c58d0c8d) (w 0x1b3634d86cd07b6 0x1dd60c9819f0931 0x18c23bbc2c1098d 0x5fc10f46778cee)) (q (w 0x1dee18283d28ef3 0x17343bec6670ca1 0x18c637f86308b9b 0x131237fc49d09bd) (w 0x6ea262c4df0582 0x98400f477f82d6 0x193638f864c8f03 0x198c29a471f8aaa))) (q (q (w 0x1354318848c8f07 0x30405f80088c63 0x6ac2d981f88f0b 0x15ea2d9c1c902fe) (w 0x42d187878cd2 0xe1c29947898272 0x1e36338864e8f17 0x188a3c7c17f0355)) (q (w 0x23c8c64f0ce2 0x9aa2bdc57d0af6 0x13fc274426b84ea 0x9ae13582d88afb) (w 0x9123c9c6710b61 0x16442e9479585c6 0x174e103878a8b23 0x19b23c5c14d0899)))))) (q (q (q (q (q (w 0x16342e045c98b92 0x10c022849a8f2f 0x1e6e15182d88f33 0x1e7601f80410935) (w 0x125a3c1c45b0f05 0x88c2b1479f8966 0x1d4c0fc47a189fa 0x1e8e259855e8ea7)) (q (w 0xf243a4c3ed0e91 0x1e9e1a285208f4b 0x193a2d9c14d0b65 0x13f42b1464f8f26) (w 0x1ea632486368f27 0x7b42af47ab8b9e 0x1e5c31347ad8aca 0x1e5e0e4821c8c4f))) (q (q (w 0x87a3d7c17f0919 0x157a3d8c48d0f56 0x19c431947b3893a 0xcaa3dbc5bd0f6b) (w 0x199c31a47b9867e 0x139424486518ca2 0x1ef62c8821a8f77 0x15923dfc14d03f1)) (q (w 0x19a42fc47c18692 0x19a42f345f98bb6 0x1cb61f2872c8bcf 0x1cfa3e1c49f0aad) (w 0x1f161e483cf0136 0xf9c122825702ad 0x1cec00e87c507ca 0x106435182a30f8f)))) (q (q (q (w 0x1f2635284150d4e 0xb8416d85c50f89 0x1f2416c806f0b8b 0x1064351873b0546) (w 0x1f2635284150d4e 0x106435185c50e75 0x171635284150d4e 0x1acc3e5c4590a75)) (q (w 0xb623e6c6e709ae 0x106435185c500de 0x1f1c35345c58d4a 0x1a9420c86a3082a) (w 0x81c35945c58b8a 0x145c37386b28f8f 0x1ad4228855f0d56 0x127424f84590862))) (q (q (w 0x18cc26a84d7091e 0x16c42c985890c8a 0xf9436e81a50b5e 0xb9c0bf82450d5e) (w 0x15ac00e82e105d2 0x1f24356873b0286 0x1a9c2e282970512 0x1a9420c86a3082a)) (q (w 0x91412b84508b63 0xa5c383831b0882 0x1ca2319c2a50012 0x5a431983cd07ca) (w 0x1d0414b815502ae 0x17143e4873b0b62 0x105435384190d46 0xe2412245b18d4a))))) (q (q (q (q (w 0x17161b9836d04aa 0x18ce1c7825506e1 0x91419d82d306e1 0xf4a319c6330b8a) (w 0x127c26a46e7863e 0x10a6214836c8e0f 0xb62333c6670c49 0xb8439e472984be)) (q (w 0xf9c1e7473d8d46 0x1f3e12a82448f93 0x1a5a3e8c3e70489 0x97c0ab47d3845a) (w 0x1cf41c483690fab 0xdaa3ebc5b1058e 0xe243eb8019003a 0x1f5e16385b10e7a))) (q (q (w 0x1f6600c801d06e5 0xdb43edc3430489 0x1f7e15f87dd8e1e 0x1a9c3ec874107a5) (w 0x1f5c354840f0fc3 0x105c3f047d78b62 0x1f5e2d887d70d46 0x1d46351806f0ea1)) (q (w 0xdc23f0c7d505b1 0x1d443f08019003a 0xe2435384170d46 0x1f5c2d88313062e) (w 0x16fa3f1c73d0fc3 0x1a0c10386dd00be 0xbd434686b30d5e 0x1c74056854105e6)))) (q (q (q (w 0x59c1b885230156 0x96409e816502d2 0x9141c7815702aa 0x1f141f383eb07d2) (w 0xc7c19087e10286 0x1f5c3f184170d4e 0x158c35a45bf8b62 0x87427e84ff0446)) (q (w 0x162433185cb0a66 0x7e42dd85bd0b26 0xf9c1e780d70392 0x1a343598245040e) (w 0xdd41c98391071e 0x1ac43f081430ad6 0x1f8c20b86a7063e 0x741b885b10fae))) (q (q (w 0x16262d885bf0032 0x1d44351801d05b1 0x103c35384130642 0x16c43eb85890d52) (w 0xb6415f87ce8b77 0xc4c3a885bb0f8a 0x104c35386a30642 0x1f5c2c486a9081e)) (q (w 0x1f542d845898b62 0x10a41e645bb803a 0x2414f82448853 0x96421483210626) (w 0x743a0811902ae 0x13fc29d86b28b7f 0xf941e645cb89fa 0xa7c0ab8259048a))))))) (q (q (q (q (q (q (w 0x1d042df83670f0a 0x104c20b86a90d4e 0x16242d885bb0d46 0x740ab45bb803a) (w 0x1c7615d83cc8b7f 0x9641b68389048a 0x1e1407683210b7e 0x104c20b86a90d4e)) (q (w 0xb5c02086a30012 0x16242d8801d0b76 0xc8405f837285af 0xdaa2ddc2d70b62) (w 0x1aa439e83170712 0x16ec3538417081e 0x2416b85b10f0a 0x55c13f84508b77))) (q (q (w 0xb5c1b4831f0882 0x16c420986a9071e 0x162420b86a70552 0x103c35445bf8b76) (w 0x1a8c15282e10d4e 0x16fe2dd85890b7e 0x103c20987350d4d 0x1f3e0b481548e6b)) (q (w 0xda418a844108a2 0xa9c39e838902ae 0x1aa416b85b1058e 0x55e2c485bb0e6a) (w 0x914189838906d1 0x16c420b86a7053e 0x1cd435485bf05ae 0x1a8a2ddc5890b76)))) (q (q (q (w 0xdc20abc5bb02ae 0x16c43ec85bb8e2e 0x55c00c82d70b12 0x1ad424f863082af) (w 0x1b7426182350aca 0xbc357813b027a 0x15ac00f82e105ce 0xb5e356817f02ae)) (q (w 0x9122c4c3450489 0x1caa2d8c345050a 0x1d0400f85b1021e 0x158c16983730e76) (w 0x16342e7821f0446 0xac431b83c7078a 0x127415e848d055e 0x11406b828902ae))) (q (q (w 0xd1421745b18d5a 0x157c39d873d021e 0xb1c1e383c506e6 0x11415c82af0562) (w 0x11416982ae878b 0xf162d883c50572 0xa7435184170d4d 0xe3c12245b18532)) (q (w 0x1a941b685bf8712 0x104c20c83c70d52 0x18c602286a3055a 0x103c35286330d51) (w 0x18c415186a7082a 0x5fc1e246318b62 0x1d021e2c6310d5a 0xb9c39d837304c2))))) (q (q (q (q (w 0x18dc246849f0d5e 0x5fc10f85cf0b1a 0xae415782b1078e 0x1a5c1e286b5045a) (w 0x1ab402280d70512 0x9841b943c58c62 0x18de15c82b08b1b 0xf14318804501d2)) (q (w 0x18c613a8244878b 0x1aaa38bc3710572 0x1ab422085b308ae 0x1acc12282070b62) (w 0x1c5c1c8838f06c6 0xc7c189805f0d62 0x4bc341868d0852 0x1a9c35281190262))) (q (q (w 0x104c20b84190d52 0x1e02214c3c502ae 0x9140048371050a 0xa9418983210536) (w 0xd0c1e6429b852e 0xdb413b85b1848a 0xf140ab829b06e6 0xa6e21486a3052e)) (q (w 0x223c0c3a10489 0xb4c39e82d70636 0x10ac1e682a50512 0x4ac098812f0546) (w 0x1a8c14b873b0232 0xa6e1e2829b0852 0x18ca16bc2770489 0x103c35286a90572)))) (q (q (q (w 0x1a8c14d86a7082a 0xf1616a829b8852 0x106435285bb06e5 0x16fa214c3c50d46) (w 0x24190836d0e3a 0x10421480170e82 0x1a9c20986a90536 0x1a8c20c86a5082e)) (q (w 0x16fc1b8429b878a 0x10a624d86ac878b 0x604355843f0b66 0x4ec22a805f040e) (w 0x1d0400f802f02ea 0xbbc341811901de 0xa6c0ab842d0e7a 0xbe346823f0d62))) (q (q (w 0x1aca0abc10f079d 0x4541e7402f805e 0xe4c18f802f0536 0xc4c1e283710722) (w 0xf1624c86ac805f 0x1d42017c02f06e5 0x1a8c16c873d0636 0x1a9420c83c90637)) (q (w 0xb62017c29b005e 0x104c19086a30ea2 0xbc39d86a906e6 0xc5c39e402f8536) (w 0x103c35482d90ea2 0x1a8c14d84150d4a 0xdcc01786a7082e 0xbc35384150d4a)))))) (q (q (q (q (q (w 0x16ce19e8244805f 0xafc1b985bb8e1e 0xf9439e4633805e 0x106420a86a70fab) (w 0xbc31986a50e76 0x150c0f48522805f 0xa6c1e446338a76 0x1f461f287d08faf)) (q (w 0x1f3636e856b0f99 0x10a23ecc10f085d 0x16bc0d2817702fe 0x1b74322814d0b26) (w 0xc5419f843f0f9a 0x97c1c485c50d56 0xb6c017873d0536 0x1a8c17386af05d2))) (q (q (w 0xf2419d87d88853 0x1a9420a86a7079e 0x10a614d873d0852 0xbc3eb83630fb1) (w 0x106435284170d4e 0x105c35383cf0852 0x1a92214c29b0852 0xf9435384150fbe)) (q (w 0x10a415f8245067a 0x1f7a214c02f04ea 0x9541e782bf0b66 0x1a9c14d82610e82) (w 0x1aa420986a3081e 0xbe214873b005e 0x1e1439a806d0e9d 0xbc35484130d46)))) (q (q (q (w 0x1e1439a80ef07a6 0x1ab214dc02f0d52 0x13a2214c6ab0866 0x15ac0e4822d0e3e) (w 0x164c13f85ca8b27 0xf54182831f0d62 0x1a5c20d83b10e2a 0x16fc1f2824507d6)) (q (w 0xda22c9c29b07ce 0x16fc2c985af84ea 0xa6c1f283e7048a 0x1c7e3c2802e8b27) (w 0x1c7c07785930799 0x1cd6088842e8e3f 0xbc1b285930536 0x189c0fe429b8e3e))) (q (q (w 0x14ea38fc44b0b27 0x774107474f89fa 0x14fc0b9847e8f9b 0xcf439a447f8a76) (w 0xe2401783690faf 0x103c35484170e7a 0x112a3efc29b0d4e 0x15ae2b584d70c42)) (q (w 0x1cd2310c16f0a85 0x116c359853b0692 0x1b740a6856b08b2 0x1f7c123825f0d56) (w 0xba417383890d5e 0x103c35186a90e7a 0xbc14d86a7082e 0x15ae089802e8537))))) (q (q (q (q (w 0x1f523efc7a90919 0x15ac1e6873b0832 0xa6c35284150d4e 0x1cf419d87348ad7) (w 0x10642b583c10e76 0xa6c35284150d4e 0x6c18d456b805e 0x15ac35387c50792)) (q (w 0x1cec3528419082a 0x1cec3ea802f0536 0x1a9420a86a70832 0xb84397402f8536) (w 0xc6e32585b88537 0x8f400087870bb5 0x7040e387888ad7 0x156c0f685248b73))) (q (q (w 0x192e19e842e8bb7 0xbcc122472f86da 0x1e1e15f842e8e77 0x10ba393c7270271) (w 0x88c2b247c584fa 0x1f861a2855e8fab 0x102a3f1c5730d69 0xdb2204c4090486)) (q (w 0xa741e7440b863e 0x1bb405e47e587e2 0x1f9e1a484f2817b 0xf323f4c319079a) (w 0xfa42b147eb87d6 0x14ec0b9853e8fdb 0xdcc13b836c82e7 0x1c7638e83d28fdf)))) (q (q (q (w 0x19d62b686750a65 0x1bc421047f189fe 0x1fd630386788fe7 0xf5c3fbc56d0772) (w 0x15aa3fcc40f0ae6 0x11523fdc28b0522 0x13ca3fec27f04ea 0x67c2af47ff8876)) (q (w 0xf2402282ae9003 0x4d417f4803879a 0x20161218241085e 0x201e247821909d5) (w 0xc1e18683070ad5 0xc361d1839d0489 0x1cea3c0c39b0f01 0x185c33f473b85da))) (q (q (w 0x97c1b948098c16 0x139430b86549017 0x5c4015480d8c16 0x204625c8494901f) (w 0x117426748138532 0x205633c856c88bb 0x19e240bc3d70fe5 0x19be2b6866f0ce2)) (q (w 0x179411e46718aa2 0x19e633685528bcb 0x15b240cc4d90a75 0x191c324867d8cfa) (w 0x180a324c4cf0c8f 0x4bc21746038c2e 0x20762c886809037 0x1992110c56d0442)))))))) (q (q (q (q (q (q (q (w 0x17642e1481f8dee 0x15b40fd86810b87 0x208e05782071043 0x20961b4801b06d9) (w 0x872378c6f1083d 0x170c0ff4827845a 0x209413483689053 0x20b616082449057)) (q (w 0x150a417c39108fd 0x20c623a845302ca 0x99a2efc5df0479 0x1144419c453003a) (w 0x114437d8456906b 0x20de236853a8df7 0x157a41cc33f0a75 0xf9c1e4483b8a1a))) (q (q (w 0x178c11e483d853a 0x20fe14e83c88bc7 0x13cc27d81e30a49 0x14d637b85349083) (w 0x12ba37bc29d0f49 0x56c23544af831a 0x20aa0adc447089a 0x17e411e48438722)) (q (w 0x182e30b860a8bf3 0x185e10e881d0ad9 0x157a40ec10f0799 0x11c156484587da) (w 0x1892423c497092a 0xfdc2af46258ece 0xeea424c5130ecf 0x157a3fac56d0fea)))) (q (q (q (w 0x934165484b8e66 0x213e12686de909b 0xda2428c2b90489 0xd242ed485384be) (w 0x19962ba86648bb7 0x1db23b8c0b70ee1 0x15dc2e9405b80b6 0x13462ba84d08ba7)) (q (w 0x20123b6c5790849 0x103c40b480587f2 0x1da60178768902f 0x22c1c5830001) (w 0x15fc00045858b0a 0x62c080008aff 0x4e22c0c5a30271 0x16a409c45a38b4e))) (q (q (w 0x4e62d581388b4f 0x8f22d4c5dd0479 0x1a042b6423d8bc2 0x165e2ec85968adb) (w 0x15fa2d5c6690c31 0x19ac2d4457f8cd6 0x168e33085a28b53 0x186a2ecc6610bbd)) (q (w 0x190c00045dd8c86 0x169e32185a68003 0x168211ec6430479 0x183c2c145a18c1e) (w 0x177e30785e28b07 0x205a2c2c5d70b09 0xae424a45d78ae6 0x178e388853e8bc3))))) (q (q (q (q (w 0x209a307c28f1099 0xb04425461981ba 0xca404e84f48c37 0x118423187268c87) (w 0x191e32384d488c3 0x1f9a330c2b90791 0xcfc27d4669867a 0x77c0e6466b89ea)) (q (w 0x158c0cf84c28d03 0xef23b3c7670fcf 0xf6c06e85570c0a 0x143c41b4605845a) (w 0x93c124856a902f 0x209e18a88528ad7 0x187a426c0970651 0xc1427b48558b0a))) (q (q (w 0x21660a1845490af 0x46242dc24708b2 0xb0441d485d815a 0x191e24f864690bf) (w 0x218606b83050799 0x19861f3831f0cc1 0x17c2431c39b102d 0x219e27288658efa)) (q (w 0xdb2434c66f0aa9 0x182c314486b8222 0xa3c12684470772 0x21be095842e90db) (w 0x131a438c73506e1 0x21d624d8873832a 0x2bc1ae4877892a 0x93c12487fa90f3)))) (q (q (q (w 0x18b62ef862c90f7 0x211a43ec78d09c9 0x215421a487f8966 0x12243d486009103) (w 0xa3c126843306b6 0x91c3cd48838616 0x12ac2548726910b 0x221e24f84ce8e4f)) (q (w 0x145c3f3c7e70abd 0x222e28b855e9113 0x14fa43bc2a310ed 0x7b4290488d89fa) (w 0x18263be8608911f 0x2a2406c80d0771 0x22460868109011a 0x1592449c01706e5))) (q (q (w 0x211a447c55f111e 0x17e418845e18bc2 0x17e614787f68623 0x9123fbc0bb06d9) (w 0x13aa44ac4010806 0xc141dc48978862 0x19062c386409133 0x223c3f0c3430fc1)) (q (w 0x135c0ae85309137 0x127c2a8489d88ce 0xda404b832c913f 0x228e12c88a186e2) (w 0x964452c46f08a1 0x228e12088a2914f 0x1142454c43109cd 0x2ec1b848ab84b2)))))) (q (q (q (q (q (w 0x137a457c247115b 0x10ec42048b184fe 0x22ce21d84949083 0x22d6289831509e5) (w 0x200a45bc25908a9 0xb2a45cc4b3097e 0x2c2c248bb8566 0x22f616782cb006a)) (q (w 0x3ac45fc2a9079d 0x23060cb84de81d7 0xf8e2ec860d07c5 0x1252306c61d0869) (w 0xa52461c4b5053a 0x231616782cb006a 0x133c26b82b7095d 0x91c1b844af88b6))) (q (q (w 0x23262c3862e918f 0x227a465c25906d1 0x78c0e6489f89fe 0x115c13c8452919b) (w 0x12cc38287a2919f 0x22cc15d88468e0b 0x9941b848d18876 0x235613e85ae91a7)) (q (w 0x235e42384ed0ac1 0x23661e7809b0655 0x90c1f3829d107a 0x2376120873a91b7) (w 0x226246fc2430e75 0x9341ad48998512 0x238e25484ce91c3 0x239639d8389085d)))) (q (q (q (w 0x239e12082751141 0x223a474c30509d1 0xabc1e748eb897e 0x200c19580070136) (w 0x163e2c7867e91db 0xfbe1f983ef0489 0x125424d82c510e5 0x23be06088d290e7)) (q (w 0x163a478c0c106e1 0x179c30a48f387aa 0x18b423445e7918a 0x23d600e8154918b) (w 0x114247bc4bf0abd 0x14fa47ac45311ea 0x18ca47cc20106ea 0x23ee2368837067e))) (q (q (w 0x125247ec83111e9 0xe2c12248ff896a 0x10c0c04901872a 0x12f624a849b097a) (w 0x22aa481c47308a1 0xddc20f48ab88e6 0x9dc41a490587ba 0xe7c122490788a2)) (q (w 0xd24319439f874e 0x24262368837074f 0x242e1a182bf0dc1 0x243612084790c65) (w 0x159246cc8d90791 0x912487c4bb0eea 0x5940aa49118972 0x204614e88109227))))) (q (q (q (q (w 0x2456120827f0c65 0x236248bc165041d 0x116422849198dfa 0x247611985649237) (w 0x145c29d491f8976 0x248e0b585429243 0x2496259847b09be 0x19220ddc1910375)) (q (w 0xc2c4704649893e 0x23f621d88fc91c3 0x249e0ee80990399 0x24a616282bd0791) (w 0x2402495c3f11075 0x912494c31f1252 0x24a4495492d857e 0x15404049299202))) (q (q (w 0x24be26085609257 0x24c612284bf1075 0x13ca499c3190e92 0x10ec45546438c86) (w 0x24de13f853a926b 0x1be249cc25f08a1 0xa5c46c493b8676 0x1dbe05f876e927b)) (q (w 0xdb249fc1950301 0x145c23f4941817e 0x250a4a2c2451287 0x79411a49438482) (w 0x13ac0ea850a928f 0x145c122494989ca 0x253608b82d89297 0x253e1a4833f0df1)))) (q (q (q (w 0x91243cc37f10f1 0x222c12248899112 0xfbc1e7488b8e92 0x91425c888e92a3) (w 0x90412a88a0911f 0x24ee1a1893a92a7 0x55247fc29911fd 0x13fc2aa4955802a)) (q (w 0x2566120840692af 0x52623181490891 0xef24adc45908a9 0x13ca4aec67f0c16) (w 0x9fc23f495f8a1e 0x1e5616e879492c3 0x24024b1c32306d9 0x1f84122496585ba))) (q (q (w 0xea24b3c4b304fa 0x16ca4b4c23f0486 0x11cc29d496b8576 0x25be23688f492db) (w 0xcec19649719062 0x25d60b1845492e7 0x25de22882830df5 0x23aa4bcc6030ca9)) (q (w 0x8342a148eb8486 0x95c481420d88ea 0x25ee185835c9207 0x462456c6ed1159) (w 0xc2c1ad497d81ca 0x260622d84d692ff 0x87a3c1c6ef0f05 0xf9c49e45d18ba2))))))) (q (q (q (q (q (q (w 0x260e270890c927b 0x1e041c883e711b1 0x223e399888e930b 0x14fa4c3c5590a75) (w 0x242c29d49898a32 0x17d431c498b8abe 0x17f643e85fc931b 0x7f243ec591043d)) (q (w 0x189c223498f8b86 0x264616d87808c4f 0x1c9a4c9c5830cb9 0xeea4cac5050a06) (w 0x10ec37d499781ba 0x266604b80088df7 0xe4c1b8499b8032 0x267e21d849a933b))) (q (q (w 0x1c224d0c22d0aad 0x9841b889a38676 0xfe412249a58b1a 0x10c448d49a787fa) (w 0xd1419d84f29353 0x158a4d6c43b1357 0x26c1e449af83be 0xe6c39d49b1879e)) (q (w 0x213619d884c9367 0x26d6084808d0219 0x21d6459843b10e9 0x241c4dbc2830489) (w 0x15424dcc43b135a 0xa34246452b8a56 0x26ee3a483cc8aa3 0x13921d3c3a70a75)))) (q (q (q (w 0x13f42a049bd8f22 0x17a62d185e8937f 0x27061b4899b06e1 0x6a24e1c745034d) (w 0xae417e431b8636 0x271e4b98370938b 0x24b24e4c0950011 0xf4c1e7892d867a)) (q (w 0x13ec46684f29397 0x273e2538552939b 0xdb44e8c27704d1 0xc7c27d49d386e6) (w 0x13cc0f184fa93ab 0x6243c449d7863e 0x275c0e684fa8313 0x1c742d849d7863e))) (q (q (w 0x11443e784568b63 0x163419d83708f9f 0xd04068426184c2 0x17442e49d98fee) (w 0xdb43f785b090bb 0x1f3a4eec32113b7 0x1d4c10e49df84b2 0x126c49f84948ea7)) (q (w 0x27861418454927f 0x11324f1c25f08ad 0x9d44e549e5848e 0x9124f4c2d913cf) (w 0x97c3e749eb84b2 0x53c0a3878893db 0x15841628406828f 0x724274414f8ac6))))) (q (q (q (q (w 0xa2424e849893df 0x91412a88ac93e3 0x27d63c684e893e7 0x7e24fbc7450349) (w 0xa9400449f98392 0xa0c13c837093f7 0x277607689dc93fb 0x14fc0b981e5041d)) (q (w 0xdb400b89d093ff 0xdd446349d186e6 0x5400b8456918f 0xdb412c85b09403) (w 0x9641b845b186e6 0x3a41fa83ce9407 0xc00380c2940b 0x282619e832a940f))) (q (q (w 0x282e12283191375 0x14f2506c46d08a5 0x89c10d4a0f868a 0xfe414d4a118382) (w 0x10cc2734a13885e 0x1c444db853c942b 0x13cc04e85e3136f 0x158250bc50d09ea)) (q (w 0x285a50cc4b90d02 0x27450c85e31356 0x285e28684f509e6 0x13d4279809d136d) (w 0xaf424d49b79356 0xa840c04a19892e 0x73409f82c1092a 0x13cc04e89b71432)))) (q (q (q (w 0xa743e449b789ea 0x2744db85e28f93 0x133a2f1c4f509e6 0x9fc2a049b78af2) (w 0x1ef42b64a1b84fa 0xf0c19e832c8f7b 0x28762d584388787 0x99a015c02b019d)) (q (w 0x10ec22b4a1f919e 0x1aac12686a49443 0x289621d84529447 0x1482513c33d0651) (w 0x1a8228fc51f0f82 0x137a3e0c3d707b2 0x187c21b4a298966 0xb2a516c5871457))) (q (q (w 0xc8c4e94a2f851e 0x1a641f086c69463 0x1e1c20646998f82 0x14342b046c7885e) (w 0x1f0602086e68f0f 0xa2e148828b060d 0x215a148c2c50985 0x904206430789fa)) (q (w 0x1a643664857847e 0x158414885628d33 0xbbc17a82448523 0x1ccc3a484068d9b) (w 0x28ce1a48895057e 0xc06180823f0605 0x137a181c24305f9 0x9d42284a3582d6)))))) (q (q (q (q (q (w 0x159223ec47d146f 0x137a519c5611466 0x113c1b44a3988da 0x28f63be84ea9477) (w 0x157a51fc4b30ac1 0xa3c1de4a418a32 0x291617b82449487 0x111a312c625088d)) (q (w 0x1413449bd937a 0x1922523c32d1142 0x8c42b146498ae2 0x292e0bf848a9493) (w 0x293614182770dd5 0x293e09d848111e9 0x912528c5b70351 0x1f8c3544a5388e6))) (q (q (w 0x257606e895c8fc7 0x120252ac30b132d 0xe043484a5784fe 0xdfc365469186fa) (w 0x1a3a348c6910d2a 0x13aa347c6b9070e 0xbfa34ac4470f22 0x1aea35cc2410486)) (q (w 0x154a347c6910d1e 0xa7c1e545538c9a 0x9e4415429f87ce 0x17a4149464d86d2) (w 0xfdc26185688527 0x25446644c38486 0x26ac18a836d09e6 0x25e427545e98cd6)))) (q (q (q (w 0x1312348c30b12f6 0x9e42a144c588f6 0x92446246bb86d2 0x1e461f587188493) (w 0x158c28ec51d0489 0x231609f87770582 0x28cc2b182c10b11 0x2132466c27d1216)) (q (w 0x26c1e1484d86ca 0x211628988448787 0x255a383c5710e0d 0x15c43e149578ade) (w 0x25e620a897a8f87 0x2412307c4170c1d 0x9f447349058822 0x238620b88e091cf))) (q (q (w 0x1aea4bdc5790845 0x15e444346bb872a 0x131609d84c4910f 0x207a124c24d0491) (w 0x15bc3f8481f8aea 0x1bc62bc86f08fe3 0x261244ec5751139 0x106443649858736)) (q (w 0x11762bc845c90db 0x238a482c5731209 0x104443c48e38ae2 0x25fe20a897e90f3) (w 0xb324a9c39512a5 0x104c4bd4a598826 0x227e2ba889e92f7 0x17e2378c4130de1))))) (q (q (q (q (w 0x106444145f9882e 0x12be2ba84ae9107 0x1044126805f059d 0x19ac29284f48823) (w 0x224e00988928a4b 0x20ce375843b1065 0x27a252dc4330891 0xa3c3024a5d8546)) (q (w 0x297e126844a8c0b 0xdc2530c2b90559 0x47c34b426984d2 0x114c4678480823f) (w 0x1254023818094c7 0x23242344a65892e 0x7b60f6853c88d3 0x1c52464c22d12ad))) (q (q (w 0x115a52ac3d514aa 0xa3c1e24a1f943e 0xa9c13543c58512 0xa3c1df426b8006) (w 0x29a6147848e94cf 0xb2535c33f06d9 0x147c4974a6d850e 0xff42df451f8982)) (q (w 0x29be22d8530925f 0x29c628b83430a7d 0x29ce13f827d0a85 0x19be2b7866f12ad) (w 0xc1e1dd83070aa9 0x19fc377860b0cda 0x7ee0e481fa94eb 0x158a2a9c55309cd)))) (q (q (q (w 0x194427348019002 0x19460e484331496 0x193e273864f0349 0x1ec253bc50d0a79) (w 0x1edc0fc47b182fe 0x724219814d1496 0xad4199862c8f6f 0x139c138815f08d6)) (q (w 0x1124226848f09d6 0x10cc0bf87b7034a 0x17043d486f50e72 0x7240fc85bd0f1a) (w 0x16cc41245bd829a 0x17060a6871e8b67 0x163a316c0ad06d9 0x15dc379471f8aee))) (q (q (w 0x69c2db82cc8e73 0x27de4fb856c8f6f 0x1b6a53cc31f13b5 0x19f253dc27504fa) (w 0xcc0c44a7d8ae2 0xdb2019c1a9034a 0x71c0ff41899392 0x1f8c28c87609393)) (q (w 0x27be18589ee94ff 0x1b3a540c6dd0d5d 0x1b3e0d4870b029a 0x292a541c16b0379) (w 0x1c0e64a85893e 0xeb61a283ac950f 0xef2544c24d059d 0xf742ef45d18ba2))))))))) (q (q (q (q (q (q (q (q (w 0xf7c1ee85e49517 0x2a36154849a87bb 0x2a2a547c3850849 0x5e42c34a8b87be) (w 0x14ae295841e9523 0x2a4e10282030b0d 0x13c0814a958956 0x2a663d4848a952f)) (q (w 0x14f254dc3d70845 0x2a6453e4a9d88da 0x21f42b64a9f893e 0x1bfe22c86fe90fb) (w 0x2a8625a829d0931 0x2a8e27d866b0651 0xc1a552c8630e75 0x24f2183c74b0c0e))) (q (q (w 0x15c454d493d8486 0x2a9e186842e9537 0xc32554c8b10e91 0xf644cb4aab8582) (w 0x23a627e88e8955b 0x2abe39d839b085d 0x1b32558c3470219 0x158a559c42f073a)) (q (w 0x8a42c04ab58a1a 0x29be2ba8a6e956f 0x24fc077879d13d1 0x5140fc4ab98546) (w 0x10e42244abb840a 0x2afe1c2841e957b 0x28e23dec17f0f79 0x16ac21a4ac1893a)))) (q (q (q (w 0x145c3ca4ac38b02 0x2b1e21d8a16958b 0x139a251c4a31495 0x187409c84350a02) (w 0x2b2604e81cc8a03 0x1352565c5130ac5 0x226a0c5c18b031e 0x63e1f4842f1556)) (q (w 0x10ba555c27f0e65 0x2b3e1798acd8e66 0x1262568c7d9079d 0x29120cdc1910336) (w 0x5fc10d4a4585e2 0xa5412582ca95a7 0x158214ac5eb0bca 0x12c22f5c1e903ca))) (q (q (w 0xa3c3d746418c82 0x2b563c0842e8f5f 0x1a9a09bc1371565 0x11522ebc6b50bae) (w 0x9343c54ab3848e 0x13bc27885e295af 0x67c0cb8a3889df 0xd0c14183aa89e3)) (q (w 0x21a2141c53f0a7a 0x1f1c346486987ae 0x1464105853e8f8f 0x2b6e286864295b3) (w 0x1a0a3a1c14d0e85 0x6a456ec6a300be 0x2341a680aa95bf 0x2b8615f82fc811b))))) (q (q (q (q (w 0x2a22571c77f0a85 0x185a528c14d14a2 0x58c26f4ae5837e 0x2ba645889c495cf) (w 0x422575c46d0a85 0x2af2576c23300aa 0x72430b4abd8b56 0x297e0a68a5e95df)) (q (w 0x342578c90b0209 0xc2c2754af3814a 0x6740824af58392 0x274388419d846e) (w 0x37c0708582813b 0x91c48d89b695ef 0x16962d282089237 0x1a5a1e8c30507a1))) (q (q (w 0x9ec0694af987b2 0x2bee0a68a5a84f7 0x292a57ec15514c5 0x17c3424aff8866) (w 0xd2c05446858d6e 0x299235bc1030212 0xafc2024b018966 0xebe12183ae9607)) (q (w 0xdc2582ca571271 0x21342794b0784be 0x1c22584c50d0e9a 0x29ac290470984be) (w 0x6d426b4a6b8f4e 0x127c3384b0b88b6 0x2c360778a788ce3 0xb604082810059)))) (q (q (q (w 0x232536c17514d9 0x1064544408d83de 0x106620b8a2e83df 0x2a3a517c40f1559) (w 0x103c54d4a898826 0x2a6e2bb8abe951f 0x1d9a556c5751615 0x4fc28f476787ee)) (q (w 0x184e2bb86128a3f 0x2952434c57310d1 0x15dc2954a55805e 0x2a262bb8a888a57) (w 0x290a54dc4131535 0x144c3b34417882e 0x245613e89148ecf 0x191a20ac4150d21))) (q (q (w 0x103c43446478ae2 0xa562098294881f 0x271a181c2410605 0x502209c893002e) (w 0x37434e4195832a 0xfe4558842e8d23 0x271e1ce873a90d3 0x1c345164a43885e)) (q (w 0x134624f8a8509a2 0x20aa386c3b70919 0x28b618f883d0b7e 0x24e44f181691609) (w 0x2ac618f83c89273 0xbbc36685bf0e5d 0x232e46582448e5f 0x1c2a464c3db1191)))))) (q (q (q (q (q (w 0xa3c3db4abf80be 0x2c2e11187b0960b 0x159a587c1230d05 0x2c3c3464567893a) (w 0x2c4e11881409623 0x9c44a8aed020e 0x13da012c0a1004a 0x2be43534aed862a)) (q (w 0x2c561fa83cc95f3 0x1ab43538a670d45 0x42e0f0810a94cf 0x9a20f0c3750c59) (w 0x274c19682410676 0x1e7c0c9851e84d3 0x64c5804b179602 0x91c4564b198f3e))) (q (q (w 0x2aa62ae8aa89637 0x1a8a0f1c1e3135d 0xf8434b49af9446 0x2bfc3584b1d8d6a) (w 0x13ea57fc6ad0d56 0xab204cc0990136 0x19a420242d585aa 0x1a5c0908682963f)) (q (w 0x51e0e181468243 0x2c8640082350ac5 0x1e6c49f8263087d 0x1632131c0030546) (w 0x9860028261065a 0x212a209c0050825 0x2bb22c6c23f0972 0xc542e24aed8a26)))) (q (q (q (w 0x33a2e2c2db0536 0x245417f4b238682 0x200c15483c8964b 0x16fc160889a964f) (w 0x17343cb4b298722 0x270e4e186568b9b 0xb9c16d87670535 0x16fc18f883c9657)) (q (w 0x200a596c389111e 0x462597c2430632 0x2fc4b14b3180da 0x22fe07788be92c7) (w 0x241a599c9eb0db5 0x58c2624b3588da 0x13164b7846d08a6 0xe4440b83151085))) (q (q (w 0x146c1078542902f 0x2cde41b883108da 0x2ce628689ff1569 0x20ba59dc2db0b7d) (w 0xe4419e834910a6 0xbcc3e888e4967b 0x2cbe3e88b2e967f 0x2a9a5a0c8170e75)) (q (w 0x4bc17982ed0fa2 0x34c0f380aa954f 0xb0424a40ab819e 0x2c1602f8b049687) (w 0x15bc06e8809082d 0x1a5c35686a30d6a 0x202601786b30d4e 0x2d1600b801306e1))))) (q (q (q (q (w 0x1ad424f85710c09 0x1a5c35386ad0d46 0x1b5a302c02f0d5e 0x2c0a2b7c56f0ae2) (w 0xe1c29a4b478606 0x1f1c359868d0d52 0x8b42e84b49805e 0x1746147802f01ba)) (q (w 0x123420b82170f85 0x1bbc3d4860b0cda 0x127c2b88a7d0cfe 0xbcc4d34217805e) (w 0xbc5728a749697 0xb14334840c94eb 0x29d2206c8d10876 0xf544044ae581ba))) (q (q (w 0x20265a588571682 0x20ac19e842b0d8d 0x20245a58857081a 0x8fc12084048d8f) (w 0x10240948b469013 0x77c54b48578d8e 0x13dc0048113039a 0xcf41a5834906da)) (q (w 0x102415f84050b66 0x1b1c5a389631012 0x16d40d5440990ae 0x2c7a2d9c02f029a) (w 0x16d6468843b058a 0x85a363c02f0b1d 0x1a8c35786ad051e 0x1a9c10bc3d50812)))) (q (q (q (w 0x2a5e1168ae490af 0x1a5a572c4090d5d 0x10242b783d5152e 0x52650e8148963f) (w 0x269c13689950c2a 0x12a428188d10d56 0xf542ab8555093a 0x20543a5848309c2)) (q (w 0x140e017867b0cce 0xbc420889910e9 0x2ec13d88ac9133 0x161a13dc2010f8e) (w 0xcdc2f286150292 0x238c13d87830a62 0x9b444c86ab08b6 0x140c113822b134e))) (q (q (w 0x215c24184e107aa 0x198c32288150c0e 0x15bc33d86670dde 0xff41fc8ae50812) (w 0x1acc0178b1f0256 0x1b2454d89948293 0x2bdc0a886d284f7 0x9ec4ca81390496)) (q (w 0x20ac18283b90526 0x12a4255850501c2 0x6cc26b4151805e 0x1554357815108ce) (w 0x1d2c3038a750aae 0x191433f8721102a 0xbc33d86670dde 0x1c9c2a5889c82a3))))))) (q (q (q (q (q (q (w 0x1bc454d89b70706 0x1abc35586a908b6 0x198c0a882270d46 0x19fc37787210c8a) (w 0x16d4359856f005e 0x10241ea81491012 0x52635388570906 0x24d420689a70b69)) (q (w 0x20ba0a8c149042e 0x854410424b926e 0xda405683050776 0x9d438785550402) (w 0x181c12584fd14e6 0x269c01788150e96 0x8561ea8a970d2e 0xa2423f84ed10e5))) (q (q (w 0xf5441583050772 0x202410b88150c0e 0x10240a48151042a 0x91c4d44149805e) (w 0x1dcc20c8489110e 0x19b433985ed0cee 0x54614787c3093e 0x1aba10ac0950e21)) (q (w 0x10240a482178ae2 0x14ec22784f28293 0x1ad40a486a68497 0x2c0a13dc4270293) (w 0x52613d81490686 0x1eba13dc1810931 0x265c34e4293893e 0x27321fcc02f0bf2)))) (q (q (q (w 0x181c1fc43fd92c6 0x1a9c1fcc02f102a 0x9d41b483050d46 0x5241ff873307aa) (w 0x10363b286ae8813 0x1032233c25b0179 0x52420485038eb2 0x141601786ee8813)) (q (w 0x15be01787c71041 0x1a9c2dac5f90d59 0x16d2339c76107aa 0x19cc35145b587aa) (w 0x91c36f869a8ce7 0xc1420b836901ba 0x19fc1fc86070bea 0x1ab4017828f102a))) (q (q (w 0xf543b086a30d4e 0x1d842da43f98812 0x100c20088cb060a 0xfe420486a70d46) (w 0x102433943f98292 0xfe421e83fd060a 0x28405b80ce87f3 0x22d44ef8244816f)) (q (w 0x234421d88ef058a 0xc1437286d28813 0x1a5c3578997029a 0x181c01786ab0d66) (w 0xbc33d8667102a 0xfec1fb824505e6 0x5241fc840907aa 0x140c3b045b58d52))))) (q (q (q (q (w 0x22c2281c1490b6a 0xffc35445b58966 0x101a281c5030292 0x234421d82c5116a) (w 0x140e28186a68ce7 0x101a33bc23f12b1 0x20ac19e8407857e 0xfe433986770d3b)) (q (w 0x23ca339c41b0292 0x140c017841b0ec2 0x1a76399869c8dcb 0x234434e82f30ced) (w 0x1d8420683ff0966 0x19ce33985028d3b 0x5b40dc80d51621 0x404119814102d6))) (q (q (w 0x23542da88d70462 0x100c08d84b3048a 0x2c6c22540d58802 0x1abc22d814d1692) (w 0x100c20d86ab0d66 0x102434e867b0cce 0x1b94281867301aa 0x356017814907f2)) (q (w 0x4062868aab0a75 0xdc40f280bb041d 0x1d54576844f029e 0x5cc29d874d0e22) (w 0x13d20b6c9630a1a 0x258c0b6843d0e22 0x354080874d0a1a 0xc8c388416d8292)))) (q (q (q (w 0x11cc21e864d09ea 0x14ec3a6816d112a 0x5b60a480d50a1a 0x25ac0f287750469) (w 0x14340808677029e 0x1aba080c33d0e9a 0x1aa42c783f98af2 0x2c443544409805e)) (q (w 0x40c02784090a07 0x2411881e701ce 0x22b40608111041e 0x11e413c89fd0646) (w 0x4041ff8403112a 0xf540b68ac70c9a 0x143429d81730e9a 0x1cca06ac14901aa))) (q (q (w 0x242c06a4101871e 0x1a8c37886ae81ab 0x5263ad86b48207 0x2a043568b050d05) (w 0xbc167416d805e 0x85e10b86b483cf 0x20aa167c431127d 0x1b421a1c33d0686)) (q (w 0x1bb43fb4409829a 0x19ce3fb868c8b1f 0x1a0c540805f0635 0xbc3fa431b8d5e) (w 0x1b462598a328d3b 0x3544158343148d 0x23242e486188dcb 0x269c49788a28b93)))))) (q (q (q (q (q (w 0xd6e017835a8ddf 0x1082212c02f0849 0xbc1de4421805e 0xeee01783ba877b) (w 0x108a1dcc02f0771 0xbc20f4423805e 0xd7e017835e883f 0xd721b0c02f06c1)) (q (w 0xbc1df435d805e 0xb3601782cc877f 0xb42165c02f0595 0xbc3f942d1805e) (w 0x1d6e017876c8e4f 0x20823b2c02f0fe1 0xbc411476d805e 0x19d601786748f87))) (q (q (w 0x19ea2b6c02f0ad9 0xbc40a467b805e 0x19fe017867e8fe3 0x203233ec02f0cf9) (w 0xbc45e47f3805e 0x88601782208feb 0x179a404c02f1175 0xbc37945e7805e)) (q (w 0x2036017895c8de7 0x184a324c02f0c91 0xbc40f4613805e 0x1ede01787b6902b) (w 0x185a337c02f0cdd 0xbc39c4617805e 0x1c7e017871e8e73 0x2a7a40fc02f14f9)))) (q (q (q (w 0xbc3de4821805e 0x191e01786468f7b 0x14aa183c02f060d 0xbc4fb452b805e) (w 0x1d0e01787429047 0x21f2417c02f14a1 0xbc5774857805e 0x1e0e017878290fb)) (q (w 0x14d2338c02f0ce1 0xbc5334535805e 0x221e3e886e4805f 0x145c44cc8190abd) (w 0x22ee301835e913b 0x4bc34680af0b81 0x14ec29f820108b2 0x1a8c43186ab049a))) (q (q (w 0xb9c40b850f0d4a 0x1cec1cd842f0482 0x1f3427b45c18d62 0x1f36287833d0a7e) (w 0x1ab434b822d15a5 0x2d401548178d6a 0x13dc3e68711000a 0x14fc0b9834b067a)) (q (w 0x10ac213873b0a1e 0x170435882f305f2 0xbb426c88468057 0x104e00984128b83) (w 0x1bba3e6c3e911cd 0x7a410746ef87d6 0x218e12381e683d3 0x22f6147817f0f6d))))) (q (q (q (q (w 0x216e0d4885b03cd 0x20da464c1590349 0x12dc51c48cb8a2e 0x107c2828610896f) (w 0x432468c57706fa 0xb0424c407d80fa 0x13c0738104821b 0x23ce09e848091af)) (q (w 0xb52497c17f0441 0x283c12242d58572 0x11d4229890302ca 0x24de2fd835c926b) (w 0x23824acc9790d4d 0x1d323a3c1ef0e8e 0x1a72470cb091252 0xbc4445469d8616))) (q (q (w 0x7942b1495d85ee 0x27ba4cac5190a7e 0x10cc43645cd8b9a 0x265e4d9883690db) (w 0x1f8c10b89b30291 0x1f8c17382169353 0x27de15d82ac93bf 0x1f8c057812f0d19)) (q (w 0x10fc40c8846941f 0x138448487d10692 0x277c4d481490056 0x85c39d82f305da) (w 0x20743534a1d8fc6 0xac1b083050616 0x26a42178149042e 0x283c2f885ff0fc6)))) (q (q (q (w 0x1f8c4d4842f0d4a 0x28744ef86a303ce 0x115428d891694a3 0x1aac236883715d6) (w 0x26a40a48247049a 0x1cec4ef86a30d4a 0x294248bc7e3042e 0x277c097891715ba)) (q (w 0x2874217821705f2 0x13aa48bc7e31352 0x1f4440183050392 0x17d43c684190d4e) (w 0x10cc22386290c46 0x116423686ab049a 0x1a8c35281490056 0x85c17982ed13be))) (q (q (w 0x188e48b86ad0fc6 0x5243e888391005 0xbcc17689df1352 0x245c3f182170e76) (w 0x283c21746298c46 0x17fc1dc836107aa 0x10642f785f10c0e 0x18a4353830b051e)) (q (w 0x1f8c0a482170056 0x277c35186a51352 0x1aaa314c9170d5a 0x188c314824d106a) (w 0x138417989170882 0x1f8c0a482170056 0x188e4ef86a30d4a 0x18a617382f915b9)))))))) (q (q (q (q (q (q (q (w 0xefa41cc2170fc6 0x181c3da878d100e 0x201e14784330bde 0xa3c40388390599) (w 0x1a9c18286ab0d46 0x138448688430626 0x85c39d82e70056 0x26a40a486230fc6)) (q (w 0x20e442386ac9073 0x210c189833f1032 0xac270890d087e 0xbb40a489a90c46) (w 0x1f8c10b873b05ce 0x20e447d886a9073 0x26a4311802b09c2 0x20e63f182170292))) (q (q (w 0x20e447289090685 0x188c48682e70e76 0x26a43f1802b09c2 0x1d82015c2170292) (w 0xfe4354414985ce 0x1e541a1c29b042f 0x1f8e4ff85628c47 0x1cac583853f0196)) (q (w 0x85c4a18517167a 0x32e120802b081a 0x5041b482d30ee9 0x1e8c2f5833d0ac2) (w 0x145c29f81730966 0x20e606581490056 0x79419e87f7041d 0x52428b81730a7e)))) (q (q (q (w 0x1ac2421c02b0196 0x16f635586ad0b7a 0x50426088430abd 0x145c29f817303ca) (w 0xac31180cb0292 0x145c19e85629087 0x21ae01580cb0292 0x1ac4219862703f5)) (q (w 0x14ec22c86ab0d5a 0x91c056853f0402 0x210c435836d06d2 0x232c41c843d116a) (w 0x188c06581490a2e 0x259410b40cb8056 0x1032065c0cb0722 0x32c311c76105ce))) (q (q (w 0x9141fb88888197 0xac10b82e105b6 0xac28b87128c4f 0x188c31387950306) (w 0x20e60f281408c4f 0x21ae0b988438a7e 0x145c1fb87130ac6 0x85c17082db048a)) (q (w 0x1582486c02b0c46 0x1e5428b871310d6 0xac48684b30c46 0x149c2de46278c4e) (w 0x157c53886690402 0xac28b843d0992 0xac16e82451196 0x145c40c862305c6))))) (q (q (q (q (w 0x188c17182dd048a 0x3743a945bd8056 0x8040df8697029a 0xcf453884f70446) (w 0x1e8c21f8a33112a 0x1aac2de879f0966 0x1a9c12285171196 0x188c01582e305ba)) (q (w 0x4bc3f145bd8c4e 0x1cac1fb86230a2e 0xb8416d82450056 0x20e216dc5bd042e) (w 0x158c0b9853f1002 0xb86015851707da 0x1e521f6c479130d 0xb6c170834305c2))) (q (q (w 0xe8410b42db8c46 0x9f416d42e1881a 0x127414487b08687 0x35c2b182230fc2) (w 0xac3a4833b1376 0x91416d86ad068a 0xe861518343052e 0xb6c2068991042d)) (q (w 0xcec499832a8b7b 0x32c3a487a51362 0xe84015834305b6 0xd0e2de81490b7a) (w 0x292c1d0c7ab15a5 0x88c24e81bf0862 0x2ad441d84f709e6 0x25ba311c6ad0056)))) (q (q (q (w 0x242c3118441126a 0xd1401582dd12ce 0x189e16d87950676 0xb6c01584c10fc1) (w 0x38400789928e57 0x25e44bf894901be 0x16442ff877d043e 0x2bfc0bf863b0c6a)) (q (w 0x1a94185802b0a8e 0x1aac35686b10866 0x13643d68140801f 0x18ee015853d08f6) (w 0x137c24e8223001d 0x149c0f2814102d6 0x1cac31d85390ac6 0x242c1a186a706ea))) (q (q (w 0xd1419882dd12ce 0x32c16d86270f2a 0x10f427981490056 0x259c1a2833b0c4e) (w 0xac0a482dd0f2a 0x1222007c5bd05b6 0x1a5a065c4470996 0x1a420a4c0dd0256)) (q (w 0x1a8a16dc6c115a6 0x15644764343801e 0x27427944cb8a1a 0x2763b0802b0eaa) (w 0x14e60a681c90c9d 0x139a2dec00f15b9 0x126421881771386 0x1a9c45e86ad1602)))))) (q (q (q (q (q (w 0x65c27e8235140a 0x27140e48a330abe 0x6b413e8343001e 0x136c41d86b11482) (w 0x242c0158761042e 0x6e40db81408c4f 0xac26d8a410c4e 0x136e48582170ec2)) (q (w 0x1aac35887470d4d 0xac51c883b12ba 0x189e1a182170ec2 0x1eba31dcb350d55) (w 0xa3c16685ef0f6a 0x259c35683430d4e 0x189c24e802b05e2 0x1d84522838b0d4a))) (q (q (w 0x85c1ba890b09b6 0xbc419d89671006 0x85c007802b148a 0x16443bc46279216) (w 0x13f421984e50cae 0x1ab418280d70446 0xf244e58a330abe 0xbf416089c51186)) (q (w 0x3c18189310d62 0x193e3b0802b042e 0x2c6410f817f0d59 0x87e10b802b0446) (w 0x5fc166898d091d 0x2c643568433051e 0x15941a182170056 0x1aac21f864f0d4e)))) (q (q (q (w 0x24c416086b11472 0x136c313830305fa 0x85c3b0800f0056 0x18ea26dc27d1216) (w 0xd0c1ba849d1106 0x1a9c356838b0d4a 0x242c17889671006 0xd1427986b1001e)) (q (w 0x1d8410b8a450676 0xac52287e10056 0x188c2204627842e 0xd1419d89670c4e) (w 0x136c2de8a4505e2 0x242c10b87610056 0x220c48386aa89b7 0x1a94007849d09b2))) (q (q (w 0xac4b386ad0686 0x226c1ba84db05da 0x259c22088030d4e 0x3c01583890736) (w 0x136c35882ed084e 0x189e39d84da8c47 0x188e313833b0c45 0x26ac21883a10911)) (q (w 0x88c14784f7037e 0x200c2b1849d0d4e 0xd1419d88490d5a 0xd0c311873b12ce) (w 0x3c015842705da 0x2bc34643a189b6 0x189e0a487b08c47 0x5b231dc3fb11d5))))) (q (q (q (q (w 0xe84206839b0d9a 0x5b6241817f09b6 0x91401583fb10bd 0x136c20682e10736) (w 0x17f41ad464f8742 0xfec1c889188bfb 0xb84206839b048a 0x1a9c01584db0742)) (q (w 0x10520b6c64f02da 0x241c31184310392 0x1b3456e87470d56 0x1a941d28375001e) (w 0x1a9c2af85370d62 0xfec25c883b11b6 0xe6c12283910056 0x5b435682e1081a))) (q (q (w 0x5b626d83a10686 0xb861ff8135085d 0x1f621cdc00f15bd 0xac0b6821707d2) (w 0x188c4d787688743 0x16142f2845506f2 0x1a34352832b0106 0x9d413686b9025e)) (q (w 0xae417f827f0ec6 0x4c40078add081a 0x5b401583e9085e 0x1340258871042e) (w 0x1e403b81430042 0x17dc3a285970736 0xf3436e8add059a 0xae417f82750742)))) (q (q (q (w 0x46c357800f0512 0x4bc346812b0d2e 0xfa421781310d06 0x55c10b816d0056) (w 0x5b401583e9085e 0x10643564021842e 0x64c2e784990be6 0x15941118235043a)) (q (w 0x3740e4802b0f5a 0x1ac409586970d4e 0x91416088a1048e 0x4c435c802111ce) (w 0x5b410b800f085e 0x13656e81e68097 0x2b740d34077801e 0x3c24c86dd02ee))) (q (q (w 0x4bc59c804a80f3 0x85c0b6802b085e 0x10cc065404b881a 0x199c03c86ad051e) (w 0x17bc2f887450f6a 0x14ec2ac80770bee 0x2284355824704f2 0x35445182f50d62)) (q (w 0x3c015873307ee 0x1a9c357821702da 0x12e025840d0042 0xc2c307843310cd) (w 0x1e42db80768107 0x1ab4403860e80f3 0x3c35589af00f2 0x1a94358830b0d5e))))))) (q (q (q (q (q (q (w 0x1e601086a70096 0x13f452a860913dd 0xffc23986970a76 0x5b401585470e66) (w 0x1a9c10b840d07f2 0x3742e640cb8042 0x157c2b284fd0446 0x10bc09586970056)) (q (w 0x1ac4065821702da 0x1a9403c80210d4e 0x59422a40798096 0x29cc29d8519041e) (w 0xbfc097847304ea 0x1034007802b085e 0x32e0b682170582 0x32c399855912d9))) (q (q (w 0x85c206816d0056 0x55e22284d28197 0x191436e839b09ca 0x17bc2f687450f1a) (w 0xc2c27e80770bee 0x1b742694279893a 0x116403b85ed0c8a 0x1aac4d782790a76)) (q (w 0x1ac403c849d0196 0x1a9c206816d001e 0x1abc02586a50042 0x1dc218862480f3) (w 0x250c35589af15b6 0x1d8c22c8021001e 0x1de015840d02da 0x11cc399861b1111)))) (q (q (q (w 0x1d8c2868077158e 0x10340b6802b00f2 0x2b32025c04b042e 0x12c03bc13105ea) (w 0x12e015816d042e 0x9d422a891314e5 0x9e4423407984fe 0x239c29d86a5135e)) (q (w 0x1aac35886a70d5e 0xab40018079087e 0x9fc3b180210556 0x1ae402582b9048a) (w 0x5b410b8077001e 0x462010c02b081a 0x1ccc39a404b80e2 0xffc43740cb85e6))) (q (q (w 0x5b4065802a8263 0x11341008592842f 0x20ac0a684330d76 0x1ab422089710d56) (w 0xda412384e1001e 0x9e60b6836d015a 0x20dc5758519041d 0x9e446a89251056)) (q (w 0x1fdc1b682170ec2 0x5b4007802b0d4a 0x85e18583050042 0x20dc13cc64d0a75) (w 0x1d840a48ace86f3 0xe6e010816d0056 0xe8601585170e75 0x23541bc855b1465))))) (q (q (q (q (w 0xfe60b6800f0056 0x28e42788a450efd 0x159446a882b15d6 0xac00783790a2e) (w 0xab2206c3f902da 0x1c4415f8499000e 0x50425987a30e26 0x11b427b843d03ba)) (q (w 0x1d8c28684f308f6 0x3c01586b10e9a 0x212439d441582da 0x23c0f180a689a7) (w 0xfdc289834f09ee 0x4bc35881310e76 0x10543b0816d159e 0x8418283b1042e))) (q (q (w 0xfa440e40a78056 0xac3b086a7159e 0x227439d421782da 0x11e41d0853a89b7) (w 0xac0b684db0e66 0x8418280a7042e 0x65c5228ae88743 0x1eb42b28517046a)) (q (w 0x22e4007802b0abe 0x3c1e483cd01d2 0x17ac2a244db8056 0x164e0b6802b14fe) (w 0x8423c816d1245 0x1aac21985388b2f 0x1104356897102fe 0xb3229cc6b102da)))) (q (q (q (w 0xa242dbc4e710ca 0x14e43cf84990862 0x6442b085bd09fa 0x7242cb8141032e) (w 0x1ac445882f7035a 0x11e42c9816d0ec6 0xac35384db0e92 0xc1405382170742)) (q (w 0x1d2423c89870042 0x85c1d086a709b6 0x5b40158305014e 0x5b41f640a78042) (w 0x14e21d0c02b0ec2 0x5040cb856109fa 0x164c45881ad0b2e 0x1d2423c87630742))) (q (q (w 0x1d840b6802109b6 0x66c0c043a18056 0xe8425985b50932 0x136c3a483d301de) (w 0xe8601587610042 0x7242de84310b6d 0x6442b0879f09fa 0xbdc2cb8141032e)) (q (w 0x1ac425985b50b26 0x136c3a484790ec6 0xac3b0816d0042 0x1eda1f6c3a10512) (w 0x22c417b81ad0b7a 0x1d8426d874902fe 0xe84144802b0042 0x11e44c383ed0d5a)))))) (q (q (q (q (q (w 0x5b401584db0e92 0x1eea1d0c7610042 0x14ec35584fd0866 0x1274120832b114e) (w 0x1d8c22086b10d5a 0x1c144876102da 0xac25984bf055e 0x248412242af801e)) (q (w 0x1d840b684bf055e 0x251c2a242af8056 0x9143a485170ac6 0xac502876102da) (w 0x1d840b6853a87db 0x229c32886aa89b7 0x90426d84fd0996 0x1ac422082af07da))) (q (q (w 0x1d840b6800f0ec6 0x1ab425f84c1093a 0x1a52157c02b0966 0x10cc352824d0392) (w 0x24cc35583130d62 0x116423c846d048a 0x12fc25986ad055e 0xac3b080a70042)) (q (w 0xe40a342af8742 0x86c224848f0112 0x164437a87a9043e 0x13940bf86570ca6) (w 0x5041118433030e 0x159435884fd0d5a 0x1aac47b88c30f5a 0x222c3a48933087e)))) (q (q (q (w 0x116423c847b08da 0x1592044c02b0ec2 0xac1f881479182 0x51e0a3802a843f) (w 0x14e21f6c55b0a75 0x13f445881ad0336 0x51c1e083ed0ac2 0x5b43b1821f1116)) (q (w 0x22c20a3c02b0ec2 0x51c0a087491246 0x1d84015859302da 0x29142de82cc843f) (w 0x281432982890be6 0x13f428b823509d2 0x72410f855f0aca 0x1d8c3588593028e))) (q (q (w 0x29c1d082af0112 0xac3b0816d0042 0x156c13a8a328113 0xcf4193853b1142) (w 0xac3b0816d0ec6 0x65c5228ae2828f 0x5b42af85650a2e 0x840a384df0056)) (q (w 0xc9a0a3c0890ec2 0x20ec2af8517148e 0x2240b6800f0056 0x840a3846d08f2) (w 0x51c23c892d0ec2 0x1d320a3c7610042 0x1d840b6802b013a 0xefc1288af6813b))))) (q (q (q (q (w 0x199c305865d088e 0x1eec31a86390a16 0x27435884330912 0x10f4198851703a2) (w 0x11b412281410d56 0x151c22c847908f6 0x1d8429380210056 0x1eea04ec6ad051e)) (q (w 0x1ac414784330e9e 0xac3b0816d0ec6 0x91412c8326843f 0x87c35588cb08a2) (w 0x1ab404e87630882 0x127426084bf0966 0x840b6802b028e 0x2243538761014e))) (q (q (w 0x12cc2208970813b 0x5ac22088f4828f 0x51c51c846d0a86 0x22404e841509c2) (w 0x840b6802b0ec2 0x27dc0018078855f 0xabc24c85651466 0x5ac0a08191032e)) (q (w 0x14642a181471472 0x3c015883708da 0x27420a84e102da 0x1e601080890ec2) (w 0xac24a82b910fd 0x13f40414147801e 0xac206855f0d4a 0x51c35686ab0d4e)))) (q (q (q (w 0x10542708079087e 0x840448761013a 0x13f43e5886c8107 0xf541fc87f30d4a) (w 0x1ab414784330106 0x1a9c053816d028e 0x138403c843f0d56 0x2243b0809d082a)) (q (w 0xde435240838042 0x18d43338447049a 0x1eec244845909fa 0x1ab41478433043e) (w 0x1aac041849d0966 0x1a9c04e841500f2 0x3c01587610112 0x1e6053802102da))) (q (w 0x248403c873b0041 0x5b401084d90107 0x5b404140898056 0x11e442540838056) (w 0x1e404480830ebe 0x2b3a041c02b0042 0xac0b680210856 0x8980f2)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,220453289410566),(7,1695873),(16,16107184207),(18,626446022704158281875865084041),(21,2064513),(22,435805674616520401644369838214),(23,12766200861180406939674),(25,747734221765796387574675292166),(37,62265583361893805205831814),(38,1504315534903730246),(45,9334975834338937225364),(59,139103322177681),(60,15033442383),(62,66497856851801424912351377),(65,16711163983),(68,14832115791),(70,134700644655253),(76,133605830647955),(83,8657723471),(85,534854175943384603354314457224),(91,65289927079803932852248712),(94,968386083359498375),(101,1139543211977146519),(106,1094496220117393614),(117,1058466873409249419),(128,1139534415615697111),(129,1080977166776893528),(133,66497856869826268782346380),(134,129206375235754),(143,85768416796697),(144,85771571437601),(152,139103322177693),(155,123709823328401),(156,222104838832168),(164,123705863397403),(167,76473561110659443088392348),(168,4685546137609459657245335354990652),(171,111225344855151933680648231),(173,891425031574052344718489616454),(182,1777793),(185,136905573990569),(196,7969961829223145488518),(197,1657395039200321581),(199,76473708765680674817704089),(202,130304208887976),(205,129206173704365),(206,623988277693590458920372224148),(221,97318256050320),(240,118211593576471),(241,139102986346675),(243,183623744012302),(244,134702590918808),(246,1121523863249158325),(247,1504258906229694478),(253,170432020283414),(262,1121523315305160857),(266,12416606359),(267,1117025212832948314),(272,70372099964954),(286,220457719136328),(292,297137346941367964621597106216),(293,75264635376620353927921863),(304,8929206034605582499975),(305,8929282597998270988423),(308,599232500292500697545736077446),(309,8671005660219421343883),(316,75264635318065312367788238),(317,1062978718233100426),(321,75264635291046463315312792),(325,27506272503543844001349638),(328,9335151511563211866284),(329,13356005721448725045327),(330,67797402372312750923445173886997069834),(333,15101231311),(335,8302021236950171861131),(357,183623744045126),(358,183623744045070),(359,129206173384803),(360,1504245711217672206),(362,119860391698570),(363,119311240364231),(365,777497074875149304400747839515),(368,1139534415279661201),(384,131956429406352),(385,123159598186640),(387,8458366497383761163934009743867930),(390,123709622419609),(392,34457559077345613054541842),(397,8855085744102650273830),(417,1056846),(429,1540279456911474758),(430,1540279456911474710),(431,1540279456911376406),(432,1540278906820018198),(459,7933005263191407755400),(461,1116963632195428379),(463,136903761952921),(467,9298280542513307295960),(470,9150688561780017922200),(471,9150593986187239162008),(476,1558296054712647754),(477,1558296054712647706),(478,1558296054712582170),(479,1558295504352788506),(481,133055739748507),(482,1062942976655351883),(488,990912328102002771),(494,1837537373954220104),(497,37480131907821365445066780),(503,121510733349021),(510,1094498968762245330),(515,1008927827197329564),(516,131956831289383),(517,1094495120471548054),(519,563013731606028348),(520,12322888965331752706065),(521,1089990971020664967),(523,12765628834750780792858),(524,1504261105521385542),(527,1585337444088905816),(528,12987084341976316444704),(529,1585337444088905760),(530,1585337444088872992),(532,128658296430691),(558,13577312604388663763017),(560,36573880323514957748928556),(563,968386083560824967),(564,36271648864101102147436584),(574,1085494518957547689),(575,9187577558973267247304),(593,1630365194696540205),(599,7464233779847732975262145941504072),(603,9187564045425672847533),(606,1058470171004977307),(609,626471413208890032881357258924),(610,9298280541963685781730),(616,63145794622824019616750662465285308460),(617,1139544312562680033),(631,1121529913650340019),(632,1121528813870096557),(640,8195009592078595304595239553302568),(641,123155504037921),(642,3383424),(654,1139545409590984885),(655,9335169527061702738093),(658,9298276039463032750258),(661,940940819941246109653683413084),(666,576527279736946744),(680,13355929156954645700650),(681,316950433269082905973854011442),(691,1139544860908814445),(693,26297235985448724523532298),(694,3539072),(695,1116976279061938198),(701,213856219643910),(702,13651153631026661179442),(703,216055242899462),(704,213308745809960),(705,222652312666118),(706,224851335921670),(707,224853617901608),(708,134704738697416),(709,1896072624640409638),(710,1139544861915750605),(711,118211594518681),(712,3547451),(720,3318049),(721,218256548134952),(722,4427475311459307946008),(723,220455571390504),(724,216059672625224),(725,3187043),(726,990912324880752787),(727,118761685926089),(728,8523382168583801094294),(729,70375656734734),(730,1139543212648112304),(732,229707772936142854),(733,995413729310507158),(735,123709622509772),(736,72846451650959024357851342),(737,3547447),(738,1094498418939256982),(740,4612231017210325647389),(741,1044953869195321459),(742,4280162589091381608474),(744,37782879880570134352707613),(745,1693419988130209817),(747,1135026959375073312),(748,218258695880776),(749,136355885326525),(750,3285347),(751,222656742391880),(752,1062978719844090062),(753,1121530463943221474),(754,224306009833544),(755,826975986097646090377973268550),(756,133605831139541),(761,3481935),(762,3514703),(764,4722848418613416312911),(765,3383639),(766,35063091961362347096424518),(767,3449175),(769,3514711),(770,9298240005717674803356),(771,3416411),(773,3514715),(774,222108463186019),(775,12322906983029065572431),(777,4464634536726706454560),(778,213310893555784),(779,70372771119130),(780,1414199008578387997),(784,1121515066820534441),(785,10201260055),(787,68008017691362215288455228),(788,16175079439),(790,118761685925911),(792,14228750535),(793,9298280542513307254996),(795,128657491845258),(797,9335169527061703041229),(800,37480832969660159670714408),(801,9003105606939157643476),(803,68727060914224),(804,68727060914280),(805,1013428677710078112),(806,8597218685024632193230),(816,1094498419207758029),(818,13872496542763753201752),(819,3449191),(820,133605831188693),(821,133605831123122),(823,563016481593065532),(824,4722929496602325114972),(825,118761685925912),(826,576527280542253112),(827,1008927827197239452),(828,15200693646216236204092),(829,3440768),(830,3473536),(831,3506304),(832,12685041810),(834,981897978128842767),(839,1117015867252736089),(844,1135030266030686301),(846,4722884447410435317786),(859,465519862336850895076083253388),(860,131955691208848),(863,8929260079443331440723),(867,70375254491168),(870,15101231249),(871,1360215745761771534),(872,1139543212648104124),(873,13208413754460270542886),(877,1094495120471548102),(879,1504255607157899334),(880,14564360396),(881,113813011112078),(882,69521389070625237620080840),(883,1094495120404332698),(884,3449209),(885,1094503917638443206),(886,119311441690777),(887,8929264586899236511901),(888,508960090381549647),(889,70375254458400),(890,3481959),(891,9335110967620082966728),(892,1058466873409683663),(893,74962367014719950362837190),(894,14564360395),(895,132502963200105),(896,14228775057),(897,166033168400426),(898,76473524293741835720483018),(899,1657393389933256752),(900,8523373161384681005198),(901,166033436835854),(902,109411771653780155100643355),(903,14430052502),(905,139104596893867),(906,121504357154906),(907,972895731240755350),(908,1013430877135569050),(909,1139547611231568050),(910,120410617782426),(911,66526963793952),(912,3514721),(913,3449143),(914,3416379),(915,576514084792107040),(916,1040449725315760270),(918,123709890977999),(919,1013428124396994705),(920,1139534414675706009),(921,139103322218696),(923,1139531116141191322),(924,66526963761184),(925,16175079636),(926,15101231182),(927,120406926311558),(928,14698111110),(929,70375656783886),(930,3547439),(932,139103053766856),(933,3416445),(934,1139547611231617208),(936,9799065678),(938,1139547611231699122),(939,1094504467595583658),(940,139104395993309),(941,1585329197751664672),(942,123709286842480),(945,1139547611231748312),(946,563016481593032760),(947,76473524289237686672859340),(949,990912328639307915),(950,70372502683670),(951,118761685950611),(952,118211795427475),(953,3481969),(954,129206173802669),(955,138554573168812),(957,120410080493651),(958,3449203),(959,101716705247376),(960,136904298930380),(961,4722911480553876947000),(962,14429642890),(963,1139547611231781052),(964,1918659564040838266886),(965,196819494387782),(966,3416435),(967,166033436753934),(968,1013430323420307610),(969,139102986403957),(970,16174973135),(971,172631043571738),(972,129207784136843),(973,1058466322848465038),(974,129207784038539),(975,1139543212648317098),(976,139102985822269),(977,1139544862318485724),(978,1139531116342493384),(979,1117027414004408500),(980,3481963),(982,139104060407989),(983,1630362445917413455),(985,139104597278829),(986,3416427),(988,1103514963975757970),(989,35063092006408789468790858),(990,70375925317682),(991,170431214977074),(992,8966104026349072146571),(993,576527278595784729),(994,123709823721632),(995,16644243513),(996,1058469622188712090),(998,9335142496116747722953),(999,127008761233542),(1000,123709890977992),(1001,10470006845),(1002,139104060407869),(1003,1013428677710078103),(1004,123709823844507),(1005,121510599164104),(1006,995413729243398294),(1007,1914089222441615402),(1010,1139539913039519898),(1011,9335151511563212128460),(1012,1094498968963555482),(1013,1013430326775750810),(1014,1139544861244612796),(1015,118211594494102),(1016,3408000),(1018,15090940898005362073618),(1019,118761685926041),(1020,563003285842837578),(1021,27506161805062804009533446),(1022,15503794342),(1023,1099011915513651410),(1024,139104597278893),(1025,8634067138824709456076),(1026,8855450584058294812829),(1028,1504253408134668358),(1029,1040449725517127830),(1030,576511335945814045),(1031,900821639964467334),(1032,1139539913509396685),(1033,1139539913509298381),(1034,544999334170386520),(1035,1414268837164187698),(1036,1121530463809020120),(1037,123709823844505),(1039,28455182449),(1040,563012083009732650),(1041,70371965747238),(1042,118761685926023),(1043,8966158070098450620623),(1044,238047623168022),(1045,8486475169637500305608),(1046,15906537672),(1047,463918595676962830),(1048,1121523315976634537),(1049,73450914556265487358607560),(1050,8560329705974331457736),(1051,1121530463808970968),(1052,103916265373864),(1053,1139547611231781084),(1054,1058469622188753101),(1055,1058466873409683661),(1056,76171477315286115515269330),(1057,9187577545776375890088),(1058,1139544312226996437),(1059,8707921672962785788108),(1060,1139544312227045589),(1062,119861331779735),(1063,12322888965331752706122),(1064,14228742344),(1065,1040450275608510671),(1066,195164521971718),(1067,70372771053594),(1068,127558852591655),(1069,100956448811631300242178062),(1070,87971265175567),(1072,120960976576539),(1073,183631797149710),(1076,8301994203254759858316),(1079,123709823844509),(1081,9298240006267967611082),(1082,76171292834334579537576138),(1083,76171182131347190535807180),(1084,1540284404713799705),(1085,27506272508047443628711954),(1086,70376462188570),(1087,76473450479738995181469900),(1088,3911169165215450349574),(1090,1058466322848006215),(1091,69521536658088626178605256),(1092,76473745650166570851860680),(1093,9335174027361318961352),(1094,136903694680181),(1095,76473708765686172778922184),(1096,544757697290793403921059741836),(1097,118211594018951),(1098,139103053611165),(1099,1666456664415027250),(1100,9335174031760841998552),(1103,114852565094406983399596124),(1105,8929264583050610270409),(1106,1085494518957547718),(1107,1085494518957662409),(1108,1666456664482406450),(1109,1121523315976626377),(1110,118211191816345),(1111,118761685459015),(1112,132506990485680),(1113,1094504467595583690),(1114,1139544311555875029),(1115,1044962121573015718),(1117,1932092624492609558),(1118,481935193209700366),(1119,129207382007947),(1121,1085496717980950733),(1122,8855504629451973951669),(1123,118207567044679),(1124,1360118426768850985),(1126,16980320444),(1127,127008761258150),(1128,66526963794007),(1129,1040450275608019079),(1130,14430126281),(1131,8117288054694178070667),(1132,8929215044004330766538),(1134,16175079625),(1135,16175079629),(1136,76473745663672971351752855),(1137,1657393389933232205),(1138,1085491220020125856),(1139,133055538454729),(1140,1666466566462398514),(1141,9335169527061703000269),(1143,127008090284167),(1144,118761685827719),(1145,1117024664621220021),(1146,127558852821160),(1147,1139544862318362829),(1148,136905572950073),(1149,76171514204273961841918163),(1150,9187573052624995147992),(1151,1085496717980852429),(1152,136903762043084),(1153,1121523315976560841),(1154,1585335794821423189),(1155,8560329705974532849870),(1156,76171514204273961841959128),(1157,1810649),(1159,1139539913106604205),(1160,1139541013624946888),(1162,138555177189577),(1165,111229698818183583327068231),(1166,1139540462862180509),(1167,1139539913106366621),(1170,9335174030111171870889),(1171,12416606363),(1172,9335174031209609765079),(1173,53199119357155448965939336),(1175,70375925235738),(1179,1860035030454779926),(1180,9150666051479267893455),(1181,1058466323519676623),(1182,8929237562002467578061),(1183,129207784521866),(1184,118761685926035),(1186,76473745650164371560169672),(1187,103916265373852),(1189,1139547611365736648),(1190,113813011087511),(1191,1103511116020621519),(1192,986399382491603098),(1193,9187568539678377894089),(1194,11275657359),(1195,14020088512500852293692),(1196,12618554794363924963350),(1197,127006881923177),(1199,1121529913046376658),(1200,9187577558973468688600),(1201,133605160050835),(1203,1139543212648243404),(1204,1117015867454570701),(1205,121510196502728),(1207,1121528813870399656),(1209,1089990971155439762),(1210,1044962120431968425),(1211,9150666051479267909830),(1212,12618090910408166268950),(1213,12987016787981905813536),(1214,720662262109593742),(1216,13577380165530571038768),(1217,9298280541962477576307),(1218,9187568543526937108682),(1220,1139547609419415733),(1221,1139547611298889960),(1223,238048025821206),(1224,136904298930383),(1226,1139547609688113333),(1227,1121530463808970977),(1228,116008611299462),(1229,116009685147786),(1230,1013428126947156118),(1231,1094503917571096746),(1232,14020102025498287898653),(1233,977397131509285006),(1234,968387729405624455),(1235,123709890822301),(1237,133605831155925),(1238,1094503917571219669),(1239,126458200178759),(1241,136905372737753),(1242,8117414157133615882380),(1243,1657386792527921249),(1244,73450914551754191149842636),(1245,1139531116342476954),(1246,35063091988392191936053318),(1247,1121523865061097589),(1248,972895730300936330),(1250,1008919579853389968),(1251,132506252419225),(1252,170426852622355),(1253,120410080870554),(1254,133605831098514),(1255,114852675792886373519163437),(1256,8486470663288824971407),(1257,8486470663288824971398),(1258,1094498968963571890),(1259,1094498968963571858),(1260,65289927318509556979671190),(1261,986406529988247702),(1262,120410952876179),(1264,1040450824424702118),(1265,1040455773166624934),(1266,1612398074918617126),(1267,120410080862362),(1268,986402131404865678),(1269,1040449725651321031),(1270,1040455773166624902),(1271,1666395641519759447),(1272,129204025663563),(1273,968390482010407065),(1274,1878064824006098994),(1276,170432020283430),(1277,986402131471908998),(1278,128107534688406),(1280,127008760782983),(1281,1040450275608436886),(1282,139102919409821),(1283,117657945956491),(1284,1089992620221554834),(1285,9335146996416699236506),(1286,1121528813870399654),(1288,172631714603050),(1289,1013428677307007133),(1290,13651113095330943262770),(1291,1139547611231772898),(1292,129207784546474),(1293,136905573867704),(1295,8523413693231168536710),(1296,1094503917571063974),(1297,126458199138375),(1298,1094503917638443174),(1299,995415378779332754),(1300,1139543212648366256),(1301,224308023312483),(1302,601709891971112877298493800648),(1303,1558298803491717149),(1304,73450730012249808406995078),(1305,139104060244156),(1306,1085497268139139241),(1307,127558852821193),(1308,1121528814205984944),(1309,8597223194671640666322),(1310,1896078671618916402),(1311,1139544862318485692),(1313,1085491220019675289),(1314,16174973073),(1316,1139544860908757149),(1317,199018853261410),(1318,1094503917571219657),(1319,9150666051479267770541),(1321,1121524415823773900),(1323,136355549880488),(1324,1504255607157899278),(1325,13208386729564038815782),(1326,1058466322848104590),(1327,1612345848116207695),(1328,119860593516682),(1329,9150666051479267508390),(1330,129758144512172),(1332,13355924648408021327914),(1333,9150688575523980214422),(1334,128103306305670),(1335,13872496542763753201720),(1339,1139547611231748280),(1340,1094495120403939478),(1341,133605361377481),(1344,16107307057),(1345,131953811923116),(1346,1630371792169033826),(1347,12081062027),(1348,12987052816778052313120),(1349,1824026575072108616),(1350,1058470171944239243),(1351,12987070839973862924320),(1352,224853617893416),(1353,224858248519724),(1354,15089999668775872208953),(1355,8965694149300797005853),(1356,1914089222441812010),(1358,1121530463808970936),(1360,1085496717511073962),(1361,8966135553199758000274),(1362,1121529914053157089),(1363,132506252435609),(1364,9335137990317962666160),(1366,1657391190909968401),(1367,1121528813467697312),(1368,1094495670428688586),(1369,127558852329543),(1370,1139547611231649980),(1371,1747430194014388253),(1372,129207784661199),(1373,170432422887465),(1374,117581244339748101895807014),(1375,1360145916639969297),(1376,1121528813869989997),(1377,3911169165217732329512),(1378,1139547611366039759),(1379,1139547611231772903),(1380,14161445043),(1381,1139544311153205436),(1383,1139543211977146528),(1384,1013430877136027850),(1385,172630506700850),(1386,1121520017038999712),(1387,1612345298024849487),(1388,1139547609419391129),(1390,13825605647),(1392,1008927826391924880),(1395,1085497268139008167),(1397,1121528813870317752),(1398,1139544310817661106),(1400,8006607590252323438732),(1401,65289853400915678606860438),(1402,1666395090623094871),(1403,222657211752454),(1404,119857237205085),(1405,1612351895698735207),(1406,9150666051479267508358),(1408,1139543212648317100),(1409,1135030266232520916),(1411,1040450275608486038),(1413,851239710382178330),(1414,1094495120403906699),(1415,79171347030041),(1417,1139514621117661341),(1418,1139531116342124698),(1419,9335169527061703123170),(1420,1139543212648317117),(1422,138548934877277),(1424,1139544860908748956),(1425,65289853522512868277403784),(1426,76171514204273410408284304),(1427,8117553796213143863435),(1428,9335142496116680630487),(1429,1139544312092827855),(1430,626472621950201671078523887816),(1431,73450877631245545411035336),(1432,932333094131908747),(1433,73450766923757856256327884),(1434,75264524642109967430238414),(1435,75264524642109967363121304),(1437,123709622509775),(1439,1085491219953016992),(1441,129207784546506),(1442,118761685377159),(1445,132506252451997)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2332530,get4 s2332530 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2332530 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x27600783511069 0x8403c8627159d 0x88c147802b02da 0x157c2b186ad093a) (w 0xac01080890f46 0xe6c1df40898d4e 0x10cc27286550c16 0x10fc43f86ad051e)) (q (w 0x18ec053800f0886 0xac010807909c2 0x22427e80830d4e 0x1734041839a828f) (w 0x1a9c27e8a330446 0x22403c802105e6 0x136404e421f8056 0x11040a386ab043e))) (q (q (w 0x8403c82f309c2 0x32e065836c828f 0x1cec19f81470d4a 0x1e4010816d0056) (w 0x188c0fd41478112 0x195c2e180cb0d4a 0xcfc43f843109ca 0x3c3e3873b028e)) (q (w 0x5b4567812f014e 0x1e404184e10c76 0x22427e802b0042 0x1bd4315815a801f) (w 0x9cc14686530b52 0x17f43dd84e50a5a 0x226219824d137a 0x7bc22681a30915)))) (q (q (q (w 0x9342f986f50f52 0xd6c29486b28197 0x10cc04480cb0c02 0x20c05384c9049a) (w 0x27435540898042 0x110424e84d90112 0x1e8c2af86a50d5a 0xbcc198833f0626)) (q (w 0xec41f482170e76 0x8404184e1001e 0x2c2a007c0790056 0x1a9c2b18149051e) (w 0x10ac39d8a0b0a26 0x1e4567810f05e6 0x127400786b102da 0x21240158021097e))) (q (q (w 0x1e4010802b0e76 0x20e356800f0d62 0x1ac404184b309a5 0x1e40158021001e) (w 0x862368834801f 0x1102015c4c11239 0x11ec3b18831124a 0x3e007834280f3)) (q (w 0x158a041c7950d45 0x28d42a240898e92 0x15742ad884308f6 0x1aa409086c6813b) (w 0xb9c007809d0466 0x2064519409d85d6 0x276171809d158a 0x274053cac51131))))) (q (q (q (q (w 0x2741ea80a6813b 0xafc0c98564813b 0x19ea053c4c10f3e 0x1a8a065c4e70efa) (w 0x28dc41a409d813a 0x5263b9867c828f 0xd820adc3db152d 0x27d43f8416d8c06)) (q (w 0x87e15183d2842f 0x290a157c7df0cf9 0xb32193c2f3134e 0x1ec5784343851e) (w 0xd46050810480f7 0x14ea0f2c1e503d9 0x4fc0de41ed889e 0x7a42a141bd827a))) (q (q (w 0x1ea433e41e98a76 0x15c4282867886f3 0xe7c3a6439b893e 0xfb609787308743) (w 0xfe609b82f50e65 0xa421ecc3d90779 0xc9a148c13f0a32 0x17d433f41338266)) (q (w 0x7e011801e864f 0x1792157c28f055d 0x183a206c37706f6 0xf843634415864e) (w 0x3741ec442b8ae6 0x93445d867e87b3 0x11ee1c78b2c888f 0x15b21bcc379091d)))) (q (q (q (w 0x72411044899052 0x123e4b3809c8443 0x125a265c00f1045 0x1e8a269c5650326) (w 0xb8c3ca8749129e 0x139604985ac89b7 0x1f6a294c80505f5 0x33606680d1050a)) (q (w 0x223a142c04105a9 0x1f216ac39d0746 0xb5c2a1407d80fe 0x32a03fc53d0a2e) (w 0x4d456a40cb8866 0x1a9216bc9a705de 0xae408643a392b2 0x1b0c50a86c0821b))) (q (q (w 0x14e6007867e8a5b 0x14b6274830b0a59 0x14fc29ec33f0659 0xa9c220454592e6) (w 0xb22adc9e30e52 0xeaa2aec00300a2 0x2bac1a2827d0e76 0x9c4267427d953a)) (q (w 0x15ce057835e8757 0xae416c459386fe 0x1aac06586b08b2f 0x1992065c00f0d5a) (w 0x145c04445a986fa 0xdf421040898482 0x90418989ba8843 0x4bc1f4842e8b5b)))))) (q (q (q (q (q (w 0x16f623987488b6f 0x1736289831909ed 0x1d9a2e7c50d09e5 0xfc447545eb8486) (w 0x17be09488d68bdb 0x2c9a2f8c5790845 0xf6c2e845f78ed6 0x119e11f84668ba3)) (q (w 0x1c022aec13b0ab9 0xe9416a45fd8482 0x18062b8867085ab 0x15ba294c2410a51) (w 0x15d43c1456f801e 0x15e62bc86f28aeb 0x170223dc39108f5 0x90c29445c185ce))) (q (q (w 0x109e2138b288a53 0x1e1a0a8c3d702a1 0x22162c563058a 0x29e41b980ed04ca) (w 0x25da304c31f161a 0x20b2307c8ef04ca 0x8ac4e7461b8dc6 0xaae15c82aa8c4b)) (q (w 0x85c3c6852d0d7d 0x85610a84f68a5b 0x211a125c50f0495 0x12d42f04627898e) (w 0x6760ce81068c57 0x11c62388ae708a5 0x20ea31aca870301 0x2da31ccab5033e)))) (q (q (q (w 0x145452440b78dda 0xd6e126835a8a2b 0x18ee1e78a0907a5 0x65624a81950935) (w 0xf541eb87a30d69 0x126e1908940892b 0x1aa2327c30506b9 0x20c40ca41218242)) (q (w 0x14442f146518876 0x194e14e89008a23 0xdb41e680930011 0x2ac418f88250552) (w 0x8c09680ce8127 0xb2c15985e68caf 0x199628881948567 0x81405980b10f11))) (q (q (w 0xb5e17a82d68ce3 0x16fc36682f90a51 0x1f142c4467985de 0x19e22c4c3ff05c2) (w 0x242c484467985d2 0x17260e485c88d23 0x1a5602f81b5105d 0x4ec13f894b14ad)) (q (w 0x1aac4c086b28d77 0x17e235fc00f0d5e 0x3c3f845f9801e 0x1a76007869c8d83) (w 0xb42361c00f1019 0x1cca36ec67d0be6 0x14340b946e388e6 0x1ca60bf88568e23))))) (q (q (q (q (w 0x1c943cb87a113dd 0x11dc375472b8f1a 0x228a23bc247135e 0x2a0438347318b7e) (w 0x1451847078d5e 0x5f403085b28e6b 0x1d3e05889c88e8f 0x1122186c30d0b6d)) (q (w 0x134a0acc16102b2 0xb0451c44d38976 0x1d4e12187948b6f 0x24ec27b89270a7d) (w 0x1e544e5850f0632 0x20e23afc2a305c6 0x1c4655a874d0e22 0xdb23b0c43b0131))) (q (q (w 0x233a3b3c315071a 0x10ec12c8a4d1382 0x19ac4d581888ed3 0x10045654189862a) (w 0x1de6461862a8ed7 0x47e346811f0d51 0x1c0a3c1c37d0de5 0x24ec37047a182fe)) (q (w 0x79c00783268dc3 0x3b410f47a9849a 0x1eae3518751064a 0x29e23d8ca0100e1) (w 0x288c36e47b78f0a 0x11dc36e47bb801e 0x287c3f48955048a 0xa243db87bb0876)))) (q (q (q (w 0x1d04192871d07a6 0x3c03480670012 0x1eea1e9c2c700ba 0xb1c02e83d30f62) (w 0x1e7449f82890f56 0x17d40f343d38876 0x1741e98a230cfe 0x1eda1e9c7ab001e)) (q (w 0xc7c44987410f82 0xa1438243d387a6 0x1aa409185d688ef 0x12d405e85bf0d1a) (w 0x2a0423b82850932 0x1742d9874302ee 0x5451086ab001e 0xf4c06a80690d06))) (q (q (w 0x4c1b8837500de 0x1a9205ec893002e 0x1743a880bd0f52 0x5c51086ab000a) (w 0xc7c44940bd802a 0xa1617a87d08247 0x25ba23bc6390e21 0x58e5068a3902c6)) (q (w 0x2a4c29a835703f9 0x1bd422484390c3e 0x1b762b685c30cfa 0xe843a687810505) (w 0x293412242838a1a 0xf5c46843a1935a 0x1a341c387388e0b 0x1d3635980bb0e23))))))) (q (q (q (q (q (q (w 0x1e7603480b90231 0x13c05481eb0211 0x52426b40a9800e 0x33e19d80ce8293) (w 0xb12296c52d0fe1 0xa6449f42c58a1a 0x1aa43ad86ae8f53 0x33e1a080ce8f57)) (q (w 0x12023bac77504f5 0x13da0bac28702ea 0x462143c6810bb6 0x27322edc0e700ce) (w 0x9123d8c7cf06ce 0x242c41347b78b2e 0x1fda3ddc0d50f2a 0x85429f47c18732))) (q (q (w 0x85618a850f06da 0x1cfa2d7c5af1055 0x182438e80c1017e 0x1a04085473f863e) (w 0x4a42ed410b839a 0xc5412f87b68bb7 0x7b41b4425f90a6 0x914125836883db)) (q (w 0x113c1fe424b9202 0x2541b943fd86d2 0x113e27984f7089e 0xff6227853707f9) (w 0x162443480550985 0xd7a227c2ef0d9a 0x7f2261c24d06fa 0xe042b944f3840e)))) (q (q (q (w 0x162655487a28ae7 0xb2a2dac5b50da1 0x5bc4ba43b38766 0x1b4606e869682df) (w 0x17640e2830909d5 0x190431e863f0af6 0x6340af84cd0962 0x208c1388035001a)) (q (w 0x15b43a28a5b0356 0x1fc43c6867d0dea 0x362198379056a 0x16ba0d5c22d0cdd) (w 0x1ac4173873b062a 0x9c61938418838b 0x73215ac3e90f75 0xc540f1836d012a))) (q (q (w 0xad615a873b15da 0x354184ca7b0fa1 0x2c943e682fe864f 0x8b430b4419857e) (w 0xed410b422d8ae2 0x13fc0e4866f10fa 0x15c651086b08963 0xd841bd828b0595)) (q (w 0x180c2fa824d088e 0xd541dd428b8cfe 0x93c0f342cb883a 0x10741dc87fb00c6) (w 0xb2a127c37b06ee 0xd6c1278361010a 0x18c1454085849a 0x182c042835503de))))) (q (q (q (q (w 0x21633f85f50c06 0x14e439083b3083d 0x2a42f7424f849a 0x17bc1a380a88517) (w 0xb2e48580a981ce 0x1ac21adca070bb5 0x285c35842c5858a 0xece4ea86b086c3)) (q (w 0x7241108861042d 0x10762bb84248777 0x406567810111c9 0x1a922bbc9c7159d) (w 0xfa41e645af8616 0x13ee27d86b08bb3 0x1ac231ec8b11465 0x16e410d463f965e))) (q (q (w 0x10c427184fa8c83 0xf5439544e3860a 0x1c6e38d86b08cff 0x2622395c0d51075) (w 0xa3c168478d9202 0x1cd639a86b085a3 0x22420a4c00f0291 0x20ca3dbc199032e)) (q (w 0xb323ddc43b0b82 0x68c24447cb90f6 0x68e00782210392 0x1ac2244c7570d61) (w 0x72c358431f863e 0x13d627a86b08397 0x1ac227bc4f70d61 0x10ec35844f989f2)))) (q (q (q (w 0x148627085208877 0x1102291c4e10a45 0x13b4358444189c2 0xcb6270832c89db) (w 0x1ac2212c00f0849 0x144c358450d8a1a 0x14ce00785328a27 0x14c2297c00f0a5d)) (q (w 0xc543584531801e 0xc6618c86b0862b 0xcaa18ec31d0d61 0x1384197432b89c2) (w 0xc9619286b0865f 0x1352191c3230d61 0x3c26744d5801e 0x155e0078556899f))) (q (q (w 0x107a211c00f0845 0x3c2aa441f801e 0x73e27081ce8aab 0x135a287c50f0d61) (w 0x1b9c35844d7801e 0x1d5e27087b88dcf 0x1e9a21fc4e1087d 0x138431947a789c2)) (q (w 0x1c9e00787268c67 0x1db23dcc7e90d61 0x20ec358476d801e 0x1f0e00787c28f9b) (w 0x1ac23edc8490d61 0x198435845eb8bd6 0x1f7e42086b08cc3 0x1ac23f0c8b50d61)))))) (q (q (q (q (q (w 0x3c28246eb8dd6 0x19d600786748a0b 0x19ea2b6c00f0ad9 0x3c33e467b801e) (w 0x19a633486b08cfb 0x1ac2335c66b0d61 0x138448447e3908a 0x1fc645986b08fd3)) (q (w 0x1ac23f9c4e11145 0x24a435846db8db6 0x201e27088d88ff7 0x2452406c8fd0d61) (w 0x1384473481989c2 0x190e32186b0903b 0x1ac2411c4e1111d 0x13844c246fb8df6))) (q (q (w 0x20a62708952904f 0x1ac2417c9ad0d61 0x178c358483593ae 0x1bce00786f28bc7) (w 0x1ac241cc8750d61 0x13841d3483b9416 0x21064dc86b0874f 0x1ac21e1c4e10785)) (q (w 0x149435847558eaa 0x20ce41986b08a4b 0x147a363c00f0d8d 0x1e1c358451f89c2) (w 0x17a62f486b08f0f 0x1ac22a9c00f0aa5 0x2734358484394ee 0x185e0078616908b)))) (q (q (q (w 0x1ac2424ca7b0d61 0x13840c7484b94f2 0x1ef600787bc831f 0x1ac242fcaa30d61) (w 0x1ac2183c00f060e 0x138449e4865958e 0x62e007818a90cf 0x1d0a434c99f0d61)) (q (w 0x3c42b4743801e 0x21ae007887c90af 0x1ac2436c4e114d5 0x28b435847ff8ffe) (w 0x14d6007853490e3 0x1ac243ac00f1341 0x138458b487b95da 0x17b627085ec90fb))) (q (q (w 0x982209c4e10825 0x1714358426189c2 0x9a627082688b8b 0x109a131c4e104c5) (w 0x264358442789c2 0x35606a86b08133 0x1ac22d9c00f0b65 0x3c18d487f9562)) (q (w 0x220e59986b08637 0x56a447c9630d61 0x1ac20adc6b1001e 0x138447d44ef89de) (w 0x173e2e786b09127 0x1ac23b1c7630d61 0x3c110489991c2 0x226e51286b08443))))) (q (q (q (q (w 0xde2223c00f088d 0x3c1574379801e 0x10560078414855f 0x1512210c00f0841) (w 0x1384065454589c2 0x227655286b08197 0x25ca1d5c00f0755 0x138416a48a189c2)) (q (w 0x182630486b085ab 0x1ac210bc00f042d 0x13842ad45cd8b9a 0x14f6270853c8ab7) (w 0x1ac2312c00f0c49 0x138431d48a392be 0x18e631c86b08c77 0x1ac2049c0930d61))) (q (q (w 0x138439846518ca2 0x145628a86b08e63 0x24ba288c5110d61 0x1d7c35848b3801e) (w 0x199633286b08ebf 0x1ac23a3c00f0e8d 0x1da4358476b8ed6 0xa0e14186b08ed3)) (q (w 0x1ca2348c4e10d21 0x1d843584729801e 0xe861d086b08ec3 0x1ac21e9c3d30d61) (w 0x92c3584287850e 0x2f605e86b08497 0x14b6270800f0a59 0x1ac23d8c7b10d61)))) (q (q (q (w 0x11dc358425f84be 0x85610a86b088ef 0x1ac20c4c1890d61 0x1d9c358440b8816) (w 0x22d659586b08ecf 0x1ac239fc73f0d61 0x48c35843fd87fa 0x1b7600786dc8247)) (q (w 0x1e0a377c4e10ddd 0x3c0064783801e 0x9c60078270801b 0x1ac215ac2b50d61) (w 0xc9c35843098612 0x10662708418864f 0x212258c00f0961 0x3c1274085801e))) (q (q (w 0x3e00783ba849f 0x1ac21ddc72b0d61 0xa1409b44e18f76 0xa16182802e826f) (w 0x3b607683210b61 0x14722d8c3d50fa9 0x14762b28563097e 0x10ce33e84331531)) (q (w 0x1a5a358c6f30d51 0x174635686a30ba2 0x1cae3658a2f0d3d 0x1ab23ddc1c90195) (w 0x1db23eac6ab15f6 0x72445948b98392 0x13dc27e86749177 0x232e06e869c9183)))))))) (q (q (q (q (q (q (q (w 0xeba46bc3d50e4d 0xf840d543af847e 0x236e1ba842491b3 0x236e46d85050c21) (w 0x90c14e83f1100d 0xf2419d880687e3 0x239e048832a91c3 0x23ae09580e90f21)) (q (w 0x17fe4bc85ff0cf5 0x2aa476c6110849 0xa041cb836b0122 0x4c439983f704ea) (w 0xd7a140c0bb1216 0xd2c066436b9566 0x65c11b434b8486 0x2045228a82872f))) (q (q (w 0x23ee0df84f687ef 0x2aa247ec3d70d8d 0x18e631c8787032e 0x1acc354837d0e4d) (w 0xfd41ea81b70242 0x130435288b107d2 0x24263a488490e92 0x1a3c35486130d65)) (q (w 0x44c08780d10f8e 0x200427e83cf011a 0x48409d813f0422 0x271443f83a90056) (w 0x22c439d8795148a 0x1f8c4848565032e 0x23626086390982 0x43e0d6805f0e85)))) (q (q (q (w 0x4841d4c6c70d51 0xfa41ea874905ee 0x35c435461387ea 0x13a406b83d08c73) (w 0x13f415c81c910d6 0x11e4445867b0efa 0x23426085650446 0x65c26f86131002)) (q (w 0xf4626086130aca 0x11e60e487bd0d59 0x2341e8851f0446 0xcfc31c89ba89bf) (w 0x22c426f8589048a 0x17b428f8223032e 0x236260808d07a2 0x85a1e8c0ad1171))) (q (q (w 0x19d445c83550392 0x1aa226fc6a50d66 0x1acc40083d511a2 0x13f408d8acf0d4a) (w 0x242c40044df89be 0x137e09f84df0f4e 0x9d436488590351 0x1a1c122810f00be)) (q (w 0x14cc298837d08b2 0x15b433d87450dd2 0x13f43528083035a 0x137c26085610a26) (w 0x13042b284030d66 0x6a6260863c8107 0x6a2041c1210106 0x1cec04181a9836e))))) (q (q (q (q (w 0x137c26085610a26 0x13a63ed873a8107 0xd2c08f45898982 0xcf414384f7012a) (w 0x48452285130abe 0x20c11982110b12 0x130409d813f09be 0x1bb44ec40838236)) (q (w 0x47c52280bb0236 0x844119812105e2 0x46c080813b027e 0x35428987948423) (w 0x130428f85650ac2 0x2340418211050f 0x217c24c843c8107 0xfc02087fd0a3e))) (q (q (w 0x7340848119112a 0x130409f80e700a6 0x137c0d4812089bf 0xa1c09d800902aa) (w 0x1b0a0d4c11b011a 0x1ab434b8af9051e 0x6140d080550d4e 0x6dc17585b50d46)) (q (w 0x156003808d0982 0x39402d80cd020d 0x80402a81210142 0x46c04186a90f8e) (w 0x16e1ea88d080ab 0x1a9409086b30056 0x336354808d050e 0x1a4011892b01e1)))) (q (q (q (w 0xc06681b70f3a 0x1f1c04680550352 0x28ca02ac0830236 0x19c0288081004e) (w 0x422013c4c1036e 0x1acc073805300b6 0x2d400480270242 0x1a943e380550172)) (q (w 0x20c354808d050e 0x46c3e385770236 0x2be446840518106 0x2342bb86b30d52) (w 0x20c3e382330236 0x14602882110d4a 0x1aac5178085049d 0x1aa4029c6a70d2e))) (q (q (w 0x19f42f983bb0d4a 0x15635186c10c0e 0x21ac58c87bd05b5 0x164402a843f0392) (w 0x130409082eb0ada 0x8cc2788223011a 0x1d64557405580a2 0x14402a805b8236)) (q (w 0x1a9437686e480ab 0x1a8c33b86a900a6 0x6140d080590aca 0x19f42f9811b004e) (w 0x28e408f86c10c0e 0x4840db85b505d6 0x1304046805100aa 0xbdc44a802a804f)))))) (q (q (q (q (q (w 0x42406b88b28057 0x14b440e86a480a7 0x13f43c38a390b6a 0x85c3f985ae80b3) (w 0x13f402c810f0d56 0x22541cf809d0ac2 0x1a3434186a70806 0x9c01581c9161e)) (q (w 0x130402a8787011a 0x66451c402b80a2 0x13f435687bb00a6 0x7240158569123e) (w 0x15401384c10f0e 0x16c354811b00a2 0x4ec4b7402780a2 0x14613a88a48057))) (q (q (w 0xffc1ea80270751 0x14e26082330aca 0x112402ac6f50cf9 0x16e39586c480b3) (w 0x52c3538af70271 0x5fc0d3878f02ba 0x158427e87ba8107 0x21ac0bb82230f3e)) (q (w 0x130435380dd0442 0x14c34b843f011a 0x13f4454802a810b 0x2d626085610a3e) (w 0x1e5c066c6d10d4d 0x14c0e480b50446 0x1df42b68591010a 0x1b1a042c08d0cf6)))) (q (q (q (w 0x9c04680b595f2 0x108a013c6a900a6 0x162401340538e42 0x12b42ab4027810a) (w 0x2361be8574810b 0x17fa087c27713c1 0x6160fd86a70192 0x188c0c285c30ad9)) (q (w 0x6161fa868d0d4a 0xfd4200881d0489 0x1a0a0c2c1850806 0x1a34399811d05ea) (w 0x6160c2811f0d2e 0x151c34b88cb0e29 0xa04352841b07aa 0x66608d81850242))) (q (q (w 0xecc04c80951095 0x13f447d4095906a 0x68607082208133 0x6a635383d70d69) (w 0x19520e7c1df039d 0x1e40f4405380a6 0x93e18582168423 0x860108b351305)) (q (w 0x85a13bc7d30d69 0xc2c435869d0a9a 0xe4c3fb42818392 0x156c3fe825e850f) (w 0x1ff418c824485b7 0x115c3cd85970882 0x11408240138026 0x5b429c403d807a))))) (q (q (q (q (w 0xffe32386ae82db 0x100e35487830d65 0x11fa22bc43b0f9d 0xcec3eb44ad8a1a) (w 0x17ec47644c18536 0x109449b861089bf 0xf061e08a2689e3 0x13c228fc4c10d51)) (q (w 0xc1405686a50d1e 0x1fe435a44f18982 0xa94353874d013a 0xa2418283650f0a) (w 0x21e204ec2c70a3e 0x274352837f09be 0x27628f83050d1a 0x226226fc0c11331))) (q (q (w 0x1fe435a80970a8a 0x7f435382010f8e 0x1aaa296c305015a 0x19ec391852d029a) (w 0x286c3a6452d887a 0x13b412f815502ca 0x14b416d89ed0882 0x137c03683650182)) (q (w 0xa2426f82a5054e 0x4c31b425f8a3e 0x30c503801b0032 0x1ab2009c25f012e) (w 0xffc36a42db8c8e 0x1c0454086b505b6 0x11fa16dc31908ee 0xb6c19587570482)))) (q (q (q (w 0xf0428f84f11346 0x25c061801b00de 0x281c158809d0026 0xa5c194401384be) (w 0x11fc27842db8486 0xca42b88241067e 0x4c15189a3065e 0x64037801b05b6)) (q (w 0x147c04e825f0186 0x3741df4013812e 0x2200dc6bd0d36 0x4c05c8097054e) (w 0x6c1be805a813b 0x14e4301860b06ba 0x11dc34c83a88037 0xd04088803d0036))) (q (q (w 0x213419783290562 0xa242608305015a 0x2ec16d83c10d4a 0x27ec04e80970026) (w 0x4e04b80130172 0x6e089811713d1 0x91c18280ad02d9 0x231202dc3670d4a)) (q (w 0x1a0409e88f509b2 0x10ec3f8866b039a 0x16c4a6409d8482 0x91c0b640138026) (w 0x180c43c86a880b7 0x2e4352868d0a72 0x130418289990182 0x25ac1a0803c8187))))))) (q (q (q (q (q (q (w 0x140c08f82e50e02 0x1304503836705b2 0x30c03680130236 0x182c1dc86a681bb) (w 0xbac3f385390d32 0xa24153803d0242 0x16c036811b05b2 0x289c1218341067e)) (q (w 0x25c18280ad0652 0x2ec35280c30982 0x6a009c01301ba 0x4e0618013054a) (w 0x1de200dc32d01a9 0x89455b403d91fe 0x36c06c87bd0af6 0x5140a588bb0392))) (q (q (w 0x25e05784f280b7 0x6fc1ae83050e35 0x2bc29c876d0c06 0x36e3e581e68187) (w 0x2c1a06ec3d508ed 0x2404088c8530026 0x97e21d8ab8822f 0x2402158c3910221)) (q (w 0xb66286847711ee 0x211216dc90b0221 0x1bea172c43b000a 0x90433584ef0b82) (w 0x1bea197c6eb0876 0xca43b4824505da 0xc00282e5065e 0x1994287885085cb)))) (q (q (q (w 0x10ec17285e308e6 0x115c2b886eb02d2 0x1c194884482d3 0x91412b8259055a) (w 0x5a421d8a1910d2 0x19ac27788a285cb 0x20ca197c43b05ca 0x120400e8009054e)) (q (w 0x10ec263813b14c6 0xab40018266854f 0xc7418a82a705ce 0x5a450c88690912) (w 0xcbc21d82e50482 0xcbe21d8844854f 0xb4c15642a7854e 0x286443482a7000e))) (q (q (w 0x8d2153c43b02d2 0x158c0f182d3100a 0xa9c3cf84bb0a26 0xe84172866b0cd2) (w 0x10ec24488691432 0x144c590423582d2 0x9d417f824505c2 0x35432142a783c6)) (q (w 0xa9e15386690ab2 0x144c3ff831d0139 0xa9c12b82450e66 0x12cc11a84930876) (w 0x2760b484b90742 0x12e404e866b0c61 0x178204ec1690876 0x2743ed82578536))))) (q (q (q (q (w 0x10ec12b409d8876 0x90c169884684af 0x5a421d87f104ae 0xb9c2f484e082d3) (w 0x10ec12082431072 0x8d40b48493013a 0x10ec09e88f484af 0x20b40b442a7839a)) (q (w 0x1cec41c42d384ae 0x5a4249809d047e 0x2761698257046a 0x23e20b4c47303d1) (w 0x85c3b685ff09fa 0x120c2148378846b 0x1b0c2d8872884af 0xb4e1d88697019a))) (q (q (w 0x1e22170c5e91489 0x297c3a782e582be 0x284435782e10d4a 0x95c241843d0526) (w 0xb1c56e828f0e8e 0x16442e185b300c6 0x199c36087b50ada 0x132c157818d0cf6)) (q (w 0xcfe355817f029a 0xb8617084150d49 0x1a9411180d50ac9 0x1abc0d984150c82) (w 0x120c21e83b105c2 0x18c1638add0e8e 0x12742b685910b66 0x53426582af031a)))) (q (q (q (w 0x95c19f86b50d56 0xb4a12bc28f02fe 0x5fc2e886b5051e 0xaba169c2c70906) (w 0xabe0bf82d3093a 0xb4e43b82a31685 0x1492170c2a30dcd 0x3a43f5433f8876)) (q (w 0x24c41e85be86cb 0x20441d04367863e 0x280a1d4c43b0816 0x1bea1ffc2450742) (w 0x178a205c43b0c56 0xdcc18f840b0a6e 0x20bc1d087090dd6 0x234c1328a010ed2))) (q (q (w 0x293a205c43b0006 0xeec532823f014e 0xffc25c87f10532 0x29e21d87e10752) (w 0x1c19181890fbd 0x23cc15341898876 0x4f457e4299839a 0xffc11f82990a4a)) (q (w 0x62421d8845062a 0xc541b642998816 0xa62153c3a107fe 0x11c3f882a7096a) (w 0x286420581890012 0x1942023c43b054e 0x1f3c42283630a22 0xa9c20580070542)))))) (q (q (q (q (q (w 0x62605380470876 0x72c0aa813b0c69 0xc8c1fe84fb1136 0x102c02381890012) (w 0x29c21d82a71432 0x18c030857a808f 0x556094897c814f 0x6260e981db049d)) (q (w 0x72e0df84fd09e9 0x10920e9c37d0839 0x27f445b41db86fe 0x6413285708533) (w 0x81c29a40198816 0xe441c986d70d26 0x1ac08c42a186ea 0x2fc023412d825a))) (q (q (w 0xea61828896854f 0x53404b43bb93da 0x10244c7856c87fb 0x19d404c876c87ff) (w 0x6e00d8a268133 0x342204c13f0f6d 0xcec1a080cf101e 0x1b415289e88817)) (q (w 0xc7c1e642a581de 0x10763cc8118882b 0x10321adc67906b5 0x2c41ab87f51012) (w 0x132c322815688af 0x39c13b41578a0a 0x86c01b821c88ff 0x3b605f80ec806f)))) (q (q (q (w 0x1472222c44509cd 0x852118c231112a 0x31c0ff42158716 0x16e2063c1c913f2) (w 0x87442b817902fa 0x1a821c5c56d0b22 0x1a22240c68b023a 0x1a5a244c69f023a)) (q (w 0x10ec47a44938b92 0x2ac591836c8983 0x1d940f081fa8157 0x136605681fc83c3) (w 0x137e55d8ac309cd 0x1c6038812301a9 0x1ab2091c70b0d59 0x17435380bd0686))) (q (q (w 0x1a8c20985390bea 0x2f437e8950817b 0x2d144ce838d0242 0x5c037811508ce) (w 0xdca05ec0c100d2 0x1321c6c3711142 0x14e42fa838d048e 0x3a44d286a3000a)) (q (w 0x30405e81190242 0x17d402644e18236 0x91c026c6a30a72 0xc14023802e89df) (w 0x13c629c860b06e6 0xbc1df84b50789 0x16cc54081770d4e 0x13ce29c860b0e86))))) (q (q (q (q (w 0x13cc34282c9077d 0x182c02684f10d56 0x13bc1b983050a72 0x3a42708767048a) (w 0x46406b86a30242 0x30405e89a508ce 0x23bc443404d8236 0xb2623383931036)) (q (w 0xbe29c860b005d 0xfdc04082b90336 0x33c07e80e9048a 0x195c06980ab060a) (w 0x46406b80050fee 0xb24026802308ce 0x46c06080bd134a 0x126425a86be8157))) (q (q (w 0x1c0c0bb87a10d5a 0x15b43a285050c8a 0x3f61618080819f 0x6b415c80cf0d55) (w 0xe64376811b01fa 0xb2402680230156 0x8e06080bd134a 0x35c3048047005d)) (q (w 0x9941b983050232 0x46c05e8023134a 0x1e4c13b404d8182 0x72443582170446) (w 0x1341c683c301d2 0x8c1328373060a 0x46c05e811901ae 0x1202011c0c1000a)))) (q (q (q (w 0x1f1c24484270eca 0x47c34683910d9a 0xdd408d811901d2 0x14d4359404d8676) (w 0x11541c884590f8e 0x13403480150a06 0xdcc47783750046 0x140608265071a)) (q (w 0x1a9c45e86ac809b 0x2ae540805d0ea2 0x4544d28305005d 0x9941b9831f01ae) (w 0x2f6060804d008e 0x116454081490541 0x1c4281845511ca 0x464034801500de))) (q (q (w 0xc08d804d017a 0x99447780230182 0x16fc1f38412802b 0x69c0bb810c809b) (w 0x1d1402688e51502 0x16fc02e811b0ada 0x174367404d8a06 0xe3c3e888e51502)) (q (w 0x23c4026856d0e8a 0x1a4281811b002e 0x5e20980150046 0x46406b88bb0d59) (w 0x13608d80c1002e 0xc038c0e914c1 0x1a0c08e8696817b 0x8c34680bd019f))))))))) (q (q (q (q (q (q (q (q (w 0x13449f89a50232 0x5c00a843f0006 0x47a086c11b0182 0x24fc086872f00e2) (w 0x5c08c89a5009a 0x304001811b087e 0x47a00bc0150046 0x4643978023017a)) (q (w 0x46c0608069134a 0x64c09f8890809b 0xb0401784990302 0x291438782fb00ae) (w 0xdc41b983050676 0x3a406a80d70006 0x464011872f023e 0x304034811b134a))) (q (q (w 0x1ab2017c04d002e 0x2f611180718e52 0x6f40c088910932 0x15c16080fd0812) (w 0x47c08d82fb0486 0x6fc3df86aa81fb 0x20943e3834509ee 0x15b42e18315042a)) (q (w 0x43452280fc821b 0x134017801104b6 0x35c08f80e901aa 0x1a408c89a50e5e) (w 0x8c06080030236 0x1aaa008c017002a 0x2a0400a8add0e86 0x3042e2832711ca)))) (q (q (q (w 0x46c0118503002e 0x2fc4ee40118022 0x12043378488802b 0x1cb418486cd0832) (w 0x10bc1ea83e5167e 0x2200bc68d0236 0x4400b85bf053e 0x2ec3f585d9002a)) (q (w 0x17643f5827713b6 0x1d0200bc0110e82 0x279c1b840238022 0x2ec1c981190082) (w 0x1363668682805f 0x24017868d023a 0x46c00a80110d2e 0x5c18980230f22))) (q (q (w 0x4400440178236 0x218a017c0150047 0xfcc29c88ad0bea 0x17402086a3079e) (w 0x46c15280bb0232 0x80444687c681fb 0x4360e488b9042e 0xc14239871d05f5)) (q (w 0x804086854315d6 0x2a2086c8b90f8e 0x1aac086810f07de 0x170c0638143029a) (w 0x140c2ed80ad0ada 0x2a6152811b0d1a 0x2a420a884907dd 0xbe00b802f01fa))))) (q (q (q (q (w 0x2ec08c80670011 0x44017811f0242 0x1d0400b811b002a 0xabc35640178022) (w 0x137a017c6a70ec2 0x53c27e852103a2 0x5e411182770d66 0x8840e488bb10d6)) (q (w 0x19ec2e1877d005e 0x1a8c4e984430ada 0x1dc406b80170022 0xe64380809b023e) (w 0x2ec09087710fee 0x5c078809b023e 0xc8c4318372805f 0x12643f789108137))) (q (q (w 0xa2418286ad02ee 0x28bc20b822104ee 0x2be4066886b07b2 0x17d4305809b0d2e) (w 0x2435387710a72 0x464351805d0d52 0x4408d802f025a 0x47c05d8121002e)) (q (w 0xc1425c858e805f 0x1a5c3568a2f0932 0x21ac29c847f0c16 0x35c45d8043008a) (w 0x2a605e85648137 0x1264054827700e1 0x101c38782450582 0x5c353809b0ece)))) (q (q (q (w 0x464021804501ae 0x2ec090802f00ce 0xbe354811b023e 0x1572021c3750221) (w 0x2ec02481830322 0x39c2ed8067009e 0x1260df87bc808b 0x1a9c35682d10d45)) (q (w 0x22038c373048e 0x14e42fa8071062e 0x46402e80170022 0x39400440718236) (w 0x1c6017801100e2 0x1f7415381cf020d 0xc5c051809f13a2 0x1c4004815501ca))) (q (q (w 0xbc008811b0f0a 0x2bac29440718486 0x15bc10086ab1202 0x31c0e481fb029a) (w 0xd3427b409b8486 0x35418a85ef0216 0x1a342b685c30136 0x176c02780ad0176)) (q (w 0x5c038800701ce 0xe1c04c4071805e 0x26e10a87c70d66 0x50c0a6855b0d55) (w 0x15b42e1809b018e 0x2ec00987850d1a 0x1c403586a9015a 0x176c0aa80088137)))))) (q (q (q (q (q (w 0x44038806b0136 0x39c1454071805e 0x3540c28b028137 0x46c05d87850136) (w 0x2a60728350813f 0x26d4111877508f1 0x176c00880090236 0x31e2ed8022817b)) (q (w 0x1a8c38d81510d69 0x1a9c1d7808f0d5a 0x1cd408282230eea 0x2a4357888f0646) (w 0x2f406380e5136a 0xafc15c8a450582 0x27c2ed811b00ae 0xbc00b80710e02))) (q (q (w 0x19ec2188a3c80af 0x41c1118479127e 0xc1419180910392 0x46c07282450fde) (w 0x23e2ed8017055a 0x5c19687ef0489 0x440478008817b 0x1c0404f85db0e02)) (q (w 0x15c017801700e2 0x39401280b6811f 0x3542028185017a 0x1c0404f8057011e) (w 0x1c401780170236 0x39c59840258d52 0x1d0c16d86aa80af 0x1c43ca8a8080e3)))) (q (q (q (w 0x39408c877100ba 0x4408d80570012 0x12a038c5030176 0x24008811b01ca) (w 0x12e28180bb0022 0x9a41c6825915c1 0x1c406a804b000e 0x1c628180bb0022)) (q (w 0x8dc25c84bf0155 0x4240f58007033e 0x2ec08c803b020a 0x39c00b80710a06) (w 0xbc08d80250096 0x6bc0418728811f 0x1a0c10186ad0d9e 0xdd4276867508e2))) (q (q (w 0x79c123837106e6 0x14e42b685f50e8a 0x23dc0a086b309fa 0x174351823305b2) (w 0x41408481eb0446 0x23c180803f0932 0x39c08c803b0082 0x12c28180bb0236)) (q (w 0x9400b802f00e2 0x1aa40d4841e807f 0x79c123837106ea 0x141429c86110bea) (w 0x17435185030176 0x2ec08d80e70232 0x5c017804b0a06 0x1f044364041804a))))) (q (q (q (q (w 0x10447b803f0a7a 0x4240f580070602 0x2ec08c803b020a 0x39c00b80710a06) (w 0xbc08d80250096 0xfc3878244807f 0x46401d8105014a 0x2ec08d804b01ce)) (q (w 0xbc01280710a06 0x102c122403b802e 0x46c456836d04aa 0xfe37680bb0022) (w 0xfc00482c30151 0x2ec038803b00ae 0x46c01780250a06 0xf12008c0170022))) (q (q (w 0x2b7416681a702ee 0x17d43a286a70e7a 0xb0454085390ada 0x5c12188df0536) (w 0x20744d340258022 0x16fc509842f01aa 0x2ec2dd8286805f 0xec067868c8077)) (q (w 0x46c2df842f005e 0x960088017004a 0x1a5c35981ab0d69 0x1b343b78022805f) (w 0x9400882ef0b7e 0xc5404e882a8047 0x5c30280cd10d6 0x9dc36682f505f2)))) (q (q (q (w 0xbbc2df807706b6 0x5e00880250046 0x16fc00b864b0fed 0x4408d82ef0d9a) (w 0x4401282e9004a 0x5e1198b128023 0x882011c31506d1 0xd2c366402581ae)) (q (w 0xfe05385808077 0xefc2268289059d 0x20941b88305048e 0x199c29c860b0182) (w 0x95c35688db0cf6 0x1aa435186a7029a 0x35c4d280110886 0x4a4060811901d2))) (q (q (w 0xa12020c00900d2 0x182c1c683730032 0x304355853904ca 0x46406b80e90082) (w 0x30403489a50252 0x12e43e640418012 0x15e446381e68097 0x17d400886a90d46)) (q (w 0x1a635780578a72 0x2fc0aa806b00ba 0x1c60208317148a 0x4a403d80a31489) (w 0x2fc1b680e502aa 0x1ac02e807100d2 0x10602080bf02aa 0x7a2034c1290595))))))) (q (q (q (q (q (q (w 0x1c6536854302e2 0x2040dc84dd03d1 0x1f1c1e8407b80e2 0x20e02085db0176) (w 0x4a42f783410135 0x20c18f801a811f 0x1c009808f067a 0x27e02085db0176)) (q (w 0x11415583ef0829 0x4a40738007065e 0xbdc175882b0106 0x1a2022c041013e) (w 0x112034c5db0176 0x19c001812900f6 0x1a42ed80bb009e 0xfd400d40458082))) (q (q (w 0x1c009808f0a52 0x191426a401b8bb6 0x44424e83ff0a0a 0x26c1a685290abe) (w 0xda413a88950bde 0x2b40d683970036 0x1c07386b700d2 0x13c09485db0176)) (q (w 0x26c45c887a8037 0x20411b8029112a 0x1adc00d855d005a 0x13c0568003039a) (w 0x4a4003806701ce 0x6e2ed80bb0f8e 0xa609e81bd0059 0x65c00b8a830c41)))) (q (q (q (w 0x6c0388081072e 0x1a402280290d6e 0x176c073804f0176 0x104001800700ce) (w 0x162c33d40038252 0x152426740178dba 0x1914331852f11a2 0x8f200dc37d0a0a)) (q (w 0x16942e3822b010a 0x7642aa40298412 0x1092014c02903ae 0x904441402d881a) (w 0x1db2020c9010496 0x177c32e850903aa 0x13e0ae88c8808b 0x19e23b85bd0ec5))) (q (q (w 0x138a034c5df0c39 0x53456b81ff037e 0x1ee18c88a280e3 0x99a00dc45b0035) (w 0x215421c4081847e 0x2160bb88568107 0x21b2021c0430d49 0x23e44a85630462)) (q (w 0x1a9204dc4010f29 0x27e1ba837d0222 0x1032051cb3b0221 0xf7c21140a58b0e) (w 0xaa44cd87fc8153 0xf3c1e687171046 0x1f7a055c47b0b5a 0x10ec1f288730782))))) (q (q (q (q (w 0xc643b0832e816f 0x51a05ec43b0f72 0x10ec408824504fe 0x1c5413b8956817f) (w 0xec41ea83eb07d2 0x246c40440c18836 0xe0c21240c7856e 0x33e0548a890bca)) (q (w 0x13d2072c8db0221 0x13f424580e78862 0x3c60bd8625094e 0x12ba07ec43106f1) (w 0x4163228383070a 0x4260bd84a70915 0x1e52085c135089d 0x24a086c43d0fc2))) (q (q (w 0x1d6c4bd837507aa 0xd9c1ea85548127 0xecc27b843d09fa 0x1c943a5821d037e) (w 0x43e17080d7063e 0x14142bc81050e3d 0xc7c3f78870820b 0xef44f88556822b)) (q (w 0x4a611c84ae823b 0x20f42c684ed1021 0x262c28b8a44825b 0x11b40a341358966) (w 0x12c4808476828f 0xf3c3298892829f 0xf3a0a8c691079a 0x6442da415590e6)))) (q (q (q (w 0x5c658c879f1602 0xc7c28687fb04f1 0x14fc07f894682f7 0x16b4189834f0976) (w 0x91444585170112 0x3fe40888ab0e92 0x7b41ca86f71201 0x139c27584fd060a)) (q (w 0x3fa0c1c4310882 0x2207fc8111202 0x20941a484e50bee 0x64e18981ed06da) (w 0x64e0c98a530c65 0x65e42287610799 0x10205fc0bd017d 0x27aa020c31f0cc2))) (q (q (w 0x67e1b683710626 0x69e0a1895b0a69 0x13020d4c305043d 0x67a0d5c46f08fa) (w 0x25a41d0419f8dda 0x202c19d8794835f 0x1a421a41118222 0x1b8444986f880d3)) (q (w 0x6aa0dec7530d22 0x230c12241ab8876 0x2620e7c43b017a 0x6c42dc41d1860a) (w 0x4a436341d58366 0x75e0a689e48253 0x1a920f3c3850de5 0x1ef200dc0110036)))))) (q (q (q (q (q (w 0x4a20e1c1c3044e 0x1652094c5050c8a 0x19600580650afe 0x7ae059888115e9) (w 0x1a9440582610775 0x72422180ad03d6 0x856035879a8413 0x1c0401a80fd0cd5)) (q (w 0xb1c0fb878f00ca 0x5fc039856d0e8a 0x10a07ec1c7037e 0x14e439087270842) (w 0x36006878a8087 0x85c24684fd0acd 0x1ed41ea83b5076e 0x2bdc306421d8d82))) (q (q (w 0xaca10fc28115ea 0xdec1bb897b049a 0x8de1be85788467 0x22012c1770049) (w 0x18ea00ac0150c1e 0x8f600380ef0552 0x10d430f8a9303c1 0x139c11583050d4a)) (q (w 0x13fc258857d049e 0x15b42e181c90886 0xdb20f0c67b0efa 0x292a120c32109ca) (w 0xfc3c7400d801a 0x16c112822901b2 0x1d140e487bd1176 0x4a430a403f8ada)))) (q (q (q (w 0x4a60f387390706 0x20c059807102d9 0x93456b87470e9e 0x15b42e18483029a) (w 0x108a038c67b0cce 0x10f439f880307aa 0x1e920b6c095063e 0x10c41bc82891092)) (q (w 0x8960bf8095063e 0x8a624f83e110e9 0x92e3aa8ac90b9d 0x2bec21981ad0dfd) (w 0x14c2126c17f0f42 0x72427f89f9088a 0x95633f869c849f 0x26212ccb4b11c9))) (q (q (w 0x4435240998c9e 0x1b6036826a84b7 0x1be211ac30b0469 0x185a130cab90752) (w 0x86a07bc0fb01ee 0x80c26f81790456 0x1d942e185910efa 0x3ee0e4856d0cf6)) (q (w 0x99e239894b0a7d 0x3d645980f50f79 0x126115804901e1 0x2bd421d40f189a2) (w 0x20415642698862 0x69a040c93f0f9e 0x17c1a141a7848e 0x23412d810480bf))))) (q (q (q (q (w 0x9ae21f8ab8811b 0x116c24b849d099d 0x16cc03281fe84eb 0x38406f814d155a) (w 0x170c13a81770442 0x724282856d0c8a 0x10fc35586af0d4e 0x196359826b058e)) (q (w 0x130c0f780350ce1 0x96c101818d109e 0x19142fa8603136e 0x116c0828149011a) (w 0x1abc35185050a72 0x151c24186ab0d52 0x10fc43e86b300ca 0x4a43338abc80cb))) (q (q (w 0x151c241845b0cf6 0x5e40d881a4811b 0x116c2b680170e8a 0x23412d8017829a) (w 0x1acc35486af029a 0x23603284830d56 0x1e540e980230d49 0x1c84333878b048e)) (q (w 0xb744b385390cf6 0x41635581710862 0x2b741ba80231489 0x28a40d687430e72) (w 0x112412389af08b2 0x53433d86670f16 0x1acc35481050d56 0x2340b8843100ca)))) (q (q (q (w 0x234428984948047 0x41626d86a70f2a 0x414351805515ad 0x19435586b30d52) (w 0x96c04681710862 0x23f435340238046 0x1a0c123821500ab 0x1bd40a68aad0896)) (q (w 0x1ad440f845b0ee6 0x8c35586a90d5e 0x24c54a824e80cb 0x170c3be83dd099e) (w 0x1dcc35286110cc6 0x15b433d81e70e3e 0x207c35387830a0a 0x1ad4351845b11fa))) (q (q (w 0x8c35586a90d5e 0x6c35a406580ca 0x19435586a90d5e 0x27ca00dc6b30046) (w 0x2b438880658ece 0x1aa412781fd05ba 0x15b42e185050cc6 0x53435a867b0efa)) (q (w 0x41655c86a6811b 0x192094c43f11fa 0x2343e380bb05ba 0x1940e986a480cb) (w 0x6c28286110252 0x8c35a86a90d56 0x16cc2318a9080cb 0x1614128800b0896)))))))) (q (q (q (q (q (q (q (w 0x7e40fe80870382 0x19ec333856d0b86 0x1612005c747029a 0x16cc10d8063038e) (w 0x2c54981790456 0x18442c880cf0e8e 0x19435185050ada 0x8c35586a90d6a)) (q (w 0x46402e85b28017 0x14aa032c0d70432 0x1941c5854b0a9a 0x7e423180ad0166) (w 0x46c29a867503fa 0x19b4308814d06fa 0x96c2b685c30a0a 0x10fc2588104810f))) (q (q (w 0xbac0748120811b 0x1a9a082c3d314ba 0x96c04681050e0a 0x1534230852e811b) (w 0x8ac468890507be 0x198c308825b06fa 0x5e410d41058a0a 0x1d1c05981f30f12)) (q (w 0x41404686a3088e 0x1d3c04382050406 0x5342b685c30b22 0x6c01186ab0d6a) (w 0x1aa4005825b06fa 0x72c0fc400b8d66 0x198c53789f90037 0x10c42b685c30a0a)))) (q (q (q (w 0x199c22d814d0892 0xc6c35140238cf6 0x8c3e383ed07f2 0x1aac357814d08b6) (w 0x5c421f84e8810f 0x21e00580870966 0x3341ed80850239 0x182c282866d0d4e)) (q (w 0x1a92042c6970a72 0x2b41ac837506de 0x15f40ff8815060a 0x15b42e181c909fe) (w 0x199c36982470efa 0x2ec4ce408d8cf6 0x1f1c04680170d4a 0x53436982470046))) (q (q (w 0x2c24186ab0d6a 0x5e33d8667010e 0x96409986230d49 0x43c08a408d8256) (w 0x21455386230d4a 0x7f4056808d04ee 0x141433186c1049e 0x19ec3be856d0b86)) (q (w 0x212082c6b50d56 0x1f1c0998aa704ee 0x1aac35a814d020a 0x21c00b86af0016) (w 0x77c24884f88017 0x1f6c2b18b210792 0xc3412283ad0676 0x23ac21787c5025a))))) (q (q (q (q (w 0x2c359401787d2 0x14fc474864c8017 0x5ec06a40878a86 0xafc0254105829e) (w 0x20a448089448097 0x15ec32c850a821f 0xee419c81d90166 0x7e40ff874f01c2)) (q (w 0x53412a830b13de 0x151c35586a70392 0x182c2b685c30d82 0xa2433d877d0a72) (w 0x1a9408ac06d127e 0x10fc55c8813021e 0x1eaa087c00b0a4e 0x11643b1811d86ea))) (q (q (w 0x1844355814d0892 0x10c433d86670a0a 0x4a6005810f06c2 0x115c10080870d49) (w 0x25ec0fc81ff06ea 0x1a8c0e4814d0af2 0x184435586a90d5e 0x17d42b685c30a0a)) (q (w 0x4b633d877d0a72 0x1c635580710d45 0x4b4082814f8d4a 0x452094c00b0252) (w 0x2c293843f1572 0x456094825b0022 0xe7c10080c30d19 0x96c3b1884306ea)))) (q (q (q (w 0x1aac0a680588187 0x10c4061805988b2 0x2c08a83610096 0x107449f404b8252) (w 0x7fc144805d015a 0x7240a6884f03de 0x170c35586a90d46 0x10fc29c85f50ada)) (q (w 0x4a412d811b022b 0x1c412d412d8096 0x4a4025812d02f7 0x21e1c880868097) (w 0x1a5431183f90d05 0x7fc10080870d4a 0x1abc351814d13f2 0x1df42b685c30d56))) (q (q (w 0x12c08781c90cf6 0x9fc3b1410f8016 0x14342c68781095a 0x12e005804b021e) (w 0x112c10b8459137d 0xdc41b68247060a 0x15b42e181ff015a 0x1a9a087c67b0cce)) (q (w 0x2ae435786b5151e 0x1414308843f0096 0x80408786a48253 0x23f44fc83750466) (w 0x1ad4351814d0af2 0x18440e486ab0d5e 0x17d42b685c30a0a 0x120c35481290a72)))))) (q (q (q (q (q (w 0x24fa094c04b0016 0x1a9c18587f90512 0x1b621f8ab900da 0x12c35486b5022a) (w 0x4a412d80110236 0x4ac4c88a12822b 0x1a9c30c86970253 0x1a0a096cab90d6a)) (q (w 0xe9440d812f0076 0x21c35286230d2a 0x804056812d0d46 0x1abc0a689f903fe) (w 0x10fc02581c90d56 0x15b42c885c3022a 0xee005867b0efa 0x1e2a049c0930d49))) (q (q (w 0x10c435583d3110a 0x199c01d81159572 0x24c351412d8cf6 0x1aa401d86af00e2) (w 0x24e09685050c22 0x24c0c6c0550d69 0x75a049c04b0d52 0xe4404a86db0862)) (q (w 0x199c35580710d4a 0x24c096800b0cf6 0x21435a41c18076 0x4a40e9c277010b) (w 0x354437869683af 0x1a9c352815b0722 0x7040eb86b500e2 0x2c025803b0126)))) (q (q (q (w 0xec09680708127 0x14ea06ac09304b6 0x96c311839f12c2 0x13dc0098064825b) (w 0x1692032c1bf060e 0x2cc04181d902b2 0x7fc01b81f9015e 0x155c27e84ab00ca)) (q (w 0x141433686c1081e 0xf5c33d86670b22 0x15b42e1814d0e9e 0x4b4287870080cb) (w 0x1694064841e8107 0x7fc0fe8213009e 0x170c3a285050c22 0x8ac1eb814d0ada))) (q (q (w 0xb7c04140af844e 0xcc22f84d68107 0x2bc05980831502 0x5343a78065044e) (w 0x1aa435786b50d4e 0x46c29384830d56 0x1d14282864504b6 0xec025856d0b86)) (q (w 0x1c406a800b0126 0xce049825b0076 0x19ec33381150109 0xec019812904ee) (w 0x1c2019c04b0016 0xcc049825b0076 0x43c03686a48067 0x175c4fc83750402))))) (q (q (q (q (w 0x5c455c814d0d6a 0xcc35586a90392 0x10fc005856d0b86 0xb1c409848e8077) (w 0x1960be81a08097 0x20e005875f0065 0xb1c16e848f0d69 0x108a042c00b0066)) (q (w 0x1aa404186a707ae 0xec04285050c22 0x44036825a8077 0xec21f804b0d6a) (w 0x12e354800b0066 0x178c29d843100b1 0xe7c17182450a1e 0x164175850280b3))) (q (q (w 0xcc01d804b05ba 0xee01982e70016 0x2cc07180010b31 0x1db430b80370162) (w 0xb2025c56d0b22 0x2a43a780b30b0a 0x240446185d6805b 0xb4352810f06ea)) (q (w 0x1d1c0ff89f90402 0x1a8c35a81c9029a 0x141430886ab0d52 0x2c01d856d0b86) (w 0xb6019843f02e2 0x8e411d86190529 0x18bc2cf846b024a 0x58405985850002)))) (q (q (q (w 0x164c4fc81ff0e9e 0x5343a3841114be 0x1a8c35a89af0392 0x16442e186ab0d52) (w 0x14e430185f50ada 0x96c008867b0cce 0x120c21f8171005a 0xec01984c90a4e)) (q (w 0x44c38e40018016 0x91c36d83731202 0x25418f84310f16 0x1ad402a867b0cce) (w 0x1aa403886a5020a 0x2c000803b0d56 0x601d800102f6 0x188c0468aa703a5))) (q (q (w 0x7fc10080870d4a 0x4355814d13f2 0x170c21f803302e2 0xec33d877d0ada) (w 0x712016c1c90016 0x2c016814f0722 0x6000803b0066 0x2e35380cd0501)) (q (w 0x1acc35482370d5d 0xce16a8130805b 0xb541fc81991035 0x2ac23d87d88077) (w 0x1a3405d805680b3 0x1eac04f838715ba 0x1b635786a90006 0x17456e8265003d))))))) (q (q (q (q (w 0x98445f80570012 0x19ec3be80ed0e92 0x50c38882990d5e 0x7243b689f9015a) (w 0x236435a856d0b86 0x184403680b50d2e 0x7e00086a90a0a 0x1f9414e80250931)) (q (w 0x1f1c05d819f0972 0x236435a80b5003e 0xb4352806d0d2e 0x1acc35485050c22) (w 0x109c098401f8002 0x10c445f8014804b 0x13fc0f084e70d4e 0x120c37780250d6a))) (q (q (w 0x19ec3be86b30392 0xd9200ac01f0002 0x7842be86a7060a 0x1f0c34680330d6a) (w 0x72424180150d4a 0x19ec3be86b3003e 0x1dc17f40158002 0x9641182430712)) (q (w 0x8fc39880c100b1 0x9605186b3004a 0x8b41ea88610d4d 0x1ad401784930afa) (w 0x7c0e48025005f 0x1df4282866d0d66 0x1a5c00086af0cf6 0xf544654025802a)))) (q (w 0xb540c7842f0d4e 0x1a34097802f00af 0x1a5c01286a50f86 0x1abc33d877d002a) (w 0x5600f81c90d66 0x1a8c1ae885d14b1 0xf3414482a3060a 0x7e0748a0507ea))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1925350),(1,123159732002961),(5,981870489063284823),(6,7343118679070976666877981905731622),(7,990912322330320938),(8,1761313),(9,14161666199),(10,1117024664754741280),(11,626472621950201671078322110578),(12,1058472920454586482),(13,11437999203544788828198),(15,56831271771081465575258695315221053527),(16,623997044324473768516387455091),(17,66528037625912),(19,16980517037),(20,7707625170668625273859073011679256),(21,1121528813870399661),(22,1117024664016314400),(25,9335110970915060654195),(27,172627352502283),(29,76473229073735627123351585),(30,132506923581645),(31,517972786321621021),(32,9187519003931036016754),(33,8523328073703642333216),(34,307044495029234029039094005782),(35,1058472920454709362),(36,14021155867811495370797),(37,3320805779424407863324),(38,15101231120),(39,166030081343529),(40,132506655146185),(41,203965917265952),(42,119855156830240),(43,5132063719016051823727698590228509),(45,63229099565085),(47,1504261105521385489),(50,7718264843),(51,9335174024612539990130),(52,3911169165219880075336),(54,871582331729489277857846730784),(60,9335174030110903435433),(61,1121520566727778418),(62,8117414166479464726673),(63,9335174025161289031864),(64,581901642269121697734481494150),(68,1139547609620979900),(70,132506251927575),(71,5132063720829071798431397528649843),(74,124259512541298),(75,1396182410777116697),(76,103367622202575374019657750),(77,1139543211708637341),(78,1058472921126355058),(79,1040445321497026649),(82,29319735037954830299922472),(83,213860313350159),(84,1585335794821341216),(90,119857237205024),(91,343045836792535510081774765780566616981618),(94,1058472920723660914),(95,76473229100791863598235762),(96,14020538927446150291571),(97,9335174025161288335393),(99,7464753747913861870062463093432397),(101,1053968764427460658),(102,14631010331),(103,123323420671536547729367072),(109,100948663637102303597707278),(110,1139547609418842205),(114,1040449725314900000),(115,134152364900451),(117,1058466873409249419),(118,127008291610771),(120,7708226882668947707122883601719398),(122,58827227799581),(123,51130646405149),(125,37783396497503785229008984),(126,7637605131141066940439),(127,76473745627646923850342615),(128,1139543211977138336),(129,1080977166776893528),(132,1630371791766306861),(133,76473413581746696365514897),(134,76473450475237594376036466),(136,1085494518219399318),(139,1121523315238363340),(142,1585399025263910944),(143,123155772538913),(144,123155772473377),(145,166041959661582),(148,136904298848413),(152,139103322177693),(153,132506251927705),(154,9335174030111172001937),(155,123709756219537),(156,222104838832168),(163,9187564043226314358990),(164,7584153648),(168,5111783787106236708159583228739699),(170,76171182131347190535766170),(171,4169450606049607680042),(173,68727127891997),(177,1121528814205984994),(180,9187518998982025347224),(182,871580517897997460797720895520),(183,127006882013353),(184,139104396075234),(185,136905573990569),(186,136355549880457),(193,7505118026275152148489828236681266),(194,1139532211961094177),(196,517963990765641781),(197,202317723312173),(198,138553095626784),(201,5111783784083626957172986143670387),(202,1058470170803470504),(203,71032915316055994590183538),(205,129206173704365),(206,76170444013849974603464852),(209,63223663607823),(211,8522940745992001486887),(212,1058466322848104531),(213,1085496718316347506),(215,74962071826276326110314610),(221,97318256050320),(222,623997044324491785664011559027),(225,68727195131957),(229,124252666609715),(231,8892389116448727433330),(232,4464625524579313844246),(234,508934798727790598),(237,1585320400987095065),(240,8522958778535406026843),(241,139102986346675),(242,136904768463029),(244,1121523865060966552),(245,7504776311600451459777816042815498),(246,75264635322574959376261330),(253,170432020283414),(260,61481480581475225940488433811843072010),(262,1121523315305160857),(264,76473745654669071705899160),(270,5131915129939209256279175743225883),(271,916113412246272935181960273926),(272,7717863450),(274,1139531116677316715),(276,14020088508102268952605),(280,1139543210299138205),(282,9186996512698122256406),(286,1058466323317743731),(288,990912329042026643),(292,297137346941367964621597106216),(293,1139547610090471538),(294,13209228976362374389863),(298,15385724031407516999706),(299,126451018588239),(300,1085491219684130973),(301,704545),(303,1058472920723611762),(305,8670956116770867437683),(307,76473745618639723924390072),(308,13651649087466327728215),(312,58829979639878),(315,16912711741),(317,1062978718233100426),(318,9187564043225508806808),(321,76473745564587181741637746),(328,9335174029561348718773),(329,13356005721448725045327),(338,14698537099),(339,1058472920454684786),(343,85769088360527),(344,1121523315909517519),(346,76473450461724046782029938),(354,1139547608681250930),(361,9298240006267967594703),(363,136904298438801),(370,31736221446968253834412038),(385,123159598186640),(392,34457559077345613054541842),(398,117112149532786),(402,120410684416114),(405,963886882650996851),(407,1058472920119132274),(415,76171477279255116050219122),(417,1504261105521385486),(430,1540279456911474710),(431,1540279456911376406),(437,103371717906723774963310614),(444,58830449360938),(461,563013732679901244),(463,136903761952921),(465,12618554848791562485782),(467,9298280537015010918515),(469,1657386792527667271),(489,129207314276466),(497,37480131907821365445066780),(502,139103322103961),(504,9335110967620351402099),(510,1396182411851259929),(513,136354474942496),(518,1837521980254511180),(523,12765628834750780792858),(527,193520556802136),(528,12987052816778924843040),(532,128658296430691),(533,68725986557981),(541,129208120270962),(544,15705333875),(555,100948885025055535192989719),(558,13577312604388663763017),(564,36271648864101102147436584),(568,1085497268072366249),(589,120411020517523),(593,1630365194696540205),(603,9187564045425672847533),(606,1058470171004977307),(608,1058473471284412530),(610,9298280541963685781730),(613,3221569574),(615,202317723697256),(617,1139539913509404845),(618,202317723697200),(619,202317723664432),(620,170434436202534),(635,134154512908402),(637,124258908258418),(640,8195009592078595304595239553302568),(642,413),(646,139104933027954),(647,136905641074802),(649,139104664330354),(650,1139531664151781490),(657,1135041810500321395),(663,1693419988130267224),(665,1693419988130136120),(666,66527433523256),(668,428),(680,13355929156954645700650),(681,37783212025555599678210098),(683,1711436585126035516),(693,26297235985448724523532298),(694,432),(695,136349642801174),(696,1058472919313989746),(697,1540297598853234713),(700,62128917250080),(702,13651153631026661179442),(705,222652312666118),(706,224851335921670),(707,224853617901608),(712,3547451),(713,1540284404713701401),(720,3318049),(721,218256548134952),(723,220455571390504),(724,113643491678320666228826199),(725,3187043),(729,6912557070),(731,1121528813870227632),(737,3547447),(741,1044953869195321459),(742,1139531116543623282),(745,1693419988130209817),(747,1135026959375073312),(750,3285347),(753,1121530463406276722),(755,826975986097646090377973268550),(757,9335133493865563725938),(760,1585329197751697440),(762,3514703),(764,481935743771099215),(766,13893181585),(768,563013732679901276),(769,3514711),(772,1040451924875460722),(773,3514715),(778,213310893555784),(780,1414199008578387997),(781,1067469673812541582),(785,10201260055),(786,1711436585663029293),(787,623994324019996184319509495980),(788,16175079439),(790,118761685925911),(792,14228750535),(793,9298280537014675341427),(799,70730462468694406227099762),(800,94902890647218711393550342),(803,68727060914224),(804,68727060914280),(818,9187537018878160076914),(819,3449191),(821,124259109585010),(825,118761685925912),(826,66528238829624),(829,420),(840,9298280541963484373107),(856,15033106464),(860,131955691208848),(861,9335156015162772258989),(864,416),(867,6510313504),(873,13208413754460270542886),(879,1504255607157899334),(881,9335174025712856998109),(885,1058473471284658290),(888,508960090381549647),(889,6510280736),(894,14564360395),(896,14228775057),(898,563016480385097815),(899,1657456613932376171),(901,166033436835854),(902,109411771653780155100643355),(905,139104596893867),(908,1013430877135569050),(909,1139547609016713330),(912,3514721),(915,53332488683552),(916,7181139994),(918,123709890977999),(921,139103322218696),(923,1139531116141191322),(924,66526963761184),(925,16175079636),(928,14698111110),(930,3547439),(931,6912860171),(932,139103053766856),(935,170430141087763),(938,1139547610090455154),(940,139104395993309),(941,1585329197751664672),(942,123709286842480),(945,1139547610493419634),(949,1139527816330846322),(950,3758506006),(955,138554573168812),(957,120410080493651),(958,3449203),(959,101716705247376),(960,136904298930380),(961,66526963752992),(962,14429642890),(963,1139547610761625714),(964,1918659564040838266886),(966,9335174015815440072885),(967,166033436753934),(970,16174973135),(972,129207784136843),(976,166033437286448),(977,1139544862318485724),(980,1058470171139219594),(981,1585399025262854176),(982,139104060407989),(983,1630362445917413455),(984,69823804979423094368157810),(985,139104597278829),(986,3416427),(990,7181140018),(993,66526292361241),(995,16644243513),(996,1058469622188712090),(998,1139547610761887858),(999,127008761233542),(1000,123709890977992),(1002,1612417324895068264),(1007,76171477279255118197964914),(1011,9335151511563212128460),(1012,76171514199764863985320051),(1014,1139544861244612796),(1024,139104597278893),(1027,8117553798412569755763),(1030,9187537022178641510514),(1033,1139539913509298381),(1035,1414268837164187698),(1036,138555176853619),(1037,123709823844505),(1040,563012083009732650),(1043,9187491979034602586227),(1048,1121523315976634537),(1051,1121530463808970968),(1053,9335038901779036323954),(1055,1058466873409683661),(1056,71032915275520298536501362),(1069,100956448811631300242178062),(1071,8338910223695174844530),(1074,1139547610694869106),(1075,8302021239149329752179),(1077,7718010906),(1084,1540284404713799705),(1092,76473745650166570851860680),(1093,9335174027361318961352),(1097,76171514199764863649734771),(1098,139103053611165),(1101,1058473471284396146),(1102,1121528813870391410),(1103,114852565094406983399596124),(1105,1121520566325100658),(1107,1085494518957662409),(1111,118761685459015),(1113,7181058074),(1114,1139539363686375538),(1117,7718395930),(1119,129207382007947),(1120,7748434218219788238904),(1121,1085496717980950733),(1126,16980320444),(1127,127008761258150),(1128,66526963794007),(1130,14430126281),(1131,121502545149984),(1134,16175079625),(1135,16175079629),(1136,8117553800061971415155),(1137,1657393389933232205),(1139,963886882651021427),(1143,127008090284167),(1146,127558852821160),(1147,1139544862318362829),(1150,68725987041312),(1152,136903762043084),(1153,1121523315976560841),(1154,1585335794821423189),(1155,8560329705974532849870),(1157,1810649),(1159,1139539913106604205),(1180,9150666051479267893455),(1183,129207784521866),(1189,1139547611365736648),(1192,986399382491603098),(1207,1121528813870399656),(1213,12987016787981905813536),(1221,1139547611298889960),(1226,1139547609688113333),(1227,1121530463808970977),(1229,116009685147786),(1241,136905372737753),(1243,1657386792527921249),(1250,1008919579853389968),(1268,986402131404865678),(1276,170432020283430),(1282,139102919409821),(1286,1121528813870399654),(1288,172631714603050),(1300,1139543212648366256),(1301,224308023312483),(1308,1121528814205984944),(1309,8597223194671640666322),(1311,1139544862318485692),(1314,16174973073),(1316,1139544860908757149),(1317,199018853261410),(1323,136355549880488),(1324,1504255607157899278),(1327,1612345848116207695),(1330,129758144512172),(1332,13355924648408021327914),(1344,16107307057),(1346,1630371792169033826),(1348,12987052816778052313120),(1349,1824026575072108616),(1350,1058470171944239243),(1353,224858248519724),(1358,1121530463808970936),(1360,1085496717511073962),(1363,132506252435609),(1367,1121528813467697312),(1372,129207784661199),(1373,170432422887465),(1375,1360145916639969297),(1376,1121528813869989997),(1378,1139547611366039759),(1383,1139543211977146528),(1384,1013430877136027850),(1385,172630506700850),(1388,1139547609419391129),(1390,13825605647),(1397,1121528813870317752),(1401,65289853400915678606860438),(1403,222657211752454),(1418,1139531116342124698),(1422,138548934877277),(1435,75264524642109967363121304)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2332530 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0xe8c058806503d5 0x9612d80110d4e 0x1aa434b80f711a1 0x13fc07d402f84b6) (w 0xbc00f86b500b3 0x120c354837d004a 0x180c2fa81c904b6 0x46c33d877d0a72)) (q (w 0xbe019803a804b 0x18740be814b0b05 0x10d4060800f03fe 0x139c353830f06aa) (w 0x13fc0f0857d01f6 0x1a34012802f0d6a 0x1f0c33685c30efa 0x724282856d0cf6))) (q (q (w 0x422184830d66 0x21aa00ac01504b6 0x22543a48223019a 0x13f446a87a3147e) (w 0x10c427584e7060a 0x9633d877d02e2 0x174c18283750ce5 0x1ad427f857d01f6)) (q (w 0x42218483004a 0x1df428286630392 0x100c352402f8cf6 0x1acc00a802f0067) (w 0x23bc004402f8d52 0x30407688bf0077 0x78407d86a706ea 0x120c01286b509fe)))) (q (q (q (w 0x19b40e480010886 0x15c35a40258a0a 0x4cc353869703c2 0x1f0c346812f154e) (w 0x5424180250d4a 0x960e480010d66 0x1e0c352402f805e 0x196074895080af)) (q (w 0x7fa037c06f04c5 0x1402038c0b30296 0x1c42c186b31576 0x88c10d803702f2) (w 0x139c18784fd147e 0x170c2c8877d09d6 0x110c241856d0cf6 0x5c421881c904b6))) (q (q (w 0x560008015005e 0x1aa435a837d00b1 0x54359825b0906 0x9401780010886) (w 0x11c15387b0802b 0xb200cc43b0032 0x64352843b02e2 0x1f3a012c001002a)) (q (w 0x2b405c835f048e 0x27412f80be805f 0x540008019004a 0x6401686a4804b) (w 0x73a023c001002a 0x1aa41be85d70356 0xcfa02cc0190d4a 0xc9447a813d039a))))) (q (q (q (q (w 0x2f40e787df08de 0x16402340778876 0x1660128001002a 0x186434b812715e5) (w 0x1b62041c66b037e 0x16436286cb11fa 0x54012804700ee 0x295c37540478002)) (q (w 0x914467825d02a6 0x22fc49f8009053a 0x1dc3ef8325016e 0x64023809d017a) (w 0x54000843b004a 0x19d42e1801a804b 0x116444d401b8ada 0x10ec00d85350286))) (q (q (w 0x226c0b388f48037 0x34a023c43b02ea 0x180c10087c7005e 0x1aa41be85390036) (w 0x11c12d811b0d66 0x440d7843b02e2 0x16600a8001004a 0x402c80170139)) (q (w 0x94008811b002a 0x1f7c0508328802f 0x1a9c0ad80830d2e 0x34c068804700ee) (w 0x6c10087c7005e 0x14e41be85910c06 0x1acc35486b50ada 0x5c12d811b0876)))) (q (q (q (w 0x40128011035e 0xf1c38c401b802a 0xc9405b88bf127e 0x27405e80770fbe) (w 0x46c00880170036 0x400a843b004a 0x5e1ba8578802b 0x45a00dc39f15b1)) (q (w 0x12ec44540259026 0xe7c1338542805f 0x1660c180fe808f 0x1841f180d90ad5) (w 0xddc06384570346 0x25ec36f8a5906f6 0x24fc35182890af2 0x18441d885471572))) (q (q (w 0x14e42fa85050c8a 0x19ec3be80590d4a 0x400a81c90d5e 0x6c0ed868c80ef) (w 0x5cc239802f0282 0x139c27e80170a76 0xfc411e80770862 0x18443be80590d4a)) (q (w 0x1abc0e485050cf6 0x20c200bc0150002 0x502017c475120e 0xf5441884d3132a) (w 0x1662bc897b06ea 0x8d406f80e10411 0x1a8c01286a504aa 0x1b04308877d00b2)))))) (q (q (q (q (q (w 0x1a9c0e485050cf6 0x5400084830d5e 0x11440b2807e804b 0x1c4a02cc47508a6) (w 0x125c15d84731296 0x12ec269819511ea 0x9203bc13f0276 0x4740f64025802e)) (q (w 0x139c352830509fa 0x18443be826909d6 0x1a9c0e485050cf6 0x9421880150002) (w 0x1ac200bc6a9002e 0x4d43bf8aeb06ea 0x5c23680271452 0x1aba00bc001002a))) (q (q (w 0x11642828645099e 0x127425c805911ea 0x1dc00a800114ca 0x2922012c001002a) (w 0x146400d811f030a 0xe7c00f811e80ef 0x139c27e817306ea 0x10c412d811b0392)) (q (w 0x1df429c86030bea 0xfc400a80250cf6 0x61200fc0170022 0x1fe400853b073e) (w 0x13f4041c1c909cd 0x12ec445847300fe 0xfc403b801f0282 0x19ec3be84310022)))) (q (q (q (w 0x540008017004a 0x413486a6803f 0x20a03fc25b00ef 0x1fa041c67b0efa) (w 0x9433d877d003e 0x20a00fc6a9002e 0x2b140a380258862 0x11b4259898b09fa)) (q (w 0x5400b8011003e 0x1b8c29d40178002 0x1640a08519132a 0x12e4532401f8f02) (w 0x1b8c47a401f803e 0x7e00f813b09a6 0x26543d684b90f01 0x1e0400d816880b3))) (q (q (w 0x50402c83fb0e66 0x16627e80828037 0x7c218878102e6 0x1fe0008015002e) (w 0x12e42af84fd0049 0x7c00d807f07f6 0x6e00b8001002a 0x200435d881b03d1)) (q (w 0x6c3c080270276 0x14ea012c015002e 0x94399847300b2 0x5c00f84310f02) (w 0x243a00fc001002a 0x6c00f83fb0572 0x131c5324017802e 0x2200fc0170037))))) (q (q (q (q (w 0x24040a882410f32 0x1144010801d0d22 0x7c2368a0d037a 0x760008017002a) (w 0x230c14e84bd02a9 0x1dea00ec017003a 0x72411084eb01ae 0x150200fc67b0efa)) (q (w 0x80427e83051476 0x7240fd84e709d6 0x1df42b685c30862 0xa8c13d40218cf6) (w 0x24040c94025854a 0x15ac1ef86f080b3 0x296436f806106a6 0x1aa435a86af0d46))) (q (q (w 0x139c2758333061e 0x60424c82890392 0x17d43be8025047a 0x131c21885390cf6) (w 0x5c00e80590d4a 0xf22012c001002a 0x21aa03fc8930fd2 0xf3403e80d704ee)) (q (w 0x146c41b833b068e 0x1a44122814103ca 0x28e440c82fd0372 0x5c01281bd08da) (w 0x238203ec001002a 0x1f4248807f1216 0x5c00a802500b2 0x7a012c01d0002)))) (q (q (q (w 0x74218849902ee 0x5c3bb8025053a 0x201c1b1816e803b 0x1a4403f81bb107e) (w 0x7455085b705e2 0x540128243053a 0x8200ec0170002 0x13ac18289010c5a)) (q (w 0x19ec3be81c90862 0x960c686a88043 0x87c3534059802e 0x170c3be80710d6a) (w 0x72412d856d0cf6 0x4221848300b2 0x7600e807d802e 0x2bac106820b0281))) (q (q (w 0x1d040d4407f873e 0x19ec3be84eb00de 0x1be0e48ab90862 0xf5c029408380fa) (w 0x1aa435a86a700ee 0x126c01d40538d4a 0x13ac1bd80688077 0xf3401d83050d4a)) (q (w 0xf541ef80eb01d2 0x1a5c1ba83350efa 0x10ac2bc867b0d8e 0x120c35486b50d5e) (w 0x5c00081c90886 0xe64029403b80b2 0x18cc2918a9d041e 0x64417e83031542))))))) (q (q (q (q (q (q (w 0x12dc40c802b036e 0x54041803b08da 0x4ec09f80170002 0x5840a4402b803a) (w 0x179a014c02902ba 0xd5c0a2846911c6 0x12c3b681f9044e 0x1bc41bd837f0052)) (q (w 0x15b42e1866d0c8a 0x184448285390bea 0xd0447340298a0a 0xa41ea83cd033a) (w 0x149c24180f301d2 0x46c00e8187027e 0x1a8c35483b10022 0x1bc00b86b50392))) (q (q (w 0x110c00a802b04b6 0x12a420640298002 0x155c08180d90b0a 0x2c7434b886b006e) (w 0x1644038802904ee 0x14142b6866d0b86 0x1aa435a86af0392 0x1bc015825b002e)) (q (w 0x6dc4e2819a8053 0x1bc01484b71032 0x7400b8001002a 0x1cb4568401d80fa) (w 0xac443382a30f02 0x4a400586b48053 0xa415886a5002e 0x2e0008015003a)))) (q (q (q (w 0x10bc35c86fd104d 0xa609583eb05ae 0x844778a8d0011 0x11cc3e840098936) (w 0x139c18285cb079a 0x160c30e843509d6 0x1e0400486a500e2 0x36406b81770f92)) (q (w 0x1a5c435821b006e 0x110c241802904ee 0x5c35a801d0002 0x15b42c885c30392) (w 0x54005867b0efa 0x2b7442d84d68013 0x186434b82d71502 0x16442fa80090d4e))) (q (q (w 0x15b429c86450e8a 0x1abc35181c90a0a 0x7400b80010d6a 0x154a004c00b002a) (w 0x9dc0b584311582 0x206c09581e9166e 0x265c27e86b50392 0xe9c5758aaf0c66)) (q (w 0x423689b3002e 0x2600e8009002a 0x632005c31d1145 0x2194354843b05a6) (w 0x5e0048001002a 0x49c2b8899b0231 0x3a4123819701d6 0xdec2f383d50d1a))))) (q (q (q (q (w 0x76c48283d30d2e 0x15e4054897b11fa 0x1abc35180250856 0x184421d84830d6a) (w 0x1aa429c85f50a0a 0x219400b80190d4a 0x5e00080150012 0x210412284731019)) (q (w 0xb4c0178665053a 0x5c04e80bd0082 0x400a843b10ca 0x1ea412240178012) (w 0x6a005c0070016 0x734194813f0486 0x240c005832f10be 0x2e21d886505a6))) (q (q (w 0x6615480ef02a9 0x11cc260813b0035 0x6449f829d048a 0x6621d8865017a) (w 0x734121813f0c4d 0x10ec197885f0652 0x1400380808037 0x2c00c843b0036)) (q (w 0x5443280170022 0x18c2002c0090002 0x178c375803d0a1e 0x2421d800508da) (w 0x292a000c001002a 0x10a43ea87a1099a 0x1d1435586af0d5a 0x1ed433d86670ada)))) (q (q (q (w 0x15ba002c0010d82 0x24e41f686a50c46 0x121400f86a6800f 0x1b7c1388289090e) (w 0x1914139826f136e 0x1abc29c85f50a0a 0x2e05682348013 0x1ce2007c4fd001d)) (q (w 0x1aa43598015813e 0x1a940368696802f 0x5c351802d007e 0x184400286b31576) (w 0x1ab42b685c30a0a 0x222200bc1c90002 0x17c200cc7490e6e 0x240c00c86a7043a))) (q (q (w 0x1abc28286110882 0x154200dc0d70d5a 0x87407c83e30942 0x1d6c4bd8009066a) (w 0x1aa400b801b0d46 0x1ed42828611000a 0x5fc35785470d82 0x1ab43de82231176)) (q (w 0x4c2004c1c90002 0x1a8c01f8697119a 0x110435980071576 0x1ef4111856d0b86) (w 0x332003c1c90d5a 0x35c48181290032 0xfa400787ec802f 0x17c0858682801f)))))) (q (q (q (q (q (w 0x1a8c00786a7019a 0x88c0048007002e 0x1ab40bf88bb0f7a 0x14e42fa80050882) (w 0x2c52004c1c90002 0x292007c0890656 0x191c054875b0366 0x1aa438380030d4a)) (q (w 0x205c28286450c22 0x8ac0e1856d0b22 0x2435a81c90f7a 0x5e00086ad0d5e) (w 0xedc18283cb0d4d 0x35c44f857d07aa 0xb5c38340198512 0x5c00c86b30037))) (q (q (w 0x5fc45d849f091a 0x1abc35686b5102e 0x1644282866d0c8a 0x1ed433d877d0ada) (w 0x240e480010d82 0xd04050832a8013 0x5e1fa8b15020e 0x5c353821d11a1)) (q (w 0x7243e1868d003b 0x62c117401f81ae 0x8657b81890baa 0x2c540078091020d) (w 0x1acc01086a707ea 0x1a5c11180d70a8e 0x7c00386a8801f 0x88c34b800f0a4e)))) (q (q (q (w 0x22ec3de80f500e2 0x1abc35681c902fe 0x170c2828645000a 0x4408d80010ada) (w 0x27a2002c00904b6 0x1684092400780d6 0x92409c800f8b26 0x191c146890502be)) (q (w 0x127c12d86a3136e 0x7e38380730d5e 0x1c08c800b0d4d 0x1844383801f00d6) (w 0x14e430185050c8a 0x1acc144825b0236 0x1c00d86a8800f 0x8ac24680190d66))) (q (q (w 0x70c24f881701ae 0x5fc45d87bd01ea 0x1abc35686b50392 0x1644282866d0c8a) (w 0x1ed433d877d0ada 0x1400480010d82 0x92c0ef8290800b 0x1e00280010eaa)) (q (w 0x180439383370a0d 0xdd445786a48013 0x1ce43c186d30f8e 0x1aa4359814d0046) (w 0x1abc33d86670d56 0x7cc199835c8017 0xc432f88b30a12 0x6c412987891526))))) (q (q (q (q (w 0x1b4c3a782050406 0x16a43d085b306fa 0x1aa4359814d0046 0x141433185470d56) (w 0x180c2b685c30e8a 0x5fc33d86670a72 0x2c356825b000a 0x1e12005c6af0002)) (q (w 0x2d40b68609054a 0x1c84005800500da 0x1acc35480010a72 0x6635486b300ae) (w 0x157c12182bd0c35 0x1ac2fe88950fce 0x13541ea87b28037 0x96c00d8a8111a2))) (q (q (w 0x50c0fa836a8037 0x11643808a810996 0x13f428985330a5e 0x141433186450036) (w 0x1ab40bf85390c06 0x6e12d86a906fa 0x16ac2d184370945 0x2afa00fc59b0b3a)) (q (w 0xa341f14021836a 0x960bf87af091a 0x185438580b1014d 0x9425084cd008a) (w 0x14d433a84650672 0x1b043da856d0e8a 0x80c00f8124804b 0x84012804f040e)))) (q (q (q (w 0x3cc00d86a30de2 0x1b043da856d0e8a 0x151c22186ad02fe 0x6e12d86a906fa) (w 0x14e430180fd06b9 0x292c266852e803f 0x7c421884fd0996 0x198c46084fb09ee)) (q (w 0x5fc36087b50a0a 0x1840ea4025837e 0x7dc351878f0996 0xc141ae801f0166) (w 0x48434b80f5004a 0x96c354837d0036 0x14e4301856d0e8a 0x2c35986ad02fe))) (q (q (w 0x1abc0008019000a 0xdd406e85f08017 0x1c8435786a90f56 0x6600580050a72) (w 0x1740358a810245 0x1d1408d80130232 0x6fc38d872901ae 0x12743c3822315a6)) (q (w 0x10c436087b51496 0x15b42c886ad000e 0x1400580010032 0xdd403386a68027) (w 0x1aa435186f1051e 0x1f341ea80130d5e 0xde43da8a4b093a 0x10f4356817f0d82)))))))) (q (q (q (q (q (q (w 0x400580070862 0x116c3244007800a 0x1abc35586b50d66 0x2e00080070d5a) (w 0x110c35a80f10d65 0x1ed435786ad0016 0x141436086450cda 0x2e0008007000a)) (q (w 0x169c545865b0011 0x28440d981b10272 0x19142c8815708ba 0x1aac282856d1042) (w 0x1aa40058527000a 0x1abc00386b5093e 0x4e00086ad02fe 0x2a2c353826d00c9))) (q (q (w 0xa2432d800907ae 0x123430e85dd0d2e 0x1ed421b82291422 0x1b04410866d0b22) (w 0x5fc24f85050ada 0x149c00280130886 0x435686af0016 0x2635480070d6a)) (q (w 0x1e2409c8253001d 0x1d3c01a81b30362 0x96c0a685b302ae 0x14e4301856d0b86) (w 0xeac545841e8017 0x1684092837f0b26 0x1cc00584370c3a 0x1c1c1148a11091a)))) (q (q (q (w 0x19b42c886030f6a 0x1b0441086110c8a 0x96c282856d0a72 0x1aa424f817f0012) (w 0x1435786ad0d6a 0x15ca003c001000e 0x1445a4009834e 0x132005c0070002)) (q (w 0x1ab400586a30042 0x400285eb0d5e 0x2e2b68745000e 0x4dc3e3802301e1) (w 0xba435182930d4e 0x1435986b50e0e 0x1ed43368645000e 0x141435686af0d82))) (q (q (w 0xe6a007c0010016 0xb5c13b88170396 0x1ad454284310e0e 0x1400386af0d5a) (w 0x15b42c885050c8a 0x400786c10f6a 0xe743ae40058016 0x13240978acf05e6)) (q (w 0x3940938016800f 0x87407c86a70d2e 0x1acc12686ab0086 0x199c2b6874502fe) (w 0x88c45d80d70cf6 0x1ab400281c90f7a 0x229c047400b8002 0x874353400f8176))))) (q (q (q (q (w 0x35c35280170842 0x3c12686aa8027 0xfc34b81270026 0x1c840bf800b0d46) (w 0x19ec33387450a72 0x15b42e18abb0882 0x1ef411188bb0d66 0x435680050392)) (q (w 0x3d400e86968017 0x2c08d801104b6 0x22ec06b817f0d66 0x1ab40e487bd0446) (w 0x1164229400b8002 0x50c0a685350d56 0x1f1c34689f9070e 0x170c35984410016))) (q (q (w 0x1a8a005c0010ada 0x1a9c3568257021a 0x1a8c56e8342801f 0x2ec353800f0222) (w 0x14e42fa82250006 0x2c00280010d5a 0x1aa435980570d52 0x44415786a28007)) (q (w 0x89405d86a7001e 0x2c00086ad000a 0x1acc00180570d52 0xbac35140038d52) (w 0x1a0c092859b014e 0x1e842d9874f00ea 0x96c0bf86ab029a 0xa5c171883a8023)))) (q (q (q (w 0x1ca2009ca0501d2 0x157c111849d0e1a 0x1ed40bf85130ed6 0x26c46887950d82) (w 0x4e12d80130d4e 0x504218849d08e1 0xa2428a8379091a 0x1b043da8a0507ea)) (q (w 0x11c41188140802f 0x29a424e843100a2 0x1a8c00b86a70f5e 0x9c07980110026) (w 0x15b42e1874502fe 0x2912008c6c10f6a 0x1a8c15786a70b9a 0x1a5c07a81bf05d6))) (q (q (w 0x31400180110242 0x400286ad0d66 0x21e2001c6a90016 0xe1c12d862303a2) (w 0x1f1c34683870de6 0x1acc354800b0006 0x1a5a001c5390c06 0x7ec4fc808d00b6)) (q (w 0x3a005c56d0b86 0x1aac1fe86a5044a 0x1a342b685c30d66 0xc00387c70016) (w 0x3e00280010d5a 0x1415a842d0201 0x188c1c080988023 0x2c00780110d4a)))))) (q (q (q (q (q (w 0xc00387c70d1a 0x1ab435985390c06 0x39a001c0050002 0x12743de8a4b037e) (w 0x1e2b1855f0446 0x78c162878d0505 0x1d5412581dd03be 0x11c480827c801f)) (q (w 0x25bc25f807902ca 0x46236845302c6 0x10a40bf814d0019 0x1ed433386ad0d56) (w 0x4006c67b0d82 0x10f400780138a8e 0x1a007c0030002 0x1ed435686a911ae))) (q (q (w 0x14343b183750d82 0x3c23680110882 0x1e00180050002 0xc00084410021) (w 0x78c1254011800a 0x10f400987590eaa 0x1c00180050002 0x1e0403f82108027)) (q (w 0x1c009846d05da 0x1e0018005004e 0x23da008c011001d 0x14343b180c31216) (w 0x1c007846d0022 0x292a001c0050006 0x10a400687bd0a96 0x1b043da86ad0196)))) (q (q (q (w 0xca003c0010392 0x4003843d012a 0x1aa400186b500aa 0x297c03182e4801b) (w 0x1ec3ca86a30e8e 0x25402486a50e9e 0x170c282866d087a 0x1b043da867b0cce)) (q (w 0x28440a687450f42 0x16cc35a856d0b22 0xc35586ad02fe 0x15400380050002) (w 0xc35a86a9001a 0x1aac0bf85b30c52 0x3600080050d5a 0x18c0af80490f11))) (q (q (w 0xbac351874714be 0x16cc3a780750d06 0x5fc3d0814d1422 0x1c00286ab0d6a) (w 0x170c3a285050cda 0x19ec333856d0b22 0x96c00186c10f6a 0x1e00680010d5a)) (q (w 0x161c06780150d45 0x72427f8abb0c4a 0x14143368611000e 0x16440bf8a110b86) (w 0x3600186b50ada 0x1362007c015000d 0x161c5498609028a 0x19b43c180490d4a))))) (q (q (q (q (w 0x284436087b50b86 0x33c2b6859102fe 0x105a008c5050c22 0xdf42fc83110116) (w 0x1a9c2eb83d70706 0x1a8c0548a890022 0x1844003800d001e 0x1ad429c860b0a0a)) (q (w 0x4cc40b400d8006 0xc00581c90f8e 0x12005c0050002 0x18fc39d400f85ce) (w 0x71c56e80da8023 0x1a942b782f90662 0x9640468133048a 0x1a9c157812b11be))) (q (q (w 0x2c00786a30022 0x1acc00686a911ba 0x14e42fa856d0b22 0x3600080050d5a) (w 0xe4246854f11a1 0x2aec03886250f12 0x13fc2be808b0f7a 0x141433688bb0392)) (q (w 0x1ed433d877d0b86 0x1ab40bf8a110d82 0x1ad4000856d0b22 0x96c35986a90006) (w 0x57c2654013801a 0x5610281450a6a 0x25a00bc3e111a1 0x15b42e182070012)))) (q (q (q (w 0xde2004c5390c06 0x12414485871456 0x1a9c1ea80e9079e 0x5c34b870511a2) (w 0x1aa41be8013002a 0x141433680070886 0x3412d86c10f6a 0x1ab40bf8a110d66)) (q (w 0x1ad4000856d0b22 0xe0400440138006 0x1a9c15781330d1a 0x2c00786a30022) (w 0x1ab4359801311ba 0x142b68591000e 0x26006825b0002 0x1b1c20f840d04b5))) (q (q (w 0x52c2c386410a9e 0x1c2c0d28035028a 0x28e444e81ad0d52 0x292c1bc849d094a) (w 0x10c42208a110212 0x16443da84c502fe 0x15b436086110e8a 0x1435686b50a0a)) (q (w 0x2400380010006 0x0 0x0 0x0) (w 0x0 0x0 0x0 0x0))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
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
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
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
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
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
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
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
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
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
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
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
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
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
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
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
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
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
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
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
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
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
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h32 h55 h59 h61 h79 h95 h97 h104 h114
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u40 := (R u104 Z2011 104)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u96 := (R u127 (R u95 (R u79 Z1589 79) 95) 127)
  have u93 := (R u127 (R u95 (R u79 Z1595 79) 95) 127)
  have u91 := (R u127 (R u95 (R u79 Z1598 79) 95) 127)
  have u87 := (R u127 (R u95 (R u79 Z1599 79) 95) 127)
  have u17 := (R (R Z3987 u32 32) u96 96)
  have u81 := (R (R Z3988 u32 32) u96 96)
  have u23 := (R (R (R Z4019 u32 32) u87 87) u96 96)
  have u27 := (R (R (R Z4035 u32 32) u91 91) u96 96)
  have u29 := (R (R (R Z4050 u32 32) u93 93) u96 96)
  have u33 := (R (R Z4065 u32 32) u96 96)
  have u50 := (R (R Z4071 u32 32) u96 96)
  have good : Claims4 f s2332530 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z1394,Z2374,Z3721⟩,⟨Z400,(R u104 (R u98 Z1838 98) 104),(R Z2699 u114 114),Z3886⟩,⟨Z716,(R u104 Z2061 104),Z2969,Z716⟩,⟨(R (R (R Z1070 u81 81) u87 87) u93 93),Z2233,Z3323,(R (R (R Z1070 u81 81) u87 87) u93 93)⟩⟩,⟨⟨Z146,(R (R (R u29 Z1473 29) u31 31) u61 61),Z2458,Z3784⟩,⟨Z486,Z1888,Z2756,Z3960⟩,⟨Z792,Z2103,(R Z3015 u114 114),Z792⟩,⟨Z1126,Z2266,Z3473,Z1126⟩⟩,⟨⟨(R u65 Z233 65),(R u98 Z1736 98),(R (R (R Z2539 u81 81) u97 97) u114 114),Z3817⟩,⟨(R u79 Z556 79),(R u104 (R u98 Z1943 98) 104),Z2794,Z4128⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u98 Z2152 98),(R Z3121 u123 123),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨(R u29 (R u27 Z1236 27) 29),Z2307,Z3577,(R u29 (R u27 Z1236 27) 29)⟩⟩,⟨⟨(R u23 Z316 23),Z1790,Z2655,Z3854⟩,⟨(R u29 Z638 29),(R u104 Z2042 104),Z2912,(R u29 Z638 29)⟩,⟨(R u18 Z985 18),(R Z2196 u59 59),(R (R Z3225 u125 125) u128 128),(R u18 Z985 18)⟩,⟨(R u82 Z1322 82),Z2345,Z3637,(R u82 Z1322 82)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R Z1420 u32 32),Z2378,Z3737⟩,⟨(R u1 Z423 1),Z1852,(R (R Z2721 u55 55) u61 61),Z3916⟩,⟨Z721,Z2074,(R Z2990 u50 50),Z721⟩,⟨(R u18 Z1081 18),Z2250,Z3331,(R u18 Z1081 18)⟩⟩,⟨⟨Z186,(R u29 Z1508 29),Z2474,Z3791⟩,⟨(R Z509 u66 66),Z1898,Z2767,(R (R Z4070 u32 32) u96 96)⟩,⟨(R u79 Z805 79),(R Z2112 u97 97),Z3083,(R u79 Z805 79)⟩,⟨(R (R (R u23 Z1154 23) u31 31) u55 55),Z2270,Z3493,(R (R (R u23 Z1154 23) u31 31) u55 55)⟩⟩,⟨⟨Z244,Z1751,(R (R Z2616 u55 55) u59 59),Z3830⟩,⟨Z584,Z1971,Z2859,Z4135⟩,⟨(R u27 Z926 27),(R u98 Z2160 98),Z3194,(R u27 Z926 27)⟩,⟨(R u29 (R u27 Z1248 27) 29),(R (R Z2323 u111 111) u125 125),Z3589,(R u29 (R u27 Z1248 27) 29)⟩⟩,⟨⟨(R u79 Z331 79),(R Z1795 u97 97),(R Z2671 u50 50),Z3866⟩,⟨(R u79 Z648 79),(R u104 Z2046 104),(R (R Z2935 u59 59) u61 61),(R u79 Z648 79)⟩,⟨(R u82 Z1000 82),(R (R Z2217 u111 111) u123 123),(R Z3229 u128 128),(R u82 Z1000 82)⟩,⟨(R u82 Z1329 82),Z2358,Z3665,(R u82 Z1329 82)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z1442 u91 91) u96 96),(R u63 Z2388 63),Z3758⟩,⟨(R u65 Z441 65),Z1867,Z2732,Z3931⟩,⟨(R u95 (R u79 Z756 79) 95),(R Z2088 u33 33),Z2995,(R u95 (R u79 Z756 79) 95)⟩,⟨(R u82 Z1103 82),Z2255,Z3339,(R u82 Z1103 82)⟩⟩,⟨⟨(R u1 Z205 1),Z1545,Z2488,Z3801⟩,⟨(R u27 Z528 27),(R Z1903 u97 97),(R Z2779 u50 50),(R (R Z4076 u32 32) u96 96)⟩,⟨(R u79 Z812 79),Z2117,(R Z3093 u59 59),(R u79 Z812 79)⟩,⟨(R u23 Z1186 23),Z2276,Z3538,(R u23 Z1186 23)⟩⟩,⟨⟨Z276,Z1765,(R (R Z2641 u119 119) u123 123),Z3837⟩,⟨Z614,(R Z1984 u55 55),(R Z2881 u55 55),Z4154⟩,⟨(R u27 Z937 27),Z2170,(R Z3198 u61 61),(R u27 Z937 27)⟩,⟨Z1288,(R Z2327 u125 125),Z3595,Z1288⟩⟩,⟨⟨(R Z349 u87 87),(R u34 Z1802 34),Z2680,Z3875⟩,⟨(R Z669 u93 93),(R u104 Z2053 104),Z2958,(R Z669 u93 93)⟩,⟨(R u82 Z1010 82),(R (R Z2221 u111 111) u123 123),(R u63 Z3266 63),(R u82 Z1010 82)⟩,⟨(R u27 Z1343 27),Z2363,Z3683,(R u27 Z1343 27)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u29 Z1464 29),(R u63 Z2399 63),Z3765⟩,⟨(R u65 Z449 65),Z1881,(R (R Z2750 u119 119) u125 125),Z3951⟩,⟨(R (R u79 Z772 79) u111 111),Z2096,Z3004,(R (R u79 Z772 79) u111 111)⟩,⟨(R u82 Z1114 82),Z2259,Z3446,(R u82 Z1114 82)⟩⟩,⟨⟨(R u1 Z212 1),(R u34 Z1719 34),(R (R (R Z2513 u17 17) u33 33) u50 50),Z3808⟩,⟨(R u79 Z543 79),(R u104 (R u98 Z1932 98) 104),Z2787,Z4115⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u34 Z2134 34),Z3117,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨Z1227,(R Z2297 u61 61),Z3543,Z1227⟩⟩,⟨⟨Z289,Z1780,Z2647,Z3842⟩,⟨(R u29 Z624 29),(R (R Z2010 u111 111) u119 119),(R u104 Z2897 104),Z4167⟩,⟨(R u18 Z972 18),Z2185,Z3220,(R u18 Z972 18)⟩,⟨(R u18 Z1303 18),Z2333,Z3620,(R u18 Z1303 18)⟩⟩,⟨⟨(R Z378 u40 40),(R u98 Z1828 98),Z2690,Z3882⟩,⟨Z681,(R u104 Z2057 104),(R Z2963 u125 125),Z681⟩,⟨(R u29 (R u23 Z1025 23) 29),Z2227,(R u63 Z3272 63),(R u29 (R u23 Z1025 23) 29)⟩,⟨(R (R (R u27 Z1363 27) u31 31) u59 59),Z2368,Z3697,(R (R (R u27 Z1363 27) u31 31) u59 59)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u27 Z1398 27),Z2375,Z3722⟩,⟨Z406,(R u98 Z1839 98),Z2700,(R (R Z3903 u32 32) u96 96)⟩,⟨Z718,(R u104 Z2062 104),Z2977,Z718⟩,⟨(R (R (R Z1071 u81 81) u87 87) u93 93),Z2235,Z3325,(R (R (R Z1071 u81 81) u87 87) u93 93)⟩⟩,⟨⟨Z172,Z1500,(R Z2459 u40 40),Z3786⟩,⟨Z492,Z1892,Z2757,(R (R Z4067 u32 32) u96 96)⟩,⟨Z795,Z2106,(R Z3016 u114 114),Z795⟩,⟨(R u23 Z1141 23),Z2267,Z3488,(R u23 Z1141 23)⟩⟩,⟨⟨(R u65 Z237 65),(R u98 Z1739 98),Z2594,Z3823⟩,⟨(R Z562 u91 91),(R u104 (R u98 Z1944 98) 104),(R Z2802 u114 114),Z4130⟩,⟨Z917,(R u98 Z2154 98),(R (R Z3122 u123 123) u128 128),Z917⟩,⟨(R u29 Z1242 29),Z2309,Z3579,(R u29 Z1242 29)⟩⟩,⟨⟨(R u23 Z319 23),Z1791,Z2656,Z3858⟩,⟨(R Z640 u15 15),(R u104 Z2043 104),Z2932,(R Z640 u15 15)⟩,⟨(R u82 Z997 82),Z2198,(R (R Z3226 u125 125) u128 128),(R u82 Z997 82)⟩,⟨(R u82 Z1323 82),Z2354,Z3639,(R u82 Z1323 82)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1436,Z2379,Z3739⟩,⟨(R u1 Z424 1),Z1854,(R (R Z2722 u55 55) u61 61),Z3917⟩,⟨Z722,Z2076,(R Z2991 u50 50),Z722⟩,⟨(R u18 Z1087 18),Z2252,Z3333,(R u18 Z1087 18)⟩⟩,⟨⟨(R Z190 u66 66),(R u29 Z1509 29),(R u104 Z2476 104),Z3794⟩,⟨(R Z510 u66 66),(R Z1899 u97 97),Z2768,(R (R Z4073 u32 32) u96 96)⟩,⟨(R u79 Z807 79),(R Z2114 u97 97),Z3085,(R u79 Z807 79)⟩,⟨(R (R (R u23 Z1155 23) u31 31) u55 55),Z2271,Z3495,(R (R (R u23 Z1155 23) u31 31) u55 55)⟩⟩,⟨⟨Z249,Z1752,(R (R Z2619 u55 55) u59 59),Z3832⟩,⟨Z597,(R (R Z1979 u40 40) u55 55),Z2870,Z4139⟩,⟨(R u27 (R u23 Z934 23) 27),(R u98 Z2161 98),Z3195,(R u27 (R u23 Z934 23) 27)⟩,⟨Z1271,(R Z2324 u111 111),Z3591,Z1271⟩⟩,⟨⟨(R u79 Z335 79),(R Z1796 u97 97),(R Z2673 u50 50),Z3868⟩,⟨Z653,(R u104 Z2047 104),(R (R Z2938 u59 59) u61 61),Z653⟩,⟨(R u82 Z1007 82),(R Z2218 u111 111),(R u63 Z3235 63),(R u82 Z1007 82)⟩,⟨(R u82 Z1331 82),Z2359,Z3670,(R u82 Z1331 82)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u29 Z1452 29),(R u63 Z2390 63),Z3760⟩,⟨(R u65 Z443 65),(R Z1875 u33 33),Z2736,Z3936⟩,⟨(R u95 (R u79 Z762 79) 95),Z2091,Z2997,(R u95 (R u79 Z762 79) 95)⟩,⟨(R u82 Z1107 82),Z2256,Z3341,(R u82 Z1107 82)⟩⟩,⟨⟨(R u1 Z206 1),Z1546,Z2499,Z3803⟩,⟨(R u27 Z532 27),(R u34 Z1910 34),Z2781,(R (R Z4077 u32 32) u96 96)⟩,⟨Z816,(R u34 Z2125 34),(R Z3094 u59 59),Z816⟩,⟨(R u23 Z1189 23),Z2281,Z3539,(R u23 Z1189 23)⟩⟩,⟨⟨Z281,Z1766,(R (R Z2642 u119 119) u123 123),Z3839⟩,⟨Z616,(R u104 Z1985 104),(R (R Z2882 u40 40) u55 55),Z4155⟩,⟨Z953,Z2172,(R Z3199 u61 61),Z953⟩,⟨(R u18 Z1293 18),(R (R Z2328 u111 111) u125 125),Z3596,(R u18 Z1293 18)⟩⟩,⟨⟨Z353,(R u34 Z1813 34),Z2681,Z3877⟩,⟨Z671,(R u104 Z2054 104),(R (R Z2959 u123 123) u125 125),Z671⟩,⟨(R u82 Z1011 82),(R (R Z2222 u111 111) u123 123),(R u63 Z3267 63),(R u82 Z1011 82)⟩,⟨(R u27 Z1344 27),Z2364,Z3684,(R u27 Z1344 27)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R (R u29 Z1469 29) u31 31) u61 61),Z2435,Z3771⟩,⟨(R u65 Z450 65),Z1882,(R (R Z2752 u119 119) u125 125),Z3952⟩,⟨Z777,Z2097,Z3007,Z777⟩,⟨(R u82 Z1115 82),Z2261,Z3469,(R u82 Z1115 82)⟩⟩,⟨⟨(R u65 Z221 65),(R u34 Z1720 34),Z2525,Z3809⟩,⟨(R u79 Z545 79),(R u98 Z1936 98),Z2788,Z4122⟩,⟨(R u82 Z906 82),(R u98 Z2145 98),(R (R Z3118 u123 123) u128 128),(R u82 Z906 82)⟩,⟨(R (R Z1229 u87 87) u96 96),(R Z2299 u61 61),Z3572,(R (R Z1229 u87 87) u96 96)⟩⟩,⟨⟨Z293,Z1781,Z2652,Z3847⟩,⟨(R u29 Z626 29),(R u104 Z2039 104),(R u104 Z2901 104),(R u29 Z626 29)⟩,⟨(R u18 Z974 18),(R Z2191 u59 59),Z3222,(R u18 Z974 18)⟩,⟨(R u18 Z1306 18),Z2339,Z3632,(R u18 Z1306 18)⟩⟩,⟨⟨(R u104 Z383 104),(R u98 Z1829 98),Z2691,Z3883⟩,⟨Z687,(R u104 Z2058 104),(R (R Z2964 u123 123) u125 125),Z687⟩,⟨(R u29 Z1032 29),Z2228,Z3317,(R u29 Z1032 29)⟩,⟨(R (R (R u27 Z1364 27) u31 31) u59 59),Z2369,Z3716,(R (R (R u27 Z1364 27) u31 31) u59 59)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u27 Z1403 27),Z2376,Z3733⟩,⟨(R u1 Z417 1),(R u98 Z1840 98),Z2706,Z3908⟩,⟨Z719,Z2064,Z2978,Z719⟩,⟨(R (R (R Z1075 u81 81) u87 87) u93 93),Z2240,Z3327,(R (R (R Z1075 u81 81) u87 87) u93 93)⟩⟩,⟨⟨Z184,(R u29 Z1506 29),(R Z2460 u40 40),Z3787⟩,⟨Z498,Z1893,Z2761,(R (R Z4068 u32 32) u96 96)⟩,⟨(R (R Z798 u15 15) u32 32),Z2109,(R Z3017 u114 114),(R (R Z798 u15 15) u32 32)⟩,⟨(R (R (R u23 Z1151 23) u31 31) u55 55),Z2268,Z3489,(R (R (R u23 Z1151 23) u31 31) u55 55)⟩⟩,⟨⟨(R u65 Z238 65),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2598,Z3826⟩,⟨Z565,(R u98 Z1948 98),(R Z2804 u114 114),Z4131⟩,⟨(R u27 (R u23 Z922 23) 27),(R u98 Z2157 98),(R Z3123 u128 128),(R u27 (R u23 Z922 23) 27)⟩,⟨Z1245,Z2311,Z3582,Z1245⟩⟩,⟨⟨(R Z322 u15 15),Z1792,Z2664,Z3860⟩,⟨(R u79 Z645 79),(R u104 Z2044 104),(R (R Z2933 u59 59) u61 61),(R u79 Z645 79)⟩,⟨(R u82 Z998 82),Z2200,(R (R Z3227 u125 125) u128 128),(R u82 Z998 82)⟩,⟨(R u82 Z1325 82),Z2356,Z3641,(R u82 Z1325 82)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1440,Z2380,Z3745⟩,⟨(R u65 Z437 65),Z1855,(R (R Z2724 u55 55) u61 61),(R (R Z3925 u32 32) u96 96)⟩,⟨Z723,Z2077,Z2992,Z723⟩,⟨(R u18 Z1089 18),Z2253,Z3335,(R u18 Z1089 18)⟩⟩,⟨⟨(R Z191 u66 66),(R u29 Z1510 29),(R u104 Z2479 104),Z3799⟩,⟨Z512,(R Z1900 u97 97),Z2773,(R (R Z4074 u32 32) u96 96)⟩,⟨(R u79 Z808 79),(R Z2115 u97 97),Z3088,(R u79 Z808 79)⟩,⟨Z1182,Z2273,Z3496,Z1182⟩⟩,⟨⟨Z262,Z1763,(R (R Z2620 u55 55) u59 59),Z3833⟩,⟨Z612,(R (R Z1982 u40 40) u55 55),Z2872,Z4140⟩,⟨(R u27 (R u23 Z935 23) 27),(R u98 Z2163 98),Z3196,(R u27 (R u23 Z935 23) 27)⟩,⟨(R (R (R Z1282 u81 81) u91 91) u93 93),(R (R Z2325 u111 111) u125 125),Z3593,(R (R (R Z1282 u81 81) u91 91) u93 93)⟩⟩,⟨⟨(R u79 Z341 79),Z1799,Z2678,Z3873⟩,⟨(R u79 Z657 79),(R u104 Z2051 104),Z2946,(R u79 Z657 79)⟩,⟨(R u82 Z1008 82),(R (R Z2219 u111 111) u123 123),(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),(R u82 Z1008 82)⟩,⟨(R u82 Z1332 82),Z2361,Z3680,(R u82 Z1332 82)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u29 Z1453 29),(R u63 Z2394 63),Z3762⟩,⟨(R u65 Z446 65),(R Z1877 u33 33),(R (R Z2747 u119 119) u125 125),Z3938⟩,⟨(R u95 (R u79 Z764 79) 95),Z2093,Z2998,(R u95 (R u79 Z764 79) 95)⟩,⟨(R u82 Z1109 82),Z2257,Z3384,(R u82 Z1109 82)⟩⟩,⟨⟨(R u1 Z207 1),(R (R Z1547 u93 93) u96 96),(R (R (R Z2511 u17 17) u33 33) u50 50),Z3805⟩,⟨(R u79 Z539 79),(R u34 Z1911 34),Z2782,(R (R Z4078 u32 32) u96 96)⟩,⟨Z818,(R u34 Z2128 34),(R Z3096 u59 59),Z818⟩,⟨(R u23 Z1192 23),Z2283,Z3540,(R u23 Z1192 23)⟩⟩,⟨⟨Z287,Z1777,(R (R Z2645 u119 119) u123 123),Z3840⟩,⟨Z617,(R u104 Z1988 104),(R (R Z2883 u40 40) u55 55),Z4158⟩,⟨(R (R (R Z964 u81 81) u87 87) u91 91),Z2174,(R Z3200 u61 61),(R (R (R Z964 u81 81) u87 87) u91 91)⟩,⟨(R u18 Z1297 18),Z2329,Z3603,(R u18 Z1297 18)⟩⟩,⟨⟨Z361,(R u104 (R u98 Z1826 98) 104),Z2682,Z3880⟩,⟨Z674,(R u104 Z2055 104),(R (R Z2960 u123 123) u125 125),Z674⟩,⟨(R u82 Z1012 82),Z2223,(R u63 Z3269 63),(R u82 Z1012 82)⟩,⟨(R u27 Z1349 27),Z2365,Z3686,(R u27 Z1349 27)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R (R u29 Z1470 29) u31 31) u61 61),Z2448,Z3773⟩,⟨(R u65 Z452 65),Z1886,Z2753,Z3956⟩,⟨Z788,Z2100,Z3010,Z788⟩,⟨(R u82 Z1119 82),Z2262,Z3471,(R u82 Z1119 82)⟩⟩,⟨⟨(R u65 Z227 65),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R (R Z2537 u81 81) u97 97) u114 114),Z3810⟩,⟨Z547,(R u98 Z1937 98),Z2789,Z4124⟩,⟨(R u82 Z907 82),(R u98 Z2148 98),(R (R Z3119 u123 123) u128 128),(R u82 Z907 82)⟩,⟨(R (R Z1230 u87 87) u96 96),(R Z2300 u61 61),Z3574,(R (R Z1230 u87 87) u96 96)⟩⟩,⟨⟨Z300,Z1782,Z2653,Z3848⟩,⟨(R u29 Z628 29),(R u104 Z2040 104),(R u104 Z2904 104),(R u29 Z628 29)⟩,⟨(R u18 Z981 18),(R Z2193 u59 59),Z3223,(R u18 Z981 18)⟩,⟨(R u82 Z1316 82),Z2341,Z3633,(R u82 Z1316 82)⟩⟩,⟨⟨(R u104 Z395 104),(R u104 (R u98 Z1836 98) 104),Z2692,Z3884⟩,⟨Z702,(R u104 Z2059 104),Z2965,Z702⟩,⟨(R u29 (R u23 Z1037 23) 29),Z2229,Z3318,(R u29 (R u23 Z1037 23) 29)⟩,⟨(R (R (R u27 Z1366 27) u31 31) u59 59),Z2370,Z3718,(R (R (R u27 Z1366 27) u31 31) u59 59)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u27 Z1404 27),Z2377,Z3735⟩,⟨(R u1 Z420 1),(R u98 Z1841 98),Z2710,Z3909⟩,⟨Z720,Z2065,(R Z2989 u50 50),Z720⟩,⟨Z1076,Z2242,Z3328,Z1076⟩⟩,⟨⟨Z185,(R u29 Z1507 29),(R u104 Z2472 104),Z3789⟩,⟨(R Z506 u66 66),Z1894,Z2762,(R (R Z4069 u32 32) u96 96)⟩,⟨(R u79 Z804 79),(R Z2111 u97 97),Z3071,(R u79 Z804 79)⟩,⟨(R (R (R u23 Z1153 23) u31 31) u55 55),Z2269,Z3491,(R (R (R u23 Z1153 23) u31 31) u55 55)⟩⟩,⟨⟨(R u65 Z239 65),Z1746,(R (R Z2615 u55 55) u59 59),Z3829⟩,⟨Z571,Z1958,(R Z2805 u114 114),Z4132⟩,⟨(R u23 Z924 23),(R u98 Z2158 98),Z3177,(R u23 Z924 23)⟩,⟨(R u29 (R u27 Z1247 27) 29),Z2320,Z3585,(R u29 (R u27 Z1247 27) 29)⟩⟩,⟨⟨(R u79 Z328 79),(R Z1794 u97 97),Z2665,Z3861⟩,⟨(R u79 Z646 79),(R u104 Z2045 104),(R (R Z2934 u59 59) u61 61),(R u79 Z646 79)⟩,⟨(R u82 Z999 82),Z2211,(R Z3228 u125 125),(R u82 Z999 82)⟩,⟨(R u82 Z1328 82),Z2357,Z3661,(R u82 Z1328 82)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z1441 u91 91) u96 96),(R u63 Z2385 63),Z3756⟩,⟨(R u65 Z440 65),Z1866,(R (R Z2726 u55 55) u61 61),Z3929⟩,⟨(R u95 (R u79 Z753 79) 95),Z2080,Z2994,(R u95 (R u79 Z753 79) 95)⟩,⟨(R u18 Z1094 18),Z2254,Z3337,(R u18 Z1094 18)⟩⟩,⟨⟨(R Z193 u66 66),(R Z1526 u32 32),(R (R Z2484 u111 111) u128 128),Z3800⟩,⟨(R u27 Z522 27),(R Z1901 u97 97),(R Z2778 u50 50),(R (R Z4075 u32 32) u96 96)⟩,⟨(R u79 Z810 79),(R Z2116 u97 97),(R Z3092 u59 59),(R u79 Z810 79)⟩,⟨(R u23 Z1185 23),Z2275,Z3536,(R u23 Z1185 23)⟩⟩,⟨⟨Z275,Z1764,Z2623,Z3835⟩,⟨Z613,(R (R Z1983 u40 40) u55 55),(R (R Z2880 u40 40) u55 55),Z4153⟩,⟨(R u23 Z936 23),Z2166,Z3197,(R u23 Z936 23)⟩,⟨(R (R (R Z1283 u81 81) u91 91) u93 93),(R (R Z2326 u111 111) u125 125),Z3594,(R (R (R Z1283 u81 81) u91 91) u93 93)⟩⟩,⟨⟨(R u79 Z344 79),(R u34 Z1801 34),Z2679,Z3874⟩,⟨(R u79 Z659 79),(R u104 Z2052 104),Z2948,(R u79 Z659 79)⟩,⟨(R u82 Z1009 82),(R Z2220 u123 123),(R u63 Z3265 63),(R u82 Z1009 82)⟩,⟨(R u82 Z1334 82),Z2362,Z3682,(R u82 Z1334 82)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u29 Z1455 29),(R u63 Z2396 63),Z3763⟩,⟨(R u65 Z447 65),Z1880,(R (R Z2748 u119 119) u125 125),(R (R Z3946 u32 32) u96 96)⟩,⟨(R u95 (R u79 Z767 79) 95),Z2094,Z3003,(R u95 (R u79 Z767 79) 95)⟩,⟨(R u82 Z1113 82),Z2258,Z3399,(R u82 Z1113 82)⟩⟩,⟨⟨(R u1 Z211 1),(R (R Z1548 u93 93) u96 96),(R (R (R Z2512 u17 17) u33 33) u50 50),Z3806⟩,⟨Z542,(R u34 Z1922 34),Z2783,Z4104⟩,⟨Z821,(R u34 Z2131 34),Z3111,Z821⟩,⟨Z1224,Z2285,Z3542,Z1224⟩⟩,⟨⟨Z288,Z1778,(R (R Z2646 u119 119) u123 123),Z3841⟩,⟨Z618,Z1997,(R (R Z2884 u40 40) u55 55),Z4163⟩,⟨(R (R (R Z969 u81 81) u87 87) u91 91),Z2179,(R Z3201 u61 61),(R (R (R Z969 u81 81) u87 87) u91 91)⟩,⟨(R u18 Z1299 18),Z2332,Z3613,(R u18 Z1299 18)⟩⟩,⟨⟨(R Z377 u40 40),(R u98 Z1827 98),Z2683,Z3881⟩,⟨Z675,(R u104 Z2056 104),(R (R Z2961 u123 123) u125 125),Z675⟩,⟨Z1023,Z2224,(R u63 Z3270 63),Z1023⟩,⟨(R u27 Z1355 27),Z2367,Z3688,(R u27 Z1355 27)⟩⟩⟩,⟨⟨⟨Z139,(R (R (R u29 Z1471 29) u31 31) u61 61),(R Z2456 u40 40),Z3774⟩,⟨Z455,Z1887,Z2755,Z3959⟩,⟨Z790,Z2102,(R Z3013 u114 114),Z790⟩,⟨(R u82 Z1120 82),Z2265,Z3472,(R u82 Z1120 82)⟩⟩,⟨⟨(R u65 Z232 65),(R u98 Z1735 98),(R (R (R Z2538 u81 81) u97 97) u114 114),Z3813⟩,⟨(R u79 Z551 79),(R u104 (R u98 Z1942 98) 104),Z2793,Z4127⟩,⟨(R u82 Z910 82),(R u98 Z2151 98),(R (R Z3120 u123 123) u128 128),(R u82 Z910 82)⟩,⟨Z1235,(R Z2302 u61 61),Z3575,Z1235⟩⟩,⟨⟨(R u23 Z310 23),Z1789,Z2654,Z3849⟩,⟨(R u29 Z637 29),(R u104 Z2041 104),(R (R Z2907 u119 119) u128 128),(R u29 Z637 29)⟩,⟨(R u18 Z983 18),(R Z2195 u59 59),(R (R Z3224 u125 125) u128 128),(R u18 Z983 18)⟩,⟨(R u82 Z1319 82),Z2343,Z3635,(R u82 Z1319 82)⟩⟩,⟨⟨(R u104 Z399 104),(R u104 (R u98 Z1837 98) 104),(R Z2696 u114 114),Z3885⟩,⟨Z703,(R u104 Z2060 104),Z2966,Z703⟩,⟨(R u29 (R u23 Z1038 23) 29),Z2230,Z3319,(R u29 (R u23 Z1038 23) 29)⟩,⟨(R (R (R u27 Z1367 27) u31 31) u59 59),Z2371,Z3719,(R (R (R u27 Z1367 27) u31 31) u59 59)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
