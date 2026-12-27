import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1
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
private def s2457767 : Store4 := (node (node (node (node (node (node (lf 286727) (lf 16107044899) (lf 286727) (lf 286727)) (lf 129205167038635) (lf 113813011087502) (lf 134706483601589)) (node (node (lf 7674638256168252850316) (lf 15435874371) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 102266796671155) (lf 119311441748167) (lf 3424537)) (node (node (lf 32437673631771) (lf 16241328242) (lf 32437673631771) (lf 32437673631771)) (lf 846779546229620890) (lf 139103053766861) (lf 3359067)) (node (lf 53328528744465) (lf 118211393167559) (lf 1925227) (lf 133050571571216))) (node (node (node (lf 1663117) (lf 16241770610) (lf 1663117) (lf 1663117)) (lf 12684992683) (lf 114912858284177) (lf 8121131097)) (node (node (lf 99516339658901) (lf 138552290541646) (lf 99516339658901) (lf 99516339658901)) (lf 12685090997) (lf 53332287332377) (lf 3260709)) (node (lf 981886983952629915) (lf 68723570810909) (lf 53332555800609) (lf 3342691)) (node (lf 106113677893777) (lf 14564270279) (lf 68727060930637) (lf 128653061865496))) (node (node (node (lf 112711552966797) (lf 12214796342) (lf 112711552966797) (lf 112711552966797)) (lf 96218677297294) (lf 102158438002440724053245970) (lf 16980484317)) (node (node (lf 118209782161559) (lf 131956025983066) (lf 118209782161559) (lf 118209782161559)) (lf 101167352135830) (lf 1794139) (lf 3506491)) (node (lf 8117414155484147122316) (lf 9298023808194401697948) (lf 128658297356515) (lf 3539313)) (node (lf 1482921) (lf 15772262603) (lf 1974385) (lf 126454307012636))) (node (node (node (lf 113811198828687) (lf 113262583201856) (lf 113811198828687) (lf 113811198828687)) (lf 132504104607919) (lf 14832804051) (lf 3260675)) (node (node (lf 119307280507029) (lf 16108003440) (lf 119307280507029) (lf 119307280507029)) (lf 101717107974297) (lf 53332555817037) (lf 3162439)) (node (lf 18144022470673) (lf 12953460897) (lf 127558852821190) (lf 83572547584016)) (node (lf 7046766601) (lf 15906513101) (lf 134706483716307) (lf 15369224222)))) (node (node (node (node (lf 4764852231) (lf 12483674170) (lf 4764852231) (lf 4764852231)) (lf 15772016811) (lf 62127843434569) (lf 991347)) (node (node (lf 5570207763) (lf 983107) (lf 5570207763) (lf 5570207763)) (lf 1482805) (lf 118761685926086) (lf 3391773)) (node (lf 50031738740763) (lf 102816283967642) (lf 139103322218701) (lf 3539291)) (node (lf 88521357631633) (lf 117661570236615) (lf 1630362445917274154) (lf 86871619387416))) (node (node (node (lf 1400987) (lf 105565330604086) (lf 1400987) (lf 1400987)) (lf 15906250925) (lf 123709085556881) (lf 8120901689)) (node (node (lf 116560313417877) (lf 15369683030) (lf 116560313417877) (lf 116560313417877)) (lf 16443220149) (lf 66526963769369) (lf 3309867)) (node (lf 121506840682651) (lf 106115557187741) (lf 1585320401054597152) (lf 3359083)) (node (lf 123705863905425) (lf 15638077641) (lf 139104396091627) (lf 138548666662936))) (node (node (node (lf 43432789811215) (lf 113262180548666) (lf 43432789811215) (lf 43432789811215)) (lf 62125695672337) (lf 133605361377491) (lf 1139544861982818492)) (node (node (lf 117659959230615) (lf 15369764960) (lf 117659959230615) (lf 117659959230615)) (lf 1515577) (lf 1558296054712582170) (lf 3375425)) (node (lf 1288047087694594062) (lf 35738222010417) (lf 827491) (lf 3342711)) (node (lf 127005338443943) (lf 15772377291) (lf 1657386792259289136) (lf 10469965852))) (node (node (node (lf 79724190736521) (lf 15369502784) (lf 79724190736521) (lf 79724190736521)) (lf 106114751733905) (lf 16443449557) (lf 3482023)) (node (node (lf 101715094446217) (lf 16913309820) (lf 101715094446217) (lf 101715094446217)) (lf 106115288703129) (lf 68725718605853) (lf 3359055)) (node (lf 35736342749209) (lf 680003) (lf 1908841) (lf 100065222246416)) (node (lf 15637749927) (lf 15906480269) (lf 134156727894226) (lf 133051511095326)))) (node (node (node (node (lf 92919001391241) (lf 14362722390) (lf 92919001391241) (lf 92919001391241)) (lf 4094009387) (lf 62128917192781) (lf 942183)) (node (node (lf 3422773267) (lf 123159127523406) (lf 3422773267) (lf 3422773267)) (lf 3825639445) (lf 118211594469526) (lf 3408159)) (node (lf 102815008792731) (lf 35738222026781) (lf 139103053652125) (lf 3408225)) (node (lf 106113677910169) (lf 5973286983) (lf 129758144512170) (lf 105563317338136))) (node (node (node (lf 1207006484530167821) (lf 119858981978166) (lf 1207006484530167821) (lf 1207006484530167821)) (lf 97318524510375) (lf 132505178546321) (lf 2072701)) (node (node (lf 30238650343447) (lf 133055269191766) (lf 30238650343447) (lf 30238650343447)) (lf 3825655859) (lf 119311441764505) (lf 3309875)) (node (lf 121506840682637) (lf 139100906021037) (lf 15101304993) (lf 3539307)) (node (lf 8265006124671490523280) (lf 1663051) (lf 139104127639725) (lf 102265050841116))) (node (node (node (lf 11745239183) (lf 15369453626) (lf 11745239183) (lf 11745239183)) (lf 62126769446929) (lf 133055538446547) (lf 1974497)) (node (node (lf 48932092846103) (lf 133055940280416) (lf 48932092846103) (lf 48932092846103)) (lf 35737953542169) (lf 121510733373595) (lf 3506497)) (node (lf 720663361889681550) (lf 1441187618913386528) (lf 1876195) (lf 3219847)) (node (lf 126455515512999) (lf 6241787981) (lf 132507057660081) (lf 100066161770526))) (node (node (node (lf 97316510998665) (lf 133053792796736) (lf 97316510998665) (lf 97316510998665)) (lf 1466419) (lf 9003002018649834406036) (lf 3244301)) (node (node (lf 119309428007049) (lf 15436021862) (lf 119309428007049) (lf 119309428007049)) (lf 1531963) (lf 68725718491165) (lf 3539279)) (node (lf 53330676293663) (lf 1679561) (lf 66528037642313) (lf 113259361976336)) (node (lf 15637881001) (lf 1504246261309063182) (lf 2007157) (lf 12214255651)))) (node (node (node (node (lf 109962438312073) (lf 1876142) (lf 109962438312073) (lf 109962438312073)) (lf 7315267629) (lf 132505178595533) (lf 843831)) (node (node (lf 15944596496403) (lf 128656685744206) (lf 15944596496403) (lf 15944596496403)) (lf 12416622771) (lf 66526963769431) (lf 3522847)) (node (lf 120409073885339) (lf 68723570860061) (lf 9298167940976811278492) (lf 3514795)) (node (lf 123708011454623) (lf 7047159881) (lf 68727060930667) (lf 119856968712216))) (node (node (node (lf 11611119757) (lf 126456051843126) (lf 11611119757) (lf 11611119757)) (lf 96768768688294) (lf 8855446076609906933904) (lf 1711436585126035516)) (node (node (lf 47832447049751) (lf 14630559834) (lf 47832447049751) (lf 47832447049751)) (lf 101717107957911) (lf 123709622493337) (lf 3211577)) (node (lf 6936696433977169445004) (lf 139101174472861) (lf 1013430876934635680) (lf 3408241)) (node (lf 434211) (lf 129206509478091) (lf 9298240007368016167116) (lf 117658213859356))) (node (node (node (lf 113811198713999) (lf 133053390143546) (lf 113811198713999) (lf 113811198713999)) (lf 106114751783081) (lf 6241853525) (lf 3162371)) (node (node (lf 84628054252200188107210772) (lf 15436914790) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 66524816023577) (lf 120960977551514) (lf 3195205)) (node (lf 87971601760398) (lf 12953559217) (lf 1892455) (lf 3473789)) (node (lf 3825606697) (lf 14027432139) (lf 1085497268139327664) (lf 113260301500446))) (node (node (node (lf 114910844690577) (lf 14362001475) (lf 114910844690577) (lf 114910844690577)) (lf 102816619602099) (lf 5973401623) (lf 3277077)) (node (node (lf 7969822186296669536392) (lf 138554169589866) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 1414163272302936090) (lf 139103322218715) (lf 3342675)) (node (lf 35736342732817) (lf 125358554317000) (lf 132506789404841) (lf 15369109520)) (node (lf 1342130966025822242) (lf 114363102478534) (lf 112434528969722038816768052) (lf 14630469667))))) (node (node (node (node (node (lf 1161964990027153414) (lf 16241279011) (lf 1161964990027153414) (lf 1161964990027153414)) (lf 15772000427) (lf 1712209) (lf 1135041812513980628)) (node (node (lf 7674638256168252833928) (lf 15704342595) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 133053122248883) (lf 119311441748119) (lf 3522841)) (node (node (lf 50029859676187) (lf 138554706460786) (lf 50029859676187) (lf 50029859676187)) (lf 103366643826858) (lf 121510733389981) (lf 3391835)) (node (lf 53330676293657) (lf 127007486189767) (lf 59930564976683) (lf 9664659472))) (node (node (node (lf 1269903) (lf 1425528) (lf 1269903) (lf 1269903)) (lf 15906218155) (lf 132506252353743) (lf 8121131065)) (node (node (lf 117108525703317) (lf 119861129461846) (lf 117108525703317) (lf 117108525703317)) (lf 12416622741) (lf 66526426865689) (lf 3309861)) (node (lf 1286173) (lf 95509714816837451367415836) (lf 1585320401323098192) (lf 3211625)) (node (lf 123705863938193) (lf 15638012103) (lf 68727060930605) (lf 131951596797976))) (node (node (node (lf 1171471) (lf 138550679928886) (lf 1171471) (lf 1171471)) (lf 1450033) (lf 120410953392339) (lf 16980484285)) (node (node (lf 118209782210711) (lf 133055537627226) (lf 118209782210711) (lf 118209782210711)) (lf 828762948696850582) (lf 51133398212635) (lf 3522875)) (node (lf 8117414157133615890572) (lf 9298023808194401632412) (lf 133056343867619) (lf 3178869)) (node (lf 1482925) (lf 129207314800843) (lf 1657386792527921232) (lf 128653330300956))) (node (node (node (lf 1187857) (lf 117660629778496) (lf 1187857) (lf 1187857)) (lf 132503030849681) (lf 16443416787) (lf 3293443)) (node (node (lf 101715094462601) (lf 16242221170) (lf 101715094462601) (lf 101715094462601)) (lf 106115288719529) (lf 68725987057755) (lf 3211591)) (node (lf 35736342749213) (lf 869298094524989600) (lf 127558852821158) (lf 85771570872336)) (node (lf 11879653543) (lf 14027432077) (lf 134706483716275) (lf 126454441230366)))) (node (node (node (node (lf 13745036271623) (lf 12886327360) (lf 13745036271623) (lf 13745036271623)) (lf 15772115115) (lf 62128917192783) (lf 991335)) (node (node (lf 1812127763) (lf 16912449603) (lf 1812127763) (lf 1812127763)) (lf 3825639475) (lf 118761685926038) (lf 3490077)) (node (lf 50031738707987) (lf 1548349) (lf 123709890863261) (lf 3244381)) (node (lf 106113677910173) (lf 126457663258823) (lf 1630361895557480490) (lf 11678187544))) (node (node (node (lf 1663131) (lf 12214362166) (lf 1663131) (lf 1663131)) (lf 15906349229) (lf 132505178579089) (lf 66528306077785)) (node (node (lf 1237015) (lf 126458199326806) (lf 1237015) (lf 1237015)) (lf 16443154581) (lf 66526426767385) (lf 3326251)) (node (lf 103914386186389) (lf 103916399665309) (lf 12986944727638820388896) (lf 3391851)) (node (lf 8264866511433774596240) (lf 14027399305) (lf 132507057873101) (lf 86871887822876))) (node (node (node (lf 43432789794823) (lf 117660227125306) (lf 43432789794823) (lf 43432789794823)) (lf 35737416572945) (lf 119861130461395) (lf 2072817)) (node (node (lf 117659959279767) (lf 126458870415456) (lf 117659959279767) (lf 117659959279767)) (lf 35737953558553) (lf 1558295504352788506) (lf 3408193)) (node (lf 1288047087694561294) (lf 35737953509409) (lf 860261) (lf 3424633)) (node (lf 127005875314855) (lf 1053962173398221003) (lf 16175177961) (lf 138548935098396))) (node (node (node (lf 97316511015049) (lf 126456722931776) (lf 97316511015049) (lf 97316511015049)) (lf 132503030800529) (lf 16443482325) (lf 3514795)) (node (node (lf 119307280490633) (lf 128658296356966) (lf 119307280490633) (lf 119307280490633)) (lf 106115288604825) (lf 68725987057749) (lf 3408207)) (node (lf 53328528793625) (lf 811075) (lf 66528037642343) (lf 102264245534736)) (node (lf 12416589993) (lf 8707854109071898132620) (lf 134156727894194) (lf 10604183582)))) (node (node (node (node (lf 110511187435657) (lf 14631157850) (lf 110511187435657) (lf 110511187435657)) (lf 7315234859) (lf 62128917192777) (lf 942167)) (node (node (lf 5570256915) (lf 13825253454) (lf 5570256915) (lf 5570256915)) (lf 7852204085) (lf 1777753) (lf 3440927)) (node (lf 120407194837147) (lf 68723839311931) (lf 9298167940976811344076) (lf 3440993)) (node (lf 123705863954585) (lf 7047028807) (lf 129758144315562) (lf 10201096216))) (node (node (node (lf 10537279629) (lf 123157516910646) (lf 10537279629) (lf 10537279629)) (lf 97318524510351) (lf 8855446076609906966728) (lf 1711436585663037532)) (node (node (lf 30238650327059) (lf 14362280022) (lf 30238650327059) (lf 30238650327059)) (lf 3825655831) (lf 123709622509769) (lf 3326259)) (node (lf 121508719763613) (lf 139100906021021) (lf 15101272273) (lf 3244397)) (node (lf 352291) (lf 50033081294923) (lf 130307900154029) (lf 105563585773596))) (node (node (node (lf 13892722831) (lf 126456320278586) (lf 13892722831) (lf 13892722831)) (lf 106114751783085) (lf 1744981) (lf 1974465)) (node (node (lf 48932092846101) (lf 15033368672) (lf 48932092846101) (lf 48932092846101)) (lf 66524816023605) (lf 120960977617098) (lf 3522881)) (node (lf 720663361889681550) (lf 1441187618644951072) (lf 1908965) (lf 3375485)) (node (lf 126456052383911) (lf 5436448781) (lf 16175145137) (lf 102265185058846))) (node (node (node (lf 114908697043081) (lf 12885884992) (lf 114908697043081) (lf 114908697043081)) (lf 32439150206995) (lf 1761367) (lf 3162383)) (node (node (lf 6789122479188201341064) (lf 138553901154406) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 33539064422427) (lf 105181121517887267174711324) (lf 3162451)) (node (lf 18143888220177) (lf 1745097) (lf 66528037642281) (lf 117657408552976)) (node (lf 1400875) (lf 1504246261309030414) (lf 68727597867123) (lf 12482723875)))) (node (node (node (node (lf 1171597) (lf 15436464230) (lf 1171597) (lf 1171597)) (lf 7315365933) (lf 114912858316945) (lf 712759)) (node (node (lf 29139004497941) (lf 131955220676686) (lf 29139004497941) (lf 29139004497941)) (lf 12685058227) (lf 53332287348761) (lf 3178789)) (node (lf 12550660251) (lf 68723839311925) (lf 9298154428528259072156) (lf 3539297)) (node (lf 88521223381137) (lf 5973286921) (lf 62129722712141) (lf 123155503644696))) (node (node (node (lf 13758603405) (lf 128655075131446) (lf 13758603405) (lf 13758603405)) (lf 792729753094504590) (lf 8855446076609772716176) (lf 16980549869)) (node (node (lf 84023517546404981246148614) (lf 15369715802) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 101717107859607) (lf 123709622395033) (lf 3359035)) (node (lf 8117288054694580748428) (lf 139100905971869) (lf 1859683) (lf 3457393)) (node (lf 434221) (lf 13893214411) (lf 9298240007368016167084) (lf 119857237147676))) (node (node (node (lf 11745353871) (lf 12483231802) (lf 11745353871) (lf 11745353871)) (lf 97318524493969) (lf 5973385237) (lf 3187075)) (node (node (lf 84628054252200188107210760) (lf 15704342629) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 66524279021593) (lf 120410617757850) (lf 3227973)) (node (lf 87421510402190) (lf 12953559201) (lf 128108608643271) (lf 3506557)) (node (lf 3288670217) (lf 14832738507) (lf 1990771) (lf 117658348077086))) (node (node (node (lf 6493974569610265067656) (lf 14630469699) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 133602945179827) (lf 5839151127) (lf 3211543)) (node (node (lf 7969822190145161576584) (lf 133057014022256) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 1414162721943142426) (lf 123709890977949) (lf 3359063)) (node (lf 53328528777233) (lf 1630279) (lf 128108608430249) (lf 126453501706256)) (node (lf 102816082665643) (lf 936862535504150670) (lf 112434676543674628493180980) (lf 1876003))))) (node (node (node (node (node (lf 1006706695) (lf 983075) (lf 1006706695) (lf 1006706695)) (lf 12550791339) (lf 53331750412365) (lf 1103514964915290292)) (node (node (lf 1543675923) (lf 16107044931) (lf 1543675923) (lf 1543675923)) (lf 133053390684339) (lf 119311441649815) (lf 3244315)) (node (node (lf 50031738724379) (lf 16912449656) (lf 50031738724379) (lf 50031738724379)) (lf 103366643826842) (lf 139103053766813) (lf 3473755)) (node (lf 53330676293649) (lf 127008023060679) (lf 1630362445917470794) (lf 138548129792016))) (node (node (node (lf 1400975) (lf 16912859260) (lf 1400975) (lf 1400975)) (lf 12685025453) (lf 123709085573265) (lf 8121032793)) (node (node (lf 117110136348821) (lf 123159664394326) (lf 117110136348821) (lf 117110136348821)) (lf 16443187381) (lf 66526963769417) (lf 3326245)) (node (lf 85837127663781805736280084) (lf 106115557187765) (lf 1585320401323098144) (lf 3309929)) (node (lf 123708011454621) (lf 13490512009) (lf 110016824868412175078228012) (lf 133051108442136))) (node (node (node (lf 17043571204103) (lf 105565599039546) (lf 17043571204103) (lf 17043571204103)) (lf 35737416605713) (lf 133605092925651) (lf 16980353213)) (node (node (lf 100066162573463) (lf 14630715482) (lf 100066162573463) (lf 100066162573463)) (lf 101167352037526) (lf 1558296054712647754) (lf 3326269)) (node (lf 1302559) (lf 9298023808193998979228) (lf 133056612303075) (lf 3342709)) (node (lf 125356406571176) (lf 14698537163) (lf 1657386792527921200) (lf 131951865233436))) (node (node (node (lf 82209907429036952849072136) (lf 119859653066816) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 106114751766673) (lf 14295916693) (lf 3326211)) (node (node (lf 119307280507017) (lf 983141) (lf 119307280507017) (lf 119307280507017)) (lf 106115288719513) (lf 53332555816989) (lf 3342663)) (node (lf 53328528793629) (lf 581699) (lf 127558852591782) (lf 86871082516496)) (node (lf 12416524455) (lf 15906611405) (lf 134706483585203) (lf 128653464518686)))) (node (node (node (node (lf 22541666230281) (lf 1425475) (lf 22541666230281) (lf 22541666230281)) (lf 1053944579064430763) (lf 53331750412305) (lf 991319)) (node (node (lf 3422740499) (lf 117661569302606) (lf 3422740499) (lf 3422740499)) (lf 7852171315) (lf 972895731106496662) (lf 3522845)) (node (lf 10404224882845128286226) (lf 35738222026805) (lf 139103322218653) (lf 3318163)) (node (lf 123705863954589) (lf 126458200129735) (lf 130307900137643) (lf 100065759117336))) (node (node (node (lf 1663147) (lf 113261912113206) (lf 1663147) (lf 1663147)) (lf 15906218125) (lf 132506252353737) (lf 66527500640313)) (node (node (lf 17044108140563) (lf 128657222615126) (lf 17044108140563) (lf 17044108140563)) (lf 9002857885867424759956) (lf 103972048106303450790821912) (lf 3162419)) (node (lf 121508719730843) (lf 139100906021045) (lf 15101305049) (lf 3457387)) (node (lf 8265006124671624773784) (lf 15638143177) (lf 132507057873069) (lf 11678220316))) (node (node (node (lf 1216014781417381894) (lf 119859250413626) (lf 1216014781417381894) (lf 1216014781417381894)) (lf 62126769446953) (lf 133055269994707) (lf 2072801)) (node (node (lf 1253401) (lf 128657893703776) (lf 1253401) (lf 1253401)) (lf 66524816023607) (lf 121510733439179) (lf 3440961)) (node (lf 1288046537603203086) (lf 1441187618913452080) (lf 893029) (lf 3449251)) (node (lf 127005875364007) (lf 1679437) (lf 16175177937) (lf 10603487262))) (node (node (node (lf 114908697059465) (lf 128655746220096) (lf 114908697059465) (lf 114908697059465)) (lf 8855301943827497320616) (lf 14832803989) (lf 3547567)) (node (node (lf 119309428007061) (lf 131956831289446) (lf 119309428007061) (lf 119309428007061)) (lf 864792845495992488) (lf 68725987057741) (lf 3457359)) (node (lf 35736342749201) (lf 696393) (lf 62129454243913) (lf 105562780467216)) (node (lf 11879653513) (lf 1695823) (lf 134156727763122) (lf 138549069316126)))) (node (node (node (node (lf 110512261243017) (lf 15033811040) (lf 110512261243017) (lf 110512261243017)) (lf 4094042157) (lf 62128917192721) (lf 942135)) (node (node (lf 5570453523) (lf 15369617486) (lf 5570453523) (lf 5570453523)) (lf 4094074901) (lf 53332287348821) (lf 3473695)) (node (lf 12550643867) (lf 68723570860085) (lf 8265136760400524181660) (lf 3473761)) (node (lf 106113677910161) (lf 5973352521) (lf 129207784521898) (lf 113259898847256))) (node (node (node (lf 11611021453) (lf 12214640694) (lf 11611021453) (lf 11611021453)) (lf 97318524477583) (lf 8855378520966094717072) (lf 1711436585663037500)) (node (node (lf 47830836371475) (lf 138552827412566) (lf 47830836371475) (lf 47830836371475)) (lf 3691405335) (lf 123709622509721) (lf 3391797)) (node (lf 121506572181645) (lf 106115557138589) (lf 15101272225) (lf 3285391)) (node (lf 417827) (lf 58829979639883) (lf 139104396091597) (lf 10469531676))) (node (node (node (lf 96217938927759) (lf 128655343566906) (lf 96217938927759) (lf 96217938927759)) (lf 97318524526737) (lf 5973385299) (lf 1843393)) (node (node (lf 84626873552489231146975240) (lf 138553498501216) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 35737953443865) (lf 990912328639266970) (lf 3547567)) (node (lf 87971601793174) (lf 11806208974138999439392) (lf 1941733) (lf 3391869)) (node (lf 126456052433063) (lf 7315628109) (lf 132506789224625) (lf 105563719991326))) (node (node (node (lf 114910844559501) (lf 138551351017536) (lf 114910844559501) (lf 114910844559501)) (lf 63225878470707) (lf 5973401683) (lf 3457297)) (node (node (lf 7969714099905612644488) (lf 131957099724906) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 1414163272303001642) (lf 123709890978005) (lf 3277139)) (node (lf 35736342732825) (lf 1745101) (lf 108807751456828358694338600) (lf 119856431841296)) (node (lf 58827831877675) (lf 1504245711217672206) (lf 68727597867093) (lf 13825064995)))) (node (node (node (node (lf 1269901) (lf 15704899690) (lf 1269901) (lf 1269901)) (lf 7315234829) (lf 123709085573321) (lf 13798705061769037660214)) (node (node (lf 46731190542357) (lf 133054732320846) (lf 46731190542357) (lf 46731190542357)) (lf 12148170901) (lf 66526426882073) (lf 3195173)) (node (lf 14698143899) (lf 68723839311917) (lf 1843297) (lf 3195235)) (node (lf 106113677893785) (lf 99135754527527676485877768) (lf 62129722712109) (lf 15369175064))) (node (node (node (lf 95118293082253) (lf 131953610063926) (lf 95118293082253) (lf 95118293082253)) (lf 96768768688270) (lf 1728595) (lf 16980549853)) (node (node (lf 100615985504407) (lf 126458467762266) (lf 100615985504407) (lf 100615985504407)) (lf 100617327796375) (lf 1008925627905638600) (lf 3391803)) (node (lf 8117414157133615939732) (lf 139100905906333) (lf 106994141352965631956762658) (lf 3482023)) (node (lf 10773348927599370633250) (lf 129207314784459) (lf 8855504637150434525356) (lf 123155772080156))) (node (node (node (lf 13892837519) (lf 138550948364346) (lf 13892837519) (lf 13892837519)) (lf 132503030849705) (lf 7852433429) (lf 3195139)) (node (node (lf 84122774184073) (lf 15705350250) (lf 84122774184073) (lf 84122774184073)) (lf 94300641405253634983526424) (lf 1810525) (lf 3293509)) (node (lf 1318945) (lf 12953526449) (lf 128108608413863) (lf 3539325)) (node (lf 7046832169) (lf 15906480331) (lf 64329148424243) (lf 119857371365406))) (node (node (node (lf 7674566190327676371080) (lf 15033172035) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 133603213615283) (lf 5839052823) (lf 3277079)) (node (node (lf 7969822190145161560200) (lf 16107110512) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 103916399648923) (lf 139103053766869) (lf 3539287)) (node (lf 53330676293661) (lf 56629748359175) (lf 8855486620552901755048) (lf 128652524994576)) (node (lf 11745468587) (lf 114363102478478) (lf 139104664576213) (lf 15435874339))))) (node (node (node (node (node (lf 1543626759) (lf 12215238710) (lf 1543626759) (lf 1543626759)) (lf 129205167055019) (lf 53331750412361) (lf 1135041811574325428)) (node (node (lf 1812111379) (lf 16241279043) (lf 1812111379) (lf 1812111379)) (lf 133053390700723) (lf 118211661586583) (lf 3375389)) (node (lf 32437673615379) (lf 103366643761306) (lf 123709890928797) (lf 3490139)) (node (lf 88521357631641) (lf 127008023109831) (lf 1630362445917470762) (lf 85772107743256))) (node (node (node (lf 1663119) (lf 102266795671606) (lf 1663119) (lf 1663119)) (lf 11879686285) (lf 132505178595473) (lf 8121032761)) (node (node (lf 116560313385109) (lf 14362124374) (lf 116560313385109) (lf 116560313385109)) (lf 12685058197) (lf 53332287234073) (lf 3244331)) (node (lf 85837127663781805736280076) (lf 106115557187757) (lf 1585320401323032608) (lf 3342697)) (node (lf 106113677861009) (lf 14564335817) (lf 110016824881924623227781164) (lf 10201530392))) (node (node (node (lf 43431850270727) (lf 12482797626) (lf 43431850270727) (lf 43431850270727)) (lf 62126769446957) (lf 133605361361107) (lf 139104664395965)) (node (node (lf 117658348617879) (lf 138553095848026) (lf 117658348617879) (lf 117658348617879)) (lf 100617260679318) (lf 1558296054712647706) (lf 3350935)) (node (lf 1288047087694594070) (lf 1581121) (lf 1876069) (lf 3252619)) (node (lf 100617059377319) (lf 15772278987) (lf 1657386792527724592) (lf 133051376877596))) (node (node (node (lf 82209907429036952849055752) (lf 123158187999296) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 132503030833297) (lf 14832836821) (lf 3350935)) (node (node (lf 119309428007063) (lf 1876088) (lf 119309428007063) (lf 119309428007063)) (lf 101717107875993) (lf 68725718605909) (lf 3424585)) (node (lf 18144022437905) (lf 614467) (lf 127008761233574) (lf 11678122000)) (node (lf 11342766217) (lf 14832738445) (lf 133605898215603) (lf 131951999451166)))) (node (node (node (node (lf 40133852274697) (lf 13825851470) (lf 40133852274697) (lf 40133852274697)) (lf 3288703019) (lf 62127843434513) (lf 991287)) (node (node (lf 5570224147) (lf 119860592590926) (lf 5570224147) (lf 5570224147)) (lf 4094107701) (lf 118761685827734) (lf 3359007)) (node (lf 10671595675) (lf 35738222026797) (lf 139103053717661) (lf 3375457)) (node (lf 88521357598865) (lf 1646665) (lf 129758144512202) (lf 102264782405656))) (node (node (node (lf 909820593553129612) (lf 117659958689846) (lf 909820593553129612) (lf 909820593553129612)) (lf 8707709976289488486540) (lf 123709085524113) (lf 13872496542763149099064)) (node (node (lf 17044108140551) (lf 131955757547606) (lf 17044108140551) (lf 17044108140551)) (lf 1499191) (lf 123709622509781) (lf 3277107)) (node (lf 103914654638221) (lf 103916399599773) (lf 15101305041) (lf 3506539)) (node (lf 8265006124671624741008) (lf 14564270217) (lf 139104127639757) (lf 100066027552796))) (node (node (node (lf 10671497359) (lf 123157785346106) (lf 10671497359) (lf 10671497359)) (lf 62125695639569) (lf 133055538430163) (lf 2072769)) (node (node (lf 31337759301653) (lf 131956428636256) (lf 31337759301653) (lf 31337759301653)) (lf 66524279136281) (lf 121510733439131) (lf 3473729)) (node (lf 88521357615255) (lf 1441187618913452064) (lf 958565) (lf 3187075)) (node (lf 100067236446375) (lf 6241755211) (lf 16175177905) (lf 11678236702))) (node (node (node (lf 114910844559503) (lf 131954281152576) (lf 114910844559503) (lf 114910844559503)) (lf 8855301943827363070096) (lf 16443416725) (lf 3383707)) (node (node (lf 119309428072601) (lf 133056342933606) (lf 119309428072601) (lf 119309428072601)) (lf 864792845361676440) (lf 68725987057693) (lf 3490127)) (node (lf 53328528793617) (lf 11953940565911115726914) (lf 62129454243881) (lf 9664225296)) (node (lf 15637815465) (lf 1504246261309063238) (lf 133605831098546) (lf 1425443)))) (node (node (node (node (lf 109962438246537) (lf 1425509) (lf 109962438246537) (lf 109962438246537)) (lf 3288702989) (lf 123709085573325) (lf 843863)) (node (node (lf 1220629) (lf 126457662455886) (lf 1220629) (lf 1220629)) (lf 93091568025198314593337364) (lf 53332287348809) (lf 3490079)) (node (lf 14698127515) (lf 68723570860077) (lf 9298167940976811344028) (lf 3490145)) (node (lf 123705863954577) (lf 5436416009) (lf 1941613) (lf 117657945423896))) (node (node (node (lf 13758505101) (lf 15369420854) (lf 13758505101) (lf 13758505101)) (lf 792729753094504590) (lf 8855446076609906966672) (lf 1711436585662906428)) (node (node (lf 30238650327047) (lf 123159932829786) (lf 30238650327047) (lf 30238650327047)) (lf 101717107957927) (lf 119311441666201) (lf 3473717)) (node (lf 121508719730837) (lf 106115557073053) (lf 15101206689) (lf 3375473)) (node (lf 811043) (lf 120410416455883) (lf 139104396091565) (lf 113260167282716))) (node (node (node (lf 113810124972175) (lf 131953878499386) (lf 113810124972175) (lf 113810124972175)) (lf 132503030849709) (lf 7852433491) (lf 138554573062336)) (node (node (lf 84628054144109948558278664) (lf 15435874405) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 66524816023593) (lf 120960977617050) (lf 3178821)) (node (lf 87971601793166) (lf 12953559225) (lf 2007269) (lf 3416479)) (node (lf 1384489) (lf 7315496973) (lf 16174948529) (lf 10603749406))) (node (node (node (lf 114910844559497) (lf 13825065027) (lf 114910844559497) (lf 114910844559497)) (lf 92487031301390908245950482) (lf 5973401671) (lf 3490065)) (node (node (lf 7969822190145161576596) (lf 15704457322) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 1414163272303001626) (lf 123709890977997) (lf 3293523)) (node (lf 53328528777241) (lf 1876173) (lf 132506789404873) (lf 123154966773776)) (node (lf 1342104577746755618) (lf 114912858300615) (lf 68727597867061) (lf 14362001443)))) (node (node (node (node (lf 1400973) (lf 16107552880) (lf 1400973) (lf 1400973)) (lf 11879686315) (lf 132505178595529) (lf 8121131113)) (node (node (lf 10182981059645284720658) (lf 13825409102) (lf 10182981059645284720658) (lf 10182981059645284720658)) (lf 16443154611) (lf 66526963769429) (lf 3227941)) (node (lf 14698373275) (lf 68723839311901) (lf 53332555800657) (lf 3309923)) (node (lf 123705863938201) (lf 14027399367) (lf 68726792478765) (lf 126454038577176))) (node (node (node (lf 112710479126669) (lf 133053121708086) (lf 112710479126669) (lf 112710479126669)) (lf 96768768655502) (lf 63228026200147) (lf 16980549821)) (node (node (lf 118208171548823) (lf 128657491050586) (lf 118208171548823) (lf 118208171548823)) (lf 101167352135846) (lf 1008925627771322520) (lf 3473723)) (node (lf 8117414157133615939724) (lf 9298023808194401697964) (lf 133606435250403) (lf 3506545)) (node (lf 1417385) (lf 14698520779) (lf 9298240007367613317292) (lf 15369207836))) (node (node (node (lf 13892968591) (lf 12885450816) (lf 13892968591) (lf 13892968591)) (lf 106114751783057) (lf 14564368595) (lf 3227907)) (node (node (lf 101715094462613) (lf 16107044965) (lf 101715094462613) (lf 101715094462613)) (lf 106115288719541) (lf 53332555817045) (lf 3342661)) (node (lf 18144022470681) (lf 12953526433) (lf 127008828350631) (lf 3383707)) (node (lf 7046897705) (lf 14832771277) (lf 7718330451) (lf 123155906297886))) (node (node (node (lf 7674638247921714299016) (lf 1876035) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 133603213631667) (lf 12617969311018801217558) (lf 3375385)) (node (node (lf 1269787) (lf 138554572243056) (lf 1269787) (lf 1269787)) (lf 103916399583387) (lf 121510733455517) (lf 3211609)) (node (lf 35736342700049) (lf 98531217821732469624815622) (lf 1080992018976014504) (lf 131951059927056)) (node (lf 129204361732267) (lf 114363102445710) (lf 139104664576181) (lf 15704342563))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1692483c4490911 0x94440549098a9a 0x102c1f7490b8ece 0x23f4469889f121b) (w 0xb042f2848a921f 0x244e30588ec9223 0xe9c1bc491591fa 0x10041cf83fc922f)) (q (w 0x246e30b88b29233 0x210248ec90b0b91 0x182c40d491f8c32 0x1a3e3af868e9243) (w 0x24960a389238d92 0x1b22493c4a90f3d 0x248c1a849298ebe 0x1e8a496c1471257))) (q (q (w 0x24be47e88cf0952 0x5c4498c109028d 0x24ce46287eb10b6 0x234a49ac60b0f3d) (w 0x1b4a49bc8cb0c16 0x24e61a986d38cda 0x249e47889271195 0x1a5c1a9866b0da1)) (q (w 0x1d2e3a6874a9277 0x158249ec109109d 0x12dc1bc493f8a7e 0x250e347870e9283) (w 0x23f248fc60b123d 0x183c41c49458c16 0x1aea48fc91f11e2 0x10543bd49478ebe)))) (q (q (q (w 0x1c34351494991da 0xdbc4a5c1bd0dba 0x206c3058822929b 0x25460f282c0929f) (w 0xb024a9c60b1195 0x7a42bf49558592 0x2566307883a92af 0x245a4adc44909a5)) (q (w 0x257e1ff895d87b2 0xde24b0c75f0e6d 0xde24b1c41b0842 0x24641c649658776) (w 0x19b434c49678802 0x1b6c3a387328d33 0x19da2d2c36f0b4a 0xc1a33bc73f0e32))) (q (q (w 0x9fc181496983e6 0x1f3c10387d292d7 0x214c305885a92db 0x25c630688fc92df) (w 0xb024b9c60d11a5 0x183443949758156 0x25e6305886a92ef 0x25ee305860d1155)) (q (w 0x246e4bd891b11e1 0x5c44bec1090291 0x2606306881092ff 0x186c42049839046) (w 0x183c41749858c1a 0x10024c3c9851166 0x7c415f495f92be 0x24724c4c1cb0aca))))) (q (q (q (q (w 0x5b43bb491d8ad6 0x18b42e4498b82e2 0x1c3c39b83530a52 0x65c0ac462d8d92) (w 0x230c29f88bc931b 0x1ab24c7c6090c16 0x9dc34d86ad8e9e 0x30c0ad4991837a)) (q (w 0x122c23485e89327 0xc4c1a64995888a 0x26661528606932f 0x266e2fb83150c69) (w 0x26761cf83a7091d 0x267e11e80270b25 0x26860ff82570b5a 0x1b224d1c2990501))) (q (q (w 0x117c4ae49a5928e 0x269e0e6856292bb 0x26a61a889230295 0x1c424d5c2e90389) (w 0x5624d6c7550eae 0x2fc0aa49af817e 0x26ce3e788111363 0x55405e80bf105d)) (q (w 0x26de0308156936b 0x20924dcc05b100d 0x1c6438b49bb80b6 0x149c4dfc6d1137b) (w 0x1bb639e86ec9383 0x149a377c7190ddd 0x1d5c36549c39286 0x1d7c38049c58eaa)))) (q (q (q (w 0x1b024e4c70f138f 0x1d5c35e49cb8cd6 0x1c1a4e6c6910d7b 0x271c3a949cb9396) (w 0x27464e08350939f 0x6f433c87350d41 0xe1c1fc409f813e 0x26ae17589aa8cf3)) (q (w 0x25024e9c3b709b1 0x105c1bc49418962 0x275e13882f693ab 0x241237dc75f0df5) (w 0x20b24ecc8b50c1a 0x8f24edc89f0c1e 0x186c42149dd83fa 0x27860e682c693bf))) (q (q (w 0x21024f1c50106f1 0x2796419882f0932 0x1d524f3c6fb0e1d 0x19ac34b49e98eae) (w 0x1ae43a8869c8cd7 0x25cc4524697837a 0x27ae326884292e7 0x7124f6c0610479)) (q (w 0x1b5c1b748a99152 0x27c647481c493df 0x27ce425860d10b5 0x27d63ed860d0fd5) (w 0x1faa4fbc4b5130d 0x1a924fcc7d10c1e 0x252a333c1bd0cce 0x902352c36f0522)))))) (q (q (q (q (q (w 0x8c120494b80be 0xc1c18182b713f7 0xf1426c49fd83f6 0x280602d815693ff) (w 0xc0a501c5570bd5 0x281e1828a058052 0xd42504c0250611 0x16c4074a0b937e)) (q (w 0x81c11c4a0d80ba 0x46c02d815a941f 0x284e10385929423 0x2856439860910e1) (w 0x285e414860f10e5 0x2866419860f11a5 0x8fa50dc53f0b21 0x1d7c3744a1d839a))) (q (q (w 0xfcc510c70f143f 0x28963ab87029447 0x1a52513c53f0bdd 0x28ae1f98a298dda) (w 0xa9c23681370151 0xffc01383f8945b 0x28c61e284d2945f 0x902519c1cd0ac9)) (q (w 0x28de0168a35839a 0x17c1ff83fd071a 0xc4c18887ca9473 0x214c18887c09477) (w 0x1f1c1888858947b 0x1eb418f8824947f 0x290e49d814a9483 0x1a5e472869705b9)))) (q (q (q (w 0x4ea054c29d0151 0x155c2f44a458a06 0x81411e4a478aa2 0x1f02525c05f1493) (w 0x293642987e30202 0x10041d383d90875 0x19a439d4a4f87fe 0x204424c882294a3)) (q (w 0x235427488b694a7 0xf842df4a558f7a 0xdd421d4a578aaa 0x1d7c3944a5986e6) (w 0x2fc0c3815494b7 0x1ca6494872894bb 0x297e0df81c305d9 0x1d4a530c9c5069d))) (q (q (w 0xa841824a6394b6 0x269417b4a658532 0x1962534c34f14cf 0xc34d8a6b8e9e) (w 0x19640014a6d837a 0x27a439c46598cb6 0xb2c16687a68cb7 0x26964d282f894df)) (q (w 0x29c640382cd1015 0x1b0a539c41f06f1 0x15442a1466d8cda 0x1b0e4a387528a87) (w 0x29d6014802b0b29 0x29de01280270b29 0x1b3a374c9610dd1 0xd4c334c73b0cd2))))) (q (q (q (q (w 0x13f44f1473b8b8e 0x1cb24f1c4d312c3 0x89411e4a798e7a 0x78c11e4a7b8442) (w 0x29fe014824094fb 0x1caa540c23d100d 0x17442de472b8eae 0x1b5c3a786f28b7b)) (q (w 0x2a0e2cc86388de7 0xde2542c2cf10e5 0x12442458381095e 0x122c1d0838a950f) (w 0xe042474a898922 0x112426d4a8b8966 0x2a3e2cc85c6951b 0x10024a8c95103a1))) (q (q (w 0x8c1fe4a91870e 0x2a5627b83789527 0x55a54bc3190f65 0xde254cc23d0052) (w 0x26742458a9b88ce 0x1841fe4a9d87be 0x2a861c083f8953f 0x135a551c3a10915)) (q (w 0x70c1374aa587b6 0x25764ae848e954f 0x2aa625784b306f1 0xde2555c1bf05dd) (w 0x13d454a4aad88c2 0x2ac62988156955f 0x2752559c2090481 0x7940e849d5883a)))) (q (q (q (w 0x25464a882c6956b 0x19be33787530c71 0xdbc0018a6b0dad 0x264007800b0daf) (w 0x5cc06c80db013a 0x191c1548606813b 0xe419b81388c8f 0x2ade027815694d7)) (q (w 0xc2255cc27f058d 0x65c0ab4abb84fe 0x15442a04abd809e 0x2afe1d083888a83) (w 0x1462505ca0b0a49 0x14a228bc51706ea 0xac2004519882a 0x2b0e38c873e9583))) (q (q (w 0x17a2562c4490915 0x111c26b8ac788d6 0x2a8e55184909593 0x2532565c25f0479) (w 0xb5c22e83d7043a 0x49c31b863905a6 0x1a1c3a9834f024a 0x250c292421d8d92)) (q (w 0x1374343c14707af 0x112454684d301fe 0x2a9655284da959b 0x1a42567c27f0bdd) (w 0x27340a44ad18eae 0x2b4e189816d05ee 0x3600682db01b5 0x134a16dc9cd05f1))))))) (q (q (q (q (q (q (w 0x2b5e26b8ad58056 0x181256cc31f069d 0x1c022f2c29f0bca 0x19be26286058cde) (w 0x2b6e243848508e1 0x102c1f88a210a45 0x2b7e2cc858495bb 0x1c0a570c3a50031)) (q (w 0x1324498870395a2 0x12e41bc4ad18212 0x40c26444b98976 0xb418344bb876a) (w 0x1c12571c11909b6 0x162c262872d0e7a 0xa7c15483028e5b 0x2b9e4a1852895cb))) (q (q (w 0x1242068ae98292 0x2bb6080814695d7 0x1322577c3870921 0x29f41204af189c6) (w 0x1954326834494fb 0x2a4e0158a9295e7 0x131c57ac9c90a49 0x2be613f880895ef)) (q (w 0x56257dc05707fd 0x2b0c38b4afd831e 0x2bfe12685c49587 0x2bfa580c27f0bd5) (w 0x16b42bf4aff8ae6 0xfba581c601038a 0x51a582c5291442 0x102c2e14ae795ce)))) (q (q (q (w 0x1f3c08787ac960f 0x2c2e0b581771613 0x2aea586c033005d 0x15e42b14b0f8416) (w 0x101c2944b118396 0x2c5638885249627 0xdba58bc2e70589 0x3043c546df8dbe)) (q (w 0x2c6e02e815a9633 0x149a58ec9c50c71 0x2c7e1fe870f0806 0x322590c64d1049) (w 0x250c0a340c98326 0x1c6c3698ad89647 0x2c9e0ae8156964b 0x1492594c1a90a71))) (q (q (w 0xc6417b4b25964a 0x170c56185229657 0x2cbe37485c2965b 0x16fc0e28b110501) (w 0x2c4629f82230416 0x72c598c60f100d 0x16b40e285790ac6 0x1d5c375890d103e)) (q (w 0x206427186330eaa 0xaf40e74b338b2e 0x2c0e29f8b030ac6 0x2c0c0df86510b7d) (w 0x16541d88b33102a 0xdec1c3880f1622 0x20641ba84890916 0x17bc23486010be2))))) (q (q (q (q (w 0x17a42fe88251046 0x204c4c1894f0a7e 0x2c0c56a8ac89607 0x253c29f85e908d6) (w 0x2c0e1c5848895ab 0x1d9a588c10915cd 0x2cce291841500a6 0x74615f81c103a1)) (q (w 0x72c59ac20b0501 0xa7c3034b378ac6 0x14fc59cc5e90bde 0xde42d7894f1677) (w 0x149a56ac81915aa 0x5c43e74b3d9392 0x2d060d4878a967f 0x13625a1c1eb0589))) (q (q (w 0xf945a2c5950052 0x2d1e223837907ba 0x158a5a4c02502b1 0x1b6c1b74b4b8396) (w 0x2d3630f86328db7 0x148c38b87190eb6 0x19e4407840b165a 0x138c26088230896)) (q (w 0x57407b4717904a 0x158438884870a4e 0x7043aa857f0eae 0x266430382ab0c66) (w 0x196c31942ab8be2 0x1d5631286210b86 0x7142b1827b039d 0x14fc59b4b4f8afe)))) (q (q (q (w 0xb1459a4b378382 0x2cdc0f48567090e 0x2d3c0e086571356 0x203c20582ab0bd6) (w 0x294c25486790f16 0x209427187170926 0x16bc1f085b30b2a 0x165c40c837907ba)) (q (w 0x207c4a7853f15aa 0xe22155c51d1046 0x15fc2ca8561078e 0x148a2d9c1bf0446) (w 0xe242b047178e1e 0x2cde2228982966b 0x159a155cad50556 0x170a4abc56112ae))) (q (q (w 0x11244c14b4f8ad2 0xaae56a82ab1026 0xd3c5a8c6230c69 0x1aec3af86c90ea6) (w 0x1f3c189810905f2 0x574404815b1016 0x9410580290caa 0x1654412853903e6)) (q (w 0xf742d783e507c2 0x1114240848706f2 0x14fc56a85971032 0x1d7e15483048d77) (w 0x1aec260844b15a9 0x14fc4ab82ab102a 0x2d4e4a788231032 0xdd42d9864d0b7d)))))) (q (q (q (q (q (w 0xaac40a86bb16a6 0x208c40c853f12ae 0x2d1c40942ab929e 0x14fc56a88190556) (w 0x941fe42ab929e 0x14fc1e385950b67 0xe240e785668d77 0x2cd42bc81c504f6)) (q (w 0x173435d4b358a7e 0x111423185eb166a 0xaac2d685ab06f2 0x253c29f8ad51032) (w 0x7cc1d885928557 0x15f60f4857c8d77 0x132256ac1a30ecd 0x30425f4b358212))) (q (q (w 0xdba5a3c4890922 0x14ec2f446dd8dba 0x2d56327880a96a7 0x2d5e16c8175069d) (w 0x5c40be8b091365 0x2092584c47302ba 0x28842934b598c96 0x1245aec3f116b7)) (q (w 0x1bce379836e96bf 0x1c1a511ca230a51 0x47c26d47078e32 0x2d8e0ae852696c3) (w 0x1eb2380c9290e01 0x28c238492995b2 0x2d962578b0288e3 0x16445b3c02d0b1d)))) (q (q (q (w 0x29c416c8b1896d3 0x100c2e44a719016 0x2db61c3848896d7 0x14fc5b34b6f9306) (w 0xaac4a78b679436 0x2dce024814896e3 0x5225bac37b07e5 0x180a515c0491456)) (q (w 0x155c4cc46038aae 0x181e2ab86069333 0x16fa2bfc5530afd 0x15542dc45bf8aaa) (w 0x16ee2aa85ba8b73 0x191a2f2c5570bc9 0x6cc0fc464788d6 0x17ee2a785fa83f3))) (q (q (w 0x15d21bfc36506fd 0x153c2fc45758a96 0x9de0da82768bf3 0x11022d3c54d0b4d) (w 0x6cc0fb444186d2 0x14f60db853c83ef 0x2aca2dec5550b79 0x6d44c84b7780b6)) (q (w 0x1a5e4028696836b 0xa331c6630005 0x197400146658cca 0x197e32f80028cbb) (w 0x6f2001c6610005 0x1a740de46618d36 0x1a7634f81bc8d37 0x6f234fc6a10379))))) (q (q (q (q (w 0x1ad414b41bd8d46 0xa5e35b82968d43 0xe721b7c6d906dd 0x1d2430e439d8dce) (w 0x1a263ab86888c3b 0x1a02350c7570d41 0x1d341ce46818e9a 0x19d639e8674873b)) (q (w 0x1a0a345c7190d15 0x1b5434646838daa 0x1a8e3a786e08d1b 0x1c72339c74f0ce5) (w 0x1d4432e46b58ea2 0x1a6e3a8869a8cbb 0x197a1b7c75106dd 0x1d1c34e465f8e8e))) (q (q (w 0x1ade3a386da8d3b 0x1a7a001c7350005 0x1c3437b469f8e6a 0x198e38686628dab) (w 0x1aaa36cc70d0db9 0x1b1c35946ab8d8e 0x1b1636386c48d67 0x14f2332c6c70cc9)) (q (w 0x151229ec54906d6 0x118c2f245458aa2 0x17962ab86468a93 0x2baa2dec3e10b79) (w 0x2894375464782de 0x1b6e0828b2a8d8f 0x18d236ec2b91345 0xd3a370c2f70d86)))) (q (q (q (w 0xb641a946e78622 0x1c3617985888def 0x1ac238cc6690b8d 0x2b1a38ec2770cc6) (w 0x118c2f7473588c2 0x28a40a444638bd6 0x18e45318ade8e7b 0x204c520853b076a)) (q (w 0x137427a85070e6a 0x24a23a3c8250b32 0x14e43b381690346 0x100c20787cf0f16) (w 0x201c1f780c30182 0x1cbc30786d30dde 0x194440f8adf0e62 0x202c40e864d104a))) (q (q (w 0x1bbe411865514e2 0x1f3c08483130dc1 0x201c56780c31012 0x17a413885f10c1e) (w 0xdec377853b08c6 0xed44c184890916 0x16644118ad71026 0x207c4078747104a)) (q (w 0x193432a880b0ca2 0x2dc440e881906f2 0x1bbe25789828dc3 0x20641bc8b370dc2) (w 0x1bbe3778b6e8dc3 0x1d1e4858a4106a1 0x253c3708b370ddd 0x1322370c81906f2)))))))) (q (q (q (q (q (q (q (w 0x13a40828639139e 0x15c44a646ef8632 0xb641a747498ae6 0x1d3e27484ba8e9b) (w 0x255a3a8c43d16a5 0xfbc2c2837b0a76 0x171c39b8a1f14b6 0x1d5e20184291216)) (q (w 0x2ce452d853b0b09 0x19bc31c843d0ea6 0x206426e850b1482 0x12ea494c63106ea) (w 0x1eb452084e90c0a 0x103c39d46058c62 0x1e2c3b3890b05b2 0x574405819f0346))) (q (q (w 0x1b4c48583508e77 0x18e43e7875d032e 0x1eb4520860509d2 0x24a429c815d0e76) (w 0x207c41185990eae 0xed432a86511016 0x2074370894f1032 0x28ba302c63116e2)) (q (w 0x105c4c1873b870e 0x1b844a78605101e 0x4fc15380a68c0b 0xd42494c13b0eaf) (w 0x196c31a47198e32 0xb640ba8ad88cb7 0x1b4c4c184b50f16 0x13a418f86390eba)))) (q (q (q (w 0x264641186551016 0xec41da8679101d 0x201c2f88b00958f 0x2b7c30786350a76) (w 0x1b243658a5b13d2 0x281a575c599069e 0x2cde1858b2b84fe 0x1c72575c81d15d6)) (q (w 0xbdc4cd8007015a 0x251c4f481470292 0xd3c36486cb0d1e 0x2bac40481090626) (w 0x20340b4860f100e 0x207c2cc85db0fde 0x2074563882305b2 0xdd401d89288e3b))) (q (q (w 0x43c25a852d0a6a 0xc2c07f813e8a6b 0x14d438e87ce9253 0x1eb44c184b50f16) (w 0x1954299880b1322 0x166430286e1129e 0x14d65b8881d103e 0x9c4302c43d0bd9)) (q (w 0x14d632885348e3b 0x103c39ec73d07e1 0x14d4590494f8092 0x255613889548a6b) (w 0x20224c8c72b0b09 0xd3c3d683130232 0x44c3e74aeb95b2 0x2bac0ba81690f5a))))) (q (q (q (q (w 0x3042454aeb85b2 0x201c575878b096a 0x1614398860f0da6 0x134c59c83b10a76) (w 0x16644c18449154a 0x19444058825103e 0x206441186550c9a 0x13dc1ba8b71103a)) (q (w 0x14d637085351026 0x1b8629a86091041 0x208a575c6d3069d 0x182441146e18dc2) (w 0x1baa5a9c8211643 0xed433749919322 0x1c0c2634b6f8b32 0x2dee37683f496f3))) (q (q (w 0x2df63ae86d306a9 0x16545bfc2230b7d 0x2e0e055848e9703 0x2b5a4bac27112e9) (w 0x64c4d74b858886 0x168c2d0894c970f 0x2e2e4f486349713 0x122a5c6c5990b85)) (q (w 0x19a42e44b8f887a 0x13a42634b9186a6 0x1bdc3c54b938206 0x6940cf880b1216) (w 0x1b6237bc1a302ba 0xdb42204b9589ce 0x199437286f906fe 0x131426480090126)))) (q (q (q (w 0x84c2d34b97921a 0x7122d3c58b0b0a 0x5f45054b999032 0x1bce37984409737) (w 0x10f45cec3b50989 0x2e86004837e973f 0x2e8e20583f1121a 0xde25d2c0bf0915)) (q (w 0x2e8a5d3c50f0a22 0xed43058625165e 0x12942cb82ab103a 0x1b4c3784b2f8932) (w 0x17f422284709753 0x1b94049866488e3 0x13142648bab8012 0xed456e8ba3121a))) (q (q (w 0xaac596881d0ae2 0x102c3f7880d0b2e 0x2e8c29e8990975b 0xdbc36c86e30e3e) (w 0xfbc3718ba09323 0x129428f836f07e2 0x2ebe0c1834e9747 0x18b25d8cb090f15)) (q (w 0x6740cd880b1216 0x139425487ad0f16 0x2ece0ae85270a52 0x2ed61bd843d0911) (w 0x12225dbc90d098a 0x15dc2b04bb9889e 0x10f42634bbb870a 0x2ec60c18bb0977b)))))) (q (q (q (q (q (w 0x15825acc4e316b1 0x20725dfc53f070a 0xe141f78b71076a 0x201c060848f06f6) (w 0x287c305860f1036 0x20725e0c4930e1e 0x206c2cb859916ce 0x193c412860b0eaa)) (q (w 0x2f042938b091016 0x2084529881f0816 0x208c254878b1642 0x2c2629f8bba8eab) (w 0xaaa5e0c0bf091d 0x2c5c5cc4bc39612 0x17b4246827b0abe 0xde42fe84450bd2))) (q (q (w 0x30440c85b50b6e 0x110436a871e8b6b 0x13142c280930a7a 0x1d4c4e38a5b15e2) (w 0xb8416046d58c66 0x72c2f38b99162f 0x2eec1c28565091a 0x20942db85b50aee)) (q (w 0x2f0c40e83b50daa 0x30440d88210b2e 0xfc45d083ee891b 0x162c18981f68b6b) (w 0x1b4c53c853d069e 0x1c142cf86a70e3e 0x1b5435b86d90e12 0xde41da83cd098a)))) (q (q (q (w 0xe1421e8445103a 0x1234247848b16ce 0x188440d88070182 0x2ec4305860f0c52) (w 0x194c325880b104a 0x127c254878b0eaa 0x124c52984a50932 0x208c40688171032)) (q (w 0x16d21e6cb211042 0x1314264890d1756 0x24fc40e83b515ba 0x2cb41c783850ad2) (w 0x1fbc4068597175a 0x2b72246c81b0816 0x2d9c40e83b5172e 0x206c50f89c7091a))) (q (q (w 0x182c4c1860d0e1e 0x1fbc406840b0a46 0xf3459088211046 0x167e5d8880a891b) (w 0x2f0c5b345b78ca6 0x1d562db85248dab 0x1b8c220836d0b69 0x24c001865d0dea)) (q (w 0xfc426484c50012 0x1c3c50f89c707de 0x25a4404436d8a46 0x18dc189858b0616) (w 0x2ce440588250a76 0x296c4f486530c96 0x115c3aa870f0e22 0x24c21e86f308a6))))) (q (q (q (q (w 0x206426484c501fe 0x20741da880d102e 0x1c3c4e388210daa 0x101c20285b70a4a) (w 0x1b5440e83b506da 0x182c4c1860d1036 0x20341e6848d103e 0x2c8441088230fde)) (q (w 0xf3629f858e86db 0x12361d883b5103a 0x203440b881b1746 0x1d5624c84df09c2) (w 0x2cbc3f7c385091d 0xdbc371851f0926 0x13844068817094a 0x132a4b4c81b09be))) (q (q (w 0x10f41a7803f1252 0x193c245880b1216 0x11c4290881906f2 0x138c41284a90f16) (w 0x13943d6882109ba 0xed43f7881f0926 0x170c2e482191212 0x289438a87371766)) (q (w 0x1bac3768a1f0da6 0x207c4b487550de2 0x208428f849309c6 0x205c25286b70e66) (w 0x206c26f84e1101a 0x1bac39585a68433 0x1b5440e83b51746 0x201c06082190b82)))) (q (q (q (w 0x18a4312881b0a7a 0x1ccc38f860b0c1e 0x12a435b86d90f16 0x205c52984a50932) (w 0x2c844108823101a 0xdb426f84e309c2 0x20745df82aa8433 0xdbc37185b5076a)) (q (w 0x165c2e185690ae2 0x206c239880d102e 0x167e327859e8a43 0x206c290848d0b69) (w 0x207c20584731046 0x203440b836f0dc6 0x26f42cf8528891b 0x17f422285e88a43))) (q (q (w 0x1b56060848e8b4f 0x2d3a399cb5906d9 0x207450f893f0e6e 0x206c41089910b6a) (w 0x205c1b786e30816 0x17fc2f54755901a 0x15ec5cc890984f6 0x207429f893f0b62)) (q (w 0xe3c1c28755076a 0x15ee2cb881b1042 0x15c42e185210e7d 0xaac40e83b51322) (w 0x203440b85970af6 0x137c2708b211042 0x8641b684e3104a 0x201c30689830c16))))))) (q (q (q (q (q (q (w 0x207c20588230c1e 0x294424645218e66 0x14a43878715143e 0x207c205838f0b3e) (w 0x29c40e582c4891b 0xcec1a78b990592 0x15ee405830b067a 0x17f43aac5e1168d)) (q (w 0xdec4ab857b0c92 0x2d9c40e83b5160a 0x167c294871b0da6 0x102c290848d0c9e) (w 0x206c4038733103e 0x864305860f1306 0x137c27288250f5a 0xdb426e84e109c6))) (q (q (w 0x208c40c8b211042 0xf2426c42198a3a 0x1362246c11706db 0x2d52290c157004e) (w 0x1c2c279473382fa 0xef42c744f38d6e 0x45c26c43bd8b56 0x205e19a81c48e17)) (q (w 0x2084494c44915ad 0x260c26e88230c12 0x16124b4c2191026 0x1c9a1e7c3d5079e) (w 0xe1424447278cce 0x18dc4d685249323 0x29045718808965f 0x27a431b830b0626)))) (q (q (q (w 0x16dc40585250e22 0x2b8e31884490ca6 0x26fe1a789bf0a49 0x2d3e1898aeb0e35) (w 0x194c2db880b0a4a 0x188c2f6827f1012 0x183c4038ae30be2 0x16de30488210892)) (q (w 0x206459d837316e1 0x16645a685c295c7 0x29444f48ae3103a 0x102c29187150e22) (w 0x25a431885b7103e 0x2084224860b1036 0x204c4c188230c12 0xb455d45b78432))) (q (q (w 0x2bb456680ff1012 0x1e2c3e7816b028e 0x12444a080ab0186 0x14141c287ad0912) (w 0x1a6456b89610a02 0x207c20585230e36 0x11242db88250c96 0x182440d88071042)) (q (w 0x20644c1860b0c1e 0x25a410c88131046 0x25a608b8a8c8b6f 0x201c41080c11589) (w 0x12a43c5860f0c12 0x204c2db849314a6 0x3e210cc8230432 0xdc42df45b78152))))) (q (q (q (q (w 0xf342ca82ab0446 0xe8c2b142ab8a7e 0x26640e84b4d8ace 0xc445cd41d18c0e) (w 0x2e5e154860696b3 0xc24183829b0505 0x2e864e181469737 0x2e8e2ff827d0bd5)) (q (w 0x275a5d5c115060d 0x135c2f68bad81fe 0x93416b89969763 0x1d1e3a3880a9767) (w 0x29063d68a4116ad 0x1eb440581790e8d 0x29045a047478ece 0x20723a3c80b0e8e))) (q (q (w 0x206c2e3893f0b32 0xea41cf891d1216 0x247629a8403085e 0x2e2416b824d0699) (w 0x18e431b85f70bea 0x1bde37b87469483 0x1d1e1b983851771 0x183c0bf8b19100d)) (q (w 0x242c53886d306a6 0x10bc4ce87410ece 0x247629a880b123a 0x52c3d6804915a9) (w 0x2ac06187cf1726 0xe14244848f087a 0x182c307881b100e 0x1bdc364868f138e)))) (q (q (q (w 0x207c48e853902ba 0x208c49486511026 0x2d4c29a84b3104a 0x1bde10c88151306) (w 0x208c48383851241 0x202248ec5350966 0xec40158ad1161e 0x2cdc40442ab8556)) (q (w 0xed42cc8ad10cde 0x1f3c0b482ab103a 0x2ac06080c30f16 0xe14244848f087a) (w 0x182c307881b100e 0x194440f891d1026 0x12cc40588251046 0x20544c18b530a6a))) (q (q (w 0x195437b84dd0432 0xafa155c219102a 0x2de40a346f784fe 0x205432682aa923b) (w 0x13fc1bc42198432 0x2dfa538c5030557 0x2b562c7859507ca 0x1a7634e86a703f1)) (q (w 0x1d9a1b6c11d06d9 0x55c3c5804f0302 0x1a9e0ae87cf1366 0x26ce1f886e90b8d) (w 0x2c6608981890a41 0xc6429389ad0c71 0x73c2b14b3789de 0xb1414c82849683)))))) (q (q (q (q (q (w 0xb241a94b57858e 0x119c1ef891696f3 0x2dfe189834e922f 0x15825ddc31306a1) (w 0x10f45d24bbf8ad2 0x2f1600880fa9787 0x2e62370c3730dc1 0x18da5ccc33b067a)) (q (w 0x8041814a6194c2 0xbcc2c54bc784fe 0x287c4e38bb69793 0x135a5e5c70f176f) (w 0xf7c1bc4bcd822e 0x2f4613f8304979f 0x1ea5e9c40b1719 0x6240ab4bd5807a))) (q (q (w 0xe1c2b0405780ae 0x5ac58586a697af 0xf1c20046a788e6 0x2f6601383fe9617) (w 0x2b0c2e34bdb8cf2 0x2f7e53884d897bb 0x2f8610c873b101d 0x18da5f1c3c50cf1)) (q (w 0xea44ab4be58be6 0x2fa621e849097cf 0x199a5f5c3730a29 0xd4c5f6c247049a) (w 0x2fc614581b497df 0x202a5f9c3b107f9 0x1d442624b3f967e 0xf6c54d475195be)))) (q (q (q (w 0x2cb42018ac697eb 0x24fc5f38be0958f 0x203c1c388190a7e 0x2b1c3a84b2d8432) (w 0x27a431985f10c3e 0x1c3c38889c714b6 0x2ccc1ff47518b32 0xe1c3a885230806)) (q (w 0x209440f8b2d103a 0x203c40a8b531046 0x1a9c56647518432 0x30c3c583c50f9e) (w 0x2ac10c880f0182 0x1124577881d9662 0x20543a88ac79026 0x864407882316a6))) (q (q (w 0x1d4641189211306 0x1a9c4988af90bd9 0x2d1c3c587cf0bfa 0xe9c05580c10186) (w 0xe1c40a8b6d15de 0xd4c3138b6a959b 0x202c20080531216 0x1314327859f0762)) (q (w 0x294439d8acd087a 0x1c543698699138e 0x2d4c40a871b0e1e 0x201c10c880f070e) (w 0x167c2924af98c1e 0x2054563881515f2 0x2d4c3a88823103e 0x24844c18219101e))))) (q (q (q (q (w 0x1a64498459f9046 0x2b1e1e383fc8ea3 0xe1c36a4af980a6 0x182c307881b100e) (w 0x294c40dc4a90f16 0x167c10c880f0926 0xfe22cfc823102a 0x106453943b98772)) (q (w 0x2db42f08bd694a7 0x2a8620f8aa094e7 0x19e249cc9390e35 0x1cec4904b2d8776) (w 0x2cce4118219101e 0x24c43e780c31661 0x2cc25b5caef0156 0x20744094be184fe))) (q (q (w 0x2bbc5f0880916d6 0x1a9c2f485ed0a82 0x1e2c22284690d32 0x25041bc8b710e36) (w 0x100c20c841f0a46 0x2d4c40a88191666 0x208c10c880f0b3e 0xac0ab441f8926)) (q (w 0x24c2404c4010d4f 0x165c2ec481d8172 0x107c4c145d98c72 0x1cec2228a52883f) (w 0x28ba599c81916da 0x2ccc4904b6b8702 0xa02599c219101e 0x2ccc4c04b718536)))) (q (q (q (w 0x208c2cf8b53083e 0x15042d38378883f 0x26061ed8aac8b3f 0x24a2556c2710bd5) (w 0x45c4ff4b3389ba 0x204c27787ad09ba 0x205420f882509c6 0x242a412c219101e)) (q (w 0xeb44ab44218842 0x78c0e7490b8ac2 0xf841ee867897c3 0x179c4c48b990c92) (w 0xdc41ba8957168e 0x2d1e1c3864b1032 0x165c1bc84210b8d 0x15ec5668649088a))) (q (q (w 0x1c54369869914a2 0x1cec20185290e36 0x1eb426e8819168e 0x205420f881309ca) (w 0x2d4c40f88230c9e 0x20943258219101e 0x15ee3aa89568843 0x1cec1d383a914e5)) (q (w 0x206421085fd0af6 0x20945a9864b070e 0x208c5988219101e 0x1084249881a8843) (w 0x208c40a8219101e 0x108641189211306 0x10845a98b33083d 0x2b0c2e444219306))))))))) (q (q (q (q (q (q (q (q (w 0x1d5620a85190af7 0xff240dc3c51231 0x25045e04921878a 0x6145aa4a73870e) (w 0x43c02b47678ece 0x193c40581710f9e 0x209420f84e50f5a 0x86440788150842)) (q (w 0x204c41284210ece 0x2c6459f4ac3902a 0x2b0c39987ad0c9e 0x107c26e8421104a) (w 0x108440a8767102a 0xc4c520441f904a 0x14d45b589828843 0x1b844ea8b211042))) (q (q (w 0x107c40c8219101e 0x107e4e582f88433 0xafa370c381120d 0x2f7428c473384e2) (w 0x5ec5974767882a 0x15ec294480f89de 0x17dc2fa8b88902b 0x209608284c69033)) (q (w 0x16fa4c1c53f12ad 0x272e31d86070386 0x55a561c6091081 0x1544034acd821e) (w 0x1ebc27788429633 0x1da441e81890c96 0x8f2590c40d0816 0x2cc612188071372)))) (q (q (q (w 0x2cce2c985cf0479 0x2cfe4c38387123d 0x100c16c89390a51 0x247c539873b0f1a) (w 0x24e641b8841130e 0xeec49c82431501 0x8141834939805a 0x24e459f840094e7)) (q (w 0x189c420493980ba 0x18da540c3530b92 0xb644204b4789ba 0x1e34188834f16a7) (w 0x6240c788270f5e 0x201c3b48157040a 0x2cc412880250052 0x1c543698a511502))) (q (q (w 0x20b420585290e36 0x2c640ab4a819272 0x14942068b210ed2 0x24e649c882d0a52) (w 0x21041a786230c6d 0x192c36989e91086 0x149441e871b0e22 0x46c41383111502)) (q (w 0x1ebc08e883109ca 0x22404f4b21821e 0x85c069845b0522 0x49c09284c703b2) (w 0x1a344e3834f06a2 0xc4438d870f0da6 0x1e345e184c6813f 0x279410e84a9138e))))) (q (q (q (q (w 0x20f432588431082 0xe54549882d0816 0x124c04f85270806 0x20c418884e51642) (w 0x46c08e87af104e 0x1fc441580ff021e 0x1a9204fc51d106a 0x76410b83d308b6)) (q (w 0x2b32069c127024a 0x1da43d787d11632 0x5740c2817d02e2 0x16642c9883a842f) (w 0x12d4247421d8b2e 0xfcc23b85288523 0x1a962778b2488b7 0x288a590c0bf0f19))) (q (q (w 0x122c248849306f6 0x1b2450f83f2964b 0x1ebc089883096ab 0x20a4565880696d7) (w 0x2c82565c9b916b2 0x147442089e50952 0x1ebc2728acb13cb 0x209c08e8831021e)) (q (w 0x1652565c11b0052 0x2fc4c34b218a7e 0x1b4c5dd81750f1a 0x13a410e86390eba) (w 0x20a44218a3b107a 0x20cc32a864d0ca2 0x209c3d788311596 0x43c014802b023a)))) (q (q (q (w 0x20ca565c7690236 0x2e6627284e913d6 0x18e2598c0291661 0x2cc45654bc18632) (w 0x65404f88289597 0x5743b4898d1066 0x2b2e4dc8acb02b2 0x2dae27784e316d5)) (q (w 0x2e262b885731711 0xf34190883f087e 0x15ac40c88390c6e 0x171c2e485970ae2) (w 0x20ec41a87f11056 0x2cc42e48573151e 0x27a438a8a511082 0x131c26483b10e22))) (q (q (w 0x271c07f811d1062 0x20f420a85270e1e 0x210c5b58acb0ca6 0x27e04f88290c9e) (w 0x27e04f810f0f5d 0x2eea190c241100d 0xac413821d163a 0x20f4128811b0052)) (q (w 0x20c45cc8acb0ca2 0x1954414831f023a 0x27c419864d1086 0x20ca04fc10f0f5e) (w 0x5e40bd88290caa 0x2b2c04f810f0f5e 0x198c1be8838813f 0x35c1bd80991306)))))) (q (q (q (q (q (w 0x6f41c7800f073a 0x206441f8b891076 0x17cc2fb85990b46 0x20dc40786390bea) (w 0x1c4c41a87f11056 0x1a0c006871113d2 0x20f420a852b0e36 0x62c3d784ef0ca6)) (q (w 0x6443c6864f1086 0x21040ca87690156 0x56c32a883313ca 0x26e404f815702ba) (w 0xc1c1028806801b 0x209c18c800c801f 0x62c3d7835b001e 0x27c0ab864f1086))) (q (q (w 0x168431c400d9372 0x82c184409989e2 0x9c43328273104e 0x26c06a86a10016) (w 0x171c2e4862b1712 0x27425584a30dbe 0x20ac547883b0132 0x27a405588350fe2)) (q (w 0x294436686810d96 0x210416c83550d9e 0x20f412881930f1a 0x5740cb87690ca2) (w 0x20a43268843063e 0x55c0c687af001a 0x2e4dc809f02b6 0x103c4168b3f07fd)))) (q (q (q (w 0x14dc41e87690016 0x27c0ab8651032e 0x3c413400b9372 0x1d343c6400f8626) (w 0x20bc38d80bf0da6 0x21044f289851272 0x26e40ab815d02b6 0x20a404f800b1066)) (q (w 0x19a45474099801a 0x2794540883c8137 0x55c0ae815b0c96 0x3441489b9013e) (w 0x210a005c00b1066 0x264185800b001e 0x2e04f800d1052 0x26fa006c05f07f9))) (q (q (w 0x712007c4a905b2 0x199204cc32f0656 0xa4c31b409d820e 0x2eea04fc31b069e) (w 0xde206ac313134a 0x2d6206bc50b0a0e 0xb441a7410789ca 0xa6c184421d861a)) (q (w 0x712149c30704e7 0x8d45f04355906e 0xe7629d8bbe86fb 0x10fe234845f0bd1) (w 0x10fa234c2630479 0x17c200443f8a7e 0x12ae22f844a8947 0x13c653e81d30481))))) (q (q (q (q (w 0x8fa295c4671529 0x7242b145a184c6 0x1b3600587d08d43 0x1d36088818d02ad) (w 0x203e29289c90989 0xfc240cc27d0605 0x97c403482f9442 0x2040f68ae09273)) (q (w 0xcd41aa49a580fa 0x14fc5c049b9866e 0x18ac3194a21879a 0x2a060e482388c57) (w 0x2a5617482eb06a9 0x1eaa565c1030291 0x119c26b4b3182f6 0x2e062018b8c96d7))) (q (q (w 0xe845528b6b06f1 0xd125b5c4910916 0x2e2611283458536 0x136c26c8461179d) (w 0xa7c1404b8d873e 0xffa5ccc5ef0bd2 0x11242f7495d92ba 0x17a414f85ee977f)) (q (w 0xa042f74bc38892 0x2e6a5e7c4491786 0x26c5dd4bdd840a 0x734162409b84a2) (w 0xc4c182884a97c3 0x9840d84be78616 0xe1c01684f097ef 0x20225fcc3ff07fa)))) (q (q (q (w 0x7a40e7480980ba 0x1ea0e7c5610ace 0x5e41a84bfb86ba 0xc941414bfd8622) (w 0x16fa141c3070612 0xeb42b24bff87ca 0x300e1c385669803 0x2e362008b8d07f9)) (q (w 0xde2602c11d02ad 0xe1c0e74c07870a 0x302e2cb85929813 0x10ea32dc65b0b89) (w 0x2f5c46c4c0d87be 0x2bba607c5510aa6 0x25761c38a9112ba 0x162a608c3bb07f9))) (q (q (w 0xe1c2b24c138762 0x88c116802e982b 0x306611585be982f 0x136260dc493091d) (w 0x136260ec1130a0a 0x11365b0844d08c2 0x71260fc40317e5 0xf742ca4c21845e)) (q (w 0x103c2e443dd8b22 0x102c41785289847 0x309601f8082905f 0x219c3ea816f0ed9) (w 0x30a608d8154984f 0x1642615c4ef0a49 0x262c61345ad8b5a 0xfc2616c15d0106))))))) (q (q (q (q (q (q (w 0x30641834c2f8816 0x71260cc3dd0b22 0x94c0e24c3191c6 0x21440e24c3384b2) (w 0x30de011823c986b 0x30ee0fd8c39860e 0x27f261ec7e1038a 0x1f840e249fd844a)) (q (w 0x13a45be8a82987f 0x7125bec31f02f2 0x118c4cc4c4190d2 0x194443349998bd6) (w 0x95c0fe82389887 0x311e02d880a988b 0x3be5d280ef02b1 0x159a624cb4d0711))) (q (q (w 0x14fc2b14c4b8a7e 0x313e1508302989b 0x31460f581e50471 0x1642629c4610895) (w 0x29ec1834c558b62 0xa646274c5783f6 0x7ac0f28236989f 0x103420a889a846f)) (q (w 0x138c27287ca98b3 0x3be05e80ee98b7 0x317646284a90f31 0x317e33387210a79) (w 0xfc2630c3b507dd 0x2dec3824c63876a 0x2bda5bdc4c506f6 0x13bc4634c6589c6)))) (q (q (q (w 0xc1a62dcc5b0f76 0x319e08d8157004a 0x219a634c0271519 0x17c43024c6b8c9a) (w 0xdc41b9851a8c0b 0x295662d8a5498db 0x1d9a637c5990fc9 0x122a638c4a90302)) (q (w 0x14411e4c73818a 0x10bc1bc4c75840a 0x95c61f4c778852 0x70c61e4c7984ba) (w 0x31ee1158229037e 0x10de21b83710871 0x8fa21cc40b0a4d 0x7ac0f28c51004a))) (q (q (w 0x99c1358c3e98fb 0x31fe00980f484d7 0x1f3a640c0430479 0xed43ee4c7998f2) (w 0x32161da84c89907 0x135a218c43106f1 0xeb42bf4c878232 0x138c3ee4c8983e2)) (q (w 0xeb41d0893e9917 0x323e0e58280991b 0x30fc648c1c90f9d 0x324664885629927) (w 0x32562ca82090f9d 0x8b411581410f55 0x1fb42cb85bf0dde 0x32662bf8b40992f))))) (q (q (q (q (w 0x112a64dc38713e9 0x16c46494c9d8792 0x17a42f78b39053e 0xdcc1c28b4d193a) (w 0x14fc01685910fc2 0x31ec13f8b409927 0x16b42bf8c970fa6 0x118c39a8591187e)) (q (w 0x14fc3f083dd06f2 0x16fc2bc8c90992f 0x18042378c97037e 0xe2422285a70bd2) (w 0xde41e487dd0056 0xb42c883dd1926 0x326c29f87e10762 0xa02237c53f192a))) (q (q (w 0x15dc1bc4601858a 0xdc45104c918b56 0x118c2ff8c910afe 0x73c61f827b0bd6) (w 0xb41048203079a 0x14fc2b381e90fc2 0x27e2101c46f127e 0x30fc2ff85eb04f6)) (q (w 0x24fc2b381e90b62 0x14fc101859108de 0x73463d82808bff 0x181c2f587cf0386) (w 0x159c0f4857f06e6 0x16fc0e1846f127e 0x80c2c885ff07ba 0x11bc49f85cb0a7e)))) (q (q (q (w 0x80e29f82030b22 0xff2237c3c307f9 0xd0a2e5c42500b2 0x15fa1a0c3410386) (w 0x12743cd43438752 0x126c469449d8932 0x1e5a24ec49d0f4e 0x1e222ffc8a50952)) (q (w 0xdd421a4c7b8952 0x17fc4594c9386e6 0xed447c45ff893a 0x12241d18b02992b) (w 0x326e02d8992992f 0xafa64ec0250471 0xcd461f4285850a 0x17c5fc4c9f866e))) (q (q (w 0x267e104899e97f3 0x1fa264ecc9d047d 0x182c30487e30406 0x7bc0f4823e9943) (w 0x329608d89929947 0x2952524c05b1491 0x5a653c4dd09ae 0x32a624780fb074a)) (q (w 0x262c3b281850fbd 0x20f4205882c9317 0x99413483549957 0x32be05080fc995b) (w 0x2746188817d13a1 0x16f2295c4b30a55 0x120c25545bd8452 0x15f62a9857c9963)))))) (q (q (q (q (q (w 0x309a54ac2e51529 0x12c4238498b9316 0x309e2aa8c9088e3 0x1bca59cca471671) (w 0x51461646f386d2 0x11c62878470985b 0x2df2007c183001d 0x181c2f54b7d84a2)) (q (w 0xe2449f4c9188c6 0x32d610d894c9967 0x1e1265bc9bd0a49 0x71265cc8a1081a) (w 0x1bba65dc2e305be 0xd041564cbd876a 0x32fe2aa8b688683 0x2a0a660c38b091d))) (q (q (w 0xb44b34cc393d2 0x331e0bb87b2998b 0x15fa664c029186d 0x1f7a665c563169a) (w 0xdec5194ccd8caa 0x15ac4824ccf8ad2 0x16c5664cd191e6 0x2a6602d8a9899a7)) (q (w 0x15d266ac0bd02a9 0x103c44847278e4e 0x1544c64cd78eee 0x16441ee85be931b) (w 0x336e47381c499b3 0x259a624cc490acd 0xf145c64cdd878e 0x15142f384da99bf)))) (q (q (q (w 0x338e1da84ca99c3 0x21d2672c3b50b15 0x273c31b4ce789c6 0xc940e24ce99726) (w 0x3041604ceb864e 0x33be13f899899db 0x32ea678c50b1551 0x19dc0324cbb8aa2)) (q (w 0x19de2a881c480cb 0x2272679c2790389 0x231267ac781081e 0xc1a67bc7c909d2) (w 0x11242f44cf98056 0x1b7c057866499f7 0x33fe549830899fb 0x2d82680c5ed0fd1))) (q (q (w 0x2ffc2c94d038792 0x341e5f686de9a0b 0x122c24883a11535 0xc240118a7a9a13) (w 0x3043c44d0b8606 0x343e32887de9a1b 0x344666c82290b21 0xafa689c1ef1995)) (q (w 0x71c3e74d15839a 0x18da3e7c325187e 0x1f3a302c4c70c0a 0x30fc17182bf064e) (w 0x1faa3e7c327064a 0x9fc3f48d178c12 0x96454047cf8f9e 0x1f4430c87e29a33))))) (q (q (q (q (w 0x1fa410187e49a37 0x1f3e3e789f88407 0x19da68ec0c317c1 0x2c02627cc4f18a2) (w 0xb4546475f8ebe 0x13342444d1f8052 0x348e02d878a9a43 0x3242692c79d0389)) (q (w 0x34a61718d278cee 0x1eea695c8950389 0x5244be8d2d8202 0x22441da88b69a5f) (w 0x34b60848d2c9a63 0x3272699c3b515a1 0x7cc11c41d383a6 0x2e405887969a6b))) (q (q (w 0x34e6055848a9a6f 0x34ee08281090f55 0x71269ec1030f61 0x23640e24d3f9192) (w 0x2dae2248b6a9a83 0x350e1d183ad120d 0xe9e1cf83a7120d 0x241c2ad83c5192d)) (q (w 0x350c1bc8bf50e6a 0x112426b8aa5151a 0x164c32084d28ab7 0x325e2248d1f0792) (w 0x3442100c20118a9 0x16fa62ac5910b9e 0xfc28943e987d2 0x1d12688c13d0272)))) (q (q (q (w 0xa3413b85f90d66 0x9400d8c208bf3 0x1d1658e89968d67 0x1f8a136c1eb04d9) (w 0x8e258ec79f02d2 0x33a2610c303056e 0x17b2674c31f09d2 0x1542344d4384fe)) (q (w 0x2aae0e18aaa9a8b 0x2026a3c41f0991 0x4fa6a4c22d0452 0x6640ab4d4b89ba) (w 0x2f402781589a9b 0x354627586d89a9f 0x1dcc3dc80551599 0x5c40c2817d0fb6))) (q (q (w 0x104465a4d5382ba 0x30e265ac5c90b8a 0x164466c8c550456 0x44455b4d55840e) (w 0xa45724d578f72 0x356e2ac891a9ab3 0x1b7a6aecb2b1095 0x2ab26afc4ed09d6)) (q (w 0x12945894aad8be2 0x35462768d509627 0x26d2454c27b1151 0x355c3b949b5821e) (w 0x5c40c2817d0fb6 0x73464e4d5782ba 0x358e6ad88ab1ac3 0x26d63ed89b50f71)))))))) (q (q (q (q (q (q (q (w 0x17ce2f985f718bd 0x35844d381cd1a25 0x22ac29d89870bef 0x358a62fc8111ab6) (w 0x22ac29d89a70ba6 0x317c4c388111ab6 0x317e29d85f69157 0x5f40c189b50f2d)) (q (w 0x148a3cbc15d02e2 0x3544319462b8c56 0x342e1028d0a936b 0x344e2e085f71235) (w 0x17140fa85f50e91 0x161c1e786351336 0x1b3c52d89e914a2 0x265c3a286c90d96))) (q (q (w 0x261a2fac5990626 0x188c32d47499a26 0xcc09c465b8c4e 0x1d263a488109a27) (w 0x1dca6a8c2091295 0x10541ff8d6380b2 0x4643dc4d658806 0x22ca5f3c31f17ce)) (q (w 0x246a6b3c8b10c12 0x22b46b4cd670a7e 0x35b61858a069ad7 0xd426b5cd6b0e91) (w 0x188c4594d6d9ada 0x1b4c4f489970c6a 0xc4c54787410e72 0x18942944d6f8b32)))) (q (q (q (w 0x1b4452889bd0b92 0x18a440a4d718d9e 0x1e5c6b883530c4e 0x193445288b30c1e) (w 0x17d240acd6f116a 0x17d618985990cb6 0x1fdc45388791166 0xe0c51c465b9156)) (q (w 0x102c44684031aca 0x193445289871022 0x212c40a865b116a 0x27a45a8834c8707) (w 0x196e3a087390da6 0x189c31a89c50699 0xc2c32d85c50c3e 0x7cc459898712d6))) (q (q (w 0x151445585990b0e 0x35c46b6465b8b02 0x9fc4528d571166 0x7cc6094739930e) (w 0x16412083fd102b 0x22343b98811039a 0x1ce4201840b082a 0x22d432688a5130e)) (q (w 0x15142a083830cb6 0x22ac52d8d6b0b02 0x6f21c1c74910c6 0xc6c18e88a3172a) (w 0x18cc31a8be707a2 0x187c2b9857104fe 0x2a3c2fa85c51096 0x1fdc45388790b32))))) (q (q (q (q (w 0x1784518431b9156 0x137c26e88a30c92 0x171465a85250b2e 0xb5c3138629111a) (w 0x104c205830b051e 0x1e5c316835106a6 0xc6c45a864d114a 0x151445989870c1e)) (q (w 0x1cdc3a98d6b0b02 0x1d241c186c90e1e 0x218c3fb88a710f2 0xe0e02a81568637) (w 0x8f21e8c3d50b49 0x169653b85738412 0x261a2fac05113b9 0x1d242a0865b9ac2))) (q (q (w 0x160418d88110486 0x138c293431b9ad6 0x1d2602f823c8e73 0x358c44647f78412) (w 0x1cdc547840b082a 0x8fc0f9858714b6 0x161e2cc88ab0472 0x96412988a9057d)) (q (w 0x35a4456858706ba 0x18240e685f71162 0x22942e089871236 0x22cc32788b50caa) (w 0x333c1f9431b8636 0xc6c121865a8b0f 0x169218dc8111236 0xc6c4578b690b9e)))) (q (q (q (w 0x100c016800c914f 0x19444528d530a4e 0x228a454c65310c6 0x22a426e84e313fe) (w 0x192c45a8651114a 0xc4c0f982f901fe 0x192c45a865310c6 0x1cca454c31b115e)) (q (w 0x1d22399c1cd0592 0x14fc45348a99152 0x27160878ab6914f 0x282e50586210c6d) (w 0x182445888a71235 0x18a465b48a79166 0x1d6e31b8a610eb6 0x229e45688a71021))) (q (q (w 0x22a42eb83c50019 0x22a6425831b115e 0xec41bd840d07dd 0x98c26c85650ee6) (w 0x223464e81170ba6 0x246c4c381cd1152 0x1ee427188a309ba 0x22d432888a509de)) (q (w 0x204418d88af0c96 0x26f43648a1f128e 0x1b2c4f48a0b0da2 0x22cc307879706a2) (w 0x192c45a865310c6 0xc6c4578651114a 0xc2440a84d887df 0x1ee41f7827f0232)))))) (q (q (q (q (q (w 0x137427184ef1146 0x1b2c52d89e91416 0x22d445583510d92 0x183c3cb89870c96) (w 0x194c4318651114a 0x22bc45986091162 0x26fa1f7c8a70636 0x1d6e3ad86230c42)) (q (w 0xfbc121865b1235 0x196e029892087df 0x35721f7c3ef1021 0x22c41f7830b0626) (w 0x218c45989870c12 0x22bc3258653116a 0x814627431b8636 0x13ec26c43ef9556))) (q (q (w 0x20461288c228f2f 0x20562f784630895 0x18164f48a250c09 0x1ce2452c043047d) (w 0x2dc32c4739882a 0x1c1ca86d6914f 0x18dc1e9845d010a 0x5240a385250a4e)) (q (w 0x26f43a98127024a 0x1b044a3868b0cd6 0xc6408084ef05ee 0x4242718ba0824f) (w 0x117638184ba87a7 0x139441244ef96e6 0x22a6640897c8daf 0xac61a782b105ed)))) (q (q (q (w 0x22ae48c8c0d07f9 0x1812453c0b3114d 0xb02456c4e30212 0x275c45648b19332) (w 0xed459a48ad8212 0xdbc37f84ac9167 0x87c1148592916b 0x17e604a85f8937f)) (q (w 0x2fc2215c42b0861 0x24617c82f50122 0x202218c0ab1261 0x25d417b4a0b807a) (w 0x1b2434789471262 0x2d2a4bac10906a2 0x189c2e24a6183e2 0xa6c15082be9697))) (q (q (w 0x2e560e3828496a3 0x24025f3c2e1195d 0x2312606c60d0c26 0xd52609c90509c6) (w 0x2eaa640c32b065e 0x8fc10c4bab840a 0x149423d8b22996b 0x11e448e447b95ee)) (q (w 0x29f223dc47b08ea 0x138c31b491d80be 0x1dc4205877e9647 0x40c3434c5998b2) (w 0x138c206888e8d0f 0x8f265bc5250a52 0x354e0fd8ccf84aa 0x2d4e5378b530f19))))) (q (q (q (q (w 0x29be5378a850f21 0x2a1612d81c7047d 0x355e198832d1a7d 0x16a647e85a911ed) (w 0x238a343c4e50d0d 0xf242c94d5d948e 0x102c2bd84389ac7 0x1e1427187748af7)) (q (w 0x322e64587ec9acb 0x2b2a6b4c4dd0281 0x1a64565445d88ba 0x11ee084847a9ad7) (w 0x35b644781050f6d 0x1f22142c1cb0509 0x17126b7c7af0c1e 0x99c5054d7194a2))) (q (q (w 0x282e01e813e84cf 0x209a14fc29f0389 0xfc09d4d738212 0x35de19e8a0a9aeb) (w 0x4ea6bcc02b07d5 0xb126bdc4ff0146 0x138c23d4d7d83ce 0x360646289051aff)) (q (w 0x2f126c1c6091139 0x19ec05d4bc585ce 0x1af436482b09b0b 0x33b2158c6910d1e) (w 0x1f26c3c2e104f6 0x35e409f4d898066 0x197c342810c9af3 0x10e441e40938126)))) (q (q (q (w 0x5f40c28762821b 0x1a166068d668cbf 0x30fa6b3c4e311e5 0x226a6c5c32f0656) (w 0x3f26c6c8990b32 0x182c3f14d8f8146 0x5f43db4d918fd6 0x237c442894c9b27)) (q (w 0x137c36f48019002 0x35f66be80fa91bf 0x5943d94d9585ce 0x366627287b29b2f) (w 0x7126cdc4e50975 0x18543e84d9d843e 0x184441c4d9f8fd2 0x35ac3844da18c2a))) (q (q (w 0x368e6cd81651ad7 0x36961da8103129d 0x369e27289c31595 0x36a6462860f1061) (w 0x36ae0b2816f0ec5 0x36b642e897d0fd9 0x36be421860f1209 0x33b26b5cd6b0e9d)) (q (w 0x1d922dbc0c10b6e 0x2bb2598cdab1662 0x183c42d4dab82ca 0x5bc3bc4db1904e) (w 0x36ce0b087bc8ef3 0x1e426dac60d113d 0x1e226dbc17102d6 0x23f26dcc1710306))))))) (q (q (q (q (q (q (w 0x1e7a6ddc83d0c1e 0x1e1a6dec78d0c32 0x1eaa6dfc16b02ca 0x36fe6df878902ee) (w 0x227a6e0c8e10389 0x216a6e1c7950952 0x7126e2c8c50212 0x12a442d4dc79176)) (q (w 0x1e0c25487609b93 0x14942938dc3081a 0x2c8411183cc9b97 0x1ea425489049b9b) (w 0x37266e4878e9b9f 0x14a429284e31971 0x372c2718dce9ba3 0x102c4974dd19ba2))) (q (q (w 0x147429285271b86 0x5bc0c087889ba7 0x1d940b587609bab 0x36d44464dd79baa) (w 0x231430688a2911b 0x1f2430687b89147 0x22be4b888ae8f73 0x25c64508d8d0c71)) (q (w 0xec41da8dcd10d9 0x4fc23680a69b6b 0xf5c4984dcd8272 0x9941b143d789c6) (w 0xcd46e34dd98342 0xf5c4474ddb866e 0x250c6e943d79092 0x134c07f84dd028e)))) (q (q (q (w 0x317465b4ddd89b6 0x372c6e88d65118e 0x377e1ed802e996f 0xf5a6d6cdad118d) (w 0x37621ebc8a11b86 0x4244634dc3866e 0x25144a44dd990ba 0x1e0a4a2c5290a32)) (q (w 0x12a462e892f0e72 0x3786066851d1b9e 0x378429289451ac9 0x34a616f8d289bc7) (w 0x378e347870f1bc5 0x23be304860b11dd 0x1e0a6f2c337102d 0x14a44a289490c16))) (q (q (w 0x24026f3c68f0e1e 0x18243c14de98c22 0x49c3e44deb8f02 0x222440288e5120a) (w 0x2f8c3a34ded90b6 0x2f5c48589570686 0x255e2ac8387181e 0x2fa2142c1c10509)) (q (w 0x37a44784be386f6 0x154c2b04be991de 0x37be30588d89bd3 0x227a6f8c60911f9) (w 0x18444764d839b06 0x295c2c94df391f6 0x37d61c3848e94af 0x1a1e3e086871179))))) (q (q (q (q (w 0x122c24883a1097d 0x37e61c3895e9bef 0x33ba5c1c3851705 0x2afa5e3cbc70a82) (w 0x37941b14dfb890a 0x3046544dfd833a 0x3dc23280a89953 0x2a60608ced0916)) (q (w 0x37b63e481651bd9 0x220446b81270f81 0x37fe42988f30ffa 0x1fec43f81270f7d) (w 0x71461a89f10a8e 0x24c43dd454784e2 0x7bc2b147fb95da 0x1efc0e2487f8396))) (q (q (w 0xca40ce83629c03 0x38162cc8c709c07 0x3012703ca831181 0xf846a44c05809e) (w 0x1a9a2dcc5bb0b72 0x30c0ac46a7809e 0x35f400b4d49809e 0x291c5b54d7d81f6)) (q (w 0x23da704c449023a 0x182c3e04e0b8c16 0xeac00c4e0d8f92 0x5621d5c07b0102) (w 0x383e06181550046 0x156a116c22d07d1 0x9542fa43e98aa6 0x17d646c8c328ab7)))) (q (q (q (w 0x1d7a4e2c1891389 0x152c393475f84f2 0x6de0db85f28a97 0x36921e8c54d07a1) (w 0x594093454d82c2 0x74e0df81d2824f 0x1d120dbc54f036d 0x5f435245f38626)) (q (w 0x1c9e0b28da68d4b 0x1d52111c2230389 0x6043c747458ad6 0x18343c14da58ed6) (w 0x184c3f447738ee6 0x4143e547db8fb6 0x384630488d09b4f 0xc9466d4e1391a6))) (q (q (w 0xcd469f4e15864e 0x38661158cd89c2f 0x332a507c1c7141d 0x12644274e1b839a) (w 0x37b43f5484b9096 0x1ddc6d987de9bdb 0x17c66e4db39662 0x213c28c876a9c3b)) (q (w 0x15bc2b6894c9c3f 0x22f42f88cfa929b 0xc645e084e90c6a 0x1dec63888ca9c43) (w 0x6740d081a50f3e 0x38844d68c2a834b 0x15c44da81bc935b 0x27a42e1899b0c3e)))))) (q (q (q (q (q (w 0x93c38a871114a2 0x1dec4a489450492 0x26b43e081a50342 0x22043fe88cb124e) (w 0x6960ae860b11ae 0x1cfc5e189bd1bc1 0x964547876719b6 0x24142cc824304a6)) (q (w 0x92647e8783082a 0x271c17b871d1049 0x7045ca424f928e 0x300c0f489568e3b) (w 0x40417b473f97ae 0x43c0aa47678632 0x25264c88378928b 0x161a4abc2591ac1))) (q (q (w 0xf5c387857b143e 0xf5e7088cb718b2 0x24bc4608c591621 0x32841eb8857119e) (w 0x15ee34c843087af 0x2b5c2c3c7351671 0x1d1442949918892 0x215a3a2c85b10ae)) (q (w 0x212c42d499b9c3e 0x10e44e48c849097 0x26d608289ad89ca 0x1462588c1051909) (w 0x7ec0e24b9582de 0xc941938d269857 0x9fc37b81c7140e 0x2f1c6944c718c9e)))) (q (q (q (w 0x193c13f8c7106ae 0x30ca5e3c21917d2 0x73415f8d6104f2 0x32ec0fd8c2098e3) (w 0x1544638835d06ae 0x8643298bc70bee 0x17d43058cda978f 0x308612c82530beb)) (q (w 0x1dac6e48da50e89 0x1dec702879e8e8b 0x182c47988eb11da 0x922638c25f0486) (w 0x23dc3c187a71baa 0x383c6108d8718e2 0xd8432785411236 0x2fa4329821904be))) (q (q (w 0x94c13d85f48493 0x2b1c62c45f584b2 0x33443aa4c218806 0x31c647f87851b9e) (w 0x295e1e38a57158d 0x32ee22483c91bb9 0xf4c65d898f1189 0x295c3a28c711b22)) (q (w 0x8c466c8c211bae 0x33b415f80ab046a 0x246c70785f50582 0x94c12f8be90492) (w 0x194c327824306c2 0x1aca124cbc70432 0x294411e85c30b2e 0x15ac20a871503fa))))) (q (q (q (q (w 0x214c3b5899b186a 0x16da2b5c85110ae 0x17c1c58445074a 0x8f4247848b033a) (w 0x15ac0fe84931b92 0xaf40ae8655186a 0x32740e386531236 0x9241b18be904f6)) (q (w 0x8f22b5c219178e 0x17c1fe85b7805a 0x6922fac40318b2 0x2a246ff85e7033a) (w 0x1acc02f8d910b2e 0x35040fe823d00b6 0x182c47988d911da 0x9c40ae86550ad6))) (q (q (w 0x32740e3891b057a 0x2fa45e3836304f6 0x194c10c82490c9e 0x1ce44a1897c834b) (w 0x16c5b587eb118a 0x7f411e8c370086 0x23f442d878319b6 0x246c0d288e7120a)) (q (w 0x9ec64e81c7057a 0x57410c8bc70ca6 0x193c5f4824906c6 0x2efc1e48540834b) (w 0xf4c07f88bd151a 0x3644479892715ce 0x2a322b5c96f0c16 0x2efc08b85410792)))) (q (q (q (w 0x216c3f583d3118a 0x6ac2fa856b120a 0x2ac48d8ced0186 0x195432981a50582) (w 0xd8c0ae8219178e 0x6963278be90492 0x9ec2ad8547187d 0xb040d380c68357)) (q (w 0x65464e81c70356 0x5745f481a50342 0x8645e3824906c6 0x1fec6c845478c9e) (w 0x374c38d869912de 0x316c2f784870802 0x82468f802d0a82 0x2ac2a38051047a))) (q (q (w 0x32740e381ab0582 0x6940d08195034e 0x9241b1815d17d2 0x2f1c10c86530c9e) (w 0x6960e38c9c8343 0x71c64f87790389 0x8f461b8c688357 0x19b445642499a3e)) (q (w 0x1c4447988bd0a8f 0x14a43058d910e36 0x32a449a456b92de 0x193c2b584930952) (w 0xd6c707830b178e 0x32740e386530bea 0xd6448d8be90492 0x1c422b5c2190342)))))))))) (q (w 0x1fac39c871b0a8e 0x241447e885b0f06 0x2fa4124856b118a 0xc2c5e386530c9e) (w 0x246c707821906b2 0x2a3c1a106b6 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1805979736741134342),(5,12215115830),(6,114363102478511),(7,4464548965583463874585),(43,932332544577454225),(50,111526358554691710335696904),(72,52174511276858908223245567086349860904),(73,205517995937372218446829543430),(76,1026924631440031901),(77,309519165923712737481087778833),(78,123615100291544634567647238),(79,114859759342597481028821024),(84,65289927187904618030137497),(100,8301998703555919470743),(105,212523165492200682788326650029407069528578917757329434),(106,37781330205425513064038426),(107,1026944424931295389),(119,64987511270063823201181838),(131,29319808829428677921341469),(134,871582329921136333856434470944),(147,2535548817783202240660741470543901),(208,8486371572000918790241),(210,100617126535337),(213,2152279195537339033276186739915383261887209505),(218,282280554095039643588122443794),(219,37783396502000237560561704),(222,14905419600110310195234),(231,1040455772025569454),(232,76171366576262230496919726),(233,1035927981665935533),(251,163831125213227),(252,163834346438699),(256,1139539913509134509),(257,1040418382992457758),(267,819708462857895969),(268,174),(270,11806208973589042167833),(273,1067478468093370536),(278,138554573168781),(283,833262149740863630),(292,1094495120404119727),(295,8377239354492949303023205873852442),(307,72845455256526777952116878),(309,8892141388778314014750),(310,8855301948225745174700),(313,851283146058317978),(315,11289920813158069854226),(321,8929093429220057890970),(322,8929264565456276480169),(328,1013428126947156118),(329,102816485294234),(331,128150416794022560659816468),(335,1103507265045233832),(341,8412710713539419504797),(344,86742825904327642453377050),(365,1292566082363932698),(397,1753174),(400,819748601811025974),(416,5111771392894694571468327620935828),(417,131957033410728),(418,9298023808193931870364),(426,819754099772031030),(438,129207382007967),(439,14499591248083033849922),(446,100067437764751),(447,12027736550504451858438),(449,788217906391629969),(462,127006881423459),(467,1094495120404390089),(469,53198934889711963091353740),(476,1058460275534569670),(478,1085496717980950733),(486,1094504467595583690),(487,1630361895557636173),(488,307042076882487431396084695084),(489,309514329630138465305336471574),(491,56998100620850343209504181867612868967976120122324046909632046474469757337614),(494,129207784546474),(500,1094502817254269082),(503,8375686603409345339544),(527,1562782060006162458),(528,4237577169922119083631047376055497164277112866),(533,1085492868750647441),(536,10552217703737335218207),(539,1080987069898670224),(540,12987016787981905813536),(543,1094503917571219669),(544,12470512451469814947858),(550,8929210537655118815386),(557,871610736541905742518072639502),(558,264946977058585738679398146062),(561,133605831123122),(564,1085463728873414798),(567,1058466322915647630),(568,9335146994218279608473),(573,29319845736439718850330655),(582,129207382007965),(590,123155503587415),(593,113813011087535),(597,119861331804371),(604,1026944424662892697),(605,104576031414278396255133725),(631,2170445636063934371261629612638225),(632,1035927981598785678),(633,2515266406971510306941989988876316),(651,1135030266232520860),(652,12987016787981636993041),(656,990912325283471514),(661,8412728729038447386839),(666,133605763907758),(670,194621209362531),(672,15705358563),(673,16242229475),(674,16242262243),(675,69520355899816575847112736),(676,16443400371),(677,297137347494716228791800496162),(678,34156102417216046910119953),(685,11745468561),(697,129204428857486),(698,13282196222757367775272),(701,15975560461407943393311),(702,1080992019110232231),(703,131957033337000),(707,1135040711928553682),(719,626471110756056187590441271496),(720,1085463728604979342),(722,129207784308911),(723,1139544311555875029),(724,1139541005906608234),(726,1085496717980573866),(729,114363102478507),(730,827042477460455760500823244872),(731,111612242813070),(732,76171182140358783877128334),(733,1135039063399415980),(734,130307833077937),(735,1135039063399170220),(741,1013423729169260689),(748,940907276197746886020248076348),(754,16443482301),(761,37782916774043986778587184),(762,8855229885131933884497),(763,1080990919330029743),(764,36272091640008665855344691),(765,13724936101522781667380),(767,123159664853081),(768,6863017556719449718934),(769,138554908754132),(770,1032515441575152628765896966170),(771,138554908508340),(782,15053083658781287170102),(789,7708187196958688130282974519984208),(790,1020099166546597742856454406176),(803,3579064710499651502097),(812,1751936541212688390),(813,120410483581073),(814,1769950939722170374),(815,702640713217089569),(816,14315123789751604543522),(817,1823994135250616326),(818,1842008533760098310),(819,15089887040847405711394),(820,3023169),(821,3514655),(822,3547451),(823,37782916774058281973399612),(825,3186959),(826,3481873),(827,124806650757288),(828,1040449725382910154),(832,3449113),(833,3547417),(834,1982678),(835,4665493997848883160966842890313750),(836,3416349),(837,3514653),(838,3547421),(839,3383583),(843,36269877760486248263516184),(844,3547423),(845,14499591230488700059682),(846,32040223802813787805122594),(847,14794739135668052885538),(848,1044962122311000233),(849,3187015),(850,4612122915974116999197),(851,111611168940177),(853,3350827),(854,3186995),(858,3219811),(859,14647165200672710262850),(861,129758143275051),(862,3416379),(865,3121467),(866,3350845),(867,2842959),(870,12214255646),(873,3547457),(874,972895730301067417),(875,12765583798204147130397),(876,14942313105852063088706),(877,11585118278274758623261),(878,102266997989527),(879,15052993570294320398402),(880,8966104026902922125513),(883,11806208973589243494429),(884,3023183),(886,3481935),(887,4612172457219889520669),(889,282280555275775397087943393298),(891,1094477526137757862),(893,3383639),(896,2842945),(897,2842911),(899,3514715),(901,120960977551517),(902,109411771653769707727052827),(907,1855536378965327952),(908,34156139261156903793066016),(910,8929061902373466005673),(915,3579078221848289452046),(916,2974017),(917,3416427),(918,32342381650910976496189482),(921,1040432130981044275),(922,133605831188693),(924,106390084321065885076029457),(925,127008023118031),(926,24181431311140196295327758),(927,8929305122594753274063),(931,8929264583050610270409),(932,113811266068650),(933,3449209),(934,1013412731167154318),(935,104576695564619044209549341),(936,15975290227836303171606),(938,34155991763778151360233489),(939,544757696257672149703024877708),(941,37783396411922745173442592),(943,8966135536155247419546),(947,11585118260681968443421),(953,14362476560),(971,1013430326238879898),(988,14362574876),(999,869298644481982494),(1005,133055269552158),(1015,1040450275608436886),(1019,129206509240495),(1021,86446239585456102966550550),(1024,594245071879327059109264850984),(1028,113812742340767),(1031,29319845736440270149992480),(1032,13577312602188029632529),(1034,1094498968896454834),(1035,8412584596255030968477),(1036,1094478076094881962),(1037,120410416423054),(1038,86441553801713007995387935),(1042,12765561280206010277917),(1047,34155733468823776722681870),(1061,1008923976758140986),(1087,1040455771018895529),(1094,14362984526),(1105,14631485530),(1106,96768768655375),(1107,14351864157160289329175),(1108,708154901664426648692720926751),(1109,72543814313632103021019278),(1110,8458542304514273450104985848602655),(1111,16107880560),(1112,9298253512116161364118),(1113,104576031414278396255363103),(1114,2434136767347830231678982132613144),(1135,1010189298781447905144931418178),(1143,16242229369),(1155,1094495120471548102),(1156,1139544311555612853),(1157,8855477612254001307846),(1158,12322934001327489499206),(1159,100954161383896490955063366),(1160,74055672541911589154381974),(1161,131956831363184),(1162,16108011632),(1163,125359158403281),(1164,113813011112078),(1165,1884374),(1166,113811198918825),(1167,1884342),(1168,120410483581070),(1169,2629919),(1170,1445673074652561430),(1171,1035951069798907993),(1172,133605428519127),(1173,1292568831210160160),(1174,19647258394216945615585302),(1175,1080987066072694873),(1176,10551947470165694996502),(1177,708167595791306944670606041110),(1178,126454038732824),(1179,15436873824),(1180,869294795520090166),(1181,1292568830941724704),(1182,8264979067335235330075),(1183,1094503917638443206),(1184,1026940026482163865),(1185,2892063),(1186,87971601817750),(1187,3383611),(1188,69823878770938177635631308),(1189,113811198918822),(1190,18777475348516194467834805788690710562),(1191,34155069322960886986653713),(1192,1035928531555958934),(1193,126458870571104),(1194,100615380738099),(1195,1040437629077020841),(1196,128655075254378),(1197,1094495670428688586),(1198,8523422700980246069390),(1199,8412692695292820635790),(1200,1139536064883155144),(1201,1026937277300465809),(1202,1026937277166215368),(1203,1035945575932575886),(1204,1094495120404332701),(1205,1094478076094898346),(1206,1058439931279917086),(1207,15436562490),(1208,940910601039015841510602686524),(1209,15034138720),(1210,3732416480631746550397719739105311),(1211,12885614656),(1212,126456723087424),(1213,15436791929),(1214,10551947470165694996494),(1215,86441775180659589822799886),(1216,1026942225236975816),(1217,73451099037217024275710150),(1218,1491031),(1219,1753270),(1220,1040440377856114857),(1221,1008911880251637793),(1222,1013406134097330321),(1223,1058470721632542810),(1224,1135040711928537303),(1225,968374535870169230),(1226,1094498968695120022),(1227,11806479192865622130736),(1228,1135040711928258738),(1230,118211527385238),(1231,129758144102575),(1232,132506923163821),(1233,102266998014131),(1234,62871485144761566481203340),(1235,1044962122311065775),(1236,19647258394216945615552526),(1237,1026926830329102489),(1238,279806791223248854756226211866),(1239,968361891486441614),(1240,968361891486449817),(1241,34156139261164601313984526),(1242,279806791223248854758038175773),(1243,932341340871843994),(1244,7121294492848293650486),(1245,138549136580732),(1246,3514721),(1247,129206173704365),(1248,1445708812874547232),(1249,1292586425543950368),(1250,10671595665),(1251,3383643),(1252,2892123),(1253,1103513866007642316),(1254,2580767),(1255,3121499),(1256,29319845686888028321480733),(1257,990912328437964954),(1258,1026944424327389391),(1259,1414228693312036890),(1260,16913186940),(1261,13825917006),(1262,96768768712846),(1263,138550679928919),(1264,1040432131183337622),(1265,9335079442422691348680),(1266,6715330998190666883126),(1267,2892119),(1268,3416445),(1269,123707272953910),(1270,932341891634380959),(1271,14315123807345938333762),(1272,1135006073687965820),(1273,14362820666),(1274,14362591262),(1275,123709622239385),(1276,12215107614),(1277,96218677297307),(1278,6899915550115629490349),(1279,120960977592474),(1280,96218006151322),(1281,133606032556210),(1282,103366643826843),(1283,12617998514),(1284,102816283836559),(1285,66497856833787026402918545),(1286,10671480910),(1287,8670811988390934077609),(1288,102816082550934),(1289,1062978718233223343),(1290,16241918016),(1291,12886392896),(1292,15033876576),(1293,1094504467595583658),(1294,1040432131049119886),(1295,3383631),(1296,76171292834334579537576138),(1297,29319698112943135964528654),(1298,3416411),(1299,1094503917571162290),(1300,2744607),(1301,24181431293125797785845777),(1302,14832607381),(1303,13960339654),(1304,120960977617103),(1305,1044962120432017583),(1306,1040432130981970062),(1307,1040443126635159694),(1308,7896143326083057901743),(1309,1134992872366907451),(1310,8486340029205837258813),(1311,8929061886975671803965),(1312,4237577169922119083631047376055497164277121058),(1313,19647110820264355939139598),(1314,66196252509633430609363084),(1315,16309330130),(1316,102816149790879),(1317,113812004274351),(1318,8486340030308973068315),(1319,72543814295617704243101838),(1320,3481969),(1321,1085492868750647503),(1322,1135030266030686301),(1323,76171182131336742020923534),(1324,1080987070167130256),(1325,3383659),(1326,968361341596418201),(1327,105565532897453),(1328,1040455771153162409),(1329,3121515),(1330,102816753819802),(1331,1445688469694595098),(1332,19647258443769736931311642),(1333,7121222423158889595028),(1334,247607957051759260403119570950),(1335,105563317280823),(1336,1026942225773822109),(1337,103366643802266),(1338,15772434587),(1339,15772434575),(1340,3481963),(1341,103915594293390),(1342,96218677321870),(1343,96218408771726),(1344,1040428282691272873),(1345,14020088508102268911676),(1346,824254950418817166),(1347,68917073721256414755258518),(1348,1035946125889749142),(1349,1013428127551529110),(1350,1094495120404332698),(1351,13577366650333239574576),(1352,1040449725315760270),(1353,13960339611),(1354,869296444452053046),(1355,7084252354570109820987),(1356,96768768606367),(1357,1026942225639637192),(1358,8412710711340798976150),(1359,936862535503962271),(1360,1085485721589465289),(1361,118211594494102),(1362,120410617782426),(1363,8855301946026721869968),(1364,1026944424662982860),(1365,105565532823704),(1366,133605830336563),(1367,1026944424931451080),(1368,1013431422864801934),(1369,129204361674894),(1370,126456253759655),(1371,87971601793169),(1372,1094477526070509718),(1373,1094477526070542490),(1374,123705729695889),(1375,119311374598343),(1376,113812742299790),(1377,12214755382),(1378,1094495120471548054),(1379,129206576603278),(1380,1094498968963555482),(1381,10551947455322220896270),(1382,87971601817742),(1383,1094498968359362743),(1384,27808651491856696322809878),(1385,309504657042854804172140847118),(1386,9298240006267967611082),(1387,14765744338),(1388,11806479192865420607517),(1389,73752592532275843088703636),(1390,34155733486843123370377230),(1391,13356005721448725102666),(1392,109412682498185),(1393,9298253517067185176750),(1394,134702725243050),(1395,29319698112917294823981078),(1396,29319698112917294823981070),(1397,1950094376806318112),(1398,10551803340134145040406),(1399,1040449725517127830),(1400,12765709902292852490266),(1401,1013413832088191132),(1402,1562802403186245664),(1403,29319845736440270149648410),(1404,129206576603281),(1405,936862535235395729),(1406,716156463458951310),(1407,13577348635934797078569),(1408,1099011914909311159),(1409,8486475169637500305608),(1410,29319698112943136233275424),(1411,13577312604388730871887),(1412,8966203116541158547657),(1413,129206509420686),(1414,7453250304037310570638),(1415,1094503914618151066),(1416,104576031414278396255363101),(1417,12987052816778052313120),(1418,1873550777474809888),(1419,824258249557745814),(1420,819742553087795254),(1421,113810125045910),(1422,8486213926217247629345),(1423,124526997282158517313830944),(1424,1094503917571096746),(1425,14020088509750865256508),(1426,532377691032703401500782886926),(1427,87421510336545),(1428,8302025743848535433361),(1429,133603280773303),(1430,1040449725382910157),(1431,37783211944482009621430304),(1432,711654512695975969),(1433,8892389100502855794830),(1434,12765561280205473407007),(1435,37782916796570231252451357),(1436,1135040711928479954),(1437,76171292811814382176207058),(1438,1562802403186180128),(1439,13893165238),(1440,8560329705972183711912),(1441,824256049930616982),(1442,1058470172011749578),(1443,1711489362825216060),(1444,94018982895766),(1445,13577348635934797013040),(1446,127008761258150),(1447,13023964301730452537376),(1448,103916131229862),(1449,100065759207481),(1450,1445699466153213966),(1451,1089973376687325334),(1452,29319845722916825340444701),(1453,1508759207657734176),(1454,29319845686895725909377038),(1455,240188175867049786649616834577),(1456,120410617757883),(1457,1585355586030764112),(1458,69521536631065378811396296),(1459,133606502392039),(1460,15839617250),(1461,8966144560948835467414),(1462,1040450275608510671),(1463,309519165923766794971811274812),(1464,103916332564659),(1465,10551893412126692425745),(1466,1504311682318065678),(1467,129204361674911),(1468,1441253589946597408),(1469,60147454136610015368790030),(1470,309519165923762277076787503121),(1471,11806479192865622130720),(1472,13577744959299411337320),(1473,1040450275608436759),(1474,120960977658069),(1475,1013428124329910414),(1476,9298023808193931911324),(1477,1878069771875745852),(1478,8412701699742960402574),(1479,118761685434451),(1480,34155991687204313848217632),(1481,12765709898993713274909),(1482,12987016787981636984849),(1483,138554908508349),(1484,1094498968359354550),(1485,1089973926376063130),(1486,12765628834750780817487),(1487,12766097217358431739983),(1488,29319845686869884500394006),(1489,1139544311555645621),(1490,972895731106177177),(1491,1139536064882999453),(1492,2744641),(1493,103366643802269),(1494,1414228699687387195),(1495,11806353092076122865689),(1496,777500098112323837167787278395),(1497,96718677800186443045756969),(1498,118761684885575),(1499,8377170021389043374715695199281226),(1500,8929206035155875692742),(1501,11806479192865622065184),(1502,1558361475721682970),(1503,1094498968963571890),(1504,14020088505352482938909),(1505,1094498968963571893),(1506,65288746528717261354746001),(1507,12953542839),(1508,109411734719749163661615131),(1509,7160225445169943149278860122120266),(1510,120960977617053),(1511,8966135553749580988598),(1512,1094478076094898330),(1513,111225787599529900205940815),(1514,53199119357155448965939336),(1515,1044962122311327951),(1516,114363102486726),(1517,1040449725382910150),(1518,1089973926376104090),(1519,8412701696994047139994),(1520,1040432681274695830),(1521,118207566995527),(1522,14020088512500852293692),(1523,65288746582760457151651976),(1524,1982694),(1525,8265136760399987286172),(1526,123616834470152191827386402),(1527,8296297843674519892463142905856032),(1528,282280554205729115229634494482),(1529,114363101986891),(1530,1026942225639629000),(1531,596754805312387332284288794768),(1532,968388282986971311),(1533,58337496812368794716569736),(1534,11806208973588706598929),(1535,1135039063399309484),(1536,1040450824424702118),(1537,1040455773166624934),(1538,120407261962385),(1539,8523422700980582056135),(1540,8523413693780991590574),(1541,129206173646957),(1542,1982551),(1543,125908511481958),(1544,114363102503054),(1545,1135026960918650973),(1546,1044962121573064870),(1547,1067464173972308110),(1548,76171182131347188388020378),(1549,118210788769881),(1550,1139531115805270173),(1551,113808983597131),(1553,13577312602188029493265),(1554,62871706577752443885592712),(1555,8892398125847945208020),(1556,102815075917974),(1557,8412557569709665771688),(1558,554660008826812758685718421535),(1559,12322934001327489499150),(1560,1089970077414260850),(1561,1026926829993599151),(1562,837768498281513018),(1563,96768768688283),(1564,846779546095444138),(1565,846779546095444141),(1566,465521978694990563564387024926),(1567,810742502202261534),(1568,864790096045736000),(1569,132504036835392),(1570,132502896615590),(1571,105563787747392),(1572,1040455773099507878),(1573,1094503917571063974),(1574,1094503917638443174),(1575,8375664084311025746090),(1576,101716571013289),(1577,121510666354899),(1578,1135036313881682090),(1579,842269349196808334),(1580,1080977169931051089),(1581,1135026963334570077),(1582,981868288160776281),(1583,1080990916444282979),(1584,12322906976431257542726),(1585,12322906976431257542670),(1586,37782510941183411468107802),(1587,103366643679391),(1589,139101106602048),(1590,1135028616763613340),(1591,8633787863964255625246),(1593,7969961829223346978968),(1594,102816149790865),(1595,1026944424327389329),(1596,1085466478122352670),(1597,5829855740962542395422),(1598,12416573609),(1599,65289410570967669760229521),(1600,6973711533059362496566),(1601,8043492043707663343646),(1602,12765628834750780792858),(1603,990912328639144093),(1604,131957033476281),(1605,9298140884736309698590),(1606,1094503917571219657),(1607,8523233530552564129959),(1608,1135040711928217778),(1609,1080981022584717456),(1610,9298212923638247186507),(1611,1139544312159887575),(1612,72544072590563283458965672),(1613,968374536943952026),(1614,11812593830),(1615,7121294485151041167390),(1616,129203220455454),(1617,128104850071694),(1618,968376736504078478),(1619,9298167934925336166493),(1621,8855364996965891448886),(1622,7121262966551994310710),(1623,65288783476248604570755208),(1624,119861331779735),(1625,73450914556265487358607560),(1626,11812520078),(1627,871585958027251676400140951584),(1628,9298086833846011830353),(1630,37782916841612276182507549),(1631,15772459234),(1632,8486475169637231820950),(1633,15385147569556775731260),(1634,1035945575932321934),(1635,7084252339176946802713),(1636,11812593819),(1637,1080990919329906854),(1638,106113476067358),(1639,788225053955334286),(1641,96218006151325),(1642,824246703410593945),(1643,8265069165717538734161),(1645,98967590600824),(1646,1058472370632253582),(1647,1026941125456511118),(1648,8634098664021563957402),(1649,12765628834200420999194),(1650,13355924648408021327914),(1651,9298023757610624966720),(1652,37783211917454912755327005),(1653,1026926830597660840),(1654,968375087236792473),(1655,9298253512116429856951),(1656,8412728729038313152669),(1657,8412557571359201657000),(1658,8929151952371149840465),(1659,981870489063325789),(1660,111613048217770),(1661,1099011914909573335),(1662,16617053857906804222867422093523476498),(1663,936862534497353898),(1664,9002956961759147999262),(1665,129207314825403),(1666,76171182131344440615600298),(1667,18777373889419200718953653516160606242),(1668,8412710711340798935190),(1669,102816284008621),(1670,7932924197298468274200),(1671,132501755133982),(1672,41875225666782005104206695762565955729),(1673,6936696433977169445009),(1674,1040432681274720431),(1675,10604142622),(1676,1040437628540108969),(1677,126456052301854),(1678,8523364137141049614495),(1679,133605361377451),(1680,8154447287659701821638),(1681,87421376127000),(1682,810742502202212376),(1684,76171292622637906039029932),(1685,927840490828922958),(1686,981870484633411611),(1687,86446239585456102966550542),(1688,8265123242997524987979),(1689,264946977058585753522872246294),(1690,96768768655403),(1691,963853886832238615),(1692,118761685925911),(1693,711654509138894875),(1694,6862891406993494630427),(1695,1008905284121591904),(1696,1035926881885814886),(1697,1099011913835569335),(1698,1085463728873529489),(1699,27808651491857247890653210),(1700,968374535937319057),(1701,6936696433977169379421),(1702,1013416029702013070),(1703,824246703410585745),(1704,129206509232294),(1705,842269349196734606),(1706,9298240006267967332527),(1707,9335061411529963667552),(1708,134702725243035),(1709,1753191),(1710,15369650290),(1711,123315045737123898500644930),(1712,127005875372207),(1713,129758144454826),(1714,9298140877039728304144),(1715,9298194897145512566875),(1716,6936682921528617173085),(1717,309517351944682983435171766286),(1718,8043708243427744768027),(1719,12215091228),(1720,1914091971288039472),(1721,6863008500583537827867),(1722,66498483964537087903039633),(1723,76472675437228434505547921),(1724,584374197137547170308611612812),(1725,66196547657538609962229900),(1726,534850550051491076043279876240),(1727,37782510941182860168790047),(1728,623987670684656130526042914847),(1729,16242032718),(1730,118477903405421912725274630),(1731,1094492919233421465),(1732,7674566196924947480712),(1733,6973711525362110013470),(1734,8855491110951476633678),(1735,65289853400915678606860424),(1736,15436333086),(1737,7600761173241754034209),(1738,7969817691493806317718),(1739,7084252339176946802719),(1740,7084252339178893434944),(1741,104576031436796394391986205),(1742,1026919682966642856),(1743,133053122068510),(1744,15436529779),(1745,32342344752912628957028366),(1747,9297861642867312123931),(1748,14631223386),(1749,10551974491763392094230),(1750,708177872841491411418101317646),(1751,16912924796),(1752,12483739706),(1753,1008893188419747873),(1754,601708681643106455508897849408),(1755,864774697848676383),(1756,711652310518341665),(1757,16107618416),(1758,126456052252696),(1759,711654513232846881),(1760,1080962878159519856),(1761,869295894763380881),(1762,981886981401468955),(1763,981883686357368922),(1764,837753100084912186),(1765,106393072869272050417238048),(1766,56826155070416369027842188),(1768,871585957584286619850033029152),(1769,106394327491067840591265824),(1771,711652313672720417),(1772,9298140900131283918875),(1773,8043649714780571410522),(1775,8154384211972057055372),(1777,5821675550571864904346957267599385),(1778,1026926830597505181),(1779,86749283030412109512638496),(1780,127008962789574),(1781,16241524752),(1782,76169189536171569045053490),(1783,15436914809),(1784,16107069552),(1785,133057014972528),(1786,1040450275608486038),(1787,8265109735504090431638),(1788,69823878775441777262977166),(1789,119310837670039),(1790,68915892990005414580166809),(1792,810742502202245148),(1793,7121285486749087408281),(1795,940906973449409311594649436220),(1796,1094495120403980438),(1797,15704342631),(1798,15436316700),(1799,118209782218911),(1801,16242180192),(1802,869298644482064504),(1803,67706967192906584519057504),(1804,76171182140359338062487722),(1805,8855477611151603654824),(1806,1058472370632253615)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2457767,get4 s2457767 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2457767 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xcd406081ab0589 0x151c6d98dd7066e 0x86432a891b1c1e 0x15ca0d5c1a106b6) (w 0x182c6a0454780a2 0x7c1d58d8719b6 0x2fa42ad8051047a 0xd6c48d8c9d038e)) (q (w 0x6ac10c81a106b2 0x37b20d0c655126e 0x316c1c480c107ae 0xf942bf84d91466) (w 0x164c6d985bf06e2 0x6c01180270272 0x2ddc1048d510086 0x2f1c32a864f1566))) (q (q (w 0x90c13889570156 0xd6412f825306c2 0x30cc13d8545053a 0xafc6b08be10aa2) (w 0x194c10c81cd0bee 0x30cc13d8e130342 0xafc2fb8d610aa2 0x195432981a1039a)) (q (w 0x1c9c70641a18432 0x10c6e68d91131e 0x17d411e8c37045a 0x15042ad81fd133e) (w 0x2a6415b89991a52 0x194c3278c9d0492 0xd7c1ae82df0432 0x246c0d0835705ca)))) (q (q (q (w 0x22a43f541ab97d2 0x92454c81fd118a 0xb7c66d835f06ba 0x1e0c0c08de305c6) (w 0x193c48d82490f4e 0x156c1ae82e50ca6 0x6ac42d8cdb17d2 0xb8c16f8bc70432)) (q (w 0x183418d41ab8342 0x8646b081aa845b 0x195449b81a106ba 0x8640d0835d1ac2) (w 0x36dc6dc87d48343 0xade0c0876c8357 0xb8e42281830f1d 0x1504172c75f1921))) (q (q (w 0x5621abc27f161e 0xd7e0ae80bd00b6 0x2f7a1ebc05515f9 0x68432b456b822e) (w 0x8dc37b45738a3a 0xcc401181c5038e 0x8144b58309065a 0x66c689423784fe)) (q (w 0x25e04b8d688beb 0x1ace08d81150f55 0x1494332841311bd 0x1d1625480ad0a52) (w 0xc6a15bc2b70f21 0x1de624984990916 0x1ecc05e81770f21 0x8c0ae810f02b2))))) (q (q (q (q (w 0x237e6cb87d49153 0x255e02d89931235 0x3043b0499b8432 0x2f1e1218c9c95fb) (w 0x2f7e184827f17d1 0x19cc4f74c21840a 0x1494185809698d3 0x1c3c019834f01b2)) (q (w 0x379c16c86810d92 0x51c3cf86930d1e 0x25e05580c10d0e 0x2ec22980cd1bed) (w 0xc37c867d0882 0x25f4003808f0cca 0x1c6c21e86991262 0x42428e852515ee))) (q (q (w 0x1b7c10e8bee88a7 0x2b9c34784130d92 0x17ec3174681828e 0x1b4c3a58571043a) (w 0x1c6c389874313de 0x2b405787450cb2 0x15c608482d90d02 0x1f42fdc0110389)) (q (w 0x144019819b1aee 0x51c5738de70806 0x35040cd8d768c5f 0xb143aa81c70ef6) (w 0x182c1a982c90c4e 0x1a064bd88ef1b0e 0x66c6bb85fb00f5 0x90c128877b0066)))) (q (q (q (w 0x31a402645fb91b2 0x14a428c840b0826 0x17ec34086d1137a 0x235c4408043000e) (w 0x25ec4778d870c16 0x1442fd86808d0f 0x25f43478de70d92 0x1e7c6c3862f0d0e)) (q (w 0x139426f87c10ae2 0x25c22984dd09c2 0x18c415788bd0212 0x183430488ef12f6) (w 0x236446b88810ffa 0x28f400740978c16 0x30426e85050f3e 0x23642248b6b09ae))) (q (q (w 0x13433986608ae3 0x934123830d000e 0x24c44be843904a2 0x1a643878353069e) (w 0x131c38489c70da6 0x1443bd404d8212 0x1f045c882510bf6 0x13426e851f09ca)) (q (w 0x3046c38779087a 0x25c3128629124e 0x1ff446b8571117a 0x23bc4b7860b1b22) (w 0x14740d0897912f6 0x8642b9899b1842 0x102c5498896812f 0x189c2e4451f8806)))))) (q (q (q (q (q (w 0x90c61b457186a6 0x1b4c52885710ae7 0x17ee294871b0e2a 0x189431485731721) (w 0x25e4305851f0bf6 0x25c01482190342 0x147e0cd8138812f 0x1eaa2fdcd9910c9)) (q (w 0x189e46f817d02e2 0x18be43081710fb1 0x1f8a339c50509ad 0x182c340c86b02e2) (w 0x6840ae8a010d0f 0x1c4e04b86938432 0x43c0be81830f0d 0xd7e343835f1152))) (q (q (w 0x68410c80970e26 0x1d0e009807c8e27 0x244a3a2c311001d 0x1d2e41187138e26) (w 0x23c37947559842 0x1a3c026893308aa 0x1b2416484110826 0xd44083897513a2)) (q (w 0xc443f588e5100a 0x104646284e510b6 0x336c6c381ad0755 0x1e0c0e381fd003e) (w 0x90c1288c9d047a 0x21cc28e87c90822 0x1c6c34c89328823 0x201422985250156)))) (q (q (q (w 0x1fac462885b1112 0x271c1dd8b1e8827 0x11141c084c706f2 0x1f8e245848f087a) (w 0x2ac5688c1f1741 0x239c20984930fc6 0x231442d87eb0212 0xc3c186894c8827)) (q (w 0x1f8e52883510b92 0x14a438d87150da6 0xe041dd859e9153 0x167e1ff83fd158e) (w 0x7140e38c7d0589 0x7f410485411212 0xfdc1bc803b005e 0x2674245848f088a))) (q (q (w 0x199a1fbc05f0b3e 0xd4410e856f061e 0x294436486df0b92 0x1e9c34a868f094e) (w 0xfdc05580c11266 0x222440288a90926 0x23c40d0887311ca 0x167c201899310b6)) (q (w 0x336a1fbc8e700be 0x71c0fe85411212 0x90c64e823d0fee 0x138426f890507ee) (w 0x264c208841309c6 0x21cc47e82af00be 0x246c3aa874b0342 0x23c4308861717d2))))) (q (q (q (q (w 0x2a221fbc713118a 0x1c3c05589c7177a 0x104620584391742 0xed4017820911ed) (w 0xcc21e84cb0762 0x2ac3c189c71512 0x14a457386470e1e 0x1f8c34a456f913e)) (q (w 0x341a2cfc68f0d92 0xe2a3f1c4a7043a 0x66c2478081073e 0xcc3f187a70182) (w 0x167c12182510f06 0x2224402868f0d92 0x227c20588f111ca 0x2b425647e38926))) (q (q (w 0xdbc36f86ff0cca 0x12c247838b071e 0x1f8c499897d0156 0x2224402856f0926) (w 0x185c0d0887311ca 0x137c270840b11e2 0x42420884e50f92 0x326c3f583f7113e)) (q (w 0x1d5442d891b0e96 0x12b638988c511fa 0x25f43c182510b3d 0x137c256804300a2) (w 0x102c084841109c2 0x201446283f7113e 0x23c447e88e51112 0x1d5442d81a110e6)))) (q (q (q (w 0x1d2c48d8c9b0fd6 0x14143e443f78e26 0x2b245d086070202 0x15042058bc319f6) (w 0xf141e484dd113e 0x2dac54684d70156 0x326c3f583f70892 0x23f4473891b17d2)) (q (w 0x1c4c3aa885b0e96 0x324411b882287ef 0x9fc4738b0115ca 0x164c3218656895b) (w 0x1046208889e8adf 0x25ac256856f0a81 0x1c4c0d0851d17d2 0x12b61fb80290056))) (q (q (w 0x100c11e824313a1 0x208c4da889f153e 0x684439810f0f92 0x216c01480230056) (w 0x104423984128adf 0x23dc2b784118fd6 0x23143088be90046 0xabc0d088731236)) (q (w 0x23f41fb80ff095a 0x1b222b7c71311e2 0x90c31d8351049e 0x208c11e85930cae) (w 0x147408787c90622 0xac07f81a110e6 0x104442d80290046 0x23c45f486110ade))))))) (q (q (q (q (q (q (w 0x12b448d802301fe 0x23f40d0887307ee 0x93e38988c5055e 0x2e44066856d1169) (w 0x2ac48882c91556 0x167c45489330926 0x16f4201833d0c92 0x8f45498cdb0486)) (q (w 0x23944448805123a 0xa401181a110e6 0x1046087847310b6 0x132c2b6c6c718c1) (w 0x122c247843d06f6 0x22a449984930156 0x239444488050b3e 0x23141da840b10b6))) (q (q (w 0x24cc3f18ae68adf 0x227c20587eb10b6 0x227c2b9856e8b7b 0x23dc484874b0822) (w 0xa407f88f10a82 0x68443984ad1236 0x138426f84dd11fa 0xfdc27287c9021e)) (q (w 0x93c271890517d2 0x34e2208c713118a 0x22a422289330926 0x16bc20183790b3e) (w 0x20142c98a931232 0xac47388e51112 0x15be42d80290046 0x22a425380ad19f9)))) (q (q (q (w 0x16f46c3840b0f4e 0x71c2b78677113e 0x8f41208243137e 0x2fa420888230b2a) (w 0x1f24482810f0fd6 0x137c27284e109c6 0x222440288c5049e 0xac07f88f111ca)) (q (w 0x246c42d80290046 0x68443983f7095a 0x2b5a127c71311fa 0x112467d89910c7a) (w 0x195a208c54117d2 0x10442ca8543192e 0xac014891b049e 0x93e1fb81a10a3a))) (q (q (w 0x1f243c189c50fd5 0x93c0be818502e2 0x93e0d0871310e6 0x33021fbc18719a9) (w 0x1046227837308be 0x11a222fc02d0b65 0x95c0e244ad80a2 0x167e11e82188adf)) (q (w 0x8f22d7c2050431 0x22f22d9ca7718aa 0x192c17245bd8c16 0x9fc18482070a82) (w 0x93c5f4821905cb 0x10462088a888c2f 0x138c31dc3130eb5 0x182c43588f30c7b))))) (q (q (q (q (w 0x93c0d0864b12de 0x15ec38d46178c2e 0x164a2bdc52508a6 0xf1c3fb800d0ba2) (w 0x9740d2400d8412 0x16ce10485b28ba3 0x8e2363c64b049d 0x16f237fc25d038e)) (q (w 0x112448d46178c2e 0x185e30b8be909ae 0x182c435863b11e5 0xd5c3a5c96f0e27) (w 0x2fa40d0861709ba 0xfe230bc24f0c96 0x8c4b343f994a6 0x192c64847558056))) (q (q (w 0x9fc580802915ca 0x15045f48617049e 0x1d2c6b388bc8fc7 0x93c325874b8c16) (w 0x246a3f1c1a10fc6 0x15043f1864b1322 0x2cca3f1cbe9049e 0x86401580230052)) (q (w 0x1f8c12786170fef 0x6140c187608c2f 0x22a62138af88fc7 0x185a46fc7350a25) (w 0x5ec3b646938d26 0x1a4a0bdc65f0f66 0x86430b81a106be 0x1f840b8886886bf)))) (q (q (q (w 0x1a4e1af88228c2f 0x109c32d48ef92ae 0x1af418988ac8cb7 0x5c402f84129223) (w 0x1e0a209c5db0fd6 0x1a640f98b73095a 0x32141da87091a8e 0x361c65b49138212)) (q (w 0x24442568cdb0e22 0x244c47b82091342 0x360448d8413113e 0x5c415788c509c6) (w 0x241418985d10fd6 0x684439885b0c96 0x336a209c24f06be 0xf2412b85411786))) (q (q (w 0x104c48d8a8d0492 0x1a4c2e88be905ca 0x104e477835f049e 0x1b041a7895505ed) (w 0x9fc4c444ad8da2 0x9040f58c2a8d27 0x47458d48ef847e 0x249e10283089227)) (q (w 0x253661989dd0389 0x105c4ea8445150d 0x113608f844c92ab 0x242a4abc11d13fd) (w 0x46c504490b9bd2 0x2db24bdcca504fe 0x29841424991888a 0xede1db8aa8850b)))))) (q (q (q (q (q (w 0x2bba226c3c50899 0x239c1bc499b8156 0xf0c2a249a18966 0x2b524e8c73f0cf2) (w 0x277639a8b391302 0x209c4ffc40f0135 0x210c416883b0ed2 0x5e43b04a09907a)) (q (w 0x2a7e05f83d6950f 0x1d8a223c44715ad 0x1e1a58fc17502fe 0xc7c5414a87950e) (w 0x2ef660389069667 0x215442b8b3310b9 0x8142784bef8f62 0x30861cf8488983f))) (q (q (w 0xd32634c8e106f1 0x46c55e46698cd2 0x325e51a821898e3 0x2a1a652c2430b3d) (w 0x15b46424a87963e 0x32a653788288adb 0x23e44508c85118d 0x32ee6d388c6996f)) (q (w 0x22fa668c3db0795 0x32dc2638cd99c0e 0x86267ec9e9144a 0x76434f4d079402) (w 0x27c107854f0dea 0x18dc22b84411776 0x166465e4457869e 0x21b443088750a9f)))) (q (q (q (w 0x1a7e43787b310ca 0x1f943d5854f0fcd 0x115a2a7c7dd0fb2 0x33f417b81b3012a) (w 0x27a435e8a3b05f2 0x115e348868f0d92 0x1bd62a78d2d1a5e 0x32f60b681630ec5)) (q (w 0x225a689c109098d 0x344a44bc89f0c16 0x17ca693c9310e06 0x21843ca825105b2) (w 0x363444d8771113e 0x23dc21088f48be7 0x1b243ff88db10da 0x1a3c1b483b513d2))) (q (q (w 0x24c46938ad10d22 0x1db41898a828843 0x1d4c5b9877d0efe 0x344c38489c70d32) (w 0x1084055848b087a 0xc4c00744218212 0x2b460618cc091b7 0x235443a81850a4d)) (q (w 0x1fac46d87889983 0x2242694c7df0faa 0x5c4436462f8c5e 0x5c44324d2f919a) (w 0x15b6084856c9a73 0x231443288db0f31 0x2340da48db916e 0x2ac38384ac9a83))))) (q (q (q (q (w 0x34e669c87dc9acf 0x341a697cd2f0fc9 0x271c6424d07821e 0x2eec6b786c9020a) (w 0x1c063808c849ad3 0x7cc2568ca51ad1 0x351c02180ab0e0e 0xc4c37a8d33166a)) (q (w 0xed434f854f1a76 0x1d4c5418dba8deb 0x57c3ea4d69938e 0x1e1a0afc7b30f22) (w 0x16c10c4d7782d2 0x36360ae8d069b03 0x365e432831319b1 0x32124acc95911ed))) (q (q (w 0x296c4e383b50e1a 0xf9439a851a8e1b 0x32fa6cccb670a7e 0x275c3024cbf8aa2) (w 0xdc41b985129b4b 0x373605f89449b4f 0x3c3ca8dcf830e 0x22444308313113e)) (q (w 0x3756328851709ba 0x26f43078dd111a5 0x2c5a98b7f0da2 0x4a40c38c9b1baf) (w 0x37866e685169bbb 0x37746f08e0f1bad 0x61c6f04ddd8a2e 0x27146ee4de18a2e)))) (q (q (q (w 0x377610c86510a2e 0x13746ee8de111b5 0x5fc3bb4ddd8ca2 0x27143f1c7e30f36) (w 0x1f8a6f1c5171bc2 0x37726f3c15d1b9a 0x33526eec6511bc6 0x12a43c88187021e)) (q (w 0x30c245843d101e 0xed44398867142e 0x37843c84cd590ca 0x285a6f1c8670302) (w 0x5746f1876d1a92 0x37546ee886d19aa 0x3356328851709ba 0x144c1f28b670715))) (q (q (w 0x30c245848f08c2 0x236c6eb8dd59b4e 0x145c4e284dd1bc2 0x379a46dccd50ca2) (w 0x194428b88db138a 0x236c6ea8a1691b7 0x236e329865119aa 0x36bc26280c3171d)) (q (w 0x1e14660870f138e 0x22841da88d51972 0x33043c24b8f938a 0x36ba65cc8d51972) (w 0x13745c788f91baa 0x236c46386510a2e 0x1d6c44f48db8ca6 0x1c0c6424b8f9122)))))))) (q (q (q (q (q (q (q (w 0x335669c88b69983 0x2d9c29f83e511bd 0x275e4eb85ec91bf 0x1b2436589471b49) (w 0x10344e18b729b4b 0x1f7c31e87ea9bab 0x34cc6b38c849baf 0x359e08488cd1432)) (q (w 0xacc38384ad1081 0x34cc6428b7f0156 0x1d6c48888f70d96 0x375c0848b8f1ace) (w 0x99c61f4b8f8626 0xf7c37683f50086 0xdec26285130e0a 0x123c5e2843d08c2))) (q (q (w 0x27e40608d870916 0x145c3f28d29076a 0x2e3c317898b02ba 0x98c6b0426789ba) (w 0x232c6ebc2191a53 0x5c44698a190c16 0x13745c7898b04ce 0x37546eb876c84cf)) (q (w 0x8625c7c10910ce 0x37765e281c50ab6 0x262c0d580c11b0e 0x182c4358b8f02ba) (w 0x219c3ea8873142e 0x1374133886910c2 0x42420f8d1284cf 0x2e3e1898d91083f)))) (q (q (q (w 0x2e3c4bcc97910e5 0xf941ed859303e6 0x2c0c21e84610a26 0x369c26e826711be) (w 0x2312133c65111b6 0x22dc4328d390c76 0x236c32884dd04ce 0x161e29d858684cf)) (q (w 0x1d2a133c65304cd 0x98c4828daf143a 0x1a646d680430432 0x1e141788cb70e12) (w 0x42443a81711baa 0x235445087ed118e 0x182c482463b89ba 0x18ec46f8a1d91e6))) (q (q (w 0x194c13388db0ca2 0x2184189897084cf 0x64c0cb85f28c77 0x227c307882d1c1e) (w 0x27fc3c145f38fb2 0x36ec504860f11ee 0x383a46dc2f1142e 0x236e46d89718a62)) (q (w 0x1df4504cd691909 0x2e3e189810502f2 0x25624a4ca471291 0x142c4a4843d16de) (w 0xc4c5c78d6f0a0e 0x5747078a171b76 0x137413385f311b6 0x141c2858c0691b7))))) (q (q (q (q (w 0x10f46b78a470912 0xed42cc8b6f0dde 0x285c6dd831312b2 0x65c7074b8f89ba) (w 0x17cc5c788db180f 0x252246dc26709ba 0x142c1898b6f087a 0x1f9c3ea87e50a0e)) (q (w 0x13742f988db0a9e 0xa24303454f84ce 0x10f42f681b508d6 0x344c0fa8271012a) (w 0x271c5d982f905ee 0x1d743a986d30cda 0x227c31d83130c1e 0x224c44d889910c2))) (q (q (w 0x17ce08485db09ba 0x115c5b986f50ef9 0x4240a285db197a 0x5b40b48afc88af) (w 0xe3c1c28421091e 0x17c42f5855106f2 0x1d4c17b863704e2 0x344c38489c70cda)) (q (w 0x141c2858949087a 0x99c26e847308ae 0x2692210c3130212 0x19dc00f8a331b0e) (w 0x14412d8a350afe 0x14bc2988c9d0ab6 0x31b410c85f7039a 0x5340218c9688af)))) (q (q (q (w 0x35c1c2848f0156 0x9c42f885eb0aa2 0x19b43a982f70c6e 0x1c244e381f30d22) (w 0x10f4689841f19fa 0x115c283850b1292 0x99c26e83130842 0x75c70d44218212)) (q (w 0xc5c29d81b70432 0x1d4c5b785850c66 0x1c144e3843d14f2 0xed42cc8c851292) (w 0x21cc43685070a16 0x2e3c210869f10de 0x15642a781090be6 0x2b420ebc26709ba))) (q (q (w 0x6344a2442198da 0x18da210c0c30842 0x25e222bc2f7155a 0x19b43a984570626) (w 0x4246898709138e 0x247c21084579b22 0x150439a8b39087a 0xb0a0ebc4dd03ae)) (q (w 0x86416480ab039a 0x58c56c8aed04e2 0xc4c69687bb05ee 0x5a416c8b7e8587) (w 0xe1424780c10f32 0x25c43ee82c301ae 0x19b46d4860b117a 0x23143ae86d30d32)))))) (q (q (q (q (q (w 0x75c45d88651b2e 0x31820ebc26709ba 0x1d4c2448a1f06f6 0x102c5b78a83087a) (w 0xb0e50c8dbb12b2 0x27e44ac8d691165 0x99c0eb86568a9f 0x276a2f9c65503af)) (q (w 0x20142a546078342 0x2a3c1cc81dd0c56 0x1cdc3a985230b86 0x15642cc870d0e1e) (w 0x256418a83170816 0xb0c50c891f1b76 0x13742f986070342 0x36a20eec1d704ce))) (q (q (w 0x75e0eb81dd0342 0x77621e83b10cdd 0x58c674862316fd 0x10843848ca10da6) (w 0x1f04435843d104a 0x31b46cc8b03123e 0xb0e0eb860b09ba 0x776510859703b9)) (q (w 0x23b41898b671676 0xc5626e88e110de 0x13745b381dd1291 0x30458e893083bb) (w 0x131c21e848b0156 0x1d743a98699138e 0x1ff444088d71482 0x4246d2886b0212)))) (q (q (q (w 0x35c210838f1942 0x13740ee891f11b2 0xb0c283850b062a 0xc5613381d70c16) (w 0x123c0e182bd1921 0x14fc1c285bf169a 0x285c43580d716ce 0x142c18a831310d2)) (q (w 0x99c0eb860b0586 0x76406786968387 0x4945dd809f0b46 0x58c5e087fb16fe) (w 0x1fac34c868d0ea6 0x20942108709138e 0x41421e82af1b4a 0x36643e48b03123e))) (q (q (w 0x23f40eb84dd18da 0x70c439831304ce 0x1b043358930813f 0x9c43d382f702d2) (w 0x122c2f680ab0182 0x7646a040cf8212 0xb0e5bf8bbb1262 0x28b409a8255045d)) (q (w 0x3d45f38cdb12a2 0x1e9c0608013178a 0x5740b681690f06 0xbdc138828d0586) (w 0x1c240f986990cda 0x33c21e8d13083e 0x35c47285db0be2 0x4246d282af11ce))))) (q (q (q (q (w 0x1322067c4dd0626 0x19b44e382f90d76 0x33c31b875d0ea6 0xc4c26e85970b46) (w 0x5a43d340cf8212 0x122c05580c11262 0x1a644e384c7087a 0x33c31c875d0ea6)) (q (w 0x247c21087eb0212 0x27c283850b03ba 0x70c47e88730626 0x27e0eb826709ba) (w 0x5743408d490ef5 0x232c435874b030a 0x33e178891f0c16 0x24440b887110871))) (q (q (w 0x21cc48f8ad10fd6 0x33c469889f11fa 0x137404f8da711be 0x195404fc1d704ce) (w 0x70e0d0891e819f 0x27c06781dd91be 0x73410c409f83ae 0x22f44ee8b4d019f)) (q (w 0x22ec4c78da90c16 0x99c0eb809f118a 0x2f4c1bd839c813f 0x296c5288c610b0a) (w 0x102c3a98759143e 0x75e1da8a830b32 0xa3654189cf1909 0x1a44161c6bd1159)))) (q (q (q (w 0xc5e63787e6862b 0x26ec055814d0fd9 0x73451a82c70086 0xbdc10c82711b5e) (w 0x351c34c866d03e6 0x23e465b83b50e12 0x13746cc8cbb1476 0xe7604f88a1118e)) (q (w 0x1ea43f681691a4d 0x36bc05580c10186 0x25241c2843d091e 0xe74283850b01ae) (w 0x27c46388e909ba 0x5c459e8b34873b 0xd4c1658842883f 0x94410c86d31936))) (q (q (w 0x2d8c3d487850e36 0x43c0ae81870312 0x23e41da841f0fda 0x231c46a88a10816) (w 0x54c05f87a88597 0x32e421c804f0306 0x43c1658bb70e1e 0x23e41da841f0fda)) (q (w 0x145c46a88df0816 0x231c45084dd073a 0x99c04f88ff10ea 0xb2e32a809f143a) (w 0x1e146e781810f51 0x3046d7439d938a 0x5ac1bd87a9091e 0x10e41ce87ed0ada))))))) (q (q (q (q (q (q (w 0x23e41da8bb70e1e 0x145c46a88df0816 0x23fc46384dd0596 0x287404f88a104ce) (w 0x58c6bb409f813e 0xb2e296809e84cf 0x22446e7862f0eb5 0xe7644f88610626)) (q (w 0x1f7a210c5e7058d 0x15b6189875b1ace 0x34d22d1c2171431 0x8646a381cd04c6) (w 0x1f7c4668109076a 0x17ce5f082188b87 0x5c4135808301e2 0x168c0608d870b86))) (q (q (w 0xc4c2b6815d1316 0x30b2135c60f0cae 0x14945f0826301e2 0x271c3b6870f0432) (w 0x4240608b350c8e 0x21b43ea8829076a 0x124c307826b10ce 0x5c458a426b8cae)) (q (w 0x21cc46987eb1222 0x124c6e7826b0adb 0xf7c28b84dd073a 0x12fc46f851307ce) (w 0x27c1658da708ce 0x373c69c875a84d7 0x231443288b70626 0x145c26e84bf04d6)))) (q (q (q (w 0xb2c04f84671b4e 0xe760c3894484d7 0xe761ce854108ad 0xe741f3c5bd1189) (w 0x150459c843d1962 0x2d242c9439d897e 0x119c25f80bf030e 0x254c343871288af)) (q (w 0x124c26e84570ada 0xe741f383db07ca 0x144c6d3851709ba 0x9ac165809f08ce) (w 0xe765ce87e484d7 0x30c4c9812902b1 0x15b60d08a1888af 0x9aa2d1c19d1b99))) (q (q (w 0x194c13545c38c0e 0x102c38687168c0f 0x36ec4ac854f0b32 0x168c0d085c30c0e) (w 0x15b46d38467097e 0x124c165851704d6 0x6846d484dd013e 0x102c460454f84d6)) (q (w 0x7742a745a3911e 0x2b7a0eec26b0596 0x182c479426b876a 0x5c457a8b348a9f) (w 0x170c6e787ec8b87 0x21d445088f9076a 0x153a2e1c8c711aa 0x12fc48285c311be))))) (q (q (q (q (w 0x369c28b849309ba 0xb2c0ee809f08ce 0x7740d08dae813f 0x30c5cc409f813e) (w 0x182c3e441dd8916 0x1f62165ca3d0622 0x23aa2e1c88f1a4e 0x5b43b846079c16)) (q (w 0x27a31dc8610fb2 0x2c444ac46478c9a 0x1a1e4e38da91ade 0x286450b817d1add) (w 0x123c0218b7a8d1b 0x181c0618457076a 0x115e1f384dd123e 0x28d234fc64b013d))) (q (q (w 0x28344ed8c9b0052 0x26d450c46bb8432 0x1bd66dd8d6f12b2 0x10860e684210bed) (w 0x219c3de83110959 0x271c383870f1ba6 0x13c4c980ff098e 0x122c707843d0362)) (q (w 0x21ba386c6f50186 0x1c4e43687b3136a 0x1bd438bc4210431 0x1aec3868ba5017e) (w 0x2e9405f87168d77 0xc4400787991b52 0x231443287bb116e 0x383c34646bb8d76)))) (q (q (q (w 0x1aee35d870d82ba 0x14541b88ad1123d 0x137435d85410b4e 0x1aee34f8647013e) (w 0xe1424780c313b5 0x10e23a5c895174e 0x256450c83b51796 0x30c38b47fd9b76)) (q (w 0x143c4a484dd0ffa 0x183c3d347178a22 0x123c05f89e51133 0x1bb4291890d06f6) (w 0x13145db87050e1e 0x286420583b50306 0x383c6dd8a1712b2 0x10f426e871702ba))) (q (q (w 0x1d2c288850f1292 0x123c0618da88e2f 0x1c5c45d8ba7070a 0x27c35d869f0c8e) (w 0x1aec22b88968e2f 0x1c5c2a081dd087a 0x18a402641dd85e2 0x304245843d08a6)) (q (w 0x3c4ed860f0f2a 0x1f64317889b0622 0x1fd4430889f0f6e 0x11cc448889310ee) (w 0xc446b3404d8bb6 0x114e43387bd0fbe 0x1f0c47b87450f41 0x374c38789c7190a)))))) (q (q (q (q (q (w 0xc44314834e88af 0x1c3c21c87c511fa 0x2bdc38489c70da6 0x304245843d098e) (w 0x1bd4229871308ae 0x58c3ef44539a76 0x115e31388670f7a 0x13622b84530099)) (q (w 0x26f405584ad1b51 0x34b420584391742 0x22dc3ee88c10622 0x13444788650f76) (w 0x191c26e869f08ae 0x2e0c699404d83ba 0x224446687df174e 0x2e9a229c4dd1192))) (q (q (w 0x137444a85c31706 0xe76689839c8b87 0x10e406087ef18d1 0xe744e3870f1ba6) (w 0x10f422985c30ffa 0x27c288850f1292 0x2434476439d89ba 0xdec487860b1196)) (q (w 0x2ac382848f0dda 0x4241da8d33190a 0xe7444b8d910c0e 0x1b543cd439d89ba) (w 0x1f7c5d38169070a 0x114e4648a1910ce 0x3044fc8171142d 0x6ac5d38385091e)))) (q (q (q (w 0x24da229c4530c2e 0x143e6c8897902e2 0x191c04f839d08a6 0x13634f804d03ba) (w 0x90c1cecd610431 0x294445e857108a7 0x1c546d4860b0da6 0x34e420584390e36)) (q (w 0x231443288b71182 0x77434f804d111e 0x12b2026c4dd0c8e 0x3c38387890182) (w 0x1f944fc8311190a 0x34ec3d587d50fd6 0x170e519821883bb 0xb2a313c64116cd))) (q (q (w 0x169c28a42cb85e2 0x169e5b3853f07ca 0x1982323c37117d5 0x37bc47342d385a6) (w 0x1b1e363891e8d77 0x27c313864d126d 0x189c3634713809a 0x13604f804d0e26)) (q (w 0xade3f182b710cd 0x13604f864f0099 0x1c3a363cd9310c1 0x1a344ed85250d0e) (w 0x1b4c121834c8d0f 0x1c240f982c90472 0x32146a38be1039a 0xc4410c80c11196))))) (q (q (q (q (w 0x12fc3058d31020a 0x224443387bd1432 0x137432388d3119a 0x1c4e026852d08ce) (w 0xc4429289bd0959 0x21846b687b70d8e 0x181c5cf8a888d8f 0x108402d80ee8e2f)) (q (w 0x1c3c4e3871717c2 0x124c1eb8c590a46 0x1ffc2bd40ef8182 0x1c3c1b489c7190a) (w 0x34ec2928af703ba 0x176c23980ef08ae 0x1a1c06086c7055e 0x137438982190926))) (q (q (w 0x119c32384bf0d3e 0x247a077c04d0a5a 0x169c49b81dd849e 0x27c296869f01de) (w 0x2f8404b40ef809a 0xb2416688310182 0x1c6c10c86d3069e 0x23040be83110a4a)) (q (w 0x231443288b70f76 0x14b432384bf01de 0x134233849309ba 0x170c46540978d3e) (w 0xe844698a190c16 0x1344648ba7075a 0x3be04f80970a1a 0x197429e81b30b15)))) (q (q (q (w 0x24371810b0d6a 0x24342da8c8506ca 0x1c3c50f89c714b6 0xed42058add0a46) (w 0x25644ed8dbb0ab2 0x28cc1274009923e 0xeb41d080090432 0x137423984bf071e)) (q (w 0x2623384930bb6 0x291c35d84811215 0x13400489410aa2 0x25c288850d0d3e) (w 0x772004c0ef013e 0x42e23384bf191a 0x25042aa8b670d75 0x13407780090216))) (q (q (w 0x25c288850d0d3e 0x28cc6d44009813e 0xe8430588bd0432 0x22ec4628ba7075a) (w 0x13404f80970012 0x1365a983528013 0x2604f864f0011 0x25e580827f03a1)) (q (w 0x1dac04fc10309dd 0x212442a87b10fa6 0x42e328851681df 0x2ce40e8c53b04d5) (w 0x1d4c21e81dd94b6 0x215c18f8bef16de 0x215442e87b1108a 0x2ccc6b7438f9092))))))))) (q (q (q (q (q (q (q (q (w 0x27a46d789591b76 0x285c5a9834f0d96 0x5e463887608843 0x2af458f44ef82ea) (w 0x51427787870d66 0x1e240ba87aa89df 0x148e2778a168a23 0x57e0af82670a21)) (q (w 0x383c210830b18cd 0x35bc18f8dae84cf 0x137450b84210a23 0x342c5a88af28843) (w 0x9fc29a8a07039a 0x42c1c78c6d0842 0x15ee28b84dd0012 0xd5c5808d591921))) (q (q (w 0x15ec2a0842104fe 0x1374004810b071e 0x1db46a4852286af 0x13bc3c887b302e6) (w 0x145c298835702be 0x1374004810b071e 0x108605f8c2886af 0x14c428b41938326)) (q (w 0x36bc504895889df 0x40c6b7457b93b6 0x285c28889f90af6 0x22c22bdc4dd0a23) (w 0x304163848f0abe 0x64c25a857b04fe 0x33bc054457b8a2e 0x13bc2bd8541123e)))) (q (q (q (w 0x241c78357096a 0xd5e26e85170216 0x285c6b7816313f1 0x9ac5318b32871f) (w 0x21743d8884510ae 0x31ca2bdc84910aa 0x64c288426784ce 0x2e94291419384ce)) (q (w 0x350c2778193071e 0x1cd4257853b0af6 0x42c1ab846108d6 0x64e28b800909ba) (w 0x25ba133c46116c9 0xd5e0c98d990012 0xd5c1c7ca130a69 0x99c28d83e507b6))) (q (q (w 0x31b428b81931b32 0x1f2c0b188748327 0x14461218d6086af 0x31b429a83511b52) (w 0x33643ae86d30a2e 0x219446387bb063e 0x10843cc452389ba 0x10860b181750fba)) (q (w 0x13bc21085230b79 0x2314004884d0216 0x42e0c988650f76 0x146c1f283db071d) (w 0x21340858d9904ce 0x145c63680090326 0xba085c5170caa 0x183c005419380b6))))) (q (q (q (q (w 0x64c1028c9b10b6 0x4a466880090432 0x30aa094c10b0262 0x10345af413184fa) (w 0x17446c3856e8327 0x2eac4288db11ac2 0x35846d841af835e 0x240d782631756)) (q (w 0x4a408586510266 0x11c04941298432 0x271c1f884c5190a 0x1034293870f143e) (w 0x27143b54047876a 0x1fcc0918145008e 0x34a46d84093908e 0x24c3e981930ed6))) (q (q (w 0xed4328884f09ba 0x2a7c3b5409390aa 0xb8c0b881850fa6 0x2124422884f0126) (w 0x24e004810b0ca2 0x1d92088c1111401 0x1f943eb87cd008e 0x64c1da8958808f)) (q (w 0x1e0c30787688267 0x276c0238133035f 0x4c418240479432 0x13740234131860e) (w 0x4a404981110246 0x11e004810b0ca2 0x1bdc06083ef19dd 0x4ce13f81cd058e)))) (q (q (q (w 0x3272023c093008e 0x1d6c69f42678392 0x99c4f88cdb1882 0xcbc195830b09ba) (w 0x194402382631756 0x34fa023c10b0126 0xcbc13381c50c2e 0x262c1318bab0656)) (q (w 0x4a40498111008e 0x36a2023c10b0ca2 0x2442680938266 0x522023c219008e) (w 0x11c48f41299982 0x99c08a82e484cf 0x11c004810b12de 0x25bc04b891e84cf))) (q (q (w 0x150439a800904ce 0x6da023c653008e 0x1d4c135863315fe 0x1c144e38a5114f2) (w 0xed45b784c5063a 0x33c44a440978b32 0x2f4a0dbc5070a16 0x26f439b87530c56)) (q (w 0x102c2cc872f14b6 0x99c2c3826a84cf 0x25c21e81b7109e 0x2174422885710b6) (w 0x1374428884910aa 0x29e413541b78ab2 0x13146dd82e58e0a 0x276c6d78959076a)))))) (q (q (q (q (q (w 0xc1621e84dd0a76 0x2d340e480991755 0x25c473409981ae 0x26446e886911c2) (w 0x10f418289db1b5e 0x1374099852d1292 0x86428585070ab2 0x42c02381b70cae)) (q (w 0x1aac0fb40978012 0x4b449340998e42 0x213404988128267 0x239a049c009012e) (w 0x84404c40978c1e 0x99c56f85890a7a 0x213c1da859903ae 0x215442e885710b6))) (q (q (w 0x15642ed84dd1092 0x6de1948baa8133 0x11c10c86550132 0x11e08580930012) (w 0x11c42681b71025 0x11e049810b0012 0x25ba049c16f0325 0x2408580471756)) (q (w 0x1794580891e8133 0x26410c41938a82 0x24023896f0326 0x9fc0998b2a808f) (w 0x16cc29f896e8133 0x4ce10c8009008e 0xd3c121830b1871 0x31cc00a80fc8327)))) (q (q (q (w 0x19dc62780990bce 0x4dc1978c190612 0x4445d5812d0656 0x32fc55483790a62) (w 0x42c283850b0ca2 0x284a00ac047040e 0x2c0a04cc3e507b6 0x144c085c46108ce)) (q (w 0x546d388df0132 0x5610c8133008e 0x11e230846b1a85 0x86204cc0990431) (w 0x193400a41118412 0x4ce0048db0825b 0x21b209bc6270029 0x520dbc7b308ba))) (q (q (w 0x2fc5f141d78c96 0x12fc582880f03ef 0xed4205849308ce 0x25646dd868d0ffa) (w 0x13744ed8da91432 0x8460eb812d0c8e 0x366a133c60f1189 0x35bc4fc84391392)) (q (w 0x99c50c89591b76 0x75c108845713b6 0x1b320ebc12d09ba 0x10e438789c70976) (w 0x20a40be864b107a 0x20b43d788331076 0x5426e81d71062 0x7dc25f41d7825a))))) (q (q (q (q (w 0x271c5db8c61098a 0x102c21c870f143e 0x19342d341f7876a 0x5e43b24211802a) (w 0x64c1a942678f56 0x26604c85148327 0x75c10881330216 0x1faa085c12d0c8e)) (q (w 0x1f420ebc8d302e2 0x862108c83302e2 0x4cc182c3331756 0x2eaa085c0150216) (w 0x193c08541338666 0x320c3f2410b802a 0x25bc6948856863b 0x8644e3870f0872))) (q (q (w 0x21543e980ef0976 0x21143d8817d1092 0x1c3c2338bb681df 0x192c42b843903ee) (w 0x213c323817d01de 0x5426e87b10c9a 0x21241da88450216 0x3be0048855109a)) (q (w 0x149c1c286d505c5 0x216c5db870f06be 0x170c42941f78816 0x7dc1d683a10c16) (w 0x2e9c427864b10ae 0x21541da80ef0a1a 0x2144426884910b6 0x42c00a800909ba)))) (q (q (q (w 0x9fc3228a0681df 0x3be085801501de 0x24077813712dd 0x11c09680988013) (w 0xc14085800901de 0x52004c0150012 0x99a004c0090c9e 0x18544804015997a)) (q (w 0x2b0c41f40478c1e 0x33c43a34099808e 0x1b0c5f240ef81ae 0x9c4534410b85ee) (w 0x7345f082c70592 0x4de0b3876c825b 0x34f20fbc23b0431 0x52a11dc1471262))) (q (q (w 0xacc53442678092 0xf5c10c42e3856a 0xe3e019813a8667 0xeb612a825b0389) (w 0xfbe02482511351 0x3ba210c02302a9 0x117647180ef89f6 0x119e25084a70dbd)) (q (w 0x12ee4be892316fd 0x208225fc45306a1 0x13be023883f039a 0x28445ab450d97d2) (w 0x30c5f4821909de 0x13be3428047107e 0x7ac5308a0f0a89 0x2f841638aab19e6))))))) (q (q (q (q (q (q (w 0x10c5214517839a 0x32741028243146a 0x8640e685170156 0x240447187a505b2) (w 0x684438816d17d2 0x13bc3f48047107e 0x89401183068a37 0xb9c61888ef040a)) (q (w 0x7345f08c9d05c2 0x11c41f80c111c6 0x2084291c68517d2 0x12b2298cdeb0a36) (w 0x22745b985358cd6 0x1f1c51f83870202 0x2fa40cf80c10522 0x1a140d0887102da))) (q (q (w 0x13bc3f48047107e 0x1934481457b90b2 0x1a3c3648b7f0b0f 0x216427787e902da) (w 0x68443887a505b2 0x16264808047107e 0x2fa441081cd16ad 0x2a422d3c047107e)) (q (w 0x227402188c3078a 0x2ac133814b1262 0x15ec2c485a70b6b 0x5b45f4853110b2) (w 0x1a140d088711bd6 0x13bc3f48047107e 0x169c2da88588a63 0x5b45f4851b0b12)))) (q (q (q (w 0x1a140d088711bd6 0x13bc3f48047107e 0x33d45aa83528a37 0x23ec164804904a2) (w 0xe1c3288d7d113a 0x12d4148837b070a 0x5b4298851b0182 0x6844388be91bd6)) (q (w 0x1fa4023883f0d0a 0x148c5ab429189de 0x20fc0608be9039a 0x146e4108685008e) (w 0x4ec09f8b51014d 0x4fa291c14901fe 0x2dfc1858859022a 0x148c34786c9069e))) (q (q (w 0x2aa4326803f1206 0x68c22e8539095e 0x5a41488be911c6 0x1e9416c84ef0fd2) (w 0x1a140d088710a36 0x14344808047107e 0x2abc25987ee88bb 0x52c56580ab1186)) (q (w 0x1fa43428be911c6 0x2b642c3452389de 0xb6427787e902d2 0x11c41f81a110e2) (w 0x10241bf45319202 0x22741d883f107ea 0x19944e884d90dca 0x3fc04580af1186))))) (q (q (q (q (w 0x5240a58acb0a46 0x14c4364868f143e 0x200c443845d0f8e 0x5a45f48559181a) (w 0x13bc3f4851b0f4a 0x20fc34281a110e2 0x22e32888fb008e 0x1bc204cc9d0431)) (q (w 0x143414880430116 0x332c104854480df 0x2a1451a823f04c6 0x20fc286806f0432) (w 0x1be1488be9008e 0x22e22a84750de5 0xa4620284e10a4d 0x21c222ac1fb16ad))) (q (q (w 0x1176023883f0342 0x52223aca29185d 0x2b433244ef8202 0x146e0f5871c8a1b) (w 0x6ac3d282d91485 0x347405580c10fd2 0xd1c03788d117c2 0x10c480868508ba)) (q (w 0x73411c8243146a 0x148e023883f17d2 0x3043f481ab1485 0x11c41f80ab0186) (w 0x11741a3806f11a2 0x18944de85288a63 0x10541a98b910da2 0x95447d8781030a)))) (q (q (q (w 0x7ac14c8c3104ae 0x148c1648531058e 0x28d411c80430486 0x1a1422e806f11a2) (w 0x20fc5f481cd1202 0x145c5ab4523808e 0xb141a388e305ce 0x11c41f8be9039a)) (q (w 0x1154618451788ba 0xb1c14c85230a2e 0x20fc5f481cd058a 0x98c3c04455808e) (w 0x290c70d889d0092 0x15141218a9105b2 0x1fa43d281ab0a36 0x8141048c9d005a))) (q (q (w 0x2ac06180c1004a 0x24040e6852308aa 0x11c41f8be90d0a 0x11741a3806f11a2) (w 0x77c2a540479042 0x364043814680df 0x245c07e4087815a 0x245c04144558276)) (q (w 0x1d40a1445d81ea 0x4ec075808280eb 0xcc087813a8a2f 0x148e1038a7c8a37) (w 0x354a0aac19102a9 0xb943a7419180a2 0x14c6294886685cb 0x81453e8c570389)))))) (q (q (q (q (q (w 0x159e0e685668a97 0x8f221dc0790875 0x1c0c265457b9712 0x83402f8cc48b0f) (w 0x162663e8218841b 0x2a4c22f805f005d 0x30dc10c45a7878a 0x185e12082188b6b)) (q (w 0x862313c05f0431 0x84c17c462b84c6 0x2d4c65442138436 0xfc45148b728c67) (w 0x4242c3897c8c8b 0x19ae02e89208c8f 0x2132343ca7b0431 0x149a11dc7fb0476))) (q (q (w 0x9442e3468d89ba 0x1aae27486048d3f 0x136a0ffc1ff199d 0x142c6ba43c38786) (w 0x1b0e27185248d6b 0x522049c3b50125 0x1bd46d446c79276 0x51c07f81308dc7)) (q (w 0xd4c1a882b30616 0x30e2372c6d30d32 0x1bce0fd832704a6 0x10c37acb750ac9) (w 0x724540824103de 0x1c4e20a85268e07 0x132238bc40b0a51 0xdf41ff471d89ca)))) (q (q (q (w 0x1184267844a86fb 0x1d1602181488e43 0x125624a84970dbd 0x1c72322c0490c89) (w 0xa54536471d820a 0x3640ed8005042a 0x52c06d8353010e 0x21e2168aae800b)) (q (w 0xd3c122824b05a5 0xed432242d386a2 0x1dfc47a889b18b2 0x193412788ce885b) (w 0xa841604747839a 0x71c4708cf31b82 0x5240218a7a8e97 0xb2456c86c90d1e))) (q (q (w 0x46c3f381630582 0x1d1c47f80ff05fa 0xcbc3e2832710de 0x2aec6f942fd8e96) (w 0x7343a5822105fa 0x37ca3a3ca7305fb 0x7ec17e896b039a 0x1d2c6798a048e97)) (q (w 0x1d1c17e81c711c2 0x37023a3c2c505fb 0xa8411c8c51044a 0x1d1c10282fd0e97) (w 0x9040118a728e8f 0xbf617e82050e8e 0x249a002c005069d 0x7ac64e47478236))))) (q (q (q (q (w 0x370417e82bb0f03 0x904028826e8f4b 0xb7c0e08205193a 0xb7e17e82bb0f4a) (w 0xc0a3d2c925069d 0xae416f81fb0e96 0x7ee15f82fd0576 0xc9443781631259)) (q (w 0x29ec61b81c50486 0x3fc3f3830b11c2 0x71c08a80230f8a 0x2ac3a3830903f6) (w 0x5b44d441fb85fa 0x1dfc43787e70573 0x1441218c3300b6 0xaf412082390086))) (q (q (w 0x238418581fb04f2 0x27ea0fdc2fd0156 0x7ec1818307057a 0xd020fdc20505fa) (w 0x2fe406542bf8612 0xafe07b82bf057a 0xafe15f82e1167d 0x2a4a16fc3bb0971)) (q (w 0x12e429c42fd884a 0xb7e16f85ca8683 0xde4235846d057d 0x90403e801301ae) (w 0xffc326845f0042 0x109429c83db05fa 0x97c16f81c50b96 0x1a9c12d805904aa)))) (q (q (q (w 0x1f2215fc2190b96 0x215a16fc87302c6 0x219a17ec8c10212 0x30c4b946a79b6e) (w 0x17542db47479432 0x30c5fc8bd71522 0x974540474b80b6 0x4044e6814c8f9b)) (q (w 0x184402347678ece 0x1fce1868bec8fc7 0x1fd61e382090b29 0x1c5a3fdc19b18fd) (w 0xebc54d47fd9b92 0x1d21d7c0f301ee 0x90c65a407580f2 0x9444958b728fff))) (q (q (w 0xfbe0b683ee9007 0x9e437f856f0471 0x1f7c0b486a68dff 0x1bfa0d5c1ab0f36) (w 0xf042c946a7840a 0x204e64587de8783 0x115c4c58115071d 0x335c467482182ba)) (q (w 0x45452a483f98b2 0x1f8c4654851823e 0xd601a83aa90a7 0x219c049c4e30125) (w 0xcbc59543ab90c2 0x21c620783f290b3 0x221e0f28a650389 0x224e52d83b115bd)))))))) (q (q (q (q (q (q (w 0x312244ac9e10431 0x28d244ec219039a 0x30c70e88ad8412 0x28d43aa48b380c2) (w 0x1e454948bb8052 0x6940e248c39992 0x10041ec83fe834b 0x344c2ee8b229193)) (q (w 0x1af451289e905ee 0x138c4be81090d22 0x15762ae857c8bbb 0x1a9433b88590f6d) (w 0x68443082c905ce 0x223c2248c868afb 0xc2c00784dd09c6 0xb6435287b71656))) (q (q (w 0x1a960d088610952 0xb1c2be855f1835 0x361c67680c11922 0x22341af86a50f2a) (w 0x9fc44888a1113e 0x1b2a2bec64b0ca2 0x117c67f46058c0a 0x216652582188d4b)) (q (w 0x15f413f86a50bae 0x33bc31f8a068afb 0x225a2ebc27f0bd6 0x225613f82bb112a) (w 0x1b241a885730431 0x1f640b181470d1e 0x3fc08a811b0f6e 0x684430827f0612)))) (q (q (q (w 0xc2c2d785738156 0x281c13f88950582 0x1e0410c489584fe 0xa842b982211a56) (w 0x2ae437b8a070616 0x14c22b9c27f112a 0x1bec369870f097e 0x350c21e847f0dfa)) (q (w 0xc2c24e86570c7e 0x14c43a68af28a63 0x1504548831b018e 0x2cac5a880ab0bae) (w 0x158c1c645318dee 0xb9c06086770afe 0x14c459380c68dfb 0x1bf42eb85411522))) (q (q (w 0xb4200891906f6 0xbfc110820b004a 0x1bdc13f86a50806 0x2e8217fcb2b16a2) (w 0x21d4326886709ca 0x1ecc0a386910d56 0x185a298c7d510ca 0x9fc17f83090046)) (q (w 0x90c664821885ff 0x1bf636485d786a2 0x10946768cbd13e9 0x149a3a6c45702be) (w 0x1fb432687df09ca 0x1b2c36886ab137a 0x51c35987dd0bae 0x9fc3a686fd0d1e))))) (q (q (q (q (w 0x3fc2018b2b0616 0x175e08f811b022a 0x58422b84250ed9 0x175c3ea87b30a62) (w 0x3fc08a811b023e 0x1a942018b2b0616 0xbfc15d80ab04fe 0x15042438ace8577)) (q (w 0x712298c40112ce 0x157c2f5875f0aae 0xb420085310396 0x2aec5878221004a) (w 0x2cac13f82ff0576 0x221c33b8a028397 0x79413f8abb0442 0x18fc67742218542))) (q (q (w 0x2ad215dc27f0bd6 0xaec2af86771a16 0x88401580230802 0xb1c16081e50542) (w 0x15cc13f8b2b0396 0x2f420e5c57d0342 0x9fc16082c70442 0x88624c852483cb)) (q (w 0x31da15dc5f70431 0x155411142c7970a 0x9a417583628447 0x1f540b0876c85ff) (w 0x268200ac0150f66 0x69c17f4161895e 0x12660c4851a85ff 0xafa28dc1a30d69)))) (q (q (q (w 0x6fc01a42bf8352 0x14c60b78dd4806b 0x22ea0d9c1b30d39 0x46c2a545558046) (w 0x26f438b454b80b6 0x15f612c82188ae7 0x175e198832d0ced 0x52a31fc11f124d)) (q (w 0x90c452447588ea 0x23143a788f68d3b 0x23da352c9050f92 0x1e0c4628cf7013e) (w 0x352a04fc9050f92 0x1aae26584c501fe 0x2cda1d1c3a30ab9 0xf641e5455d8b32))) (q (q (w 0x1ad601180348d67 0x6da37ec49b1609 0x219443388610bf6 0x18163028350836f) (w 0xc56189831512fd 0x57a302c2430c09 0x50a3a6c15d027a 0x216a090c121003a)) (q (w 0x5a3a7c78f05b2 0x3e607c80f7034e 0x69e35081ef1501 0x3a3afc10919c5) (w 0x78c5a1400f89ca 0x574090874c8f03 0x221e64a88c68e9b 0x115a44aca250ebd)))))) (q (q (q (q (w 0x21ca452c15d027e 0x335c32241d783ae 0x1f7c44888cf0eee 0x22dc44888cd076a) (w 0x25641da85848c8b 0x1cc22c2cda913b6 0x9443b247518ea2 0x1f9a45dc7d50fce)) (q (w 0x20be3ec87df105e 0x71c50781eb0ded 0x1b4c1a98a1691a3 0x10f45c948d98e36) (w 0x1c3c52d858491b7 0xc7c42e45858a4e 0x50246eca3b0f62 0x4f200dc01b0046))) (q (q (w 0x9742b741218242 0x15042f38b6c8adf 0x90c63a821891bf 0x238e0e68d5091c3) (w 0x88e2c782230b29 0x2b822b5c3c50ad5 0x1fe040807f0336 0x1dda2c7c42308bd)) (q (w 0x5ec3de886702f2 0x5ee1e4896882f3 0x357a2cac3c912b5 0x23a62928529080e) (w 0xfa426b84dd0bb1 0xb643f545d98892 0x30c68648eb8f12 0x34e1ca80d291db)))) (q (w 0xe045298bd91541 0x95412d8c3e872b 0xbfa47acc7511df 0xca46df42ff8f9e) (w 0x346a3e7c7df0356 0x32746c581c70392 0x19540af832b11de 0x7cf8f9e))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,1805979736741134342),(2,29233222134314316329596799643072931738253860741142),(4,1094496220117393614),(5,12215115830),(6,132506923425967),(7,36573585121556136433262617),(10,864778000343892001),(13,990895282651824271),(26,6494033124652429222030),(35,1982578),(38,11806735945873540644896),(43,932332544577454225),(50,111526358554691710335696904),(55,297137347494716231541116469282),(58,66498631664601462463430801),(63,515043206896254627164032450700),(67,8892357587952935330001),(69,34458075608697675058839570),(72,52174511276858908223245567086349860904),(73,37782879903088132489469969),(75,1876023),(76,1982646),(77,309519165923712737481087778833),(78,123615100291544634567647238),(79,5111746641950819706535969856684063),(84,65289927187904618030137497),(100,8301998703555919470743),(103,15503646887),(105,25942769225122153660669548427196984680334556897306),(106,37781330205425513064038426),(107,1026944424931295389),(119,73148535509391543813988509),(124,534850550383536977367725686932),(131,29319808829428677921341469),(133,309521584070553912365539541018),(134,871582329921136333856434470944),(136,1925291),(144,544759510679549847462653173908),(147,2535548817783202240660741470543901),(148,264946977058585738679398121486),(150,4685689757393953241241532473016346),(152,73450656103665879947215002),(153,139100771704989),(155,7084198277837396107289),(170,869282149592932502),(175,864778000343957537),(176,1013429227600052344),(188,1008911880117420065),(189,1094503916765896861),(200,102816082665617),(201,96720965439677298989531168),(208,1581239),(210,8412539555311223431340),(211,1040455770481967273),(213,1008911880251703329),(215,12214992912),(217,3911160132179417456680),(218,282280554095039643588122443794),(219,38884462676264131148999594988861120526),(222,14905419600110310195234),(225,1884353),(229,133603213631566),(231,1040455772025569454),(232,109416162059945487457017935),(233,1035927981665935533),(235,1008911880251441185),(238,68626507051319342068935786182552019023),(242,1094477526070411414),(251,96768433111182),(252,163834346438699),(253,1080966727188471920),(255,1058442131310518414),(256,1139539913509134509),(257,1040418382992457758),(262,70730646913613845308473515),(264,8264961087019841667105),(265,1414190210337841178),(267,819708462857895969),(268,174),(270,11806208973589042167833),(272,12987052816778924843040),(273,1058470170803470504),(278,1753209),(283,9335147001363360571567),(285,86446239720617418101612566),(292,1094495120404119727),(295,131956831871073),(307,10551893412126692392977),(309,109412398870107956041179215),(310,8855301948225745174700),(313,851283146058317978),(315,11289920813158069854226),(321,8929093429220057890970),(322,8929264587446643253417),(326,309519165923766794971609792538),(328,12986944727088460570656),(329,102816485294234),(331,128150416794022560659816468),(335,1103507265045233832),(341,8412710713539419504797),(344,86742825904327642453377050),(347,1008911879848984609),(348,19647258394216395255717902),(349,131956899332279),(351,8412728721339046895761),(353,1032515439619671655611281924127),(355,68917073743779361231347857),(357,1035913680564756539),(361,7870367244415686452791706793541649),(365,1292566082363932698),(367,864776898415435807),(369,19647258443769185967489047),(370,309519165923793816569373777949),(382,8855419042361449373723),(383,58337570639884633764929566),(386,16980074653),(394,601676641603635984366515249166),(395,8855491084563197567006),(397,1753174),(398,8634058098081557733406),(400,819748601811025974),(409,87421443293329),(416,68917073743773313178796185),(417,131957033410728),(418,9298023808193931870364),(426,819754099772031030),(427,9298023790048297885727),(431,126456119107681),(438,129207382007967),(439,14499591248083033849922),(446,7674777888649905578151),(447,12027736550504451858438),(449,788217906391629969),(455,8117288054694580748433),(458,8892357582454773113033),(462,15503646896),(465,131957033328807),(467,1094495120404390089),(469,4543769840547211261093262703976465),(470,1026919682966675601),(471,564567458592767445992035500180),(475,68917073739274662092333259),(476,1058460275534569670),(478,1085496717980950733),(480,129758144340138),(481,1058466323049865370),(486,1094504467595583690),(487,1630361895557636173),(488,307042076882487431396084695084),(489,309514329630138465305336471574),(491,788217356233130129),(494,129207784546474),(499,15436824666),(500,1094502817254269082),(503,34155069282443883503075345),(507,824246153520562329),(508,8892357580805170086086),(516,1441958),(520,8929260079450915717270),(521,126456119378017),(527,240188176272882659873069162527),(528,87971601760399),(533,1085492868750647441),(534,39881586467469552325583787078661169178),(536,10552217703737335218207),(539,1080987069898670224),(540,12987016787981905813536),(541,72543814259587258091184289),(543,1094503917571219669),(544,12470512451469814947858),(547,133605428519125),(550,1089991520709894331),(553,15503646769),(554,37887237359087562859652910133361606792),(555,1008911880251736097),(557,871610736541905742518072639502),(558,37887480728195765903539943364824760456),(559,13960339627),(561,133605831123122),(563,123314123386405014953541657),(564,1085463728873414798),(567,1058466322915647630),(568,9335146994218279608473),(570,279803768244540444497489870862),(573,29319845736439718850330655),(582,129207382007965),(586,123314123386405015691821122),(588,990879339733221521),(590,123155503587415),(593,113813011087535),(597,119861331804371),(598,1059731987518848873676346228762),(604,1026944424662892697),(605,309512515282083774287235506190),(607,11806956639297712128032),(631,10551803340134145040398),(632,1035927981598785678),(633,2515266406971510306941989988876316),(646,123615100178952994213257222),(647,1035951072483721249),(648,127005875363889),(651,36558171682005433899783182154179158156),(652,12987016787981636993041),(653,8301958157414907936913),(655,56825306493165181198278796),(656,990912325283471514),(657,1058448728514699406),(661,8412728729038447386839),(664,3579082724898160984081),(666,710632896440371636154793197594),(670,194621209362531),(672,15705358563),(673,16242229475),(674,16242262243),(675,129204428857489),(676,16443400371),(677,1026923531458699423),(678,34156102417216046910119953),(679,138553901154425),(682,963884131993116827),(685,11745468561),(686,309519165923789306921090285597),(691,1040455772025577647),(693,1026941125456887965),(694,15033966688),(695,1085492866602901679),(696,911220587444230069240163860512),(697,15827815375332908326944),(698,13282196222757367775272),(701,623979815212848661163731550350),(702,12953460905),(703,131957033337000),(706,38884340952088691641896041917102817312),(707,1292583126337929242),(708,1515689),(711,132506252337323),(714,1094503916833038551),(719,11812552846),(720,1085463728604979342),(721,8855419053355559501905),(722,129207784308911),(723,986402681496395916),(724,1139541005906608234),(726,1085496717980573866),(727,1532075),(729,138554237534383),(730,11812552859),(731,111612242813070),(732,76171182140358783877128334),(733,1135039063399415980),(734,126458467917914),(735,1135039063399170220),(737,127558852591799),(741,1013423729169260689),(744,132503433502889),(747,1139535512979595432),(748,63143259022070486876057845179031199804),(750,2535585955985303143781221217329166),(754,16443482301),(761,127005942538390),(762,6936682921528952782993),(763,1080990919330029743),(764,36272091640008665855344691),(765,8043645193034236928064),(767,123159664853081),(768,6863017556719449718934),(769,138554908754132),(770,40378911079144825870286949409546829850),(771,15705358442),(779,11409866894),(782,15053083658781287170102),(787,1695887),(789,16174686353),(790,1020099166546597742856454406176),(791,8265069192108837552161),(793,105565331324985),(797,7600923336367873310753),(798,37783396411922195417620512),(799,120409074057391),(802,39881586512057762335782982190780121114),(803,27506087995559712257204238),(812,1751936541212688390),(813,132505849684113),(814,1769950939722170374),(815,702640713217089569),(816,14315123789751604543522),(817,1823994135250616326),(818,1842008533760098310),(819,15089887040847405711394),(820,1661864000654606384),(821,120410483581087),(822,3547451),(823,37782916774058281973399612),(825,1139531116342124698),(826,3481873),(827,124806650757288),(828,1040449725382910154),(832,8486367051903113371681),(833,3547417),(834,1982678),(835,12684992654),(836,3416349),(837,3514653),(838,1585388571379499040),(839,3383583),(841,8966158060200966676649),(843,36269877760486248263516184),(844,3547423),(845,14499591230488700059682),(846,96218407903247),(847,13577312604387119996945),(848,1044962122311000233),(849,3187015),(850,856730678146176968852998053919),(851,72846193189352766977728678),(853,856711332602670283501880361034),(854,3186995),(857,1053962173599563979),(858,6494033124652630605969),(859,14647165200672710262850),(861,1884389),(862,3416379),(865,12987070831177367224352),(866,3350845),(867,19647110820264355939172366),(870,12214255646),(873,3547457),(874,972895730301067417),(875,12765583798204147130397),(876,14942313105852063088706),(877,11585118278274758623261),(878,102266997989527),(879,15052993570294320398402),(880,8966104026902922125513),(881,4868357728522675958292263637311520),(882,589409439432289817642180869007072496451615),(883,11806208973589243494429),(884,3023183),(886,3481935),(887,4612172457219889520669),(889,106115422871725),(890,100953866267494516076961806),(891,1094477526137757862),(893,3383639),(894,240186664709775268365698596889),(895,596756014607177867081553363110),(896,11843291631065303212058),(897,100953829121806994521063503),(899,3514715),(901,120960977551517),(902,8265109724505551634465),(905,12987016787981905428497),(907,12987016787981637378080),(908,34156139261156903793066016),(910,12765583798203610259485),(912,121510397894811),(915,3579078221848289452046),(916,2974017),(917,3416427),(918,32342381650910976496189482),(921,1040432130981044275),(922,133605831188693),(924,106390084321065885076029457),(925,127008023118031),(926,24181431311140196295327758),(927,8929305122594753274063),(929,62871558931738411075223692),(930,1288108110657085466),(931,123155973857376),(932,113811266068650),(933,596756922740532746384017973399),(934,4462669912695872074098568789655585),(935,837753097937174585),(936,13392746057516965945366),(938,126458200187035),(939,544757696257672149703024877708),(941,37783396411922745173442592),(943,104576031409769848825667615),(947,37781108803954885181751310),(953,14362476560),(956,945838393240854617),(960,100617193595030),(971,1013430326238879898),(978,19647258430245742634549270),(988,14362574876),(998,1085494515534741673),(999,467997858589012805937868840990),(1005,133055269552158),(1009,1982567),(1015,1040450275608436886),(1017,1012669107979486760398422941730),(1018,129207784562863),(1019,16175161499),(1021,65289410557456870878118033),(1022,871566008315838952282819870752),(1023,11141234737),(1024,594245071879327059109264850984),(1025,279798327561780294207553093649),(1028,113812742340767),(1031,29319845736440270149992480),(1032,13577312602188029632529),(1033,9298167939323516395550),(1034,1094498968896454834),(1035,8412584596255030968477),(1036,1094478076094881962),(1037,120410416423054),(1038,86441553801713007995387935),(1040,67707963330605609383002145),(1042,12765561280206010277917),(1047,4868332964279510029748641118535694),(1055,1080987069696835665),(1061,1008923976758140986),(1064,1135030263950303325),(1065,133056343834720),(1068,13893066928),(1080,12322933991431280402446),(1087,1040455771018895529),(1091,9298212975317508284491),(1094,14362984526),(1097,15237924904335506759778),(1098,126034464707929516676702239),(1099,15436726350),(1100,10200997912),(1102,1040455773099507895),(1105,14631485530),(1106,554663635604325655665584472097),(1107,14351864157160289329175),(1108,132506923425937),(1109,72543814313632103021019278),(1110,1058472918307430542),(1111,16107880560),(1112,9298253512116161364118),(1113,8670902060383414247575),(1114,2434136767347830231678982132613144),(1117,8855301933380122583070),(1121,932341340938920081),(1124,113813212414094),(1128,8966176068551893704873),(1132,13024266107226715193376),(1133,12766097227253968789533),(1134,1135009371148263485),(1135,73450877640251095532560563),(1136,12550545457),(1137,1058472919918108847),(1140,8276094665860160089353458796740640),(1141,711652308370792478),(1142,968374535332282392),(1143,6641625099887354978334),(1146,6899893027718170812446),(1155,1094495120471548102),(1156,1139544311555612853),(1157,1080990919330308294),(1158,12322934001327489499206),(1161,120410416078998),(1162,16108011632),(1163,125359158403281),(1165,1884374),(1166,113811198918825),(1167,1884342),(1169,2629919),(1172,133605428519127),(1174,19647258394216945615585302),(1175,1080987066072694873),(1176,10551947470165694996502),(1177,708167595791306944670606041110),(1178,126454038732824),(1179,15436873824),(1180,869294795520090166),(1181,1292568830941724704),(1182,8264979067335235330075),(1183,1094503917638443206),(1184,1026940026482163865),(1185,2892063),(1187,3383611),(1189,113811198918822),(1190,8412584591307429970062),(1191,34155069322960886986653713),(1193,126458870571104),(1194,73450656270314461604733078),(1195,120960977592479),(1196,15704965226),(1197,1094495670428688586),(1198,8523422700980246069390),(1199,8412692695292820635790),(1200,1139536064883155144),(1201,1026937277300465809),(1202,1026937277166215368),(1205,1094478076094898346),(1206,1058439931279917086),(1207,15436562490),(1209,15034138720),(1210,3732416480631746550397719739105311),(1211,12885614656),(1212,15436611648),(1213,1094492919501873311),(1214,10551947470165694996494),(1215,86441775180659589822799886),(1216,1026942225236975816),(1217,73451099037217024275710150),(1218,1491031),(1219,1753270),(1220,1040440377856114857),(1221,1008911880251637793),(1222,1013406134097330321),(1224,8966158070098450620623),(1225,968374535870169230),(1226,1094498968695120022),(1227,11806479192865622130736),(1228,1135040711928258738),(1229,1040449725517127703),(1230,118211527385238),(1231,129758144102575),(1233,102266998014131),(1235,1044962122311065775),(1236,19647258394216945615552526),(1237,1026926830329102489),(1238,279806791223248854756226211866),(1239,968361891486441614),(1240,968361891486449817),(1241,34156139261164601313984526),(1242,279806791223248854758038175773),(1243,932341340871843994),(1244,7121294492848293650486),(1246,3514721),(1247,129206173704365),(1248,1445708812874547232),(1249,1292586425543950368),(1250,10671595665),(1251,3383643),(1253,1103513866007642316),(1257,990912328437964954),(1258,1026944424327389391),(1259,94909679945346522674585626),(1260,16913186940),(1261,13825917006),(1263,138550679928919),(1264,1040432131183337622),(1265,9335079442422691348680),(1266,6715330998190666883126),(1267,2892119),(1268,3416445),(1269,123707272953910),(1270,932341891634380959),(1271,14315123807345938333762),(1272,1135006073687965820),(1273,14362820666),(1274,14362591262),(1275,123709622239385),(1276,12215107614),(1278,6899915550115629490349),(1279,309519165923708233881460408337),(1280,96218006151322),(1283,12617998514),(1285,66497856833787026402918545),(1288,102816082550934),(1290,16241918016),(1291,12886392896),(1292,15033876576),(1293,1094504467595583658),(1294,16913318012),(1295,3383631),(1296,76171292834334579537576138),(1297,29319698112943135964528654),(1298,3416411),(1299,1094503917571162290),(1301,24181431293125797785845777),(1303,13960339654),(1304,120960977617103),(1305,1044962120432017583),(1306,1040432130981970062),(1307,1040443126635159694),(1308,7896143326083057901743),(1313,19647110820264355939139598),(1314,66196252509633430609363084),(1316,102816149790879),(1318,8486340030308973068315),(1319,72543814295617704243101838),(1320,3481969),(1321,1085492868750647503),(1322,1135030266030686301),(1323,76171182131336742020923534),(1324,1080987070167130256),(1325,3383659),(1326,968361341596418201),(1327,105565532897453),(1331,1445688469694595098),(1333,7121222423158889595028),(1335,105563317280823),(1336,1026942225773822109),(1337,103366643802266),(1338,15772434587),(1339,15772434575),(1340,3481963),(1341,103915594293390),(1342,96218677321870),(1343,96218408771726),(1344,1040428282691272873),(1345,14020088508102268911676),(1346,824254950418817166),(1347,702645114417717281),(1348,1035946125889749142),(1349,1013428127551529110),(1350,1094495120404332698),(1351,13577366650333239574576),(1352,1040449725315760270),(1353,13960339611),(1354,869296444452053046),(1355,7084252354570109820987),(1356,96768768606367),(1358,8412710711340798976150),(1361,118211594494102),(1362,120410617782426),(1363,8855301946026721869968),(1364,1026944424662982860),(1366,133605830336563),(1367,1026944424931451080),(1368,1013431422864801934),(1369,129204361674894),(1371,87971601793169),(1373,1094477526070542490),(1374,123705729695889),(1375,119311374598343),(1376,113812742299790),(1378,1094495120471548054),(1379,129206576603278),(1380,1094498968963555482),(1382,87971601817742),(1385,309504657042854804172140847118),(1386,9298240006267967611082),(1387,14765744338),(1388,11806479192865420607517),(1389,73752592532275843088703636),(1391,13356005721448725102666),(1393,9298253517067185176750),(1394,134702725243050),(1395,29319698112917294823981078),(1396,29319698112917294823981070),(1397,1950094376806318112),(1398,10551803340134145040406),(1399,1040449725517127830),(1400,12765709902292852490266),(1401,1013413832088191132),(1404,129206576603281),(1405,936862535235395729),(1408,1099011914909311159),(1409,8486475169637500305608),(1410,29319698112943136233275424),(1411,13577312604388730871887),(1412,8966203116541158547657),(1413,129206509420686),(1414,7453250304037310570638),(1417,12987052816778052313120),(1419,824258249557745814),(1420,819742553087795254),(1421,113810125045910),(1424,1094503917571096746),(1426,532377691032703401500782886926),(1427,87421510336545),(1428,8302025743848535433361),(1429,133603280773303),(1430,1040449725382910157),(1431,37783211944482009621430304),(1432,711654512695975969),(1433,114852565058373786924490781),(1436,1135040711928479954),(1437,76171292811814382176207058),(1439,13893165238),(1440,8560329705972183711912),(1442,1058470172011749578),(1443,1711489362825216060),(1445,13577348635934797013040),(1446,127008761258150),(1447,13023964301730452537376),(1448,103916131229862),(1451,1089973376687325334),(1452,29319845722916825340444701),(1453,1508759207657734176),(1454,29319845686895725909377038),(1456,120410617757883),(1459,133606502392039),(1460,15839617250),(1461,8966144560948835467414),(1462,1040450275608510671),(1463,309519165923766794971811274812),(1464,103916332564659),(1465,10551893412126692425745),(1467,129204361674911),(1468,1441253589946597408),(1470,309519165923762277076787503121),(1471,11806479192865622130720),(1472,13577744959299411337320),(1475,1013428124329910414),(1477,1878069771875745852),(1478,8412701699742960402574),(1480,34155991687204313848217632),(1481,12765709898993713274909),(1482,12987016787981636984849),(1483,138554908508349),(1484,1094498968359354550),(1485,1089973926376063130),(1488,29319845686869884500394006),(1489,1139544311555645621),(1491,1139536064882999453),(1492,2744641),(1493,103366643802269),(1494,1414228699687387195),(1495,11806353092076122865689),(1496,777500098112323837167787278395),(1498,118761684885575),(1500,8929206035155875692742),(1501,11806479192865622065184),(1502,601708682971479263127449272524),(1503,1094498968963571890),(1504,14020088505352482938909),(1505,1094498968963571893),(1506,65288746528717261354746001),(1507,11745411121),(1508,109411734719749163661615131),(1510,120960977617053),(1511,8966135553749580988598),(1514,53199119357155448965939336),(1515,1044962122311327951),(1517,1040449725382910150),(1518,1089973926376104090),(1519,1035930730914726042),(1520,1040432681274695830),(1524,1982694),(1526,123616834470152191827386402),(1528,282280554205729115229634494482),(1529,114363101986891),(1530,1026942225639629000),(1531,596754805312387332284288794768),(1532,968388282986971311),(1533,58337496812368794716569736),(1534,11806208973588706598929),(1535,1135039063399309484),(1536,1040450824424702118),(1537,1040455773166624934),(1538,120407261962385),(1539,1013428125940572305),(1540,8523413693780991590574),(1541,129206173646957),(1543,125908511481958),(1544,114363102503054),(1545,1135026960918650973),(1546,1044962121573064870),(1547,1067464173972308110),(1550,1139531115805270173),(1551,1035930730847658126),(1552,972895731106586825),(1553,13577312602188029493265),(1554,62871706577752443885592712),(1555,8892398125847945208020),(1561,1026926829993599151),(1562,837768498281513018),(1565,846779546095444141),(1566,465521978694990563564387024926),(1567,810742502202261534),(1568,864790096045736000),(1569,132504036835392),(1570,132502896615590),(1571,105563787747392),(1573,1094503917571063974),(1574,1094503917638443174),(1575,8375664084311025746090),(1576,101716571013289),(1577,121510666354899),(1578,1135036313881682090),(1579,842269349196808334),(1581,1135026963334570077),(1582,981868288160776281),(1583,1080990916444282979),(1584,12322906976431257542726),(1585,12322906976431257542670),(1586,37782510941183411468107802),(1589,139101106602048),(1593,7969961829223346978968),(1594,102816149790865),(1595,1026944424327389329),(1596,1085466478122352670),(1597,5829855740962542395422),(1598,12416573609),(1600,6973711533059362496566),(1602,12765628834750780792858),(1603,990912328639144093),(1604,131957033476281),(1606,1094503917571219657),(1607,8523233530552564129959),(1608,1135040711928217778),(1609,1080981022584717456),(1611,127005875323022),(1612,72544072590563283458965672),(1613,968374536943952026),(1614,11812593830),(1615,7121294485151041167390),(1616,129203220455454),(1617,128104850071694),(1618,11409670193),(1619,9298167934925336166493),(1621,8855364996965891448886),(1622,7121262966551994310710),(1623,65288783476248604570755208),(1625,73450914556265487358607560),(1626,11812520078),(1633,15385147569556775731260),(1635,7084252339176946802713),(1636,11812593819),(1637,1080990919329906854),(1638,106113476067358),(1641,96218006151325),(1642,8265123235304366096417),(1645,98967590600824),(1646,1058472370632253582),(1647,1026941125456511118),(1648,8634098664021563957402),(1650,13355924648408021327914),(1651,9298023757610624966720),(1653,1026926830597660840),(1656,8412728729038313152669),(1659,981870489063325789),(1660,111613048217770),(1661,1099011914909573335),(1664,9002956961759147999262),(1665,129207314825403),(1666,76171182131344440615600298),(1667,10738720925),(1668,8412710711340798935190),(1671,132501755133982),(1672,41875225666782005104206695762565955729),(1674,1040432681274720431),(1675,10604142622),(1676,1040437628540108969),(1679,133605361377451),(1680,8154447287659701821638),(1681,87421376127000),(1682,810742502202212376),(1684,1085494516071653521),(1686,981870484633411611),(1687,8634085138376321482785),(1689,264946977058585753522872246294),(1691,963853886832238615),(1693,711654509138894875),(1695,1008905284121591904),(1698,1085463728873529489),(1700,968374535937319057),(1702,1013416029702013070),(1703,824246703410585745),(1706,9298240006267967332527),(1707,9335061411529963667552),(1709,1753191),(1710,15369650290),(1711,123315045737123898500644930),(1712,127005875372207),(1713,129758144454826),(1714,9298140877039728304144),(1717,309517351944682983435171766286),(1719,12215091228),(1720,1914091971288039472),(1721,6863008500583537827867),(1724,584374197137547170308611612812),(1725,66196547657538609962229900),(1726,534850550051491076043279876240),(1727,37782510941182860168790047),(1728,1302671),(1729,16242032718),(1730,118477903405421912725274630),(1731,1094492919233421465),(1732,7674566196924947480712),(1733,6973711525362110013470),(1734,10671595553),(1735,65289853400915678606860424),(1736,15436333086),(1738,7969817691493806317718),(1741,104576031436796394391986205),(1742,1026919682966642856),(1743,133053122068510),(1744,15436529779),(1745,32342344752912628957028366),(1747,1135030266232520905),(1748,14631223386),(1749,10551974491763392094230),(1751,16912924796),(1752,12483739706),(1753,1008893188419747873),(1754,601708681643106455508897849408),(1756,711652310518341665),(1757,16107618416),(1758,126456052252696),(1759,711654513232846881),(1761,869295894763380881),(1762,981886981401468955),(1763,981883686357368922),(1765,106393072869272050417238048),(1768,871585957584286619850033029152),(1769,106394327491067840591265824),(1771,132506654793873),(1772,9298140900131283918875),(1773,8043649714780571410522),(1774,564565946660711662211256467601),(1775,8154384211972057055372),(1778,1026926830597505181),(1784,16107069552),(1786,1040450275608486038),(1788,69823878775441777262977166),(1789,119310837670039),(1790,68915892990005414580166809),(1792,810742502202245148),(1793,7121285486749087408281),(1796,1094495120403980438),(1798,15436316700),(1801,16242180192),(1802,869298644482064504),(1803,67706967192906584519057504),(1804,76171182140359338062487722),(1805,8855477611151603654824)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2457767 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x339247ac1c111e9 0xa7409c48fb83e6 0x45410280330602 0x9e413e8d9e853b) (w 0x31d414e88ee9207 0xc0a14ec7cf02ba 0x36fc66647cf9206 0x30f214ec29d02be)) (q (w 0x30fa481c36305d2 0xbfc4818325064e 0x10f468042ff84be 0xc9e2748b6f0c12) (w 0x240e29c84b513e9 0x2abc22382c70fb5 0x111e3f08c77085e 0x4c413585df0fd1))) (q (q (w 0x2dbc3a980ff14b6 0x13a43f08a83051a 0x29445a5834c8263 0xd363ae87590da6) (w 0xd3431c84dd1205 0x1fb417f87d50fd6 0xc5c09887dd088e 0xc7c3ec87e70fca)) (q (w 0x4c617f87d50fda 0xbc4098896d0f9d 0x23bc13182430c9a 0x27e2098c7e1057e) (w 0x1f72118c23116a2 0x1fb43f58327023e 0x1f9c11883090fca 0xc2c3f082bf0fb2)))) (q (q (q (w 0x23bc19682a90536 0x32843f5423184c6 0x31d40988231057f 0xa7417f87ab08ae) (w 0x2eaa098c8f502ba 0x4c609888f51b16 0x2db423089d517b5 0x26045b64231870e)) (q (w 0x2a441ff841d122e 0x189c3f08d91070e 0x12cc5de8d90853b 0x2455784f709ea) (w 0x1fa44fa87e1053a 0x153441d429d9a2e 0xbc641e87af0ed2 0xbfe07d82a301e9))) (q (q (w 0x1ec2193c0510431 0x34b442681031a76 0x153601383ea888f 0x1da22efc16d1005) (w 0x1dd231cc82902da 0x20c23acc86502da 0x19a42e347cf9ae6 0x1a7e207869e8cd3)) (q (w 0xb643d781a10f65 0x34c29242cf859e 0x1c3c1a8834f0a4e 0x1a4434786890d92) (w 0x2a3400440d38622 0x1f240c487828d13 0xb3e16787868fb7 0x6ba3f2c60f0f05))))) (q (q (q (q (w 0x30c00a41af8342 0x1dec56c876913c2 0x1dcc30586230c1e 0x9c43b681230f06) (w 0x19b43a986db0c6e 0x86438489c70da6 0xc7c2748105190a 0x17220d7c1af0eda)) (q (w 0x1961cc839b00ca 0xe6e22284b10915 0x1e9c4398a6f175d 0x1e6c0be87908db7) (w 0x5d43de47e98f0e 0x200e5498b1a82eb 0xe0e1c180291a89 0x310202ac0550431))) (q (q (w 0xc9440c48ef85c2 0x1dfc0b687e6864b 0x18e43e8481990de 0x23d61e384a28c73) (w 0x10fe21f8c8d06f1 0x1d5a481c2a7027d 0x42426547578066 0x24461708d9c921f)) (q (w 0x1faa3acc7590fb9 0x24c23eec7a702d2 0x4fa48ccb7f1246 0x106020822f07ca) (w 0x1364117c5550431 0x248e25182189243 0x1efa492c05f183d 0x1f8643487e102c6)))) (q (q (q (w 0x2a41708ddd0029 0x115c25a815d0182 0x2a60d087e102be 0xb7a3f0c609008d) (w 0x117c01749278c1a 0x14c54983bb006e 0x24ae05487b8806f 0x329a4a2cd8102b5)) (q (w 0x8624a4cc5b0892 0x2a425f495198ae 0x35bc3dc87c11326 0x259e3e486cb0c16) (w 0x182c6b78a350f81 0x25b610c89698f92 0x9aa4b8c027005a 0x24ac3e184bf0e52))) (q (q (w 0x17dc3dd853b0a7e 0x1f1c3e08a8d1936 0x1f24304860b0f72 0x25c46b787cb0b82) (w 0x8c4b647298432 0x2a9a394c7290052 0xa4c2a547c18382 0x35ba495c2050236)) (q (w 0x25b61968a0704f2 0x25a6102802312d1 0x8142c980270a45 0xd7c2a285f692e3) (w 0x38044b88d6f046e 0x25a418383310c86 0x1f243df820512da 0x25a632687bd0b82)))))) (q (q (q (q (q (w 0x1ee46968a8d0f8d 0x1eac3b185df0c12 0x8c02d802700a2 0x1f246b7835f146a) (w 0x25a43d8864d0f7a 0x2a343dc47b18e52 0x14ec2a28ce50f76 0x259c1af872b0bee)) (q (w 0xb410487c31ade 0x1f240f980250052 0x1ca432687bd0b82 0x190c67c45c18f62) (w 0x1e1a321ca1b1642 0x115c0c181791a9e 0x170410c472982ba 0x1ef41a387288b83))) (q (q (w 0x1b4431285728e53 0x15ce20583531722 0xb3c3d8c0c117c1 0x1f243dc85730592) (w 0xd7c0e68c9d0486 0x1f2432687bd0e52 0x1f1a2b9cd6f0f5a 0x15cc46e8b2b0c12)) (q (w 0x1f242e0830b1ade 0x1ecc0d08d6e8ae7 0x249410c45738ae6 0x15cc31387b68b83) (w 0x383454887b88f5b 0x1eb63d685730f6e 0x329411d82cf1275 0x2ac06087ab0152)))) (q (q (q (w 0x25744c98abb0f66 0x35bc3dc87c70342 0x9c1e28e0d0c12 0x1edc3d6802b005a) (w 0xb3e3e487bf0ae6 0x15ce1858b2b11b9 0x316c4a4802b12b5 0x1ca42b9875b09ba)) (q (w 0x18246b787b90f8e 0x1f2c32887bd0f92 0x1f1432987b30c96 0xe0c10c42cf859e) (w 0x15ce2e985628707 0x332a394c2511721 0x2dfa0f8c56303e2 0x38642c8456394ce))) (q (q (w 0x182405782dc8b23 0x1a6c0da86630d72 0x6d6046828b037a 0xc4c32c82d31081) (w 0x6f641587f1106a 0x2d418d895d123d 0x251c41686c9037a 0xbdc0218049008a)) (q (w 0x20d418981b515a6 0x2ac41587f1106e 0x2ea05ac2450496 0x1ac433d82770c26) (w 0x6d4331865d05aa 0xbdc022808d0516 0x7d434789470292 0x2d41a880d50d92))))) (q (q (q (q (w 0x20ac3f888350626 0xc6c4ae84f0808b 0x10c0f98837130a 0x2dcc0a482f9105a) (w 0x864364868f128e 0xd3a05ac0ab0626 0x11618980b5008a 0x20c205ac5db0131)) (q (w 0x160c26e84cb1252 0x261c31186350c6e 0x11c13b80951082 0x92c33086ad016a) (w 0x2eec1a781f50516 0x27a436482f905ee 0x1a4434786bd144a 0x20d43f88045028e))) (q (q (w 0xb8c0a340458626 0x11618980450562 0x2e6467d85e5060d 0x21ca04ac44909ae) (w 0x9241218361009a 0x2fc38d86d31046 0x136c013815702ba 0x11c7048449023a)) (q (w 0xabc30d831b0c2a 0x351441140d58c1e 0x2ac450c8dd31b96 0xf1426b84dd017e) (w 0x9c0ab815d1a3e 0x3824224811d09b6 0x186c18d8615008e 0x35606a860f055e)))) (q (q (q (w 0x73c0dac4871731 0x11c29f8a76837b 0x7d6157891f0c2a 0x91629f8a7502b5) (w 0x574469840b1721 0x227c2b488730c66 0x280432682430b52 0x2da43fa893f0c9e)) (q (w 0x6f453a85b30b4a 0x2e6412280bf090e 0x14fc0fa85810c1e 0xc6c30a8047123e) (w 0x8620dec2af0c36 0x82c32181f58b66 0x247c30a80470a7e 0x56a0dec1bd055e))) (q (q (w 0xc4436d42458236 0x1e0c0ca818f10e6 0x1b4c3878527081a 0x139438e8709138e) (w 0x6f447b83b502ba 0xabc06a8da90c1e 0x33dc38086e68497 0x2e1c6d788730c66)) (q (w 0x92c50c864d0332 0x46c42d810f1ade 0x56c07f815902ba 0x186c18d895d113e) (w 0x6f447b88e7123e 0xabc06a8da90c1e 0x15a40da856085a7 0x186c18d82511722))))))) (q (q (q (q (q (q (w 0xabc48f8615008e 0x36bc5a78dd0836b 0x10340da8dbb0c96 0x62443986331432) (w 0x1f243ed818b031a 0x57405f80d51b52 0xc6c1f6860f10b6 0x2b620dac2af0c36)) (q (w 0x21cc3198cf70e02 0x28643268d4d1b5e 0x6d409181050496 0x6f447b80d51b52) (w 0xabc30d831b017e 0x216c169814f02ba 0x1d2c1a141b58c1e 0x2f5c6048bf91946))) (q (q (w 0x152c102827285ab 0x239c10c827394e6 0x227c0da814f829e 0xc6c48f82d305aa) (w 0x6d630782af0c36 0x35bc50c81770dc5 0xb8e2cc86ee85bb 0x23f416e864d1b5e)) (q (w 0x36a447b889f076a 0x183c42d82af1ade 0x152e3878dca86c3 0x1c7441189c71a8a) (w 0x192c50c8a5502ee 0xa442d83610ca2 0x2b340ab8d6f0236 0xb5444f83b5036a)))) (q (q (q (w 0xc6c16980bf0f4e 0x3546d4891f0c36 0x183c0de88f7055e 0x9840bc854a82ef) (w 0x33246a289c71432 0x227c4118c850ca2 0xac0148cf71522 0x56407f80bf021e)) (q (w 0x23dc06a8da902ae 0x192c6d7860f037a 0xabc30d831b123e 0x18cc5a78dca836b) (w 0x62c0c3818910e6 0xabc44f824b0f92 0x1b6a0c4c15d0c1e 0x162c17987c90316))) (q (q (w 0x271c52d84c90e3a 0x149c38d870f0da6 0xffc05f83b10806 0x6241c3895d1522) (w 0x6f447b8da911ce 0x5746d781770a76 0x247c3258c13036a 0x354157861b0636)) (q (w 0x183c0a741898c1e 0x183c0c4885b048a 0x194450c414f836a 0x36ba0a7c2af029e) (w 0x1e0c5be81898c9a 0x65c43986331ade 0xc6c0cc8b87031a 0xabc06a8da90c36))))) (q (q (q (q (w 0x53c47e81bd11ee 0x23ec652418b8c1e 0x374c38788d914b6 0xabc319860f113e) (w 0x329446c85268333 0x2a4457d802d0806 0x13940d88199070e 0x247c30d831b0246)) (q (w 0x6f447b80d51b52 0x5740a781770a76 0x18cc307818b1432 0x7840334123855e) (w 0x1c8c33885750062 0x171c1b786b70b3a 0x19d422c84a7079e 0x14a43898a5b14a2))) (q (q (w 0x13446c86c90d9e 0x1f6c20a82511722 0x18643d386330246 0x6f447b888911ca) (w 0x53c47e81770a76 0xabc0c58a1902ba 0x26b2018c60f10e6 0x56c6b7889f01fe)) (q (w 0xc6c05f818712ba 0x36a4473891f0c36 0x23f40de88f701aa 0x28640ae860f029e) (w 0xc2026c2af0316 0x2a42033c04d0c9e 0x1ce42c2870f1126 0x247c30d831b082a)))) (q (q (q (w 0x23dc2cc82af1b52 0x65401841238c1e 0x36bc60981230f06 0x62c50c804d00ce) (w 0x6f406a82af02ba 0x53c47e81770a76 0x2b7c0c440318c1e 0x622026c3b5055e)) (q (w 0x1cbc3838c8519ee 0x2a4444f82dd009a 0x46c3d3802b10b6 0x56407f80bf021e) (w 0x53c47e803102ae 0x186c18d81770a76 0xabc06a8da9123e 0xc630781bd11ee))) (q (q (w 0x136018805b1045 0x2fc0aa40678c1e 0x48e02a803081ab 0x136307804d0fd5) (w 0x2aa426e85251431 0x26f46d48aa509ae 0x11436880ff0212 0xabc30d831b1776)) (q (w 0x5b4249860f11ce 0x5563258dae829f 0x9843c18873029e 0x183c3f582af04c6) (w 0x5520a7c24300ce 0x5b46d48109008a 0x53c3c188730892 0xc6c10c826304c2)))))) (q (q (q (q (q (w 0x19c3f582af0c36 0x1854023853f11ee 0xe14155414f8c1e 0x11244838aa509ae) (w 0x40408487c91b52 0x21cc0b6804501fe 0xc6c13182610f06 0x239c03387eb0c36)) (q (w 0x1854023853f11ee 0x192c6d7814f0c1e 0xdf2022c219055e 0xe1c5eb8c030baa) (w 0xac41898dae829f 0x53c44f8b730c96 0x2f0c0b68da90212 0x9843c18cdb10e6))) (q (q (w 0x864131825d04ae 0xabc30d831b008a 0x183c3f58615008e 0xc4c158404580ce) (w 0xad4159856282ab 0x21cc18981551262 0x1fac6d481090ca6 0xabc6d780670c1e)) (q (w 0x194432981d682b7 0x62e464837882ef 0x11c30d89290635 0x75c0ad41958c2a) (w 0x65432986510c96 0x220adc0670c1e 0x245c4c841958e76 0x666004819514a6)))) (q (q (q (w 0x27a42f68bad0bb1 0x1c6c38885f10cda 0x36bc1898525165e 0x194432588731432) (w 0x137402284930ca6 0x239c0ad81990892 0xabc30d831b0c1e 0x36aa022c615008e)) (q (w 0x2864439810101a6 0x29c455786531ade 0x2b1448380ab070a 0x239403387eb008a) (w 0x66426e88051112 0xc6c30788e702b6 0x185402382af0c36 0x35bc0808ba0808b))) (q (q (w 0x2a745388a190156 0x11420183a7010e 0x112426e80670fd6 0x183c473815b0332) (w 0x11c157861b0636 0x183c03381770c2a 0x2c0a022c2af123e 0x2c449840879842)) (q (w 0x56e157891e81a7 0x62a0bbc10f1289 0x11140c5c387181e 0x6bc3b1419996da) (w 0x126c40741af8eea 0x6f613d8814836b 0x78602182350de9 0x23f211ac6e91845))))) (q (q (q (q (w 0xed4469894f0ca2 0x216c46284130212 0x1e0c55d8a8d02da 0x9c0288023113e) (w 0x1fac47b887300be 0x8f402d89010342 0xd440f988230486 0x1a3c35e86c905f2)) (q (w 0x9160d088730d22 0x10f4224875f1189 0x227c2568a890e0e 0x23dc0d087eb10e6) (w 0xa43a488228497 0x68443983510486 0x25546088aa884c3 0x1b24130841311a6))) (q (q (w 0x10c47382f7128e 0x17ba155c0ab0916 0xb02155c2ab04e2 0x7cc411891d05de) (w 0x874364894705f2 0x2ec13b80cd0512 0x234001867d0d5e 0x11cc444880504e2)) (q (w 0x2ac0d08873055e 0x132c4aa8bf2843b 0xaac209843d11a6 0x1b241308b6b118a) (w 0xbdc36089470e0e 0x10c2ed88e7043a 0x2ac12580ab000e 0x176c1228149028e)))) (q (q (q (w 0x8765f487eb0a82 0x192c122c24f11a5 0xc4c482824b8c9a 0x2ce2130c1a110e6) (w 0x23142248ac90ce6 0x3fc08081090f92 0x156c5e28cda8513 0x1e0c0608d87096a)) (q (w 0x5740b681d70fba 0xaae3f581a110e6 0x150414482610439 0xd24048421d8fd6) (w 0x9860cd85168123 0x135c1d884dd16b9 0x1a34269428989b6 0x1cf434783b10e1e))) (q (q (w 0xa2614480ff0292 0xac611f85a117ed 0x2782048c2cd0121 0xb420042b58532) (w 0xb56286846685a7 0x159216ec1cd06bd 0xee20f1c1ef03c6 0x89462742f3882e)) (q (w 0x73411c8d150606 0x26fc2e7826e8693 0x73411c81a10b26 0x9c0288d1518a2) (w 0x15a40f04361946a 0x8241b041e19846 0x31041148a1a86c3 0x9ec6b081ef1b3a)))))))) (q (q (q (q (q (q (q (w 0x7340d08869189a 0x202c0d08a1506c2 0x68450a43618342 0x8d611a887086fb) (w 0xee60d0805f1015 0x6da1e7c60d10c5 0x1a24546801b0ca2 0x27843c880c702ce)) (q (w 0x9ec5a882a305c2 0x9c0118257038a 0xd8443485d1193a 0x7341be805b0faa) (w 0x6843b683b91016 0x358413d856e8037 0x21a400d81b79a2a 0x6e0d0837d1016))) (q (q (w 0x105e0d08d611015 0x2194483897710c5 0x1cdc1bd8a1f18c6 0x15a46448c23046a) (w 0x13263b6886f081e 0x21cc3128b9518d5 0x1c3c39b8a8f10ea 0xdec11a8871143e)) (q (w 0x21b412184c91466 0xdf402d87d506c2 0x6c437840f1016 0x6843b683b910c2) (w 0x13e426c4235882e 0x4244c5887510ca 0x1cdc0a68267151e 0x1c0c3788a1f0d32)))) (q (q (q (w 0x103c3ea836110da 0x6c437845310c2 0x8cc5f080230156 0x9c37b88451ac2) (w 0x7341be805b046a 0x684405876d0772 0x36d43cb8864829b 0x16643b389b30f66)) (q (w 0x21bc436864d10ea 0x11dc4314233908a 0x1c3c5468871172a 0x1a5434788650dda) (w 0x262c23a82671b6a 0x534620823310ce 0x9ec0558023004e 0x2f8437b845304e2))) (q (q (w 0x21bc20782351a2a 0x218402d87d50036 0xd8440581cd0772 0x6e0d0876d06fa) (w 0x18344328a8d10c5 0x1bac395887319ca 0x25da0a6c37b10e2 0x8d643182338342)) (q (w 0xb40a68861070e 0x7bc29d8a330052 0x21b4437826f10fe 0x7cc3b6837d06c2) (w 0x6c11f8a35043e 0x5360d0880b039a 0xee60168a91079d 0x1a644c9814b0fa9))))) (q (q (q (q (w 0x14a4306871b10c6 0x68420684a90302 0xa41dc88611886 0xb843c888730eda) (w 0x27840558869036e 0x53412e8c4104f6 0x6c11f8a35043e 0x684405837d039a)) (q (w 0x53602488608037 0x6060d081eb11dd 0x53211ac1a10469 0x30c51987d5070e) (w 0x8fc0d0878103de 0x1f520a6c1cd0086 0xee406188610092 0x310413d887313c2))) (q (q (w 0x8fc10f8235029a 0x1db400d8043146a 0xdf40d0880b039a 0x1d343a88ce48037) (w 0x2a44344886510c2 0x7cc014802d1a3e 0x1f540288845146a 0xd8443680c31656)) (q (w 0x6044f080ab16a2 0x7340f8853b0546 0x31041be827b1a2a 0x202c131825504b6) (w 0x21cc1e7801b0342 0x202c0e68c9d0342 0x19343d4401b8342 0x60649a87a6829b)))) (q (q (q (w 0x60210fc60f0f19 0x1e544ea8aa9165a 0x1e9a11ac4af0f3a 0x120459d425d8fc2) (w 0x1e74318825d1306 0x19440c084af0966 0x11245d84361829a 0x1b4c1a584be86fb)) (q (w 0x188c31a875d069a 0x1b3c30f8d708697 0xd344cb83b98c6a 0x183c3c6834b08a6) (w 0x1e3c18987a10b32 0x1204349434b8f4e 0xcac58085ed0cee 0x9fc5958b97065e))) (q (q (w 0x182430780470f1a 0x77402343cf8f4e 0x2dbc3048753087a 0x776274831f1666) (w 0xd2c0ee83cf0f0d 0x1e4411a87a7095e 0x1ea432887a30caa 0x7761b087a10c9a)) (q (w 0x2aa43f083bf12b5 0x1e6429687a70f3a 0xe520eec18103ba 0x30c508423586e6) (w 0xd2e3c580670f1a 0x2ef21b0c0670f19 0x8c6118800909ea 0x271c41284e90299)))))) (q (q (q (q (q (w 0x1e1c1288bfd0d92 0x43c3b0843d0f32 0x264c603848b023a 0x1e3c3c883610186) (w 0x77432887a30696 0x1f8c3cf434b9a46 0x42422289d686c3 0xdf429c879918ee)) (q (w 0x2a0c31a84dd0be2 0x97432887a30b32 0x1ea4189879d02ba 0x1e240b687610c9a) (w 0x1e443c7834b03ba 0x18d455682f686fb 0x2da43cc85970212 0xdf43d0853f02f6))) (q (q (w 0x1e3c32687a90626 0x1e243d3860b0f3e 0x9741a5815f0f22 0x14fc2fb878a86fb) (w 0x183c3c6860b0f3e 0x2e0429c43958f4e 0x2a0c31a84dd0c3e 0x29441ca87a10b32)) (q (w 0x19443d1837d0d7e 0x1e3c32687a90626 0x7740ae87910f4e 0x114c1a6437d84ba) (w 0xdf41ca87a10b32 0x182c307879f0f1a 0x1e9c12e86510f46 0x1e3c32687a90626)))) (q (q (q (w 0x87c3d3437d8f22 0x166429f87a0872b 0x90c0f785c51c36 0x7343678c9d14a2) (w 0x1e441898395097e 0x5340f7c5690f46 0x1e3c12e837d0ca2 0xec44ad8798829b)) (q (w 0x1e843ca8adf04d6 0x313460a853b14b6 0x12fc0e689a70d92 0x19343d48313072a) (w 0xdf43c78791029a 0x53632887a304ba 0x30541c28aaf0011 0x7bc1ca81cd1466))) (q (q (w 0x9741be86510f3a 0x8c20f7c14d0f1e 0x5340f787a90a12 0x1e2c0ee825d0f3a) (w 0x340c3d0414d8302 0x51c34889e91506 0x2b1427d80ab02be 0x19443d181dd0892)) (q (w 0x13740a6834b0f12 0xfb40e583948303 0x1ea40a681810012 0x72c6de418184ba) (w 0x53427d800907da 0x31cc13f863e83df 0x40c3cc84490432 0x5341a587890f0e))))) (q (q (q (q (w 0x10740ca410383ba 0x13ec06b81ef0012 0x60412e8103032b 0x6543c341038f3a) (w 0x1ea43c88103063e 0x3bc1b041818f3a 0x40c18f87870302 0x19343c8879d0f52)) (q (w 0x8640e885f68207 0x1cdc3c6879f14b6 0x2384547860f0c16 0x10943ca82c70f32) (w 0x1e9c081814d0f3a 0x19343d486510f46 0xc7c47087188303 0x14e40ae81a30f0e))) (q (q (w 0x5343c885990302 0x19343d486510f46 0x8620c0c1dd0206 0x286a0cac2430a8e) (w 0x165c023879f0416 0x65438c86090c16 0x5740d18787063e 0x19443d1814d0f22)) (q (w 0x1e843d3864d0f52 0x289c04341d18302 0x1824023827f088a 0x109463b87a7043e) (w 0x6043d081d10a72 0x40c0a681dd0f3a 0x289c46d87988303 0x1e7c4e3827f0b2a)))) (q (q (q (w 0x182430586c9008e 0x1ea418f819506a2 0xd441a683b8832b 0x1e842cc88e103a3) (w 0x1e1c18f8395032a 0x100c29c815d0346 0xd2c3c487910302 0x1ea432887a3029a)) (q (w 0x1e9c0ee81030c9a 0x1e7c5b387a08207 0x182c2cb8599008e 0x9720c0c1d10c12) (w 0xc2c307878d1656 0x1e9c128816d0302 0x1ea408187610f46 0xd2c3c4814d0c9a))) (q (q (w 0x1954081c6510f22 0x6066258046829b 0x65626f84e113dd 0x5746dc8cd30f15) (w 0x7763cd83470fd2 0x11a0f7cbbf008d 0x124416421f8586 0x12444f42318ed2)) (q (w 0x5bc469425d8f06 0xa7a161c7eb0f06 0x2c40a6429f8aae 0xd2e2f78046858f) (w 0x34da1a6cb67008d 0x47450042c7858e 0xe1c01584a286c3 0xdf42aa898686fb))))))) (q (q (q (q (q (q (w 0x24940e587e286fb 0xdf61be88f107da 0xd0a1cac3b10945 0xd0e2b083ff0baa) (w 0xee655d8a3517d1 0x23241a1894111bd 0xc2406283c711ce 0x2cfc018895d1522)) (q (w 0x21044928099130e 0x247402f87490772 0x25321a1c37d11ce 0x193450c437d864a) (w 0x1f2446286a51b36 0x1b9438443cf91ee 0xdf443983cf05be 0x26412181c91642))) (q (q (w 0x28d466482411082 0x8c1a1889f11ce 0x1fac0158115023e 0x1814664437d8236) (w 0x21cc482830b19ee 0x8dc4b5827f0556 0x247c5f4891b0342 0x45408d88c506fa)) (q (w 0xaae07f88e7023e 0x1e045f089fd19b5 0x294437681e086fb 0xdf4055814b0d2a) (w 0x1a9c13c88fd081e 0x90c02181cd11ce 0x1fac028878302da 0x8e4184801b00b6)))) (q (q (q (w 0xd0c44f83b9039a 0xae443941e18556 0x14412183590f06 0xc2c12082390086) (w 0xb7c4cf809e84f3 0xcc411581910492 0x385466d8225065e 0x1c0c5d48192813f)) (q (w 0x1e0c20782b302da 0x96c47e827910e6 0x2a043e681c904b2 0x1341498307013e) (w 0x7844208099130e 0x2661558343113e 0xaac04c8bdf123d 0x27e0d089868133))) (q (q (w 0x241204cc2050131 0x249c18d41918c9a 0x64e50b87d50152 0x2a64fa80a913f1) (w 0x2a40f0c163059d 0x7743c840a98326 0x1d940b4876084f3 0x5fc0b687888557)) (q (w 0x26c47b417f8556 0x42418982f68137 0xae618982f88557 0x99a16fc3130bb9) (w 0x2c321a1c40d1386 0x286c023435980a2 0xee663d87ea86fb 0x11a1e7c449008d))))) (q (q (q (q (w 0x9f4023427b84f6 0x105e2f5804684fb 0x11a20ec5e9008d 0x14fc02344498bda) (w 0x11de2ed860288eb 0x11a264c5db0a89 0x179c02345098bc6 0x145e2f080468a1b)) (q (w 0x11a227c5db089d 0x1114023453f8bfa 0x11462ed8450888b 0x11a143c5db050d) (w 0x2654023427f84fe 0x152e2ed8a148a8b 0x150a2abca8d008d 0x2ce402345438bb6))) (q (q (w 0x159659d80468ac7 0x11a2b4c5db1771 0x24fc02345839612 0x11c623880468b0b) (w 0x11a2c5cae3008d 0x118c023459d8e6a 0xf361e6804688c7 0x11a2d2c907008d)) (q (w 0x1b8402345a99306 0x173e5e780468b8b 0x11a2ecc5db16ad 0x176c14145dd9442) (w 0x17862ed8bdc8507 0x11a2f1c999008d 0x32cc02345e59922 0x17a667d80468bcf)))) (q (q (q (w 0x11a2f5cb01008d 0x2e6402345ed92d6 0x17f668f80468bdf 0x11a301cac5008d) (w 0xe9c02343e987d2 0x18165b58046874f 0x11a309cba3008d 0x2054023461f9212)) (q (w 0x19c659080468cc3 0x11a339c8b1008d 0x176c34246759b0e 0x1a162ed8be88cf7) (w 0x360a346c5db0e7d 0x176c70946938bb6 0x1a9670480468d37 0x1042353c955008d))) (q (q (w 0x8dc02344118bb6 0x9261248046846f 0x1132142c5db0509 0x24023444d8bb6) (w 0x1ab64ad80468013 0x11a357cb2b008d 0x2ef402346b792f6 0x1afe55d80468d73)) (q (w 0x214a360cc4d008d 0x72c02346db8bb6 0x7960f280468397 0x11a370c5db1735) (w 0x1a2402345958b2a 0x5ee0bd80468d13 0x11a371c8d1008d 0x190c0234315862a)))))) (q (q (q (q (q (w 0x1b9649480468c87 0x11a192c325008d 0x10fc02341bd837a 0x87610e8046887f) (w 0x11a0ccc199008d 0x254023439b8736 0x3be2ed80ee812b 0x29ca023c1b7008d)) (q (w 0x6de08d8a0106b6 0x17841e78d5d04e5 0x16ca1adc11b1936 0x13c462b86770c86) (w 0xa4c2f0805b0a46 0x53c1e545db840a 0x29f42a8837704de 0x6dc4958a4909e2))) (q (q (w 0x271464d85db06b6 0xc1c097802f065e 0x81402d811b1402 0xc2402d81b70af6) (w 0x4be08d8205060e 0x31046e3800f1a49 0x29f413988e71aae 0x4cc1988af3059e)) (q (w 0xa4c1ad830b025e 0x16c10281b7060e 0x3e50880bf0236 0x1d7a052c0a50281) (w 0x1b5c3e4412f887a 0x60c0ee413391a6 0x7762058b04836f 0x20a21adc6551051)))) (q (q (q (w 0x263410c43778c9e 0x15ee075807c8797 0x10ca2edc16b0d99 0x5bc36644338c96) (w 0x8441bb416f9066 0x201a1bbc00b0c9a 0x5943e8464387ae 0x1ebc32a800b1066)) (q (w 0xdd423683ae8dcf 0x20a40b186cc88db 0x3622373c7af0dce 0x1b9a374c6e702ba) (w 0x14cc6c746ef8066 0xcd4656453398ee 0x20a424c82108deb 0x3f448b80750dea))) (q (q (w 0x1266373815d106e 0x20a4108810f164d 0x14cc24c80a1195a 0x20dc37486ef00f6) (w 0x201a24cc6e702ba 0x126624c86e980a2 0x32b44dc845d0285 0x57441b82e905d6)) (q (w 0x117607680e70dce 0x1ec03e842b04d9 0x7ac150835484db 0x142c52f80830286) (w 0x1b9c0ae883718ee 0x89403a450b86ea 0x1ec03e826d122e 0x142c10883d71632))))) (q (q (q (q (w 0x1b9c0ae883706ea 0x20a424c80ed01ce 0x84458c815880eb 0x57441b80750972) (w 0x1d6414849901ce 0xfc25c86430421 0x1b9c41b882900ea 0x117203ac49901ce)) (q (w 0x1b9c03a8a95007a 0x31dc29c40758932 0xa8408a833e87af 0x141c52f813b0286) (w 0xdde373837702ba 0x84222ec225067d 0x1b9c1a38377138a 0xdde24c80df0dde))) (q (q (w 0x26e403d80230271 0x57417482eb195a 0x9b225cc0df0dce 0x43c669851f044a) (w 0x1ec03e8c770422 0x12e441483770dd2 0x1b9c0ae883701be 0x842136c6ef0932)) (q (w 0x20dc03e8c7702b2 0x9b407a80a30dde 0xdde373807502ba 0x31dc17681eb0105) (w 0xd1c1bb8b190422 0xbfc3778499106e 0x57413680f50146 0x8b2176c6e700ea)))) (q (q (q (w 0x8c0208379133a 0x26e4041807b004a 0xbac54a8cad1082 0xbfc05182ed1052) (w 0x1d4377826d01ea 0x1b9c0ae88370932 0xde4012804080eb 0x57441b81390146)) (q (w 0x85c41440418dce 0x20cc37380411372 0x20a458c82108083 0xd54050851f066a) (w 0x4c01186e70082 0x1d4034806b0022 0x14e401182608083 0x1ac034804101ae))) (q (q (w 0x1b9c0ae883700da 0x201a020c0750026 0x45c25540699992 0x12d4154829b0892) (w 0x89429c8355016a 0x574008806900ee 0x1b9c03a801301ae 0x3ac1eb4069906e)) (q (w 0x1ae00980d70146 0x35c01f80730681 0x1a409d40738026 0x35c03580730286) (w 0x4c373815d106e 0x2b34108406980ea 0x1b9c0ae89b91052 0x1a402080750022))))))))) (q (q (q (q (q (q (q (q (w 0x54c06e85f480d7 0x1d4373815d021e 0xd8a039c06b0082 0x84441480e31272) (w 0x1ac0ae806900e6 0x4544d140f580ea 0xf7c1bc846b0892 0x20dc54a82650102)) (q (w 0x12f210bc6e702ba 0x1c8410b80f908da 0x5743738139106e 0x258c1ed83fc81f3) (w 0x3e4004839b06f2 0x1ac0208011016a 0x1a403982111052 0x4c41b86e714e2))) (q (q (w 0xeba020c0f500ea 0x10401f803d152a 0x20a4373815d106e 0x3d403480730422) (w 0x3a465683628083 0x3d6373815d0142 0xf40388a9506c5 0x20a407a80410286)) (q (w 0x1a403580730422 0x106373815d00ea 0x1043b4865502dd 0x1a4005863880d3) (w 0x5a41ad40418082 0x1043c6800b0fa2 0x1ae138844880d3 0x1e3403485db1065)))) (q (q (q (w 0x18cc00240698082 0x18cc5bf40059052 0x2752038c0691052 0x1ce2448bdb088a) (w 0x1d64c380b50011 0x3fc08489d31061 0x3e627d800881eb 0x247c4c38b3f00e5)) (q (w 0x5be05a883713ee 0x12bc6fc80f50e89 0x1a3c039852d1552 0x1b2448f8987167e) (w 0x1a441b816f00e2 0x195405a800b0fa2 0x1ce3268843104e 0x9ac13b81bb03f1))) (q (q (w 0x251c52d82ab05f2 0x2ec06680710d92 0x1aa4358867d0a7a 0x1fc433180030e3e) (w 0x42441483131056 0x27dc1cd83d68007 0x261400180ad0f1a 0x20f43058075130e)) (q (w 0x12c05581a30ca2 0x13044be89310462 0x2c3e88069106e 0x20b44208827016a) (w 0xf3c5e6400380e6 0x261405a84fb0636 0x3292001c0031062 0x24429981f300da))))) (q (q (q (q (w 0x20f412882470ed2 0x3e425a86510a72 0xb5c0cf89850636 0x2dfc5dd80710592) (w 0x1a4434786bd0d92 0x20dc41a88290006 0x1cc42080b500d2 0xe4f58655104e)) (q (w 0x3552036cd551681 0x16640e8407388ea 0x2eac18580731076 0x1934420884300d2) (w 0x20a412880b50006 0x201c328883d0caa 0x246420860b1072 0x165c2cc834d1075))) (q (q (w 0x7243ff40ad907a 0x1a41858c8103a2 0x20f432a88291086 0xc32686511082) (w 0x194442180ad1756 0x14405a80030c9a 0x20e40488769100e 0x36c2001c8410c16)) (q (w 0x7f43a44045808a 0x1f2408288c48123 0x2ee1d08c00815b 0x219a07ac18302e9) (w 0x3d613c80f5198e 0x2520b7c11f0b9d 0x1aa04ac16f0bfa 0xc6459782f70be2)))) (q (q (q (w 0x1ae4218069104e 0x1ebc34480ff023e 0xf3c538896117ea 0x1c5c38d866d09ba) (w 0x20dc372852b1066 0x5be0348493105a 0x342425b800b0189 0xf3c372816f06e2)) (q (w 0x1eba0b7c83d106e 0x3424281850100d6 0x2c3e881470156 0x19b434c83cf01fe) (w 0x14ac41985250e36 0x13742498069106e 0x1c4421406b8dca 0x2bb43d785050ca6))) (q (q (w 0x2ac4a086cd00d2 0x209c0358605154a 0x1c6c34c86d3079e 0x20dc29588330a4a) (w 0x1b9426e849300d2 0x194c002406b82de 0x18144a080ab0f1a 0x1fc441a84d107b6)) (q (w 0x1a0c34c86d31056 0x14ac41985250e36 0x13742498069106e 0x5bc00587d10dca) (w 0x161e7806b16c2 0x2a4c2ab406b878a 0x1b9441b891700d6 0x2e843e84005800a)))))) (q (q (q (q (q (w 0x3fc549811d0806 0x2abc2a088330786 0x20dc03485c516da 0x1b9426e8095079e) (w 0x1ae00286030156 0x13e4325810d1065 0x27a43878bc11086 0x2bb42cb86910d1e)) (q (w 0x209c3e887af0b26 0x340c08e817b0bfa 0x1b9426e806909a2 0x1ac41686030156) (w 0x155a035c3cf000a 0x1f42035c06b0792 0x1d7434c8aed13ca 0x13740348637165e))) (q (q (w 0x2abc41986030156 0x210c53887af0632 0x2542a0838512c2 0x1b9441b80050b4a) (w 0x9c409386cc80e3 0x209c03885f10892 0xf3c41587f1106a 0x2abc4198a710f5e)) (q (w 0x15041c289611086 0x20dc00285a5012a 0xc82038c06b0dca 0x1c45b085fd004e) (w 0xf3c03585410abe 0x1600285a5012a 0x234a035cb7917c1 0x103429440719826)))) (q (q (q (w 0x237454b8874812b 0x3e0078218821b 0x321a093c9b70431 0x25c41b416f89f6) (w 0x154c2a886bb134e 0x113422840978432 0x36420bac3ed0396 0x25c4fa89d50e76)) (q (w 0x60e1e2892282f7 0x5ec0ddcd170889 0x6ec4fa417b93ea 0x8d44b283f88377) (w 0x325c12741f9812e 0x5ec3ef802d004e 0x27d424381bb03f2 0x5ee4fa84871246))) (q (q (w 0x6ee029896307f5 0x5320fcc1090b0d 0x4de4c5817f026e 0x25bc0fcc1f91261) (w 0x4de0d08137087a 0x9bc20986510d35 0x4dc0e5830114f6 0x90415e891d07ce)) (q (w 0xb40158a35047a 0x6840608219078a 0x2ac0bd89230762 0x4de491802707da) (w 0x111464b84130db5 0x14c1ff842512c6 0x248c015802d026e 0xac09d4137812e))))) (q (q (q (q (w 0xaf433042118042 0x114451a82410a82 0x9c01683c7026e 0x85e0cf8210826f) (w 0x27ca09bc1370431 0x248a099c8c50266 0x25c0dd4137826e 0x4de0c181368377)) (q (w 0x133c1e286271719 0x121c1e28921012e 0x66c1c74183826e 0x8c40e5823a8463) (w 0x9861f6814701fe 0x4ca136c3ed0395 0x9b4306822f0462 0x4cc2128b288267))) (q (q (w 0x112c18d8465087a 0x4ce2558c5308a2 0x8c4136c029192d 0x1c2434c82610152) (w 0x14c23281a10266 0x11442258373071a 0x5b400d413398a6 0x67c09042618ee6)) (q (w 0x12fc18583110f72 0x28d2137c68f0d92 0x8640cf813b003e 0x52c11d80ff0086) (w 0x9bc4f9419f828e 0xc6c1308233033e 0x112c2328c5302ea 0x8ce51c8218833f)))) (q (q (q (w 0x11a11dc37314b2 0x73411f85d11222 0x8ec10c805f146a 0xe34099819f012e) (w 0x60c225845106e6 0x121c063817b0156 0x23744224133826e 0x4cc065410d821a)) (q (w 0x5ee4998872826f 0x2c2a0c1c9cb082d 0x67e09b84870c4e 0x1a211dc19d0275) (w 0x300c6d042618c2a 0x4dc243892284df 0x192c3f64277878a 0xa6e09989f884f3))) (q (q (w 0xb5e41881f9104d 0x53c02f82d30e91 0x13c20a7c4c91812 0x53c0ea805f05a6) (w 0xb5e30a82d6829f 0x17840eacc0903a9 0x115c12f874885db 0x8c40ea82ed05ae)) (q (w 0x10041d8802d0056 0x28bc0a78a5900a6 0x4cc21e80ab018a 0x11940cf84c90536) (w 0x120c243856908c2 0x115a0a7c277026e 0x9ba0eac15d0422 0x67c2648137029e))))))) (q (q (q (q (q (q (w 0x1434184414f8266 0xb41d48bd7033f 0x2f6c2ac84010332 0x940cf8c088333) (w 0x2b020ccc19900be 0x120c2e081990046 0x4cc09b8487029e 0x66c3a189808333)) (q (w 0x258c02981bb0066 0xe5410c419f812e 0x4cc13b8da884df 0x36c413781f885af) (w 0xa6c0cc843d05ae 0x2ac0998137090e 0x1d240508c328333 0x17c25182d30422))) (q (q (w 0x262c6d98219012e 0x53c22289630423 0x5740628137090e 0xa6e04b81330332) (w 0xde2108c15d0421 0x6ec1dd80210e86 0xa6c10882d780a6 0x4dc243814f088a)) (q (w 0x4cc0cc815d018a 0xeec28a4211812e 0x144a0cfc1bb033e 0x248c4c583bb0c9e) (w 0x111413b8211033e 0x31409b8487029e 0xb5a0a7c1990266 0x13c20ccc09712c6)))) (q (q (q (w 0x108c22284c90d1a 0x128c1ff802d13aa 0x53c10c88f500be 0x25c0998137090e) (w 0x121c29b88088267 0x255c22841378266 0x4cc4ea8461026e 0x157c2f24137812e)) (q (w 0x1d543e082410502 0x46c4048a990052 0x19543268537136e 0x4cc0308423084a) (w 0x25c4ea8137088a 0x121c06441378432 0x17454983ff02ae 0x8ca064c1370266))) (q (q (w 0x30c335844b06e6 0x55a09bc1330192 0x53e29b805d045e 0x67e09980c30635) (w 0x8fc04881cd0419 0x30c0a781368377 0x27b2064c1330192 0x112a09bc0610376)) (q (w 0x28e20a7c09719be 0x53c1b983750876 0x5d42aa8157026e 0x30c06480611166) (w 0x279c23f41bb8266 0x6ec10c420d8a52 0x84621387728377 0x149452a80571ac9))))) (q (q (q (q (w 0x127423f86fb0e1e 0x55c1bd864b02ba 0x8443358a9307fe 0x2f4064843d0156) (w 0x1740dd819f0186 0x28cc20940578266 0x17fc10641578aaa 0x100c2ea815706f6)) (q (w 0x4dc0a783731472 0x61410c88b30aaa 0x2f4064843d0156 0x5d402e81bb033e) (w 0x4de02b81330186 0x21943258ce70369 0x68421e83b1078a 0x55e1bd820c829f))) (q (q (w 0x53c1fe84010806 0x4dc15b87910936 0x2ac02e805700c6 0x2f40d080c9087a) (w 0x1d1c0dd819f0266 0x314a02bc0c90266 0x186c18d4063899a 0x174018800a8193)) (q (w 0x3682018c0570266 0x37f202bc03116da 0x97c64e807b03ce 0x7f44d5801f033a) (w 0x15c2f74133812e 0x249427882090a82 0x17c01881a116da 0x1214258895e80af)))) (q (q (q (w 0x17c02b8137812e 0x209c1e9884280af 0x1f4403488331062 0x32c02b8218829f) (w 0x112202bc1a1018a 0x48419c8b71172e 0x4820bac1a10012 0x1ec1ef8269102e)) (q (w 0x8c01d8dc300fa 0x61604b8115022e 0xfac19c83370b75 0x1324485419f8242) (w 0x6d601483e50782 0x19dc10c81c91565 0xcd419c83370b22 0x70c0da8121033e))) (q (q (w 0xac011803b02ea 0x10dc08a8029022e 0x12c425a819d030a 0x1d20bac0971282) (w 0x674522823b0342 0x5d404b89410076 0x120c07080e701ca 0x68406280cb1bf6)) (q (w 0x7b420440e180ae 0x25c6f240e783ce 0x141423b82ac82eb 0x220c2c5a5050e) (w 0xa0c0c2419f889e 0x19546d341858342 0x8434481850c9e 0x4e400b8373074a)))))) (q (q (q (q (q (w 0x714019819d027a 0x5d409c8039003e 0x67406580e301ce 0x38402b81a1018a) (w 0x29ac4d54039812e 0x3140ce803901fa 0xe604b80e10342 0x6741b182530431)) (q (w 0xec6ef813e81cf 0x39c2be81c48077 0x28406f819d06c6 0x25c0d080c50072) (w 0x32740e4891e8073 0x6840ba821904b2 0x7b40fb40398072 0x4ac4d580fd03ce))) (q (q (w 0x8c0ce833702ea 0xd8a06fc0970052 0x39e0ce82eb0afa 0x28400b8da70241) (w 0x71432a864f195e 0x67411e82531356 0x37c0738219012e 0x8c08b81150052)) (q (w 0x68406280e10072 0xab42358476802f 0x7140908009050e 0x1f4132835d01ba) (w 0x74011819d0102 0x45c08a80df01ce 0x31402b80e10072 0x25c32781a10196)))) (q (q (q (w 0x1dc65781c480af 0x25c0ce83631b86 0x3f40718bfa81fb 0x74011819d00ae) (w 0x38401c80df01ce 0x194c00b81a1018a 0xe604b8378802f 0x2a7202bc0971281)) (q (w 0x25c4b040df812e 0x38e04b89d481c3 0x257a073c0971551 0x25c2b240fd812e) (w 0x5d604b81c48257 0x29c20c2c097122d 0x25c2d4419d812e 0x6ee04b8ba6836b))) (q (q (w 0x2e320e1c09712b9 0x25c4f141c5812e 0x7f604b8c7683ef 0x2fd2106c09714a5) (w 0x25c6754211812e 0x8ee04b8d088467 0x1a9a129c0970c09 0x25c1db4259812e)) (q (w 0x9de04b86b884cb 0x33c2140c097155d 0x25c06b4283812e 0xa1e04b842a81af) (w 0x367214dc09708a9 0x25c4b142ad812e 0x69604b81a485af 0x15aa176c0970dfd))))) (q (q (q (q (w 0x25c2b742ff812e 0xc6604b843e8603 0x3ba139c09704e5 0x25c11b40ef812e) (w 0x11e04b8046846f 0xeb211ac0970469 0x25c4d54321812e 0x25e04b852a8683)) (q (w 0x37d21a3c0a10271 0x243a1a6cb6d0062 0x16521aac36906ce 0xef42f4803908d6) (w 0x2e821adc4750b06 0x2d6a1aec0df0156 0x1ed4486840b02fa 0x137427c850510fa))) (q (q (w 0x5d20bec36706ca 0x81c3098201034e 0x712039c47500e6 0xbcc0734201878a) (w 0xde6307888886ef 0x16941c2828115ad 0x14b456b438d879e 0x2d121c6c3cf071a)) (q (w 0x1834444438f8792 0xe341d0c879072b 0x22043058888874b 0x2b5a1d2c3a5075b) (w 0x220c56f888b02fa 0x1bac39581a110be 0xd9c1d2887d121a 0x20ac1b5888506ca)))) (q (q (q (w 0x5f61d083cf06f2 0x5f42fe83c90ce1 0xe84444860b1102 0x1374201835c82fb) (w 0xd742d3880c86bb 0x7408b87d708ae 0x2b5c2ab80ff023a 0xf3c0be8877078a)) (q (w 0xde441581a10742 0x1f5a0bec3a510fa 0x3fc08e8a9306ba 0x28c417f85570cbe) (w 0x217c11a865b078a 0x21f41bc882b0342 0x8d61e7817d074a 0xbfe3b784691019))) (q (q (w 0x5f407f80230a62 0xd761d2887d0fae 0x2ac013834305fd 0x5c41ae82530aae) (w 0x20ac0d0885f0fae 0x5f41d2887d06f2 0x5f611a88770bfa 0x2b5a11ac0c30d49)) (q (w 0x20ac11a817d09ba 0x5f61d083cf06f2 0x21f2129c60d10f1 0x138c3ad42ff8ca2) (w 0x21f418581710687 0x1adc32886af0fae 0x68442f864b1116 0x20ac444817d10f6)))))))) (q (q (q (q (q (q (w 0x94e444825306f2 0x165c33784e305fd 0xd9c445831316d2 0x20ac0d0885f06d2) (w 0x211c0be887b06f2 0xd76325847504a6 0x5c451a805b0fad 0x1cb43ad81f3101a)) (q (w 0xda41b5836709c6 0x217c189817d10f6 0xbfc1bc882b0342 0xd74441864b1116) (w 0xeb44448253108e 0x102c0db86fc84a7 0x217c1b3836510fa 0x22141bc882b0342))) (q (q (w 0x220a17fc79304a6 0x182c56f888108ea 0x3fc265870514f2 0xdac1b381e50ce6) (w 0x9fc129888506d2 0x222c44483791056 0x28d20f2c17d10f6 0x20340288881040a)) (q (w 0xc2c1f7876f0c16 0x2ac06186af0fae 0xe5443c81cb03ca 0xde441581a110be) (w 0x72e4448253110a 0xde441582371019 0x11d42fb41cb8396 0x8161698a3483cb)))) (q (q (q (w 0x17c3058881070e 0xe8443b83791056 0xae2169c80d1112 0x193451a888b03e6) (w 0x19b408481a110be 0x2214486887d0e12 0x1c14376880d04a6 0x211c0be887b06aa)) (q (w 0xd9c1b282d30396 0xae61d683791056 0x1c2412886d317f9 0x65c26587b50ede) (w 0x264c0ac80ff031a 0x217c1b483670186 0x211c12988850342 0x20ac0be887b0396))) (q (q (w 0x65e15c87d706f2 0xbfc0c380bd02a1 0x3fc3da899310f2 0x1bac51284cb0dae) (w 0xd9c1b2887d121a 0x21ec0e5884706d2 0x94c44282d302fa 0xde441582b90fae)) (q (w 0x5440cb83a082a3 0x61e0c68d0682a3 0xda426581050f6a 0x1bac51283550fae) (w 0xb4c0a8804307ea 0x5f443d836706ca 0xbfa0c6c1cb108e 0xde4415887907ee))))) (q (q (q (q (w 0x1ed41aa87d701fe 0x6341b484cb020a 0x5f443d81cb108e 0x10c1fa86eb144a) (w 0xd9c1b282d302a2 0x7742548888832f 0x65c52e8793036e 0x1f5c3da818d10fa)) (q (w 0x132c1aa80ff020a 0x10c1fa86eb144a 0x72c42382d302a2 0x5f443d8253110a) (w 0x217c1b4836706ca 0x4161bc882b0342 0x41608286091111 0x5461a681850cf1))) (q (q (w 0x1a641a9869d0295 0x12bc07e417d8da6 0x16ca07ec387069a 0x63623a81cf0c9a) (w 0x16c40da83730255 0x10741a5829f0b5a 0x6042c281e908ea 0x16b40da419786fa)) (q (w 0xdcc22281bd02ea 0x6042c281e908ea 0x60a0dac18d032e 0x112c613848f057a) (w 0xf7418c8197036a 0x16140c0847506fa 0xdc42ee4183831a 0x187c2318c270afe)))) (q (q (q (w 0xb41e6822304f6 0x16140f484750306 0x4aa0c0c18d0302 0xe41c2844b0c9a) (w 0x60e0c0847507ba 0x6fc2bf83c70bcd 0x1114328818d8b7e 0xdcc1ee867106fa)) (q (w 0x162a0cbc4750306 0x16b414f85790d42 0x11d420e818308c6 0x1b42f741b5832e) (w 0x122c665857f057a 0x6d42df818d037e 0xf7418c867106fa 0x11d40c1846306e6))) (q (q (w 0xf32036c64d032e 0x1772016c06d005a 0x19341ba81838ca2 0x636036802d0b1a) (w 0x11d40e0827b1681 0x65c6478222832f 0x18020cbc4750d82 0xe8c2bf81f10382)) (q (w 0x32620cbc475032e 0x65c2f286730382 0x112c24385b30416 0x11d401c85ab0256) (w 0xb42c6864d0302 0x60a0c0c18d00da 0xb42c6864d06e2 0x215a016c18100da)))))) (q (w 0x1ffc035406d83f6 0x1c6c02180ab0da6 0x6c38b8ae915ce 0x14e2035c40b039a) (w 0x7f429c418189f6 0x63632a88748307 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,123707273224246),(2,986406528108871734),(4,995415378846400626),(5,12215115830),(6,132506923425967),(7,14429937823),(10,864778000343892001),(11,106113476567191),(13,15503646784),(22,1058472921126355058),(24,14161666199),(26,6494033124652429222030),(27,114363102503057),(28,14228750536),(29,61964384996721368115658894),(32,100065826226209),(34,132503634886711),(35,8892371076209278574706),(38,450590),(42,10671497359),(43,119311441690777),(49,121510397894859),(50,279801350429790208583092281358),(51,1302583),(52,12214255649),(53,38385170492560083569136931201177870362),(54,1080964527627829306),(55,297137347494716231541116469282),(56,1135030266030391389),(57,8855495628299160641650),(58,121510666289334),(63,515043206896254627164032450700),(67,8486475169637500330190),(69,34458075608697675058839570),(72,113811266068653),(73,37782879903088132489469969),(74,12986944725439192760337),(75,1013431426891849943),(76,12550791288),(77,4746393368536256137195623459061777),(78,123615100291544634567647238),(79,1753281),(82,66498779238556251163148428),(84,105563720744993),(86,981870488727281691),(90,1491059),(93,127008157278374),(100,1753143),(103,15503646887),(105,86441553675610017862246425),(106,968380033428308121),(107,123709890822301),(111,995413729243439254),(112,139103053766856),(113,123709286916303),(115,123709622509772),(119,8523409193480435769459),(122,1008911880117485601),(124,8302030246898272804978),(126,1040455223410811022),(129,1013428126544494616),(130,67),(131,29319808829428677921341469),(133,309521584070553912365539541018),(134,1135012671697158205),(136,1925291),(144,544759510679549847462653173908),(145,10671497271),(147,113810192195738),(148,264946977058585738679398121486),(149,9298217486069867888754),(150,4685689757393953241241532473016346),(151,104579868404599722252656671),(152,6899870500373311791134),(153,58337127927033514234617998),(155,8006855315719552426126),(166,123709487775768),(167,5111721883151140974732571075592214),(168,1040453024387555530),(170,86745039536134485736423450),(171,492729455333725819393146093590),(173,1884215),(175,864778000343957537),(176,1013429227600052344),(183,1013430326775996573),(186,12081004712),(187,10671595670),(188,1008911880117420065),(189,708167596012793995236951728150),(190,1072108970650359255324858507286),(191,711652313672458273),(192,8302021240248908120221),(193,8302025743848803926161),(194,14832836817),(195,15100797085),(196,15100985468),(197,69823399137573463825432678),(198,138553565610048),(200,15100510328),(201,864778000343236641),(202,117269494288334069109948482),(204,7822351841238105399441),(206,121510733349021),(207,8154442783510117376206),(208,1581239),(210,824257699667894444),(211,1040455770481967273),(213,1008911880251703329),(215,539789010548616072404778049552),(217,3911160132179417456680),(221,139103053611165),(222,8338910223695510675570),(225,1040449725315334286),(226,986402131404865678),(232,309521583996838996413585424416),(233,1035927981665935533),(234,67707963380147954063147041),(235,1008911880251441185),(238,34155733468823776722993184),(240,85766269313055),(241,127006882013353),(242,8855495628298892206194),(247,1017933926738837618),(248,1080990919330046118),(250,16913359074),(251,1139531116342493384),(252,27506087995559712257204246),(254,123709286916241),(255,1058442131310518414),(256,120410416038030),(257,1040418382992457758),(258,8523328116040612044942),(262,132505379938511),(264,121510599155912),(265,1414190210337841178),(267,8302025736698287300756),(268,174),(270,4746653364659077178382125707517984),(271,1032479775902164654429017956383),(272,12987052816778924843040),(278,1753209),(279,117661637206171),(280,8117274542246364086417),(281,106115557187752),(282,986406528176349298),(283,1139513522344288370),(285,995413729243398294),(290,1080990369439998072),(292,986406527706718322),(293,139103657451640),(295,131956831871073),(300,8302003222002040750194),(302,927820696128839695),(304,12214755361),(306,8302021240799134081227),(307,10551893412126692392977),(309,109412398870107956041179215),(310,127005875200142),(311,13893156939),(313,102816082550938),(315,69823546729544850863652978),(316,132501755363358),(317,100617462112370),(318,102816485367922),(319,102816619585650),(320,123709890977992),(321,1013431426757615773),(322,8523413677836462268531),(323,132505379938449),(324,542281209391555010140188172302),(326,309519165923766794971609792538),(328,12986944727088460570656),(329,102816485294234),(331,128150416794022560659816468),(333,4239479217460481894408915371786376),(334,123709890478110),(341,94905288935630121780789279),(342,98967926169768),(344,596754805238559823592804253838),(346,8523229028602338467990),(347,1008911879848984609),(349,131956899332279),(351,15771877406),(353,1008893187614244897),(355,1013393482733314071),(357,1035913680564756539),(359,1277980),(362,16617317561419301641822435184342130694),(363,116562259992721),(365,1292566082363932698),(366,824254950284402785),(367,2535585955985303166299219354181646),(369,37783101309053012942479389),(370,309519165923793816569373777949),(374,72844680538322124993282214),(376,4868357715826667284900997350473759),(377,1058469621383405766),(382,8855419042361449373723),(384,132503232192687),(386,16980074653),(394,309519467786282299260091490318),(395,8855491084563197567006),(396,1058472920589369458),(397,1753174),(398,8634058098081557733406),(400,98967926202513),(402,869297544567799922),(403,1187983),(409,87421443293329),(416,106115288629401),(417,37783396411922195417628704),(418,9298023808193931870364),(419,56826191963904516446953612),(420,69823841746828046554751146),(422,127008090284239),(427,9298023790048297885727),(428,7453272829182474403985),(429,8892389116448727556210),(431,126456119107681),(432,120408268603551),(438,129207382007967),(439,14499591248083033849922),(443,8670983143871089336518),(446,1062978720179241074),(447,12027736550504451858438),(449,132501889867921),(454,1040455223679311986),(455,129207784669403),(461,968391028141899890),(462,15503646896),(467,986406529921523826),(469,4543769840547211261093262703976465),(476,711652310518538270),(485,123705729663121),(487,120410953375858),(488,307042076882487431396084695084),(494,129207784546474),(499,15436824666),(500,1049459124130234482),(507,824246153520562329),(516,1441958),(520,8486484176836486152307),(521,126456119378017),(523,134155586650226),(527,240188176272882659873069162527),(528,87971601760399),(534,39881586467469552325583787078661169178),(536,10552217703737335218207),(537,9335061422526355308744),(539,1080987069898670224),(540,12987016787981905813536),(544,12470512451469814947858),(546,118211795902578),(547,8043618172539943247899),(548,134154512908402),(551,119860996235379),(553,15503646769),(555,1008911880251736097),(557,871610736541905742518072639502),(558,9298023808194401697969),(559,13960339627),(561,124259109585010),(563,123314123386405014953541657),(567,1058466322915647630),(568,9335020892325443477618),(570,129208120270962),(573,29319845736439718850330655),(582,129207382007965),(586,123314123386405015691821122),(590,123155503587415),(598,1059731987518848873676346228762),(605,309512515282083774287235506190),(607,11806956639297712128032),(612,15705333875),(631,10551803340134145040398),(632,1035927981598785678),(633,2515266406971510306941989988876316),(644,134705409581170),(646,124808731189362),(647,1035951072483721249),(648,127005875363889),(651,134705409843314),(652,12987016787981636993041),(653,8301958157414907936913),(655,56825306493165181198278796),(656,990912325283471514),(657,1058448728514699406),(664,3579082724898160984081),(666,710632896440371636154793197594),(671,139104664330354),(672,15705358563),(673,15436898419),(674,1017931727581134962),(675,129204428857489),(676,16443400371),(677,12885844032),(678,8707854109071897649292),(679,138553901154425),(683,986406529451376754),(685,11745468561),(686,309519165923789306921090285597),(689,1135031365140103282),(691,1040455772025577647),(694,15033966688),(696,911220587444230069240163860512),(697,1085494518957351078),(698,13282196222757367775272),(701,537328847096122236276697055372),(708,1515689),(711,132506252337323),(714,1058466873409724530),(718,124259646742642),(719,11812552846),(720,1085463728604979342),(721,8855419053355559501905),(722,986407080079966322),(723,986402681496395916),(727,1532075),(730,11812552859),(731,111612242813070),(732,76171182140358783877128334),(733,1135039063399415980),(734,126458467917914),(737,127558852591799),(741,1013423729169260689),(743,8338914727845095194738),(744,132503433502889),(747,1139535512979595432),(748,837770147146154099),(751,34155069282443883503108113),(753,1135031363327901810),(754,1135031362992357490),(757,1099002566443196530),(758,846779546565165170),(759,1017928976990388338),(761,127005942538390),(763,1080990919330029743),(764,36272091640008665855344691),(765,8043645193034236928064),(767,123159664853081),(769,986407080079573106),(771,15705358442),(779,11409866894),(782,15053083658781287170102),(787,1695887),(789,16174686353),(790,1020099166546597742856454406176),(791,8265069192108837552161),(793,105565331324985),(797,7600923336367873310753),(798,37783396411922195417620512),(799,120409074057391),(802,39881586512057762335782982190780121114),(803,27506087995559712257204238),(812,1751936541212688390),(814,1769950939722170374),(818,1842008533760098310),(819,15089887040847405711394),(820,34156139261156903793131568),(822,3547451),(824,1058472919582457970),(826,968374537346556018),(827,124806650757288),(829,1753203),(832,8486367051903113371681),(834,1884275),(835,12684992654),(836,8154429267762761384050),(837,3514653),(838,8855477611153751400563),(839,3383583),(841,13825368142),(843,36269877760486248263516184),(844,3547423),(845,15033327712),(847,13577312604387052888081),(849,3187015),(853,856711332602670283501880361034),(854,990912328974811250),(855,103366643867762),(857,1053962173599563979),(858,6494033124652630605969),(862,3416379),(863,842273747041992818),(864,1058473471284396146),(865,12987070831177367224352),(866,3350845),(867,19647110820264355939172366),(870,12214255646),(873,3547457),(874,972895730301067417),(875,12765583798204147130397),(876,14942313105852063088706),(878,102266997989527),(879,15052993570294320398402),(880,842273197286178931),(881,8670811988390866919538),(882,120960977657970),(886,3481935),(889,106115422871725),(899,3514715),(901,120960977551517),(902,8265109724505551634465),(907,12987016787981637378080),(908,34156139261156903793066016),(915,3579078221848289452046),(916,34155991687204313848086545),(917,3416427),(921,1040432130981044275),(925,127008023118031),(926,24181431311140196295327758),(931,123155973857376),(935,837753097937174585),(939,544757696257672149703024877713),(940,8043645194136902647841),(941,37783396411922745173442592),(943,104576031409769848825667615),(953,14362476560),(956,945838393240854617),(978,19647258430245742634549270),(984,8523364137141049614489),(988,14362574876),(992,1080969475833340048),(998,1085494515534741673),(999,8043618185727237677083),(1006,711652312061845537),(1010,9664126992),(1015,1040450275608436886),(1017,1012669107979486760398422941730),(1019,16175161499),(1021,65289410557456870878118033),(1022,871566008315838952282819870752),(1023,11141234737),(1024,594245071879327059109264850984),(1025,114363102126230),(1032,13577312602188029632529),(1033,9298167939323516395550),(1036,8855301933380123099169),(1037,120410416423054),(1038,86441553801713007995387935),(1040,67707963330605609383002145),(1047,4868332964279510029748641118535694),(1055,1080987069696835665),(1061,1008923976758140986),(1064,1135030263950303325),(1068,13893066928),(1091,9298212975317508284491),(1094,14362984526),(1098,126034464707929516676702239),(1099,15436726350),(1100,10200997912),(1102,1040455773099507895),(1105,14631485530),(1106,554663635604325655665584472097),(1107,14351864157160289329175),(1108,132506923425937),(1109,72543814313632103021019278),(1110,1058472918307430542),(1111,16107880560),(1113,8670902060383414247575),(1114,2434136767347830231678982132613144),(1117,8855301933380122583070),(1121,932341340938920081),(1137,1058472919918108847),(1140,8276094665860160089353458796740640),(1141,711652308370792478),(1142,968374535332282392),(1153,66497598520821549844570252),(1157,1080990919330308294),(1158,12322934001327489499206),(1161,120410416078998),(1162,16108011632),(1164,309512515282083774287235506198),(1165,1884374),(1166,113811198918825),(1167,1884342),(1169,13893189830),(1174,19647258394216945615585302),(1175,1080987066072694873),(1176,10551947470165694996502),(1179,15436873824),(1182,8264979067335235330075),(1185,2892063),(1186,10671571094),(1187,3383611),(1189,113811198918822),(1191,34155069322960886986653713),(1192,102815948292238),(1193,126458870571104),(1196,15704965226),(1207,15436562490),(1209,15034138720),(1210,3732416480631746550397719739105311),(1211,12885614656),(1212,15436611648),(1214,10551947470165694996494),(1215,86441775180659589822799886),(1218,1491031),(1219,1753270),(1220,1040440377856114857),(1221,1008911880251637793),(1225,968374535870169230),(1229,1040449725517127703),(1230,118211527385238),(1233,102266998014131),(1236,19647258394216945615552526),(1239,968361891486441614),(1240,968361891486449817),(1242,279806791223248854758038175773),(1246,3514721),(1247,129206173704365),(1248,1445708812874547232),(1250,10671595665),(1251,3383643),(1260,16913186940),(1261,13825917006),(1263,138550679928919),(1264,1040432131183337622),(1268,3416445),(1271,14315123807345938333762),(1272,1135006073687965820),(1273,14362820666),(1274,14362591262),(1275,123709622239385),(1276,12215107614),(1279,309519165923708233881460408337),(1285,66497856833787026402918545),(1291,12886392896),(1292,15033876576),(1294,16913318012),(1295,3383631),(1297,29319698112943135964528654),(1298,3416411),(1301,24181431293125797785845777),(1306,1040432130981970062),(1307,1040443126635159694),(1313,19647110820264355939139598),(1318,8486340030308973068315),(1319,72543814295617704243101838),(1320,3481969),(1322,1135030266030686301),(1323,76171182131336742020923534),(1324,1080987070167130256),(1325,3383659),(1338,15772434587),(1339,15772434575),(1342,96218677321870),(1343,96218408771726),(1344,1040428282691272873),(1346,824254950418817166),(1347,702645114417717281),(1348,1035946125889749142),(1349,1013428127551529110),(1351,13577366650333239574576),(1352,1040449725315760270),(1353,13960339611),(1361,118211594494102),(1371,87971601793169),(1374,123705729695889),(1375,119311374598343),(1379,129206576603278),(1386,9298240006267967611082),(1387,14765744338),(1389,73752592532275843088703636),(1391,13356005721448725102666),(1394,134702725243050),(1395,29319698112917294823981078),(1396,29319698112917294823981070),(1397,1950094376806318112),(1398,10551803340134145040406),(1399,1040449725517127830),(1400,12765709902292852490266),(1404,129206576603281),(1409,8486475169637500305608),(1411,13577312604388730871887),(1417,12987052816778052313120),(1419,824258249557745814),(1421,113810125045910),(1426,532377691032703401500782886926),(1432,711654512695975969),(1439,13893165238),(1443,1711489362825216060),(1446,127008761258150),(1448,103916131229862),(1452,29319845722916825340444701),(1464,103916332564659),(1467,129204361674911),(1471,11806479192865622130720),(1475,1013428124329910414),(1477,1878069771875745852),(1480,34155991687204313848217632),(1481,12765709898993713274909),(1483,138554908508349),(1488,29319845686869884500394006),(1498,118761684885575),(1501,11806479192865622065184),(1506,65288746528717261354746001),(1507,11745411121),(1508,109411734719749163661615131),(1514,53199119357155448965939336),(1520,1040432681274695830),(1526,123616834470152191827386402),(1528,282280554205729115229634494482),(1535,1135039063399309484),(1537,1040455773166624934),(1538,120407261962385),(1541,129206173646957),(1547,1067464173972308110),(1550,1139531115805270173),(1554,62871706577752443885592712),(1562,837768498281513018),(1565,846779546095444141),(1570,132502896615590),(1571,105563787747392),(1575,8375664084311025746090),(1576,101716571013289),(1577,121510666354899),(1578,1135036313881682090),(1579,842269349196808334),(1582,981868288160776281),(1583,1080990916444282979),(1584,12322906976431257542726),(1585,12322906976431257542670),(1586,37782510941183411468107802),(1593,7969961829223346978968),(1596,1085466478122352670),(1598,12416573609),(1609,1080981022584717456),(1611,127005875323022),(1613,968374536943952026),(1614,11812593830),(1615,7121294485151041167390),(1616,129203220455454),(1618,11409670193),(1621,8855364996965891448886),(1623,65288783476248604570755208),(1626,11812520078),(1633,15385147569556775731260),(1636,11812593819),(1642,8265123235304366096417),(1645,98967590600824),(1646,1058472370632253582),(1648,8634098664021563957402),(1650,13355924648408021327914),(1660,111613048217770),(1666,76171182131344440615600298),(1667,10738720925),(1671,132501755133982),(1672,41875225666782005104206695762565955729),(1674,1040432681274720431),(1676,1040437628540108969),(1680,8154447287659701821638),(1684,1085494516071653521),(1687,8634085138376321482785),(1689,264946977058585753522872246294),(1695,1008905284121591904),(1700,968374535937319057),(1709,1753191),(1711,123315045737123898500644930),(1713,129758144454826),(1714,9298140877039728304144),(1717,309517351944682983435171766286),(1719,12215091228),(1724,584374197137547170308611612812),(1725,66196547657538609962229900),(1726,534850550051491076043279876240),(1727,37782510941182860168790047),(1728,1302671),(1730,118477903405421912725274630),(1732,7674566196924947480712),(1734,10671595553),(1736,15436333086),(1738,7969817691493806317718),(1745,32342344752912628957028366),(1748,14631223386),(1751,16912924796),(1752,12483739706),(1757,16107618416),(1761,869295894763380881),(1762,981886981401468955),(1763,981883686357368922),(1771,132506654793873),(1772,9298140900131283918875),(1773,8043649714780571410522),(1784,16107069552),(1793,7121285486749087408281),(1803,67706967192906584519057504),(1805,8855477611151603654824)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2457767 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x12443bc837b03b9 0x315c1498174832f 0x8ea0dac2070a46 0x51a0dbc51308c2) (w 0x59c3ea41bf85b6 0x59e0bf87910eda 0x23520bfc7570a35 0x1fb40b58169031a)) (q (w 0xe418c87ee831b 0x704222848a8383 0x4441ee41c18632 0x21920e0c4750382) (w 0x207a0e5c86718ca 0x296c672406d80da 0x7a6378845a839f 0x8820fdc2d715f1))) (q (q (w 0x193447f42079286 0x138c4e08b7e8443 0x94e25a848a8447 0x199214fc12d0431) (w 0x41427942b9820a 0xb6e08286d885a7 0x1b7a17fc10513dd 0x4141b74319820a)) (q (w 0xd5608286588697 0x2721aec1050cb9 0x4146af409d820a 0xd9e08288a686cb) (w 0x119a1b4c10507a1 0x41445a436b820a 0xdce082849486df 0x6521bcc10511d1)))) (q (q (q (w 0x41416a4195820a 0x46e08d8272820b 0x111a139c1150d7d 0xabc02242d5828a) (w 0x67e0cf8c52808b 0x474489803109b5 0xf3c1174395878a 0x8063138200845f)) (q (w 0xe8610080231035 0x741ef85a70431 0x76100822f15ae 0x295c45589bf0d69) (w 0x8ec06081ad0b9a 0x150466e846f0b26 0x68400e80390b3a 0xf140fb80230052))) (q (q (w 0x45c56b83a10502 0x325c1ca8201045e 0x7610080290046 0x1a120d6c6511315) (w 0x17c0e28029146a 0x761e2801d0432 0xf14548802909e1 0xf140e2801d00be)) (q (w 0x744c341c580be 0x135a00ec219038a 0x60c3c241c5879e 0x21d41ab816d01ae) (w 0x6343d484b50caa 0xdd41b887ed02ba 0x7de3048904831b 0x1c92100c25f0431))))) (q (q (q (q (w 0x77c2cd857505b6 0x28720efc5c90b8e 0x8be014805b146a 0x19e11780671085) (w 0x8be0ec820f17e1 0x8640e680590b41 0xc84050851e8477 0x1a3c498806c85b7)) (q (w 0x1b21abc16b0cfe 0x2002036c7e70212 0x8540ed84e109be 0x1b2438783530a4a) (w 0x1e941cb868f052a 0x3640368ae7028e 0x1f9c0b5835701b6 0x1b60d0886f0952))) (q (q (w 0x36642281710fa5 0x36e3f6817110e9 0x32a0edc0cb01f5 0x28465780f3096a) (w 0x3ce1048d628197 0x16c60b864117fd 0xdb407983c9023a 0xa3c1cc806e80b7)) (q (w 0x1c3c1a883530e2e 0x1a3c0a340f38d92 0xa3e15a8be0842b 0x41436281b90645) (w 0x2bc27184e106d6 0xecc35182fe820b 0x287c1f983f106fe 0x91c08285270e1e)))) (q (q (q (w 0x2bc0688353069e 0x1b4c34c897d0296 0x102c39384a70942 0x15d41b48b06815f) (w 0x3ca068c24d048e 0xd442e485c70436 0x1a3c00086c901a2 0x1a8c391814906fe)) (q (w 0xbfc1a584e30986 0xfc463182910a4e 0x1bc438d874107e6 0x102c25384a1015e) (w 0x12c1ae8d848003 0x1a2057c97d1262 0x6840b580d1809a 0x68444c8068820b))) (q (q (w 0xa642244105820a 0x183c034416b854a 0x86e0a6879a8373 0x216a082c1050ad9) (w 0x195408242958c12 0xa6632a856c820b 0xa961b18dc31c2d 0x15c01f832700f5)) (q (w 0xbac00b80fb0022 0x57408282690022 0x3a45ea834084d3 0x27c215ac3630242) (w 0xd8c09f82e9007a 0xcd419b89f085d7 0xd0601182b48647 0x9a4327832305d6)))))) (q (q (q (q (q (w 0x4fa175c15d020a 0x371c1a0c03d0682 0xd2e6ed836305d2 0xba469f83370681) (w 0xbac1a584e3054a 0x9a40ae81050caa 0xbae08b82a589ba 0x5741758033027d)) (q (w 0x18542e742eb89ba 0xd0619a83370cee 0x68403482a505d6 0xd0403442a584d2) (w 0x5d2175c2690342 0xbac1b182e904d2 0x20a1a0c10502ba 0x4e40ce80e9133a))) (q (q (w 0xf400b8117027e 0xbac1b181050682 0x8c03f403d82ba 0x6ec16b803f1a22) (w 0x1fec230819f0072 0x1fe090848b091e 0x15c07881851849 0x20a03fc12100fe)) (q (w 0x3c609a819f05ae 0x17940118a0b0ced 0x113c078864f056a 0x28c07680e90916) (w 0xd8c17489a300fe 0x41432a80170342 0x5e01e826902ba 0x42413a810b19b5)))) (q (q (q (w 0xc8c61a86770bca 0xcdc64f8ddb16e2 0x5c1858339066a 0x68403482a5007a) (w 0x30ec10c401784d2 0x380c17481750652 0x8041348105002e 0xe140708ad6802f)) (q (w 0x34201ec3cf0b4a 0x594167407f8342 0x5e03f80170532 0x1fe0e181370699) (w 0x684034860f0585 0x26ba00bc655002e 0x5c0ae80d50046 0x8e410c4017820a))) (q (q (w 0x3566b2877681a3 0x2a1c3b681730f65 0x3b62a0856281d3 0x3c601f89030a35) (w 0x213a082c6811195 0x7ac15640d981b2 0x864085c23f0482 0x4de12d8218826b)) (q (w 0x6ee00b870b08ad 0x75a100c3590431 0x45c34482398c12 0x6ec00b8457003a) (w 0x36e06d88d48377 0x1ec120c3210431 0x28405180390026 0xcc0ea8027077e))))) (q (q (q (q (w 0x6ac0ae80db0a0a 0x6ec00b898b08ae 0x4fc050845c84b7 0xe7c69080330462) (w 0xe4009807d00f6 0x9c1df8d7b00ae 0x115c0d5815d0066 0x45c31880171316)) (q (w 0x5c22b81bb04b6 0x3040e982188377 0x267422e833f0ac2 0x10d409f83a9073e) (w 0xf6401081fd0142 0x2b5c26c8443042e 0x5c25a85390c9a 0x194408b81c50992))) (q (q (w 0x7427d848d02ba 0x119456b40218376 0x59c019813b0eae 0x57427d81170042) (w 0x2a2010c1bb002e 0x2a1a010c021002e 0x45e0ae89b1180a 0x5340b98c050ed9)) (q (w 0x5c08b87b31362 0x13ec290411782ba 0x45e0ae811d022e 0x54a0b9cd8d0041) (w 0x3d40bc80bf009e 0x45c0ae801702e6 0x86010811d0042 0x13e6c680170e19)))) (q (q (q (w 0x1f404081ed0031 0x45e55180388033 0x3a600b80e90299 0x3a405f8421170d) (w 0x13e027815d1b1a 0x5746a4812300d1 0x1854222404f809e 0x2fe027806918e6)) (q (w 0x11142a586090fb9 0x2c0a074c04f002e 0x3a601480e9192e 0xa9c19f845d0069) (w 0x574074813f0276 0x13c00b815f0066 0x193428380bf064e 0x10bc027801702be))) (q (q (w 0xd621480e703fa 0x3042478c970715 0x1dc15080ca817f 0x19342ad8cc9067e) (w 0x7f428380a30462 0x8c01480bf0432 0x141c05181210462 0x13c010801702ba)) (q (w 0x10a407381fd085e 0x13c00b80a9006a 0xd40b687e4806b 0x285c157804f13f2) (w 0x22ea03bc017055e 0x318433486eb112a 0x1df205fc3130b32 0x1f4a065c20302da))))))) (q (q (q (q (q (q (w 0x32c05f876b02da 0x35f40c682c90036 0x10f4227802d0c9a 0x122c21a837b0716) (w 0x1a4060899d091e 0x1944649881900ee 0x59c3ac863b096a 0x8400b815d006a)) (q (w 0x131201ac403009e 0x1bac512875f1026 0x113a03bcc61076a 0x28c11840bf86ea) (w 0x115c05f8039036e 0x5c0d580c11316 0x3a6011826c8197 0x1dc69781c10196))) (q (q (w 0x335406c84030c62 0xe2c1bd862f0042 0xd40d580c1073e 0x1de21e8017009e) (w 0x70422783750865 0xcf419d81748197 0x1bac51286ab01b3 0x32c6978c61076a)) (q (w 0x2f1403b80db0066 0x100c0ae843d0902 0x8466a898b08ae 0xe7c1c5837b0c5e) (w 0x13c01a81ab0182 0xb9c2f94077802e 0x36407488a48197 0xf8c06084570196)))) (q (q (q (w 0x5c02781ab00ae 0x12c414380df0cae 0xe2c03b848b1316 0xd40d580c1073e) (w 0x75a03bc04f002e 0x5c03b80cb8372 0x195a03bc04f006a 0x36432440db802e)) (q (w 0x242c28685171312 0x48e00b850e81bf 0x36c307806901be 0x75c22b8491017e) (w 0x12c44c58287030a 0x5c0d5805707c2 0x2fc06081b8817f 0x6ac0eb80770042))) (q (q (w 0x2fe00b804f006a 0x32a06dc4450911 0xd405f81ab0daa 0xd603b8017009e) (w 0x8e203bc01b142d 0x56c03440bf802e 0xd3416b839b0182 0x262c0d5841b00ae)) (q (w 0x184400b8035009e 0x106c02b834d020a 0x13c01a81ab1316 0x3041cd40cb802e) (w 0x1dec30c86110082 0x38c25a834d02da 0x1094027801702ce 0xd346c880cb006a))))) (q (q (q (q (w 0x5c2128167096a 0x25e40658035009e 0x10940b384b5069a 0x13c00b80350196) (w 0xe040188488806b 0x14e406b80319516 0x262c00a84b50083 0x32e00b815d02ce)) (q (w 0x35c06fc1e10325 0x57429c8031053a 0x143c0278035002e 0xe2082c017009e) (w 0x32c25b84b1006e 0x4160278105006a 0x57c01b80e70081 0x57406581050356))) (q (q (w 0xde01a804f002e 0x8c09d80f1014d 0x12cc073803f0032 0x1a140048539095e) (w 0x57c0ae80350042 0x13c01b81ab02ce 0x1d5c09d4041802e 0x3c602781228197)) (q (w 0x37606e82410105 0x2407884b50a71 0x57401b80410d0a 0x20201bc0350042) (w 0x484118845d0046 0x37c14e40418066 0x57429c800901de 0xd40278021002e)))) (q (q (q (w 0x2206fc037069a 0xdc010834d0472 0x3c600b804f01be 0x48415080d90081) (w 0x122c22780a301ee 0x840ae80c1178a 0x37c4c58457006a 0x9840788017009e)) (q (w 0x36e56d80da8083 0xe41f5862b0b71 0xaa415080f701b6 0x4c11280d902ea) (w 0x1f404086710022 0x75409080230052 0x8401a815d0276 0x262c22b8033006e))) (q (q (w 0x3c400b804f01be 0x57406e40418082 0x2844c58033006a 0x5c06f84570082) (w 0x7ac07d40db809e 0x202041c0110106 0x5d422e822b0a9a 0xe1401c808301b2)) (q (w 0xd40ae80db091e 0x3c44c58033006e 0x115c02080a30142 0x20e027801701be) (w 0x5d401c82291af1 0x1f404080110026 0x28c04188a50046 0xcc07880410142)))))) (q (q (q (q (q (w 0x57406f84571316 0x10601a804f002e 0x22940a180230af5 0x20e4c5845702ba) (w 0x54400484b5017d 0xdc01a80830422 0x115c0198021096e 0x13c02084b51316)) (q (w 0xc9c4c54083802e 0x5c0278041096a 0xfac31585ba81b7 0xcc00481c103aa) (w 0x2fc00b898b08ae 0x394075822501b2 0x62c03e80810022 0xe4019808301b6))) (q (q (w 0x12c425b84571316 0x5c0ae8041096a 0x156401a804f0042 0x8c0654021806e) (w 0x12cc141803f0032 0x59c06f80e7095e 0xd401081ab02be 0x6600b815d009e)) (q (w 0x4c1d380271b11 0x4640e28557033a 0x262c22b81ab02ba 0x4fa010c019002e) (w 0x4540fd80330012 0x115a01ac01902ba 0x86201bc98b0402 0x5d401b80270a46)))) (q (q (q (w 0x8401a832f0656 0x115c08a820b1316 0x341201ac019002e 0x2419783c71152) (w 0x28c23888210272 0x6ac0ae820b006a 0xcc00c81150042 0xd600b898b08ae)) (q (w 0x644c581150401 0x4e201bc01708ae 0x6201fc0a10656 0x28c14d40418b5e) (w 0x1ec35981eb05ae 0xe2008c01100fa 0x2405181990702 0xcbc09f81390076))) (q (q (w 0xdc013801102ea 0xcc01a803f0082 0x640ae8021022a 0x5c4c584570356) (w 0x32a008c0170472 0x8601984af0506 0x14e409d846503f9 0x141c018819e806b)) (q (w 0xd601a80d709f6 0xc41c286850011 0xd40b7848901ae 0x57408a80330042) (w 0x3340af81670032 0x21a01bc011002e 0xdc29c84250036 0xcc010803518e6))))) (q (q (q (q (w 0x3340af8167022a 0x5c008801902ba 0x14e405181fc8043 0x9437040378462) (w 0x4c018807d0012 0x30401b852f01ae 0xcc01a816f0916 0x12d400c815d022a)) (q (w 0x40c05480138022 0x8600880170042 0x21cc3048273142d 0x5c01080150b5e) (w 0x247410c40218032 0xcbc195801f02ea 0x59c051813d0276 0x35c29c842501c6))) (q (q (w 0x5c01880a902ba 0x59a012c0110032 0x14b4073815f02fe 0x57401284b5095e) (w 0x52012c011002e 0x9408a8a93084a 0x560088019002e 0x183c4fc816d0f05)) (q (w 0xe7c36a802580d2 0x5c0b384b50042 0x9401040358022 0x940608d94804b) (w 0xfc09f832f02ea 0x324c01a803907c6 0x194400a815d0a5e 0x59c25a8019022a)))) (q (q (q (w 0x1a12012c011002e 0x60429c800901de 0x5740b384b5004a 0x560088015002e) (w 0x5a4012c1310431 0x6400a8013029a 0x5c05480110042 0x2ba2008c019001e)) (q (w 0x862009c7e7125e 0x1bcc10c401584ae 0x6663e82ee802f 0x862010c1b50431) (w 0x1cc10c4035838e 0xee68a8218806f 0x86201fc1c90431 0xa3c10c40418dc6))) (q (q (w 0x1ce49e88b6809f 0x86203dc2851c35 0x2ac10a407d8ace 0x42c5f040818d92) (w 0x138c103881c8107 0x1a6438781e8810f 0x103413380490d1e 0x11e423e8a228143)) (q (w 0x20a05fc40d0147 0x972041c1cd051e 0x2412065c0430b42 0x734065864b05be) (w 0x75c42d821907da 0x152c05a88c511a6 0x20a066c1450c12 0x1b742f140d98086)))))))) (q (q (q (q (q (q (q (w 0x327206dc4750382 0x2154049876b04c6 0x27cc0e6804701b6 0x1cc08487cf1bb2) (w 0x10c2d04073808a 0x14c442a876b0252 0x73402384e301b6 0x213c4f98db110ba)) (q (w 0x2d3406d838881bb 0x11d40e680470ace 0xc4c1a18a1881b7 0x37e50b88411b5e) (w 0x38e1648bc70d8d 0x2ac3be80d51a65 0x10c02480830b42 0x6c02380db01c6))) (q (q (w 0x1cc06e80df039a 0x11406683ed0c96 0x21cc18a890480e7 0x1ce039821881ab) (w 0xc6c0a2860d03ad 0x3272039c0730022 0x52c055828f0602 0x1e92025c1cd0096)) (q (w 0x2741aa82f7011a 0x2c4c17f83650096 0x1b443478947137a 0x11c164834f0d92) (w 0xc4c46288b90ff2 0x231c27684eb109a 0x231c189875b0432 0x23144268da90c96)))) (q (q (q (w 0x1cc45b8cd510ca 0x26a2025c145019a 0x4b406580ab178e 0x27610c8073839a) (w 0x12a066c0ab0259 0x1ccc155404b8ca2 0x24c434886bd1232 0x3360848313019a)) (q (w 0x2ac05c81c10635 0x37e066821881bb 0x18242a5885b120a 0x862071c0b50c96) (w 0x10c05580e58106 0x218406f88a081d7 0x192c025884913b6 0x17e02f820481bf))) (q (q (w 0x37c077c3870432 0x1b4c5e3835281e3 0x212c36140f7839a 0x3dc38d8651109e) (w 0x86442e80470592 0x38c325884501e2 0x6c06689d881ef 0x192c07b80f10432)) (q (w 0x2b9c48c88d481e3 0x11143198aef0156 0x100c20c820d00ae 0x4241a684930e76) (w 0x266c5d040578ca2 0x1cec271843d0806 0xd3424988670396 0x15c32888750212))))) (q (q (q (q (w 0x37c32580e31b62 0x324413405781e2 0x35fc46940c981e2 0x38e6bf883281bf) (w 0x38c16680b91231 0x219a05cc9df01be 0x20a443a8873010e 0xc6c32586510172)) (q (w 0x15e02b80c901e2 0x17a043c6091189 0x223c451805f870e 0x36a402b804b0432) (w 0x1944317405780ae 0x8ec0d640b9828a 0x12c02b80b9028a 0x12e02b8011130e))) (q (q (w 0x4270806506dd 0x2ba4128853108b2 0x239412e878311fa 0x4242ac84730c12) (w 0x1a6c349867b107e 0x132402888ac8003 0x410c805780f6 0x86406681f68003)) (q (w 0xa54000808680cb 0x1ba000c0b50096 0xc3452888110726 0x177c34a86c7061e) (w 0x25f4128840f1456 0x2014084825d0f06 0x196326806480df 0xa5205cc64d1141)))) (q (q (q (w 0x21c05a800100ca 0x94420a862c8003 0x10540218ae880cb 0x124c4698783149e) (w 0x86402c88ac810f 0x1a3408484c9010e 0x37c4462834d070e 0x402586090cf6)) (q (w 0x10c404140c9852a 0x1b1c36480430d1e 0x132206fc10906a6 0xe1c346816105e6) (w 0x324304867b069a 0xdda000c0010096 0x2d2064c34d070e 0x4433d40018002))) (q (q (w 0x62a5800101c7 0x1240e080c10025 0x51441f877f085a 0x22bc6dd88cf1136) (w 0x2f8414780188027 0xb6403680ab0432 0x233c46081450f46 0x6602588fd1b76)) (q (w 0x864024c0510105 0x4c00c80c100db 0xbf44608dbb115e 0x882009c0010096) (w 0x4c6dd8219019a 0x4e02588571182 0x1ff400cc17d0e35 0xed40cb40f18e9e)))))) (q (q (q (q (q (w 0x278442a81f10a1a 0x73442d81c117c2 0x2ac06080f081ef 0x27cc10c81cd01ee) (w 0x1722078c849109e 0x1872079c40b01e6 0xc340798bed06e6 0x294436484bf061e)) (q (w 0x2b9c34a868f09c2 0xabc2ac89311742 0x862079c40b0212 0xed439e80d981b2) (w 0x36405140f78212 0x3dc47b81c10636 0x234c20580f30156 0x28e4728805113e))) (q (q (w 0x1a3c20584530c59 0x14451a40d99262 0x23343228ce503e6 0x5142fb853b08ea) (w 0x1cac06c82190212 0x3c405189310d22 0x19241148c9c81b3 0x7c463e850902ea)) (q (w 0xa3c4f088f90616 0x734066812d17c2 0x42420580f70432 0x3ce306831b0382) (w 0x704079806d0c89 0x4240a280d90156 0x28c306831b0012 0x90c06f406d81e2)))) (q (q (q (w 0x3043ca8c9d05b2 0x1dc410c8049039a 0x3ac498404980ca 0x2244024868f12fa) (w 0x28c306831b00da 0x29dc017404981e2 0x29d41d880330412 0x11d42f7843d03f2)) (q (w 0x1d7c5da8c60805f 0x1bb46b7802f11ee 0x1a542728493144a 0x24c45d08ae70d22) (w 0x36c408489871432 0x31841c88716805f 0x1c144e386ed0e1e 0x65437c84410ebe))) (q (q (w 0x107c26f83670572 0x2dc05988f7076a 0x1bc10c802f01ba 0x156447288051082) (w 0x276c50c840b130a 0x1fcc18c402f9b62 0x18a4252862d0f4a 0x2b9c34784df09c2)) (q (w 0x19608489311742 0x1c5c589808f0115 0x1a3c512870f0ebe 0x1bb414b406d8d22) (w 0x2145f6890d061a 0x2bc18c837b011a 0x12a4252848f1722 0x124c31286210c52))))) (q (q (q (q (w 0x137c03280ab0c1e 0x216205841f09c2 0xdec4e3812f0921 0x21438b81dd0e1e) (w 0xed420f84e100da 0x19405581c11076 0xbc30788350fe2 0x261c4c28db10816)) (q (w 0xbe0248a1913b6 0x317416c80190e2d 0x290a00cc8c50f32 0x2f8402182c9178e) (w 0x73400c80c10106 0x7c42868b248033 0x20c5f089e10086 0x8640e680190156))) (q (q (w 0x22dc4518da90b46 0x86200cc02f111e 0x12c00c402f83ca 0x39a00cc0130002) (w 0x14e425a84af02fe 0x12607f82d50346 0x1a443958c5f15bd 0x103c3b58049028e)) (q (w 0xb442a83b50806 0x1d3a024c64d10ba 0x1ffa032c2c90f62 0x1d041f88a8f0086) (w 0x124032817d0de2 0x4c0e6864d10ba 0x21541da80090096 0x8640008019005a)))) (q (q (q (w 0x143412982ee8093 0xa3c4f081f118fa 0x864032c1cd17c2 0x27cc024806d8156) (w 0x12600080190096 0x14416c87ff01bd 0x1943c280c10206 0x241444389d9129e)) (q (w 0x12c0e680cd0c9a 0x400c802d0026 0x12610c80490212 0x24c2032c3130171) (w 0x12fc364868f00da 0x124424888d00ca 0x12600080190096 0x166464e824303a1))) (q (q (w 0x73432688c70626 0xb445f88c5109a 0x6400980490432 0x5540c440498002) (w 0xe6c0c140659082 0x1e9c05589f70352 0x1bc03280d31262 0x4244c389db1082)) (q (w 0x1934171884280db 0x1b430780030f5e 0x276c03a8db1076a 0xb402489591b52) (w 0x42ac80130032 0x6607788ae8027 0xba016c0ef13e5 0x77a024c04b0002))))))) (q (q (q (q (q (q (w 0x105428c80df092e 0x1a54528855904a2 0x11ec26f868f0e1e 0x7c16d80c680db) (w 0x28d4041823f0052 0xc6c036878300b2 0x23940a281cd00be 0xc443e4830b11ee)) (q (w 0x86434786c9097e 0x5ec075897e80bf 0x6401688d300be 0x1240a2804b0026) (w 0x1834077831a8033 0x6600980190093 0x208a02fc3130321 0x1b602180ab0106))) (q (q (w 0x1b24347897d1262 0xb4024805f097e 0x228a00cc0130032 0x66009801901de) (w 0x1640e1807f0189 0x1da420a8ae8805b 0x21c527860f0086 0x28642498b3f1b76)) (q (w 0xb601682188093 0x261c1a681450092 0x622024cda90212 0x27dc02186330976) (w 0x36c41a6804901fa 0x4c0258da9130e 0x27ca009c0770032 0x18d200cc0130022)))) (q (q (q (w 0x1d4c155875f0bf2 0x1cbc52d866d0e0e 0x17dc29d826b0e62 0x166414684e70432) (w 0x23dc32689050626 0x22343068973115e 0xabc0b880110636 0x2d441a340498212)) (q (w 0xc840148033018e 0x73411f8a350106 0x6401780488053 0x228c02580130002) (w 0x261a000c0130022 0x44c340198022 0xa2000c0130022 0x262c019c21900b2))) (q (q (w 0x1dca024c01102ba 0x5b4008815d0066 0x51400980010152 0xce30d80688003) (w 0x4c008831b0002 0x4c008831b12ee 0x404188809c8003 0x15dc1c285c28027)) (q (w 0x4c3e4848d033a 0x4e304867b10b6 0x2025c1cd0bb1 0x13b429340138026) (w 0xdac1bc4059880a 0x1a5c02c82d10cce 0xc4c28889a880bf 0x2d2037c25d120a))))) (q (q (q (q (w 0x141424640138026 0x84a03ac3110f92 0xf541b482d30202 0x10e438b839908b2) (w 0x251c52889bd0b92 0x1c6436486cf0da2 0x16042608075097e 0x23f420588e50c62)) (q (w 0x86402b878280eb 0x182447e807504a2 0x2d414a80130002 0x4c32b40578d26) (w 0x1ec10c401380ae 0x4e009869a80af 0x4c32580db0431 0x4c000835b130e))) (q (q (w 0x1d4009802e80eb 0x1de2e7898680eb 0x4c23a800100ea 0x1b0453a83e88027) (w 0x11d40e081ef057a 0x400e801280eb 0x4c50b801b0027 0x40404084be8027)) (q (w 0xe143e4810d091e 0x414084fb09f2 0x3a426c407b90b6 0x400983c900f6) (w 0x120c189829e80f7 0x1364269890501fe 0xf2403d80970c9a 0x1824000801310b6)))) (q (q (q (w 0x1fe328801280f7 0x1ee05a807b0cf5 0x13d456a80630255 0x1fc326838f08ea) (w 0x11d4000801300ea 0x1ec23a807700f6 0x285c00d80138002 0x444b940138026)) (q (w 0x1232031c01302e2 0x58c03182cf09f6 0x8b2031c0010026 0x4c03188730022) (w 0x1f24080809c8027 0xa54325810d0c12 0x19ec1c2807c80c7 0x3842ae890480eb))) (q (q (w 0x234c47b87c90816 0x18243498df100ea 0x4c2648063052a 0x1d2031c0b50002) (w 0x18c0ce80b50992 0x51411c80130002 0x1d624385d880c7 0x1a640a580ab0095)) (q (w 0x13541d883f50de2 0x3fc1bd80cb00ea 0x8640398567039a 0x19ec34989050626) (w 0xa54264864b0c12 0x2d4000801300c6 0x13bc0368aec8097 0xc4425f86c90d1e)))))) (q (q (q (q (q (w 0x132402b406390b6 0x2d4025801300db 0x127c1bc404b81c6 0x16602c8b130632) (w 0x2025c04b0a95 0x115a025c04b003a 0x103414440498092 0x1ce44f878304ba)) (q (w 0x234c18d83cf1bae 0x97405f806e80eb 0x227c42d8d290f06 0x1d4469864b0432) (w 0x4025814503ae 0xa6028802880df 0x17fc05087730336 0x14618d814508f2))) (q (q (w 0x136425f83b11791 0x1c3c07f86d314b6 0x14438b806b0e36 0x17dc282853b0dca) (w 0x86403187c90cae 0x444f806f11fa 0x216c0a281d70096 0x7400988f711a6)) (q (w 0x11442040518002 0xacc575406b80a2 0x124c38b8ae70e36 0xc442ae8daf007a) (w 0x210442d87c90202 0x330a01ec9870816 0x10e448287110626 0xf437284dd0a0a)))) (q (q (q (w 0x23dc469885b130e 0x403588fd113e 0x4c0a281d70096 0xf6000801d00a2) (w 0x31f40b58c4502e9 0xf3c10c8047039a 0xf4116804b0002 0x13f405d827680a3)) (q (w 0xf3c56b850101c2 0x8640e6822d00d7 0xf402586570002 0xa410c405180a2) (w 0x1be30780048053 0x40378051130d 0xf6028803d0096 0x862025c06f130d))) (q (q (w 0xf400d4047808e 0x194401ec03d142e 0x4c264805700a3 0x1d6326803c80df) (w 0x13d427b809704ed 0x1dcc0d1802880ef 0x1f243678a510d3e 0x23dc03184bf0b32)) (q (w 0x22bc4ec860d0626 0xe3418d888d13e6 0xf4009805100ea 0x6c0a2800100de) (w 0x51401487728027 0x2a4008815d02da 0x7400d81450026 0xa605a80138002))))) (q (q (q (q (w 0x2ac16389f70c05 0x71407f8065028e 0x36c4025800500ee 0xa4009803d130e) (w 0x12d430140018002 0x4c0008a168053 0xf613286ac8003 0x2028c005130d)) (q (w 0x1a14000c0130032 0x35c14180308027 0xc6000896e8033 0x1ca2031c10907cd) (w 0x92c48f4065882a 0x232a037c001120a 0x4305864d06be 0x1d6000891f00de))) (q (q (w 0x153a03bc27b162d 0x1be000806f00ea 0x151a03ac1450439 0x35412e821904c6) (w 0x2314318865111a6 0x9340d9407b87da 0xaac5dd828b048e 0x1a4434786bd0d92)) (q (w 0xc4c48c8931037e 0x68c090407d8212 0x25d43e482a10546 0x336c21e8ca51726) (w 0x2a1454487070412 0x10c10c81ff095a 0x1f405585350292 0x23f412285df0f06)))) (q (q (q (w 0x1604000814500f6 0x424037831311ca 0xfb4004885b118a 0x234117407b8026) (w 0xaac17c8b7f1776 0x1a4434786bd0d92 0x2a4a03fc1090626 0x104c38885270806)) (q (w 0x18c44698071043e 0xc4c3288081918a 0x964563408390b6 0x1fc0a480430102) (w 0x20c47e807d0156 0x4c2c0807b113e 0x42448f82af11ca 0x1bc42d8313118a))) (q (q (w 0x1ee000891b0002 0x2064b781090b79 0x20e189834312a5 0x25bc32880858b7a) (w 0xec460581d0811f 0x10c10484cb194a 0x2a240a48707087a 0x1f4055807f095a)) (q (w 0x160448a860b11ae 0x182c45e8313055e 0xfb44b7808f0432 0x4c037807b0102) (w 0x10c563409d8002 0x2ac03f82590292 0x182c44b88d700fa 0x16f41578581122a))))))))) (q (q (q (q (q (q (q (w 0x2744b7808f010a 0x1ec03780010102 0x246c000891f0026 0x2e2c348407b8002) (w 0xc4c48c89310c46 0x1c1c097856280fb 0x1f405584ad0a8a 0x18c432889150b32)) (q (w 0x1f630588bd0626 0x86402985b70b95 0x74412182510ef6 0x225c32889150b32) (w 0x182c45e808300fa 0xc4c2a0860700ea 0x1bc000803100c6 0x448d801300f6))) (q (q (w 0x3b2031c001123e 0x1d63e484ff0792 0x2934465801901f1 0x71403a835f0c16) (w 0x246c07f83cf0aae 0x4c31880010202 0x1bc018814500c6 0x764107805e8033)) (q (w 0x1c3c17b8bbb0516 0x1a4434786bd0d92 0xc4c0a387a5037e 0x2a2202fc80511ca) (w 0xabc1f6805f0156 0x7444f405f879e 0x2d1c2ca405f80be 0x7bc22485410be2)))) (q (q (q (w 0x1af44f482f704e2 0xfb45444075879e 0x1ec01e889e80f7 0x51c0558603012e) (w 0x17c46980750d22 0x86a01ec3cf0626 0x51c16c80ab0052 0x1d4365869116fe)) (q (w 0xc4c305835f1196 0xc400c891b007a 0x18c03780130002 0x5d2009c001123e) (w 0xb04162827b038e 0x400989788033 0x44000891a8027 0x4448d40018026))) (q (q (w 0xc842ad81a48027 0xc612482188053 0x102c5d0864f00e1 0x4cc11e403d8ada) (w 0x1e0c021821904be 0x26d44a7873d1ade 0x2c447b87a7076a 0x3714205803d01ba)) (q (w 0x276c6d88da91b76 0x6842b680450c1e 0x193c6d7403d8caa 0x194c655405f89c6) (w 0x193c0d08833029e 0x23417d4063828a 0x8f402c81f30572 0x1c12f866d0e1e))))) (q (q (q (q (w 0x1da438489c70086 0x138c0498af10252 0xed410c864f1086 0x21044c381c11076) (w 0x195441980630156 0x20d43e7882d1062 0x68401e87f1104e 0xf60d080b4800f)) (q (w 0x97c1244007800e 0x12c4c383cf00e6 0x1954003856d0342 0x14202cc6150432) (w 0x6840038059007a 0x10f41378646800f 0x70c57788310086 0x2ac04f8387000a))) (q (q (w 0x684413803d000e 0x68402f852480a3 0x1c3c14c834d0926 0x1441889310d1e) (w 0xf40038051130e 0x1a01ec1a1104e 0xb40434051803a 0xe1c1a681450a3a)) (q (w 0xa640d0860f11fa 0xf430780451b8a 0x1e0038051013e 0x4418d81a10065) (w 0x1e0d0891f000e 0x1c0d086cd009a 0xb61b08218800f 0xce10c80610561)))) (q (q (q (w 0x86201ec2550431 0x29f410c404596ee 0x166540821880a3 0x86202fcc510431) (w 0x326c10c4061989e 0x36006821880c7 0x862037c5d10431 0x18fc10c40718f9a)) (q (w 0x1d6461821880e7 0x86203dc1a50431 0x22cc10c407d85da 0x206471821880ff) (w 0x862041c94b0431 0x69c10c40858602 0x23608d8218810f 0x862047c3490431))) (q (q (w 0x8dc10c40938132 0x26616e8218812f 0x862048c0910431 0x19c10c409d94fe) (w 0x16e02d821880cf 0x86204fcd190431 0x6410c40a1946e 0xa601482188033)) (q (w 0xe0a051c4e90519 0x2be0bc80f5031e 0x132058c0070001 0x2c6a026c0070002) (w 0x3642059c05d013a 0x24da05bc0070002 0x13405b800b049e 0x2e026800a8173)))))) (q (q (q (q (q (w 0x2ee0038001057d 0x27d203fc07f01c9 0x405c87d101de 0x2c05fc04d000e) (w 0xbd4294884e8197 0x1b243688947137a 0x504138830b06a2 0x296409a80a70076)) (q (w 0x1e40d888ab0f82 0x49c12185ff0806 0x2f40f9801f08be 0x2740508cb50186) (w 0x33c00d80e5192e 0x2e405f805d0196 0x24403d4079800e 0x134024806880f7))) (q (q (w 0x2740934049800e 0x33c02480919b02 0x1e40ae80690172 0x2c43664049809a) (w 0x9644014079809a 0x1a1405b891b0186 0x27d2053c04900f2 0x32405cc0070002)) (q (w 0x1fa05fc0a70092 0x1e405380bf00ba 0x22ec0298cb480ff 0xc5c18981d10486) (w 0x1f4c3f3864d0fda 0x12400380010fd6 0x29c03c801b019e 0x14dc093405380fe)))) (q (q (q (w 0x17430b809d08be 0x12403c80cf00a6 0x4405c4049814e 0x33c048804900a7) (w 0x29c024815d00d2 0x43e84049809a 0x1e203fc04d000e 0x1c00087eb06be)) (q (w 0x12400380011a1e 0x5d400a807a814f 0x6c2037c04900de 0x19d40ac817700ea) (w 0x6f402e80c31326 0x1504328801d00de 0x29c0248007001a 0x204006c0790d0a))) (q (q (w 0x300c33d401d80f2 0x1e4067801d0992 0xb84063401d801a 0x11c313806f01ca) (w 0x1e4024801d01de 0x14944b9406f801a 0x29436884dd137a 0x2d442ff803306a6)) (q (w 0x49c05e8243041a 0xff409a858f003e 0x2740598cb50142 0x3bc037805d0c2e) (w 0x11c16480cf0036 0x1e4024800d003a 0x33c048806e803b 0x74034815d001a))))) (q (q (q (q (w 0x15c1af400d809a 0x1c00087df0fd6 0x7605d84c900fe 0x23b403b80290ec9) (w 0x189425483b900ca 0xc6c00387d50c52 0x7e3f387eb0c1a 0x1b4c52887ff0ae1)) (q (w 0x20bc38d87150086 0x1ac18e801f0e2e 0x364404c80070faa 0x102c3f5860d0636) (w 0x1fc3ec87e70fbe 0x2c400680bb003a 0x2c00ec0070cae 0x30c08e8944803f))) (q (q (w 0x2f419940298822 0x176406780288067 0x19ec014c00d0186 0x5da024c01d003e) (w 0x1c41480578186 0x4744c9405d809a 0x1340038829188e 0x271c36b4065803a)) (q (w 0x2a2421c843d0e1e 0x1ecc03288650bf6 0x211400e80c300ba 0x20a400d800d10c2) (w 0x21ac6ad804d000e 0x13400388290036 0x1966c080e480bb 0x2a22035c0c3049e)))) (q (q (q (w 0x1ac00f406f879e 0x93c00f4075803a 0x13745ac89f280ef 0x1ee60e84d9059e) (w 0x1c5c47b81cf0e1d 0x1ec446860d1146 0x1ffc05e81f3093a 0x39464b80a1013a)) (q (w 0x17415d853b1b02 0x7406780750636 0x12403b801f005e 0x7e0038657001a) (w 0x7c41e806b115d 0x19200fc01d009a 0x30c03740498186 0x1ae00f893680bb))) (q (q (w 0x20cc00e874700c9 0x76035804d003e 0x34026805d0009 0x1605b86851236) (w 0xbba00fc00b016d 0xd42cf82c10f82 0x4440fa850d170e 0x19345448d81008a)) (q (w 0x30c1e5800d000e 0x1764ff81ae806b 0x18c02e864d00cd 0xf2c0c380350c0e) (w 0x25e448a896f0186 0x1c00f88971236 0x2dc342801d001a 0x15404e401f800a))))))) (q (q (q (q (q (q (w 0x33c00e8abd006b 0xc5c0e84055803e 0x10243f682430626 0x1f5465080cf0c9a) (w 0x1fac3e887e70fa6 0x1c000801d009a 0x2b414f405d803e 0x1f2402d80c30622)) (q (w 0x1824036867b10b6 0x1740c3801f0036 0x103c04d405b803a 0x27cc3b989d90c1a) (w 0x194061831b111a 0x15402d802f0c9a 0x74006800b0036 0x22ba00ec05d003e))) (q (q (w 0x17400e883d0092 0x27d200ec01f009a 0x1c000801d0022 0x4e009801c803f) (w 0xcc55b810f01e9 0x1a400f800702ba 0xd2017c04d003a 0x7c0178abd019e)) (q (w 0x13400e80690026 0xce05e8064805f 0x740348007056e 0xbc009801f009a) (w 0x61c0198a86806b 0x4c01780350036 0x13400e8069003e 0x1f4200ec6510027)))) (q (q (q (w 0x13400380011bae 0x9e200fc0b70026 0x31e4204402f96fe 0x33c00980c1009e) (w 0x1fac116804d0fa2 0xce05b80070002 0x1c3ea802f0fa5 0xee404a402f8026)) (q (w 0xbc36889bd1a1e 0x1f54009803311d6 0x7c3b2800d0fb2 0x602980070002) (w 0x200fc64b0025 0x2272017c0cf008a 0x2c01784c90052 0x2e3428001001a))) (q (q (w 0xa60ae8d070001 0x40098007015d 0x271400040298052 0xce02b8000805f) (w 0x182c479863d1179 0x1e4019891a806b 0x224203808a808b 0x1b5c14885270d86)) (q (w 0x1a2c38389bd024a 0x1f2446280ad095a 0x295401a88e5120a 0x24dc02282cb003e) (w 0x25e44b7891b0186 0x340038005112e 0x194400080790016 0x6c401640058026))))) (q (q (q (q (w 0x1c6eb8065017a 0x55a00fc0010026 0x5ac20685c3087a 0xbbc3c180ab0ba6) (w 0x375c032839d0b12 0x140058007008e 0xfdc2ff80010026 0x3444689730226)) (q (w 0x2c11a831b0c1a 0x1400f800100f2 0x1034111400780f2 0x276445189f30ee6) (w 0x6c1648973111a 0x192c00680470066 0xbc00980050016 0x1ee2005c079000e))) (q (q (w 0x228c4f985ff020e 0x1d1c05e80c30486 0x6c06780650812 0x1e4003800b0002) (w 0x1944014801d000a 0x59401240018026 0x2002c0011662 0xcb4000400784fa)) (q (w 0x3608f80008017 0x2009c1150001 0xc1c000401b8606 0x7e1848000803b) (w 0x2012c27f0001 0xcc400040298b5e 0xbe1978000805b 0x2019c8590001)))) (q (q (q (w 0x2544000403595ca 0x11e2f58000808b 0x2024ccf90001 0x8cc000404d8bda) (w 0x14e0308000809f 0x202ac6af0001 0x5c00040578d7e 0x16e0398000802f)) (q (w 0x202ec5d70001 0x2144000406180fa 0x106020800080c7 0x2032c3250001) (w 0x23c0004067811a 0x1ae149800080d3 0x2036c0930001 0xc14000406f812e))) (q (q (w 0x3e007800080e7 0x201bc0370001 0x1440ba40018042 0x195a010c06b008a) (w 0x13453a805d0fee 0x44434280570082 0x2e5a020c91f0342 0x11c231805500de)) (q (w 0x1042a08685004a 0x3c48d4041923e 0x1165cb8416801f 0x342020c64d0081) (w 0x16d2023c1ed03ce 0x11400d40518222 0x15c2a18a76808b 0x6088891f0002)))))) (q (q (q (q (q (w 0x2ac6c8892d12f1 0x90c11280530032 0x134054830b00a2 0x68453a85430026) (w 0x407f8111123e 0x9423180448003 0x150448f80410d0a 0x600780290002)) (q (w 0x7a007c60900d9 0x35ac41840198052 0x25644ed860f0096 0xb3c01989f91b5e) (w 0xdc0168225005e 0x840368043003a 0x7e0008029016a 0x183c4ed82f11b51))) (q (q (w 0x4dc036807313f2 0x9c670803f0106 0x21c01b802100b2 0x64003801f02ea) (w 0x9e0148001016a 0x195c1a2860f0005 0x7c0ba809f004e 0x1b400e8019000e)) (q (w 0xe0008029016a 0x76a00fc09f009d 0x4dc0f18167157e 0x16402f80470106) (w 0x2a40178175007e 0xc0ae8011003e 0xa405a8007003a 0x2192001c0010032)))) (q (q (q (w 0x21b443a876d0756 0x66018822c8023 0x20b44188da31065 0x644fc860f1076) (w 0xbc1be82cf0066 0x214021806d0456 0x74035802102ea 0x2d4328802900e2)) (q (w 0x36a2001c0010006 0x36bc4ac89db05ca 0x1954002856c8033 0x5d2002c0a9059e) (w 0x404f8065002e 0xac59f8922802f 0x16d4001401d8006 0x646dd401f8052))) (q (q (w 0x6c20b800b0a76 0xf40ba8007006a 0x27e400982cf026e 0x3400e8029003e) (w 0x405a80370006 0xe1425b84888017 0x14fc08b8039018a 0x241f586490a92)) (q (w 0x89c3268987086e 0x1a1c024801b0452 0x1f0430b803f02ea 0x2c0118017003e) (w 0xc000800d003a 0x28a004c029016a 0x276c6d48a17063e 0x246dd8daf12b2))))) (q (q (q (w 0x3fc009800d059e 0xdc01480170006 0x2605a801d0002 0x423a8c550b69) (w 0x271c2638da88017 0x18c00883510d92 0x1124185843d00b6 0x1c01a89f90036)) (q (w 0x90c315801502ea 0x1c400b80ff003e 0x24325800b0ca2 0xc01480b50002) (w 0x4c0024007803a 0x1a2001c003000e 0xaec00780250052 0x15ca002c0010006))) (q (w 0x18400a803b00a6 0x14067802901a2 0x3380010006 0x0) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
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
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z887 := (m.upC 17 0 [16, 25] (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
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
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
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
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1756 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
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
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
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
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2178 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2186 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2190 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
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
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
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
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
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
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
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
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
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
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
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
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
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
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h23 h59 h69 h73 h95 h97 h124 h128
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u69 := posOk (f:=f) (i:=69) ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mpr h69)
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u69 (R u65 Z24 65) 69)
  have u81 := (R u69 (R u65 Z29 65) 69)
  have u5 := (R u69 Z194 69)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u123 := (R u59 Z3018 59)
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
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2457767 := ⟨⟨⟨⟨⟨⟨(R u1 Z10 1),Z4009,(R u1 Z10 1),(R u1 Z10 1)⟩,Z1058,(R (R Z2010 u111 111) u119 119),Z3001⟩,⟨⟨Z403,Z4091,Z403,Z403⟩,(R (R Z1282 u73 73) u81 81),Z2198,Z3434⟩,⟨⟨Z621,(R Z4165 u124 124),Z621,Z621⟩,(R Z1494 u95 95),Z2363,Z3733⟩,⟨Z795,Z1777,Z2700,Z3915⟩⟩,⟨⟨⟨(R u69 (R u65 Z227 65) 69),(R Z4031 u23 23),(R u69 (R u65 Z227 65) 69),(R u69 (R u65 Z227 65) 69)⟩,(R u82 Z1107 82),Z2044,(R u59 Z3074 59)⟩,⟨⟨Z497,Z4113,Z497,Z497⟩,(R u82 Z1325 82),Z2236,Z3493⟩,⟨(R Z667 u73 73),Z1519,Z2448,Z3774⟩,⟨Z817,(R u98 Z1827 98),Z2767,Z3935⟩⟩,⟨⟨⟨Z293,(R Z4048 u124 124),Z293,Z293⟩,(R (R Z1181 u95 95) u119 119),Z2088,(R u128 Z3217 128)⟩,⟨⟨Z548,Z4129,Z548,Z548⟩,(R (R Z1390 u95 95) u123 123),Z2276,Z3595⟩,⟨Z722,Z1549,(R (R Z2537 u81 81) u97 97),Z3832⟩,⟨(R u82 Z907 82),(R u69 Z1888 69),Z2859,Z3955⟩⟩,⟨⟨⟨Z346,Z4067,Z346,Z346⟩,Z1217,(R u98 Z2148 98),Z3323⟩,⟨⟨Z595,Z4146,Z595,Z595⟩,Z1423,Z2331,Z3642⟩,⟨Z779,(R u128 Z1652 128),(R (R Z2641 u119 119) u123 123),Z3895⟩,⟨(R u18 Z986 18),(R u98 Z1943 98),Z2946,Z3974⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),(R Z4018 u23 23),(R u1 Z101 1),(R u1 Z101 1)⟩,(R u69 Z1065 69),Z2017,(R u63 (R u59 Z3019 59) 63)⟩,⟨⟨(R u1 Z415 1),(R Z4099 u124 124),(R u1 Z415 1),(R u1 Z415 1)⟩,Z1288,(R (R Z2217 u111 111) u123 123),Z3452⟩,⟨Z634,(R (R Z1499 u95 95) u125 125),Z2369,Z3741⟩,⟨Z805,(R (R Z1794 u67 67) u97 97),(R (R Z2724 u55 55) u61 61),Z3919⟩⟩,⟨⟨⟨(R u69 (R u65 Z237 65) 69),Z4035,(R u69 (R u65 Z237 65) 69),(R u69 (R u65 Z237 65) 69)⟩,(R u82 Z1115 82),Z2052,(R u59 Z3081 59)⟩,⟨⟨(R (R Z510 u66 66) u73 73),Z4117,(R (R Z510 u66 66) u73 73),(R (R Z510 u66 66) u73 73)⟩,(R u82 Z1332 82),Z2242,Z3524⟩,⟨Z701,Z1529,(R (R Z2460 u47 47) u64 64),Z3801⟩,⟨Z821,(R u98 Z1837 98),Z2781,Z3939⟩⟩,⟨⟨⟨Z309,Z4053,Z309,Z309⟩,Z1198,Z2102,(R Z3228 u125 125)⟩,⟨⟨(R (R Z562 u67 67) u73 73),Z4134,(R (R Z562 u67 67) u73 73),(R (R Z562 u67 67) u73 73)⟩,Z1394,(R (R Z2300 u47 47) u61 61),Z3614⟩,⟨(R (R Z748 u31 31) u47 47),Z1617,(R u34 (R u18 Z2551 18) 34),Z3857⟩,⟨Z950,(R u69 Z1898 69),(R (R Z2884 u55 55) u64 64),(R Z3959 u124 124)⟩⟩,⟨⟨⟨Z380,Z4072,Z380,Z380⟩,Z1225,(R u98 Z2157 98),Z3335⟩,⟨⟨Z605,Z4152,Z605,Z605⟩,Z1432,Z2339,Z3680⟩,⟨Z783,(R u34 (R u1 Z1668 1) 34),Z2647,Z3901⟩,⟨(R u82 Z1000 82),(R u98 Z1950 98),(R (R Z2959 u123 123) u125 125),Z3978⟩⟩⟩,⟨⟨⟨⟨Z184,(R Z4023 u23 23),Z184,Z184⟩,(R u18 Z1081 18),Z2025,(R u63 (R u59 Z3029 59) 63)⟩,⟨⟨(R u1 Z423 1),Z4105,(R u1 Z423 1),(R u1 Z423 1)⟩,(R u18 Z1302 18),(R (R Z2222 u111 111) u123 123),Z3462⟩,⟨Z647,Z1503,Z2375,Z3759⟩,⟨Z809,(R u34 Z1801 34),(R (R Z2748 u119 119) u125 125),Z3925⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),Z4040,(R (R Z272 u2 2) u5 5),(R (R Z272 u2 2) u5 5)⟩,Z1156,Z2056,Z3177⟩,⟨⟨Z518,Z4121,Z518,Z518⟩,(R u59 Z1345 59),Z2253,Z3560⟩,⟨Z712,Z1535,(R u128 Z2477 128),Z3809⟩,⟨Z829,Z1852,Z2788,Z3945⟩⟩,⟨⟨⟨(R u69 Z329 69),Z4058,(R u69 Z329 69),(R u69 Z329 69)⟩,Z1202,(R (R Z2116 u73 73) u97 97),(R u128 (R u127 Z3298 127) 128)⟩,⟨⟨Z575,Z4138,Z575,Z575⟩,Z1406,Z2311,Z3618⟩,⟨(R Z771 u95 95),(R (R Z1630 u31 31) u64 64),(R u98 (R u82 Z2577 82) 98),Z3868⟩,⟨(R (R Z966 u67 67) u81 81),(R u34 Z1916 34),Z2901,Z3964⟩⟩,⟨⟨⟨Z391,Z4076,Z391,Z391⟩,Z1235,Z2166,Z3375⟩,⟨⟨Z611,(R Z4156 u124 124),Z611,Z611⟩,Z1447,Z2349,Z3688⟩,⟨Z787,(R u98 Z1735 98),Z2664,Z3906⟩,⟨(R u82 Z1011 82),(R (R Z1982 u47 47) u55 55),Z2965,Z3983⟩⟩⟩,⟨⟨⟨⟨(R (R Z191 u66 66) u67 67),(R Z4027 u23 23),(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,(R u18 Z1089 18),Z2040,(R u63 (R u59 Z3036 59) 63)⟩,⟨⟨Z460,Z4109,Z460,Z460⟩,(R u82 Z1316 82),Z2229,Z3467⟩,⟨Z654,Z1510,Z2379,Z3763⟩,⟨Z813,(R u34 Z1813 34),Z2755,Z3930⟩⟩,⟨⟨⟨(R u69 Z281 69),Z4044,(R u69 Z281 69),(R u69 Z281 69)⟩,(R (R Z1177 u95 95) u119 119),Z2062,(R (R Z3201 u61 61) u64 64)⟩,⟨⟨Z531,Z4125,Z531,Z531⟩,Z1370,Z2262,Z3582⟩,⟨Z718,Z1542,(R Z2483 u111 111),Z3827⟩,⟨(R u18 Z887 18),Z1881,Z2800,Z3950⟩⟩,⟨⟨⟨Z336,Z4062,Z336,Z336⟩,Z1213,(R u34 Z2128 34),Z3317⟩,⟨⟨Z588,Z4142,Z588,Z588⟩,Z1413,(R (R Z2326 u111 111) u125 125),Z3633⟩,⟨(R (R Z775 u95 95) u111 111),(R u128 Z1647 128),Z2594,Z3877⟩,⟨(R u18 Z981 18),(R u98 Z1932 98),(R Z2908 u119 119),Z3969⟩⟩,⟨⟨⟨Z399,Z4081,Z399,Z399⟩,Z1262,(R u59 Z2180 59),Z3417⟩,⟨⟨Z615,Z4161,Z615,Z615⟩,(R (R Z1471 u31 31) u61 61),Z2358,Z3706⟩,⟨Z791,(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2680,Z3911⟩,⟨(R (R Z1046 u5 5) u23 23),(R (R Z2005 u111 111) u119 119),Z2989,Z3997⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u5 5),Z4011,(R (R (R u1 Z18 1) u2 2) u5 5),(R (R (R u1 Z18 1) u2 2) u5 5)⟩,(R u69 Z1059 69),Z2011,(R Z3012 u124 124)⟩,⟨⟨Z405,Z4093,Z405,Z405⟩,(R (R Z1285 u73 73) u81 81),Z2200,Z3439⟩,⟨⟨Z622,Z4166,Z622,Z622⟩,(R (R Z1495 u95 95) u125 125),Z2364,Z3735⟩,⟨Z796,Z1778,Z2710,(R Z3916 u124 124)⟩⟩,⟨⟨⟨(R u69 (R u65 Z231 65) 69),(R (R Z4032 u23 23) u124 124),(R u69 (R u65 Z231 65) 69),(R u69 (R u65 Z231 65) 69)⟩,(R u82 Z1109 82),Z2045,(R u59 Z3075 59)⟩,⟨⟨Z498,Z4114,Z498,Z498⟩,(R u82 Z1328 82),Z2239,Z3495⟩,⟨Z671,Z1525,(R (R Z2456 u47 47) u64 64),Z3794⟩,⟨Z818,(R u98 Z1828 98),Z2768,Z3936⟩⟩,⟨⟨⟨Z300,Z4049,Z300,Z300⟩,Z1182,Z2091,(R u128 Z3218 128)⟩,⟨⟨Z557,Z4130,Z557,Z557⟩,(R Z1391 u123 123),Z2285,Z3596⟩,⟨Z723,Z1550,(R (R Z2538 u81 81) u97 97),Z3842⟩,⟨(R u82 Z910 82),Z1892,(R (R Z2880 u55 55) u64 64),Z3956⟩⟩,⟨⟨⟨Z353,Z4068,Z353,Z353⟩,Z1218,(R u98 Z2151 98),Z3325⟩,⟨⟨Z599,Z4148,Z599,Z599⟩,Z1425,Z2332,Z3644⟩,⟨Z780,(R Z1653 u95 95),(R (R Z2642 u119 119) u123 123),Z3896⟩,⟨(R u82 Z997 82),(R u98 Z1944 98),Z2947,Z3975⟩⟩⟩,⟨⟨⟨⟨Z146,(R Z4019 u23 23),Z146,Z146⟩,(R u69 Z1069 69),Z2019,(R u63 (R u59 Z3023 59) 63)⟩,⟨⟨(R u1 Z417 1),Z4101,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u18 Z1290 18),(R (R Z2219 u111 111) u123 123),Z3456⟩,⟨Z637,Z1500,Z2370,Z3745⟩,⟨Z806,(R (R Z1795 u67 67) u97 97),(R (R Z2726 u55 55) u61 61),(R Z3922 u23 23)⟩⟩,⟨⟨⟨(R u69 (R u65 Z238 65) 69),Z4036,(R u69 (R u65 Z238 65) 69),(R u69 (R u65 Z238 65) 69)⟩,(R u82 Z1120 82),Z2053,Z3085⟩,⟨⟨Z512,Z4118,Z512,Z512⟩,(R u82 Z1334 82),Z2243,Z3525⟩,⟨Z703,Z1532,(R Z2461 u64 64),Z3803⟩,⟨Z825,(R u98 Z1838 98),Z2782,Z3940⟩⟩,⟨⟨⟨Z318,Z4054,Z318,Z318⟩,Z1199,(R (R Z2112 u73 73) u97 97),(R u128 (R u127 Z3292 127) 128)⟩,⟨⟨(R (R Z564 u67 67) u73 73),Z4135,(R (R Z564 u67 67) u73 73),(R (R Z564 u67 67) u73 73)⟩,Z1400,(R (R Z2302 u47 47) u61 61),Z3615⟩,⟨(R (R Z749 u31 31) u47 47),Z1623,(R u34 (R u18 Z2557 18) 34),Z3860⟩,⟨Z952,(R Z1899 u97 97),(R u128 Z2896 128),Z3960⟩⟩,⟨⟨⟨Z385,Z4073,Z385,Z385⟩,Z1227,(R u98 Z2160 98),Z3337⟩,⟨⟨Z606,Z4153,Z606,Z606⟩,Z1437,Z2341,Z3682⟩,⟨Z784,(R u34 (R u1 Z1669 1) 34),Z2652,Z3902⟩,⟨(R u82 Z1007 82),Z1955,(R (R Z2960 u123 123) u125 125),(R Z3979 u124 124)⟩⟩⟩,⟨⟨⟨⟨Z185,(R Z4024 u23 23),Z185,Z185⟩,(R u18 Z1083 18),Z2028,(R u63 (R u59 Z3030 59) 63)⟩,⟨⟨(R u1 Z424 1),Z4106,(R u1 Z424 1),(R u1 Z424 1)⟩,(R u18 Z1303 18),Z2223,Z3463⟩,⟨Z648,Z1504,Z2376,Z3760⟩,⟨Z810,(R u34 Z1802 34),(R (R Z2750 u119 119) u125 125),Z3926⟩⟩,⟨⟨⟨(R u69 Z275 69),Z4041,(R u69 Z275 69),(R u69 Z275 69)⟩,Z1158,Z2058,(R (R Z3198 u61 61) u64 64)⟩,⟨⟨Z524,(R Z4122 u124 124),Z524,Z524⟩,(R u59 Z1351 59),Z2254,Z3561⟩,⟨Z713,Z1536,(R u128 Z2478 128),Z3813⟩,⟨(R u18 (R u1 Z836 1) 18),Z1854,Z2789,Z3946⟩⟩,⟨⟨⟨(R u69 Z330 69),Z4059,(R u69 Z330 69),(R u69 Z330 69)⟩,Z1210,Z2117,(R u128 (R u127 Z3299 127) 128)⟩,⟨⟨Z581,(R Z4139 u124 124),Z581,Z581⟩,Z1407,(R (R Z2323 u111 111) u125 125),Z3619⟩,⟨(R Z772 u111 111),(R (R Z1631 u31 31) u64 64),(R u98 (R u82 Z2583 82) 98),Z3873⟩,⟨(R (R Z967 u67 67) u81 81),(R u34 Z1918 34),(R u128 Z2903 128),Z3965⟩⟩,⟨⟨⟨Z392,(R Z4077 u124 124),Z392,Z392⟩,Z1241,Z2170,Z3382⟩,⟨⟨Z612,Z4157,Z612,Z612⟩,Z1455,Z2354,Z3697⟩,⟨Z788,(R u98 Z1736 98),Z2665,Z3907⟩,⟨Z1023,(R (R Z1983 u47 47) u55 55),Z2966,Z3985⟩⟩⟩,⟨⟨⟨⟨(R u69 (R u65 Z221 65) 69),(R Z4028 u23 23),(R u69 (R u65 Z221 65) 69),(R u69 (R u65 Z221 65) 69)⟩,(R u18 Z1094 18),Z2041,(R u63 (R u59 Z3037 59) 63)⟩,⟨⟨Z471,Z4110,Z471,Z471⟩,(R u82 Z1319 82),Z2230,Z3488⟩,⟨(R u69 Z658 69),Z1513,Z2380,Z3764⟩,⟨Z814,(R u34 Z1814 34),Z2756,Z3931⟩⟩,⟨⟨⟨(R u69 Z282 69),Z4045,(R u69 Z282 69),(R u69 Z282 69)⟩,(R Z1178 u119 119),Z2063,(R u128 Z3214 128)⟩,⟨⟨Z536,Z4126,Z536,Z536⟩,Z1375,Z2267,Z3589⟩,⟨Z719,Z1545,Z2488,Z3829⟩,⟨(R u18 Z894 18),(R u69 Z1882 69),Z2801,Z3951⟩⟩,⟨⟨⟨(R u69 Z340 69),(R Z4063 u124 124),(R u69 Z340 69),(R u69 Z340 69)⟩,Z1214,(R u34 Z2132 34),Z3318⟩,⟨⟨Z590,Z4143,Z590,Z590⟩,Z1414,(R (R Z2328 u111 111) u125 125),Z3635⟩,⟨(R (R Z776 u95 95) u111 111),(R u128 Z1648 128),Z2623,Z3878⟩,⟨(R u18 Z982 18),(R u98 Z1936 98),Z2912,Z3970⟩⟩,⟨⟨⟨Z400,Z4083,Z400,Z400⟩,Z1265,(R u59 Z2186 59),Z3424⟩,⟨⟨Z616,Z4162,Z616,Z616⟩,(R (R Z1473 u31 31) u61 61),Z2359,Z3716⟩,⟨Z792,Z1746,Z2683,Z3912⟩,⟨Z1051,(R Z2006 u111 111),Z2990,Z4002⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z89 1),(R Z4013 u124 124),(R u1 Z89 1),(R u1 Z89 1)⟩,(R u69 Z1063 69),Z2013,(R Z3015 u124 124)⟩,⟨⟨(R u1 Z408 1),Z4095,(R u1 Z408 1),(R u1 Z408 1)⟩,(R (R Z1286 u73 73) u81 81),Z2205,Z3445⟩,⟨⟨Z628,(R Z4167 u124 124),Z628,Z628⟩,(R (R Z1496 u95 95) u125 125),Z2365,Z3738⟩,⟨Z797,Z1780,(R (R Z2721 u55 55) u61 61),Z3917⟩⟩,⟨⟨⟨(R u69 (R u65 Z232 65) 69),(R Z4033 u23 23),(R u69 (R u65 Z232 65) 69),(R u69 (R u65 Z232 65) 69)⟩,(R u82 Z1113 82),Z2046,(R u59 Z3079 59)⟩,⟨⟨Z504,Z4115,Z504,Z504⟩,(R u82 Z1329 82),Z2240,Z3496⟩,⟨Z694,Z1527,(R (R Z2458 u47 47) u64 64),Z3799⟩,⟨Z819,(R u98 Z1829 98),Z2778,Z3937⟩⟩,⟨⟨⟨Z305,Z4050,Z305,Z305⟩,Z1196,Z2093,(R u128 Z3219 128)⟩,⟨⟨(R (R Z559 u67 67) u73 73),(R Z4131 u124 124),(R (R Z559 u67 67) u73 73),(R (R Z559 u67 67) u73 73)⟩,(R (R Z1392 u95 95) u123 123),(R (R Z2297 u47 47) u61 61),Z3604⟩,⟨Z724,Z1552,(R (R Z2539 u81 81) u97 97),Z3849⟩,⟨(R u82 (R (R Z916 u66 66) u81 81) 82),(R u69 Z1893 69),(R (R Z2881 u55 55) u64 64),Z3957⟩⟩,⟨⟨⟨Z378,Z4069,Z378,Z378⟩,Z1222,(R u98 Z2152 98),Z3327⟩,⟨⟨Z600,(R Z4149 u124 124),Z600,Z600⟩,Z1426,Z2333,Z3651⟩,⟨Z781,(R u34 (R u1 Z1663 1) 34),(R (R Z2645 u119 119) u123 123),Z3897⟩,⟨(R u82 Z998 82),(R u98 Z1948 98),Z2948,Z3976⟩⟩⟩,⟨⟨⟨⟨Z158,(R Z4020 u23 23),Z158,Z158⟩,(R Z1071 u81 81),Z2020,(R u63 (R u59 Z3024 59) 63)⟩,⟨⟨(R u1 Z420 1),Z4103,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u18 Z1297 18),(R Z2220 u123 123),Z3458⟩,⟨(R Z639 u5 5),Z1501,Z2371,Z3756⟩,⟨Z807,(R (R Z1796 u67 67) u97 97),Z2736,Z3923⟩⟩,⟨⟨⟨(R u69 (R u65 Z239 65) 69),Z4038,(R u69 (R u65 Z239 65) 69),(R u69 (R u65 Z239 65) 69)⟩,(R u82 Z1121 82),Z2054,Z3091⟩,⟨⟨Z513,Z4119,Z513,Z513⟩,Z1337,Z2247,Z3553⟩,⟨Z707,Z1533,(R u128 Z2473 128),Z3806⟩,⟨Z826,(R u98 Z1839 98),Z2783,(R Z3943 u23 23)⟩⟩,⟨⟨⟨(R (R Z323 u5 5) u23 23),Z4055,(R (R Z323 u5 5) u23 23),(R (R Z323 u5 5) u23 23)⟩,Z1200,(R (R Z2114 u73 73) u97 97),(R u128 (R u127 Z3293 127) 128)⟩,⟨⟨Z565,Z4136,Z565,Z565⟩,Z1401,Z2307,Z3616⟩,⟨(R (R Z750 u31 31) u47 47),(R (R Z1628 u31 31) u64 64),(R u34 (R u18 Z2560 18) 34),Z3861⟩,⟨Z961,Z1905,(R u128 Z2899 128),Z3961⟩⟩,⟨⟨⟨Z386,Z4074,Z386,Z386⟩,Z1230,(R u98 Z2161 98),Z3339⟩,⟨⟨Z607,Z4154,Z607,Z607⟩,(R Z1442 u124 124),Z2343,Z3684⟩,⟨Z785,(R u34 Z1720 34),Z2653,Z3903⟩,⟨(R u82 Z1008 82),Z1958,(R (R Z2961 u123 123) u125 125),Z3980⟩⟩⟩,⟨⟨⟨⟨Z187,(R Z4025 u23 23),Z187,Z187⟩,(R u18 Z1087 18),Z2031,(R u63 (R u59 Z3031 59) 63)⟩,⟨⟨(R u1 Z426 1),Z4107,(R u1 Z426 1),(R u1 Z426 1)⟩,(R u18 Z1305 18),Z2224,Z3464⟩,⟨(R u69 Z652 69),Z1507,Z2377,Z3761⟩,⟨Z811,(R u34 Z1810 34),(R (R Z2752 u119 119) u125 125),Z3928⟩⟩,⟨⟨⟨(R u69 Z276 69),Z4042,(R u69 Z276 69),(R u69 Z276 69)⟩,Z1161,Z2060,(R (R Z3199 u61 61) u64 64)⟩,⟨⟨Z525,Z4123,Z525,Z525⟩,(R u59 Z1357 59),Z2256,Z3564⟩,⟨Z715,Z1538,(R u128 Z2480 128),Z3823⟩,⟨(R u18 (R u1 Z838 1) 18),Z1866,Z2793,Z3947⟩⟩,⟨⟨⟨Z334,Z4060,Z334,Z334⟩,Z1211,(R u34 Z2119 34),(R u128 (R u127 Z3300 127) 128)⟩,⟨⟨Z586,Z4140,Z586,Z586⟩,Z1411,(R Z2324 u111 111),Z3620⟩,⟨(R (R Z773 u95 95) u111 111),(R Z1632 u64 64),(R u98 (R u82 Z2586 82) 98),Z3874⟩,⟨(R (R Z969 u67 67) u81 81),(R u34 Z1922 34),Z2904,Z3966⟩⟩,⟨⟨⟨Z395,Z4078,Z395,Z395⟩,Z1248,(R u59 Z2173 59),Z3395⟩,⟨⟨Z613,Z4158,Z613,Z613⟩,(R (R Z1469 u31 31) u61 61),Z2356,Z3703⟩,⟨Z789,(R u98 Z1739 98),Z2671,Z3908⟩,⟨Z1032,(R (R Z1984 u47 47) u55 55),Z2977,Z3993⟩⟩⟩,⟨⟨⟨⟨(R u69 (R u65 Z225 65) 69),(R Z4029 u23 23),(R u69 (R u65 Z225 65) 69),(R u69 (R u65 Z225 65) 69)⟩,(R u18 Z1095 18),Z2042,(R u59 Z3042 59)⟩,⟨⟨Z472,Z4111,Z472,Z472⟩,(R u82 Z1322 82),Z2233,Z3489⟩,⟨(R u69 Z659 69),Z1515,Z2435,Z3767⟩,⟨Z815,Z1824,Z2757,Z3933⟩⟩,⟨⟨⟨Z287,Z4046,Z287,Z287⟩,(R (R Z1179 u95 95) u119 119),Z2064,(R u128 Z3215 128)⟩,⟨⟨Z544,Z4127,Z544,Z544⟩,Z1381,(R Z2270 u124 124),Z3591⟩,⟨Z720,Z1546,Z2512,Z3830⟩,⟨(R u18 (R Z900 u2 2) 18),Z1886,Z2802,Z3952⟩⟩,⟨⟨⟨(R u69 Z341 69),Z4064,(R u69 Z341 69),(R u69 Z341 69)⟩,Z1215,(R u34 Z2137 34),Z3319⟩,⟨⟨Z593,Z4144,Z593,Z593⟩,Z1418,Z2329,Z3639⟩,⟨Z777,(R u128 Z1650 128),Z2630,Z3879⟩,⟨(R u18 Z983 18),(R u98 Z1937 98),Z2922,Z3971⟩⟩,⟨⟨⟨Z401,Z4085,Z401,Z401⟩,Z1268,(R u59 Z2190 59),Z3427⟩,⟨⟨Z617,(R Z4163 u124 124),Z617,Z617⟩,Z1479,Z2361,Z3724⟩,⟨Z793,Z1756,Z2696,Z3913⟩,⟨(R u69 Z1052 69),(R (R Z2008 u111 111) u119 119),Z2997,Z4005⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z99 1),(R Z4017 u23 23),(R u1 Z99 1),(R u1 Z99 1)⟩,Z1064,Z2016,(R Z3017 u124 124)⟩,⟨⟨(R u1 Z411 1),Z4097,(R u1 Z411 1),(R u1 Z411 1)⟩,(R (R Z1287 u73 73) u81 81),Z2211,Z3451⟩,⟨Z630,(R (R Z1497 u95 95) u125 125),Z2368,Z3739⟩,⟨Z804,Z1789,(R (R Z2722 u55 55) u61 61),Z3918⟩⟩,⟨⟨⟨(R u69 (R u65 Z233 65) 69),Z4034,(R u69 (R u65 Z233 65) 69),(R u69 (R u65 Z233 65) 69)⟩,(R u82 Z1114 82),Z2047,(R u59 Z3080 59)⟩,⟨⟨(R (R Z509 u66 66) u73 73),Z4116,(R (R Z509 u66 66) u73 73),(R (R Z509 u66 66) u73 73)⟩,(R u82 Z1331 82),Z2241,Z3521⟩,⟨Z695,Z1528,(R (R Z2459 u47 47) u64 64),Z3800⟩,⟨Z820,(R u98 Z1836 98),Z2779,(R Z3938 u124 124)⟩⟩,⟨⟨⟨Z307,Z4051,Z307,Z307⟩,Z1197,Z2096,Z3222⟩,⟨⟨(R (R Z560 u67 67) u73 73),Z4132,(R (R Z560 u67 67) u73 73),(R (R Z560 u67 67) u73 73)⟩,(R (R Z1393 u95 95) u123 123),(R (R Z2299 u47 47) u61 61),Z3613⟩,⟨(R (R Z747 u31 31) u47 47),Z1606,Z2541,Z3854⟩,⟨Z948,(R u69 Z1894 69),(R (R Z2883 u55 55) u64 64),Z3958⟩⟩,⟨⟨⟨Z379,Z4070,Z379,Z379⟩,Z1224,(R u98 Z2154 98),Z3328⟩,⟨⟨Z601,(R Z4150 u124 124),Z601,Z601⟩,Z1428,Z2335,Z3654⟩,⟨Z782,(R u34 (R u1 Z1666 1) 34),(R (R Z2646 u119 119) u123 123),(R Z3900 u23 23)⟩,⟨(R u82 Z999 82),(R u98 Z1949 98),Z2958,Z3977⟩⟩⟩,⟨⟨⟨⟨Z159,(R Z4022 u23 23),Z159,Z159⟩,(R u18 Z1077 18),Z2021,(R u63 (R u59 Z3025 59) 63)⟩,⟨⟨(R u1 Z421 1),Z4104,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u18 Z1299 18),(R (R Z2221 u111 111) u123 123),Z3460⟩,⟨(R u69 Z646 69),Z1502,Z2374,Z3758⟩,⟨Z808,Z1799,(R (R Z2747 u119 119) u125 125),Z3924⟩⟩,⟨⟨⟨(R u69 Z244 69),Z4039,(R u69 Z244 69),(R u69 Z244 69)⟩,Z1126,Z2055,(R Z3097 u64 64)⟩,⟨⟨Z517,Z4120,Z517,Z517⟩,Z1341,Z2250,Z3559⟩,⟨Z711,Z1534,(R u128 Z2475 128),Z3808⟩,⟨Z828,(R u98 Z1840 98),Z2787,Z3944⟩⟩,⟨⟨⟨(R u69 Z328 69),Z4056,(R u69 Z328 69),(R u69 Z328 69)⟩,Z1201,(R (R Z2115 u73 73) u97 97),(R u128 (R u127 Z3294 127) 128)⟩,⟨⟨Z568,Z4137,Z568,Z568⟩,Z1404,Z2309,Z3617⟩,⟨Z751,(R (R Z1629 u31 31) u64 64),(R u34 (R u18 Z2561 18) 34),Z3866⟩,⟨(R (R Z964 u67 67) u81 81),(R u34 Z1910 34),(R u128 Z2900 128),(R Z3963 u23 23)⟩⟩,⟨⟨⟨Z389,Z4075,Z389,Z389⟩,Z1234,(R u98 Z2163 98),Z3341⟩,⟨⟨Z610,Z4155,Z610,Z610⟩,(R Z1446 u124 124),Z2345,Z3686⟩,⟨Z786,(R u34 (R Z1729 u2 2) 34),Z2654,Z3904⟩,⟨(R u82 Z1009 82),(R (R Z1979 u47 47) u55 55),(R (R Z2964 u123 123) u125 125),(R Z3981 u23 23)⟩⟩⟩,⟨⟨⟨⟨(R (R Z190 u66 66) u67 67),(R Z4026 u23 23),(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,(R u18 Z1088 18),Z2039,(R u63 (R u59 Z3035 59) 63)⟩,⟨⟨Z459,Z4108,Z459,Z459⟩,Z1311,Z2228,Z3465⟩,⟨(R u69 Z653 69),Z1509,Z2378,Z3762⟩,⟨Z812,(R u34 Z1812 34),Z2753,Z3929⟩⟩,⟨⟨⟨(R u69 Z277 69),Z4043,(R u69 Z277 69),(R u69 Z277 69)⟩,(R Z1176 u95 95),Z2061,(R (R Z3200 u61 61) u64 64)⟩,⟨⟨Z529,Z4124,Z529,Z529⟩,Z1369,Z2258,Z3568⟩,⟨Z716,Z1540,(R u128 Z2481 128),Z3826⟩,⟨(R u18 (R u1 Z840 1) 18),Z1880,Z2794,Z3949⟩⟩,⟨⟨⟨Z335,Z4061,Z335,Z335⟩,Z1212,(R u34 Z2125 34),(R u128 (R Z3316 u124 124) 128)⟩,⟨⟨Z587,Z4141,Z587,Z587⟩,Z1412,(R (R Z2325 u111 111) u125 125),Z3632⟩,⟨(R (R Z774 u95 95) u111 111),(R u128 Z1645 128),(R u98 (R u82 Z2587 82) 98),Z3875⟩,⟨Z970,(R u34 Z1924 34),(R u128 Z2905 128),Z3967⟩⟩,⟨⟨⟨Z398,Z4079,Z398,Z398⟩,Z1259,(R u59 Z2178 59),Z3397⟩,⟨⟨Z614,(R Z4160 u124 124),Z614,Z614⟩,(R (R Z1470 u31 31) u61 61),Z2357,Z3704⟩,⟨Z790,(R u98 Z1740 98),Z2679,Z3909⟩,⟨(R (R Z1044 u5 5) u23 23),Z1985,Z2978,Z3995⟩⟩⟩,⟨⟨⟨⟨(R u69 (R u65 Z226 65) 69),(R Z4030 u23 23),(R u69 (R u65 Z226 65) 69),(R u69 (R u65 Z226 65) 69)⟩,(R u82 Z1103 82),Z2043,(R u59 Z3073 59)⟩,⟨⟨(R Z483 u2 2),(R Z4112 u124 124),(R Z483 u2 2),(R Z483 u2 2)⟩,(R u82 Z1323 82),Z2235,Z3491⟩,⟨(R u69 Z664 69),Z1516,Z2446,Z3773⟩,⟨Z816,(R u98 Z1826 98),Z2762,Z3934⟩⟩,⟨⟨⟨Z288,Z4047,Z288,Z288⟩,(R (R Z1180 u95 95) u119 119),Z2070,(R u128 Z3216 128)⟩,⟨⟨Z545,Z4128,Z545,Z545⟩,(R (R Z1389 u95 95) u123 123),(R Z2275 u124 124),Z3594⟩,⟨Z721,Z1548,Z2525,Z3831⟩,⟨(R u82 Z906 82),(R u69 Z1887 69),Z2805,Z3954⟩⟩,⟨⟨⟨(R u69 Z342 69),Z4065,(R u69 Z342 69),(R u69 Z342 69)⟩,Z1216,(R u98 Z2145 98),Z3321⟩,⟨⟨Z594,Z4145,Z594,Z594⟩,Z1421,Z2330,Z3641⟩,⟨Z778,(R u128 Z1651 128),Z2636,Z3881⟩,⟨(R u18 Z985 18),(R u98 Z1942 98),(R u59 Z2926 59),Z3972⟩⟩,⟨⟨⟨Z402,Z4088,Z402,Z402⟩,Z1274,(R Z2192 u47 47),Z3432⟩,⟨⟨Z618,Z4164,Z618,Z618⟩,Z1481,Z2362,Z3726⟩,⟨Z794,Z1770,(R Z2699 u124 124),Z3914⟩,⟨Z1053,(R (R Z2009 u111 111) u119 119),Z2998,Z4007⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
