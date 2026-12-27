import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1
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
private def s2457734 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 12953551032) (lf 136349911810076) (lf 141838208024582)) (node (lf 14161240211) (lf 14564368595) (lf 14161240211) (lf 14161240211)) (node (lf 1288047087694561294) (lf 1585320401323098144) (lf 1288047087694561294) (lf 1288047087694561294)) (node (lf 35737416572945) (lf 3408159) (lf 35737416572945) (lf 35737416572945))) (node (node (lf 10403045515) (lf 14027399367) (lf 123157785346106) (lf 10403045515)) (node (lf 118208171548823) (lf 118211594469526) (lf 118208171548823) (lf 118208171548823)) (node (lf 53330676293663) (lf 15168225446) (lf 53330676293663) (lf 53330676293663)) (node (lf 133053390684339) (lf 3359063) (lf 133053390684339) (lf 133053390684339))) (node (node (lf 17043571204107) (lf 14832771277) (lf 17043571204107) (lf 17043571204107)) (node (lf 972878684850651272) (lf 136903761928345) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 1384615) (lf 15839592624) (lf 1384615) (lf 1384615)) (node (lf 136902151184553) (lf 3359091) (lf 136902151184553) (lf 136902151184553))) (node (node (lf 114908697059465) (lf 14027432081) (lf 114908697059465) (lf 114908697059465)) (node (lf 120407194820747) (lf 53332555816989) (lf 120407194820747) (lf 120407194820747)) (node (lf 15906218155) (lf 136905574121656) (lf 15906218155) (lf 15906218155)) (node (lf 4094124085) (lf 1179664) (lf 4094124085) (lf 4094124085)))) (node (node (node (lf 9597689991) (lf 178126521466952) (lf 119857371365406) (lf 9597689991)) (node (lf 99516339626131) (lf 16443449557) (lf 99516339626131) (lf 99516339626131)) (node (lf 10671571086) (lf 15101296856) (lf 10671571086) (lf 10671571086)) (node (lf 12953460881) (lf 3309861) (lf 12953460881) (lf 12953460881))) (node (node (lf 13624369291) (lf 14027399305) (lf 123159932829786) (lf 13624369291)) (node (lf 963853893275631750) (lf 66526426882073) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 35736342732817) (lf 1908937) (lf 35736342732817) (lf 35736342732817)) (node (lf 12685090997) (lf 3359067) (lf 12685090997) (lf 12685090997))) (node (node (lf 10671497359) (lf 14832738445) (lf 10671497359) (lf 10671497359)) (node (lf 50031738724379) (lf 9150593986187708924056) (lf 50031738724379) (lf 50031738724379)) (node (lf 11879653543) (lf 1666395641519816786) (lf 11879653543) (lf 11879653543)) (node (lf 1414163272303001642) (lf 3424633) (lf 1414163272303001642) (lf 1414163272303001642))) (node (node (lf 936828446616682632) (lf 15101206673) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 103914386137229) (lf 6510321693) (lf 103914386137229) (lf 103914386137229)) (node (lf 15906218125) (lf 1794235) (lf 15906218125) (lf 15906218125)) (node (lf 106115557187765) (lf 86871619387416) (lf 106115557187765) (lf 106115557187765)))) (node (node (node (lf 11208417415) (lf 14228750536) (lf 1523770) (lf 11208417415)) (node (lf 954862087519248530) (lf 1540279456911474710) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 18144022470673) (lf 1982691) (lf 18144022470673) (lf 18144022470673)) (node (lf 12953460909) (lf 3391803) (lf 12953460909) (lf 12953460909))) (node (node (lf 95118293082253) (lf 14698520779) (lf 95118293082253) (lf 95118293082253)) (node (lf 101715094462613) (lf 123709622509721) (lf 101715094462613) (lf 101715094462613)) (node (lf 53328528744465) (lf 892971) (lf 53328528744465) (lf 53328528744465)) (node (lf 9002857885867424759956) (lf 3375457) (lf 9002857885867424759956) (lf 9002857885867424759956))) (node (node (lf 10671480971) (lf 13624729743) (lf 10671480971) (lf 10671480971)) (node (lf 87421711769739) (lf 1558296054712582170) (lf 87421711769739) (lf 87421711769739)) (node (lf 3959791659) (lf 8121131123) (lf 3959791659) (lf 3959791659)) (node (lf 12685107371) (lf 3391869) (lf 12685107371) (lf 12685107371))) (node (node (lf 1204243) (lf 123709085524113) (lf 1204243) (lf 1204243)) (node (lf 990878240020267148) (lf 121510733389981) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 11879637135) (lf 208914994659388) (lf 11879637135) (lf 11879637135)) (node (lf 106115557138589) (lf 136349643374616) (lf 106115557138589) (lf 106115557138589)))) (node (node (node (lf 110511187435657) (lf 14430036103) (lf 1835104) (lf 110511187435657)) (node (lf 47830836371463) (lf 119311441649815) (lf 47830836371463) (lf 47830836371463)) (node (lf 35736342749209) (lf 15571108038) (lf 35736342749209) (lf 35736342749209)) (node (lf 1466419) (lf 3440961) (lf 1466419) (lf 1466419))) (node (node (lf 918828891648401546) (lf 14027432139) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 972861642219094152) (lf 136903762026649) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1417385) (lf 1941613) (lf 1417385) (lf 1417385)) (node (lf 66524816023577) (lf 3514795) (lf 66524816023577) (lf 66524816023577))) (node (node (lf 1302671) (lf 13557612686) (lf 1302671) (lf 1302671)) (node (lf 102814874558603) (lf 14698569883) (lf 102814874558603) (lf 102814874558603)) (node (lf 102266125508746) (lf 1693419988130267224) (lf 102266125508746) (lf 102266125508746)) (node (lf 35738222026805) (lf 3383707) (lf 35738222026805) (lf 35738222026805))) (node (node (lf 10403111059) (lf 120410953392339) (lf 10403111059) (lf 10403111059)) (node (lf 990895282651824268) (lf 1008927827197264028) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 11812520078) (lf 3260675) (lf 11812520078) (lf 11812520078)) (node (lf 1441187618913452064) (lf 105563585773596) (lf 1441187618913452064) (lf 1441187618913452064))))) (node (node (node (node (lf 1138823) (lf 12953551024) (lf 1294366) (lf 1138823)) (node (lf 7748434236364146507923) (lf 14832804051) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 87421577519247) (lf 1585320401323032608) (lf 87421577519247) (lf 87421577519247)) (node (lf 12953460909) (lf 3440927) (lf 12953460909) (lf 12953460909))) (node (node (lf 11476787339) (lf 14564270279) (lf 136351925076026) (lf 11476787339)) (node (lf 118207768879239) (lf 1777753) (lf 118207768879239) (lf 118207768879239)) (node (lf 18143888220177) (lf 1908841) (lf 18143888220177) (lf 18143888220177)) (node (lf 1482805) (lf 3408215) (lf 1482805) (lf 1482805))) (node (node (lf 87420906365067) (lf 15906513101) (lf 87420906365067) (lf 87420906365067)) (node (lf 1269787) (lf 9150593986187843240136) (lf 1269787) (lf 1269787)) (node (lf 1368199) (lf 15839396016) (lf 1368199) (lf 1368199)) (node (lf 1116998273120764072) (lf 3391859) (lf 1116998273120764072) (lf 1116998273120764072))) (node (node (lf 114910844559503) (lf 15101206729) (lf 114910844559503) (lf 114910844559503)) (node (lf 120409073868947) (lf 6241869853) (lf 120409073868947) (lf 120409073868947)) (node (lf 12685025453) (lf 136904768684216) (lf 12685025453) (lf 12685025453)) (node (lf 4094124061) (lf 105562780467216) (lf 4094124061) (lf 4094124061)))) (node (node (node (lf 10134610055) (lf 1679561) (lf 123155906297886) (lf 10134610055)) (node (lf 99516339658901) (lf 14564368533) (lf 99516339658901) (lf 99516339658901)) (node (lf 10671538318) (lf 15101296848) (lf 10671538318) (lf 10671538318)) (node (lf 1581233) (lf 3162419) (lf 1581233) (lf 1581233))) (node (node (lf 13624500363) (lf 15638143177) (lf 136354072559706) (lf 13624500363)) (node (lf 963857191877664902) (lf 123709622509781) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 53328528777233) (lf 1908905) (lf 53328528777233) (lf 53328528777233)) (node (lf 12416622741) (lf 3391835) (lf 12416622741) (lf 12416622741))) (node (node (lf 10671497359) (lf 15906480269) (lf 10671497359) (lf 10671497359)) (node (lf 50029859659787) (lf 1794139) (lf 50029859659787) (lf 50029859659787)) (node (lf 12416589993) (lf 1666395090623021106) (lf 12416589993) (lf 12416589993)) (node (lf 1414163272303001626) (lf 3449251) (lf 1414163272303001626) (lf 1414163272303001626))) (node (node (lf 936845489248256140) (lf 1712273) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 121506572181645) (lf 123709890978005) (lf 121506572181645) (lf 121506572181645)) (node (lf 8707709976289488486540) (lf 16242131130) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 106115557187757) (lf 1245208) (lf 106115557187757) (lf 106115557187757)))) (node (node (node (lf 13355901063) (lf 1630279) (lf 1572928) (lf 13355901063)) (node (lf 1237015) (lf 1540279456911376406) (lf 1237015) (lf 1237015)) (node (lf 35736342749213) (lf 15638225095) (lf 35736342749213) (lf 35736342749213)) (node (lf 106114751733905) (lf 3522875) (lf 106114751733905) (lf 106114751733905))) (node (node (lf 112710479126669) (lf 13758980235) (lf 112710479126669) (lf 112710479126669)) (node (lf 101715094462601) (lf 119311441666201) (lf 101715094462601) (lf 101715094462601)) (node (lf 53330676293657) (lf 7315677259) (lf 53330676293657) (lf 53330676293657)) (node (lf 1515577) (lf 3408225) (lf 1515577) (lf 1515577))) (node (node (lf 1171595) (lf 13960298694) (lf 1171595) (lf 1171595)) (node (lf 120407194837147) (lf 1558295504352788506) (lf 120407194837147) (lf 120407194837147)) (node (lf 12550774955) (lf 8121131061) (lf 12550774955) (lf 12550774955)) (node (lf 12550758555) (lf 3416479) (lf 12550758555) (lf 12550758555))) (node (node (lf 5570224147) (lf 15101206673) (lf 5570224147) (lf 5570224147)) (node (lf 990895282651873428) (lf 123709890928797) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 11476983951) (lf 208914457788476) (lf 11476983951) (lf 11476983951)) (node (lf 106115557073053) (lf 86871887822876) (lf 106115557073053) (lf 106115557073053)))) (node (node (node (lf 110512261177481) (lf 1630343) (lf 1982578) (lf 110512261177481)) (node (lf 87421443301523) (lf 118211661586583) (lf 87421443301523) (lf 87421443301523)) (node (lf 53328528793625) (lf 15571108006) (lf 53328528793625) (lf 53328528793625)) (node (lf 1378133375302656018) (lf 3506497) (lf 1378133375302656018) (lf 1378133375302656018))) (node (node (lf 918828892453707914) (lf 14832738507) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 972878684850667668) (lf 136904298930377) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 1482921) (lf 15906472108) (lf 1482921) (lf 1482921)) (node (lf 106115288703129) (lf 3539297) (lf 106115288703129) (lf 106115288703129))) (node (node (lf 79724190736521) (lf 1712209) (lf 79724190736521) (lf 79724190736521)) (node (lf 120407060603019) (lf 14698504347) (lf 120407060603019) (lf 120407060603019)) (node (lf 7315267629) (lf 1693419988130136120) (lf 7315267629) (lf 7315267629)) (node (lf 35738222026797) (lf 83572547584016) (lf 35738222026797) (lf 35738222026797))) (node (node (lf 12013723795) (lf 133605092925651) (lf 12013723795) (lf 12013723795)) (node (lf 1302559) (lf 995415378645057692) (lf 1302559) (lf 1302559)) (node (lf 11409866894) (lf 3293443) (lf 11409866894) (lf 11409866894)) (node (lf 1441187618913386528) (lf 117658213859356) (lf 1441187618913386528) (lf 1441187618913386528))))) (node (node (node (node (lf 1204363) (lf 12953518256) (lf 105563719991326) (lf 1204363)) (node (lf 86321931657363) (lf 16443416787) (lf 86321931657363) (lf 86321931657363)) (node (lf 87421510402190) (lf 1585320401054597152) (lf 87421510402190) (lf 87421510402190)) (node (lf 1450157) (lf 3522847) (lf 1450157) (lf 1450157))) (node (node (lf 13624270987) (lf 15638012103) (lf 119859653066816) (lf 13624270987)) (node (lf 118208171532435) (lf 66526963769431) (lf 118208171532435) (lf 118208171532435)) (node (lf 35736342732825) (lf 197919140020264) (lf 35736342732825) (lf 35736342732825)) (node (lf 3825639475) (lf 3424599) (lf 3825639475) (lf 3825639475))) (node (node (lf 9731956875) (lf 14027432077) (lf 9731956875) (lf 9731956875)) (node (lf 32437673631771) (lf 8265118743802991411352) (lf 32437673631771) (lf 32437673631771)) (node (lf 3825606697) (lf 15570960560) (lf 3825606697) (lf 3825606697)) (node (lf 1116994424494424216) (lf 3375481) (lf 1116994424494424216) (lf 1116994424494424216))) (node (node (lf 114910844559501) (lf 1712329) (lf 114910844559501) (lf 114910844559501)) (node (lf 120409073868939) (lf 6510321749) (lf 120409073868939) (lf 120409073868939)) (node (lf 15906250925) (lf 1990875) (lf 15906250925) (lf 15906250925)) (node (lf 4362575925) (lf 123154966773776) (lf 4362575925) (lf 4362575925)))) (node (node (node (lf 11208351879) (lf 1745097) (lf 133051511095326) (lf 11208351879)) (node (lf 117108525703317) (lf 14832803989) (lf 117108525703317) (lf 117108525703317)) (node (lf 87421510402190) (lf 15101264080) (lf 87421510402190) (lf 87421510402190)) (node (lf 1450129) (lf 3277107) (lf 1450129) (lf 1450129))) (node (node (lf 7453250302387237781643) (lf 1663051) (lf 136354475212896) (lf 7453250302387237781643)) (node (lf 963857191810515078) (lf 119311441764505) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 53330676293661) (lf 16712016041) (lf 53330676293661) (lf 53330676293661)) (node (lf 16443187381) (lf 3539291) (lf 16443187381) (lf 16443187381))) (node (node (lf 1187983) (lf 14027415751) (lf 1187983) (lf 1187983)) (node (lf 50031738740763) (lf 1558296054712647754) (lf 50031738740763) (lf 50031738740763)) (node (lf 11879653513) (lf 1099011914909499570) (lf 11879653513) (lf 11879653513)) (node (lf 1414163272302936090) (lf 3187075) (lf 1414163272302936090) (lf 1414163272302936090))) (node (node (lf 936845489248256136) (lf 123709085556881) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 121508719730837) (lf 123709890977997) (lf 121508719730837) (lf 121508719730837)) (node (lf 11879669927) (lf 208914994790492) (lf 11879669927) (lf 11879669927)) (node (lf 103916399665309) (lf 105563317338136) (lf 103916399665309) (lf 103916399665309)))) (node (node (node (lf 84122371432583) (lf 14430052551) (lf 1753174) (lf 84122371432583)) (node (lf 47830836387863) (lf 1540278906820018198) (lf 47830836387863) (lf 47830836387863)) (node (lf 53328528793629) (lf 15637995687) (lf 53328528793629) (lf 53328528793629)) (node (lf 12953460905) (lf 3375425) (lf 12953460905) (lf 12953460905))) (node (node (lf 112711552868493) (lf 14698504331) (lf 112711552868493) (lf 112711552868493)) (node (lf 101715094446217) (lf 136904298930389) (lf 101715094446217) (lf 101715094446217)) (node (lf 53330676293649) (lf 811083) (lf 53330676293649) (lf 53330676293649)) (node (lf 66524816023605) (lf 3440993) (lf 66524816023605) (lf 66524816023605))) (node (node (lf 10671480967) (lf 13960298638) (lf 10671480967) (lf 10671480967)) (node (lf 102814874558611) (lf 14832853195) (lf 102814874558611) (lf 102814874558611)) (node (lf 11611234443) (lf 136905641320661) (lf 11611234443) (lf 11611234443)) (node (lf 846779546229620890) (lf 3441021) (lf 846779546229620890) (lf 846779546229620890))) (node (node (lf 3422773267) (lf 1728595) (lf 3422773267) (lf 3422773267)) (node (lf 990895282651873420) (lf 123709890863261) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 11812552870) (lf 3162371) (lf 11812552870) (lf 11812552870)) (node (lf 864795044787683500) (lf 1277980) (lf 864795044787683500) (lf 864795044787683500)))) (node (node (node (lf 900812294115631238) (lf 14430036103) (lf 2031736) (lf 900812294115631238)) (node (lf 118207768879251) (lf 118761685926086) (lf 118207768879251) (lf 118207768879251)) (node (lf 35736342749201) (lf 127558517047462) (lf 35736342749201) (lf 35736342749201)) (node (lf 1378164161628233746) (lf 3522881) (lf 1378164161628233746) (lf 1378164161628233746))) (node (node (lf 918828892453732493) (lf 15906480331) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 7969822186296669536392) (lf 123709622395033) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1482925) (lf 15638077617) (lf 1482925) (lf 1482925)) (node (lf 136902151184565) (lf 3309929) (lf 136902151184565) (lf 136902151184565))) (node (node (lf 97316511015053) (lf 15101206733) (lf 97316511015053) (lf 97316511015053)) (node (lf 120407194820755) (lf 990912328639266970) (lf 120407194820755) (lf 120407194820755)) (node (lf 11879686315) (lf 1693419987324829752) (lf 11879686315) (lf 11879686315)) (node (lf 35738222026781) (lf 85771570872336) (lf 35738222026781) (lf 35738222026781))) (node (node (lf 14161207443) (lf 981902380739747986) (lf 14161207443) (lf 14161207443)) (node (lf 1288047087694594070) (lf 1843297) (lf 1288047087694594070) (lf 1288047087694594070)) (node (lf 1450033) (lf 3547567) (lf 1450033) (lf 1450033)) (node (lf 1441187618644951072) (lf 119857237147676) (lf 1441187618644951072) (lf 1441187618644951072))))) (node (node (node (node (lf 9799024774) (lf 106115490054320) (lf 117658348077086) (lf 9799024774)) (node (lf 99516071190675) (lf 14832836821) (lf 99516071190675) (lf 99516071190675)) (node (lf 10671571094) (lf 123709823844560) (lf 10671571094) (lf 10671571094)) (node (lf 1450153) (lf 3178789) (lf 1450153) (lf 1450153))) (node (node (lf 11476885643) (lf 14564335817) (lf 123158187999296) (lf 11476885643)) (node (lf 118208171532423) (lf 53332287348761) (lf 118208171532423) (lf 118208171532423)) (node (lf 53328528777241) (lf 2040041) (lf 53328528777241) (lf 53328528777241)) (node (lf 7852204085) (lf 3539287) (lf 7852204085) (lf 7852204085))) (node (node (lf 87420906365063) (lf 15906611405) (lf 87420906365063) (lf 87420906365063)) (node (lf 50029859676187) (lf 9150593986187843141784) (lf 50029859676187) (lf 50029859676187)) (node (lf 7046897705) (lf 1990771) (lf 7046897705) (lf 7046897705)) (node (lf 1531963) (lf 3408249) (lf 1531963) (lf 1531963))) (node (node (lf 792713258540826760) (lf 1843409) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 86322065875085) (lf 6510321741) (lf 86322065875085) (lf 86322065875085)) (node (lf 15906349229) (lf 1990843) (lf 15906349229) (lf 15906349229)) (node (lf 4362575901) (lf 85772107743256) (lf 4362575901) (lf 4362575901)))) (node (node (node (lf 13355835527) (lf 1745101) (lf 136350046027806) (lf 13355835527)) (node (lf 117110136348821) (lf 1540279456911474758) (lf 117110136348821) (lf 117110136348821)) (node (lf 18144022470681) (lf 123709823844560) (lf 18144022470681) (lf 18144022470681)) (node (lf 106114751766673) (lf 3359035) (lf 106114751766673) (lf 106114751766673))) (node (node (lf 86321394720907) (lf 6107521035) (lf 86321394720907) (lf 86321394720907)) (node (lf 84122774184073) (lf 123709622509769) (lf 84122774184073) (lf 84122774184073)) (node (lf 35736342700049) (lf 893003) (lf 35736342700049) (lf 35736342700049)) (node (lf 12685058197) (lf 3318163) (lf 12685058197) (lf 12685058197))) (node (node (lf 10671480971) (lf 14027382927) (lf 10671480971) (lf 10671480971)) (node (lf 87421711769747) (lf 1558296054712647706) (lf 87421711769747) (lf 87421711769747)) (node (lf 15637881001) (lf 2007157) (lf 15637881001) (lf 15637881001)) (node (lf 1414162721943142426) (lf 3375485) (lf 1414162721943142426) (lf 1414162721943142426))) (node (node (lf 936845489248239752) (lf 15101206729) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 846763051944411276) (lf 121510733455517) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 11879669903) (lf 208914994790460) (lf 11879669903) (lf 11879669903)) (node (lf 103916399599773) (lf 123155503644696) (lf 103916399599773) (lf 103916399599773)))) (node (node (node (lf 92919001391241) (lf 1761479) (lf 1785946) (lf 92919001391241)) (node (lf 47830836371475) (lf 119311441748119) (lf 47830836371475) (lf 47830836371475)) (node (lf 18144022437905) (lf 15235342503) (lf 18144022437905) (lf 18144022437905)) (node (lf 12953460881) (lf 3408193) (lf 12953460881) (lf 12953460881))) (node (node (lf 112711552966797) (lf 119860459298954) (lf 112711552966797) (lf 112711552966797)) (node (lf 828746454143238280) (lf 123709622493337) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 160532187676712) (lf 614443) (lf 160532187676712) (lf 160532187676712)) (node (lf 66524816023593) (lf 3490145) (lf 66524816023593) (lf 66524816023593))) (node (node (lf 1171591) (lf 13960265870) (lf 1171591) (lf 1171591)) (node (lf 120407060603027) (lf 14698569931) (lf 120407060603027) (lf 120407060603027)) (node (lf 12550758539) (lf 134706416484532) (lf 12550758539) (lf 12550758539)) (node (lf 1548349) (lf 3539325) (lf 1548349) (lf 1548349))) (node (node (lf 10134659219) (lf 63228026216531) (lf 10134659219) (lf 10134659219)) (node (lf 8117414155484147122316) (lf 1008927827197329564) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 11812552846) (lf 3187075) (lf 11812552846) (lf 11812552846)) (node (lf 1581121) (lf 102265050841116) (lf 1581121) (lf 1581121)))) (node (node (node (lf 9597722763) (lf 7047028807) (lf 119859250413626) (lf 9597722763)) (node (lf 87421443301511) (lf 118761685827734) (lf 87421443301511) (lf 87421443301511)) (node (lf 53328528793617) (lf 15570878630) (lf 53328528793617) (lf 53328528793617)) (node (lf 133602810945683) (lf 3293509) (lf 133602810945683) (lf 133602810945683))) (node (node (lf 1171471) (lf 13758980237) (lf 1171471) (lf 1171471)) (node (lf 972878684850667656) (lf 136904298930329) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 12081004712) (lf 15839592656) (lf 12081004712) (lf 12081004712)) (node (lf 106115288604825) (lf 3285391) (lf 106115288604825) (lf 106115288604825))) (node (node (lf 97316511015049) (lf 1712333) (lf 97316511015049) (lf 97316511015049)) (node (lf 102815008776331) (lf 6510321755) (lf 102815008776331) (lf 102815008776331)) (node (lf 12684992683) (lf 136905574121688) (lf 12684992683) (lf 12684992683)) (node (lf 4362575931) (lf 86871082516496) (lf 4362575931) (lf 4362575931))) (node (node (lf 12013756563) (lf 1089990970954113170) (lf 12013756563) (lf 12013756563)) (node (lf 1288047087694594062) (lf 1585320401323098192) (lf 1288047087694594062) (lf 1288047087694594062)) (node (lf 35737416605713) (lf 3359007) (lf 35737416605713) (lf 35737416605713)) (node (lf 106115490054320) (lf 123155772080156) (lf 106115490054320) (lf 106115490054320))))))
set_option maxRecDepth 65536 in
private def p2457734 : Prog := (q (q (q (q (q (q (q (q (q (w 0x952217c2270421 0xdfa218c2590442 0x10ce1ca837f87b2 0x10d6026826104a9) (w 0xf221cec37d0739 0xe661cc84378796 0xed2159c2b30421 0x1a1e4c3c90796)) (q (w 0xdfc1d844398016 0xe3e1ec838e8877 0x10ba21ec00b04ad 0x110612b843f8472) (w 0xe12221c2330421 0x33407f438586fa 0x11062208258888b 0x111e090811d07c9))) (q (q (w 0x6741c383cd0715 0x7841b7438b826e 0x90c1a041e186a6 0xe3c1ca4353868a) (w 0x10fe140843e879b 0xc32224c1bb027d 0x55c003444b857a 0xf441e983b2889b)) (q (w 0x114602c8108889f 0xe6c1dbc3b9076d 0xc32229c3030773 0xf4c1cb426f84de) (w 0x115e0fd845587a2 0x116606a80d9000d 0xec41d4c3d90751 0xe041e9839088b7)))) (q (q (q (w 0x11761d483ce8723 0x117e06780d1000d 0x94a230c2630421 0xbb42304463842e) (w 0x11260df844888c3 0x842159c2ad0565 0xaf415b825d84ba 0xd6a232c3090616)) (q (w 0xf2c1d244678732 0xa4c1e5c383074b 0xe861ec83a088d3 0x106420a82a50839) (w 0x11b61d083b088d7 0x4221e8c3d307a1 0x37e06f846f80a2 0x41a238c1eb0891))) (q (q (w 0xee40fd41078136 0x13e027810c88e7 0x7fa23ac0590219 0xf4c1d544778316) (w 0x102223dc3a308f3 0x80a23ec40d04ee 0x3b4048447f8322 0x402048c1af051a)) (q (w 0x1dc04840ed88d2 0xda41b3847c80ef 0x14c0ab81768123 0x89c1158344835f) (w 0xffc171842888fb 0x4e409e81c48903 0x121611c82368907 0xcea1e0c3d90781))))) (q (q (q (q (w 0x90e1a283410486 0x4f40e143d9829e 0x29400344878272 0xd4420740a5814e) (w 0xf0e1e983c2814f 0x7ea207c17d0685 0xdd40004489872a 0x14054437586ee)) (q (w 0x4c12b43778006 0x5760ae81588917 0x732246c17b02f2 0x99410843cd879a) (w 0xdf61be8392891f 0x42a1c7c38f079d 0x58c0bb439380aa 0x5240bb43cf82be))) (q (q (w 0x27c04d80068923 0x125619c833e8927 0xc1a230c2eb08c1 0x85c12c449784ce) (w 0x126e17682108933 0x95224ec2870421 0x854129449f80b2 0xaac15782108943)) (q (w 0xaee15d8210855f 0x126a207c339081d 0x98c12e44a385d6 0x98e02c825884bb) (w 0x80a252c26704a5 0x712253c2050352 0x12a610182010296 0xc22255c0430211)))) (q (q (q (w 0x42a256c30d0482 0x842257c10900f2 0x89c18444b184e2 0x6c10842278616) (w 0x11ce23983008037 0xbde17b820f05f1 0x36010800d000d 0xe0217cc09501f9)) (q (w 0xe4407f43d387a6 0x72e0ef811d0396 0x7e21c8c26d0615 0x91c19d446788ce) (w 0x12d619383448967 0x12de149846d0609 0xeaa25cc0cd01f9 0xadc10843ab87a6))) (q (q (w 0xc8c1a243d3857a 0x7f41ae84bb82fa 0xad415d44bd8372 0xcfc0b284b28577) (w 0x31407e44bf868a 0x25415384688983 0x4441f342f985f2 0x85c15043db87b6)) (q (w 0x1246248817a8987 0xc02262c1210825 0x42222dc2cf08b6 0x11a407e40d381a6) (w 0x115622a837288d3 0x3e12a800f04a5 0xd7a263c21b0641 0x334168435f864e)))))) (q (q (q (q (q (w 0xa4c23682fe8993 0x8261cf820888db 0x1a1cfc3c906b1 0x85c14e407b80f6) (w 0x132e193833e8793 0x21bdc37b0001 0xe1c09b400186f2 0x4de1c4813686f3)) (q (w 0xdea000c3bf0001 0xebc104437b875e 0xbe608d82f88413 0x6560c88195027d) (w 0x94c1c3c025046d 0x59419d438984ae 0xebe19f834502cb 0x3241b9845d05a1))) (q (q (w 0xd7a1dfc1e305c6 0x7cc101435586aa 0x133e15484bc899b 0x9f222ac45503f5) (w 0xbd41c844d180fa 0x7f41cc835c8723 0xd0c19f817d0646 0x5460a8838a89a7)) (q (w 0x115225fc327097d 0xcfc1a2833902fa 0xad41aa4455864e 0xd560eb8202856b) (w 0x4fa26ac45d059d 0xdc20dec1bd0382 0x13560f180c909aa 0xb341a4833306d9)))) (q (q (q (w 0x115c1b8433387a2 0xd261a882e303ce 0x115e0238043000d 0x135226bc0470215) (w 0x7c409f44d585c6 0x136e0c9816309b3 0x13760c881eb0405 0xb3a26fc1a9027d)) (q (w 0x11ca270c0c705c6 0x51c19244e3825a 0xc961948318828f 0xd641b683230929) (w 0x13960cb8202892b 0x8861128221067d 0x51e1ac814706b5 0xc02112c07d000d))) (q (q (w 0x138a1adc371089e 0x27400341dd83ba 0x974185409d8146 0xa4e04a82928147) (w 0x80405f80770181 0x82c19483ae80ef 0xf4421b84948653 0xbc41778210892b)) (q (w 0xbc60cb820485df 0xdc40d9834f06c1 0xecc1ce83d103f2 0x115412d83030776) (w 0xae41084303864e 0x90421742c18582 0x77c0fc4241850e 0x10be0ef81fa86c3))))) (q (q (q (q (w 0x46e08d8095096d 0x136222ac1df0605 0x85c18c44d983e6 0x86421e829e89c7) (w 0xecc24a83b48433 0x8c12a443d8602 0x139e1a88370892b 0x12720d2c1a50715)) (q (w 0x97c247438b8476 0x99613284a0891f 0x85c231838704ad 0x82c10782c2870f) (w 0xa60148108893b 0x7840ce44a184b2 0xcdc197838d039e 0x26402082d10002))) (q (q (w 0x7220cec445019a 0x73e0ef83730662 0x66a0f0c22d04b1 0x1f41e4419b871a) (w 0x130a1c6c217053e 0xc12040c08100f2 0x6b409f439f873e 0xa4613b829089d3)) (q (w 0x1a275c277051d 0xd4423344ed846a 0xb3423d829488cf 0x7a60f4813e89df) (w 0x13c60c9818f027d 0x13ce174812b06b5 0x89227ac0c9059d 0xba423940118022)))) (q (q (q (w 0x6e420e422583ce 0xb7c229842e8373 0x7bc0f6813e88a7 0x7e40d3837083df) (w 0xf3421741a783ca 0xbcc10841e583be 0x79c1fa43cd85ea 0x5c423e44f785ea)) (q (w 0x8ac106831f0882 0x5c418f422b8446 0x13ca18fc257068a 0x59c07b83f503c6) (w 0xcec208835102d2 0xa1c145836905b6 0xd0c11e82110712 0x8ac151832102e2))) (q (q (w 0x95c02683e104a6 0x106c18f8327083a 0x6820b4c4190622 0x2ac19d8083027a) (w 0xa2c140836905b6 0x8441c483d3055e 0xc840b88343047a 0x164115831102d2)) (q (w 0x94c0128057000e 0xd941c4408384ae 0x5440f240ab841e 0xd0c0be84d3036e) (w 0x104406681cb023a 0x4fc20981a306ce 0x105c1a181850316 0x2ac1088231047a))))))) (q (q (q (q (q (q (w 0xcac20e8083068e 0xf84038831f064e 0x15c0268403000e 0x95c012803f00b2) (w 0x1c611582a304a6 0x20e1a882df0879 0x1062055c2e108b5 0x5da0a8c3eb07a6)) (q (w 0xd441ac4169831a 0xc641918327083a 0x7820d0c41b0622 0x104422284c9007e) (w 0x5da0d1c1a106ce 0xb7c0d141cb830a 0xec41d483b5086e 0x96c18283bb070a))) (q (q (w 0x106413583e1023e 0x68e151807104ce 0x1641318029046d 0x97c16581a30806) (w 0x29415041a380e2 0x37404d810c83cb 0x1c04f810a8137 0xd9418842a18136)) (q (w 0xa8416383270632 0x164131823503ca 0x97c108828104ce 0x68c20b822b00e2) (w 0x10dc1b281a083cb 0x100c08f8305076a 0xa8c13583e103ca 0x105c12d82670832)))) (q (q (q (w 0x962038c0710346 0x77420941a180a6 0x10440be818b05d2 0x36c072817707ea) (w 0x84414082dd004e 0xa8c133825f0832 0x14c12a82410456 0x68e140827c81cb)) (q (w 0x106c1b384530821 0xc141d883a109d6 0x5f40c58413026a 0x77612d821302ee) (w 0x6741f582b90839 0x100c039811b023e 0xea41e8810d051e 0x24c1c2837d0742))) (q (q (w 0x11b41dd83b10766 0xdac16f834705fe 0x105c03882130546 0x55c01380738822) (w 0xa8c10b841503ba 0x96c20b805300e2 0x9ac1f082670832 0x954115825f0422)) (q (w 0xeba072c0e500a6 0x8cc015817b062a 0x1c402980e5049a 0x43616f82fe81cb) (w 0xf4c20a829307d5 0x1c410982a3055e 0xdcc20781fa8237 0x676133830a823f))))) (q (q (q (q (w 0x12320f2c2870935 0x672149c3af062a 0xa4a0f2c22b03ca 0x1c4126825101ca) (w 0xc6a126c3690462 0xc9c12a835302e2 0x8ac10882c304be 0xd9418881e5042e)) (q (w 0x139a128c071049a 0xb041d9841d07a2 0xba40f183eb0602 0x100c1fa82f9022a) (w 0xb7406180dd01ae 0x1044128820f0502 0x9341b283690836 0x85c20a82130546))) (q (q (w 0x394038821b000e 0xb0a06bc1e50832 0x35c1438241097e 0x1c410b822b03ca) (w 0xdfc27b848881af 0x31c08880ff0826 0xfc1f0817d0316 0x95421a834307ea)) (q (w 0x100c26582c305ea 0x844123823b093e 0x85c11582870482 0x79606b841700e2) (w 0x85c10780a30939 0x133a126c1e500e2 0xe841f5839d078a 0x105408d83d3074e)))) (q (q (q (w 0x127c2018071042e 0x46e06b80e5046e 0xc041d983d1023d 0x35c20b82a305be) (w 0x94616f8300823f 0x106408f839b076e 0x35c20b82a30236 0x5d40b0833a823f)) (q (w 0x62c1a28343062a 0x6640e784108527 0x13ac20d834d06ce 0xecc1be83a107a2) (w 0xb7c18083bb0762 0x84c15183450626 0x105c0388217082a 0x594140828901ae))) (q (q (w 0xa4c209822b0422 0x67c20d416580e2 0x6cc09f81b10106 0xd0c269832b030a) (w 0x10640eb8165067e 0x1c151811b023e 0xa2c06b84170436 0x104c11582110512)) (q (w 0x20e03880e50526 0x20c08c812102a1 0x127c20182930826 0x394038824d046e) (w 0xd32041c41d01ae 0x57403f8179062e 0x106c1b381dd00e6 0x4341d883a109d6)))))) (q (q (q (q (q (w 0x85c20a82130546 0x105c072821b000e 0x1c4127825b01ae 0x9ac1f082670832) (w 0x97c10882810512 0x35407b40738456 0x79c043841107ea 0xc0c162845503ae)) (q (w 0x85c11582fd05be 0x35c20b80e5000e 0x86c0c3813f03ca 0x92c107818500e2) (w 0x8f424f8403023a 0x6341f084cb075e 0xc9c1a2818b0826 0x3b203fc0730106))) (q (q (w 0x9541f5803f012a 0x47403f8419057e 0xebc11e849f0806 0x62c0c6841307c2) (w 0x20c19384cb068a 0xa8c10b841500e6 0x1342038c0710426 0x11ec14740738502)) (q (w 0x6fc102407f85a6 0x802043c1930107 0x133206bc1f10376 0x35407940e5831e) (w 0x5040ba40ed8112 0x4360f581e881e7 0x1a08dc0c701fd 0x4414f40218042)))) (q (q (q (w 0x2c0104011853a 0x47e24282568043 0x10fc14f415184c6 0x144250415d84ae) (w 0x63e10b832082cb 0x130a0ccc0e10211 0x57610b849902ba 0x9720cfc3270635)) (q (w 0xc240d8c30d05e6 0x75e1c5830a839f 0x77620984470805 0x41a0f2c2e90601) (w 0x340ba40dd81ba 0x7a60c2800d82ee 0x106a0f5c20d05f5 0xba41fe421b86ce))) (q (q (w 0x12b417d422b85be 0x92401c424d8612 0x7ae10581ea8073 0x89a115c22b0901) (w 0x704102422783d6 0xd9c188831a8383 0x98e13684b08493 0xca2136c161027d)) (q (w 0xd02144c20d04ba 0x13412a428b864e 0x9dc277429384d2 0xa9415483ee853b) (w 0xfc4153842c8543 0x8c0ba42a18542 0xf4c13742a782f2 0xcb4121426f8416))))) (q (q (q (q (w 0x1ce14b80728553 0x135a076c1ed01d9 0x4b411242af813e 0xaa609c82a8844b) (w 0x106a0a8c05902a1 0xafe20b82b986ca 0x4fa0ffc48303fd 0x5840ac42c3894e)) (q (w 0xc820bac175054e 0x8b403f42c5849e 0x3203fc2550426 0x11741b842c7804e) (w 0xa141ab42db89c2 0xbee1a8841c85f3 0x1da17fc3070815 0x5361028309029a))) (q (q (w 0xfda181c38d000d 0x25420a40c7818e 0x7204ac40307d6 0xb6a114c22900c2) (w 0x5a20f3c1e705c6 0xb9410441698092 0x50c263420985ce 0xb9601780ee85b7)) (q (w 0x12aa173c05302ed 0x8d412a431381a2 0x5841214317808a 0x9a4186431f8516) (w 0xc2417982628653 0xe441e9832d861a 0xd4e0be81fa869b 0x13d21abc3d30611)))) (q (q (q (w 0xadc13142e185c2 0xc3215bc3090616 0xbd415d43658576 0xc2a1b8c30b061a) (w 0x99c1a2427384e6 0x72403a81a4871b 0xaec1844075839a 0x7260c081fc834b)) (q (w 0x58e0b381630515 0xfaa02bc05702f5 0x84c275417b8372 0xaee19383628373) (w 0xf721b1c03301e1 0x2e21cdc12d026a 0x302143c287051a 0x59c121428d811a))) (q (q (w 0x4541fc43af8682 0xfbe0b38340876f 0x32e065822f05a5 0x8be10184710409) (w 0x12e20e0c1930381 0xb22148c2910796 0x36c16e43cb841e 0xa7e10b829e85bb)) (q (w 0xe221f8c32b0485 0x118c1a18389847a 0x12e41fe43f7842e 0x344237440f8982) (w 0x10e0218198886b 0x6460c883ef0405 0x8a20ccc1f308fd 0x6fc0a640098012)))))))) (q (q (q (q (q (q (q (w 0x8603c8020829b 0xcca055c0c90155 0xf720f9c4790786 0xf6c1f44117822e) (w 0x8a408781168453 0x6000819a822f 0x8a41f9812307bd 0xedc2024117822e)) (q (w 0x4b409083f28337 0x97c01e419b8336 0x8a60158494807b 0xd6a0dbc1b70391) (w 0x123c12941c986a2 0xfe409583e28667 0x9ac18b435b8736 0xe6e0128256862f))) (q (q (w 0xaa21c9c09f0725 0x5d41a141498292 0x47408983dc82eb 0x100c2628418823b) (w 0x53e0a7813e8553 0xfe41f6810f0809 0x46608c83e6876f 0x48620181210831)) (q (w 0xf0e26c84e507c1 0x4621edc2710619 0x66c20c41138226 0x66e0da83788233) (w 0x44c1fa812507d1 0x46c1fa4113876e 0x49609c83f08237 0x6d610e81430641)))) (q (q (q (w 0x4741f9812907bd 0x3f425c80c6823b 0xaec0d682f8818f 0x52412440fd86be) (w 0x31407f4149864e 0xdfc1d88304818b 0x3c412080c0835b 0xbe603280f8843b)) (q (w 0x124a190c2bd07b5 0x1416343138626 0xbc06880f0858f 0x47e08f825886f3) (w 0xb612a803d0059 0x104a01ec3ab05a5 0xc1c20c42d382f6 0x33401e8444860f))) (q (q (w 0xeae13b82ce807b 0x31e20780c7083d 0x41a17ac2f506c5 0xf3423240cf819e) (w 0x50c02b410784de 0xd14127831c80af 0x5c412b414382f2 0xdcc19782d082e3)) (q (w 0xe541e284bc84df 0xd8e1a884d4863b 0x7e40bf81810335 0x88c1c5417f83f6) (w 0x75a0c0c25504ae 0x66e1948269057a 0x4da079c18701e5 0x7c01d413783b2))))) (q (q (q (q (w 0x69200fc06d00de 0x12ba01dc3cd0722 0x8e412b41a580b2 0xa9418041d984b2) (w 0xabc02180068447 0x4441f1404381ba 0x37608e83f9080a 0x12e134804b04a9)) (q (w 0xffa08ec3270485 0xf3c10142398192 0x58c08e41838306 0x58e1028412823b) (w 0xca20d6c1ad01fd 0x89c134804b03ae 0x109c09483e48097 0x9920ebc35b07fe))) (q (q (w 0x85610a848f0736 0xee1b882710075 0x7320cdc19b0525 0x2e20e6c373071e) (w 0x7a05fc0bf0356 0xc0a00dc1930036 0x8642318257004a 0x9619084a2803f)) (q (w 0x34e0eb80d303b9 0x11e023809f0209 0x64e1b084330971 0x3d20d5c00b0915) (w 0xde01b816b048e 0x46207ac1a5000d 0x44e06e81130336 0x5c208cc3b906c1)))) (q (q (q (w 0x85c271818f067a 0x5c626e824282d7 0x24420680a703e5 0x5cc08f409186ce) (w 0x53a0cdc18f042e 0x5c410284a709ba 0x5c615281e4829f 0x50a075c0eb0181)) (q (w 0x50e1958141030e 0x90a0a7c18b029d 0x60418641a582da 0x964015811e83af) (w 0x776193831e8057 0xd140bc831504ad 0xc9c127831883cb 0xe741a941f3896a))) (q (q (w 0xb4419c83ad0686 0x77c17183bf0192 0xebc0ff82428193 0x83410a41ff8316) (w 0x7e10b801e841b 0x95210ac34706d5 0xe4076421984ce 0x3540f6808901de)) (q (w 0x8bc08b4039827a 0x9ba01cc03901ba 0x79a06ac47907a2 0xbbc16e40dd84ee) (w 0xd1c18840ed846a 0x79e13d841a822f 0x106a0f6c34704fd 0xd1c07e4227856a)))))) (q (q (q (q (q (w 0x9601282b681fb 0x4760c5811d08ed 0x13a09cc13907b1 0xa94215404f81a2) (w 0x22407b40d18852 0x67c0b681dc8113 0x67e0d2831a81ef 0x13ac15182a5060d)) (q (w 0xd44171836c834b 0xf441d281a507f6 0x46e08d83810706 0xd640b882a305fd) (w 0xb8c04883c70766 0x46c05383f3080e 0x22401c84170436 0x3dc092841d04da))) (q (q (w 0x90c08b83230336 0xda410d81d100b2 0x1340b7800703a6 0x3c0ac8213007e) (w 0x92c114833304aa 0xcec107825f047a 0x3e0b083390966 0xe621682e10801)) (q (w 0xf2a048c1030301 0x10c1f040a78416 0x49c095840307d6 0x13641014043822a) (w 0x40e09984130382 0x124a072c0e50891 0x46e0828069005e 0x28a092c2af08bd)))) (q (q (q (w 0x1240354171841e 0x6ec22484f1006a 0xf8408a840305e2 0x106409383eb0256) (w 0xf8413083f502e2 0xfd40b884190256 0x11240af8168806b 0x1ae0cb82050406)) (q (w 0x10620b3c1670685 0x1ac1f5812704e6 0xd5c20c406b87ea 0xf84091812b07d6) (w 0xd601a83f500d6 0xfac20c82b707c1 0x100c08781150222 0xbda01ac3f5006a))) (q (q (w 0xfd401a84190086 0x10c012804a8087 0xd4176804a804b 0x9a41b2406b8086) (w 0x6a087c06b0086 0x12c25182eb04e2 0x129c0878483038a 0x940218035040a)) (q (w 0x5da00dc18900d6 0x7403b81bb032a 0x9c04f8241029a 0x42c24980e103d6) (w 0x6c1f0812307d6 0xfd401a80430212 0x94048830c804b 0xd4021810b0212))))) (q (q (q (q (w 0x10c038830c804b 0xa1c02884928097 0x53400482cb049a 0xfac0258241004a) (w 0x10c00d83e10246 0x105a004c3f5006a 0x12c021800908c2 0x9a41f04009806a)) (q (w 0xfd4021830d0222 0x2603880090806 0x4a41f080710651 0x24209812d0832) (w 0x3ac187400987ea 0x35c278401b87a6 0x2dc24981210826 0x46c15440258012))) (q (q (w 0x9404580e709e2 0x1b4019802f0036 0x482012c00900d2 0x81c0038413008e) (w 0xbc07480e7010a 0x4840b140358012 0xbc01a80b70926 0x98a021c0650012)) (q (w 0x91402183d3051a 0xde424940438012 0xbe426d84130242 0x2406080b70482) (w 0x48409281088097 0x12c04584f10826 0x940218067069a 0x21c26c40258012)))) (q (q (q (w 0x484209804b840e 0x94031808508ae 0x2da031c009069a 0x10c031821d0042) (w 0xf4a021c0250012 0x136c077406385ea 0x12a032c00900de 0x484209806500ba)) (q (w 0x124c003807900c6 0x2c06080430012 0x940228025016e 0x1761a681208097) (w 0x18e00484f10826 0x1bc019801b0069 0x6e02580430012 0x6c004808b00c5))) (q (q (w 0x94025808508ae 0x52c26f401b8012 0x39c0238006804b 0x1c424980b9010a) (w 0x104c02e8009005e 0x6c00480310892 0x36421c8066805f 0x6a409f81f50296)) (q (w 0x121c07880f900f2 0xc6004803b05e6 0x7dc01883130241 0x6c058802f0012) (w 0x19c01080ee8063 0x6ec0df84f109b2 0x1ba010c0b10012 0x98c0778487004a))))))) (q (q (q (q (q (q (w 0x1c09080790076 0xc405880090926 0x6c01780210826 0x124a012c00b008a) (w 0x1a41318121086a 0x842098031004a 0x86017801b0012 0x1a4131810b0241)) (q (w 0x8405c808d005e 0x1ba012c00900e2 0xec13181c30296 0x7dc01284570242) (w 0x23405f802f0036 0x1c401080b9010a 0x39400d40218012 0x6e00480210826))) (q (q (w 0x8440038023006d 0x24077808d010a 0x124090402182ce 0x22c07781f10826) (w 0x860048021027e 0x104c26c80e5040d 0x24010845f0242 0x18400b80150032)) (q (w 0xd3400d805b00be 0xd3400440198012 0x48422f81088043 0x5400484d90826) (w 0x8400c801b002e 0x2bc1728492802f 0x54004845f020a 0x5600b80190036)))) (q (q (q (w 0x48420980b30401 0x6c00b8021002a 0x1c407280ba8033 0x8400a81210826) (w 0x81a00cc0090032 0x2404580b509e2 0x5409084130032 0x5600d8021002e)) (q (w 0x104c09a81070831 0x5600a83e10012 0x66409f81950105 0x54004801781ae) (w 0x117c2378006802b 0x2200cc0cf0726 0x81200dc071039e 0x40c25484d90272))) (q (q (w 0x2409883e109e2 0x6c20c81330826 0xcb2010c01507d6 0x4cc1f0841900e2) (w 0x541f58009025e 0x106409883c28047 0x2401184130036 0x8409d801507d6)) (q (w 0x67403881b08013 0xe5c1e8836e802b 0x8611083248037 0xb9a011c0390855) (w 0x8e4214402582aa 0xbec1de8146805f 0xc621b841d0412 0x61415d84e906bd))))) (q (q (q (q (w 0x45c16d4033830e 0xeaa01ac0df01ea 0x14421c403785c6 0x83422183328073) (w 0x4c16b82588077 0x10e03e80ad0016 0x4c001823704b1 0x9f410780ad0016)) (q (w 0xcca021c07d0086 0x11602182790536 0x1f424781ab000d 0x10c022823504f2) (w 0x14c01582e6808b 0xa6c008811702d6 0x63c0228043052e 0xea008c043022e))) (q (q (w 0x10c14d801103ce 0x1c005811e8023 0x44022829b00fa 0xa0c184400b8086) (w 0x68a008c25d0502 0x112c186830b0946 0xc3201dc07d0152 0xea021c011052e)) (q (w 0x4600880430356 0x4c0ec82d7046d 0x1f4054837700aa 0x8c413e403b8016) (w 0x8c2114043841e 0xa6c0b280a48047 0xa201dc03b0016 0x284021823700a2)))) (q (q (q (w 0x13b403e800b0076 0x2c03e803b013e 0xee228800a8053 0x84c14d82950829) (w 0x962021c2750126 0xb6401d40398072 0xbc11582ce8077 0x12da017c4290842)) (q (w 0x86c011802f054a 0x1c12d835f086a 0x2c13a8093093e 0x84c03980290022) (w 0x9f414281ed082a 0x4c14d807d0076 0x4602183a308f2 0xa4008807d0071))) (q (q (w 0x1102005c0090016 0xaca008c299055a 0x7c2318343047a 0xf24005829e8027) (w 0x8e0c38178803f 0x85c00f82ab0881 0x8e0a080228053 0xbe07f843303f9)) (q (w 0x72201cc2a50609 0x1d201dc2e903c6 0xdf40fd81f9028a 0x8d424c4043873a) (w 0x11a4205404580a6 0x2fc1504047896e 0x1c405f40498546 0x4fc0248469012a)))))) (q (q (q (q (q (w 0x100c18b81e9003a 0x8d40d082130862 0x12440018005015a 0x11420a802700a6) (w 0x36c07081130186 0xb0404a8046800b 0x84c00280330546 0xb1c12f825b0342)) (q (w 0x30c07080db0226 0x14c12a8045082a 0x14c11a8219046a 0x90a002c2c70316) (w 0xa9c0128027862a 0x11e11a81a10316 0x104a013c027054d 0xa3a024c39d03fa))) (q (q (w 0x12e20a83a708d6 0x1240d980bd05a5 0x2c14080fd0096 0xb4076808f04ea) (w 0x9c0be833d033e 0x45c0d08213027e 0x7412a848f0572 0xc21880450046)) (q (w 0xc5c023821901a6 0xe0298235000a 0xe00181850049 0x7a005c15b0085) (w 0x7fa008c15d0022 0x5dc015831503ba 0x10a2012c18b02f2 0x9e1fe8425044a)))) (q (q (q (w 0x942016c1df08cd 0x10dc1ae40438232 0xe8412d831c808b 0x10ec1804047896e) (w 0x12e1c281008093 0x1461b1801507e9 0x14e111844f06e5 0x94a02ac071003d)) (q (w 0x8b412d83a50372 0x111401e81ad0706 0x95a02dc277019a 0x76c09b405d80fe) (w 0xdd41bd817f036e 0xf841dd8041073a 0x17412d826b0072 0x25c04c805b007e))) (q (q (w 0x33423582910832 0x104c13b805104ee 0x104420e8055082a 0x9d404e84c28083) (w 0x8cc116803f007a 0xe1c2318257014e 0x64a01ec217003e 0x79c16984c30126)) (q (w 0xf412f848f0566 0x5f4017403d803e 0xac41fb803f05a6 0x7c01e82670052) (w 0x1042088413019a 0x94406a83b28053 0x334235841905be 0xf620981df005f))))) (q (q (q (q (w 0x32419783370399 0x77c00a83f505c6 0x104401e8413019a 0x99c01e40418052) (w 0xa601484110082 0xc8c217839906b1 0xd441a1833f02fa 0x10bc25d8358807b)) (q (w 0xf5c1ea839d086e 0x77c01e833906de 0xa420b403d86a2 0x7c20a40298012) (w 0x722020c2a3054a 0x87c0184051854a 0xe425b839f076a 0xa941a8803d04b6))) (q (q (w 0xc404980ba8063 0x1c40018007010a 0xec1fa81df00a2 0x5ec20c82db054a) (w 0x104402a84150366 0xc608b841d0052 0xc420c82a50059 0x10742088055082a)) (q (w 0xa2018c4130012 0x2a018c0310572 0x14c23983bb0662 0x672005c1df0446) (w 0xa401dc2890946 0x6c0fc40298062 0x6cc1a7828b0672 0xaec1af803303be)))) (q (q (q (w 0xfc025401b80e2 0x5c1fa40318776 0x3ec08080c5012a 0xc8c17d8358807b) (w 0xec4182825b068a 0xf41c1837f086e 0xbf4235841d0316 0x6cc02283b4807b)) (q (w 0xd0423b80390646 0x5640b0815f04b6 0xfc0c5817703ca 0xc20e846b007a) (w 0x106201cc2fd082a 0x104415c80390076 0x8ac024403980aa 0xb2201dc2fd018e))) (q (q (w 0x130c140848f0026 0xba009c01f08fa 0xe420b818b06aa 0x92017c41105fa) (w 0x96c00b83050062 0x4c04983f70076 0xbc00f82a30316 0x129200bc2fd0072)) (q (w 0x5d41a183150712 0x62c20c8267071a 0x6f200bc0170072 0x5c193811d0322) (w 0x1340f240178012 0x8c161402584d6 0x100c02c818b0306 0x75c1854017802e))))))))) (q (q (q (q (q (w 0xfc10981e08047 0xea40808295059a 0xeec1d883850742 0x960c68024805f) (w 0x1152018c377009d 0x64018403985be 0x26c16d80068063 0xa52001c0590006)) (q (w 0x11d41098093008e 0xc422f83eb02a2 0x9dc05583f50032 0xb4c0164019882e) (w 0x106423580190006 0x1074038801f082a 0x6c014840305b6 0x45c00b84130822))) (q (q (w 0x125c16a82148007 0x100c02c80030432 0x104c038801b0052 0xafa001c411002e) (w 0xc20884130072 0x6600b84030052 0x99c11384bf0145 0x100c01480190832)) (q (w 0x105200cc003002e 0x10c169800b0022 0x104c20c804105be 0x2e20e8411002e) (w 0x8641fa822d0191 0x2a008c267002a 0x105c00884190072 0xc00c80590572)))) (q (q (q (w 0x2400b84130822 0xa005c1c70007 0x38c001401186d2 0x660e98002802f) (w 0xa00dc1d50005 0x744001401f8436 0xb60a980028053 0xa018c1570005)) (q (w 0x4340014039835e 0xf612480028077 0xa020c4590005 0x7bc00140438292) (w 0x11e0a78002808b 0xa000c00b0001 0xd4001400b889a 0x419a834a8007))) (q (q (w 0x2640d380cb059a 0xea41e083d1012e 0xec41d9802f073a 0x1a000c2770776) (w 0xaa002c017000a 0x1e10b818f02e6 0x5e0bc83150055 0xd0c00b81730589)) (q (w 0x9a00bc02d0486 0x2fc04a402781a2 0x8ac013829d0126 0x2240118415093a) (w 0x8b411b823f0476 0xf4109833d04aa 0x5f40b7816d0056 0x84003801d002e))))) (q (q (q (w 0xc4008800f0052 0x50c09f8025008e 0x45c16d800b005a 0xfd417d80dc800f) (w 0x2e0088413082e 0x1054022800f8806 0x3cc00d803b00aa 0x1ec0094007800e)) (q (w 0x5ac1fb803904ce 0x1c0088117036a 0x94416f8000800f 0x104c20b846b0832) (w 0x3c2018015082a 0x11c0088007082a 0xda000c01f0012 0x64000400788f2))) (q (q (w 0x1602b8004801f 0xe0420b800707e9 0x204201841501fe 0x5dc0068041007e) (w 0x3c00280570186 0x2c20a40078002 0xfcc1a484048017 0x5ac020800b0812)) (q (w 0x14003817d0316 0x3c0008057083a 0x600f8009022e 0x4fc0c281f30395) (w 0x7c08b80f70086 0x90c0388032800b 0x41938005027a 0x1f0006))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2457734 : (runProg 5 (evenMask 217) (s2457734,get4 s2457734 0) p2457734).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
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
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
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
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2319 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2321 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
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
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  intro h27 h55 h80 h91 h95 h117 h125 h126 h128
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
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
  have u59 := (R u63 (R u55 Z3241 55) 63)
  have u47 := (R u63 (R u55 Z3244 55) 63)
  have u31 := (R u63 (R u55 Z3245 55) 63)
  have u123 := (R u127 (R u125 Z3253 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3983 u27 27) u91 91)
  have u81 := (R (R Z3984 u27 27) u91 91)
  have u33 := (R (R Z4036 u27 27) u91 91)
  have u97 := (R (R Z4037 u27 27) u91 91)
  have u50 := (R (R Z4042 u27 27) u91 91)
  have u114 := (R (R Z4043 u27 27) u91 91)
  have u53 := (R (R (R Z4045 u27 27) u91 91) u117 117)
  have u62 := (R (R (R Z4049 u27 27) u91 91) u126 126)
  have u56 := (R u63 (R u55 (R u53 Z2808 53) 55) 63)
  have u51 := (R u63 (R u55 (R u53 Z2817 53) 55) 63)
  have u39 := (R u63 (R u55 (R u53 Z2820 53) 55) 63)
  have u23 := (R u63 (R u55 (R u53 Z2821 53) 55) 63)
  have u87 := (R (R (R Z4017 u23 23) u27 27) u91 91)
  have u103 := (R (R (R Z4038 u27 27) u39 39) u91 91)
  have u115 := (R (R (R Z4044 u27 27) u51 51) u91 91)
  have u120 := (R (R (R Z4046 u27 27) u56 56) u91 91)
  have good : Claims4 f s2457734 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R Z1655 u80 80) u95 95) u128 128),Z3959,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,⟨(R u65 Z450 65),(R u98 Z2145 98),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R (R Z749 u31 31) u47 47),(R (R Z2458 u47 47) u64 64),(R (R Z749 u31 31) u47 47),(R (R Z749 u31 31) u47 47)⟩,⟨Z1199,Z3462,Z1199,Z1199⟩⟩,⟨⟨(R u65 Z231 65),(R u98 Z1826 98),Z4056,(R u65 Z231 65)⟩,⟨Z545,(R (R Z2222 u111 111) u123 123),Z545,Z545⟩,⟨Z787,(R (R (R u115 Z2646 115) u119 119) u123 123),Z787,Z787⟩,⟨(R (R Z1283 u81 81) u91 91),Z3716,(R (R Z1283 u81 81) u91 91),(R (R Z1283 u81 81) u91 91)⟩⟩,⟨⟨Z302,(R u98 Z1942 98),Z302,Z302⟩,⟨(R Z617 u80 80),Z2269,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u115 (R u87 Z950 87) 115),(R (R u120 (R Z2907 u119 119) 120) u128 128),(R u115 (R u87 Z950 87) 115),(R u115 (R u87 Z950 87) 115)⟩,⟨Z1438,Z3833,Z1438,Z1438⟩⟩,⟨⟨Z386,(R u103 Z2041 103),Z386,Z386⟩,⟨Z659,Z2333,Z659,Z659⟩,⟨(R u82 Z1109 82),(R (R Z3119 u123 123) u128 128),(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨(R u62 Z1507 62),(R (R Z3901 u27 27) u91 91),(R u62 Z1507 62),(R u62 Z1507 62)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z3971,(R u65 Z115 65)⟩,⟨Z491,(R u98 Z2157 98),Z491,Z491⟩,⟨(R (R (R Z774 u80 80) u95 95) u111 111),(R (R (R Z2484 u80 80) u111 111) u128 128),(R (R (R Z774 u80 80) u95 95) u111 111),(R (R (R Z774 u80 80) u95 95) u111 111)⟩,⟨(R u87 Z1216 87),Z3495,(R u87 Z1216 87),(R u87 Z1216 87)⟩⟩,⟨⟨(R u65 Z238 65),(R u98 Z1838 98),Z4124,(R u65 Z238 65)⟩,⟨(R Z562 u91 91),Z2233,(R Z562 u91 91),(R Z562 u91 91)⟩,⟨Z791,(R u120 (R u115 Z2679 115) 120),Z791,Z791⟩,⟨(R u82 Z1325 82),Z3733,(R u82 Z1325 82),(R u82 Z1325 82)⟩⟩,⟨⟨(R u87 Z334 87),(R u98 Z1949 98),(R u87 Z334 87),(R u87 Z334 87)⟩,⟨Z628,Z2275,Z628,Z628⟩,⟨(R u82 Z997 82),(R (R Z2933 u59 59) u61 61),(R u82 Z997 82),(R u82 Z997 82)⟩,⟨(R (R Z1469 u31 31) u61 61),Z3860,(R (R Z1469 u31 31) u61 61),(R (R Z1469 u31 31) u61 61)⟩⟩,⟨⟨(R Z401 u80 80),(R u103 Z2046 103),(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z714,(R u62 Z2345 62),Z714,Z714⟩,⟨(R u82 Z1121 82),(R u127 (R u125 Z3166 125) 127),(R u82 Z1121 82),(R u82 Z1121 82)⟩,⟨Z1527,Z3919,Z1527,Z1527⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R Z4034 u27 27) u91 91),(R u65 Z128 65)⟩,⟨(R Z510 u66 66),(R (R Z2193 u47 47) u59 59),(R Z510 u66 66),(R Z510 u66 66)⟩,⟨Z779,(R (R (R (R Z2539 u81 81) u97 97) u114 114) u117 117),Z779,Z779⟩,⟨(R u120 Z1223 120),Z3591,(R u120 Z1223 120),(R u120 Z1223 120)⟩⟩,⟨⟨Z287,(R u103 Z1880 103),Z287,Z287⟩,⟨Z594,Z2256,Z594,Z594⟩,⟨Z795,(R u55 (R u53 Z2704 53) 55),Z795,Z795⟩,⟨Z1337,Z3758,Z1337,Z1337⟩⟩,⟨⟨(R u103 Z341 103),(R u103 Z1997 103),(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z646,(R (R Z2300 u47 47) u61 61),Z646,Z646⟩,⟨(R u53 Z1032 53),(R u62 Z2966 62),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u125 Z1482 125),Z3874,(R u125 Z1482 125),(R u125 Z1482 125)⟩⟩,⟨⟨Z406,Z2055,Z406,Z406⟩,⟨(R Z719 u80 80),Z2364,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u87 Z1161 87),(R (R u62 (R Z3200 u61 61) 62) u64 64),(R u87 Z1161 87),(R u87 Z1161 87)⟩,⟨Z1538,Z3938,Z1538,Z1538⟩⟩⟩,⟨⟨⟨Z185,(R u103 Z1790 103),(R (R Z4041 u27 27) u91 91),Z185⟩,⟨Z530,Z2205,Z530,Z530⟩,⟨Z783,(R (R (R u115 Z2641 115) u119 119) u123 123),Z783,Z783⟩,⟨Z1235,Z3616,Z1235,Z1235⟩⟩,⟨⟨(R Z296 u66 66),(R u98 Z1932 98),(R Z296 u66 66),(R Z296 u66 66)⟩,⟨(R Z613 u80 80),Z2265,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u82 Z906 82),Z2753,(R u82 Z906 82),(R u82 Z906 82)⟩,⟨Z1413,Z3763,Z1413,Z1413⟩⟩,⟨⟨(R u103 (R u87 Z346 87) 103),(R (R (R u103 Z2010 103) u111 111) u119 119),(R u103 (R u87 Z346 87) 103),(R u103 (R u87 Z346 87) 103)⟩,⟨Z652,(R u125 Z2321 125),Z652,Z652⟩,⟨(R (R Z1074 u81 81) u117 117),(R (R Z3092 u59 59) u64 64),(R (R Z1074 u81 81) u117 117),(R (R Z1074 u81 81) u117 117)⟩,⟨Z1501,Z3881,Z1501,Z1501⟩⟩,⟨⟨(R u65 Z443 65),Z2091,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R Z723 u80 80),(R Z2379 u126 126),(R Z723 u80 80),(R Z723 u80 80)⟩,⟨(R (R (R u87 Z1180 87) u95 95) u119 119),Z3323,(R (R (R u87 Z1180 87) u95 95) u119 119),(R (R (R u87 Z1180 87) u95 95) u119 119)⟩,⟨(R (R Z1629 u31 31) u64 64),Z3946,(R (R Z1629 u31 31) u64 64),(R (R Z1629 u31 31) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R (R Z1656 u80 80) u95 95) u128 128),(R (R Z3964 u27 27) u91 91),(R u65 Z24 65)⟩,⟨Z455,(R u98 Z2148 98),Z455,Z455⟩,⟨Z761,(R (R Z2459 u47 47) u64 64),Z761,Z761⟩,⟨(R u87 Z1210 87),Z3463,(R u87 Z1210 87),(R u87 Z1210 87)⟩⟩,⟨⟨(R u65 Z232 65),(R u98 Z1827 98),Z4063,(R u65 Z232 65)⟩,⟨Z547,Z2223,Z547,Z547⟩,⟨Z788,Z2647,Z788,Z788⟩,⟨Z1288,Z3718,Z1288,Z1288⟩⟩,⟨⟨Z328,(R u98 Z1943 98),Z328,Z328⟩,⟨Z618,Z2270,Z618,Z618⟩,⟨(R u115 (R u87 Z962 87) 115),(R (R u120 (R Z2909 u119 119) 120) u128 128),(R u115 (R u87 Z962 87) 115),(R u115 (R u87 Z962 87) 115)⟩,⟨(R Z1442 u91 91),Z3835,(R Z1442 u91 91),(R Z1442 u91 91)⟩⟩,⟨⟨Z389,(R u103 Z2042 103),Z389,Z389⟩,⟨Z663,(R u62 Z2339 62),Z663,Z663⟩,⟨(R u82 Z1113 82),(R (R Z3122 u123 123) u128 128),(R u82 Z1113 82),(R u82 Z1113 82)⟩,⟨(R u62 Z1510 62),Z3903,(R u62 Z1510 62),(R u62 Z1510 62)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u98 Z1735 98),Z3972,(R u65 Z125 65)⟩,⟨Z497,(R u98 Z2158 98),Z497,Z497⟩,⟨(R (R (R Z775 u80 80) u95 95) u111 111),(R (R (R Z2485 u80 80) u111 111) u128 128),(R (R (R Z775 u80 80) u95 95) u111 111),(R (R (R Z775 u80 80) u95 95) u111 111)⟩,⟨(R u120 (R u87 Z1217 87) 120),Z3553,(R u120 (R u87 Z1217 87) 120),(R u120 (R u87 Z1217 87) 120)⟩⟩,⟨⟨(R u65 Z239 65),(R u98 Z1839 98),Z4131,(R u65 Z239 65)⟩,⟨(R Z563 u91 91),Z2250,(R Z563 u91 91),(R Z563 u91 91)⟩,⟨Z792,(R u120 (R u115 Z2680 115) 120),Z792,Z792⟩,⟨(R u82 Z1328 82),Z3735,(R u82 Z1328 82),(R u82 Z1328 82)⟩⟩,⟨⟨(R u103 Z335 103),(R u98 Z1950 98),(R u103 Z335 103),(R u103 Z335 103)⟩,⟨Z633,Z2276,Z633,Z633⟩,⟨(R u82 Z1007 82),(R (R Z2938 u59 59) u61 61),(R u82 Z1007 82),(R u82 Z1007 82)⟩,⟨(R (R Z1470 u31 31) u61 61),Z3861,(R (R Z1470 u31 31) u61 61),(R (R Z1470 u31 31) u61 61)⟩⟩,⟨⟨(R Z403 u80 80),(R u120 (R u103 Z2047 103) 120),(R Z403 u80 80),(R Z403 u80 80)⟩,⟨Z715,Z2356,Z715,Z715⟩,⟨Z1126,(R (R u125 (R Z3175 u117 117) 125) u126 126),Z1126,Z1126⟩,⟨Z1528,(R (R Z3923 u27 27) u91 91),Z1528,Z1528⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z1746,(R (R Z4035 u27 27) u91 91),(R u65 Z129 65)⟩,⟨Z512,(R (R Z2195 u47 47) u59 59),Z512,Z512⟩,⟨Z780,(R u115 Z2623 115),Z780,Z780⟩,⟨Z1225,Z3596,Z1225,Z1225⟩⟩,⟨⟨Z288,(R u103 Z1882 103),Z288,Z288⟩,⟨Z599,Z2258,Z599,Z599⟩,⟨Z796,(R u53 Z2706 53),Z796,Z796⟩,⟨Z1394,Z3759,Z1394,Z1394⟩⟩,⟨⟨(R u103 (R u87 Z342 87) 103),(R (R (R u103 Z2005 103) u111 111) u119 119),(R u103 (R u87 Z342 87) 103),(R u103 (R u87 Z342 87) 103)⟩,⟨Z648,(R (R Z2302 u47 47) u61 61),Z648,Z648⟩,⟨(R u87 Z1051 87),(R u62 Z2978 62),(R u87 Z1051 87),(R u87 Z1051 87)⟩,⟨(R u125 Z1493 125),Z3875,(R u125 Z1493 125),(R u125 Z1493 125)⟩⟩,⟨⟨(R u1 Z421 1),(R u120 Z2057 120),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R Z720 u80 80),Z2368,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u87 Z1167 87),(R (R u62 (R Z3201 u61 61) 62) u64 64),(R u87 Z1167 87),(R u87 Z1167 87)⟩,⟨Z1540,Z3940,Z1540,Z1540⟩⟩⟩,⟨⟨⟨Z186,(R u115 (R u103 Z1791 103) 115),(R (R Z4047 u27 27) u91 91),Z186⟩,⟨Z539,Z2211,Z539,Z539⟩,⟨Z784,(R (R (R u115 Z2642 115) u119 119) u123 123),Z784,Z784⟩,⟨(R (R Z1256 u17 17) u27 27),Z3618,(R (R Z1256 u17 17) u27 27),(R (R Z1256 u17 17) u27 27)⟩⟩,⟨⟨(R Z298 u66 66),(R u98 Z1936 98),(R Z298 u66 66),(R Z298 u66 66)⟩,⟨(R Z614 u80 80),Z2266,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u82 Z907 82),(R (R (R Z2804 u114 114) u117 117) u126 126),(R u82 Z907 82),(R u82 Z907 82)⟩,⟨Z1432,Z3764,Z1432,Z1432⟩⟩,⟨⟨Z380,Z2011,Z380,Z380⟩,⟨Z653,(R u125 Z2322 125),Z653,Z653⟩,⟨(R u18 Z1089 18),(R (R Z3094 u59 59) u64 64),(R u18 Z1089 18),(R u18 Z1089 18)⟩,⟨Z1502,Z3895,Z1502,Z1502⟩⟩,⟨⟨(R u65 Z446 65),Z2093,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z724,(R Z2380 u126 126),Z724,Z724⟩,⟨(R (R (R u87 Z1181 87) u95 95) u119 119),Z3325,(R (R (R u87 Z1181 87) u95 95) u119 119),(R (R (R u87 Z1181 87) u95 95) u119 119)⟩,⟨(R (R Z1630 u31 31) u64 64),Z3950,(R (R Z1630 u31 31) u64 64),(R (R Z1630 u31 31) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R (R Z1657 u80 80) u95 95) u128 128),Z3966,(R u65 Z28 65)⟩,⟨Z486,(R u98 Z2151 98),Z486,Z486⟩,⟨(R (R Z772 u80 80) u111 111),(R (R Z2460 u47 47) u64 64),(R (R Z772 u80 80) u111 111),(R (R Z772 u80 80) u111 111)⟩,⟨(R u120 (R u87 Z1212 87) 120),Z3467,(R u120 (R u87 Z1212 87) 120),(R u120 (R u87 Z1212 87) 120)⟩⟩,⟨⟨(R u65 Z233 65),(R u98 Z1828 98),Z4069,(R u65 Z233 65)⟩,⟨Z551,Z2229,Z551,Z551⟩,⟨Z789,(R (R (R Z2670 u50 50) u51 51) u56 56),Z789,Z789⟩,⟨(R u18 Z1290 18),Z3719,(R u18 Z1290 18),(R u18 Z1290 18)⟩⟩,⟨⟨(R u103 Z330 103),(R u98 Z1944 98),(R u103 Z330 103),(R u103 Z330 103)⟩,⟨Z621,Z2271,Z621,Z621⟩,⟨(R u18 Z981 18),(R (R u120 (R Z2910 u119 119) 120) u128 128),(R u18 Z981 18),(R u18 Z981 18)⟩,⟨(R Z1444 u91 91),Z3858,(R Z1444 u91 91),(R Z1444 u91 91)⟩⟩,⟨⟨Z395,(R u120 (R u103 Z2043 103) 120),Z395,Z395⟩,⟨Z664,(R u62 Z2341 62),Z664,Z664⟩,⟨(R u82 Z1115 82),(R u127 (R u125 Z3162 125) 127),(R u82 Z1115 82),(R u82 Z1115 82)⟩,⟨(R u62 Z1513 62),Z3909,(R u62 Z1513 62),(R u62 Z1513 62)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u98 Z1736 98),Z3978,(R u65 Z126 65)⟩,⟨Z498,(R u98 Z2161 98),Z498,Z498⟩,⟨(R (R Z776 u95 95) u111 111),(R (R (R Z2486 u80 80) u111 111) u128 128),(R (R Z776 u95 95) u111 111),(R (R Z776 u95 95) u111 111)⟩,⟨(R u120 (R u87 Z1218 87) 120),Z3559,(R u120 (R u87 Z1218 87) 120),(R u120 (R u87 Z1218 87) 120)⟩⟩,⟨⟨Z244,Z1852,Z4139,Z244⟩,⟨(R Z564 u91 91),Z2253,(R Z564 u91 91),(R Z564 u91 91)⟩,⟨Z793,(R u120 Z2691 120),Z793,Z793⟩,⟨(R u82 Z1329 82),Z3741,(R u82 Z1329 82),(R u82 Z1329 82)⟩⟩,⟨⟨(R u103 (R u87 Z336 87) 103),(R u103 Z1985 103),(R u103 (R u87 Z336 87) 103),(R u103 (R u87 Z336 87) 103)⟩,⟨Z634,(R (R Z2297 u47 47) u61 61),Z634,Z634⟩,⟨(R u82 Z1008 82),(R Z2962 u123 123),(R u82 Z1008 82),(R u82 Z1008 82)⟩,⟨(R (R Z1471 u31 31) u61 61),Z3866,(R (R Z1471 u31 31) u61 61),(R (R Z1471 u31 31) u61 61)⟩⟩,⟨⟨(R Z404 u80 80),Z2052,(R Z404 u80 80),(R Z404 u80 80)⟩,⟨Z716,Z2357,Z716,Z716⟩,⟨(R u87 Z1156 87),(R (R u62 (R Z3198 u61 61) 62) u64 64),(R u87 Z1156 87),(R u87 Z1156 87)⟩,⟨Z1532,Z3925,Z1532,Z1532⟩⟩⟩,⟨⟨⟨Z172,(R u103 Z1777 103),(R (R Z4039 u27 27) u91 91),Z172⟩,⟨Z519,(R (R Z2196 u47 47) u59 59),Z519,Z519⟩,⟨Z781,(R u115 Z2630 115),Z781,Z781⟩,⟨(R u120 Z1226 120),Z3614,(R u120 Z1226 120),(R u120 Z1226 120)⟩⟩,⟨⟨Z289,(R u103 Z1893 103),Z289,Z289⟩,⟨Z605,Z2261,Z605,Z605⟩,⟨Z797,(R u55 (R u53 Z2712 53) 55),Z797,Z797⟩,⟨Z1407,Z3760,Z1407,Z1407⟩⟩,⟨⟨(R u103 Z344 103),(R (R (R u103 Z2008 103) u111 111) u119 119),(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z650,(R u125 Z2310 125),Z650,Z650⟩,⟨(R u87 Z1052 87),Z2994,(R u87 Z1052 87),(R u87 Z1052 87)⟩,⟨(R Z1494 u95 95),Z3876,(R Z1494 u95 95),(R Z1494 u95 95)⟩⟩,⟨⟨(R u1 Z423 1),Z2064,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R Z721 u80 80),Z2370,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R (R (R u87 Z1177 87) u95 95) u119 119),Z3317,(R (R (R u87 Z1177 87) u95 95) u119 119),(R (R (R u87 Z1177 87) u95 95) u119 119)⟩,⟨(R Z1548 u126 126),(R (R Z3944 u27 27) u91 91),(R Z1548 u126 126),(R Z1548 u126 126)⟩⟩⟩,⟨⟨⟨(R Z190 u66 66),(R u115 Z1792 115),(R (R Z4048 u27 27) u91 91),(R Z190 u66 66)⟩,⟨Z542,(R (R Z2217 u111 111) u123 123),Z542,Z542⟩,⟨Z785,(R (R u115 Z2643 115) u119 119),Z785,Z785⟩,⟨(R (R Z1259 u17 17) u27 27),Z3619,(R (R Z1259 u17 17) u27 27),(R (R Z1259 u17 17) u27 27)⟩⟩,⟨⟨(R Z299 u66 66),(R u98 Z1937 98),(R Z299 u66 66),(R Z299 u66 66)⟩,⟨Z615,Z2267,Z615,Z615⟩,⟨(R u82 Z910 82),(R u120 Z2904 120),(R u82 Z910 82),(R u82 Z910 82)⟩,⟨Z1433,Z3799,Z1433,Z1433⟩⟩,⟨⟨Z382,(R u103 Z2039 103),Z382,Z382⟩,⟨Z657,(R Z2324 u111 111),Z657,Z657⟩,⟨(R u82 Z1103 82),(R (R Z3096 u59 59) u64 64),(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨Z1503,Z3896,Z1503,Z1503⟩⟩,⟨⟨(R u65 Z447 65),(R Z2112 u97 97),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R (R Z747 u31 31) u47 47),Z2435,(R (R Z747 u31 31) u47 47),(R (R Z747 u31 31) u47 47)⟩,⟨Z1182,Z3339,Z1182,Z1182⟩,⟨(R (R Z1631 u31 31) u64 64),Z3951,(R (R Z1631 u31 31) u64 64),(R (R Z1631 u31 31) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R Z1658 u80 80) u128 128),Z3970,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨Z488,(R u98 Z2154 98),Z488,Z488⟩,⟨(R (R (R Z773 u80 80) u95 95) u111 111),(R (R Z2482 u111 111) u128 128),(R (R (R Z773 u80 80) u95 95) u111 111),(R (R (R Z773 u80 80) u95 95) u111 111)⟩,⟨(R u120 (R u87 Z1215 87) 120),Z3488,(R u120 (R u87 Z1215 87) 120),(R u120 (R u87 Z1215 87) 120)⟩⟩,⟨⟨(R u65 Z237 65),(R u98 Z1836 98),Z4070,(R u65 Z237 65)⟩,⟨Z556,Z2230,Z556,Z556⟩,⟨Z790,(R u120 (R u115 Z2678 115) 120),Z790,Z790⟩,⟨(R u18 Z1303 18),Z3724,(R u18 Z1303 18),(R u18 Z1303 18)⟩⟩,⟨⟨Z331,(R u98 Z1948 98),Z331,Z331⟩,⟨Z622,Z2274,Z622,Z622⟩,⟨(R u18 Z985 18),Z2912,(R u18 Z985 18),(R u18 Z985 18)⟩,⟨Z1447,Z3859,Z1447,Z1447⟩⟩,⟨⟨(R Z400 u80 80),(R u120 (R u103 Z2045 103) 120),(R Z400 u80 80),(R Z400 u80 80)⟩,⟨Z702,(R u62 Z2343 62),Z702,Z702⟩,⟨(R u82 Z1120 82),(R u127 (R u125 Z3163 125) 127),(R u82 Z1120 82),(R u82 Z1120 82)⟩,⟨(R u62 Z1516 62),Z3918,(R u62 Z1516 62),(R u62 Z1516 62)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u98 Z1739 98),Z3979,(R u65 Z127 65)⟩,⟨Z504,(R (R Z2191 u47 47) u59 59),Z504,Z504⟩,⟨Z778,(R (R Z2487 u80 80) u128 128),Z778,Z778⟩,⟨Z1222,Z3589,Z1222,Z1222⟩⟩,⟨⟨Z275,(R u53 Z1872 53),Z275,Z275⟩,⟨Z593,Z2254,Z593,Z593⟩,⟨Z794,(R u55 (R u53 Z2703 53) 55),Z794,Z794⟩,⟨(R u82 Z1331 82),Z3756,(R u82 Z1331 82),(R u82 Z1331 82)⟩⟩,⟨⟨(R u87 Z340 87),(R u103 Z1991 103),(R u87 Z340 87),(R u87 Z340 87)⟩,⟨Z645,(R (R Z2299 u47 47) u61 61),Z645,Z645⟩,⟨(R u82 Z1011 82),Z2965,(R u82 Z1011 82),(R u82 Z1011 82)⟩,⟨(R (R Z1473 u31 31) u61 61),Z3873,(R (R Z1473 u31 31) u61 61),(R (R Z1473 u31 31) u61 61)⟩⟩,⟨⟨(R Z405 u80 80),(R u120 Z2054 120),(R Z405 u80 80),(R Z405 u80 80)⟩,⟨(R Z718 u80 80),Z2362,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u87 Z1158 87),(R (R u62 (R Z3199 u61 61) 62) u64 64),(R u87 Z1158 87),(R u87 Z1158 87)⟩,⟨Z1534,Z3931,Z1534,Z1534⟩⟩⟩,⟨⟨⟨Z184,(R u115 (R u103 Z1789 103) 115),(R (R Z4040 u27 27) u91 91),Z184⟩,⟨Z525,Z2200,Z525,Z525⟩,⟨Z782,(R u115 Z2636 115),Z782,Z782⟩,⟨(R u120 Z1228 120),Z3615,(R u120 Z1228 120),(R u120 Z1228 120)⟩⟩,⟨⟨Z293,(R (R Z1903 u97 97) u117 117),Z293,Z293⟩,⟨(R Z612 u80 80),Z2262,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u55 (R u53 Z2716 53) 55),(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨Z1412,Z3762,Z1412,Z1412⟩⟩,⟨⟨(R u103 (R u87 Z345 87) 103),(R (R (R u103 Z2009 103) u111 111) u119 119),(R u103 (R u87 Z345 87) 103),(R u103 (R u87 Z345 87) 103)⟩,⟨Z651,(R u125 Z2319 125),Z651,Z651⟩,⟨(R u87 Z1063 87),(R (R Z3016 u114 114) u126 126),(R u87 Z1063 87),(R u87 Z1063 87)⟩,⟨Z1500,Z3879,Z1500,Z1500⟩⟩,⟨⟨(R u65 Z434 65),Z2076,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z722,(R Z2378 u126 126),Z722,Z722⟩,⟨(R (R (R u87 Z1179 87) u95 95) u119 119),Z3318,(R (R (R u87 Z1179 87) u95 95) u119 119),(R (R (R u87 Z1179 87) u95 95) u119 119)⟩,⟨Z1606,Z3945,Z1606,Z1606⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),(R u34 Z1802 34),Z4055,(R u65 Z221 65)⟩,⟨Z543,(R (R Z2221 u111 111) u123 123),Z543,Z543⟩,⟨Z786,(R (R (R u115 Z2645 115) u119 119) u123 123),Z786,Z786⟩,⟨Z1271,Z3639,Z1271,Z1271⟩⟩,⟨⟨Z300,(R u98 Z1938 98),Z300,Z300⟩,⟨(R Z616 u80 80),Z2268,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R (R u120 (R Z2906 u119 119) 120) u128 128),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨Z1437,Z3823,Z1437,Z1437⟩⟩,⟨⟨Z385,(R u120 (R u103 Z2040 103) 120),Z385,Z385⟩,⟨Z658,(R u62 Z2332 62),Z658,Z658⟩,⟨(R u82 Z1107 82),(R (R Z3118 u123 123) u128 128),(R u82 Z1107 82),(R u82 Z1107 82)⟩,⟨(R u62 Z1504 62),Z3897,(R u62 Z1504 62),(R u62 Z1504 62)⟩⟩,⟨⟨(R u65 Z449 65),(R Z2116 u97 97),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R (R Z748 u31 31) u47 47),(R (R Z2456 u47 47) u64 64),(R (R Z748 u31 31) u47 47),(R (R Z748 u31 31) u47 47)⟩,⟨Z1196,Z3460,Z1196,Z1196⟩,⟨(R (R Z1654 u95 95) u128 128),Z3952,(R (R Z1654 u95 95) u128 128),(R (R Z1654 u95 95) u128 128)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2457734 ok2457734)
