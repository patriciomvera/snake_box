import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1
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
private def s2577735 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 10201374744) (lf 155655) (lf 155655)) (lf 53328528793617) (lf 139100906021045) (lf 128108608643271)) (node (node (lf 112711552835723) (lf 16643981347) (lf 112711552835723) (lf 112711552835723)) (lf 96218610196615) (lf 5973286921) (lf 134156727894226)) (node (node (lf 14161207443) (lf 15435874371) (lf 14161207443) (lf 14161207443)) (lf 35737416622097) (lf 123709085556881) (lf 3547567)) (node (lf 10404224881745549475850) (lf 101717107957927) (lf 14832787611) (lf 3440993))) (node (node (node (lf 4764852231) (lf 113260167282716) (lf 4764852231) (lf 4764852231)) (lf 88521357598865) (lf 1441187618913452080) (lf 136905372803241)) (node (node (lf 43433863667727) (lf 133052584837166) (lf 43433863667727) (lf 43433863667727)) (lf 15637749927) (lf 13893214411) (lf 9298276040563618513108)) (node (node (lf 17044108140551) (lf 131955220676686) (lf 17044108140551) (lf 17044108140551)) (lf 132503030833297) (lf 16309182611) (lf 3522847)) (node (lf 12550627467) (lf 66524816023577) (lf 16980386013) (lf 3482023))) (node (node (node (lf 92918464454791) (lf 13087522846) (lf 92918464454791) (lf 92918464454791)) (lf 7084274890716363292816) (lf 811075) (lf 139104127393965)) (node (node (lf 7600770206283894702214) (lf 138550679928886) (lf 7600770206283894702214) (lf 7600770206283894702214)) (lf 837765199679471754) (lf 15906611405) (lf 136905574121656)) (node (node (lf 100615985488007) (lf 16108003440) (lf 100615985488007) (lf 100615985488007)) (lf 133603213598867) (lf 16443416725) (lf 3424565)) (node (lf 121508719730843) (lf 136901614182553) (lf 1585320401323098192) (lf 3383707))) (node (node (node (lf 10403029131) (lf 12483584058) (lf 10403029131) (lf 10403029131)) (lf 1417379) (lf 1630279) (lf 1657386792259289136)) (node (node (lf 6493974569610265067656) (lf 113262583201856) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 1433647) (lf 62127843434573) (lf 139104597410012)) (node (node (lf 119307817394325) (lf 133057014022256) (lf 119307817394325) (lf 119307817394325)) (lf 12148170901) (lf 16711885013) (lf 3195205)) (node (lf 88521357582479) (lf 103366643826842) (lf 1035953273856082082) (lf 131951059927056)))) (node (node (node (node (lf 1335431) (lf 131951596797976) (lf 1335431) (lf 1335431)) (lf 53328528777241) (lf 106115557138589) (lf 15504007367)) (node (node (lf 112711552966797) (lf 100067235512366) (lf 112711552966797) (lf 112711552966797)) (lf 127005875364007) (lf 15638012103) (lf 2007157)) (node (node (lf 7748434236364146507923) (lf 16107044931) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 62126769446953) (lf 132505178546321) (lf 3522833)) (node (lf 10671595675) (lf 101167352135846) (lf 14765670554) (lf 3539297))) (node (node (node (lf 13355786375) (lf 10469851164) (lf 13355786375) (lf 13355786375)) (lf 123705863954577) (lf 106115557171377) (lf 9150634525732254580904)) (node (node (lf 87420906365063) (lf 105565330604086) (lf 87420906365063) (lf 87420906365063)) (lf 12416524425) (lf 927853687049044106) (lf 9298276040562678857908)) (node (node (lf 87421443301523) (lf 15369764960) (lf 87421443301523) (lf 87421443301523)) (lf 132504104607889) (lf 5973385237) (lf 3260709)) (node (lf 33537051025429) (lf 106115288719529) (lf 16980353229) (lf 3309941))) (node (node (node (lf 92919001391241) (lf 15369224222) (lf 92919001391241) (lf 92919001391241)) (lf 8265006124671490523280) (lf 1859779) (lf 1135037413527748780)) (node (node (lf 82209907429036952849072140) (lf 113262180548666) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 3288702989) (lf 1695823) (lf 1024115)) (node (node (lf 6715326495144419672198) (lf 16644874360) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 8929061901273685835922) (lf 14497235142) (lf 3506487)) (node (lf 121506572181645) (lf 9150449853405299277976) (lf 1585320401054597152) (lf 10939924496))) (node (node (node (lf 11476787339) (lf 1597603) (lf 11476787339) (lf 11476787339)) (lf 1876137) (lf 15503794375) (lf 16175145169)) (node (node (lf 7674638256168252850312) (lf 126456722931776) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 1360113478899384334) (lf 62127843434513) (lf 1139544861982818492)) (node (node (lf 119309428007049) (lf 138554706460786) (lf 119309428007049) (lf 119309428007049)) (lf 16443187381) (lf 15101272217) (lf 3342661)) (node (lf 87971601793166) (lf 35738222026781) (lf 893029) (lf 85772107743256)))) (node (node (node (node (lf 1597579) (lf 86871887822876) (lf 1597579) (lf 1597579)) (lf 35736342700049) (lf 139101174472861) (lf 1044962122311188646)) (node (node (lf 1171471) (lf 13087653934) (lf 1171471) (lf 1171471)) (lf 1384489) (lf 14027399305) (lf 139104933028083)) (node (node (lf 10182981059645284720658) (lf 16643981379) (lf 10182981059645284720658) (lf 10182981059645284720658)) (lf 106114751783081) (lf 8855446076609906966672) (lf 3522841)) (node (lf 10537361547) (lf 100617260679318) (lf 1810525) (lf 3506535))) (node (node (node (lf 11208417415) (lf 138548935098396) (lf 11208417415) (lf 11208417415)) (lf 123705863938201) (lf 869298094524989600) (lf 7315742763)) (node (node (lf 113810124972175) (lf 123157516910646) (lf 113810124972175) (lf 113810124972175)) (lf 1400875) (lf 7315628109) (lf 1693419988130267192)) (node (node (lf 100615985504407) (lf 133055940280416) (lf 100615985504407) (lf 100615985504407)) (lf 92487031319405306755432466) (lf 14832804051) (lf 3326247)) (node (lf 85837127663781805736280084) (lf 136901614297257) (lf 123709890928797) (lf 3424633))) (node (node (node (lf 900803498022609030) (lf 133051511095326) (lf 900803498022609030) (lf 900803498022609030)) (lf 417827) (lf 1679555) (lf 1892559)) (node (node (lf 114908697059469) (lf 126456320278586) (lf 114908697059469) (lf 114908697059469)) (lf 11611234445) (lf 1504245711217672206) (lf 942139)) (node (node (lf 84122774184073) (lf 131956831289446) (lf 84122774184073) (lf 84122774184073)) (lf 3825639445) (lf 14094483606) (lf 3375425)) (node (lf 8117414157133615939732) (lf 3959840795) (lf 123709890896033) (lf 105562780467216))) (node (node (node (lf 13624500363) (lf 1876131) (lf 13624500363) (lf 13624500363)) (lf 1026919682631073954) (lf 13893165191) (lf 132507057856689)) (node (node (lf 1812127763) (lf 136352327729216) (lf 1812127763) (lf 1812127763)) (lf 11879702695) (lf 62128917192721) (lf 3227907)) (node (lf 7969822186296669536392) (lf 9002857885867424759956) (lf 136904298930389) (lf 3342667)) (node (lf 18144022470681) (lf 68723839311917) (lf 1941733) (lf 95667712540696)))) (node (node (node (node (lf 1105927) (lf 102265050841116) (lf 1105927) (lf 1105927)) (lf 88521357631641) (lf 9298023808194401697964) (lf 136905372803303)) (node (node (lf 25840603750411) (lf 15369355310) (lf 25840603750411) (lf 25840603750411)) (lf 3288670217) (lf 8560262142083443769480) (lf 139104664576181)) (node (node (lf 954862087250813074) (lf 123159127523406) (lf 954862087250813074) (lf 954862087250813074)) (lf 132504104607919) (lf 14295916691) (lf 3408159)) (node (lf 102815008776331) (lf 66524279136281) (lf 53332555702301) (lf 3285391))) (node (node (node (lf 13745036271623) (lf 100066161770526) (lf 13745036271623) (lf 13745036271623)) (lf 106113677861009) (lf 106115221553312) (lf 110016824868412175078228012)) (node (node (lf 96217938911367) (lf 12214681654) (lf 96217938911367) (lf 96217938911367)) (lf 102815948431499) (lf 13758980237) (lf 136905641238713)) (node (node (lf 12282175639) (lf 15436914790) (lf 12282175639) (lf 12282175639)) (lf 133603213615283) (lf 16443449557) (lf 3506479)) (node (lf 86322065875085) (lf 136901614280857) (lf 139103053717661) (lf 3539321))) (node (node (node (lf 1812062219) (lf 11678277678) (lf 1812062219) (lf 1812062219)) (lf 1466531) (lf 1876169) (lf 1974385)) (node (node (lf 97316510998665) (lf 136351925076026) (lf 97316510998665) (lf 97316510998665)) (lf 12684992653) (lf 13893165199) (lf 8389566525)) (node (node (lf 119307817394327) (lf 16107044970) (lf 119307817394327) (lf 119307817394327)) (lf 7852171285) (lf 66526963769417) (lf 3506497)) (node (lf 1302559) (lf 103916399583387) (lf 123709823778976) (lf 123154966773776))) (node (node (node (lf 86321394720907) (lf 16107044899) (lf 86321394720907) (lf 86321394720907)) (lf 56628540137479) (lf 5973352521) (lf 7852679219)) (node (node (lf 12013707411) (lf 15033172035) (lf 12013707411) (lf 12013707411)) (lf 792729753094504590) (lf 114912858284177) (lf 3350935)) (node (lf 17044376608787) (lf 1396146674501828646) (lf 123709622395033) (lf 3490127)) (node (lf 18144022437905) (lf 106115557187757) (lf 1612345848116297766) (lf 10201096216))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 15369175064) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 53330676293663) (lf 103916399599773) (lf 15638257863)) (node (node (lf 95118293082253) (lf 16644333688) (lf 95118293082253) (lf 95118293082253)) (lf 100616656707719) (lf 7047028745) (lf 134156727894194)) (node (node (lf 12013756563) (lf 15436636262) (lf 12013756563) (lf 12013756563)) (lf 62126769446959) (lf 132505178579089) (lf 3383707)) (node (lf 87421711769747) (lf 101717107957911) (lf 14832722075) (lf 3473761))) (node (node (node (lf 2617434119) (lf 123155772080156) (lf 2617434119) (lf 2617434119)) (lf 106113677910169) (lf 1441187618913452064) (lf 132506789159081)) (node (node (lf 87420906365067) (lf 136351119769646) (lf 87420906365067) (lf 87420906365067)) (lf 12416589993) (lf 113813212455051) (lf 9298276040563618513076)) (node (node (lf 30238650343447) (lf 133054732320846) (lf 30238650343447) (lf 30238650343447)) (lf 106114751733905) (lf 16309182611) (lf 3178789)) (node (lf 6862900449933387776138) (lf 106115288719541) (lf 15101304989) (lf 3506545))) (node (node (node (lf 110510650499207) (lf 113260301500446) (lf 110510650499207) (lf 110510650499207)) (lf 8264866511433774596240) (lf 1630403) (lf 1135039063399366860)) (node (node (lf 7600842263877932630150) (lf 105565599039546) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 4094009387) (lf 14832738445) (lf 136905573990584)) (node (node (lf 10671546503) (lf 16241279077) (lf 10671546503) (lf 10671546503)) (lf 6863008549520194945170) (lf 14564352151) (lf 3359031)) (node (lf 103914654638221) (lf 7084382990303170461848) (lf 12986944727638820388896) (lf 83572547584016))) (node (node (node (lf 11476770955) (lf 12886237248) (lf 11476770955) (lf 11476770955)) (lf 1482915) (lf 12027736542807803314182) (lf 16175177961)) (node (node (lf 7674566190327676371080) (lf 123158187999296) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 26941189316623) (lf 53331750412361) (lf 139104597409980)) (node (node (lf 101715094446217) (lf 136355548954736) (lf 101715094446217) (lf 101715094446217)) (lf 16443154611) (lf 14564368537) (lf 3227973)) (node (lf 720663361889681550) (lf 103366643761306) (lf 1089996469384528034) (lf 133050571571216)))) (node (node (node (node (lf 1597575) (lf 133051108442136) (lf 1597575) (lf 1597575)) (lf 35736342732817) (lf 139101174472885) (lf 15504007335)) (node (node (lf 918820095555379338) (lf 102266258800686) (lf 918820095555379338) (lf 918820095555379338)) (lf 127005875298439) (lf 13490512009) (lf 66528306159701)) (node (node (lf 15944596496403) (lf 16107724912) (lf 15944596496403) (lf 15944596496403)) (lf 62126769446929) (lf 132506252353681) (lf 3326229)) (node (lf 102814874558611) (lf 101167352135830) (lf 14765605018) (lf 3359079))) (node (node (node (lf 10134610055) (lf 131951865233436) (lf 10134610055) (lf 10134610055)) (lf 123708011454623) (lf 106115557171361) (lf 9150666052578913616040)) (node (node (lf 96216999387271) (lf 12214362166) (lf 96216999387271) (lf 96216999387271)) (lf 15637881001) (lf 1679437) (lf 2039929)) (node (node (lf 100615582834835) (lf 126458870415456) (lf 100615582834835) (lf 100615582834835)) (lf 8855301943827497320616) (lf 7852499029) (lf 3309861)) (node (lf 51129237069845) (lf 106115288719513) (lf 14832738461) (lf 3342709))) (node (node (node (lf 110511187435657) (lf 126454441230366) (lf 110511187435657) (lf 110511187435657)) (lf 1335331) (lf 696397) (lf 1974503)) (node (node (lf 82209907429036952849072136) (lf 123157785346106) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 7315267629) (lf 1504246261309063238) (lf 1024107)) (node (node (lf 1253401) (lf 16912449637) (lf 1253401) (lf 1253401)) (lf 1482805) (lf 118761350283414) (lf 3522871)) (node (lf 121508719730837) (lf 1531963) (lf 12986944727638820388896) (lf 95667175669776))) (node (node (node (lf 13624270987) (lf 13825761358) (lf 13624270987) (lf 13624270987)) (lf 1482925) (lf 13490512007) (lf 16175145137)) (node (node (lf 7674638256168252833928) (lf 12885770304) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1360112928808026126) (lf 62128917192781) (lf 3162371)) (node (node (lf 6789122479188201341064) (lf 138555109113976) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 12685058197) (lf 16711885001) (lf 3211591)) (node (lf 87971601760398) (lf 35738221977629) (lf 958565) (lf 86871619387416)))) (node (node (node (node (lf 1335443) (lf 10940022812) (lf 1335443) (lf 1335443)) (lf 53328528744465) (lf 139100905971869) (lf 1908841)) (node (node (lf 25840603766799) (lf 113261375242286) (lf 25840603766799) (lf 25840603766799)) (lf 3288670247) (lf 15638143177) (lf 136905641320661)) (node (node (lf 86321931657363) (lf 16644595832) (lf 86321931657363) (lf 86321931657363)) (lf 97318524493969) (lf 8855446076609906933904) (lf 3244315)) (node (lf 12550643867) (lf 1515577) (lf 68725987057749) (lf 3539303))) (node (node (node (lf 13355901063) (lf 10603487262) (lf 13355901063) (lf 13355901063)) (lf 106113677893777) (lf 106115490054320) (lf 7181262891)) (node (node (lf 96217938911371) (lf 12214640694) (lf 96217938911371) (lf 96217938911371)) (lf 58827831894059) (lf 14027432139) (lf 1693419988130136120)) (node (node (lf 10671562903) (lf 136354475212896) (lf 10671562903) (lf 10671562903)) (lf 102816619602099) (lf 16443416787) (lf 3359023)) (node (lf 85837127663781805736280076) (lf 136901614297241) (lf 139103322218701) (lf 3449251))) (node (node (node (lf 900812294115631238) (lf 136350046027806) (lf 900812294115631238) (lf 900812294115631238)) (lf 811043) (lf 1745091) (lf 1892527)) (node (node (lf 97316511015049) (lf 12483117114) (lf 97316511015049) (lf 97316511015049)) (lf 15906218155) (lf 14027448519) (lf 876603)) (node (node (lf 101715094462613) (lf 133056342933606) (lf 101715094462613) (lf 101715094462613)) (lf 7852204085) (lf 1777753) (lf 3408193)) (node (lf 8117414157133615939724) (lf 3959775259) (lf 123709622460577) (lf 9664225296))) (node (node (node (lf 7453250302387237781643) (lf 15436374118) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 1368103) (lf 15503777927) (lf 132507057660081)) (node (node (lf 3422773267) (lf 138551351017536) (lf 3422773267) (lf 3422773267)) (lf 11879702671) (lf 123709085573325) (lf 3285391)) (node (lf 7969822190145161576584) (lf 1499191) (lf 123709622493337) (lf 3359055)) (node (lf 18144022470673) (lf 68723839311901) (lf 2007269) (lf 100065759117336)))) (node (node (node (node (lf 1006706695) (lf 105563585773596) (lf 1006706695) (lf 1006706695)) (lf 88521357631633) (lf 9298010295745849426076) (lf 136904835915977)) (node (node (lf 43432789794827) (lf 126455514972206) (lf 43432789794827) (lf 43432789794827)) (lf 11879653543) (lf 1663051) (lf 139104933028053)) (node (node (lf 954862087519248530) (lf 15369617486) (lf 954862087519248530) (lf 954862087519248530)) (lf 132503030849681) (lf 16309199059) (lf 3440927)) (node (lf 10671579275) (lf 35737953542169) (lf 68725987057693) (lf 3375473))) (node (node (node (lf 40133852274697) (lf 102265185058846) (lf 40133852274697) (lf 40133852274697)) (lf 123705863905425) (lf 1597507) (lf 139104396091597)) (node (node (lf 113810124955783) (lf 131953610063926) (lf 113810124955783) (lf 113810124955783)) (lf 102816082649227) (lf 14832771277) (lf 136905641107641)) (node (node (lf 100615985488019) (lf 868453) (lf 100615985488019) (lf 100615985488019)) (lf 102816619585683) (lf 14564368533) (lf 3522863)) (node (lf 103914386186389) (lf 106115288604825) (lf 139103053652125) (lf 3187075))) (node (node (node (lf 2885902347) (lf 12214255651) (lf 2885902347) (lf 2885902347)) (lf 1859747) (lf 1745101) (lf 1657386792527921232)) (node (node (lf 114909770817677) (lf 138550948364346) (lf 114909770817677) (lf 114909770817677)) (lf 15906349229) (lf 936862535504150670) (lf 139104664527069)) (node (node (lf 101715094462601) (lf 16241279082) (lf 101715094462601) (lf 101715094462601)) (lf 93091568025198314593337364) (lf 53332287234073) (lf 3522881)) (node (lf 1288047087694594070) (lf 102816351084699) (lf 123709555343520) (lf 15369109520))) (node (node (node (lf 95117487743115) (lf 16107462768) (lf 95117487743115) (lf 95117487743115)) (lf 88859811084653856798556166) (lf 7047094345) (lf 134706483716307)) (node (node (lf 14161191059) (lf 15033983072) (lf 14161191059) (lf 14161191059)) (lf 1450033) (lf 132506252353743) (lf 3449251)) (node (lf 17044376608779) (lf 1396146674501828630) (lf 136904298930329) (lf 3539279)) (node (lf 35736342749209) (lf 106115557187741) (lf 1612345848116068390) (lf 13087473688))))) (node (node (node (node (node (lf 1138823) (lf 126454038577176) (lf 1138823) (lf 1138823)) (lf 18143888220177) (lf 139100906021037) (lf 15638257831)) (node (node (lf 112710479126669) (lf 16912449571) (lf 112710479126669) (lf 112710479126669)) (lf 127005875314855) (lf 14027399367) (lf 134156727763122)) (node (node (lf 14161240211) (lf 868419) (lf 14161240211) (lf 14161240211)) (lf 62125695688721) (lf 132506252353737) (lf 3293449)) (node (lf 87421711769739) (lf 100617327796375) (lf 14765670602) (lf 3490145))) (node (node (node (lf 9597689991) (lf 15369207836) (lf 9597689991) (lf 9597689991)) (lf 123705863954585) (lf 1441187618913386528) (lf 136904835670185)) (node (node (lf 96216999387275) (lf 138550143057966) (lf 96216999387275) (lf 96216999387275)) (lf 11879653513) (lf 13758980235) (lf 9150688575524852891828)) (node (node (lf 30238650327059) (lf 136353267253326) (lf 30238650327059) (lf 30238650327059)) (lf 132504104607913) (lf 6241853525) (lf 3195173)) (node (lf 1286173) (lf 101717107974297) (lf 16980353237) (lf 3539313))) (node (node (node (lf 92919001325703) (lf 123155906297886) (lf 92919001325703) (lf 92919001325703)) (lf 8265006124671624773784) (lf 1663171) (lf 1135039063399366828)) (node (node (lf 7600842271574581174410) (lf 12482797626) (lf 7600842271574581174410) (lf 7600842271574581174410)) (lf 3020251149) (lf 15906480269) (lf 1121530463204868280)) (node (node (lf 12282224791) (lf 16242221170) (lf 12282224791) (lf 12282224791)) (lf 8929043885775664726162) (lf 14564253847) (lf 3424567)) (node (lf 121508719763613) (lf 9150449853405433594024) (lf 1585320401323098144) (lf 85771570872336))) (node (node (node (lf 13624254603) (lf 1597475) (lf 13624254603) (lf 13624254603)) (lf 1417385) (lf 13893181639) (lf 16175177937)) (node (node (lf 7674638247921714299016) (lf 12885729344) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 1360113478899417126) (lf 62128917192783) (lf 139104597278908)) (node (node (lf 119309428007061) (lf 138554572243056) (lf 119309428007061) (lf 119309428007061)) (lf 12685090997) (lf 15101272265) (lf 3260741)) (node (lf 720663361889681550) (lf 102816283967642) (lf 827491) (lf 136349106503696)))) (node (node (node (node (lf 1204363) (lf 136349643374616) (lf 1204363) (lf 1204363)) (lf 53328528777233) (lf 106115557073053) (lf 127008828350631)) (node (node (lf 918828891648401546) (lf 105564793733166) (lf 918828891648401546) (lf 918828891648401546)) (lf 8486285992611741450374) (lf 14564335817) (lf 66528306159669)) (node (node (lf 29139004497941) (lf 16241279043) (lf 29139004497941) (lf 29139004497941)) (lf 106114751783085) (lf 8855446076609906966728) (lf 3424537)) (node (lf 10537361555) (lf 828762948696850582) (lf 120960373571738) (lf 3424615))) (node (node (node (lf 11208351879) (lf 133051376877596) (lf 11208351879) (lf 11208351879)) (lf 88521223381137) (lf 106115557105825) (lf 7315742819)) (node (node (lf 113809185431687) (lf 13087719478) (lf 113809185431687) (lf 113809185431687)) (lf 15637749897) (lf 6241787981) (lf 66527500640313)) (node (node (lf 10268893331) (lf 15033253984) (lf 10268893331) (lf 10268893331)) (lf 8855234388183685070992) (lf 6241820693) (lf 3326245)) (node (lf 51131384569877) (lf 136902151184567) (lf 16980353181) (lf 3252619))) (node (node (node (lf 110512261177481) (lf 10604068894) (lf 110512261177481) (lf 110512261177481)) (lf 319523) (lf 11953940565911115726914) (lf 1974479)) (node (node (lf 79724190736521) (lf 12483076154) (lf 79724190736521) (lf 79724190736521)) (lf 11879686315) (lf 1504246261309063182) (lf 1024059)) (node (node (lf 84628054252200188107210772) (lf 16913309820) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 3825639475) (lf 14497235094) (lf 3277117)) (node (lf 6936696433977169445004) (lf 4094124075) (lf 123709890961617) (lf 100065222246416))) (node (node (node (lf 11476885643) (lf 15033720928) (lf 11476885643) (lf 11476885643)) (lf 1876141) (lf 127007083520135) (lf 16174948529)) (node (node (lf 1812111379) (lf 131954281152576) (lf 1812111379) (lf 1812111379)) (lf 97318524510375) (lf 53331750395921) (lf 3187075)) (node (lf 7969714099905612644488) (lf 16443220149) (lf 14564270233) (lf 3293511)) (node (lf 87421510402190) (lf 68723839311925) (lf 1876195) (lf 10200834072)))) (node (node (node (node (lf 1597587) (lf 95667980976156) (lf 1597587) (lf 1597587)) (lf 53330676293657) (lf 139100905906333) (lf 66528037642343)) (node (node (lf 43432789811215) (lf 123156980039726) (lf 43432789811215) (lf 43432789811215)) (lf 3825541159) (lf 14564270217) (lf 136905641320629)) (node (node (lf 99516339658901) (lf 16912449603) (lf 99516339658901) (lf 99516339658901)) (lf 132503030849705) (lf 1745107) (lf 3391773)) (node (lf 102815008776339) (lf 35737953558553) (lf 53332555767837) (lf 3244397))) (node (node (node (lf 13356032135) (lf 10940039198) (lf 13356032135) (lf 13356032135)) (lf 123705863938193) (lf 106115490054304) (lf 1941613)) (node (node (lf 113810124955787) (lf 15369420854) (lf 113810124955787) (lf 113810124955787)) (lf 102816082665643) (lf 14832738507) (lf 1693419987324829752)) (node (node (lf 100615582834823) (lf 138553498501216) (lf 100615582834823) (lf 100615582834823)) (lf 133602945179827) (lf 14295916693) (lf 3440943)) (node (lf 103914654638235) (lf 106115288703129) (lf 123709890863261) (lf 3473785))) (node (node (node (lf 900812294652502150) (lf 138549069316126) (lf 900812294652502150) (lf 900812294652502150)) (lf 1368227) (lf 1679561) (lf 1695919)) (node (node (lf 114908697059465) (lf 131953878499386) (lf 114908697059465) (lf 114908697059465)) (lf 12685025453) (lf 13893198023) (lf 2072701)) (node (node (lf 119307280507029) (lf 136354877866086) (lf 119307280507029) (lf 119307280507029)) (lf 4094074901) (lf 66526963769429) (lf 3440961)) (node (lf 8117414155484147122316) (lf 103916399648939) (lf 123709823844560) (lf 13087408144))) (node (node (node (lf 24740957888523) (lf 868387) (lf 24740957888523) (lf 24740957888523)) (lf 56628540203047) (lf 8486430125394151096454) (lf 1085497268139327664)) (node (node (lf 10134659219) (lf 13825065027) (lf 10134659219) (lf 10134659219)) (lf 11745452199) (lf 114912858316945) (lf 3293443)) (node (lf 7969822190145161560200) (lf 31339772698647) (lf 136903762026649) (lf 3440975)) (node (lf 35736342749213) (lf 95509714816837451367415836) (lf 1892455) (lf 102264782405656)))) (node (node (node (node (lf 2617319431) (lf 10469531676) (lf 2617319431) (lf 2617319431)) (lf 106113677910173) (lf 9298023808193998979228) (lf 136904835915945)) (node (node (lf 25840603750407) (lf 11677810734) (lf 25840603750407) (lf 25840603750407)) (lf 12416524455) (lf 58829174300683) (lf 139104933028021)) (node (node (lf 1237015) (lf 126457662455886) (lf 1237015) (lf 1237015)) (lf 106114751766673) (lf 1990867) (lf 3473695)) (node (lf 12550660251) (lf 66524816023605) (lf 15101305045) (lf 3441009))) (node (node (node (lf 9740205152083657170950) (lf 105563719991326) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 123708011454617) (lf 581699) (lf 139104396091565)) (node (node (lf 113811198828687) (lf 133053121708086) (lf 113811198828687) (lf 113811198828687)) (lf 783720904639398026) (lf 15906513101) (lf 136904835801273)) (node (node (lf 10671546515) (lf 1876074) (lf 10671546515) (lf 10671546515)) (lf 133603213631667) (lf 16443482325) (lf 3277107)) (node (lf 121506572230805) (lf 136902151184553) (lf 9298167940976408625308) (lf 3219847))) (node (node (node (lf 5033517067) (lf 12215148598) (lf 5033517067) (lf 5033517067)) (lf 10773348927599370633250) (lf 1876181) (lf 1657386792527921200)) (node (node (lf 114910844559501) (lf 12885450816) (lf 114910844559501) (lf 114910844559501)) (lf 15906218125) (lf 1712209) (lf 139104664395965)) (node (node (lf 119307280507017) (lf 16643981418) (lf 119307280507017) (lf 119307280507017)) (lf 12416622771) (lf 66526963769369) (lf 3547567)) (node (lf 1288047087694594062) (lf 846779546229620890) (lf 1013430876934635680) (lf 126453501706256))) (node (node (node (lf 95118293049483) (lf 16241279011) (lf 95118293049483) (lf 95118293049483)) (lf 88859811120682653817520134) (lf 5436416009) (lf 134706483716275)) (node (node (lf 10403111059) (lf 1597541) (lf 10403111059) (lf 10403111059)) (lf 35737416622125) (lf 123709085573265) (lf 3482023)) (node (lf 32437673631771) (lf 1396146674501730326) (lf 136903761928345) (lf 3318163)) (node (lf 53328528793625) (lf 139101174472891) (lf 1612345298024710182) (lf 113259898847256))))) (node (node (node (node (node (lf 1204359) (lf 10201415704) (lf 1204359) (lf 1204359)) (lf 35736342732825) (lf 139100906021021) (lf 128108608413863)) (node (node (lf 112711552868493) (lf 16912769148) (lf 112711552868493) (lf 112711552868493)) (lf 100617059360903) (lf 14564270279) (lf 133605831098546)) (node (node (lf 14161436819) (lf 1597546) (lf 14161436819) (lf 14161436819)) (lf 62126769446957) (lf 123709085524113) (lf 3457297)) (node (lf 102815008792731) (lf 828762948696850582) (lf 120960373571738) (lf 3514795))) (node (node (node (lf 10134560903) (lf 126454307012636) (lf 10134560903) (lf 10134560903)) (lf 106113677910161) (lf 1441187618644951072) (lf 8855486620552901755048)) (node (node (lf 113809185431691) (lf 102266795671606) (lf 113809185431691) (lf 113809185431691)) (lf 15637815465) (lf 13893197963) (lf 9298262528114529304756)) (node (node (lf 30238650327047) (lf 138552290541646) (lf 30238650327047) (lf 30238650327047)) (lf 132503030800529) (lf 7852466261) (lf 3227941)) (node (lf 15944730714125) (lf 136901614297269) (lf 14832803997) (lf 3277173))) (node (node (node (lf 110511187370119) (lf 10604027934) (lf 110511187370119) (lf 110511187370119)) (lf 8265006124671624773776) (lf 1728707) (lf 1080994217999302828)) (node (node (lf 7600842271574581174406) (lf 13087752250) (lf 7600842271574581174406) (lf 7600842271574581174406)) (lf 4094042157) (lf 8707854109071898132620) (lf 136904768684216)) (node (node (lf 12282159239) (lf 16643981413) (lf 12282159239) (lf 12282159239)) (lf 8929061900174174208146) (lf 14161600663) (lf 3473719)) (node (lf 103914386137229) (lf 9150418326558640242840) (lf 1585320401323032608) (lf 86871082516496))) (node (node (node (lf 10403045515) (lf 1335363) (lf 10403045515) (lf 10403045515)) (lf 1482921) (lf 113812943986823) (lf 16175177905)) (node (node (lf 7674638256168252850316) (lf 15369502784) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 1360113478899417102) (lf 53331750412305) (lf 139104060407996)) (node (node (lf 119309428072601) (lf 136355683172466) (lf 119309428072601) (lf 119309428072601)) (lf 12416622741) (lf 16711950553) (lf 3293509)) (node (lf 87971601793174) (lf 1548349) (lf 860261) (lf 138548129792016)))) (node (node (node (node (lf 1335435) (lf 138548666662936) (lf 1335435) (lf 1335435)) (lf 53330676293661) (lf 139101174472877) (lf 15503777959)) (node (node (lf 918828892453707914) (lf 11677491246) (lf 918828892453707914) (lf 918828892453707914)) (lf 8486322021408760414342) (lf 15638077641) (lf 112434676543674628493180980)) (node (node (lf 46731190542357) (lf 16241942642) (lf 46731190542357) (lf 46731190542357)) (lf 97318524526737) (lf 8855378520966094717072) (lf 3490073)) (node (lf 102814874558603) (lf 101167352037526) (lf 14094516378) (lf 3457383))) (node (node (node (lf 13355835527) (lf 136349911810076) (lf 13355835527) (lf 13355835527)) (lf 106113677893785) (lf 106115288670369) (lf 7315742795)) (node (node (lf 96217938927759) (lf 113261912113206) (lf 96217938927759) (lf 96217938927759)) (lf 8560118009301034123400) (lf 5436448781) (lf 1693419988130267224)) (node (node (lf 87421443301511) (lf 131956428636256) (lf 87421443301511) (lf 87421443301511)) (lf 1466419) (lf 14564368595) (lf 3211559)) (node (lf 85835946946058649289785356) (lf 101717107875993) (lf 139103322218709) (lf 3375481))) (node (node (node (lf 110512261243017) (lf 131951999451166) (lf 110512261243017) (lf 110512261243017)) (lf 352291) (lf 1646787) (lf 1974447)) (node (node (lf 97316511015053) (lf 15369453626) (lf 97316511015053) (lf 97316511015053)) (lf 12684992683) (lf 1504246261309030414) (lf 942187)) (node (node (lf 84628054252200188107210760) (lf 15435907174) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 4094107701) (lf 14497136790) (lf 3350935)) (node (lf 8117288054694580748428) (lf 4094124059) (lf 123709890961569) (lf 102264245534736))) (node (node (node (lf 13624369291) (lf 1335397) (lf 13624369291) (lf 13624369291)) (lf 1876149) (lf 15503843527) (lf 132507057856721)) (node (node (lf 3422724115) (lf 133053792796736) (lf 3422724115) (lf 3422724115)) (lf 11879702699) (lf 62128917192777) (lf 3195139)) (node (lf 7969822190145161576596) (lf 16443154581) (lf 16711884953) (lf 3342663)) (node (lf 1318945) (lf 35738221912093) (lf 1908965) (lf 10939990040)))) (node (node (node (node (lf 873787397950750854) (lf 100066027552796) (lf 873787397950750854) (lf 873787397950750854)) (lf 53330676293649) (lf 7084401006900703232156) (lf 66528037642313)) (node (node (lf 43433863553039) (lf 11677769774) (lf 43433863553039) (lf 43433863553039)) (lf 3825606697) (lf 15638012041) (lf 139104664576213)) (node (node (lf 117108525703317) (lf 16913031292) (lf 117108525703317) (lf 117108525703317)) (lf 106114751783057) (lf 16309199059) (lf 3359007)) (node (lf 10671579283) (lf 66524816023607) (lf 68725987057741) (lf 3342701))) (node (node (node (lf 7305658333200028598407) (lf 95668115193886) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 123708011454621) (lf 106115489988768) (lf 68727060930667)) (node (node (lf 113811198697611) (lf 126456051843126) (lf 113811198697611) (lf 113811198697611)) (lf 96218878664843) (lf 15906480331) (lf 136905641238745)) (node (node (lf 10268893319) (lf 15435874405) (lf 10268893319) (lf 10268893319)) (lf 102816485367955) (lf 14832836821) (lf 3457327)) (node (lf 121506840682651) (lf 136902151184565) (lf 139103322218653) (lf 3506553))) (node (node (node (lf 1138699) (lf 11677319203) (lf 1138699) (lf 1138699)) (lf 1400995) (lf 1745097) (lf 131956832059566)) (node (node (lf 114910844559503) (lf 133053390143546) (lf 114910844559503) (lf 114910844559503)) (lf 15906250925) (lf 13893197967) (lf 8389566557)) (node (node (lf 101715631349911) (lf 138553901154406) (lf 101715631349911) (lf 101715631349911)) (lf 7852236853) (lf 53332287332377) (lf 3473729)) (node (lf 8117414157133615890572) (lf 103916399648923) (lf 123709823844512) (lf 113259361976336))) (node (node (node (lf 42333143965709) (lf 1335402) (lf 42333143965709) (lf 42333143965709)) (lf 56628003266567) (lf 1646665) (lf 1990771)) (node (node (lf 10403094675) (lf 13826023502) (lf 10403094675) (lf 10403094675)) (lf 11745452175) (lf 123709085573321) (lf 3326211)) (node (lf 1269787) (lf 30239992635415) (lf 136904298930377) (lf 3457359)) (node (lf 53328528793629) (lf 106115557187765) (lf 1612345848116297798) (lf 105563317338136)))) (node (node (node (node (lf 2617368583) (lf 13087506460) (lf 2617368583) (lf 2617368583)) (lf 123705863954589) (lf 1581121) (lf 136905372803273)) (node (node (lf 43432789794823) (lf 131953073193006) (lf 43432789794823) (lf 43432789794823)) (lf 11342766217) (lf 12175328511995280900106) (lf 136905641074869)) (node (node (lf 17044108140563) (lf 13825294414) (lf 17044108140563) (lf 17044108140563)) (lf 132504104607917) (lf 1728659) (lf 3490079)) (node (lf 12550627475) (lf 66524816023593) (lf 15101305037) (lf 3457393))) (node (node (node (lf 84122371432583) (lf 10603749406) (lf 84122371432583) (lf 84122371432583)) (lf 123708011454609) (lf 614467) (lf 132507057627309)) (node (node (lf 6420178585566483398790) (lf 136351656640566) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 837764100167843978) (lf 14027432077) (lf 136905574121688)) (node (node (lf 12282159251) (lf 16107044965) (lf 12282159251) (lf 12282159251)) (lf 133602945163411) (lf 14832803989) (lf 3309875)) (node (lf 103914386186381) (lf 136902151184537) (lf 1843297) (lf 3416479))) (node (node (node (lf 9597722763) (lf 12482723875) (lf 9597722763) (lf 9597722763)) (lf 1384611) (lf 1026937276964864194) (lf 1657386792527724592)) (node (node (lf 114910844690577) (lf 13087801408) (lf 114910844690577) (lf 114910844690577)) (lf 8707709976289488486540) (lf 53331750412365) (lf 139104127525053)) (node (node (lf 119309428007063) (lf 16912449642) (lf 119309428007063) (lf 119309428007063)) (lf 12685058227) (lf 15101272277) (lf 3178821)) (node (lf 1288047087694561294) (lf 103366643826858) (lf 1859683) (lf 9664544784))) (node (node (node (lf 112710479093899) (lf 16241680498) (lf 112710479093899) (lf 112710479093899)) (lf 100617059377319) (lf 7047159881) (lf 134706483585203)) (node (node (lf 12013723795) (lf 1876163) (lf 12013723795) (lf 12013723795)) (lf 35737416622121) (lf 132506252353741) (lf 3514795)) (node (lf 32437673615371) (lf 1396146124410372118) (lf 9150593986187708924056) (lf 3375457)) (node (lf 35736342749201) (lf 103916399665309) (lf 15638257891) (lf 123155503644696))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x22524b6c51d0a91 0x18e24b7c7d9060a 0xc2c44649718bd2 0xc0c3e84973860a) (w 0x132a4b9c9730f96 0x94c2fc497589ca 0x123422f4253849a 0x25e64b9866092ef)) (q (w 0x1e2a4bdc09305cd 0x1f0438b478b8f82 0x76c4bec7510e2f 0x1cd63d9873492ff) (w 0x260649586151265 0x20224c1c7c10ea1 0x26164b1892f0aba 0x1ed24c3c069017d))) (q (q (w 0x1e3e3c786b10dfa 0x1d623adc7010eb5 0x1ed638f84270dfe 0x1ec24c4c17707c1) (w 0x26363aa898b8f66 0x1ecc3ce498f8d62 0x12342bf479d8f62 0x264e2b6845e9323)) (q (w 0x1eba4cac7c10e65 0x1ecc3c049978e2e 0x266e2e489998f62 0x80c2e4499d8d66) (w 0x268630a86ae933f 0x77c4d1c7170efd 0x269e3e087ae934b 0x1ec637d87b10d65)))) (q (q (q (w 0x1eba4d4c7c10efd 0x18544d085f70f16 0x254427887dc9357 0x1d9c3be872a92a3) (w 0xa741c549ad84ba 0x260e4c18732935f 0x17e24d3c9a70e85 0x14742c245f98f1e)) (q (w 0x26c625989768f1f 0x117a4d9c7c10f35 0xe2a27ac4f509f2 0x40c34349b5867e) (w 0x26e64cc86b2936f 0x1e52390c7010e41 0x18e439387958f5a 0x18e43ca87628e4f))) (q (q (w 0x9d41724639889a 0x1e5618184268ec7 0x26ee39b87a10e39 0x153a4dec12f03d5) (w 0x18544bc49bf826e 0x270615982e692f3 0x270e10181ff0fb1 0x109c2e486ad0cc1)) (q (w 0x1ab63a8877f0f36 0x271612c8341002d 0xde24e3c14503d9 0xda435449c9872e) (w 0x1214246854e9397 0x1ad43ce865c939b 0x273e4dd81dc8f3b 0xf9c4c449d185d6))))) (q (q (q (q (w 0x1d4438e842303ba 0x1ccc39b87030dfa 0x7f409181de8e07 0x26261ae83428e67) (w 0x274e16782d30dc5 0x74a4eac22b03d5 0x14bc4d849d78822 0x162c2c485d70bb2)) (q (w 0x276e2b786c693b3 0x14744eec6910d09 0x10944be81de93bf 0x278e1da827093c3) (w 0x79a4f2c5790bb5 0x4cc0f549e78266 0x27ae4f3883693d3 0x5a4f6c0bd03d1))) (q (q (w 0x221c48b88a50166 0x4cc2b6816c93df 0x27ce3c3878493e3 0x1e843bb49f58eb2) (w 0x27de19284388eef 0x1de24fcc5050bb5 0x27ee39c87798f0e 0x171a37dc6fb0e89)) (q (w 0x64400b49fd9346 0x64c4638861031a 0x221c48b801693ff 0x237c43180169403) (w 0x21b447d801690c7 0x231c430801690db 0x16bc27b845e90c3 0x231e2eb85db0b66)))) (q (q (q (w 0x1762501c5690bad 0x15cc22f85b309e6 0x117a502c8c70af2 0x10da503c5b30b5e) (w 0x282620786e705ae 0x162a4f1c3bb13c5 0x264a505c5a90942 0x16844ec49938ac6)) (q (w 0x1cde37e8736941b 0x279a507c75705d2 0x13cc22f4a118446 0x4400a81a29427) (w 0x21c64388016942b 0x285e22284470b09 0xdf250cc7c10e85 0x26343594a1b934e))) (q (q (w 0x287e50c8750943b 0x1bfc3a44a2186fa 0x289638f837d1447 0x289e2f885f30dc1) (w 0x1e92514c6fb0e35 0xdfa515c6610e02 0x5a511c71f1446 0x1cea42ec8ad10ba)) (q (w 0xc3421b47018e02 0x117a517c40f145b 0x1bfc38f4a318b52 0x1c7e2b786c28dff) (w 0xa841384a338d22 0x238c1cb8932946b 0x2d40f44a379162 0x221c4f14a398332)))))) (q (q (q (q (q (w 0x28ee1fc83fd129a 0x221c452830d04e1 0x1bcc39e4a3d929a 0x2292379c7290662) (w 0x113251eca3d0622 0x9641ef4a3f8ebe 0x17cc3714a4184ae 0x29044f18a438be2)) (q (w 0x2534443827093c7 0xed41dd89e3110f 0x97437c872c93c7 0x11341a889ac8df3) (w 0x1cb605981e886a3 0x6544d6c12903cd 0x291634886c29483 0xfe421982cd07bd))) (q (q (w 0x17cc34a8a34948f 0x28d612a86c30d8e 0x17b4524c5f30d05 0x29361fe83e09497) (w 0x1532527c9f50849 0x9641c84a518a3e 0x2cc0f64a5384aa 0x111c2a84a558332)) (q (w 0x2f40f64a578886 0x296e18c843294b3 0x1a0a393c72704b9 0x283c2124a5d8d22) (w 0x29860cb81e694bf 0x1dfc3e0c7c10ee5 0x299634886be94c7 0x1d12533c7770e39)))) (q (q (q (w 0xc7c21b47358e6a 0x46a534c40f0e8b 0x72e1b5853f0396 0x1ecc3ba4a6b81ea) (w 0x3dc0dd811a94db 0x29c6253858494df 0x1b34428833d1075 0x209a539c8550d92)) (q (w 0x17ea413c8d107d2 0x1ed40ef45fb8c2a 0x216444880168f6b 0x295c529801694eb) (w 0x14fc0de811a94a7 0x21ac00b41bd81ee 0xd8408d486b91ee 0x29e62d581ce94ef))) (q (q (w 0x29ee2f685f30d01 0x29f617489bb03bd 0x29fe2b185190a99 0xf7a540c2550519) (w 0x1b02541c3f70666 0xe2a542c5ef0be6 0x1e7a543c12b0676 0x9ac1e34a898dfa)) (q (w 0xc042134a8b84ca 0x2a3e2a9854a951b 0x4cc10cc21903cd 0x99413583c49523) (w 0x2a5623880369527 0x2a5e22184470a95 0x117a54cc9930a95 0xcbc1ef4a9b8a2a))))) (q (q (q (q (w 0x26642e54a9d8562 0x50c09e80168b97 0xd741b283e0953f 0x1eee3dd86ea9543) (w 0x1c8e12e80030e46 0x1092551c55d0d65 0xa552c2e71306 0x21b2375c6ed0dd6)) (q (w 0xf9c21146ed832e 0xe541cb880c954f 0x2aae0ce85889553 0x2a8a556c3990d65) (w 0x15742e58aa38732 0x2abe13a85fc8b97 0x21b2558c0bb03d5 0xc143304ab38286))) (q (q (w 0x26cc3b94ab589e2 0x1bf637e87568ee7 0x26ce14d82a51529 0x1b9237ec6fd0f3d) (w 0x20f23cfc68907ce 0xe5c4894ab7872e 0x16945184ab991be 0x79a55dc5851463)) (q (w 0x14e43524abd8202 0x2b0650f837a957f 0x4b42a54ac38846 0x1f62562c0151326) (w 0x1622563c8450126 0x11945184ac9833e 0x1b9c1b686e09597 0x1b841b686a4959b)))) (q (q (q (w 0xea42194acf8dce 0x2b4e19180e095a3 0x1b9a339c6730c8d 0x111c2c74ad58a7a) (w 0x1a243594ad7888a 0x2b6e11581e695b3 0x1b9256ec4fb0ba9 0xc043f04adf87fa)) (q (w 0x2b861708303113e 0x117a571c39911e1 0x15442a684650abe 0x1594232854e95cb) (w 0x2ba628e858e95cf 0x2a02575c7b30f19 0x167c22f49af935e 0x286e50d86b095db))) (q (q (w 0x2bbe01880350aa1 0x136a578c53708bd 0x1532579c02d006a 0x128422f4af5890e) (w 0x2be60cb81ec95ef 0x117a57dc53908bd 0x117a57ec539092a 0x154257fc55f0aca)) (q (w 0x121422f4b0188e2 0x2c0e2ea854f0966 0xf22582c57708bd 0xda43534b0784ca) (w 0x2bb2584c6bf0d8e 0xa8c1e14b0b8b3a 0x1b0c1558626961b 0xa9c3634b0f8d7e))))))) (q (q (q (q (q (q (w 0x2c4e34486b09623 0x1cea509c4f71425 0xa74540473b9456 0x2c564d783909457) (w 0x1fbe3fd87ef002d 0x10da269c4d30a91 0x1d7a58bc43906ca 0x1d7e22680030f76)) (q (w 0x43c085803b0072 0xe6102814d029e 0x26241a1835f0869 0x42e32985e08077) (w 0x1eee36e836d0d51 0x1f603e840d0399 0x2c662a685310bad 0xf1a12fc25f002d))) (q (q (w 0xf1e21b84350546 0x7a258dc50508bd 0xcf41c84b1d8146 0x176c25d85d6963f) (w 0xe4c30986c09643 0x2c9619e83e49647 0x99c1d1828d0711 0x2c9e1fc83e2851b)) (q (w 0x2ca621c82d50869 0x2cae2ec848d0bad 0x1afa596c5390dc1 0x8a40f44b2f8c4a) (w 0x17b42f04b318146 0x9a4026845e8bc3 0x293e52785c4809b 0x1622599c4f10b91)))) (q (q (q (w 0x1e1c3d14b358a3a 0x2ce628e854c966f 0x1a024dfc993137d 0x146c2c48b3b8a7a) (w 0x2cfe2d18588967b 0x1b0a5a0c5a10dc9 0x15425a1c6bf0556 0x287c2134af595ea)) (q (w 0x9725a3c37b168b 0x268c2e246f38de6 0x5dc2c881db1693 0x14745748b4b8b0a) (w 0x163c25a8588969b 0x40c1eb81a2969f 0x2d4e19e868696a3 0x2d5611f85010bb1))) (q (q (w 0x16242c2806f0951 0xdec51481de96af 0x2d6e1f9842296b3 0x2d761b1867f0d49) (w 0x143a50eca1d0845 0x115c2ea85d7046a 0x13043244b5f88b6 0x2d860ce83e08c93)) (q (w 0x117a5b1c22f0869 0x2c125b2c5790ae6 0x13fc58d45718ae2 0xd8c1b683de960b) (w 0x2d9e4d185c89637 0x2da604a84e703ba 0x18542ae899b0d69 0x1f0c0f987e89337))))) (q (q (q (q (w 0x2db6237855096d7 0x1e125b7c22103d5 0xcf43414785966e 0x2dc60c481e8966f) (w 0x78e051822103c5 0x17245b9ca630995 0x2dde1f383e296eb 0x196a5bccb6703b5)) (q (w 0x61440a4b7b89ca 0x2df60fe8209106e 0x17125bfc4e30b91 0xc8c21c4b818aba) (w 0x2e1614d8a809707 0x1fc25c3c4110869 0xe4c50e4b8983fa 0x2e361d7838e9717))) (q (q (w 0xfec5b14b8f8506 0x1da63b4844c9723 0x1d0a5c9c03f02d5 0x268c0ed47439352) (w 0x1e243ad8b5a9353 0x1d2e3ae874a96b7 0x2e562a480330a99 0x2e5e32d87850b81)) (q (w 0x10ca020c04101c9 0x154c3634b99864a 0x2e5423a85489737 0x1f2c0588836973b) (w 0x2e864d181dc973f 0x2e8e01a8033071d 0x197a5d2c3b10d8d 0x154c2e24ba789ca)))) (q (q (q (w 0x2eae2b385d49753 0x15325d6c5530ba9 0xc45404baf8aa6 0x16125d8c3890716) (w 0x17525d9c4c1096e 0x1ea25dac4c1097a 0x113434787670efa 0x17de30a85f68f53)) (q (w 0xe2a5dbc3a90711 0x186435f4bb98202 0x2ef634886e09777 0x4b45c4cb89106d) (w 0x224442c8017153e 0x2f061508626977f 0x15242a881390afd 0x1d9e3b3844c9787))) (q (q (w 0x1a0434383630d51 0x2c861158b20978b 0xcf409c83ab0715 0x18e61658638978f) (w 0x2e7a5e4c9990d5d 0x1fc25cfc203042e 0x154c2ae854d025a 0x60c05480169797)) (q (w 0x1f2c0c28a9f03d6 0x85c4f58837102a 0x21640f78203041e 0x298c2e348599122) (w 0x2545e6c4cd153f 0x16125e7c4e70402 0x6842c74bd18a6e 0x2f562d286e097a7)))))) (q (q (q (q (q (w 0x227a5adcb5b0b89 0x1e325ebc89b0bee 0x227c5eb897514da 0x29b62d786e08f1b) (w 0xfec1f04bd78d2e 0x2f6e07f81e697b3 0x15225eeca070dc1 0xe8450e4bdf88de)) (q (w 0x2f8e04a81dc97c3 0x109a5f2c461099d 0xeb43614be7872a 0x3e607c8a7697d3) (w 0xd1a2f0c25b0bc1 0x17cc350434784b2 0x1a962f986a48d43 0x178a353c5f30d4d))) (q (q (w 0x9641a245e384b6 0xafe12b82be868b 0xa3a15ec2570579 0x9641a4428f84aa) (w 0x11d622184748693 0xd0a351c5f30d45 0x17cc4e5434384b2 0x1aa62f986a89397)) (q (w 0x191a160c2570581 0x111425446478be2 0x26c622289b08953 0x18aa313c5ef0c4d) (w 0x17c4321462b8bde 0x19162f886448c87 0x2622314c5ef0c51 0x17cc57e498984b2)))) (q (q (q (w 0x2afe2f98abe94ef 0x2d72085c25b0215 0x14f43dd4afd8be6 0x1a3e2f5868e8f77) (w 0x127a231c43d08c5 0x944198449f887e 0x9f6126827c8663 0x29fa13dc24d04f5)) (q (w 0x17c43394a7f825a 0x2d7609a8b8e8ce7 0xea4f1ca3b13c5 0x98c146403b84b2) (w 0x2d7e2d88b5e851b 0xa572ca5715c9 0x1bdc00146f58dea 0x1bbe37780028def))) (q (q (w 0x972001c6f10005 0x1ca412e46f18e4a 0x976395825c8e4b 0x11321adc74106b5) (w 0x1d9422647298ec2 0x1c563df8714889b 0xd6a386c7b30e19 0x1e84383435b8f66)) (q (w 0x1c3e3c3870e8e0f 0x1c42384c75d0e11 0x1ef437747118eba 0x1bc63de86f08ddf) (w 0xa394c7bd0e51 0x1e6439240038f5a 0x11363cc844c8e4b 0x1db2382c77d0e09))))) (q (q (q (q (w 0x1df437a472b8efa 0x1d063be87668deb 0x1cc2385c74f0e15 0x1d3c37b47318e9e) (w 0x95612a80168def 0x5a131c263002d 0x92c00b425b84b6 0x95e12b80168497)) (q (w 0x5a12cc259002d 0x219c00b426184c2 0x1d7643780168e9f 0x5a3b0c835002d) (w 0x21fc00b476590e6 0x1db643d80168ecf 0x5a3bec813002d 0x21dc00b47879106))) (q (q (w 0x5e3e480168f33 0x9c2004c00904e1 0x4c138400f801e 0x9c643482708027) (w 0x17823d0c8ff10e1 0x17b42f147ad8892 0x42e2f6810a8bc7 0x1eea3d9c53315f9)) (q (w 0x112412d47bb8be6 0x92e432824a84b7 0x1d723a7c43b0e9d 0x23fc138475d91fa) (w 0x19ce25e867284e3 0x1d923b0c8410ec1 0x243c3b347659206 0x1db6485876c8ecf)))) (q (q (q (w 0x1e1a3bec81f0ef9 0x241c3cc47879226 0x5e3ea80168f33 0x15323dec20116d1) (w 0x2e5412c47bf81fe 0x16145ab8539094e 0x167434386810206 0x226422f851b167a)) (q (w 0x9623e4c8910bc2 0xaf2409c00f0012 0x40458a483580da 0xb3c15e4865800e) (w 0x21a61f283e110cf 0x1cfa437c00d020a 0x2f843f846f58dea 0x68c1158225111a))) (q (q (w 0x1b9c1f383d7036a 0x40c44c88a3178a 0x7bc34086890d0e 0x17642ea85531756) (w 0x161425284b70966 0x116c44885e1169e 0x1cfe3e4851d0b3e 0x1a1a3e4c5311675)) (q (w 0x772438c6830a66 0x21de268887394ce 0x117c2af86090a91 0x21ee39f88911132) (w 0x1a0434b86cb1149 0x224444c845f10f6 0xb6c323487b913a 0x220e536887f8dca)))))))) (q (q (q (q (q (q (q (w 0x226422f851710f5 0xfc437c487b9122 0x23f6206843687e3 0x227a47fca890cbd) (w 0xdac08c4a6d8c96 0x79c0e781d301ea 0x2cee11a85d895fb 0xaf25b4c5b50a02)) (q (w 0x19444494b8f80d2 0x109c4c686b497c3 0x4c0048a74931b 0x21cc2664beb801e) (w 0x2fb604a84e910e7 0x167c3c74bef83f2 0xff43734bf18966 0x2fd6259878e97e7))) (q (q (w 0x29b25f8cbf110f5 0x126c250889317de 0x14745a7858502ee 0x8f43e588370fe2) (w 0x176439f8b550456 0x1b2c44e473f8b3e 0x4fc0a38a7494db 0x29b653688a497df)) (q (w 0x1b9c34483e71439 0xe8425b8a6d17ba 0x15a428e87f10b0a 0x7bc2a9873f111a) (w 0x226444885d90baa 0x2fc4451887b0b3e 0x2fc614d83888e7f 0x2fde2cf8bf51755)))) (q (q (q (w 0x154239fc87b0e7e 0x167422f487b88e6 0x2faa5fcc8911132 0x2fee44c83b7077a) (w 0x2ff632d87730995 0x1b925ffc5330dc9 0x1e7c3594c01880e 0x300e3d7879f8846)) (q (w 0x2e72602c0a903d5 0x3f453a4c078a2a 0x1624037854d172a 0x117c28a8c098b0a) (w 0x157c5fc88911132 0x2fe6448889908be 0xcb2605c22513d1 0x303621c843505aa))) (q (q (w 0x10da607c55f0bad 0x1b82608c31f07f2 0x304e34d887f90fe 0x198260ac69b0dc1) (w 0x1b1a60bc4270dfa 0xea41964c19875a 0x219608388649837 0x2d8a60ec36d0d49)) (q (w 0xbc2a84c1f8756 0x1b8460e86e69843 0x2fae44c8bea983b 0x1532010c02108c5) (w 0x16ec22f4c238266 0x14dc59645b98b72 0x8542114b2d983a 0x85442c87f0984b))))) (q (q (q (q (w 0x309e208843690b3 0x20542088329086d 0x84c104888d0f96 0x2faa614c1ef042a) (w 0x153a615c3bb076a 0x842654c2d8266 0x4cc0f24021899a 0x1ad41a9868e985f)) (q (w 0x30ce28b86809863 0x1a5c6194c358a72 0x30c661886ae9867 0x1a0a61bc1390a9d) (w 0x12dc2544c398d32 0x30f61918bea9877 0x282421a84390816 0x83c106888d0f96))) (q (q (w 0x10240074c3f83de 0x11cc09b85509883 0x311625c80e29887 0x30fc4468c2b0fe1) (w 0x2e22615c20f0412 0x2e265df8143026e 0x18e243dc14710f5 0x185432d86610962)) (q (w 0x2efe28e8c088c73 0x302621189f50b89 0xaf261fc0f902e1 0xf8a623c3e5080a) (w 0x26e42e04c4987fa 0x1a241c484e50726 0x192c342860b113e 0xf824dcc33d16a6)))) (q (q (q (w 0xdb43544c4b8326 0x313e08e8550989b 0xd12628c4730a9d 0xf941f18c5386be) (w 0x315e235854e98ab 0x316645086cf1139 0x1b9a62dc6d31139 0x17843438c5d87ae)) (q (w 0x15fc09b855108e6 0x115422d84b7114a 0x29d444e8b570d96 0x1bc62d888b033e) (w 0x14745df85890b0a 0x16fc264889118b2 0x25c42258c3098bf 0xd4c37c87970f56))) (q (q (w 0x268435a82cb052e 0x1e04544898b0cc2 0x18542e08b970f06 0xd4e4fe81da8597) (w 0xcf4444839906f5 0x192c2f0444b865e 0x1e243a5844b0d0e 0x4743f88c290b8a)) (q (w 0x22442a485510ada 0x1c41f147978b22 0x271436e81a115d2 0x11a42f086870d02) (w 0x1e5a4b8c51d08d6 0x28c44b885490aa6 0x228c44c889114da 0x26e444447978a3a)))))) (q (q (q (q (q (w 0x1a244d085cb1136 0x1d2c4c5844b0d0a 0x1fc43c487810412 0x154c2b6811d0b82) (w 0x13942c885490aa2 0x18bc316878c8897 0x215c44b82cb172e 0x227c44d861509ca)) (q (w 0x2ff4316889c8597 0x684574849b0f1a 0x18541658bcb14ea 0x118423584691136) (w 0x28c42d688150896 0x227c2728a6d0daa 0x316433b851d0f2e 0x317c2c88c5b1116))) (q (q (w 0xb2e45188991122 0x112e34c83390d05 0x4222e5c18f07c5 0x40c1c5462d8226) (w 0x1e5e58285d88f1b 0x5d242bc10710dd 0x21be21a817314d6 0x228244bcc0f0f2d)) (q (w 0x1782452c8a50d92 0x14745e2854908d2 0x159422b88991122 0xb2c44a88a50e7e) (w 0x25c619e8388914b 0x5cc0ba80f50235 0x15945df8c5881eb 0xb2c44a8c590e7e)))) (q (q (q (w 0x1cfe2b2873e9373 0x26e2535c09b0e45 0xb2c44a88a50b42 0x16ac2d3845e8597) (w 0x28c10987ca914b 0x27ac0f48b890fe2 0x26e60f7883703ce 0x1b824f5c3ad0865)) (q (w 0xd741a34b978c76 0xa2c5e5c391071e 0x28244464bfd8282 0x2f92614cc2b041e) (w 0x30ae0f6854f0122 0x30c62b5856108bd 0x117a62dc14718a1 0x25da2bac57d0aea))) (q (q (w 0x1b0a2bec5370976 0xefc36349778d4e 0x31860c6858898bf 0x318e34e83a70d81) (w 0x1b92632c4050dcd 0x392633c69d0802 0x40c1a24c69811e 0x28c2635c3df07c6)) (q (w 0xcec1c84c6d8ad6 0x1a9a638c13f18df 0x18745d24c7386da 0x31de024817298eb) (w 0x2fe622b845b17f1 0x31e625984b51755 0x31ee31382670d4d 0x1a1a63ec4890a91))))) (q (q (q (q (w 0xc8433a4c7f8a46 0xb6c372463f8c7e 0x320e09181da9903 0x30c2642c5a91779) (w 0xf82643c51d1766 0x31f45184c89867a 0x22644488bbf0a3a 0x30c46438c8498fb)) (q (w 0x22644488a6d190b 0x1afa643c2cb18b2 0x3164643869118fa 0x1b8a165c2cb14da) (w 0xfe42194c7d8c7a 0x322e19e8bb0990f 0x7a2646c0050291 0x189a647c0b10436))) (q (q (w 0x2e240f54c91854e 0x26e43e58b7d0162 0x7bc0fe8213106e 0x115c34d8b0e9373) (w 0x2e26299845e96fb 0x324e31086191501 0x117a5f0c2cb17c1 0x305422f4c139826)) (q (w 0xe4c3624c159462 0x32561b683e08d8b 0x162a64bc7850cbd 0x1ecc3744c99914a) (w 0x26664cc85c49937 0x327618383090df1 0x10d264fc2330869 0x14743404ca1875a)))) (q (q (q (w 0x224432885e11947 0x29b434882cb1126 0x2bc2652cc591146 0x26e45a64ca7896a) (w 0x5143f884a7106e 0xb2c449813917de 0xc744f14b4d823a 0x2fbe1fe8435086e)) (q (w 0x13c43f8888d0f96 0x17040f789b910b2 0x1edc44589f30b8a 0x1a0434489a10da6) (w 0x224428e889d0bc2 0x1b5444f82cb1126 0x32945368be11136 0x153242ccc59112a))) (q (q (w 0x1a02445c521027e 0x227628b889b8d26 0x227e19e89af163d 0x26be291819f0b1d) (w 0x22444b68acb177d 0x21642a98a6d1132 0x216662c82cb1126 0x21624dcc5210a99)) (q (w 0x216616588930c9a 0x14a565c35f0685 0x148c6304be181a6 0x329625b86e698c3) (w 0x32a608280fd16d9 0x30725e4cbc90b91 0x1b1a655c45b0c76 0x117a656c61d0782))))))) (q (q (q (q (q (q (w 0x116c3234caf897a 0x76c4cb8aa29963 0x4745a688371112 0x119453a85510286) (w 0x1a1c2bf86890206 0x19442f08c330d02 0x12840bb89930fe2 0x161453885891146)) (q (w 0x2efc28e8553190a 0x164444a88991122 0x224c5368c5910b2 0x1e1433045e18596) (w 0x2d362788b33132f 0x2d8c21b83bb0659 0x1fc44468a090822 0x1f2e3e58213042e))) (q (q (w 0x30a25dfc9931859 0xda461e4c2983de 0x282421a84370dca 0x2e7c4de4c2d8822) (w 0x323c0c1818514ea 0x85410187f1106e 0x20540f78c2d111a 0x30a440a87cb1852)) (q (w 0x17840f78a6d0c9a 0x224c44a88590b22 0x14842a445e18596 0x4b40b647cb88ca) (w 0x20de09d81e6902b 0x176a42cc4090399 0x11942a4488d95fe 0x1cfc62c48958a3a)))) (q (q (q (w 0x284c53685a10baa 0xb2c44985e117f2 0x1b0a165c8991122 0x18ec61845e18d3a) (w 0x2fac34e86c08e7f 0x224e18f832517f6 0x2266370857d0d7d 0x176c2ec8577140d)) (q (w 0x26f60918b588aef 0x281a536c6990dc9 0x13cc2b84a758aca 0x2fae1de86c6973f) (w 0x1b8a56ec5a115b9 0x14e43534bf985ae 0x2cca614c6c117f7 0x1722616c4f1192e))) (q (q (w 0x4c40f54997932e 0x316605881ea987b 0x325e018810104a9 0x153a659c14303d9) (w 0xaec1f14cb588e2 0x12bc2948350996f 0x6cc0d882970592 0x6ce0c1885c8363)) (q (w 0xa5e366819d114d 0x22fa164c59b16b5 0x121c51843518742 0x14a60368256895f) (w 0x229a0d9c1850365 0xe846044b5b8d9a 0x260c1734cb98aba 0x16d42d8845e9977))))) (q (q (q (q (w 0x32fe0ce858e997b 0x33061f1835f07c9 0x22d4009800f10b9 0x33160c983e29987) (w 0x330a663c4b715fd 0x101c1f14cc38012 0x332e1af86e49993 0x1612576c53715d9)) (q (w 0x7a2666c58b020a 0x16442e24ccf843e 0x334e19c83de99a3 0x330a531ca630999) (w 0x13f42ec4cc3916a 0x335e1dd843899ab 0xed421a4cd98646 0x337618e88fc99b7))) (q (q (w 0x10d266fc34107c1 0x10246614ce18812 0x18544c64ce3881a 0xb5c373498d8606) (w 0x262c4d04ce585aa 0x21744e28c7e99cf 0x89c21c4ce9915a 0xed41dd8cc299d7)) (q (w 0x232c19e893099db 0x2042677c6cd0d92 0x2b426d4cf1841a 0x28c42c44cf388e2) (w 0x2c2463d8b0e99eb 0x31ee1b183449613 0x33de07f802b04b1 0x2be239dc73b05d1)))) (q (q (q (w 0xd7c20e4af9827a 0xf9267dc2d519f3 0x28842134cfd870a 0x33fe07f82589443) (w 0x1a1c34083630685 0x340e1d9838a9a03 0x29824dbc521136d 0x121c23a4d05827a)) (q (w 0x34262a8854d1a0f 0x14743434d0b8a3e 0x1a041b186869a1b 0xb0c3914d0f8a3a) (w 0x344628e8d008587 0xe3a689c2bb18a9 0xe545104d158512 0x2c04297854e9443))) (q (q (w 0x66c3764d1788e2 0x346609e81e68ddb 0x1fba4d3c9a706f5 0x66c0f44d1b827a) (w 0x347e234845e9a3b 0x99c14e83470715 0x1f3a690cbcb1502 0x2a144a44d23860a)) (q (w 0x349e1b186e29a4b 0xb925f3c30317cd 0xc7c64349839306 0x124c244854e9a53) (w 0x1d4450c83789a57 0xd9421583c29a5b 0x31ca1e1c6c31686 0xbc6834d2f8dba)))))) (q (q (q (q (q (w 0x219a683c5510a9a 0x2f2a433c3e100d2 0xb02698cd21005a 0x1adc3704d3380d2) (w 0x28c42c584b7183a 0x178c3088d2b08be 0x3144017802d14ae 0x6242d6858a9a6b)) (q (w 0x311e62383e09a6f 0x10cc37182d70c8d 0xe240a08cfe9a73 0x9d44954d3b871e) (w 0x117c28d8cf49a7b 0x16945ff8cf49a7f 0x1b9a5ffcad708ae 0x1a4459b4d418c82))) (q (q (w 0x25c05087c69a87 0x210c04987d69a8b 0x13a43304d479a8a 0x34f669e88b09a93) (w 0x298e2728a630b91 0x238c41e82010fa1 0x35360c381e69a97 0x2324421817d1041)) (q (w 0x213c0be882a9a9f 0x166c2e24d5191aa 0x355609187b49aa7 0x20f26abc4e50999) (w 0x23ba6acc8e10142 0x1d9a6adc7e3062e 0x35764a2800f0012 0x357e188830d0011)))) (q (q (q (w 0x3586188830d1025 0x21826b1c2cf057d 0x3596467800f0012 0x26b26b3c19d07c9) (w 0x194c14749ad832e 0x19545ab428f85f2 0x35960098d649ad3 0x2124004800f0ec1)) (q (w 0xe426b5c8490026 0x272a6b6c287026a 0x218a6b7c68310e2 0x6540f64d718172) (w 0x2cc6b84d738252 0x308c0b381ea9ae3 0x26664cc86b29aeb 0x35de0ca819910c5))) (q (q (w 0x1a126bcc36507bd 0x8846024d7b820a 0x35fe2028c6a9afb 0x163c5a780bd0951) (w 0x2b5656a86a49b03 0x191a6c1c04702d9 0xaf42608d858c9e 0x361e4e986e50dc6)) (q (w 0xb4c323864f0579 0x361c22d853d0dce 0x320664086e09b13 0xe426c5c7b30b02) (w 0x147c2c44d8d8206 0x35e61ae8d789b1f 0x3646151829d05f1 0x248256acad50d45))))) (q (q (q (q (w 0x21b26c9c4e709e2 0x36564658199032a 0x14746bac1311ae9 0x1c6b680b9068e) (w 0x42c3414d6d874a 0x18a669586289b2f 0x366610984f11335 0x34226cdc7c10999)) (q (w 0x2bbc17c4d9d8ca6 0x36860c18d189b3f 0x16d42ec84bf03ad 0x36962908d089b47) (w 0x34626d3cd91051d 0x2cc00b4d19832a 0x12a26d4c0b9015e 0x7b26d5c58f169e))) (q (q (w 0x2be26d6c1430172 0x36b412b851f1b02 0x2be615d819d15ae 0xe426c0c14514a5) (w 0xef40044daf850e 0x2a45294db1876e 0xf8a6d9c1450146 0xd141f04db5833a)) (q (w 0x33fc06181ec9b6f 0x36de5508db69b73 0x6640f4806907c5 0x36f632587ac9b77) (w 0xf826dfc34507c9 0x1b8a67bc1e919ee 0x36ec67b4dc18d22 0x36ee1fb843499ef)))) (q (q (q (w 0x1b9437184c10c8d 0xf7a6e2c3691b87 0xa940b54dc78802 0x3455e8daa9b93) (w 0x372e1de8438957b 0x10da6bdcd7b19bd 0x371421a4dcd87fa 0x2e540a44dc587ee)) (q (w 0x2ac17c4dcf8a9a 0x117a140c3130502 0x2f026e8c5010a0e 0x374e36086c30926) (w 0x14e422b8bc10d8d 0xf26eacdd30d4e 0x97201ec481003a 0x32c162803d0e0a))) (q (q (w 0x1154289403d8192 0x13942e340cb8a22 0x21244208b0a858b 0xc0c30a865c8903) (w 0x144e2038cc48a23 0x1b9a382c3fd0865 0x1b444284cc59462 0x3766369884c9baf)) (q (w 0x1b8a6edc06f0345 0x2a826eec69d0802 0x193c3608d79106a 0x377c30f8a309bbf) (w 0x319c34e88491082 0x378636788509bbf 0x37964268de38d22 0x1cfc33a4de79686))))))))) (q (q (q (q (q (q (q (q (w 0x21242be86210546 0x378c3604de99082 0x18846f3884d1bd2 0x37a61de87049bc7) (w 0x1b826f5cb050ba9 0x1cfe42488410e7e 0x37b642886cf1099 0x1cfe6f18de50e7d)) (q (w 0x379a6f1c3250e09 0x1cfe6ef8d6b0e7e 0x1b926efca070dc9 0x376441d4de59462) (w 0x117a39fc73f1bb3 0x64c2c44de78a12 0x37c620986e49bdf 0x1af415584930c55))) (q (q (w 0x1af623987608c57 0x21526f9c5910dcd 0x321a6fac83b0d9a 0xeb41c44df7875a) (w 0x193432886269bf3 0x37f62ae87ea9bf7 0xc446ffc3a90871 0x4ec6c688369c03)) (q (w 0x380e08383469b1b 0x189a702c3630cfe 0x143a703c48f0c9e 0x952704c45708b6) (w 0x1532705c1970336 0xeb45f4838b1c0a 0x383e1b183889c1b 0x38462cf84a50b0d)))) (q (q (q (w 0x384e2a484891739 0x3856186840f0865 0xe3c1c480ff068d 0x386624880529c2f) (w 0x386e20684091ad5 0x1b9c03084c50119 0x27e270ec1d103ae 0x35aa4fcc45516ca)) (q (w 0x294a70fc3bd076e 0x5144e38199032a 0x320e0f88c829c43 0x36c400780130f31) (w 0x36c61de83b7127a 0x388e2a484890d8d 0xf841f182bb19fd 0xefc1fd84349c4b))) (q (q (w 0x38a624580529c4f 0x270c3e382171089 0x38ae4c981749387 0x38b618e83231985) (w 0x2bfa717c5a313b1 0x15a43f94e318b3e 0x38d608a81749c67 0x217271bc5750772)) (q (w 0x1b9a71cc129025e 0x38ee2628085082e 0x42a2f1c4490bc5 0xb5c339410b8892) (w 0x325e2238c968ce7 0x1922697c53d1a5d 0x17bc5e046498be2 0x33b61d58cec9783))))) (q (q (q (q (w 0x329a4e1c9c31a95 0x8bc7134ca7888a 0x389e0988e389a97 0x18fa5eac69717a9) (w 0x4c409463f8a06 0x35f60978d7c9027 0x388a6d7c1471b5d 0x2c4df4e238ad6)) (q (w 0x38e650b8b56937f 0x2df25e2ca7b1789 0x1c5fe4b7d88ba 0x2ffe22e8bfe97fb) (w 0x374a6e2c26b1b89 0x65c55e4dd3950a 0x38de1378e36957b 0x2c0a043c0871c75))) (q (q (w 0xac69a4b0394ae 0x31400280c69a6b 0x31e1388812818b 0x35ea409c6551b39) (w 0x346894d7b8682 0x32e610a8cb89a27 0x21a449c3191125 0xb4c32340878986)) (q (w 0xff41fb86a89b3b 0x38f65458c869c77 0x1a0a6b2c8cf1ac9 0x308271fc8710d52) (w 0x1c0d14c218056 0x358c17c4e41800a 0xe8c20584329ac7 0x39161d184329c87)))) (q (q (q (w 0x391e1a380071501 0x20da724c02b071d 0xa246e94e4b8306 0x393e2a186809c9b) (w 0x3946007827104a9 0x206a729ce4d071d 0x4fc12b4e558412 0x4ec3c688369caf)) (q (w 0x39660c281e88f1b 0x4c40f34e5b8166 0x2e1e10e8b869cbb 0x338272fc60b0d05) (w 0xa1c12a4ce1843a 0x13a448c4d3b9a76 0xd8c1c54e618fb2 0x386c21a4e638d82))) (q (q (w 0x399e2b38c189ccb 0x259a734c56717d1 0x2572735c9530c2a 0x295a736c94f0c2a) (w 0x2cc4e34e6f828a 0x39ce299854c9ce3 0x15273ac0fd0291 0x13140474497892e)) (q (w 0x39de18f8df6898b 0x36f473cc54316a5 0x39f607e83e09cf7 0x2a0c41ac83507c1) (w 0x2fca73fc3f704d6 0xc945684e818b42 0x3a0e09c838a95a3 0x1b9a742c33d1add)))))) (q (q (q (q (q (w 0xa143d64e878c7a 0xcf44b88e899c7e 0x18f456a8c7c9d17 0x3a3e28a8b569d1b) (w 0x2bfa748c5a10dcd 0xa6c4b84e938b6a 0x22c16f4c8b9916 0xbe41c083de8117)) (q (w 0x3c009825a9d2b 0x31a74bc5ed0012 0x4c12a4e998666 0x3a76138800f1d37) (w 0x1a9a74fc30d190d 0xbb421945338a66 0x1d32176c3f71506 0x128457f474d8e4a))) (q (q (w 0xef418884329d43 0x3a9629e8b089d47 0x2e52753c6150d61 0x5e437b4ea98a3a) (w 0x64c2c54eab82f6 0xf8c2018e989d5b 0xc8c74c4eaf87ca 0x51c1c74eb1863a)) (q (w 0xcf41ef4eb38506 0x3ade09f838a9d6b 0xcf44b880310715 0xa0c74c838a9d73) (w 0x1aec2a64ebb8062 0x2b5656a86e29d7b 0x3afe3d985810dc9 0x154452b848715e1)))) (q (q (q (w 0x3b063728af18a9a 0x3b0e1c18ebf0a99 0x370c56a8cb10d49 0x3b165d986469963) (w 0x1b1a724c02d1c91 0x1842247c48f091a 0xccc3534ec78a8a 0xb5c56a46a7867a)) (q (w 0xa1474c4ec99962 0x2132765c38b071e 0xff4766c8550d96 0x30a66148c189d9f) (w 0x2fec3634ed18c42 0xa944374bfb8d82 0x3b4e11e84390bae 0x3b5616986530579))) (q (q (w 0x2cda76bc40107c1 0x1c45744c95992a 0x50c68d4ed980da 0x4ec0a087ee9db7) (w 0x283e50784209dbb 0x200c00780130fdd 0x1e6276fc8030012 0x24f4009800f0012)) (q (w 0x4c00482569dc3 0xea474b8e3e9dc7 0x244354ee5875a 0x246e48d8013001e) (w 0x3b9e48e8275115d 0x3ba646486d3123d 0x3bae36785c51261 0x2702776c6cf1dc1))))) (q (q (q (q (w 0x170c43087890e02 0x21b404b84e707be 0x3b8448d8257002e 0x9c4009800f0012) (w 0x7bc34e8553018e 0x224c36385910b9e 0x1b9c69284350d82 0xc7c335864d0cce)) (q (w 0x2e6421982fb0652 0x1b446b245c38d56 0x29746ae83fd0cd7 0x34940098e97018e) (w 0x170c205840f0d56 0x2e6634886c09127 0x3bbe36986cf11ad 0x3bbc4ad86d111a5))) (q (q (w 0x2e642e183fd1ddf 0x21822e1c8930c42 0x1b82449c7670da2 0x2c12778c6bf0b9a) (w 0x19d477885f30d36 0x1ae430f8bdc9de3 0x10a41388ef10bde 0x170c1de83b7081e)) (q (w 0x111c22185489de3 0x3bd635c86e29de7 0x10be217866d0bb5 0x10bc21b85d10ce9) (w 0x3bd437186bb0dce 0x37aa217c5c31de2 0x15c435f869b0db6 0x18f413885f10c76)))) (q (q (q (w 0x170c1db83bd085e 0x281c21585dc8ba3 0x1ae430f866f1bbe 0x18ec13885710ba2) (w 0xedc21785f10c7a 0x1d9a217c5c3077a 0x3c00980091dda 0x3a5c2f880c714ba)) (q (w 0x170c1db83bd0c7a 0x19b61fe83de8ba3 0x29746ae86cf1b61 0x9c474b82590cdf) (w 0x377e2e183b7077a 0xf2c337c9890cdd 0xedc1de8e97075a 0xff43714eed8b86))) (q (q (w 0x17cc77688cf1de3 0xef41db8ddf0012 0x19ba6efc5d10b86 0x377c00785f31de2) (w 0xef474b83ad0ba2 0x2512337c5c3076e 0x3a5c77086cf1946 0x19bc6efc0130be6)) (q (w 0x19be2e183b7077a 0x373a776c64f0595 0x14245188447002a 0x10bc1df83ad0486) (w 0x19d435d8c1104da 0x170c20786e30d72 0x16b4337831f0ba2 0x3bd60838daa9823))))))) (q (q (q (q (q (q (w 0x67415c83e11b6e 0xeb43268c111b6a 0x19bc2078dc10b86 0xb040454c118ba2) (w 0x3bde04b89228117 0x235c3f182b305d6 0x1b3c4694ef992b6 0x1d1c39b8ef90da2)) (q (w 0x254a3a3c27506fa 0x1d1c4688ef98da2 0x229c36888bc8e8f 0x1d1e0f6811d0e8e) (w 0x34cc3a34efb80be 0x192c1708efb05be 0x874045819b0c9a 0x19d425d82e1044e))) (q (q (w 0x90a045c31f086e 0x4416047478b5a 0x36c28482df1462 0x19d421b808b0e8e) (w 0xeb41c986e30d72 0x9b421785c3077e 0x19bc2078dc1063e 0x304477682e10ba2)) (q (w 0x1744337840f0dce 0x4c004886c8117 0x8243e140db801e 0x184046442f841a) (w 0x1f62046c1d703a2 0x5a2e1c1f903fa 0x5140f545d1801e 0x36e49480da8cdf)))) (q (q (q (w 0x357235cc40b0869 0x9d453e47478026 0xb9c4fd84cc9823 0x34ce0a2838a93f7) (w 0x357645f827512a9 0x14745a78af10b11 0x1224249896c9df7 0x1214246896c9dfb)) (q (w 0x9642538e129dff 0x25b4342860101fe 0x329c29e87c91d52 0x3bec5748efd08be) (w 0x14742c48b4f15ae 0xb1405089a49e03 0x3c1611384369e07 0x1a12783ccff0a99))) (q (q (w 0xac0f34f098a3a 0x3c3618184249e17 0x3c3e1ca81fb0845 0x95a788cebb071d) (w 0x2faa789c12d026e 0x28448c4beb8c3a 0x3c5e0508a7c9e2b 0x24d278cc6d11261)) (q (w 0x24c3da4f1b8d9a 0x3540294f1d8602 0x17bc35f40538922 0x25cc47640d58be6) (w 0xa8c1954ae195c2 0x3c8618b84369e3f 0x112422384531789 0xfe415c8eb49e47))))) (q (q (q (q (w 0x3c9e19e86849e4b 0x2f9e1ca8ac117cd 0x10da794c10b0579 0x8944f24f2b863a) (w 0x2c1e1358b0693cb 0x3092796c22b03d1 0xfb41f84c258742 0xfc667b81e687db)) (q (w 0x294a3d5cc9d0f55 0x164c3b44c9d80d6 0x15645bf45938b2e 0x33de59e845e96ff) (w 0xb94173801f04f9 0x3cbe19b83e084fb 0x732798c187191d 0x62c1f04f3380f2))) (q (q (w 0x3cde08e81da9e6b 0x7a279cc553133d 0x2ee43434f3b815e 0x5dc5d04f3d867e) (w 0x61458e4ba18b8e 0x3d062bd86c29e7f 0x176c2eb85b11ba1 0x3d165b48b651e87)) (q (w 0x2d8a7a3c30b1a91 0x1b0a7a4c409076a 0x1baa7a5c695076e 0x18d46f946eb824e) (w 0x2a244f9865f0b8e 0x1da26f9c7570eb2 0x12f45b24f4d8aaa 0x3d4650985d49e9f)))) (q (q (q (w 0x1a6c7a9cdd10bb9 0x15cc6e84f558af6 0x1b927abc5d70bb2 0x88c66b4f598d22) (w 0x3d76272899a9eb7 0x1baa7afc72117c5 0xedc21a46eb824a 0x3d8e2b885da9ec3)) (q (w 0x17642ed85b50ae1 0x1e9e3d3868e8b6b 0x3a27b2c2fb05d1 0x142c59d4f678472) (w 0x335611f8cd49677 0x17642eb8f4f1659 0x281c2eb4f4f8b42 0x3dae2f186109ed3))) (q (q (w 0x379a7b6c9bb05cd 0xd8c6ea4de78a06 0xd943714f6f9ba6 0x124c6484f7186d2) (w 0x1b0a648ca451732 0x318c34e86270926 0x3dd619a8c389ee7 0x1ac435a85270d1d)) (q (w 0xd7c1b283888a4f 0x31fe19f8c7e8d1f 0x175a7bbc27f1c2d 0x8ec7ab45718ae2) (w 0x186418c8bb09eaf 0xe5c2114f79875a 0x3df61cb88169ef7 0x172237ac6f50661)))))) (q (q (q (q (q (w 0xaec2e549a5934a 0xf94167841c8b97 0x1c4c0c04f7f87c2 0x26ec17540038006) (w 0x1374072418183be 0x26ee0498a7c8e27 0x1bd27c0c97d03b9 0xfd2079c25101e6)) (q (w 0x24c4f043f58e9a 0x1b2c364895a8deb 0x3e0e02481708e9b 0x1bd27c2c6250d8d) (w 0x13943f04f878602 0x2c9a6c9cd930fae 0x24b27c4cc87059a 0x1b2c4604f8b8d96))) (q (q (w 0x3e3e29e86a69f1b 0xaf27c8cd2f0d85 0xd443f94f938022 0x2b8c3fb43519552) (w 0x2840ef4ae39552 0x9c40078ee29f2b 0x17c62f886e29dc7 0x3e5e34e83b90d85)) (q (w 0x5c27ccc09d1d55 0x9727cdc0490782 0x10941cf839d07de 0x31a12ec3030f2a) (w 0x248a1cec321064e 0xf7a1cfc91f0d9e 0x25143a34835906a 0xc0404b8aa48e8f)))) (q (q (q (w 0x3a1e2028e869f3b 0x30ea47fc8ff0e39 0xc0c5d34c3b80e2 0x3e7e12a8388974f) (w 0x25727d0c6cf1279 0xb127d1c9670d9e 0x46a3c2cba70f0a 0x1e527d2c0f70a82)) (q (w 0x3d327d3c2c513ea 0x16543b44f4d89be 0x3d342e24fa98b32 0x1cd44e44f4d8b8e) (w 0x16442e3473585d6 0x3eb637b8fa89f57 0x1aba7d7c2851c2d 0xe3a2f5c5eb0bce))) (q (q (w 0xba421382730726 0x3ece30c86c69f63 0x2ec27dac28512e1 0x20c0e94fb79d32) (w 0x3eee02480e09f73 0x3ef60078e991dad 0x3efe0d0819f10d5 0x174600480130ba1)) (q (w 0x111422885bd0b19 0x3ee27e0c44708a6 0x45c0e74fb9882a 0x104c0e845a78b4e) (w 0x9647cf4413822a 0x3f0e14f838e9f3f 0x3f161e0862113b5 0x334263bc3af18ed))))) (q (q (q (q (w 0x10fc43b4cd193e6 0xcec79a4fc7887a 0x63c0c5886c9e6b 0x3f2e03c80e29f93) (w 0x38a7e6c6a70d85 0x18cc2664fcf8986 0x83c10b87c49fa3 0x3f5663383449fa7)) (q (w 0x96a7ebc12b0ec1 0x27227ecc7ad0516 0x1a543614a9d953a 0x1b2c4ac43b98772) (w 0x14fc0b64fdb92ca 0xce41f04fdd8a6e 0x3df67be882e9fbf 0x3f8645783971249))) (q (q (w 0x1df27f1c11702e9 0x3f9600780090026 0x3f9e1e0861d0d81 0x1b9a0f1c18503c5) (w 0x4c3b64fe98b5a 0x5ca7f5c00f0012 0x1b2c4794fc39f86 0x3fbe197837e9fdb)) (q (w 0xf7a34ac6950d81 0x19f43604fef9fde 0x3fce0fb881a9fe3 0x3b827fac18f10c5) (w 0x3b8a7fbcd650da6 0xc940634ff9859a 0x3fee1fe8a431962 0x257a7fec40f1d19)))) (q (q (q (w 0x1b3c4984fff8d9e 0x5f40ee5001925a 0x40162078ff6a007 0x401e207840b1fed) (w 0x402646c86d312b9 0x402e0fb82010f89 0x4036135840b1b85 0xb9a807c0c71069)) (q (w 0x1dfc38087c11fa2 0x8e421b4fd18f12 0x404e1b68682a023 0x221a80ac6cd11a5) (w 0x236a80bcd650d9a 0x22e280cc6d30d96 0x3b8280dc8a70da6 0x1b2c42a501d8d96))) (q (q (w 0x336e2058cdaa03f 0x24b4810c6d31195 0x4e461f8e82a047 0x99c135832c987f) (w 0x402c67887c6a04b 0x2324050883a99e3 0x348e69188d4a04f 0x1f5e49083050fad)) (q (w 0x232a814c6cd124d 0x1b344b4502b9e36 0x1b2446b502d8da2 0x336246bd02d11b6) (w 0x7cc411502d8472 0x40c61fc8f2aa05f 0x23b2819c31f0865 0x1fda81ac809042a)))))))) (q (q (q (q (q (q (q (w 0x1faa81bc20303fa 0x3b7a81cc203042a 0x8040fe87c3063a 0x7f40fb87e8a077) (w 0x1fac1048810a07b 0x25047f5503da07a 0x1ff42ae89249fd7 0x375e6eb883aa07f)) (q (w 0x2d32820c55d11b1 0x1b3c47550438c2a 0x23aa823c8ef208b 0x1782824c8c30da6) (w 0xc7478245e1874e 0x4136771866ca097 0x1742827ca431d32 0x84c3e250518fb6))) (q (q (w 0x3f92217c42f0fd2 0x412a829cedf0412 0x18544745055881e 0x410682087f4a0af) (w 0x416642a86c910a1 0x372a7e0ca151f81 0x10e282dc3230466 0x30a282ec3230466)) (q (w 0x99c14d82a712e2 0x13944c2505f8752 0x16fc2e285c7207e 0x80410987eaa0c3) (w 0x1f1c0fe87c2a0c7 0xea44fb5063a0c6 0x3b7c1048824a0cb 0x1a3c70b5053a0a6)))) (q (q (q (w 0x74c29f8118a0cf 0x4747815069839a 0x41ae69280c69e07 0x41b6119831d0861) (w 0x4052837c4090e8d 0x364c4d25015a032 0x104464f50719a8e 0x41ce0638a5c993f)) (q (w 0x41d64ac86d311a9 0x401e80390331fed 0xc7416b8fe90485 0x3ff2819c4350866) (w 0xac58f4ffd84d6 0x1d347ff8968a0ef 0xf7c73f8ee29fff 0x290c0458ffd1d32))) (q (q (w 0x40544af507987fa 0x1b4c4a75019a032 0x3b14373507b91a2 0xc8c70282430b5a) (w 0x99421a84331b86 0x117c35b863e9d8b 0x17cc711889d173a 0x1eec22d8e388c7f)) (q (w 0x3f04121863f0d52 0xc7c5948433081a 0x328c28e85f3018e 0x1eb42df8bb1066a) (w 0x14e42a6463f8c96 0xe0c651851d1396 0x1eb431f83ad1ade 0xd4684463f8c96))))) (q (q (q (q (w 0x41826b7c38f0aa2 0x5dc2c881db1346 0x182c34349a38b0a 0x3fc283fcdf920fb) (w 0x180c4b64ff18bfe 0x183c2a846039832 0x3b1a841c38f2103 0x328c30186b7070a)) (q (w 0x180e28e907f1fe2 0x163a763d07d0711 0x14dc2de49a39346 0x16fc2a990710466) (w 0x11a43048cf69fe3 0x1bc71c8ff112da 0x33fc59489a3094a 0x3c8c7638335018e))) (q (q (w 0x29ec841811d0c06 0xb8432b851d10f6 0x76c0508d4e99ef 0x30d45e24ff183be) (w 0x7f431f8cf6a0fb 0x38e231fc2e10296 0x33de4e5845b0a7a 0x11a40378bd10afd)) (q (w 0x3bec2a8854d14a6 0x1eb419f838310f6 0x29ec67b86810d0a 0x16fc31f83ad0a3a) (w 0x71459a463f8296 0x10cc0dac41b036a 0x99413383250872 0x41746a74b358752)))) (q (q (q (w 0x77c0ed80a11a8e 0x164483087890e42 0x3c8c67f806f0b12 0x3b1c08e86031346) (w 0xb8432b887b2106 0x18fc59a851d0752 0x392301c1fd0296 0x1840338055063a)) (q (w 0x68c72082430afa 0x2ba42c281b71f82 0x111457b463f8a3a 0x37ec60c863f15ef) (w 0x2ca419f8e23113a 0x147453d8d0d018e 0x13542c2463f9a1e 0x147461a87c912da))) (q (q (w 0x2f141d6863e913b 0x147432887ad113a 0xc8c121463f8b7e 0x99c20d84350866) (w 0x7046504b3584ca 0x14745748585036e 0x2f147118b3515ee 0x29ec32887ad113a)) (q (w 0x33fa0e0c3a90a3a 0x70431f489d94e2 0x7060a585bf0c06 0x180e360856b0c4d) (w 0x37e42a186051831 0x3b9231fc3ad0716 0x41b257bc3a3018e 0x18342a84b35881a)))))) (q (q (q (q (q (w 0x2f466de86868c1b 0x15fa66ec23319b9 0x3a245db4cf788b6 0xe8c7724d4f84ce) (w 0x2ec431f907e9bf7 0x96a31fc33d075a 0xf8407e8e89828e 0x38fc74b83f91e4a)) (q (w 0x18fe19e8e7f0c7e 0x3a14772c60b0f59 0xcf41c58b1f075a 0x3a2231fc63f1f83) (w 0x39e460c4e89827e 0xa84745838b0f5a 0x18fc1d48bb7050a 0xb840e0833d1cfe))) (q (q (w 0x21843668a008383 0x2d3c2528b4a8c7f 0x31062068c409697 0x398e1d68e631851) (w 0x3a2e49184e70fc5 0x294a82ec0a114c5 0x3482830cbcb0516 0x21964328bcb006a)) (q (w 0x162a690c2671f5d 0x39dc7db4faf896e 0x3ffa836c3ad150a 0x13944d241c18382) (w 0x39fe1998e7e934b 0x41fe74c8eb11bed 0x421674c8eb1190d 0x42141c48a471ca1)))) (q (q (q (w 0x1c047b284329ca3 0x1724121878907f6 0xb846a38d93181a 0x18ac3084c0d8b7e) (w 0x294c2398c510c57 0xf8c19d83810572 0x41fc6fc438187c2 0x25da628c3ad150a)) (q (w 0x30a431384570926 0x25de1d68bb10666 0x3b461d482671da1 0x366a7b2c2e10cad) (w 0x24926cdc77f09ce 0xe0c686507f8ca2 0x401e6de8f75200e 0xc7c33a89cd1989))) (q (q (w 0x2458a50858c7a 0x103c8425087818e 0x295c6de8f75210e 0x18a6325808b0c52) (w 0x421631485f31945 0x401e6de82e1200e 0x343412c8b4b1c71 0x285c0a3813f0a3a)) (q (w 0x1c5c3bf85c50b22 0x35ba844c11d1fe2 0x1044844908b8a3a 0x401c1d483250866) (w 0x401e6de864d0c96 0x18f4844c58117e5 0x19b41f0806d057a 0x401c19e83fd16a6))))) (q (q (q (q (w 0x3a6a803c2e11b7a 0x3a6e00782710012 0x7f40e090071ddd 0x41e41d48de2a11b) (w 0xb84803908d1bc7 0x4022803c1c103fa 0x36f468650798116 0x378c847c33d211b)) (q (w 0xb84803855d20f2 0x393c1c750078382 0x2e6452286050bfe 0x1bc67f45ff8d22) (w 0x147476389a30b12 0x16440a3811d142e 0x3fc438b877f0b8a 0x194408e9071193e))) (q (q (w 0x103c0634ec78bfe 0x15fc22a84591a72 0x153c8418c331c0a 0xcd4142860f0c16) (w 0x17fc763838b071e 0x3bfc072460f8b7e 0x1bc0358d3f14ee 0x1524342831d00f6)) (q (w 0x3a2474b89a31696 0x147422485ed0c12 0x41c408e86511a1a 0xe8c328811d0706) (w 0x2d2e30783a9075a 0x121c3048c330afd 0x147469cc54d0aa2 0x183c1d68b4b1a7f)))) (q (q (q (w 0x401c0fe814b0b7e 0x103c819460f8382 0x1eec50b889c9697 0x1a445a580c71d8a) (w 0x14746868ca314f6 0x2d2e5fc8dc2913b 0x2fe63488e4f1489 0x1eb47ba81471139)) (q (w 0x343244ec5bf1eca 0x22741c18e4f8f5a 0x183c0e090070296 0x1544243857e913b) (w 0x30cc3488ec58a9a 0x3b1e3d68ca30a3a 0x3b1a83cc6911ba5 0x183c0e0814b0b7e))) (q (q (w 0x1474762460f913a 0x1eb4763cc33113b 0x424e1d69008a123 0xe245d8829b0865) (w 0x154c5229008a12b 0x704307855d2126 0x19ac3a3460f9dde 0x29c450b82548cd7)) (q (w 0x2afc73986a4a127 0x39ce11981d0957f 0xa2c12a88571d89 0x4740508b1f11ee) (w 0x1e2439081db03ba 0x2fcc6e085910b8a 0x16fc1708ed51b12 0xcf41f0806d02ee))))))) (q (q (q (q (q (q (w 0x1e1a6c4c3fd1d6a 0x154c2ae888b18b6 0x195c76a8d891b82 0x1b40fe814b05c2) (w 0xff475a833d07c2 0x3b5616990889b13 0x19443d682bd16a6 0x3ad41f0806d1b12)) (q (w 0xff480382e1067a 0x39426c4c1c10c1e 0x51c09f90710646 0x42261708e7f023a) (w 0x27ac84490331d95 0xff452185bf075a 0x3afc55f8ec0a113 0xb4c1ef8c490706))) (q (q (w 0x32c456a87050c82 0x290c84490979d92 0x42261708e7f07fa 0xb5c75781b717e5) (w 0x426674c8243059a 0x30643028df918a2 0x290c4f58ca117d6 0x3b0c6244c5187fa)) (q (w 0x2b5438282d307be 0x154c6288ec91962 0x16fc1708e7f2112 0xa6c6064c5187fa) (w 0xe2c1c78eb104e6 0x3ac41468e50981b 0x41c40a3813f0646 0xb843828c0d023a)))) (q (q (q (w 0x3d92146c3fd1486 0xa6c74c4c0d98a2 0x290c382838b071e 0xea48434ec387fa) (w 0x7f40a58c0ca0e3 0x36240e0860f200e 0x2ec47289098981b 0x32844f583ad1486)) (q (w 0x3e4c6244e5187fa 0xff452181b70b72 0x30642b585431bde 0x99419182a70486) (w 0x16fc0a3813f1ca2 0x27ac6508e7f0ca2 0x40cc7614e5187fa 0xff42df83ad1ca2))) (q (q (w 0xff45218e7f212e 0x52c8038d8905c2 0x7060e08c0d0c1e 0x3f4294460f9bb2) (w 0x3b3c1f083df0716 0x14a6420833d1d72 0x30360e0860f20b2 0x3c947428e891f81)) (q (w 0xe8c6b586c910a2 0x183c42a83ad0752 0x37b2606c1c1181a 0x70430785298a52) (w 0x10dc0f7899c9b13 0x3ad46c382cd0d12 0x139442983fd1e4a 0x192c42786511086))))) (q (q (q (q (w 0xf824cec84d1bc2 0xcf475a8b531daa 0x1eb46f08ecf87fa 0x35ac2ae884d133a) (w 0xe8c1d683a910a6 0x183c6068d890726 0x1b3440741c18382 0x9546fc460f8fea)) (q (w 0x3d242e8499d8026 0x1746100900b0fb6 0x30623edc2d70659 0xdb44f546198c32) (w 0x375470b4c0da04a 0x185455a4d89950a 0x37862388a80956b 0x4e46b78551071e))) (q (q (w 0x3e4e01a8a809dab 0xe3c28b829f187d 0x385a803c1390a9a 0x201a723cbb11c8e) (w 0x1f0a805c7f50da6 0x10cc64f82fb12f6 0x70480550338822 0x104460f900aa0b3)) (q (w 0x422a60fc1c12032 0x1b4c41450898272 0x192c3269088a117 0x420a844d0590756) (w 0x41641d581390a3a 0x2d361828b4ca107 0x15442a684af2125 0x1b4c49e851d1602)))) (q (q (q (w 0x37842a744af94ae 0x378609c838f200e 0x14745188b012125 0x37842b684af119e) (w 0x295c741838f067e 0xb8484186570272 0x406482c83ab183e 0x201a257ceef2112)) (q (w 0x307e40788cf8d96 0x1b244054de18382 0x39fc3058e3e8d93 0x3782803c33d12e2) (w 0x2f1e7ff84af178e 0x3f924e7c9cf05cd 0x291c7714de1904a 0x3ad4645860b1872))) (q (q (w 0xff4521833d12e2 0x6dc6244fe58e0a 0xcb43ed82cd17e6 0x90c3828fe51bc6) (w 0x31420dbc3fd086a 0xff421a81ef0ca2 0xa32628c4af178e 0x306476185531ca2)) (q (w 0xff421a81ef05c2 0xa146c4af178e 0x77c13b805b01e2 0x1c84174903303ba) (w 0x203455a87a50e02 0x20246288805051a 0xa6c153832512e2 0x69404981b704ca)))))) (q (q (q (q (q (w 0x1fb43fc82430f86 0xf2c0e085bf05c2 0x10d40f7870505f6 0x6de2578bc707fa) (w 0x2fcc62485911741 0x1f6c6c98d47059a 0xb843258651065a 0xff421a81ef0e0a)) (q (w 0x3eda13bc4af178e 0xa361fe8a431a52 0x2fcc62485811da9 0xa3419687db059a) (w 0x6dc38282e104ee 0x3b0a13bc4af178e 0x9dc0db82650272 0x3b7a0dbcbc7095e))) (q (q (w 0x8e418e83231cfe 0xb843828435036e 0x2f1c25783fd0382 0x5dc18289ce836f) (w 0x36f41f082b11012 0xff419e8eb51d9e 0x1b3c40542778126 0x201c1008277065b)) (q (w 0x12bc1d483a31dbe 0x7040db83ab178e 0x1ff47818b1e84ef 0x2fcc328860b0b22) (w 0x36f416987ad1012 0xcb41fe8eb51d9e 0x9dc3e18cdd207a 0xeac1d48edf100e)))) (q (q (q (w 0x7045e381b70746 0x56476141b7895e 0xeac1fe84351832 0x1fac1d5852884ef) (w 0x6de0e084af036e 0x70622284a71f3d 0x3012196c0a31a39 0x36cc33744af8282)) (q (w 0x19be7248a528a53 0x14740cd8a7b1df5 0x30c6548a52901b 0x2a046c64ab580ce) (w 0x14746104ba1800e 0x3c8c1308af6978f 0x2bde3d083a9075a 0x1d12628c197106d))) (q (q (w 0x34c40f54745881a 0x3f02654c1451742 0x3bdc3f14d1d828a 0x125e15684969bc7) (w 0x14a262c2dd0989 0xdbc7d24053804a 0x394636a901486df 0x3b6a570c2e115c1)) (q (w 0x4c476e4ed58266 0x3b762f78f009db7 0x3cfa77bc08b1ff9 0x3fc73e4f018436) (w 0x27e622789f89cfb 0x3252769c3bb1da5 0x18847bc4c958666 0x3cfe81d90369e07))))) (q (q (q (q (w 0x220a768c08b1da1 0x9ac74648838b5e 0x3d161168f449d1b 0x3c727bcc1ff1f0d) (w 0x2b5c64c4f1d83fe 0x30a61d68c289933 0x3dba6eaca851ba9 0x93c01e4f6f950a)) (q (w 0x3e1e11189e8807b 0x27e27d2c21d16e1 0x1a5c44149f988b2 0xbb61d182ec9107) (w 0x1332164c20f0591 0x34747ff4fb789ce 0x79a68ec1b72032 0x2ec32b4fe5833a))) (q (q (w 0x1a419d838114a6 0x5141f183e1171e 0xb4c7714381938e 0x4056063904c9ffb) (w 0x410a819d0251d91 0x234446c87cf060a 0x4094722503b91aa 0x7042c550438816)) (q (w 0x413616682bc8383 0x1ae26ffc3231bfd 0x160457850598746 0x10cc26083812107) (w 0x40cc56a85e30dca 0x290c8218145157e 0xcf45b0438187fa 0x3bbc11383fd0702)))) (q (q (q (w 0xe0617081b71a3a 0x6dc11181452121 0x34fc68e83810b7e 0x16fc0db8223028a) (w 0x3b0a1c0cd1d0702 0x34fe1fe8a4320e2 0x34fc13286291d19 0xff45218e7f0c96)) (q (w 0xe2c7018d6e8c53 0x10ac2f890869a7f 0x17c655f8d3f0752 0x39141c586671a4d) (w 0x3bdc2f883a30816 0x1eb476386290c9a 0x5141c082230b7e 0x192c1708d1d036e))) (q (q (w 0x6747c443818702 0x15422f8c1451d86 0x41c4e38db909b2 0xd1c003800d0206) (w 0xeb41c58e6f0be2 0x89c0459043028a 0x17c42ff90788be3 0xe041d6808b071e)) (q (w 0x6dc0a28d1d05c2 0xb5c6d98c1a8703 0x2b5468c8435086e 0x1e322f8d05907fa) (w 0x7ac6548d310752 0x117400945ff828a 0x41546ff83ab1d8a 0x418455a878d020a)))))))))) (q (q (q (q (q (q (w 0x41642f885ff17fa 0x5140f381eb00ce 0x19c3c6866e8be3 0x17fe0a281e703d6) (w 0x7ac0338bc714a5 0x2e82337c14503ce 0x17c433785211a72 0x17fc1d583a9028a)) (q (w 0xea43258ca88be3 0x18a474b90850bfe 0x51482c85f114d2 0x17fc1d685ff0752) (w 0x16fc0db8d1d0702 0xea4382438185c2 0x18a60c98bd88be3 0x2ad63f386cb0fbd))) (q (q (w 0x3ff41698ffb0be1 0x2b545218c4907c2 0xcfc6ed45f187fa 0x2e8634385890b0a) (w 0x21b25ecc4470d01 0x5045584bfd9e02 0x32a61fc904a9837 0x1faa693c1f90f89)) (q (w 0x7c44184b6b96d6 0x7c44154d3190aa 0xfdc3a34d39909e 0x10242184d3f87f2) (w 0x2dac0f88d269c07 0x175c2b987969a4f 0x24007899c8f2f 0xfdc82f827120d6)))) (q (q (q (w 0xb541d68a850d56 0x99c1538c28933b 0xdb478186c09d8f 0x37ea781c3ad06be) (w 0xb348274dfb87f2 0x41641fe8eb5086e 0x40ce2d085d89ff7 0x33c43ec902f1089)) (q (w 0x28b62068a2ca05f 0x208a69ccd391011 0x39fc71f504383e2 0x412e7ff833d0f5a) (w 0x2f0e22184531785 0x25c417a8a831c7d 0x1eb47ff8e85067a 0xcf47ff504ba096))) (q (q (w 0x157427887c2a0bf 0x412e8259018a0c3 0x213c6a88be30fc1 0x159477f85daa0e3) (w 0x8ac11f9070a10b 0x99c7bb507183de 0x34861d48d209eef 0x38fc74b8f2515ed)) (q (w 0x39fc8038147027e 0xcf43298fc11a9e 0x2bde8258fff2032 0x353e40581f11059) (w 0x295c6e88aff1631 0x3e2c49a4b198a02 0x401e36987de9f83 0x14745d087c91789))))) (q (q (q (q (w 0x3dde1d48f76a097 0xff45218e7f212d 0x3b3c15e508995ee 0x3ad41f0806d0f5a) (w 0xff48449091867a 0xe8c146509395ee 0xff45688e8d209e 0x2bdc1fe90932122)) (q (w 0x3b241778a82851b 0x3afc6834a8387fa 0x3ff43368e950706 0x39141d48ad50be2) (w 0x290c32a8a830e0a 0x17c657b828d07fa 0xbd415a8bb7209d 0xcf475a87ad1872))) (q (q (w 0xff4146864f0be2 0x17c6777828d95ee 0x2e82541cf191195 0x408c3d68ad18b42) (w 0xb2c57b83810be2 0x2fc45d84bb7851a 0x2fc433f8bb697e3 0x2d2c81182370456)) (q (w 0xa3416583810866 0x22725dbcaf70be2 0x1eb461981450456 0x9b45738a06913b) (w 0x370c37284470706 0x2b42722c6810d06 0x3a563d68ad18a3a 0x13543208081098d)))) (q (q (q (w 0x2b945098a0714a6 0x295c5738b010aa2 0xe0c19f867f018e 0x8dc74a40818be6) (w 0x2edc1d5889d2046 0x17c414682cb0702 0x8ac81144d595ee 0x2b44811489d8702)) (q (w 0xe043d6889d15cf 0xa3426a84110596 0x2b9a26acaf70be2 0xe042ff84350822) (w 0x1eb457b828d0596 0x159450385d88bff 0x111c4638a13113b 0x30cc2f980810d0e))) (q (q (w 0x2048028e448103 0x195c2ff83a92046 0xa3416583810f5a 0x2bdc26a90590be2) (w 0x204410287c68103 0x236226acd2716d6 0x10e22ffc9670da2 0x89c5d04ae78622)) (q (w 0x17146c985910466 0x27cc81181ef0b92 0x185434486af0f6e 0x402483d851d1946) (w 0x17c432a87ad051a 0x1abe14690750102 0x41645178e011fed 0x20414686af16d7)))))) (q (q (q (q (q (w 0xabc06346af95ee 0x385477e848b1ac2 0xe0c1c284750886 0x3aa44b68a7b0a9a) (w 0x222c7ba851d1a1a 0x2043d685f10caa 0x1abe357855315ee 0x1eb41468ad10be1)) (q (w 0x17c611b822b15ee 0x2041468b6b0d5e 0x8dc838408195ee 0x2dae1c090228d5f) (w 0x17c41468ba18596 0x41645348ff68be3 0xa3457b85f120ca 0x206040864f0102))) (q (q (w 0x1824744867b0aa1 0x1b415e8d871d9e 0x422419e8eb507c2 0xa3657b808107fa) (w 0xea47fd45f19742 0xff421b84351d92 0xa3477743a9a0b2 0x1bc74485509743)) (q (w 0x2b442c485850c12 0x2e84568c51d0b42 0x2041158237051a 0x3caa146c5f115ee) (w 0x42046c64bb7881e 0x2b440a2866f0a42 0x17c4040828d0752 0x1b9a1d4caf71742)))) (q (q (q (w 0x10442ec84370ce6 0x17c414683a90b6e 0x192c040865315ee 0xc8c21840818102) (w 0xea615a8ee2851b 0x17c622784471785 0x3b12337c33f1d6d 0xcfc09f86850a72)) (q (w 0x2942339c5211116 0xe844c64ad1827e 0x218c3b687ef15ef 0x40e441e4ba18eca) (w 0xa7c5404bc3a06e 0x349e10987d0853f 0x1ad26c6c195106d 0x1d6c4c5879520ae))) (q (q (w 0x39162e487890f02 0x35c66b882171b51 0x35dc6d4c2150fdd 0x7bc6b881e90332) (w 0x7bc5e18d8d1786 0x230c10a87f49b1b 0x25c417a8b1a9d2b 0x42c6cb8e851c7e)) (q (w 0x38fa17acf23067a 0x325619e87ad192a 0x8544314e858332 0x227c09d8e851db6) (w 0x2c52742cbc31b1a 0x3252764c33b027e 0x3b6e5d08ecf8342 0x3b6c2ae8ecf0fdd))))) (q (q (q (w 0x3a1417a86730596 0x406404085bf1ffe 0x4c46b881ea8ce7 0x28ac6374d7183de) (w 0x3972515c12b150e 0x80c415884f030e 0x29046b84a87841e 0x3b3e09c8a529d0b)) (q (w 0x293a742c1ef1d09 0x227a36bc6d90dae 0x19cc7ff82f50272 0x19ce0578b6e85eb) (w 0x3ef217ac2f52031 0x218a36cc3e3080a 0x3b6e20385cb1e6a 0xf9278cce851b19))) (w 0xcf479ac2bb0342 0x1ff7 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,163425615864559321056148537350),(4,1026919682631073927),(7,1026919682631073931),(9,1026919682631073939),(11,657604719695413264),(16,100957333674368742474727496),(28,3122240455364105195389349438561857214248787978),(29,7121280982050149761170),(30,24846642993039092099235815724867576661325478240270),(32,62870636635062723996123271),(38,7822338328240803946633),(41,114910240563337),(62,58337054090517623562469515),(64,16644579511),(67,76472122120488911333630093),(69,139104932995265),(70,544755279439118145865691332752),(98,927837191354318991),(99,1026919683100868776),(101,1080987069898670224),(106,16711983320),(109,1008905284121591904),(121,282270278373146871828672757766),(122,534854176828936409132123234440),(124,116560246309013),(133,1859759),(192,14206428078128464511811598),(216,212523165492200682788326650029407069528578917757329434),(217,6715331001493094449206),(218,76171292604624057083986081),(219,869295344000442415),(222,121508115734677),(224,66498557859614067449282694),(229,121508719665298),(241,5866771764703841624203),(268,716158662750707862),(293,80273610948643),(297,196819561537571),(298,873790146729820294),(299,873792345753075846),(300,873796743799586950),(301,124804368777350),(302,67132504457827065467285634022837059613),(303,873791246241448070),(304,873793445264703622),(305,873797843311214726),(312,107214464712872),(315,626472924070831977511016300697),(317,10847144907794660253702),(318,747804643539490373091471999016),(320,788223404620783751),(326,7121289990348245041297),(327,55012618834602977764950150),(331,819742553758736438),(335,1035923583015133318),(350,95669055742090),(351,102266125508746),(352,102266259726474),(353,16616688737389691836617105506075492358),(354,12987016787981905813536),(356,4612122915974116999197),(357,1425454),(374,7121285486199667286183),(378,623996742056120849467177902177),(406,87971601719435),(408,11289920815357093109778),(417,837769598330101906),(418,1089971177462849682),(419,1089973376486105234),(420,1089973376620322962),(424,1116992773347090489),(425,29319845686869884500394006),(429,127243722429311588778786836),(439,134700644655253),(448,106115153797167),(462,8892357563211104788625),(463,16242032718),(468,8412557569709665771688),(476,1121529912375025817),(481,75264635255000071962632344),(483,74960522106096258303393944),(502,123617277192009961460531234),(504,7158183480144327598234),(506,2515266397298923014271456770277404),(521,76472675473257231524511897),(535,702645114417979425),(549,1139544311555645621),(550,14794739153262386675778),(561,1468229558448218118),(570,1035941177416278150),(576,1013431425616298014),(583,136903225057464),(587,128103306305670),(591,1486246156249423882),(596,113263389532298),(599,824246703410520199),(610,130302598029450),(617,118761350373583),(618,711654513233231905),(634,8412670175645416308881),(648,111225640025577860217970735),(649,139100771664029),(659,931043344219167655751412285492),(660,824246703410528401),(665,1135041812513841332),(696,75264044999739153810210976),(698,9187505488733100589209),(699,76473745596118426715701408),(702,1026942225639678146),(713,123315045737123898500644930),(723,7859033637662647066764),(730,75264044999732556069077149),(732,9335079443521531822237),(737,1008885483583037465),(741,846779546028187787),(744,477896845173195353846318374943),(752,1139547609419407541),(753,1982691),(757,206716307021912),(760,136354475827383),(763,13208413754460270772294),(764,36574286156398625823326246),(765,13208413754460270542886),(767,136355683713144),(769,75264635363109005356892328),(774,1040456322586566806),(775,138550948593688),(780,9187564043225643098295),(787,1080992019110232232),(788,106115422896285),(789,72544072590572630381633702),(790,63475173277808086433841299),(796,4103505916690493054526937070523963172245274690),(799,1135009370477772934),(801,138554573168844),(802,138554573168812),(803,131957301805228),(804,138554371711148),(821,1089973376486047912),(822,1139516821147631786),(823,133603012305043),(825,788217356233130129),(839,103916131229862),(842,1121529913448792245),(848,1135043461982863572),(849,1135043461982863540),(850,1117027414004367540),(851,9298262511619103187123),(852,1135043461982617780),(854,1020099166546597742856454406176),(855,708174246322318525155548987471),(860,1139516820946329760),(862,8523292065250877194270),(866,1121530463204868153),(868,133051108532248),(875,37783248837967956473675808),(876,626466575550026988730860126347),(885,117570471175457090184601610),(886,1008893738108371040),(887,14499438098204019736582),(888,14499591230488700059682),(889,2312442300355490579888528234397714),(890,160950340765492773027376709649),(891,15089733908562725388294),(892,15089887040847405711394),(893,3449143),(894,3023169),(895,3514655),(896,3547439),(897,750248187656341085507639566350),(898,1139516821147680944),(899,3481873),(900,3547409),(901,3350805),(902,3449113),(903,3514649),(904,3547417),(905,6493907013966452818001),(906,3416349),(907,3383583),(911,136905573728409),(912,3547423),(913,2028404384168011861222355525255174),(914,14794739135668052885538),(915,2515288693821595256373964144181282),(916,14499591248083033849922),(917,3318087),(918,788217906391629963),(920,3350823),(921,10551974489564368805902),(922,299601136580997818180438376462),(923,3481903),(925,34155991687194967395319822),(927,9335174030106943537182),(928,14942313105852063088706),(929,2892087),(930,1085473624679514269),(931,1089970077414260850),(933,3547447),(934,1982589),(935,80273610948675),(941,3547457),(942,80273610948709),(943,2028448957264014187361744988487686),(944,711649014735487006),(945,11142297321521979711530),(946,1035908187906162790),(947,1089951383434608754),(948,15052993570294320398402),(950,1080944184179867760),(953,3023183),(955,3481935),(956,3514703),(958,702641815480746012),(962,279807093454708262015361998880),(963,1116972981198831736),(965,3383655),(966,828762947488833683),(967,16309256394),(970,11806425149669892284448),(971,72846193360509894789431449),(972,80273610948714),(974,36574175493949131160223792),(975,7626978369070845925781767211909152),(976,125903880405126),(979,14757953769650516557876),(980,2515308503280075497729613917339700),(981,112736502093620529255030818),(982,1884387),(984,1896081971361808440),(985,136355885244595),(986,19647110820264355939139598),(989,136355885326525),(990,3579064710499651502097),(991,118761350127763),(992,3383631),(996,133605831188693),(997,1094493470600011923),(1003,8855364976073895190575),(1005,8855504605810728960144),(1015,684627416971264024),(1030,133601334313099),(1033,115460466196614),(1034,7969714099905478418568),(1043,8486340029205837258813),(1050,846779546229653676),(1051,824246703410593939),(1067,116011027513491),(1068,58337349238422802915295372),(1070,819735405792378934),(1072,837749804301860922),(1073,864771402066083904),(1074,599232500034174211926862971030),(1075,6899884019970032746639),(1076,842270998531358858),(1077,927821796849270862),(1078,1008886590141939808),(1079,66801121396443998319747208),(1080,133605831123122),(1081,24181431311140196295327758),(1083,23879015370781403396653070),(1085,127007687368839),(1087,1139544862251253964),(1089,9335147007962980720844),(1091,1135006073687965820),(1093,133605159788691),(1094,8412728721890614984864),(1097,1089973374204067974),(1098,133605159985353),(1099,8892357587952868016288),(1100,626472924513747514806054297794),(1101,1121529913046376658),(1102,76472970819352133985910944),(1103,73450729886136376067539078),(1106,1026942224498704541),(1123,76472970819351584162988192),(1127,10201571352),(1131,16913416378),(1150,869291496716894365),(1151,1292595222710714416),(1165,927840490828922958),(1192,8855473062466563088465),(1206,16309223622),(1207,8264925050529462878257),(1208,1094477526137757862),(1209,864786795631353905),(1210,12322934001327489499206),(1211,41875732786451682312077987517155360936),(1212,911181903773496907051444265040),(1213,11142049619144025038865),(1214,2629919),(1215,1445673074652561430),(1216,9150621011627119288416),(1217,1445681871819456550),(1218,9150666047626010296409),(1219,6420237140058287759494),(1220,837771247731761298),(1221,3449209),(1222,299615645461891771489036132384),(1223,1445722008624889912),(1224,9150593986187708997784),(1225,1026940025743884441),(1226,3383599),(1227,34155991763778153507848224),(1228,36574286124867380446691360),(1229,299615645461932312132019552281),(1230,76171513983568989845381297),(1231,12986944725439260139551),(1232,13872496542763753201752),(1233,41210936167634352093658841319609720854),(1234,279803768576604355822398652430),(1235,1697887849535651862),(1236,1589788262728417302),(1237,36574286196931022469922886),(1238,87971601784979),(1239,133604220297363),(1240,1026940026280878283),(1241,7637749276568598986887),(1242,1094475876802936979),(1243,133605830647955),(1244,133605159518355),(1245,14508844000472858901004305),(1246,16926990841650492131713038),(1247,1026932878515314823),(1248,11142315338119512449038),(1249,1008911880251637793),(1250,8965991420966902775942),(1251,100615985512590),(1252,11437526296992653131814),(1253,1135043461982617785),(1254,14027399318),(1255,14508844018487257410519054),(1256,14206428078128464511844366),(1257,139104596893867),(1258,1013416029701980302),(1259,76472675527300427052957836),(1260,8412728728487013384346),(1261,136904768422041),(1262,1139547611231568050),(1263,139104933011634),(1264,19647258394216945615552526),(1265,7121285487298574753916),(1266,1013424278857834649),(1267,87971601793177),(1268,87971601784974),(1269,1121502422705299632),(1270,932341340871843994),(1271,76168193357941247314985006),(1272,7416311780993062305928),(1273,3514721),(1274,2892097),(1275,1085473625417785504),(1276,1085491218744606873),(1277,24181431311148993462222862),(1278,1292586425543950368),(1279,86322065752122),(1280,1134987379708313724),(1281,123709823385753),(1282,76472970819346635487969433),(1283,9335079445721964413122),(1284,1139531664957218976),(1285,139102114128026),(1286,9335079445720152146074),(1287,19647258430254539801411598),(1288,106113543651481),(1289,8412728724089973891266),(1290,878304192523108507),(1291,1802435),(1292,3383607),(1293,36574286156372784414244886),(1294,36574286084320138514333728),(1295,2629943),(1296,19647073926779507122053142),(1297,1292563332980850710),(1298,1292563883072208918),(1299,16980418780),(1300,2547999),(1301,69520134534379144507187334),(1302,869290946961080477),(1303,1139516820342284448),(1304,1139536064882999490),(1305,1139547611231355033),(1306,9187573042176412975271),(1307,9150593972441799458873),(1308,932347937941610635),(1309,7121294495598213537916),(1310,9298028306845622304814),(1311,14315123807345938333762),(1312,842261101920067731),(1313,16980418748),(1314,1139547611231617208),(1315,869297544769192109),(1316,133606032556210),(1317,16309330098),(1318,1139516821147631770),(1319,29319845722916825407553568),(1320,14496743571),(1321,824241204979908742),(1322,842269348257251467),(1323,1597590),(1324,932341340804694166),(1325,1085473625686343855),(1326,1139547611231699122),(1327,19647258394225192422604814),(1328,87971601760403),(1329,34155733468823776722681870),(1330,1139547611231748312),(1331,2744607),(1332,1139543209829310624),(1333,136126074233601554334350604022784301588486),(1334,1139544311153000629),(1335,954867036932235413),(1336,120960373612683),(1337,1135007723425087518),(1338,9335079445721964552386),(1339,1103501219409182857),(1340,7563885732483294199948),(1341,16309330130),(1342,14508844000472858901004302),(1343,14295441555),(1344,1035923583082487942),(1345,133055940870240),(1346,16711983288),(1347,4868241349765353528555346529361953),(1348,3481969),(1349,1116994424628682904),(1350,11806208971939372072977),(1351,115462009700441),(1352,87421711761561),(1353,1116998273120780461),(1354,7637699726526800527495),(1355,14497112214),(1356,68916520269388009625034902),(1357,1026936727209050306),(1358,767579650770084912868771586086),(1359,1508759207657734176),(1360,102816753819802),(1361,13872496542762679066649),(1362,19647258394225192691040270),(1363,1441255788969918496),(1364,1116976274834137143),(1365,120960373448863),(1366,13872496542762075086873),(1367,13208332681418425950255),(1368,932333094467453063),(1369,8264857500385557954656),(1370,16912613392),(1371,7084261359569871495198),(1372,1116999922856960055),(1373,9335079437474352136386),(1374,113260436381843),(1375,1117027414004105366),(1376,1445686270402904086),(1377,19647258430258388293386262),(1378,8412661165696778182803),(1379,8264852992934283698191),(1380,120960373448851),(1381,851282596369686674),(1382,139104060407989),(1383,76473708765686722736128212),(1384,14497013907),(1385,58336906516558436010918024),(1386,9335169527061367193780),(1387,1597594),(1388,1693488158186602552),(1389,1013416029702013078),(1390,1139543211977146575),(1391,1139544860908855483),(1392,1080969473349263407),(1393,1116998270905163831),(1394,8412728722990328021142),(1395,869295894897696928),(1396,16309108890),(1397,3449191),(1398,8412728729038313029826),(1399,14094229639),(1400,1026942225169875094),(1401,936862535503896711),(1402,14094508182),(1403,299615645461891771488432029721),(1404,102816082649247),(1405,9039931536143424225474),(1406,544757696257681158551681302668),(1407,1026944424662892738),(1408,115462613680263),(1409,68917073743777711762530454),(1410,8892357587952331268290),(1411,1116998273120706712),(1412,5111783787408652626005325860470984),(1413,1026944424931295426),(1414,7084382990303170535576),(1415,75264635363109006095352008),(1416,1121515066820534441),(1417,1693488158186733624),(1418,8486326530506415587462),(1419,106115020226720),(1420,8412728722437417648273),(1421,134702725243050),(1422,720663361889640587),(1423,1094477526070509718),(1424,1013428677173059743),(1425,136905573081145),(1426,1094477526070542490),(1427,869297544030929050),(1428,106115221528736),(1429,123709823721632),(1430,9335169527061367455961),(1431,1121530462131003561),(1432,1013397337668722827),(1433,12987016787981636993041),(1434,869295894763380881),(1435,1099011914909311159),(1436,16309223574),(1437,1085491220019650705),(1438,133605831123098),(1439,123709152272538),(1440,139104597319868),(1441,136905573990569),(1442,1400655221998616608),(1443,19647110851799450076315670),(1444,1292586425544015904),(1445,1139544862250991793),(1446,34155991763778151293124625),(1447,14094540954),(1448,6973675491067398676618),(1449,1094498968359362743),(1450,1013430876196315281),(1451,990907380568522946),(1452,16926990841650492131688462),(1453,102266796220470),(1454,100616656593031),(1455,8855450584058294812829),(1456,103366643826847),(1457,869298094524833945),(1458,8412728726838417309849),(1459,1292586425275514912),(1460,123708816728209),(1461,1008912431886819375),(1462,127007687565462),(1463,716156463458951310),(1464,87971601817742),(1465,1589814654229102662),(1466,29319698112943136233275424),(1467,102815746965565),(1468,29319698112917294823981078),(1469,13577312604388730871887),(1470,9335174029561080512725),(1471,12987052816778052313120),(1472,12987052816778924392473),(1473,869295894494970001),(1474,1035925232752582790),(1475,1139516820946149533),(1476,9039931532844889342146),(1477,55917283791708376690819104),(1478,824251651682672790),(1479,95669055742095),(1480,869297544769020057),(1481,55616491349509745386070151),(1482,14497235079),(1483,1139544862318362829),(1484,1139547611231748280),(1485,136904768421977),(1486,8486475166888452751554),(1487,75264044999737504878420162),(1488,326709291443578763060133405436107263696928),(1489,109413756493959),(1490,1121523865061089449),(1491,111225344855148633803726895),(1492,1585386372356341792),(1493,136904298954960),(1494,123709823778905),(1495,14094090329),(1496,8486331036855090659496),(1497,15906521293),(1498,130307229155533),(1499,1139516820207960209),(1500,950360688727310483),(1501,1121530463808970968),(1502,1139547611231781084),(1503,8412634140800210690201),(1504,1080992019110232231),(1505,864778000075071521),(1506,9298276039463033012434),(1507,16308625543),(1508,36574286156395326617550880),(1509,8929061901822569136274),(1510,29319845686895725909377038),(1511,3579082724901046706193),(1512,133606837731506),(1513,115462278439051),(1514,139104530301141),(1515,1139544312227045589),(1516,134156727894211),(1517,806232304901111955),(1518,76473561164708137047490754),(1519,127008090243279),(1520,7379494858986439647366),(1521,10551893412126692425745),(1522,1504311682318065678),(1523,279794095952431733781381193750),(1524,1121530462130938039),(1525,1121523315305357481),(1526,34155069322960886986653713),(1527,76471679376098848704438396),(1528,8486331036855090684078),(1529,1139540462862344379),(1530,133605428437197),(1531,136905506955469),(1532,9335174031210079256727),(1533,9298280542513306992820),(1534,67705712670180088998838368),(1535,139102516641946),(1536,1139544860908806301),(1537,8357145114802306061043868258205728),(1538,720663361621205127),(1539,8486475168537720193218),(1540,29319845722916825407619104),(1541,123705729687694),(1542,616568195125877223662843969680),(1543,123709823819936),(1544,255032272593907155633241767950),(1545,626472924366137526820678467778),(1546,76473745632148872733720770),(1547,34155991687204313848217632),(1548,1121523865061171383),(1549,932345738918355079),(1550,9335169527061367455956),(1551,16912678936),(1552,14094033031),(1553,118761349963929),(1554,11806461196059701379097),(1555,1139516820409286813),(1556,76171514204269011489185972),(1557,100953275647418391828496463),(1558,34156139337730741036646417),(1559,720663361889706126),(1560,1121521666105114818),(1561,139104530219221),(1562,133605831155925),(1563,118760544854169),(1564,1139544311555596466),(1565,130305953980587),(1566,824246703410585742),(1567,65289816507440175504367752),(1568,8412584596254762442891),(1569,127007687123079),(1570,62871706699349633019265160),(1571,9334894772295564476554),(1572,1139516821147566234),(1573,103366643826845),(1574,1135043461982617789),(1575,14094483479),(1576,100616052662419),(1577,1089975025887764626),(1578,8929066404872709161106),(1579,118760745910407),(1580,932333094467453073),(1581,127008090022023),(1582,9335115471767922434203),(1583,1121523865061171353),(1584,133605428011155),(1585,1139547610493149365),(1586,1139540462862295213),(1587,1139547609687875765),(1588,4219246330294658328979492876402824),(1589,8929070911221921120426),(1590,9335174022963406774466),(1591,842273746773524627),(1592,102816619479187),(1593,1135041812513849533),(1594,1121523315305275561),(1595,65288746528717261354746001),(1596,136904298832075),(1597,1103514961828012178),(1598,1139544862318100653),(1599,133605830877331),(1600,139104597278893),(1601,10551785325185745502233),(1602,9335174031210213744834),(1603,869297544769175725),(1604,1094478076094898330),(1605,73450729886136926427553966),(1606,6715326495144419672203),(1607,932332544577454225),(1608,76473745663680668939780273),(1609,9187564044322335940742),(1610,76171477315283363783172250),(1611,116009685147786),(1612,1026931779137937562),(1613,76473708738656327737770163),(1614,7490202335131057905798),(1615,1139516820946133137),(1616,1121502422705299616),(1617,16376553698),(1618,1139531665762771132),(1619,1026942225639629000),(1620,869297544030838929),(1621,9335169527061703000269),(1622,1121523315305160857),(1623,8744783628215627874498),(1624,76473708765688919074701484),(1625,87421510336647),(1626,118761148563591),(1627,846779546028163211),(1628,4464548965583463874585),(1629,1445681871819456526),(1630,8412728729037172129949),(1631,115462278439071),(1632,102816485294234),(1633,819754099772031030),(1634,9335115476166841483452),(1635,8744783635362990350530),(1636,1139513521471725722),(1637,1139544860908757171),(1638,14765605011),(1639,1013397337870123150),(1640,1932165742687092768),(1641,1094478076094881962),(1642,1013430876330533009),(1643,869291496448458905),(1644,869287647553724561),(1645,1139516820744831129),(1646,106114483200145),(1647,1094478076094660755),(1648,869295895300268189),(1649,7121294492848293650486),(1650,139102986313901),(1651,15532703509397612847192),(1652,73450582312183234219262006),(1653,869295894964723857),(1654,869296444452053046),(1655,1008906933858443360),(1656,711654512695975969),(1657,936862535503716487),(1658,9335079437474217869466),(1659,9150593986187239162008),(1660,9298023808193931870364),(1661,9298023808193931911324),(1662,6899906535768877908119),(1663,873796744135131270),(1664,8966135548799832473746),(1665,1121496924475826326),(1666,10738720915),(1667,1035943376841785487),(1668,1035943376841785478),(1669,1035941174060408966),(1670,16309305522),(1671,16309305525),(1672,1094498966748709010),(1673,8929066404873044705419),(1674,1040432681274695830),(1675,117111881121927),(1676,102815075917971),(1677,5866749245605387747352),(1678,1135013221251162159),(1679,8523422699330777702594),(1680,8929264569304701395113),(1681,8855274904080005603375),(1682,15369437304),(1683,7084198295981418356761),(1684,1085473625619234989),(1685,15638012054),(1686,1445686270402904102),(1687,134706416558269),(1688,9297870667660967288857),(1689,101167352135839),(1690,626470808413911803491448381575),(1691,139101778206877),(1692,8855148809893817745441),(1693,58639691477383589835980938),(1694,8486511180284925698087),(1695,8929093430319905046642),(1696,1139531665762648237),(1697,9335174031210079281335),(1698,711647911263723535),(1699,927828394320977935),(1700,13577312602188029493265),(1701,1121502422637977753),(1702,842261101920100502),(1703,8928926776787827171359),(1704,8855274911783164182555),(1705,12987070831177165439005),(1706,160949132097932079029763121166),(1707,12322934001327489499150),(1708,7600923336362504347663),(1709,8929021365024385925136),(1710,9150620988537844391975),(1711,8412584591307564245127),(1712,564559297937638673671957897362),(1713,57128607958316401283940490),(1714,837768498281513018),(1715,102816283967647),(1716,990907380434223279),(1717,810742502202261534),(1718,56221876731642478905729159),(1719,8486448143090188738710),(1720,475424289898909977107539697697),(1721,842260551761551502),(1722,7748465777505060724878),(1723,7084391984856363483200),(1724,102816753819818),(1725,1099011912359174291),(1726,87421443252359),(1727,76473487157030168680571050),(1728,824246152782233734),(1729,65289410570967669760229511),(1730,130305819533484),(1731,1139544858761191562),(1732,5111783787408652625982233968566452),(1733,9335169510015111635099),(1734,475425499119949553959544037409),(1735,14765211795),(1736,833262149740863630),(1737,1080977169931051089),(1738,8264857502583775559738),(1739,1099011912761753775),(1740,36574175471427282584936465),(1741,13023838208638473871374),(1742,131957301805227),(1743,7748425240711105986695),(1744,87971601817747),(1745,8301958174457740894356),(1746,8966153560996902494342),(1747,55919534564749182701256838),(1748,45944568216195854194188321),(1749,115462546604170),(1750,96217939001479),(1751,100617260753031),(1752,1121502422503882858),(1753,824246152782291087),(1754,103366643761311),(1755,73146948904731627220058258),(1756,4178656753193337445729113929236614),(1757,869297544769216672),(1758,1974499),(1759,73146911988722732079726738),(1760,1139547611231781052),(1761,1139544862250991788),(1762,9335133471323024957600),(1763,1139513522210095274),(1764,55617118610871343442477204),(1765,1121502421899878560),(1766,1139516821147615392),(1767,7969939295830436675730),(1768,8412728724089973784721),(1769,9187577558973266985127),(1770,623997044361407791257462669479),(1771,133053390503966),(1772,12483543070),(1773,7490215850328657715346),(1774,1139547610761617589),(1775,98967590600851),(1776,810742502202245148),(1777,8929151952371149299727),(1778,9335151504963860447420),(1779,8892357580805304238225),(1780,9335174003719671251113),(1781,72846193360509896266252482),(1782,16241639454),(1783,120960373448861),(1784,1139544860908757149),(1785,794833976715789493584905240608),(1786,138550948642846),(1787,9187347846252058771629),(1788,1121502422369714342),(1789,623995229164667742869735792818),(1790,5829855740962542395422),(1791,869295344739156113),(1792,869295345141883040),(1793,7121271974300937879709),(1794,134704335896755),(1795,1049465171041706152),(1796,1080981022584717456),(1797,873790147602374790),(1798,9187451432342224560278),(1799,1103483076057931942),(1800,1013425378637856907),(1801,8597218685024296616130),(1802,1139516820946280621),(1803,8929061902373466046630),(1804,941344690761965702),(1805,7121294485151041167390),(1806,626464157735231702525732356240),(1807,9187347845151808798750),(1808,842273746303697030),(1809,136903292166328),(1810,58639839069350577686372486),(1811,716156463526002742),(1812,896308694488260742),(1813,564562320289099202343851950216),(1814,7121262966551994310710),(1815,8412728714191080497306),(1816,1026944424931434690),(1817,1013429225384230936),(1818,65288783476248604570755208),(1819,616555801939071663091001532552),(1820,120960373604556),(1821,9150688559029829476539),(1822,74960522101592658407694488),(1823,9298276039463032750258),(1824,837756402579759239),(1825,1139516820879220912),(1826,38219199401075877707236701706165542944),(1827,599232499111769452597506064552),(1828,101167351849095),(1829,824246703410618515),(1830,75264635363083714307678375),(1831,16309338290),(1832,1523837),(1833,75264635363083714307678358),(1834,7084252339176946802713),(1835,7158160953349493571718),(1836,720663362090942603),(1837,788217906391654539),(1838,824246703410593945),(1839,1099011915244781735),(1840,8265069165717538734161),(1841,76171514204269011489185942),(1842,58337459954917691727519774),(1843,1121523865665151159),(1844,1121530462734917815),(1845,9150675058121249792105),(1846,1117019159009247337),(1847,13087727775),(1848,824254949747802251),(1849,66498041368780108440174737),(1850,6715326496793754263686),(1851,9187564022332975931565),(1852,8966135552648190288023),(1853,8966203106642600845463),(1854,103366643605651),(1855,869297544702107822),(1856,1139540463197888699),(1857,101167352135833),(1858,475425499119949557809109803041),(1859,1139543211641364653),(1860,124806851911818),(1861,8929151952371149709393),(1862,9335169527061702738093),(1863,990909029835964610),(1864,139104060448956),(1865,8412728729038312980637),(1866,7084387477404552478753),(1867,124806650757288),(1868,8412557571359201657000),(1869,1026919682631073959),(1870,8412526040113757872262),(1871,869297544769167533),(1872,8412728726838618710210),(1873,1121502422705234089),(1874,41875732793879927379801613684080050376),(1875,13872496542763753201720),(1876,16309223559),(1877,123615100178952994481725446),(1878,120959836577949),(1879,68915671624569631903293594),(1880,68915893003520062491336849),(1881,101167352062087),(1882,1094478076094898346),(1883,101167352135827),(1884,1094477526137757831),(1885,68915671629080378624761991),(1886,1121531011484033174),(1887,9335169510015715664027),(1888,76473561128669443014492310),(1889,76471679376112044857458838),(1890,9150593983438795243670),(1891,76171514204247570341306537),(1892,8486344547653704114310),(1893,69823878640316744065187990),(1894,16912728094),(1895,824242854247350406),(1896,9187568552321285021865),(1897,1013428676367556761),(1898,87421308977176),(1899,1139513522210095258),(1900,16308854923),(1901,626455695217650459816328478784),(1902,16309362842),(1903,810742502202212376),(1904,98967590600810),(1905,1026919682631098536),(1906,1859751),(1907,8486430115490425069607),(1908,13825949774),(1909,106394401359084189374939168),(1910,1974318),(1911,1982650),(1912,1139544861982597307),(1913,1769667),(1914,927839939864977546),(1915,1139543762806513837),(1916,133056342835259),(1917,133605964857494),(1918,16309362889),(1919,16309166281),(1920,87421711687819),(1921,75264524470952838343073969),(1922,869298093987979409),(1923,7969939302428915613830),(1924,16376553650),(1925,720663361889624199),(1926,11806425149670160719904),(1927,11806208974138932191257),(1928,68915671629080378624622727),(1929,873792346222944394),(1930,8265069139324829949967),(1931,23878056036510077672480790),(1932,475425499119949557807834734625),(1933,138553498271803),(1934,2398328957001978265617),(1935,8855301948225745174700),(1936,869298093920878737),(1937,138555110088899),(1938,8965986917367544127627),(1939,1099011913835569335),(1940,124806113878154),(1941,869298093786661009),(1942,1013416029702013070),(1943,846779546430816403),(1944,932347937874485393),(1945,56825417187140972093513867),(1946,102816284008587),(1947,1288112508703596570),(1948,12987485162342346924063),(1949,788217906391629969),(1950,1094498966614499475),(1951,54408192786748712834834463),(1952,1121530462734844057),(1953,68917073725751215135105169),(1954,8412728714190879137937),(1955,13577312602188029632529),(1956,106115020071065),(1957,1121529912375124149),(1958,67797767492822911137718506662618742816),(1959,626472622208469602206330650777),(1960,68917073743777711762563266),(1961,564568668109027014758045581457),(1962,42041886293348810070098561461151539345),(1963,8412728728487013326993),(1964,1139547611231649980),(1965,869291496448450713),(1966,299615645461932311582263738393),(1967,15975236169797300600849),(1968,1121502422705283232),(1969,75264044999732556740444320),(1970,131956832059439),(1971,62871263855890825760325768),(1972,76472970819351583693226144),(1973,1089998668676251814),(1974,1292559484488859662),(1975,623997044361407791257462661287),(1976,139104060121269),(1977,626472924366146514227314466984),(1978,1139544311555612853),(1979,8929093428670369226921),(1980,2398346971400487747601),(1981,11806461178467179749408),(1982,9150404801458388541468),(1983,76169411027718040785748122),(1984,1445673074652561422),(1985,65288783422201560281809041),(1986,1121515067961442473),(1987,106113543643278),(1988,869297544769151130),(1989,15033409632),(1990,138550679789622),(1991,9298262516566905512115),(1992,9187568541327712297144),(1993,1035937327380496551),(1994,10551893420373096783894),(1995,1139547609419391129),(1996,1012654901145611788609271324687),(1997,75263602025642968384438417),(1998,23878683284360327426474001),(1999,7158165463545855164550),(2000,1876083),(2001,16644980856),(2002,106113543676046),(2003,279803768724178326555694850080),(2004,123314123386407213708361757),(2005,1585388571379499040),(2006,16617317571321613030285861654378921990),(2007,130306893521050),(2008,6491118844266153468700924303376398),(2009,1121528813870317752),(2010,8966158054153451397289),(2011,12322861933837510909966),(2012,76472675437228434505547921),(2013,53198971783200660266270860),(2014,626466575550026989830371754123),(2015,927844337978490958),(2016,16913268832),(2017,65288783485260751829147798),(2018,136905372278937),(2019,2914887322415409610766),(2020,8264983604474263158880),(2021,62870046285209169762017416),(2022,623997043402050974995499638963),(2023,66800826302568819349110920),(2024,106691651544554202632413198),(2025,702640713217089569),(2026,626472924439888456175079284882),(2027,55314186107630342338822174),(2028,1022417731935420554),(2029,16913399920),(2030,8154420235271450837128),(2031,1094478076094881946),(2032,9150512902143969075257),(2033,65289853400915678606860424),(2034,102815075917974),(2035,1121530463137374361),(2036,139104060145821),(2037,1080962878159519856),(2038,138551350878272),(2039,93698687838172068329078806),(2040,5801279234161443803717103689916438),(2041,7084252339176946802719),(2042,58035339130936131205513280),(2043,102266662387880),(2044,1026919682966642856),(2045,1094477526070583435),(2046,1067478468093370536),(2047,2064626),(2048,16242180192),(2049,10551803340134145040398),(2051,9664159760),(2052,16644522104),(2053,12483493912),(2054,1139544862251032757),(2055,68915708536077675792793768),(2056,869298093987930257),(2057,1094498966950027442),(2058,76472970675220451356410024),(2059,1135009372759752872),(2060,2064570),(2061,12483739702),(2062,98967590600829),(2063,138549069176862),(2064,123157785436256),(2065,15033909344),(2066,1080963428250927248),(2067,7600896314764337471503),(2068,138552290164795),(2069,138553499009120),(2070,106114214731921),(2071,1008893188419747873),(2072,869297544030847121),(2073,139103322112160),(2074,8855301930079440609313),(2075,864774697848676383),(2076,711652310518341665),(2077,41210936217145906895905963693830430752),(2078,711654513232846881),(2079,9150512885652569923662),(2080,9150422813660022513722),(2081,8264843959342521901081),(2082,12885844032),(2083,16241918016),(2084,12886425664),(2085,623996742166783301163481809052),(2086,97318457401482),(2088,810742502202146832),(2089,54408008319310178454085665),(2090,1139516820207952017),(2093,1121502421430018193),(2094,279803768576604378913216659487),(2095,138551015956659),(2096,45944494352646820818788433),(2097,711652313672720417),(2099,8929075414271926919334),(2100,465519862336850895076083253388),(2101,6789212565475876470904),(2102,616566985831122729758635704488),(2103,73147133381172415805235314),(2105,626472924476817994559859818664),(2106,16107651184),(2107,8965959893569615552647),(2108,76473745663680668939780263),(2109,15436562534),(2110,9298276039463033053394),(2111,136354944974926),(2112,127007687237782),(2113,1026942224766820502),(2114,133605763915936),(2115,569521333595312034896233693334),(2117,10469466140),(2118,16309428402),(2119,133606837543095),(2122,69520355917831526730317998)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577735,get4 s2577735 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577735 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x151c51884f909b5 0x29c253858f0b16 0xcf476c83e489f3 0x68482288ef200b) (w 0x411a822c13f10c6 0x5c2822d045113e 0x282c2c589930396 0xebc7c1504f894e)) (q (w 0x1b6415c8fbc9f07 0x96415c8cb08db3 0xf8419d8333067a 0x3fd27dec40707c6) (w 0x20f40fb881b0316 0x2048224d779aee 0x2d341d087c29feb 0x3912822c615131a))) (q (q (w 0x411440289510742 0x2040a281ed0146 0x3c724a8cff50596 0x20143ee884b0742) (w 0x4427c47dda08a 0x391638b81de89f3 0xc0c27280a10d5a 0x411427c87fca08b)) (q (w 0x26341d088030fd6 0x13e448e5057823a 0x415c49c884b208a 0x24e608e87dd8fba) (w 0x201a374c6350dd1 0xe8482bc80b0d9e 0x1b3c4a75059931a 0x227c82c906592a6)))) (q (q (q (w 0xbd416589511272 0x3b245d049399fea 0xb2c040893912a3 0x24e40d089509273) (w 0x391249cc2cb0102 0x41843e186ad0126 0x13e24a8c55d0606 0x2544822903f1006)) (q (w 0x15740a289518fd6 0x922722c1a1023a 0x79c05180691992 0x282c22f4cc983da) (w 0x1f04356504588ca 0x40fc27280a1099e 0x33243f58515208a 0x157440187fb0606))) (q (q (w 0x16fc2a784610a9a 0x1fbc72281a10aa6 0x20449c855d1d92 0x24e67fa82cb05ea) (w 0x101c664c18707e1 0x8545e187e90ff6 0x20449c81ef041e 0x2a9249ccff505ea)) (q (w 0xf941f082b107ce 0x416609c89389c8b 0xb942c58cd10e71 0x264a668c2b100e2) (w 0x14542c58c3f094a 0x413c5278d6f0b22 0x33441f1851307ce 0x9cc540829f04d2))))) (q (q (q (q (w 0xc0c4c68393071e 0x416400680110596 0x419417a8ff51272 0x95a668d059113e) (w 0x413e1f183e10676 0x26341c98a2b1f3d 0x28ac42b87649457 0xf9c52785910b12)) (q (w 0xc0c6688ad7209e 0x28ae49c82cb1fea 0x14ac3a04cd18342 0x1dfc4d0825d0b8a) (w 0x13ac277898b0ea2 0x76c5bc871b0e2e 0x1d0408e8a528e83 0x92c3a787610efa))) (q (q (w 0x6740c987650eba 0x28ac0bb8cd1033e 0x195a125c2cb1fea 0x25123aec1ed016a) (w 0x13c61f4a2b9f42 0x1b64518804f875e 0x162c28a85ad1456 0x3346008807117a6)) (q (w 0xebc7e18f83048d 0x3e0c51586d89f07 0x144c2a6851501f2 0x227c3ae8cd107ca) (w 0xbd42df80810272 0x92e12585531272 0x1d7609c8ec914a5 0x1d72125c9390496)))) (q (q (q (w 0x92e49c824b0342 0x397440888411f79 0x83c0f7893905ea 0x1d767fa824b0406) (w 0x24e60cc818f1021 0x1df2668c1311fad 0x1d827d0c195030e 0x24e47d088110316)) (q (w 0x92c10782030eba 0x6b41fa424b9fea 0x53461285c506b2 0x1c343a8877f0d66) (w 0x1c6c38b82fd1316 0x248405081df0f6a 0x213c78e87e109f2 0xb2c36a811d028a))) (q (q (w 0xa4449f88790796 0xfd61d089410db2 0x1d764b086cf12b1 0x20241fa8941913e) (w 0x23b417a85bf130a 0x25021fac24b0102 0xfd612583f50272 0x1db24a0c9830849)) (q (w 0xfd612583f51d92 0x260e0d0819f0ed9 0x40d21fac24b07ea 0x23b41fa81ef150e) (w 0x2692125c0810496 0x1f4427c88e11ab2 0x20f430a855d169a 0x47447388e90fee)))))) (q (q (q (q (q (w 0x4742ae895087eb 0x2040a283f50fba 0x4e408e82cb05ea 0x23a4413842487eb) (w 0x1e0c3ad8a8912f2 0x162c2c885c70f12 0x1ac4b98d931a6e 0x2040f680a3016a)) (q (w 0x1b4477d88ee89f3 0x1b4447747dd91ce 0x1f763ee88c292a3 0x3ba42538ae91ddd) (w 0x1854181899709ca 0x153c28e886492e7 0x25cc2a988658a9a 0x209c52749738596))) (q (q (w 0x24724bcc5910b5a 0x162c24d84a720ba 0x3be24c2c30312f2 0x26142a9854d0a3a) (w 0x1f744b988d11096 0xbd404083f509f2 0x1f0a1fac24b0596 0x1fda27cce5d163a)) (q (w 0x397458e87dd9a4e 0x13e46ec497383de 0x412410b8203042a 0x92c04083f503de) (w 0x92c040904887eb 0x44c116816a89f3 0x96412a838c930b 0x26944da8eee934b)))) (q (q (q (w 0xe8456b900b0272 0x26d6165898d0726 0x98c09c8efb0cd5 0x1fbc3d0825f04c2) (w 0x154c2ae85f115a2 0x222a335c5bf136a 0x148c2c489790aa6 0x23443b286d112a6)) (q (w 0xfd412582f50cd6 0x19ae16584f90606 0x1fbc3b08cd103cd 0x375c2d68c608ecb) (w 0x20dc40887a1906e 0x83c10182150eca 0xfd427c866b03de 0x1fda1fac24b05ea))) (q (q (w 0x7ac40d81310412 0x13e603381ef030a 0x1fa2335cff31079 0x1fb43fc87eb0e82) (w 0x4e44c683a11002 0x401c81d4741823a 0x2e1414f80e4936b 0x13743a089b5071e)) (q (w 0x26345a689970726 0x18418181770c2a 0x412403381910336 0xfd404082cb0496) (w 0x161428e8952853f 0xa7c46889790da2 0x92c824806f0606 0xfd404082f50596))))) (q (q (q (q (w 0x219409c900a853f 0x92c14f85530aba 0x3f409c87ee853f 0x269436989068e83) (w 0x1a1a432c19710c2 0x41477789798f5a 0x26924dac1a30206 0x26d40c685ad142e)) (q (w 0xe4c1d0874110ca 0x2196165907b131a 0x224a4d2c1971b01 0x1d045d781050a3a) (w 0x412414f88650aba 0x20417a824b07ea 0x61409887e8853f 0x21960c888108e83))) (q (q (w 0x2194033874103d5 0x6240cb877c90cb 0x1d840c688109127 0x80c10a88651126) (w 0x412414f81ef041e 0xa7e125808107ea 0x92e14f824b20e9 0xaec1f2833d208d)) (q (w 0xe3c09c87c2853f 0xbec18582f9014a 0x309421184250726 0xfd615d83e307ce) (w 0x1454432c647159d 0x16442c58589094a 0xfd43ac89f3058a 0x1b6413f8655073e)))) (q (q (q (w 0x101419e829f1456 0x20415d83e307ca 0xd5c3d58526853f 0xe4c3588423084e) (w 0x17945e5838f0cee 0x94c2fd85f704e6 0x129c77442538c2a 0x171427285910b16)) (q (w 0x147477743578b92 0x94c230855107eb 0x1ad41d0900b0272 0x1d6c00686d50c2a) (w 0x262c3bf878b0f12 0x412483d83570f02 0x4e41fa8bae84a7 0xa7c129855d2016))) (q (q (w 0x94e12582f50102 0x268a14fc5170d09 0x1474409811d0272 0x1bc32a8dd91dde) (w 0x94c12581a10336 0xd5e76787ee84a7 0x1e62116c22d0399 0xf221fac8610da6)) (q (w 0x3e7c12f82630296 0x3b8a1abc5f106ae 0x4042f98c6f04fe 0x3bba293cb53166e) (w 0x28aa2f2c7ad18fe 0x101413f8ee30a4e 0x31bc1f28ed70f5a 0x4fc00a833b209e))))))) (q (q (q (q (q (q (w 0xd5c2fdc5e50a4f 0x92c17a85bf0102 0x16fc1ab47ab84a6 0xe4c2ef85f890c3) (w 0xe2c343868904e6 0x185477786850722 0xe2c3448b8a8bbf 0x6344a988270d0a)) (q (w 0x177c47488d10da2 0x3f4082819f175e 0x94c3d588610206 0x80c40842538102) (w 0x1d922efc66b041e 0x101c76d85cb0406 0x3634742814b0bbe 0x3ccc2ef45f983de))) (q (q (w 0xd7c1b081ef163a 0x16b42c44347868e 0x1b4610a87648cd7 0x1fa23b2c407209d) (w 0x13e40c2820f042a 0x1d823d5c00d1ae2 0x35dc0c588278406 0x209c43148618bbe)) (q (w 0x20dc39683f4904f 0x218c6b88da89127 0x3c6444987ab032e 0x80c6ec47ab83de) (w 0x17e600685f92092 0x1d943d082032091 0x16fc2fc8357002a 0x209a2fcc5df03de)))) (q (q (q (w 0x17e43b2c191031a 0x20412987ab0bbe 0x1db2129c24b05ea 0xcf43ae45f98bf6) (w 0x17e483a82bb07ca 0x92e129824b05ea 0x94c125898320e9 0xd9c0b283c88497)) (q (w 0x222c1c8810904fe 0x4fc19f85210cde 0x129c5748fa28213 0xf8419e8fa284a7) (w 0x1474367896685eb 0x3ffa2fcc58912ba 0xbe4592827f0db2 0x1f9445180a50576))) (q (q (w 0x109417d830b0606 0x164416287890eb6 0x249417a83e70bf2 0x94e804894904a6) (w 0x3b2429381091ffd 0x42477d85fe8213 0x25241298787027e 0x20412588f112c6)) (q (w 0x67c0d087868213 0x92c80481090496 0x392c78087868213 0x80c41787e510a6) (w 0x4240f7820f042e 0x426040824b11e2 0x392125c54103a9 0x3b241ab42538092))))) (q (q (q (q (w 0x149e65b904e85eb 0x202a2a0c259188d 0x2ee2129c7e304a6 0xd8c66545f9820e) (w 0x2c9476c8c468bf7 0x1b3c3ef45ff867a 0x19d4284866f8fc6 0x1b7c52782fb0602)) (q (w 0x1b641f1862307ce 0x1d76515859100e2 0x15742a6813920ad 0x117c17a875d0aa6) (w 0xb2c2df8a2b208e 0x16245a7858f0b4a 0x4247ff8ad70102 0x21347bc87de8ebb))) (q (q (w 0x21447bc87e28f0f 0x126402687870d9e 0x1e8608e85470a86 0x3eb23d5c9931f05) (w 0x1e1c65c811f0242 0x2414414884d100e 0x1722090c8751276 0x1f8c74583011fa2)) (q (w 0x39c6a381210d9e 0x11dc3d087ab048a 0x3e433286630cce 0x16fc28a89c708be) (w 0xe7c8238a2715ae 0x1e843d590568243 0x117c07c86650cc6 0x4842ae8515138e)))) (q (q (q (w 0xf941f387b30dc2 0x129c36c851307c6 0x15c035807100ca 0x16fc040904705ea) (w 0x162c3ae82cb15ae 0x3ffc0848a271956 0x914073866e8243 0xbec18089cd0f56)) (q (w 0x2847ca82e7023a 0x18c03489c71bda 0x1c048238a2b0562 0x30fc3e146638e42) (w 0x19d424685090922 0x108c17d83010726 0xf9c36f8cb9149e 0x1e243ad866307c6))) (q (q (w 0x411c2c885bf0b8a 0x123651586d90c46 0x154c2ae804f20ad 0x99c1cf811b091a) (w 0x215c51886d90c9a 0x16fc0408a2b05ea 0x16b41658ad70212 0x4847ff85a90b4a)) (q (w 0x4243278eef0eba 0x48664a9018809f 0x402c7f8855d1691 0x271c08e81391bb2) (w 0x96403584a71df6 0x163c34385910b5a 0x1eb456b858914f6 0xbd62ff85e50596)))))) (q (q (q (q (q (w 0x136311804d0931 0x13c090851d05e9 0xd5a027c1090c9e 0x16fc040819f0342) (w 0x66c4d24121809e 0x4860908eee85eb 0x1e2439081db1bb1 0x157480543578b8a)) (q (w 0x2bc408e813906ae 0x161482585910b52 0x29ec12c806f0322 0x147468682f516a6) (w 0x26dc0bb85bf0be2 0x13e02781210f5a 0x48610b82150f85 0x7bc4b98131163a))) (q (q (w 0xd5c368886286af 0x7bc0ec883703ce 0x6641078fa086af 0x8543a0448d9aee) (w 0x19c27c81eb041e 0x63c43044f983de 0x83c3be45098bbe 0x13e443181890be3)) (q (w 0xd5e0f78c5106ae 0x15b44c984a51931 0xae475744f98022 0xccc27c8c77210e) (w 0x239c27cc139162a 0x80c42484f88bff 0x16fc4e188270bfe 0xd5c2ef81ef1786)))) (q (q (q (w 0x2f0c09c8b1489f3 0x270c41384f9068e 0x20402785bf06ae 0x3b244a888c2868f) (w 0x375a27cc081068e 0xd1c76484f90406 0xd1e040804f06ae 0x16242d687ad1789)) (q (w 0x7bc03c85a70a3a 0x177c2df89c31786 0xcfc095862c89f3 0xd1c27c88270a46) (w 0x13c1ab85df1786 0xd5c2ef87650102 0x193c027c04f0102 0x8343e8412b8212))) (q (q (w 0x239a1a3cfd31036 0x271a1abc8490406 0x3bea27ccdb500d2 0x18945d245a7827e) (w 0xa7e34b829e8bff 0x13cc509851715c9 0x18b619d8c468c47 0x3272331c4a50b09)) (q (w 0x34240f6858b0a3e 0xf22332c14505ea 0x9647cf83910262 0x1b46131825f04aa) (w 0x162a3a0c13f1a15 0x2b223aec4a50342 0x198c71c47658a3e 0x1e1e181865c8cc7))))) (q (q (q (q (w 0x159c57f84bd1659 0x1eae2228ea08f43 0x20de27988831425 0x52452b44fb89f6) (w 0x117a430c00b002a 0x159c2b289491226 0x224e7528b0e9107 0x1f0a451c19d07e1)) (q (w 0x50c60249138416 0x254657c83e49293 0x146e22d851b1c71 0x25ce10382110f89) (w 0x1fa24d1c13d1371 0x4bc55849139226 0x26d628f8daa934b 0xe24dcc211002d))) (q (q (w 0x3bcc68f40398e1a 0x3d1c3ef4a7b92da 0x2ac611285d6950f 0xf0e34883c31eb1) (w 0x1db2572c22b0bad 0x231a587c1950332 0x12142a44b1595fe 0x111c00a8d009693)) (q (w 0x3bfc5854b4d8892 0x2ee607d81189717 0x7b25e5c1991661 0x30960a18c058176) (w 0x5b40b983670235 0x244e4b98912987f 0x22a2637cae31151 0x20f46ac88e91822)))) (q (q (q (w 0xbc015854e9823 0x7fc0fa87c498ef 0x1ffc2e188448f8b 0x174406d45c3a0c6) (w 0x24b410188ea992b 0x20f264ec84d1933 0x32de40d87f703e2 0x3382665c1fb0fd1)) (q (w 0xc8c0754cd1876e 0x342e0a18cfe99c3 0x25fa68fc1fb11bd 0x171a693cf0f0246) (w 0x356627380971b36 0x4843ff82110fb1 0x35c61928dca8243 0x27f627389fd17c5))) (q (q (w 0x2e926bbcb1701b5 0x141c2ed4d818c42 0x1afc30086809b1b 0xef45888dca8c03) (w 0x332e0fa8cca9623 0x176a573c3bb15cd 0x26fa6cdc5070476 0x7d44224da988d6)) (q (w 0x177e2ef88e31046 0x20526ebca2503b5 0x51c62b48158226 0x3a1618184209c97) (w 0x1f7609087dd11c5 0x19d2750c1f3002d 0x8fc6c64ea5863e 0xd0c4c48e349b1b)))))))) (q (q (q (q (q (q (q (w 0x38d61a884269313 0x372a752c63d1d49 0x2f2c3e14dcb8646 0x2f2e103820b0fde) (w 0x1df449c8b3112e5 0x24e60ec8bcb0fd2 0x25ce3f582071021 0x50c0f580a91225)) (q (w 0x25ca49ccd191272 0x23ca4b9ccb71996 0x41b25e5c83103ea 0x297a65bcc190c42) (w 0x1efc6e74ccb84ea 0x3b264e288688f7f 0x3b3e1458147163d 0x176a76dc1871521))) (q (q (w 0x8746644ef98ad2 0x48c7ca4cc987f6 0x3c7615d82569e33 0x14c629885371739) (w 0x3e52799c1530399 0x8a42ed4a25944a 0xc2c3da4f838a0e 0x1c343aa4fa1812a)) (q (w 0x3ef60918a249f5b 0x3f0e408820b0f8d 0x201a5b7c13316dd 0x20e24cdc94f1336) (w 0x3ef27e9c8b10406 0x21344a7880704ea 0x370c5a58e3c9f7b 0xa8c6484e3d87fa)))) (q (q (q (w 0x3fc674b90729faf 0x3fce644806d1d69 0x76c4bec97d1e19 0x3f0e3e28fc29feb) (w 0x395e1c88daf1cad 0x1d1a81dc2a30e8d 0x2d0c36186e506ca 0x18ec31e845f0d36)) (q (w 0x2f62825c90f128a 0xcd48354bd98892 0x41663498b42a09f 0x2b5a586cb0d0ce9) (w 0x159c3614a15942a 0x3e467c885d4a0bb 0x1c141fe83b718d5 0xedc52183a8a0c3))) (q (q (w 0x1c141fe8de920c2 0x418604a81de8753 0x20b2831c09303bd 0x1c84830506d9e8a) (w 0x25418589e0a0c3 0x4140338766a0e3 0x1da2839c1eb03ce 0x1d9a2abc5570ab6)) (q (w 0x39640f58143027a 0x27d42e4455b843a 0x396632982ca93eb 0x383c36150879e1a) (w 0xff44ce4e0f874e 0x424625b845ea113 0x38265ac1471969 0x187c5c45093848a))))) (q (q (q (q (w 0x133a5c4c6c70d86 0x4fc3b350978142 0x68467e82f8a133 0x51c84c4cfd8576) (w 0x426e18587e2a133 0x40ea6f9cdf3084d 0x3db40ef503b859a 0x2d9a84ec0931edb)) (q (w 0x1d7a5b3cf9509ca 0x532296c52d01da 0xb0a3afc7951f5a 0x3c402d8023052a) (w 0x77c0ee82e905ce 0xb0e1a787210e02 0x3c4011805b0ded 0x3e540ee82e905ce))) (q (q (w 0x8e0508717132a 0x1d6c21382c30849 0x53407681da80b7 0x1c047d840ed823e) (w 0x60c3b340f18eb6 0x47e0f18d7d03ce 0x78e05480a30ecd 0x20b410b811f0fc5)) (q (w 0x214410a880b041e 0x202c09981ef0406 0x47e101821510a2 0x84c161c1331015) (w 0x1d9a7d6cf010fc6 0x1d1a094c12f0252 0x103420481bf15a6 0x23bc0f1855a95a7)))) (q (q (q (w 0x202c10987e3023e 0x156e09e8fad0252 0x156c41682090585 0x2cd419187468587) (w 0x5440a9811501c2 0x3eb61da87468ab7 0x15f418e832302ea 0x156c07180e103ae)) (q (w 0x1a827d8c90f128a 0xd241b88539193e 0xed471b81750326 0x2b4c48783230e8e) (w 0x20b40dc80850106 0xdc61dd8fac8693 0x3ec404183490862 0xac09a802715a6))) (q (q (w 0x23bc07e81910ece 0xd2641687e31016 0x1e409b812d0ecd 0xc8c7dd46a1905a) (w 0x73420684090e8e 0x156e41686a10ab6 0x1a860e7857d02e9 0x2162569c3710871)) (q (w 0x33c1918747022a 0x3ccc59a40cf95a6 0x156c0678083081a 0x202c3f1882d0692) (w 0x21440fe820103ee 0x47c47781ef0586 0xb0e4e6845e819f 0x14fc0b180eb0976)))))) (q (q (q (q (q (w 0x103459a81d3039a 0x243c4a2831d0106 0x4545c187468693 0x41ba2adc34906e2) (w 0x156c0b581cd0092 0x1d1a2adc34906e2 0x4540e3828d851a 0x380c3a3485986e2)) (q (w 0x21640b5804901b2 0x20b41a483710ab6 0x214410081f70fc6 0x47c47781ef03ce) (w 0x3d243a34349819e 0x156e1b8816b0092 0x156c0dd81150519 0x31dc3b341bb86e2))) (q (q (w 0x44c0b280e100ce 0x15f4075428d82c6 0x5a42a6455b82da 0x75c2c0855b10b3) (w 0x20c2068b35051a 0x243c4a281bb063a 0x8040fb87e3105a 0x33c08f88ef03de)) (q (w 0x65c0f1411f8692 0x624416820d0fc6 0xd2408f885103d6 0x7aa08fc0cf03de) (w 0x79c0c181bb83c6 0x82442887e3105a 0x47c40581fd0426 0x32f2067c1ef019e)))) (q (q (q (w 0x75a08fc5d71b1a 0x37bc46b418381ba 0x2da457f811e851b 0x24c40f7890f128a) (w 0x3a4c2ec411f819e 0x24c40f7890f128a 0x62457e4349819e 0x7bc57f855f097e)) (q (w 0x7e442880cf1262 0x243c1a4857d1016 0x47e08f87e3128a 0xd2606785a31261) (w 0x175a569cc190101 0x24c40f7811f0692 0x16742eb411f819e 0x1f8c4878dd103de))) (q (q (w 0x202c08f882d040a 0x157c4a280cf1262 0x24c448789451ba2 0x20b410287e3019e) (w 0x34fa1a4c80b023e 0x12541f8808f19c2 0x2bb40ce832d0b3e 0x243c4a288d71952)) (q (w 0x202c41682050fc6 0x176c08f8d4f10a2 0x7bc06789310bb2 0x176a1a4c6d50692) (w 0x7bc4878945113a 0x303a1f8c0cf1262 0x25141f88dd10b5e 0x33c49881ef121e))))) (q (q (q (q (w 0x47c41682050fc6 0x47e1a489691016 0x5b21a4cb0b0bb1 0x15a41f8c5d7037a) (w 0x9941358053113b 0x275408f81ef03ce 0xd224b4c0cf1262 0x243c4a2896913ca)) (q (w 0x47c067893103de 0x47a1a4c11f0266 0x14c43749698266 0x27962eb85db1da6) (w 0xdac0b5802517c1 0x29bc0b54aed8e8e 0x15cc5768267054a 0x27540f389e50af2))) (q (q (w 0xdc421c843512d2 0x33c49881ef0692 0x15a47694349823e 0x15ce0678931023e) (w 0x1d1c1b5856902dd 0x10e421a82d50ae6 0x47c067893103de 0x1f8c0f9882c8ae7)) (q (w 0x7bc214831d1b46 0x243c4a28b6506e2 0x47c0b280cf1262 0x1f8c2ad8f568853) (w 0xb64206882d03e6 0x5940b48429086e 0x24c40f7890f128a 0xdc41a48851019e)))) (q (q (q (w 0x235a0b4c11f0ae6 0x20b216cc3f9081e 0x1f8c0f984298b46 0xb6421b8969863a) (w 0x15cc1b881690bae 0x47c067893103de 0x21420b4c34910a2 0x175c1b8834912d2)) (q (w 0x24c40f7816902be 0x10da0b4c11f019e 0x7bc1b8816905b2 0x102c46b4169823e) (w 0x1f8c19187471a7e 0xd24428882d03e6 0x5a421c843505aa 0x104446b42d983de))) (q (q (w 0x5a421a82d91722 0x10a208fc11f03de 0x23bc06789310416 0x302a0b4c7e3023e) (w 0x5a406789310146 0x4a4530876685b3 0x7bc0b48d7d05b2 0x21440fa906c85b3)) (q (w 0x24c4487894505b2 0x5a408f88ef019e 0x243c4a28f5682d3 0x5a60b480cf1262) (w 0x20b40ff8a9110a1 0x23bc0b487e30416 0x82c4168189023e 0x5a43f181ff10a2))))))) (q (q (q (q (q (q (w 0x32f20b4c11f11de 0x10a216cc5d71f06 0x23bc0b4880b040e 0xd260678931023e) (w 0xdc603c8185039d 0x14bc14681890cd5 0xb641a485d91ba2 0x81c42887e3105a)) (q (w 0x5a440581fb0422 0x33c498811f11de 0x47e487894503de 0x27d20b4c9931015) (w 0x12dc596428d89ca 0x243c4a28aff0ace 0x262c3a8879e85b3 0x300a1a4c71b0e2e))) (q (q (w 0x58408c44298ea2 0x7540e9853b06c2 0x341f183e100c6 0x125402a4119831e) (w 0x2bdc328895280ab 0x47c0f582211016 0x13ac3d440b18162 0x185c36b852b06b2)) (q (w 0x1ad435985c90b8a 0x1d543ac898b13e6 0xc0c1d087950ebe 0x884196812882c3) (w 0x2c408e81611016 0x228408f890d1286 0x4c43c681ba8163 0xe8445e880b0442)))) (q (q (q (w 0x1d6c3ca8393072e 0x248c27285c90f12 0x22844b3811f0162 0x2445f2854a8163) (w 0x8846be81eb20e6 0x139435687c10266 0x248a094c303023e 0x4cc110812918b2)) (q (w 0x2c42a9855d1016 0x24c2058c8a112ce 0x4a626e84e50baa 0x10945d383e70dd1) (w 0x1e243c1875b1512 0x33c27283030b92 0x2db408e81608377 0x250c4b38af712a6))) (q (q (w 0x5a44988553121a 0x115c48789451826 0x16fc32c852f08b6 0x14e429b81bb1246) (w 0x24c2067c0cf0aa6 0x243c4a280cf15fe 0x193471c40cf88b6 0x33c4b0852f08b6)) (q (w 0xfcc78640cf8a6e 0x5a6182897a82c3 0x25143a38e991b8d 0x75610f8d4c8377) (w 0xf921acc19d0b15 0x36aa1b0c33b01fa 0x952295c19f0202 0xe3c1c582870676))))) (q (q (q (q (w 0x15ce3b984cc8a77 0x136a30bc3b10715 0x99414745838b06 0x31aa147ccf919f6) (w 0xd4463746ad9af2 0x1b5e2d98caa86a3 0x1ba61148dd10bb1 0x1d7e2db82350bad)) (q (w 0x1dce1148f831ed1 0x133408e90610ef5 0x1e0e04a849b1606 0x1e362db821f0bad) (w 0x1e7e5dd8e130d7d 0x36fa3d4c63b1c71 0x96246bc00d00e2 0xf846c086d91c96))) (q (q (w 0x1b1c42b86dd1b6e 0x254e532864f0d7e 0x33d424d817710e5 0x5400b49698b0a) (w 0x5dc43b497b8022 0x285c2c28cf50936 0x17fe2ff845e93ab 0x279609181fb1441)) (q (w 0x27d634e8d790d85 0x7d404c86eb03b5 0x1bae0fd8d268133 0x2886503804b01e9) (w 0x197a530cfe111c1 0x7d44104a6f8616 0x2a461f384030846 0xfbc14a80770e4d)))) (q (q (q (w 0xba4064865f069e 0x1e6c0b08795084a 0x1f043ad87010e12 0xf8a03bc20b0ef6) (w 0xeec5c8416187f6 0x1aec1b483c4852b 0x1c2608981ce869f 0x109c4cf83931735)) (q (w 0x1e943d1875b13e6 0x1a561db86948e4f 0x5a23d1cc3520b1 0x2a2439b865f0c62) (w 0x32ea0b4c3050e3a 0x2bb618187950142 0x28324f2c30313c9 0x41c1a24a0d833a))) (q (q (w 0x13c627885c69607 0x281c5b6c5791b35 0x8e48184b919eae 0xb4c56a4b9b93c6) (w 0x13942e44bbb8d5a 0x1a6c5108f5497cb 0x8ee11d8f970d86 0x1754372869b1425)) (q (w 0x146c595845e9443 0x300e66a823f16aa 0x3166135869d1b85 0x21fc637c3d71f5d) (w 0x32ee3488f59177a 0x33562008b1b0dc5 0x3aaa670cf7115a9 0x33e60ee81df024e)))))) (q (q (q (q (q (w 0x404c41a4cfb812a 0x349e19c826b1b7a 0x2cb269fcb0b0bad 0x12dc60e4b2d94ea) (w 0x36ac2c585150952 0x14741a24d4d8b42 0xa8c7fc4d4f8a3e 0x284a6bcc437086a)) (q (w 0xd543914bd797ae 0x53414c801b058e 0x77c0a7842701da 0xd562828b0a8533) (w 0x2b7c2c487b307c1 0x1622282c5a107fa 0x108a391c5851bb6 0x25fc21142998532))) (q (q (w 0x325c3d68b5292ff 0x366e15d89710512 0x36de41481f511d5 0x36fe46c83971185) (w 0xcae130825f0655 0x23bc4b383970f29 0x40dc4714dc7917a 0x380e3dd85889bb7)) (q (w 0x192616d86df0c91 0x1b7e1c98433146d 0x10e2172c30305c9 0x26761d68ca1133a) (w 0x2e9a71bc4930c4d 0xf3c55246fd8dfa 0x3e042124f33939e 0x28479983cd07a6)))) (q (q (q (w 0x3940258244879b 0x16b4518808f01ce 0x11fc3b443d38b42 0x19844cf85250962) (w 0x24c427285c70cbe 0x4943f186f71722 0x76c5f1809b013e 0x1c5c54489f303ba)) (q (w 0x1d443ab87591016 0x243443e84250dd6 0x47c48789451286 0x27e2b9865e8137) (w 0x363a2b9c4b31889 0x51c6bf4c458b42 0x191c6ce89cd04d6 0x3bba6c7ce4117e6))) (q (q (w 0x17546c787670342 0x37ac22f85d7046e 0x1684487851515fe 0x1e0c2c54d8f928a) (w 0x363426e87e31b1e 0x251457f845f0baa 0x168408f8923121e 0xbe23c1c51510a2)) (q (w 0x1b1c5f586570542 0x10ac3a3806700da 0x33340d1842d081e 0x1b9c5668c1d0b16) (w 0x2ed4259823717e6 0x25146f585d50bae 0x1b62d0845b121e 0x2fb438d849d0071))))) (q (q (q (q (w 0x22f40918c830732 0x8dc0bb882d0102 0x256c819858b12c2 0xb644b386d71016) (w 0x154c2b385690f42 0x12ac5aa87e300da 0x25144a1890d10fa 0x214408f8923121e)) (q (w 0x33343c140398b42 0x1b601c85a10b0a 0x1b401c806f0951 0x1624622878280db) (w 0xe62d0803900da 0xd14003800d1b71 0x89c11589310702 0x243c0ce88a307c2))) (q (q (w 0x215c6d5406d9142 0x3c3216cc00d033e 0x16b4756449d8dfa 0x101c1f180710dfb) (w 0x11c0b84783831e 0x14365af850c808f 0x36a2450c13702e1 0x87c595492388aa)) (q (w 0x2e1c5508d78928b 0x61c20383e3043a 0x3bc41c08c7a96bf 0xb1402d878897db) (w 0x3552622c0a10606 0x2d144e44ccd872a 0x2c44284b45872e 0x35560ce8f3a8163)))) (q (q (q (w 0x35e24f1c9e316c5 0x26f26c7c43506ba 0x185460b4db983f6 0x27841ba8a5e9d5b) (w 0x27861ca8db886eb 0xf7c0bb82b1139d 0x25f40ee4db99c8a 0x39146dc817707ce)) (q (w 0xa42a7497d8606 0x37e06f81829b73 0x127a0c1c0a109a1 0x1384576877100ba) (w 0xdf2011c0230306 0x425a02ec123072a 0x109c3a887c10046 0x1e9433040238606))) (q (q (w 0xc0c05084e500b6 0x138636c8a52893f 0x392330c23901d5 0x17fa24bc4971c0e) (w 0x32c03584c71862 0xac06086450f46 0x71417c810b0caa 0x35840e1821d046e)) (q (w 0x106470b905b1c02 0xe3c07f864f0836 0x245c54280c704fe 0x32e0ff90708183) (w 0x162c2c785431125 0x32c4798c290c4a 0x2154052806b0fce 0xb8401589ef19fe))))))))) (q (q (q (q (q (q (q (q (w 0x245c07f811d07ce 0x249c1eb833d12ca 0x2fec15382f90caa 0xe3c32780c1067a) (w 0x30654280c704fe 0xcf415387051ffd 0x25da065cc190706 0x19c624853317be)) (q (w 0xb3475880bf018a 0x31c6438e9f1a52 0xccc19e8be90196 0x32e1c18a850056) (w 0x3ac405f8067164d 0x31c6438e9f059a 0xe0c542802b0666 0x131e2a28f6a8387))) (q (q (w 0x19c62445ff8c3a 0x37a47588987017e 0x19166778934817f 0x2fc2b382cb1a3a) (w 0x32c0e18383150a 0x1d3406040bf8056 0x3a8c38283d50183 0x9942ff80bf0622)) (q (w 0xccc19e80cb0386 0x149a05fc3850706 0x4415d80670182 0xccc1c182650056) (w 0x3f32060c33d0ca6 0x2fec31384570926 0xe0c065c333067a 0x30606086530c9e)))) (q (q (q (w 0xcf43b386cf0f31 0x3ac421c41c38676 0x21140fd8dda8bff 0x17fc3b8cbc30ffe) (w 0x203a2ffc1ef0b86 0xf5421946c98d92 0x15c23d1cd6105f2 0x15c665e8b69046a)) (q (w 0x224e07282d10579 0x231e4638b9f0aed 0x16cc4bbc4051a81 0x70e0a381c2930f) (w 0x9944f7c1a10db1 0x70c539873f14a7 0x294a39fc383150a 0x2ddc2124a53950a))) (q (q (w 0x411c15887510342 0x29ce0ef8f6d0e2e 0x7bc4e18b050aed 0x24c33745778116) (w 0xbec193857714e6 0x19d22bbc08b0022 0x29dc028863b0a06 0x146157849502ba)) (q (w 0x14418a85770595 0x18846c086c10a72 0xccc19e8a53018e 0x440028385023a) (w 0x1cfc1c18a850386 0x1a9a028c33d1ffe 0x1420aecf8f0496 0x150c5974051828a))))) (q (q (q (q (w 0x2f4c36c8a310dba 0x149c03580c10b16 0x70c0d080050022 0x30c4697875c8497) (w 0x31c15386c70d82 0x149c1258cfd05aa 0x14199833d0342 0xe0c54281c30022)) (q (w 0xa9c065424b8596 0x2fec060865305f2 0xe141c18333067a 0x3060e182bb00a2) (w 0x1a6c36382ad01e9 0x7bc4b98f410af6 0x5547c285b8855f 0x2a140e681d320d2))) (q (q (w 0x140e63a8656862b 0x195a08cc5bb0231 0x16a437286b71ed6 0x15de0088c310a8a) (w 0xccc3208503018d 0x14412582e1150a 0x6841f145038706 0x15dc2818d9d0cdf)) (q (w 0x144542824b05c2 0xe0c19e83850386 0x19bc0e145038dce 0x1b643128a308cdf) (w 0x1b1c281866f07b6 0x441c2833d0aee 0xb841c18a850386 0x2f4a281c0510496)))) (q (q (q (w 0x140c7ff45778a86 0x12d42bb4503867a 0x4469786c31862 0x1b642994577950a) (w 0x195c6188c750d86 0x2a14008875d0b12 0xf5c19982e10aee 0x70c1c1824b0a06)) (q (w 0x60a125c051067a 0x24a2281cf9514ce 0xa9c070435786ae 0x63c7578079055a) (w 0x17bc0f785df1386 0x364c730892e8aef 0x7bc07089c28bdf 0x159c7c785d68cdf))) (q (q (w 0xa9c337873fa0ba 0x51419e8bfb055a 0x31c031806903de 0xe0c54281c30572) (w 0xabc2ef466f8666 0x31c3378315055f 0xcec1ed82b900c6 0x5140e180110666)) (q (w 0xe0c0f78435150a 0x63c46385de862b 0x19be0f7801107c6 0x1b0a39fc3830e7d) (w 0x1e40ae81cd02aa 0x17fc2ef89c3031e 0x10d418a866f0e7e 0x2a1412581450386)))))) (q (q (q (q (q (w 0x15da0aec1ef0706 0x2fec39f89c3014e 0x70c1c18333067a 0xf540f7824b028a) (w 0xabc36c431582ba 0x70c1998315080e 0xf5c1c18a85028a 0x31244ce42af82ba)) (q (w 0x5741ea83d7055e 0x14cc269415d83de 0xabe82e85671f22 0xabc16581b70c89) (w 0x51405f87a30496 0xe140e18011150a 0xccc1c1833d0676 0xa9c32880ca817f))) (q (q (w 0xcf45fd80bf0866 0xccc1c1824b00a2 0x6de54289ee817f 0x9dc61881190485) (w 0x6dc13282a71832 0x10d43828a850022 0x1684510411987fa 0x1c1475881190ace)) (q (w 0x70c00880bf07fa 0xe0c542824b028a 0x12242c186d8817f 0x28c4542848f0c4a) (w 0x4663638a850022 0x6de00281a10381 0x70c12583830232 0x12f466241198676)))) (q (q (q (w 0x1154251854509b6 0x2a1400881191862 0x4661c181c30496 0x151403984bf09b5) (w 0x1ce0088c310946 0x1cc3618d2f036d 0x4641ea83d7150a 0xcec1c181c30496)) (q (w 0x29cc6f64073867a 0x29c05b82cb15c2 0x47419e80730122 0x57412580510386) (w 0x14682f8145017e 0x1ce1d8862117f5 0x1cc1c78ecb1edd 0xccc19e80c70762))) (q (q (w 0x103c78d407380a2 0x3f5c70b40a79196 0xc7421c40b78536 0x25bc2e189ba817f) (w 0x29f208cc1d90fb2 0xec47da415d9a8e 0x1e540ed884e8383 0x3cda0e1c75b0e42)) (q (w 0x2a8477142778e2e 0xff44ce42af853a 0x9fc74c43159942 0x123e1c7838b1d3e) (w 0xa1c70286551a11 0xe3c1c58e531a2a 0x4062251c081075a 0x134e04083ad1c2a))))) (q (q (q (q (w 0x393448d869d2031 0x134c04083ad04fe 0x124c32986268a67 0x358470783630d82) (w 0x23dc1d68a850622 0x15de0408df901fe 0x419c3d68bf90369 0x10e432984330d1e)) (q (w 0xeb426985330aee 0x6d632a84a30102 0x10e4251c23f2045 0x4640a2884489a7) (w 0x159c08e82cb125e 0xa84569815909a6 0x19445c28bb10872 0xb2c1c08081075a))) (q (q (w 0x4661c2803104e6 0x24bc4b78a7d1089 0x419c16a904e89a7 0x1aac6ff8ca10872) (w 0x128c299cdf9075a 0x2d2a251c0810702 0x409470b90190d22 0x128c04083ad13d6)) (q (w 0x4062251c2cb0232 0xeb432887ad17f2 0xeb425190670102 0x383208cc1190102) (w 0x464251c0810ace 0x46616583812046 0x3ba22bbc5671621 0x210a08cc1b50232)))) (q (q (q (w 0x39a20aec22b02ba 0xc744f541b586da 0x1f5c0ae45ff881e 0x40320aec1ef1232) (w 0xeb470a891b0d3a 0x37e42498bc08c8b 0x19be19a8f4b0d2a 0x10d234ac5671c1d)) (q (w 0x4621d1c3a30d1e 0x22c04046c38c9a 0x1b0c46490290232 0x20475186448233) (w 0x191608c83fd0caa 0x24643288c8b2001 0x2041c083ad13d6 0x1914165811907fa))) (q (q (w 0x322c76380ca8c8b 0x1b0e1d689eb212a 0xa846ea8e7915a5 0x36c03986170712) (w 0x39fc3d686c307f2 0x2041d68a850ca2 0xe0448c82cb0702 0x185e08c86450596)) (q (w 0x9fc14382ed1d39 0x3a7c03982ed8712 0x2041d68a850c2e 0xbb230bc1190c8a) (w 0x2a1474f848f00a2 0x191604082ed875a 0x181c5e0473f8232 0x1e8e028838e8c0f))))))) (q (q (q (q (q (q (w 0x398a3ebc3ad1bf2 0x231e1d68f6f0c0a 0xb5c7c490830dcd 0xff47618705130e) (w 0xeb45428051118e 0x46404087d70c2e 0x20d41fe8dd49253 0x4740ae86511cfe)) (q (w 0x16fc4948a470716 0x8fc1d6873f0596 0x1f5c1398617062a 0x28d20aec1190102) (w 0x57419e8a470ace 0x185c04083ad0fae 0x39ec1c5415d8232 0x28d4542808b00e6))) (q (q (w 0x4640ae8e770fae 0x296c73f4617875a 0x185c7688e9d07ee 0x2a143eb8e771d76) (w 0x2040ae8119075a 0x148409f85508233 0xcc58f461788de 0xb483b473f806a)) (q (w 0xd841678e7c805b 0xabc74b8a489253 0xa7419e8b25059e 0x111c5a9496f86ca) (w 0x39f44c3c25704b6 0x3ca45a9499d9d6a 0x341b081011252 0xe444b78c888203)))) (q (q (q (w 0x227a4b7c33d0716 0x25bc4db810b0c16 0xcf400381010722 0xcf477283908203) (w 0x182c28e8b528c17 0x3efc1c98eb88c17 0x76c38b87511522 0x2384410884303ea)) (q (w 0xcf42018f7f02ee 0x208608c826b080a 0x111c0a381a104c1 0x208432887ad16a6) (w 0x100c7bf811d0202 0x4641358405067a 0x397c5404821828a 0xdb43478bd91b2e))) (q (q (w 0x51430549bb84ce 0x211437a88e293df 0x13d45098ae10fb2 0x3fec165865709b6) (w 0x350c2a385f30212 0xa7c3d68b530d06 0x1bc033841d12e6 0x47408c8011031e)) (q (w 0x27bc847882107ce 0x182c09c833d1376 0x7ec7fa82ca883b 0x1d8443587ef0caa) (w 0x4e420e88630eda 0x404847811902ee 0x27bc1f3860b023a 0xec40848ac6883b))))) (q (q (q (q (w 0x2a944a0827312e2 0x20f484e87d08deb 0x284c57085c30dea 0x4742a384db09ea) (w 0x21c42f98ee30272 0xb2c32b8b530d06 0x1c400882bb0f5a 0x2c94158898700d2)) (q (w 0xf9c0808119083a 0x27bc847860b1042 0x401220ec33d1376 0x7ec38b81db02ee) (w 0xebc21087fd0ea2 0xc0c14289710726 0x238448d884310d6 0x194c32882cb1242))) (q (q (w 0xcf408c89bb083a 0x20841f3811d0202 0x51c4f7908f0c16 0x51c4ce41018c16) (w 0x182c080841d9fe6 0x70c0ed883c8203 0x397440341c38e42 0x7bc0fa8207109a)) (q (w 0x392c5d284e08843 0x138622f8c311a56 0x1a0e2d48ca50b15 0x138619d805109c1) (w 0x192c7d1812b2001 0x361c5a08d9d000a 0xccc1f186a515aa 0x3ffc3418bff07c2)))) (q (q (q (w 0x2ffc34184e11912 0xf847ff8a2b15ae 0x1c1447744e19912 0x1bec1be805d0726) (w 0x29f40ef82fb0e36 0xc8c58d900e8d07 0xca45a5831d209a 0x263c3ca46f587fa)) (q (w 0xd261a48c829043 0xd1248dc19d12a1 0x1c462389418bf6 0xd6442b8c5512a3) (w 0x25424c7caab033a 0x25462c4858b10ae 0x6841ec8e8d0579 0x9ac6bf49ef92a2))) (q (q (w 0x20d41b18c6a9443 0x27bc51aca210dca 0x1dbc13a84629493 0x33e426782eb024e) (w 0x1c843e086331f2a 0x1e243bf8d590e02 0x13746f385c70fc6 0x22f4487890d10fa)) (q (w 0x3152231c0a1023e 0x133e16c84a900e2 0x1dbe30f8c3112a5 0x3a2c40581e316dd) (w 0x47c77585c70aba 0x2b8c1be41e39262 0x7a45b78227023a 0xbac0488de303da)))))) (q (q (q (q (q (w 0x78c3c487010e96 0x133c65f876f12ce 0x16a451885a10562 0x263c62a82750b22) (w 0x256c4878a2b117a 0x192c83282cb1ffe 0x674327864d05b2 0x2bfc6f541e39dde)) (q (w 0x24c42d086d70edf 0x3c4319877b1f6e 0x1f8c28a83011f3a 0x271c0488db31a0e) (w 0x28ac08f890f028a 0xe7c32582cb12b6 0xf9c327864d05b2 0x78c27083fd208e))) (q (q (w 0x18ce7778fff033a 0x34bc4e38e490cc9 0x18cc31083b10d82 0x138420084050e8e) (w 0x3ffc777819d03c6 0x1d9a0f1c64d0c96 0x150c3ae838f1d76 0x1d1c6c083b11862)) (q (w 0x243c51584e1080a 0x319c327864d05b2 0x18ce2c48eef1ffe 0x3ffc319895118a9) (w 0x3bbc327864d05b2 0x28847cd87468c67 0xac42b781370fc6 0xba4175880b0602)))) (q (q (q (w 0x199645e827500ba 0x392c3a3904b18c9 0xe1a4a9cc671b02 0x1aec20283d71d76) (w 0x30c431d8b970dce 0x1cdc332909912a6 0x1d9c38d871d0df6 0x64c0d081dd0236)) (q (w 0x28ac633863302ee 0x192c832811f121e 0x37b40508eef05b2 0xb2c326839f03c6) (w 0x3ffc04590470c9e 0x18ce0d08766870f 0x193416c84e11c96 0x19d2332ceef0c9e))) (q (q (w 0x19942318c6b2076 0x1b1c34e8d2f0db6 0x187c498882d0d7e 0x16842d68c3108ee) (w 0xe1c2c885a91462 0x256c4878eef1456 0xe7c32782cb1ffe 0xe1e0f18ded0c9a)) (q (w 0xe1c22b80cf180d 0x192c32782cb121e 0x3ffc04590470c9a 0x118e54d8e38870f) (w 0x3aa332ca311956 0x23c01b80c5048a 0xaf41c785130552 0x141328b5d0506))))) (q (q (q (q (w 0x18f415e81ba818b 0x1432680c50cea 0x16442a98eea818b 0x199c02d8acf0f12) (w 0x2bfc24980c505f6 0x51c2358e4b139a 0x250c486887d1dde 0x37b4050811f12b6)) (q (w 0x193c165839f03c6 0x1934332845708aa 0x411c7ff8a2b121e 0x1dba062c3870102) (w 0x31409541bb8b42 0x6ec49889670c96 0xe1c332845508ae 0x3ffc515890f0c9a))) (q (q (w 0x1dbe6d4880a818b 0x5dc0d086eb0ece 0xf9c1fe8c55208e 0x193c16c8a4913de) (w 0x11540f18ded1dde 0x243c32683870cca 0x31445e8fff1456 0x27cc37b8f4c92a7)) (q (w 0x60439c8127024a 0x68462a82b105d6 0x250c486887d00ae 0x1a0a4e3c8bd0142) (w 0x11ac4df90570246 0x254c2c889c70ece 0x24c406288bd04ea 0x115422b84770376)))) (q (q (q (w 0x2841c389670cca 0xe7c16c81e31bda 0x192c326811f20ca 0x28ac7ff864f0596) (w 0x10ca062c90f1dde 0x23bc3f183fd1736 0xbec18183051016 0x1dba0f1ca7d0d06)) (q (w 0x38f2182c4550246 0x259c6e383991626 0x184482b86130c36 0x28ac7ff85e31246) (w 0x47c06289611dde 0x1d44832846d06e6 0x1c5c13982751316 0x1d340ef81e30e36))) (q (q (w 0x314182811f12c2 0x78e7ff8a2b1dde 0x8cc168c2d1011d 0x10cc21b80e50d5a) (w 0x279447783fd0dea 0x419413a8da920ae 0x1f8c27a80430ca2 0x2440508093073e)) (q (w 0x28ac7ff82e103c6 0x3144b0890f1dde 0xdcc22b8455000a 0xad41778c6883c7) (w 0x1d1c3238cd4860b 0x10ca1c3c2811442 0x11b61fe83a919c2 0xc1404785072125)))))))) (q (q (q (q (q (q (w 0xc1617782b508aa 0xbbc6ce846d0dfa 0x2543f18043070e 0x3ffc32a839f0952) (w 0x76422a8005018a 0x3bbc0f182cb06e6 0x64c18243878122 0xf841ef80ab0086)) (q (w 0x3e8419783e70fc6 0x411c4f083951e1e 0x76400280c512c2 0x77c38b87511dde) (w 0x19541cf90570246 0xbec1d48e6a860b 0x1394317865f0cb6 0xc1401c89311aae))) (q (q (w 0x2a243bb8655073e 0x48c1c381df0e3a 0x28ac7ff8da920ae 0x47c062896112b6) (w 0xb2c1b981d908aa 0xc162fa8eef03c6 0xe1e6ce8a210c8d 0xc14317c65320c9)) (q (w 0x1f8a0f1c1e30596 0xdc83280ab1b32 0x3144b082870ca6 0xa2c3084037828e) (w 0xdc1658af720ca 0x20449890470742 0x30c457f849512ce 0x392c69590570aa6)))) (q (q (q (w 0x22f423581471b52 0x243c51585e303c6 0x115408f80c512c2 0x2e469a8656806f) (w 0x6740a081ed0176 0xaf413583448177 0x78e0038005188e 0x67405d8c5515f2)) (q (w 0x3ffc22b803710a2 0x1c0628eef1456 0xf641408746806f 0x78c62a40bb880a) (w 0x152a0f1c007033a 0x11c4067875104ee 0x2fcc71c90471b8e 0x117c60983870a2a))) (q (q (w 0x28c408f80c512c2 0xb2c4878a2b006e 0x3ffc77781e31bda 0x11c425084da819f) (w 0x24c1cf87e309ea 0x243c51580910142 0x314c373427788b6 0x3ffc5f9904712fa)) (q (w 0x3f544be43059dde 0x3bbc7ff90471b8e 0x28d224ac0c512c2 0x190415e849507fa) (w 0x77438b83050ea2 0x3144b080cf04ee 0x28c40038005023e 0xb2c4878a2b006e))))) (q (q (q (q (w 0x3ffc77781e31bda 0x12dc18240cf82ee 0x162c28a845f04ee 0x78c6f680cf19ea) (w 0x3144b08eef0596 0xdc5188007023e 0x33e4878fff1456 0x155c212830b04a5)) (q (w 0x21cc3bd8eab0eb6 0x243443e8a631aae 0x1f8a129c4e51286 0x94c04a80418082) (w 0x20b449882f705de 0x1d1c1f3840718f2 0x31ec76b83e10d4a 0x12ac22d8019023e))) (q (q (w 0xad425c84b30936 0x411c370800718aa 0x2be41cf8bf31bda 0x162c62a8a0b096e) (w 0x28c400380c512c2 0x243c7ff8a2b006e 0x29aa129ceef019e 0x7741848307024a)) (q (w 0x1d6c390842703b6 0x39ac34486b10f72 0x259c1cb86530dca 0x21f41a5840118ce) (w 0x3144b08943121a 0xdc5188019023e 0x22f44878fff1456 0x6746f68177019e)))) (q (q (q (w 0x661cf90471dde 0xf9c05d909b0135 0x2ee0bb86e50137 0x28c406289610d4a) (w 0x243c7ff8a2b006e 0x37b422d80cf117a 0xe7c8238eef033a 0x1f8a182c2530032)) (q (w 0x196c07287a51ebe 0x1b9c31a84c5097a 0x31dc09482f907b2 0x189c15386b7055a) (w 0x47c4b086131782 0x4a63298177000a 0x102183c7270cbd 0x24c427283070616))) (q (q (w 0x131425e8ffd1756 0x1b9c17b82ef0c6a 0x4a404d800518d6 0xe7c00c83050176) (w 0x28c408f80c512c2 0x243c7ff8a2b006e 0x64c0bb80cf117a 0x3bbc129819d1bda)) (q (w 0xbbc1d44019a08e 0x356c3908cfa8083 0x155438287a50ed2 0x2f241b48b7b0ab2) (w 0x1044b386a51cd6 0x31ec498866d09ca 0x2b7c01c86350d12 0x6420f865317e6)))))) (q (q (q (q (w 0x37b44168655073e 0x12ac129819d0326 0x243443e8eef08b6 0x47c06289611286) (w 0x28ac01b8a31000e 0x33c45e890f1ffe 0x117c28a8d688033 0xdc51880cf0032)) (q (w 0x664878fff1456 0x1b92020c1471a2d 0x28c43528c1d18de 0x36bc199890f08b6) (w 0xec44bb87468137 0x36bc29d83330136 0xdc5188005028e 0x644878fff1456))) (q (q (w 0x145471c409b9dde 0xdc51884628177 0x19544878fff1456 0x1b401c409b8136) (w 0xe041fe84c91262 0x3ffc062815d1cfe 0x26c1658eef0032 0x11cc315838e8073)) (q (w 0x51c32b8c5b0516 0x33e050897c80db 0x6406285e300d9 0x1904788406d8136) (w 0x1b943738ebf0d76 0x37b413b897d07ae 0x51c0ce8abb196a 0x25840368a0b0942)))) (w 0xdc518811f018a 0x644878fff1456 0x411c04d82cb1dde 0x398072)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,163425615864559321056148537350),(4,1026919682631073927),(7,1026919682631073931),(9,1026919682631073939),(11,657604719695413264),(12,133053121880178),(16,100957333674368742474727496),(17,153825243721692025864417567331410237456415),(22,1094477526070321287),(27,133054396948594),(28,133054665384050),(29,7121280982050149761170),(30,24846642993039092099235815724867576661325478240270),(32,117111881392263),(35,65289410679054060817121415),(38,40047374898444427758836872034806734993),(39,74961887142635313539522657),(40,1121499123834839191),(41,114910240563337),(42,977373488317800582),(45,71946493676246668789299004826024402958),(46,11437274089914821238809),(54,133054732492914),(57,76171514141193877023252652),(59,3735528645998027023593271840337698645522653198),(62,58337054090517623562469515),(64,16644579511),(67,76472122120488911333630093),(69,139104932995265),(70,544755279439118145865691332752),(76,529526884168629542562048714466003387629583),(79,34156139261164601313984526),(83,8265010643666294120544),(88,5030636797278251611682200802041886),(91,42041886280970012701146392644845707433),(93,120960574931148),(95,869295894763405457),(96,76171513956544093009338519),(98,16242319474),(99,1026919683100868776),(101,5111783786803820587637561634480296),(103,463043376061025054576750100511),(106,16711983320),(109,1008905284121591904),(111,66498631664601462463430801),(118,708186330525489717430808944659),(120,1072111387911702669827462397966),(121,282270278373146871828672757766),(122,534854176828936409132123234440),(124,116560246309013),(128,133603213631566),(132,9150666050926625734753),(133,1859759),(140,12953509966),(143,16241279009),(144,1008889889078911009),(149,9150620989088540336225),(176,869297543829495962),(180,86744597003439445391958033),(192,14206428078128464511811598),(193,12322780866295170981919),(216,212523165492200682788326650029407069528578917757329434),(217,6715331001493094449206),(218,9187491964739072221365),(219,66498557873125418033365131),(221,76473450448213247631392962),(222,121508115734677),(224,9187573050422951600297),(225,8782877627634299040958023794376726),(229,121508719665298),(234,1013412731167154326),(241,76473487157030168277803143),(268,716158662750707862),(278,56825306493165181198278796),(285,42041886251257941707872428727790149777),(293,9187406393047214612631),(298,873790146729820294),(299,873792345753075846),(300,873796743799586950),(301,124804368777350),(302,67132504457827065467285634022837059613),(303,873791246241448070),(304,873793445264703622),(305,873797843311214726),(312,107214464712872),(317,10847144907794660253702),(318,747804643539490373091471999016),(320,788223404620783751),(326,11843318655411645177888),(327,41874576557865098696580131602163679366),(330,869297543762387097),(331,819742553758736438),(332,239478555724302879372056982676053456799775627191435274),(335,139104530112690),(343,68915671633577930871070874),(350,95669055742090),(351,102266125508746),(352,102266259726474),(353,8412670175645214982294),(354,12987016787981905813536),(356,4612122915974116999197),(357,1425454),(360,918828342697894026),(364,113262248444051),(370,11142342363015744405542),(374,1121502422638190767),(378,100615985520774),(394,1121502422638190752),(405,594269858843580798572375916678),(406,87971601719435),(408,11289920815357093109778),(417,837769598330101906),(418,1089971177462849682),(419,864776900026572833),(420,2821343736203372702493222153671967717221154841),(423,9039881982802352586920),(424,1116998272919207993),(425,29319845686869884500394006),(426,8892357587952935248066),(427,1031447472856350753),(428,120959836577951),(429,127243722429311588778786836),(432,842273747041968275),(439,134700644655253),(440,66496823753066854013345931),(442,1318505194271295110744755803512846),(448,106115153797167),(451,76473487395751187111698614),(462,8892357563211104788625),(463,16242032718),(465,869295345544511648),(476,1121529912375025817),(481,626472924476781960265416843416),(483,74960522106096258303393944),(486,23878683279857277890461727),(489,23112537226091711309225848918644823268824831869066),(502,123617277192009961460531234),(504,557138306314228841378277933192),(506,102264380407942),(521,76472675473257231524511897),(526,1094478076094898327),(528,6752201943598789566493),(532,1020139065046356348182167224352),(535,702645114417979425),(549,1139544311555645621),(550,14794739153262386675778),(566,626470808598221604499569901743),(570,1035941177416278150),(576,1013431425616298014),(582,58035339139943329654644769),(583,68915893003520612515569814),(587,38718430767252305214373520923239219334),(590,279807093454649707523289243680),(591,153824911840690534003301678585470880317471),(593,1013416031514189974),(596,113263389532298),(599,824246703410520199),(610,130302598029450),(611,8929269093797129928855),(615,599225246221020122068079198362),(617,326708294157513406181957256344753058005006),(618,711654513233231905),(624,103366643867802),(632,12987016787981905428497),(634,8412670175645416308881),(636,6936818045461095202955),(637,76473524235189542268297410),(641,23879015370789649801011222),(642,9335169517712632668314),(644,58035339135439730027274273),(646,594276508710496062912792690845),(648,111225640025577860217970735),(649,139100771664029),(653,133605428469966),(659,58639839069354977142194310),(660,824246703410528401),(661,927844337710162058),(662,16617236399593237087901235419493253126),(664,8486497686535857045698),(665,75262753551993265158619281),(672,626456299680519723188659241094),(683,123314123386405014953541657),(685,310374242490502703344517289643383903584392),(696,75264044999728158022541457),(697,7564079388915934544008),(698,9187505488733100589209),(699,1121520015226773664),(702,1026942225639678146),(705,8154397743114857177230),(713,123315045737123898500644930),(723,1094500066058780819),(730,75264044999732556069077149),(732,9335079443521531822237),(737,1008893188151312417),(741,846779546028187787),(744,477896845173195353846318374943),(751,1008911880251736097),(752,1139547609419407541),(753,1982691),(754,126456320942227),(757,206716307021912),(759,1080987069696835665),(760,47153494035810483368894497),(763,13208413754460270772294),(764,116010826260627),(765,139102986346675),(767,9335174003719402791057),(768,75264635376620353927921863),(769,75264635363109005356892328),(771,1080992017096958119),(773,133603213631638),(774,1040456322586566806),(775,138550948593688),(779,1094501716937072787),(780,9187564043225643098295),(785,73450656270311162935525526),(788,106115422896285),(790,76471457997163262328856714),(791,16241778790),(793,8929066390027691409522),(796,4103505916690493054526937070523963172245274690),(799,1135009370477772934),(801,138554573168844),(802,106115422937263),(803,131957301805228),(804,15906611389),(816,62871263855890825760309384),(817,120960373604491),(818,626472622208528150651559542978),(821,139102315061402),(822,1139516821147631786),(823,75264598469620856327168181),(825,788217356233130129),(839,103916131229862),(842,1121520014555783334),(848,310372248648528833011484091986929035346056),(849,1135043461982863540),(850,1117027414004367540),(851,9298262511619103187123),(852,1135043461982617780),(855,708174246322318525155548987471),(860,1139516820946329760),(862,8523292065250877194270),(865,5111783786803820614661358690427054),(866,1121530463204868153),(868,138554706690072),(872,614076899472173896322188918918),(875,9335169527061703041229),(876,76472970648196653763477643),(879,74961665804228828026634297),(884,68917073743775511530954897),(885,2398346975798534291481),(886,1008893738108371040),(887,14499438098204019736582),(888,14499591230488700059682),(889,2312442300355490579888528234397714),(890,626466575771405935862577504394),(891,15089733908562725388294),(892,15089887040847405711394),(893,3449143),(894,139101778436253),(895,3514655),(896,3547439),(897,750248187656341085507639566350),(898,1139516821147680944),(899,3481873),(900,66496823744058005826723980),(901,3350805),(902,3449113),(903,3514649),(904,3547417),(905,6493907013966452818001),(906,3416349),(907,3383583),(911,136905573728409),(912,3547423),(913,8117513250619136376978),(914,14794739135668052885538),(916,14499591248083033849922),(917,3318087),(918,788217906391629963),(920,3350823),(921,10551974489564368805902),(922,299601136580997818180438376462),(923,3481903),(925,34155991687194967395319822),(927,1094484123408851079),(928,1035941176275001478),(929,2892087),(930,1085473624679514269),(931,1089970077414260850),(933,3547447),(934,1982589),(935,80273610948675),(941,3547457),(942,120960037904523),(943,1139534415279661201),(944,711649014735487006),(945,11142297321521979711530),(946,14765482131),(947,1089951383434608754),(948,15052993570294320398402),(950,1080944184179867760),(952,1008911880251703329),(953,76472970819351583290286225),(956,3514703),(958,702641815480746012),(961,139100771557515),(962,279807093454708262015361998880),(963,13577312604388730609711),(965,3383655),(966,1139534415279677597),(967,16309256394),(970,11806425149669892284448),(971,72846193360509894789431449),(972,80273610948714),(974,36574175493949131160223792),(975,75264635367604907933286594),(976,626470808303217832652583870658),(977,9187320823005027131558),(979,14757953769650516557876),(980,9335137999114122969294),(981,1026944424662917323),(982,1884387),(984,1896081971361808440),(985,136355885244595),(986,19647110820264355939139598),(989,136355885326525),(990,3579064710499651502097),(991,7969939295831846011032),(992,3383631),(994,702640711069343775),(996,133605831188693),(997,1094493470600011923),(1003,1121502422638190758),(1005,8855504605810728960144),(1006,1008911879848984609),(1015,684627416971264024),(1030,133601334313099),(1033,115460466196614),(1034,7969714102104837218440),(1040,299616552525263421529146122272),(1043,58034269170230913495998497),(1050,846779546229653676),(1051,626471110977408107626031079618),(1067,116011027513491),(1068,945857636842258569),(1070,819735405792378934),(1072,107214598815896),(1073,864771402066083904),(1074,5132063721132225716657125743755436),(1075,6899884019970032746639),(1076,842270998531358858),(1077,927821796849270862),(1078,1008886590141939808),(1079,66801121396443998319747208),(1080,133605831123122),(1081,24181431311140196295327758),(1083,23879015370781403396653070),(1085,127007687368839),(1087,1139544862251253964),(1089,1013429227398725752),(1091,1135006073687965820),(1093,133605159788691),(1094,8412728721890614984864),(1097,515036255499018370953050669192),(1098,133605159985353),(1099,8892357587952868016288),(1100,626472924513747514806054297794),(1101,1121529913046376658),(1102,68008718901850589315121288),(1103,73450729886136376067539078),(1104,7969822186296535220359),(1105,873801694353555615),(1106,1026942224498704541),(1123,5111783787408652459347398152741014),(1127,10201571352),(1131,73147502307052189104947339),(1150,869291496716894365),(1151,1292595222710714416),(1161,702645114417717281),(1165,102816284008607),(1169,125357815701639),(1172,842273747243294867),(1180,557129540864162369318439886881),(1184,9335142493365351112850),(1186,1013430875927601309),(1188,87971601719431),(1192,626470808007898769793784045722),(1204,344403642784519703200628891969481422921742),(1206,16309223622),(1207,1094477526070411414),(1208,1094477526137757862),(1209,864778000343957537),(1210,12322934001327489499206),(1212,133606099534002),(1213,107212048482320),(1215,19647258430245742634549270),(1216,9150621011627119288416),(1217,1080966725309087856),(1218,55616380669045303061651592),(1219,73449143448125039587704966),(1220,4381461043096104420541146531512456),(1221,3449209),(1222,299615645461891771489036132384),(1223,76473487305651705297092767),(1224,9150593986187708997784),(1225,1026940025743884441),(1226,3383599),(1227,34155991763778153507848224),(1228,36574286124867380446691360),(1229,4665330579186002438049520207462432),(1230,73449180359634182921601158),(1231,12986944725439260139551),(1232,13872496542763753201752),(1233,133605159592083),(1234,932333094467477639),(1235,1697887849535651862),(1236,1589788262728417302),(1237,36574286196931022469922886),(1238,87971601784979),(1239,133604220297363),(1240,1026940026280878283),(1241,7637749276568598986887),(1242,113260033630346),(1243,133605830647955),(1244,44131105699797613446176793),(1245,8965968900769877213318),(1246,16926990841650492131713038),(1247,1026932878515314823),(1248,11142315338119512449038),(1249,1008911880251637793),(1250,8965991420966902775942),(1252,11437526296992653131814),(1253,1135043461982617785),(1254,14027399318),(1255,14508844018487257410519054),(1256,14206428078128464511844366),(1257,139104596893867),(1258,42041460300844690331590099581383467022),(1259,76472675527300427052957836),(1260,8412728728487013384346),(1261,136904768422041),(1262,1139547611231568050),(1263,139104933011634),(1264,2398324455051618361358),(1265,58337607614445271326597244),(1267,87971601793177),(1268,87971601784974),(1269,1121502422705299632),(1270,932341340871843994),(1272,7416311780993062305928),(1273,3514721),(1274,9335174016364055011498),(1275,1085473625417785504),(1276,1085491218744606873),(1277,24181431311148993462222862),(1278,29319845682366284873023505),(1279,86322065752122),(1280,1134987379708313724),(1281,123709823385753),(1282,76472970819346635487969433),(1283,9335079445721964413122),(1284,1139531664957218976),(1285,139102114128026),(1286,76472970819339488192626847),(1287,19647258430254539801411598),(1288,106113543651481),(1289,8412728724089973891266),(1290,107214867251356),(1291,1802435),(1292,3383607),(1293,36574286156372784414244886),(1294,36574286084320138514333728),(1295,2629943),(1297,1292563332980850710),(1298,195611453197918226425913270294),(1299,16980418780),(1300,2547999),(1301,1982693),(1302,869290946961080477),(1303,1139516820342284448),(1304,1139536064882999490),(1305,1139547611231355033),(1307,9150593972441799458873),(1308,932347937941610635),(1309,7121294495598213537916),(1310,9298028306845622304814),(1311,14315123807345938333762),(1312,842261101920067731),(1313,16980418748),(1314,1139547611231617208),(1315,869297544769192109),(1317,16309330098),(1318,1139516821147631770),(1319,29319845722916825407553568),(1320,14496743571),(1322,842269348257251467),(1323,1597590),(1324,932341340804694166),(1325,1085473625686343855),(1326,1139547611231699122),(1327,19647258394225192422604814),(1328,9150512907648506642489),(1330,1139547611231748312),(1332,1139543209829310624),(1334,1139544311153000629),(1335,13577312604387119996945),(1336,120960373612683),(1338,9335079445721964552386),(1339,1103501219409182857),(1340,7563885732483294199948),(1341,8966158076695587487948),(1343,14295441555),(1345,133055940870240),(1346,16711983288),(1347,111226488575804151412940865),(1348,3481969),(1349,1116994424628682904),(1350,11806208971939372072977),(1351,115462009700441),(1353,1116998273120780461),(1354,7637699726526800527495),(1355,14497112214),(1356,68916520269388009625034902),(1357,1026936727209050306),(1358,767579650770084912868771586086),(1359,1508759207657734176),(1360,102816753819802),(1361,13872496542762679066649),(1362,19647258394225192691040270),(1363,1441255788969918496),(1364,1116976274834137143),(1365,120960373448863),(1366,13872496542762075086873),(1367,13208332681418425950255),(1368,1013430876934234265),(1369,8264857500385557954656),(1370,16912613392),(1371,7084261359569871495198),(1372,1116999922856960055),(1373,9335079437474352136386),(1374,113260436381843),(1375,1117027414004105366),(1376,1445686270402904086),(1377,19647258430258388293386262),(1378,8412661165696778182803),(1380,120960373448851),(1381,851282596369686674),(1382,139104060407989),(1384,14497013907),(1386,9335169527061367193780),(1387,1597594),(1388,1693488158186602552),(1389,1013416029702013078),(1390,1139543211977146575),(1391,1139544860908855483),(1393,1116998270905163831),(1394,1013430876934512799),(1395,869290946692645017),(1396,16309108890),(1397,3449191),(1399,14094229639),(1400,1026942225169875094),(1401,936862535503896711),(1402,14094508182),(1403,299615645461891771488432029721),(1404,102816082649247),(1405,9039931536143424225474),(1406,544757696257681158551681302668),(1407,1026944424662892738),(1408,115462613680263),(1409,1089987120515678387),(1410,8892357587952331268290),(1411,1116998273120706712),(1412,5111783787408652626005325860470984),(1413,1026944424931295426),(1414,4888645092303967519637040748986520),(1415,8855279415932480438384),(1416,1121515067424448672),(1418,76472970819346636159336608),(1419,106115020226720),(1420,8412728722437417648273),(1421,134702725243050),(1422,720663361889640587),(1423,1094477526070509718),(1424,1013428677173059743),(1425,136905573081145),(1426,1094477526070542490),(1427,869297544030929050),(1428,106115221528736),(1429,123709823721632),(1430,626472622208505632654697898178),(1431,1121530462131003561),(1432,1013397337668722827),(1433,12987016787981636993041),(1434,869295894763380881),(1435,1099011914909311159),(1436,16309223574),(1437,1085491220019650705),(1438,133605831123098),(1439,123709152272538),(1440,139104597319868),(1441,136905573990569),(1442,36572404367797585294180384),(1443,19647110851799450076315670),(1444,118761350373577),(1446,133603750527158),(1447,14094540954),(1448,6973675491067398676618),(1449,1094498968359362743),(1450,1013430876196315281),(1451,990907380568522946),(1452,16926990841650492131688462),(1453,102266796220470),(1454,100616656593031),(1455,9335079428127496331421),(1456,103366643826847),(1457,869298094524833945),(1458,8412728726838417309849),(1459,279803768576604364068803043350),(1460,123708816728209),(1461,1008912431886819375),(1462,123708548259985),(1463,87421443252366),(1464,87971601817742),(1465,1589814654229102662),(1466,29319698112943136233275424),(1468,29319698112917294823981078),(1470,9335174029561080512725),(1471,12987052816778052313120),(1472,12987052816778924392473),(1473,869295894494970001),(1474,1035925232752582790),(1475,1139516820946149533),(1476,616566985757439349450776002744),(1477,8966144564247773454530),(1478,824251651682672790),(1479,95669055742095),(1480,9335079445720152088721),(1481,55616491349509745386070151),(1482,14497235079),(1484,1139547611231748280),(1486,8486475166888452751554),(1488,326709291443578763060133405436107263696928),(1489,109413756493959),(1490,1121523865061089449),(1491,111225344855148633803726895),(1492,1585386372356341792),(1493,136904298954960),(1494,123709823778905),(1495,14094090329),(1496,8486331036855090659496),(1497,15906521293),(1498,130307229155533),(1499,1139516820207960209),(1500,954879131560116373),(1501,5132063721130307070606631761248429),(1502,1139547611231781084),(1503,8412634140800210690201),(1506,9298276039463033012434),(1507,16308625543),(1508,36574286156395326617550880),(1509,9298023790048297885727),(1510,29319845686895725909377038),(1511,3579082724901046706193),(1512,133606837731506),(1513,115462278439051),(1514,139104530301141),(1515,626471110829834155036354666690),(1516,16376553667),(1517,806232304901111955),(1518,76473561164708137047490754),(1519,127008090243279),(1520,7379494858986439647366),(1521,10551893412126692425745),(1522,12987016787981637378080),(1523,279794095952431733781381193750),(1525,1121523315305357481),(1526,5132048864036631384058825353732143),(1527,76471679376098848704438396),(1528,8486331036855090684078),(1529,1139540462862344379),(1530,133605428437197),(1531,136905506955469),(1532,9335174031210079256727),(1533,9298280542513306992820),(1534,67705712670180088998838368),(1535,139102516641946),(1536,1139544860908806301),(1537,73450656270317209377054865),(1538,932332544376094855),(1540,29319845722916825407619104),(1541,123705729687694),(1542,616568195125877223662843969680),(1543,123709823819936),(1544,38219483530618670629929661365341126678),(1545,626472924366137526820678467778),(1546,76473745632148872733720770),(1547,34155991687204313848217632),(1548,1121523865061171383),(1549,932345738918355079),(1551,16912678936),(1552,14094033031),(1553,118761349963929),(1554,113810125045895),(1555,1139516820409286813),(1557,100953275647418391828496463),(1558,34156139337730741036646417),(1559,720663361889706126),(1560,1121521666105114818),(1561,139104530219221),(1562,133605831155925),(1563,118760544854169),(1564,1139544311555596466),(1565,130305953980587),(1566,824246703410585742),(1567,534854175943384603354314457224),(1568,8412584596254762442891),(1569,127007687123079),(1570,153824247165833033334017361607349995044895),(1571,9334894772295564476554),(1572,1139516821147566234),(1573,103366643826845),(1574,1135043461982617789),(1575,14094483479),(1576,100616052662419),(1577,1089975025887764626),(1578,8929066404872709161106),(1579,118760745910407),(1580,1139547611030061237),(1582,9335115471767922434203),(1583,1121523865061171353),(1584,133605428011155),(1585,1139547610493149365),(1589,8929070911221921120426),(1590,9335174022963406774466),(1592,102816619479187),(1593,1135041812513849533),(1594,1121523315305275561),(1595,14496686215),(1596,136904298832075),(1597,1103514961828012178),(1598,1139544862318100653),(1599,133605830877331),(1600,139104597278893),(1601,10551785325185745502233),(1602,9335174031210213744834),(1603,869297544769175725),(1604,1094478076094898330),(1606,6715326495144419672203),(1607,932332544577454225),(1608,76473745663680668939780273),(1609,9187564044322335940742),(1610,4543737650481146651058823999266847),(1611,116009685147786),(1612,1008911876761067551),(1613,76473708738656327737770163),(1614,1008911880251326497),(1615,1139516820946133137),(1616,1121502422705299616),(1617,16376553698),(1618,1139531665762771132),(1619,1026942225639629000),(1620,869297544030838929),(1621,9335169527061703000269),(1622,1121523315305160857),(1623,8744783628215627874498),(1624,76473708765688919074701484),(1625,87421510336647),(1626,118761148833927),(1627,616566985831226315848868618414),(1628,4464548965583463874585),(1629,76473745663680668268716211),(1631,115462278439071),(1632,102816485294234),(1633,819754099772031030),(1635,8744783635362990350530),(1636,873804443132616861),(1637,255035295351214087569393582094),(1638,19647073926776208520060942),(1639,1013397337870123150),(1640,1121502422235340957),(1641,1094478076094881962),(1643,869291496448458905),(1644,869287647553724561),(1645,1139516820744831129),(1646,106114483200145),(1647,1094478076094660755),(1648,9335169527061367193785),(1649,7121294492848293650486),(1650,139102986313901),(1651,15532703509397612847192),(1652,73450582312183234219262006),(1653,869295894964723857),(1654,869296444452053046),(1655,1008906933858443360),(1656,711654512695975969),(1657,936862535503716487),(1658,9335079437474217869466),(1659,9150593986187239162008),(1660,8296213649545309759541139105619982),(1663,873796744135131270),(1664,8966135548799832473746),(1665,1121496924475826326),(1666,10738720915),(1667,1035943376841785487),(1668,1035943376841785478),(1669,873796744672108682),(1670,16309305522),(1671,16309305525),(1672,1094498966748709010),(1673,8929066404873044705419),(1675,117111881121927),(1676,102815075917971),(1677,5866749245605387747352),(1679,878307482668359705),(1680,8929264569304701395113),(1681,8855274904080005603375),(1682,15369437304),(1683,1094507213153018030),(1684,1085473625619234989),(1686,1445686270402904102),(1687,134706416558269),(1688,9297870667660967288857),(1689,101167352135839),(1691,139101778206877),(1692,8855148809893817745441),(1693,58639691477383589835980938),(1694,8486511180284925698087),(1695,8412728726288393060512),(1696,1139531665762648237),(1698,711647911263723535),(1699,927828394320977935),(1700,13577312602188029493265),(1701,1121502422637977753),(1702,76473708765680673945239690),(1703,116010692018355),(1704,8855274911783164182555),(1705,12987070831177165439005),(1706,842269348324434065),(1707,12322934001327489499150),(1710,9150620988537844391975),(1711,8412584591307564245127),(1712,564559297937638673671957897362),(1713,57128607958316401283940490),(1714,837768498281513018),(1715,102816283967647),(1717,810742502202261534),(1718,56221876731642478905729159),(1719,8486448143090188738710),(1720,1121528811319795872),(1721,842260551761551502),(1722,7748465777505060724878),(1723,67706967134359789363265632),(1724,8412584595705812050080),(1725,1099011912359174291),(1726,87421443252359),(1729,65289410570967669760229511),(1730,130305819533484),(1731,1139544858761191562),(1732,5111783787408652625982233968566452),(1733,9335169510015111635099),(1734,1013428676904624273),(1735,8412584595705744941216),(1736,833262149740863630),(1738,8264857502583775559738),(1740,36574175471427282584936465),(1741,73449143452635238231269527),(1742,131957301805227),(1743,7748425240711105986695),(1744,87971601817747),(1745,8301958174457740894356),(1746,8966153560996902494342),(1747,55919534564749182701256838),(1748,1026932878716641415),(1749,115462546604170),(1750,96217939001479),(1751,100617260753031),(1752,1121502422503882858),(1754,103366643761311),(1755,864776897475911711),(1756,118757323251847),(1757,869297544769216672),(1758,1974499),(1759,9150449853946866901047),(1760,1139547611231781052),(1761,1139544862250991788),(1762,9335133471323024957600),(1763,6490985164575116540406651842584608),(1764,55617118610871343442477204),(1765,1121502421430042769),(1766,1139516821147615392),(1767,7969939295830436675730),(1768,8412728724089973784721),(1769,9187577558973266985127),(1770,623997044361407791257462669479),(1771,16926990787607296603275286),(1772,12483543070),(1774,1139547610761617589),(1775,98967590600851),(1776,810742502202245148),(1777,8929151952371149299727),(1778,9335151504963860447420),(1779,8892357580805304238225),(1781,72846193360509896266252482),(1782,16241639454),(1783,120960373448861),(1784,1139544860908757149),(1785,5131915129334377353029298560565280),(1786,138550948642846),(1787,9187347846252058771629),(1788,1121502422369714342),(1789,623995229164667742869735792818),(1790,5829855740962542395422),(1793,1117027411856695450),(1794,134704335896755),(1796,1080981022584717456),(1797,873790147602374790),(1799,1121515066753458342),(1800,1013425378637856907),(1801,8597218685024296616130),(1802,1139516820946280621),(1803,8929061902373466046630),(1804,941344690761965702),(1805,7121294485151041167390),(1806,626464157735231702525732356240),(1807,9187347845151808798750),(1808,842273746303697030),(1809,136903292166328),(1810,58639839069350577686372486),(1811,716156463526002742),(1812,896308694488260742),(1813,564562320289099202343851950216),(1814,7121262966551994310710),(1815,8412728714191080497306),(1816,1026944424931434690),(1817,1013429225384230936),(1818,96723215973969593341706272),(1819,1080992019110371496),(1820,120960373604556),(1821,9150688559029829476539),(1822,626472622282310604104041676952),(1823,9298276039463032750258),(1824,837756402579759239),(1825,1139516820879220912),(1826,463043377573595008880301309966),(1827,599232499111769452597506064552),(1828,101167351849095),(1829,118760746180743),(1831,16309338290),(1832,1523837),(1833,75264635363083714307678358),(1834,7084252339176946802713),(1835,58639654561377445085495434),(1836,1892398),(1837,788217906391654539),(1840,8265069165717538734161),(1841,76171514204269011489185942),(1842,58337459954917691727519774),(1843,1121523865665151159),(1846,1117019159009247337),(1847,13087727775),(1848,824254949747802251),(1849,66498041368780108440174737),(1850,6715326496793754263686),(1851,9187564022332975931565),(1854,103366643605651),(1855,869297544702107822),(1856,1139540463197888699),(1857,101167352135833),(1858,11806425149670160793647),(1859,1139543211641364653),(1860,124806851911818),(1863,990909029835964610),(1864,139104060448956),(1865,8412728729038312980637),(1866,7084387477404552478753),(1867,124806650757288),(1869,1026919682631073959),(1871,869297544769167533),(1872,44131105699797611298676765),(1873,1121502422705234089),(1874,9335137996364538454189),(1875,13872496542763753201720),(1876,16309223559),(1877,123615100178952994481725446),(1878,299615645461855742692017176608),(1881,101167352062087),(1882,1094478076094898346),(1883,101167352135827),(1884,1094477526137757831),(1885,68915671629080378624761991),(1886,1121531011484033174),(1887,9335169510015715664027),(1888,76473561128669443014492310),(1890,9150593983438795243670),(1892,73449401720558119835222150),(1893,69823878640316744065187990),(1894,16912728094),(1895,1094501715594895495),(1897,1013428676367556761),(1898,87421308977176),(1900,16308854923),(1901,102815008792729),(1902,16309362842),(1903,810742502202212376),(1904,98967590600810),(1905,1026919682631098536),(1907,8486430115490425069607),(1908,13825949774),(1910,1974318),(1911,1982650),(1912,1139544861982597307),(1913,1769667),(1914,927839939864977546),(1915,1139543762806513837),(1916,123709018079385),(1917,133605964857494),(1918,16309362889),(1919,16309166281),(1920,87421711687819),(1921,75264524470952838343073969),(1922,869298093987979409),(1923,7969939302428915613830),(1924,16376553650),(1925,720663361889624199),(1926,11806425149670160719904),(1927,11806208974138932191257),(1929,873792346222944394),(1930,8265069139324829949967),(1931,23878056036510077672480790),(1932,86441110935733452277014553),(1934,7158178969948368552070),(1935,8855301948225745174700),(1936,869298093920878737),(1937,138555110088899),(1938,8965986917367544127627),(1939,1099011913835569335),(1941,869298093786661009),(1942,1013416029702013070),(1943,846779546430816403),(1944,932347937874485393),(1946,102816284008587),(1947,1288112508703596570),(1948,12987485162342346924063),(1950,1094498966614499475),(1951,54408192786748712834834463),(1953,68917073725751215135105169),(1954,8412728714190879137937),(1955,13577312602188029632529),(1956,106115020071065),(1959,626472622208469602206330650777),(1960,68917073743777711762563266),(1961,564568668109027014758045581457),(1963,8412728728487013326993),(1964,1139547611231649980),(1965,869291496448450713),(1966,299615645461932311582263738393),(1968,1121502422705283232),(1969,75264044999732556740444320),(1970,131956832059439),(1971,62871263855890825760325768),(1973,1089998668676251814),(1974,14508844018487257410486286),(1975,623997044361407791257462661287),(1977,626472924366146514227314466984),(1978,1139544311555612853),(1979,8929093428670369226921),(1980,2398346971400487747601),(1981,11806461178467179749408),(1982,9150404801458388541468),(1985,1013428676904345745),(1987,106113543643278),(1989,15033409632),(1990,138550679789622),(1993,1035937327380496551),(1994,10551893420373096783894),(1996,1012654901145611788609271324687),(1997,75263602025642968384438417),(1999,7158165463545855164550),(2000,279798327561762279809043578897),(2002,106113543676046),(2003,279803768724178326555694850080),(2004,123314123386407213708361757),(2005,1585388571379499040),(2009,1121528813870317752),(2011,12322861933837510909966),(2012,76472675437228434505547921),(2014,4665345443835390588589431562035232),(2016,16913268832),(2017,711654512695713825),(2018,136905372278937),(2019,2914887322415409610766),(2020,8264983604474263158880),(2021,62870046285209169762017416),(2023,66800826302568819349110920),(2024,106691651544554202632413198),(2025,8264961087019841667105),(2028,1022417731935420554),(2029,16913399920),(2030,8154420235271450837128),(2031,1094478076094881946),(2033,65289853400915678606860424),(2034,102815075917974),(2035,1121530463137374361),(2036,139104060145821),(2037,1080962878159519856),(2038,138551350878272),(2039,93698687838172068329078806),(2040,76473745663674068514472104),(2041,1094478076094898315),(2043,102266662387880),(2044,1026919682966642856),(2046,1067478468093370536),(2047,2064626),(2049,10551803340134145040398),(2051,9664159760),(2052,16644522104),(2053,12483493912),(2054,1139544862251032757),(2056,869298093987930257),(2058,76472970675220451356410024),(2059,1135009372759752872),(2060,2064570),(2061,12483739702),(2062,98967590600829),(2063,138549069176862),(2064,123157785436256),(2065,15033909344),(2067,7600896314764337471503),(2069,138553499009120),(2070,106114214731921),(2071,1008893188419747873),(2072,869297544030847121),(2073,139103322112160),(2074,8855301930079440609313),(2076,711652310518341665),(2078,711654513232846881),(2079,9150512885652569923662),(2080,9150422813660022513722),(2081,8264843959342521901081),(2082,76472970760799840667975834),(2083,16241918016),(2084,12886425664),(2086,97318457401482),(2088,810742502202146832),(2089,54408008319310178454085665),(2090,1139516820207952017),(2091,16241590296),(2093,1121502421430018193),(2094,136905574064312),(2097,10551749296938616537105),(2098,16242229350),(2100,465519862336850895076083253388),(2101,6789212565475876470904),(2106,16107651184),(2108,76473745663680668939780263),(2109,15436562534),(2110,9298276039463033053394),(2111,136354944974926),(2112,127007687237782),(2113,1026942224766820502),(2114,133605763915936),(2115,11806956600814805155872),(2116,9187347847351838892209),(2117,10469466140),(2118,16309428402),(2120,8744783628215225221314),(2121,37222278540424197716425408041853223048)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577735 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe422f804100d9 0x243c51580370032 0xde0cf862c8033 0x1ecc1f240398ece) (w 0x162c3ae807110fe 0x1060d085a10b12 0x18c47d4873104f9 0xe7c24e82c516fe)) (q (w 0x24c408485f50ca2 0x1d644ca89f30082 0x13841f38f0d0ea2 0x256c4a1890d12ce) (w 0x3144b08303023e 0xa443c1882d06e6 0xe451581a10db2 0x3ffc777801905c2))) (q (q (w 0xa142638eca80db 0xec41328c750c3a 0x30c46978b428137 0x26c32b8a0b036e) (w 0x1b6403683b109c2 0x3ffc01c800d0342 0x3144878eef1456 0x2cba036c2e10032)) (q (w 0xd143a388351a5e 0x28c41c38c311bba 0x315415c89510b52 0x2b2204dc90f001a) (w 0x3fc42b8a0b15e2 0x26c3b38c4705b2 0xb8400c8eef1456 0x26e7ff806d018a)))) (q (q (q (w 0x1e52094c19f0c65 0x1d74609415d9a5a 0x4a404d42539462 0x370a04dc0191dde) (w 0x314c63d834504d6 0x18c43b142779ffe 0x2a6a13ec3030a22 0x11a45188cf50eba)) (q (w 0x378c058893085ef 0x3ffc72280410142 0x9dc17080190252 0x19441cf8303001a) (w 0x1d5c544827d20ca 0x47c6e38751132a 0x1b445e8967083e 0x31404d895b12c2))) (q (q (w 0x194416c40b19dde 0x9f483280b10ece 0x1d443ab89951512 0x22f404d89671b8e) (w 0x25844ad841f00da 0x3bbc00c811f018a 0x3af45dd406d85c2 0x215c19b8c8713a6)) (q (w 0xe415e904d19fe 0x3124170890f0ece 0x1b447783fd07c2 0x3bbc00c81291ffe) (w 0x1b6c5f689308073 0xae42c58dc30b42 0xf8401c800d00e2 0x1b447783fd1892))))) (q (q (q (q (w 0x6409480c51ffe 0x14472940399dde 0x108c84383930212 0x24c416287890eb6) (w 0x25842c885a11a5e 0x243c29383e7023e 0x1ecc43f406d8252 0x1ac6c8838f0496)) (q (w 0x1b4331875d0b16 0x9fc32a9047073e 0xaec36c8c4907ca 0x3145158fff1a26) (w 0xe416580190252 0x41c578406d9dde 0x147c32a8daa8137 0x3bbc01c82cb0252))) (q (q (w 0x6600c806d0ece 0xe622b869b1bc9 0xe2202dc0a100b5 0x3401b406d8f46) (w 0x3e7c3ae8c30806f 0x1b1c3608d2f006e 0x1b413f8ebb0542 0x3b844838a2b0762)) (q (w 0x100400c86cf080a 0x37b2058ceef1ffe 0x3dac0a28613093e 0xbdc765828512b2) (w 0x24ec515812b0c96 0x3b84483890510ea 0x2c44ae8401080a 0x101c4148421000a)))) (q (q (q (w 0x411c0d080190d9e 0x3167778fff07fa 0x162436b85150375 0x31449685a10082) (w 0x241c5158fff073e 0xb2c05880190d9e 0x422020ceef0342 0x1684326892d0ca2)) (q (w 0x1b3c0028041036e 0x3bbc01b80b10032 0x3acc12f40419ffe 0x101477089070082) (w 0xdc00c86cf0802 0x37b2020cfff1dde 0x411c21081f5033a 0x3ffc203882907fa))) (q (q (w 0x31677780190d9e 0x47e22b851519e9 0x16442d08cb91259 0x2bfc027892c8253) (w 0x273423084990c22 0xe7c1c18ded0306 0x1ac25383e51c42 0x162c22f849b00e2)) (q (w 0x28ac2f1811f0eba 0xaa415582cb120e 0x108c3a887c1053a 0xe4c2038829040e) (w 0x1041d790570252 0x257420084051dc2 0xf9c1fe90470162 0x147ff80190d9e)))))) (q (q (q (q (q (w 0x922027ceef0342 0x30140f380a91a9a 0x355c4ac41b783da 0x12a4050892d1956) (w 0x1b3c7ff839f1a9a 0x2a520ddc49b0032 0x6dc6f681bb09ae 0x51c1c883d70b16)) (q (w 0x1f04094804f04be 0x415c10384230ea2 0xe4c1d782a9053a 0x241c16580370082) (w 0x3b841fe904707ce 0x101c4148401080a 0x2c44ae8eef1ffe 0xe7a01bc0190d9e))) (q (q (w 0x19541408615150e 0x36bc32983d520ca 0x2c44ae83fd208e 0x1b3c2028ee1006e) (w 0x3bbc7ff84010032 0x1d7408f88648083 0x2a2402087990342 0xe8409484230eae)) (q (w 0x411c1f389071456 0x314058895d07fa 0x1014770827f18e2 0x193c4ac8eef0802) (w 0x6436780371ffe 0x201c09c8b8c8083 0x3b8401b827f0082 0x100400c86cf080a)))) (q (q (q (w 0x24b201bceef1ffe 0x12a42558c790aae 0x5dc7558d130b16 0x37b402e86eb04f2) (w 0x34bc3b28c7b1236 0x21d449d85531686 0x10042028ee1120a 0xe5421187511432)) (q (w 0x20a410380371172 0xf9c00c86cf080e 0x194c83283fd208e 0x1067ff8eef0caa) (w 0x31ec6e8891b0481 0x175c3b28b4316fa 0x24b42d08bab0ace 0x25641cf804117ca))) (q (q (w 0x28ac329864f0caa 0x10042028ee1120e 0x108c3ac89f30296 0x81c01b88b9072a) (w 0x6436784071052 0x3ffc1fe904707ce 0x37ac4ac40419dde 0x9ec2a98615125a)) (q (w 0x1cbc50e86b11546 0x7c08f86ef0cf2 0x5dc0bd81791586 0x174375812303be) (w 0x1d941a2891b1bda 0xb84020895d0252 0x241c48288751456 0x10042028ee10522))))) (q (q (q (q (w 0x262c3a88a190e2e 0x22e41ca84230eaa 0x101c4148207006e 0x411c1f380190d9e) (w 0x7e7778fff07fa 0x13f46e885010175 0x175c2ea898f0482 0x28ac094855d125a)) (q (w 0xdc00f814b120e 0x101c1fe904707ce 0x643678fff1dde 0x140460940418aa6) (w 0x263c120850b0a0e 0x13e2d085d70baa 0x3e548328651123d 0x37b402e812304ea))) (q (q (w 0x25745a18d2f131e 0x101477085530082 0x7c1658a190802 0xe5421187510e2e) (w 0x81c1f380371172 0x101c41483fd208e 0x643678fff1dde 0x48c0d5814c8083)) (q (w 0x16444c78ded0dd6 0x108c00f87550e1a 0xf9c01b88b9072a 0x20a41fe9047040e) (w 0x1b3c7ff8eef080e 0x13a058c0410032 0x2c42e2892d0ace 0x27cc0a589071456)))) (q (q (q (w 0xe54211801f0eb2 0x81c1f380371172 0x101c41483fd208e 0x643678fff1dde) (w 0x263c6f6404f8082 0x287433c8ac30246 0x104027895d0252 0xf9c1ca8207003e)) (q (w 0x101c41483fd208e 0xdc45c8fff1dde 0x150200fc0190d9e 0x2aac1ac885711ae) (w 0x8a020c19d03c6 0x3dac1cf895908c2 0x184c83286510c96 0x272435a827304ea))) (q (q (w 0x1d443aa8a191316 0x7d450e84230cf2 0x20a41f3890510ea 0xdc45c8397080e) (w 0xff482380190d9e 0x3022011ceef1ffe 0x16442d0892d041e 0x20a41fe904707ce)) (q (w 0x1b3c7ff8eef080e 0x1046f6404f8032 0x100448382cb0046 0xdc45c8397009e) (w 0xff482380190d9e 0x24b2011ceef1ffe 0x1f7c112839f1f6e 0x19cc0f38a590122))))))) (q (q (q (q (q (q (w 0x2b0c3e0811d03da 0x287421186790ea2 0x8c00f880707ce 0x13c1ac849b033a) (w 0x1b3c01b88b9072e 0x3ffc1fe90470032 0x3d3c49640b19dde 0x2ee48381ef041e)) (q (w 0x15a43708bb51b09 0x1d40d740c5880a 0x1be475586f70222 0x171423d8fa90e16) (w 0x1ad4062892d133e 0x262c4f98127024a 0x1d646f68ac30e2a 0x1a3434587530eaa))) (q (q (w 0x108c05886890cf2 0x13c01180bb143a 0x24ec515895d072e 0x411c1f3890510ea) (w 0xa44203882907fa 0x3ffc20084051dc2 0x201c01b88b91dde 0x8e00c86cf003e)) (q (w 0x1d943cc811b1141 0x18941568d2f04a6 0x194c38f864f16fa 0x101c483856f13b6) (w 0x10042028ee10782 0x201c03aca2b009f 0x643678023003e 0x3b82058ceef1ffe)))) (q (q (q (w 0x3ffc20084051f8a 0x1b3c00f88071dde 0x3f1401141118032 0x3ffc20084051dc2) (w 0x1b3c00f88071dde 0x3e6404c41298032 0x13bc7d48a3f19f2 0x27cc02085c91bda)) (q (w 0x16442ca85990e2e 0x3c3452787510eb2 0xb2c09489590606 0x21d449d820f0162) (w 0x10041f38907120a 0x101c41483fd208e 0xdc45c8fff1dde 0x332a058c0190d9e))) (q (q (w 0xb2a094c3010126 0x8946f68129009e 0x175c3ef906503de 0x16842bd823b195a) (w 0x8c1e080b1125a 0x101c1f389071456 0x101477083fd208e 0x22e47778fff0802)) (q (w 0x1b3c00f8807006e 0x199470440238032 0x31402786a508ae 0x10044838a2b0992) (w 0x1b3c00f88071dde 0x8c2a985d50032 0x3ab2058cfff0b42 0x3054185895d072e))))) (q (q (q (q (w 0x13cc27b89590c8e 0x1374058891f15ba 0x241c51585a10baa 0x3ffc1fe9047080a) (w 0x154c01b88b91dde 0x6436787df0046 0x1da427685c68163 0x1c5c4f98cf91f52)) (q (w 0x155421187510eb2 0x2572062c3970ab2 0x2c449680c5009e 0x21d449d8a2b0fbe) (w 0xff482383e7120a 0x3ffc77784071052 0x7c40380371172 0x13e01180190d9e))) (q (q (w 0x201c7ff80751ddd 0x1d600c86cf003e 0x247c4ac84650099 0x137c275845f09ba) (w 0x1da408f85c70956 0x77467c81771f52 0x1d443ac871713e6 0xe5c2ac85550846)) (q (w 0x28ac496807512ba 0x241c48288751276 0x20a41fe904707ce 0x154c01b88b9080e) (w 0x1b3c2028ee10046 0x3bbc7ff84010032 0x241c5158fff1722 0x64367801f100e)))) (q (q (q (w 0x134027862e809b 0x13e32a891e809b 0xb12058c0190d9e 0x25620bcc4e50c72) (w 0x2a244f981790c9e 0x155421187570eb2 0x1d44ae83970ab2 0x241449d874d20ca)) (q (w 0x22e41fe904707ce 0x1b3c0588023006e 0x194c7778fff0032 0x1f7c04a804e80eb) (w 0x13403a892d1722 0x201c7ff89071456 0x13600c86cf003e 0x7b46b9812f04bd))) (q (q (w 0x2f44da8798809f 0x674689804f0172 0x3b84483804d1bda 0xdc7ff8401080a) (w 0x64367801f100e 0xf0411d404d9dde 0x82c05d892d0fbe 0x13e4148907041e)) (q (w 0xf40d3868d06b5 0x1c1c4ae81dd0192 0x1d543ab8cad0e2e 0xdd41bb90650ea2) (w 0x4a42128a5f154a 0x37b41808f790126 0x2e4402084dd0fbe 0x241c49d85a10baa)))))) (q (q (q (q (q (w 0x22e4148882907ce 0x13c02682cb006e 0x7c40380230aa6 0x411c20084051dc2) (w 0x1b3c777840707fa 0xf67ff8a2b0032 0x419203ac0930189 0x2564507864b04ea)) (q (w 0x16440f684f10122 0x37b40ce898f0266 0x21d449d830100ea 0x1341658829120a) (w 0x1d644f9803d125a 0xdc45c83970846 0x201c0118553009e 0x10042028ee1003e))) (q (q (w 0x28ac00c86cf080e 0x3ffc1fe904707ce 0x8840f340759dde 0x311a058c19d0266) (w 0x2ee08d80f9001a 0x215c50590451589 0x1262062c11f05b2 0xa8c15381710a8e)) (q (w 0x2f4c2e384dd01ca 0x18c46b85911462 0x31546238b8f12a2 0x47c05d80c5068a) (w 0xf4496804d120e 0xe5c211875913e6 0x154c02780371172 0xf9c51584070046)))) (q (q (q (w 0x1f7c02483fd208e 0x10042028ee100ea 0x7c4038eef1ffe 0x171a031c0190d9e) (w 0x16644d9808f0e26 0x47451f891f0956 0x2643cc80910142 0x67c0d081dd03b6)) (q (w 0x241443a893b02ee 0xb2c01b88b91052 0x8c2a9804f009a 0x28ac20383fd208e) (w 0x10042028ee10092 0x7c4038eef1ffe 0x37b403180190d9e 0x27cc03a87df0162))) (q (q (w 0x108c3a887590e2e 0xf9c1cb85590aaa 0xf449680371172 0x201c0118553009e) (w 0x10042028ee1003e 0x3bbc20383fd208e 0x3ffc51580190d9e 0x46c09b8f9a80c7)) (q (w 0x1043b28799048e 0xab469780f504a6 0x1c7c0888b7d0c4a 0xf401b890713b6) (w 0xff4823804f009a 0x32b41e08a2b080e 0x1014770806312ba 0x201c7778fff0802))))) (q (q (q (q (w 0x154c00c86cf003e 0x5040f6401f8046 0x20d2011c19d0172 0x67c3cc826b1b5e) (w 0x3bbc00f83e10342 0x420a01bc0190d9e 0x3ff4373803d8b52 0x3bbc00f83e107be)) (q (w 0x20d2020cfff1456 0x10413282831cae 0x67c3cc83df120e 0x7c01b83e10342) (w 0x51c77780190d9e 0xf840cf81a10f32 0x3bbc00f80190d9e 0x7c2708eee806f))) (q (q (w 0x2afc5d98ec08083 0x3ffc56a80411d7e 0xdc199801f1456 0x392a020c1471dde) (w 0x1b2026c45f1862 0x132027c2830762 0x3b8401c803d1a82 0x51c02084e1009e)) (q (w 0x1b3c4838a2b1ffe 0xdc199801f0032 0x68427040399dde 0xdc19d80390f32) (w 0x7c00c86cf1dde 0x175c3d09032806f 0xd441a4895c8073 0x15a42b3803da0ae)))) (q (q (q (w 0xdc45c8fff0aa6 0x20a40fa8177083e 0x37b400c86cf0326 0x3a3a020ceef033a) (w 0x2d5a026cdd109fa 0xe1a027c54b08e2 0x4dc02785151bd6 0x2ed42ea804d0482)) (q (w 0x67420f80370082 0x67c0d087990326 0x7c01c8eef0dce 0x28ac00c86cf120e) (w 0x264c01e40399ffe 0x28ac7ff85530ad6 0x107c01b88b9120e 0x64c41481f502ee))) (q (q (w 0x6746f680190d9e 0x4dc023403d9dde 0x1a945518369100e 0xb2a020c68912ba) (w 0x193c1c9804d9f7a 0xdc45c8da91712 0x241c28a845f0c96 0x13e51580190d9e)) (q (w 0x76c403811d008d 0xda43dc87211906 0xf402786a50082 0xe7c3d4851508be) (w 0x22e44838a2b0c9a 0x6843cc8177006e 0x37b441481f5033e 0x1b941b786e7033a)))))))) (q (q (q (q (q (q (q (w 0x3bbc0c98fff003e 0x643678039125a 0x36a40219092807b 0x31dc5ca851508be) (w 0xdc01e83868083 0x3bbc7ff801f0dce 0x39401f8244807b 0x23fc5f1404781ce)) (q (w 0x11a031c30b009f 0x18c3ef80ab05de 0x20d432a839f09ca 0x12f431d895907be) (w 0xe4496803d0c82 0x1b9431a84c518f6 0xdc00f8fff0dce 0x6843cc8177083e))) (q (q (w 0x64c41481f5033e 0x6746f680190d9e 0x19641c340399dde 0xe42d48eef006e) (w 0x11ac24c403d9ffe 0x16c3c485c50aa6 0xbec338831b0596 0x1b3c48288751276)) (q (w 0x1712021c0430032 0x77438b877f151e 0xf4c048802f0056 0x379c326839f0086) (w 0x7c01e895918fa 0x6843cc8177083e 0x64c41481f5033e 0x1644777819d1bda)))) (q (q (q (w 0x241c5158a310b52 0x168449685810b4a 0x3ffc36d80190d9e 0x19341c3403d8072) (w 0xf43ef89fd123e 0x20a40fa8177006e 0x3bbc0ce8ded0326 0x168449685a90b22)) (q (w 0x643678fff0072 0x2b427a8582807b 0x11ac54c404388ce 0x241c08e8123100e) (w 0xe5c358405b9172 0x13944ac861f12ba 0x12642c18613073e 0x22e454780270056))) (q (q (w 0x7c01e86e30d12 0x1c6c4c5835309ba 0x1c5c3bf85c50aa6 0x28c42c0805b03b6) (w 0x6843cc85a9120e 0x5dc5158037033e 0x37b40c9882903ea 0x24b42c88eef033a)) (q (w 0x1b3c7ff80390b42 0xe4518846b0032 0x3ffc0cf81a10f32 0x1b3c4838eef1456) (w 0x315c51840398032 0xb2c0f18fbc807b 0x30c44c983510c9e 0x13944ac864b007a))))) (q (q (q (q (w 0x107c01b88b91dde 0x83c4838a2b0b52 0x16b441485a1125a 0xe7c00c86cf1ffe) (w 0x78c57c8db480c7 0x31ec3278dc280eb 0x1c1f183e1056a 0x3bbc00f80370072)) (q (w 0x264c01e40999ffe 0xb2c7ca8123100e 0x171c3c487210132 0x22e44838a2b00c6) (w 0x24b410785a90b22 0x1b3c2d688290b42 0x1d46f6839f0032 0x3ffc777801f006e))) (q (q (w 0x192c327804c807b 0x6436780371172 0x10416883e2809b 0x3e846f987df05f6) (w 0xe54026895909ca 0x4742a1813720ae 0x36ac03a8ded007a 0x22e400f8eef073e)) (q (w 0x16a401c841f006e 0x24b410789071456 0x3ffc2d688290b42 0xf600280190d9e) (w 0xf841c38c7b0dc5 0x1c2d4864d0083 0x7c01c80371dde 0x10201ec03d1ffe)))) (q (q (q (w 0x16a43268af110ae 0x193473e8040809b 0xdc7778655009a 0x28ac2d4801f0072) (w 0x3bd43cc404d9ffe 0xb64031cd1307c2 0xdc01c803d009a 0x3bbc00c86cf003e)) (q (w 0x7c01c83e080eb 0x157482b40999dde 0x37b44f980b10b8a 0xc0405087490fbe) (w 0x16445a287351392 0x20a42d0892d041e 0xac4197839f0b5a 0x192c832827507c6))) (q (q (w 0x9ac7ff8c7b1b86 0xb2c03a8099068a 0xe401e804d00c6 0xdc45c8eef003e) (w 0x2e22055c0190d9e 0x2f4c055895d1862 0x9ac1ae8dc3099e 0x1e6404c834518f6)) (q (w 0xf4026806300ea 0x3bbc5158fff0b52 0x7c00c86cf120e 0x250201ec039006e) (w 0xf42c483e1020e 0x7c7778fff0072 0x2c0c2c44039806e 0x193c658403d87c2)))))) (q (q (q (q (q (w 0xf40d082bd1d46 0x2fcc63582d31ffa 0xe7c274804e807b 0x7bc6f686550fbe) (w 0x6744ac82fb062e 0x296c382843502ee 0xd8c1b483e1106a 0x2b7c31a803d04d6)) (q (w 0x7c5158fff17e6 0x1b3c01c88eb006e 0x361a01eceef0032 0x3bbc0d0801f0db6) (w 0x11b2026cfff007a 0x19b441a804d05de 0xdc01c88eb003e 0x643678fff1dde))) (q (q (w 0x40343338704809b 0x13463d835d1de2 0x23ac01b8eef033e 0x643678fff0072) (w 0x199c778404f84d6 0xcdc1b187050082 0x7c02783e11542 0x3bbc01c88eb006e)) (q (w 0x1b3c7ff803d0b52 0x3fc04d40418032 0xf42d483e1068a 0x10451580371ffe) (w 0x247a027ceef003e 0xefc27282430086 0xb4c1a9895919c2 0x13402d8ef7148e)))) (q (q (q (w 0x16041ed8ded0f32 0x5dc0cf819d0342 0x31ac6bc81ef009e 0x16842d6892d0082) (w 0x16442d48a310b4a 0xdc01c88eb007a 0x241c7778a2b1ffe 0x6600f80190d9e)) (q (w 0x35ec3d68ecf04b5 0x647f98369166e 0x7c6cd838a803f 0x9ac00c8eb5106a) (w 0xd9475c89ba803f 0x6200fc019003e 0x1eec2c640378a3a 0x3c9c5a987ad0382))) (q (q (w 0x21a40388019006e 0x7c1678ee107b2 0x76c08e860a8073 0x7d421187510e2e) (w 0xff46fd403d8032 0x3ae41c9803d11d6 0x6744148799109a 0xf9c0c981a1033e)) (q (w 0x6401c8b2502ee 0xf60d087988073 0x6475c838b06c2 0xb54770404187b2) (w 0xb41438d9105f2 0x1040d0819f0f32 0xe400f801907b2 0x366c1578e568083))))) (q (q (q (q (w 0x25bc59282b50576 0x24f400c80390082 0x9fc72b4039920e 0x7c48382b51dc2) (w 0x6401c8eb51fe6 0x10e20e80188083 0x35e405081ef13a1 0x247a026c2b10232)) (q (w 0xbac4ac80a10c9a 0x19344ac404f85ca 0x1d440508795123e 0x13e02789950e06) (w 0x13c0fa81931051 0x24f402688eb0726 0x9cc1588c8902ee 0xb2c75a8043163e))) (q (q (w 0x6400f80390082 0x7c0ce884c803f 0x7e00c80391912 0x7c75c899d0715) (w 0x7e00c80391fe6 0xaf201ccff31339 0x96c14483611252 0x6464b8b530f5a)) (q (w 0x10e76c80188083 0x3ae41c589710082 0x684592404d8032 0x25c41c58041009a) (w 0x25fa020c0191d72 0x1df41fe886303ea 0x27fc0d08a010ec2 0x5dc1f383cb033a)))) (q (q (q (w 0x3ad45928361028e 0xe4c00f86cb0032 0x261a00fc11d0082 0x640a382bb027e) (w 0x3b644344041803e 0x7c1ec8041009b 0xe600c81470072 0x6840cf8fd91a19)) (q (w 0x6401c8b1f12de 0xa843028e368073 0x37e45228b990116 0x922020c081075a) (w 0x79c03580a31a6e 0xa2c7ec8e0b03da 0x1a143d68b410a46 0x1a6461c836517b2))) (q (q (w 0x1041c8829d0792 0x34cc00c80392032 0x106355814b028a 0x343428e860d0f59) (w 0x402c0988391009f 0x10601c80190082 0x6402089df2011 0xa020c0392032)) (q (w 0x6c0d4885f118a 0x53c0a68057079e 0x47474481db03be 0x1c8438880ed0722) (w 0xa743598a1d0f72 0xda434883c92012 0x343428e86850d12 0x406400c904903f6))))))) (q (q (q (q (q (q (w 0xe480580411bb2 0xeb4040401b8726 0x11a4518866280af 0x17b43d6825b08de) (w 0x222c754896d1de6 0x406400c8d0d0a3a 0x18e2a9805b8072 0x321200dc0570036)) (q (w 0x291452e8a850892 0x6c01c90190032 0xb2c3ca90748037 0x1acc3dc875b0ca6) (w 0x1eb434285530d12 0xe84686851d00b6 0x4024040904903f6 0x1046ec80190036))) (q (q (w 0x6200dc0392016 0x28ca00dc01b211a 0xe480c80190766 0x3a0c00d40578036) (w 0x3264101902080b7 0x401c3e74075a092 0x19ec5098b568133 0x11542bc887f0baa)) (q (w 0x16842f684490032 0x28742598bac8137 0x1a2433d87c51576 0x1b9c5ee83e7082a) (w 0x17b4224845f0c82 0x37ac04d40ab8b42 0x16845c880ab0af2 0x26e2f684490032)))) (q (q (q (w 0x1c8c50e80fd175d 0x19ec1f3841519ea 0x190437086e70d12 0x17b42248a3108be) (w 0x2c63448f088157 0x194471c40bb8032 0x164443f867b018b 0x2ac22a80bb1332)) (q (w 0x412404d902300ea 0x15c80483930756 0x192c03180411bb2 0x6c1d783a51fee) (w 0x406414f87ad00b6 0x40ca00dc0190072 0xe62d085d502b2 0x6e00c801b1a19))) (q (q (w 0x157c020c9b10f1d 0x168451385d70032 0xa7c00c4057a032 0x3bfc22f405ba032) (w 0x2fd480c8a270032 0xcb41fa40638032 0x16c031409b9afa 0x18e845881880b7)) (q (w 0x82480589ad0135 0x7dc6ec820d0132 0x285c02d409b83de 0x406404d80630b5a) (w 0x15e0f780572046 0x16e19183bb0861 0x2cd4330816303ad 0x16c7fb831d05ba))))) (q (q (q (q (w 0x104437386e50d32 0x2ae80c85ad0032 0x21403c8c8f0951 0x2a4051832a8177) (w 0x3ac0718313064e 0x104c7fb80490176 0x37640c48d371f72 0x16fc0f780ab00ea)) (q (w 0x16b450b801918c2 0x1d680c809b00c6 0x62470e815303cd 0x37642088b871412) (w 0x26410b82012092 0x18c2d681ef00ea 0xf1a03ad0190136 0x2e1c3728f5906d2))) (q (q (w 0x7f48248dd90822 0x16b403a900b042a 0x7bc00c809b00c6 0x40cc8114075a032) (w 0x6c80c805700ea 0x101c625405783de 0x28c05782bc80eb 0x82c0f483e50fb2)) (q (w 0x10142ef88e3033a 0x26e41181ef07fa 0x177c7908bb71069 0x1d404d88a3205e) (w 0x26e0f7903311f6 0x2e3c12b89ed1579 0x79c0f480690056 0x177c0ce83e515ae)))) (q (q (q (w 0x2ae0f783fd080a 0x177c79086f5086d 0xf840d0819d205e 0x2ac057ca4303de) (w 0x15c04d85bf00ea 0x20f40f987d08137 0x3d5c05dcfc31036 0x285c5138a0d12e6)) (q (w 0x7bc1fe80ab0b42 0x1a5c65740ab80ea 0x2cac5a086e7142e 0x2ac52180af0b42) (w 0x26c0f7801900ea 0x3c8426a409b80ae 0x64c0ce83b5106a 0xf841ef8d79059a))) (q (q (w 0x2ae0f78435086e 0xb8451e83112039 0x3b346aa87de815f 0xeec40381f1040a) (w 0xfdc0f788291dc2 0x1f9a064c3fb07f2 0x203c1028d311aaa 0x32436588311476)) (q (w 0xfdc0f780af0872 0x21a2064c3fb07f2 0x3d60ce80e7865a 0x203c1028d310fce) (w 0xfec0f788311476 0x3b3407a87de81f3 0xeec40381f1040a 0x3e436588291dc2)))))) (q (q (q (q (q (w 0xfe41fb809b03de 0x3cb207ac05707f6 0x3e60ce83e510ce 0x8340f9892d1d9a) (w 0x20a477083230fbe 0x2152088c0570136 0x8340f9893501f2 0x20c444383230fce)) (q (w 0x3d421c81110d96 0xfdc1fc83fb0192 0x32602b809b03de 0xb3413780af1069) (w 0x32421b83df0156 0x2ae02b809b03de 0x1f9c0ce8d5501cd 0x7bc0fa820b10aa))) (q (q (w 0xac55e825e815f 0x79c5c780bd00d2 0x3d143f340bd96e2 0x7ec0ff8935101e) (w 0x221c05e8ecd0406 0x64c1ff840307ca 0x253447980af1062 0x26c02b81ef122e)) (q (w 0x38bc64c40af8156 0xf9477080bd1d9a 0x7bc0c983ff0806 0x241c49e809b00ae) (w 0x2f605580af0d96 0x26b46be832d0f31 0x82c76688070fbe 0x2f441481f5040e)))) (q (q (q (w 0x7bc05786cb11d6 0x2802057c0ab0136 0x220a05ec7990d96 0x1a4434040c98abe) (w 0x3d63278d2681cf 0x1d0202dc23900b5 0x86c1b840f9800e 0x4a653886628223)) (q (w 0x14aa0a0ca711c71 0xfec4f1414b801a 0x5e60fd8ccc82e3 0x47a0bdc3150a65) (w 0x3bcc5ce411f88ba 0x6ae7798e12834f 0x24e20d7c619196d 0x115c29841b783de))) (q (q (w 0x7061c386428377 0x14320f1c19909f1 0x354584421b88ae 0x91e7798b0a8477) (w 0x25a2125c2031889 0x1aac09542539462 0x9be22c89228257 0x3e820ddc4530375)) (q (w 0xe9c7b9427783fe 0x86e22d821a84f3 0x9f602b80af07c1 0x64c5e586cb1b6d) (w 0x2bc5b08ecd04fa 0x15e02b809b0156 0x3aa204dc5691d51 0x11cc3d640ab8aa6))))) (q (q (q (q (w 0x343413ec551015f 0x640ed811d0a3a 0x15bc754428180ae 0x108c1cb895d0523) (w 0x201c14087170ea2 0x20a445c83f30dd6 0x6c00c88eb12be 0x2f40c9817700ae)) (q (w 0xa7680c81a1033e 0x6840cf82910179 0x532155c0192032 0x3aa4198855301de) (w 0xfac14987250e7a 0x48c1bd8427058e 0x203c1ca8f0f00ba 0x15c00c86770556))) (q (q (w 0x64c41888f30796 0x1bec386894b110a 0xa0438b87510e36 0x6c14e86cb1182) (w 0x40640d0819f017a 0x154c56c405d82ee 0xaae28e8ea90d0a 0x262c02e896b072e)) (q (w 0x23cc46082810e36 0x6400d829d0d96 0x6840cf80bd02ee 0xed4004405da032) (w 0x3e3445c429d8776 0xabe70183e0855b 0xae600c810b1a19 0x3f6c2b38b671259)))) (q (q (q (w 0x192c354891f023a 0x154c29c86510aa2 0x2f458d8ea908e6 0x15c0d0819f209a) (w 0x34343d6851d0d0a 0xae416590190032 0xf940388868858f 0xae480c801915d2)) (q (w 0x38ec4e58432859b 0x1dfc6a9892d0ace 0xa042a985390e2e 0xb1c41480bd1d52) (w 0x5dc0d08193033e 0x1a1480c8057059a 0xb1e4af80190a3a 0x257457189991259))) (q (q (w 0x154c4c98c3115fe 0x16242c8853d14f6 0x15c163805d169e 0x1eb42248a4b055a) (w 0x147434286891a1a 0x3f6a02ec0190036 0x159c325893516ce 0x249c4078aad12d6)) (q (w 0x194408e81371316 0xa042a985510e36 0x67c05e8ea908e6 0xb3416581770342) (w 0x1a2402e86cb0572 0x147468686850f5a 0xab480c80570032 0x2be4026405d8036))))))))) (q (q (q (q (q (q (q (w 0x3b340ce83e50032 0x25aa026d01900ba 0x86202ec95d0d96 0x1b4c46642198312) (w 0x1b4c46242c79276 0x3a5a167c905059b 0x1eb2168c4050802 0x6434382d3818a)) (q (w 0x92c83f42dd88aa 0x24cc4b186530596 0xb742c885a10c96 0x27744a388811222) (w 0x6434387ad009a 0xb9655b88388497 0x2722168c2d10dc9 0x2c435942ef943e))) (q (q (w 0xc1600c87af05ef 0xb8c13d85f51c9d 0x1bc4379872f06f2 0xb2a171c0190cee) (w 0x49c17182ff0572 0x28640ed81dd024a 0xfac1f783050e2e 0x49602b8423084e)) (q (w 0x4943aa898b05ed 0x67c12d41258032 0x76c08e8efb0342 0x1c8468681278502) (w 0x49446685eb0f72 0x49600c8a4b00ae 0x15c1f480b11439 0x11cc12d40b18032)))) (q (q (q (w 0x15440d0819f0573 0x1c840ed811d1df6 0x1eb434486b30f72 0x229c28e8d0d0d0a) (w 0x292c02b80b1024a 0x96a092c0190036 0x33d455d84a501fa 0x15343d6846914f6)) (q (w 0x3434754896d1de6 0x292c026829f0a3a 0x4942a982e38032 0x67c140825a824b) (w 0x3bec37f8d0d0342 0x1b4c08e874910be 0x216c43a8dd71392 0x15c0928251049a))) (q (q (w 0x49600c801b1496 0x1d743b28c4304b5 0x1eb42b689931462 0x22b428e8d0d05c6) (w 0x1341a883972036 0x1aac00c801b1496 0x68435e4251883e 0xbde28e8efb0aa2)) (q (w 0x1cbc13d8dbd0385 0xa4c37986f10002 0x1d2c20f837d06f6 0xbda000c8471066) (w 0x408e8efb033e 0x343433b8b611072 0x65c15c40018bea 0x14744068efb0aa2))))) (q (q (q (q (w 0x53407786f28387 0xdf41bd900b0526 0x217c0e1811d0266 0x480d82c71bb2) (w 0x1d6c388874b084e 0x1ee41f383eb07de 0x1a2405886b3143a 0xb8c34287ad0aa6)) (q (w 0x15c33b851d1a1a 0x49400c801b1496 0x19ac031400184a2 0xf9c12d8b610336) (w 0x70c50e8143027a 0x1a143d685530d12 0x15c28e8d0d05c6 0x94400c8a4b009a))) (q (q (w 0x3184094825a8163 0x376403182810b5a 0x64686851d009a 0x1d4093881081df) (w 0x1acc3dc872101de 0xb8c34285530d12 0x13402b851d1a1a 0x2c412880191496)) (q (w 0x264c0b640018002 0x8bc6bc40b1810a 0x2a2c52340ef9e92 0x35e42a88159024b) (w 0x194c3368609106a 0xb8c525829f1c76 0x1a1434c8d0d0f5a 0x13400c801b0a3a)))) (q (q (q (w 0x3c4c1a882aa824f 0x11cc38d85511316 0x6840cf88630502 0x2d841f083df107a) (w 0x34343d684490a3a 0x6c35581270032 0xd443d8419f8002 0x154414081370e36)) (q (w 0x1d94304883d10c6 0x67c36e8aab0252 0x154c68687ad009a 0x1474342868905c6) (w 0x6c35581270032 0x4244373419f8002 0x292c14f878f05ba 0x6428e8d0d0892))) (q (q (w 0x50c12d4251809a 0x4a42c480fd0346 0x3120d1c4110dba 0x31628e878f194a) (w 0x408c80583991331 0x16442d485a11326 0x18242a881a3018a 0x1a240cf901b2092)) (q (w 0x1a1422487ad0aa6 0x428e8d0d05c6 0x6c525804d00ae 0x28c412840018032) (w 0x292c5b088530496 0x49c4788d0d0892 0x13428e89dd2012 0x33c4b1419f8032)))))) (q (q (q (q (q (w 0x192c1658853124a 0x1b743298aab0ca2 0x402409388f1033e 0x34344ee86850f5a) (w 0x6402680570a3a 0x108a000c001019f 0x49c0a688e30352 0x208c3ff875b0e22)) (q (w 0x1acc4cc87b92046 0x19ac4ee80cf00ae 0x164477d811d0aa6 0x264c02685890b42) (w 0x5dc5a78a4b15ae 0x1a1434482e30002 0x402a02bc0190a3a 0x15c157901b0732))) (q (q (w 0x2b5c4ee86851326 0x147417180cf169e 0x134525800102ee 0x162a000c0190036) (w 0x6e2d08b2d198e 0x2762026c2370bad 0x29b202bc19d0456 0x290c80a40cf8816)) (q (w 0x17c834412787fa 0x2041d680b6833f 0x2e6469040b784ce 0x68e04083ad0c3a) (w 0x34948358e9b0711 0x6a604083ad0d56 0x181a05bc1a3016d 0x1814723424b8912)))) (q (q (q (w 0xa9c70b81a91c2a 0x159c36385e1148a 0x4172128c081075a 0x390c1d68e170d22) (w 0x159c5d2427b8102 0x6a413d82818542 0x8ac3ec427b881e 0x17fc16580971a8a)) (q (w 0x2041d681191c2a 0x9fc5fc838e8527 0x6a40d187ad1eee 0xa8604083ad1c2a) (w 0xaae08c84c90cad 0x25bc46342af8346 0x1b408e81770716 0xeb435781df03ba))) (q (q (w 0x1f8404a81ef0102 0x8ac4278119047e 0x10cc3ed8dc08573 0x103c70a85ff1c2e) (w 0x1f5c1d6826b04ca 0xabc0d442dd8102 0xabe04087d705ba 0x204133865304f1)) (q (w 0xb540da81a885bb 0x20465083ad0872 0x2fea0dac0810aee 0x5c30281a91e4a) (w 0x46426482d91cfe 0x1b4144828b050a 0x6d411f8081075a 0x291c0d442e3a032))))) (q (q (q (q (w 0x306429c8c0d0d4e 0x1b414482850d82 0xae217bc081075a 0x265437f879b1a92) (w 0xb8c13982e90e72 0xb2c6a382f70c26 0xeb480c806d0512 0x6d4115823f0102)) (q (w 0x6a215cc1190992 0x2046fb89eb07ee 0xb8c17d82b885c7 0xeb480c806d050a) (w 0xbb436142b98102 0xae615c90190102 0xae4216828105c5 0xeb40da901900da))) (q (q (w 0x1c1413d41b58102 0x6d41d689eb1c86 0x3854723427b8102 0x324405b82790352) (w 0x3a4213cc081075a 0xa6c34e81a905ae 0x9e403683fd1ba6 0x2040da83ad04f6)) (q (w 0x173c30286c684f7 0xa2411f87db0dce 0x1b418a83fd0536 0x9ec0da8081075a) (w 0xa0412881b48503 0x103c0d181a884a3 0x9444f58e430e0a 0x2041d681b504f6)))) (q (q (q (w 0xe0483c8a82836b 0x68c0da82cb055e 0x390c4f5840f0352 0xa8404083ad0e0a) (w 0x2041d68e430e0a 0x385416e81a88347 0x68c05b8081075a 0x102c30d8de484a3)) (q (w 0x1aac692869d18c6 0x68c13c8081075a 0x944165838111f6 0x31b43734279836a) (w 0xa4c39d86131832 0xb5c1398ca11cc2 0x6a4157840f0bfe 0xe0449788fb04f2))) (q (q (w 0x132405b82510596 0xeb43558d250232 0x68c17d81b50102 0x2fcc2c09080816f) (w 0x14462481a905ae 0xbc473f8ff90cda 0x1b414d86ab1a4a 0x2dc04081a3075a)) (q (w 0x2dc03682f10cae 0xeb408c84c90346 0x1eb463f40518102 0x99c1418dd510da) (w 0x6d404083ad00a2 0x32c7028550816f 0x2dc5d88f93070a 0xe0404083ad1ba6))))))) (q (q (q (q (q (q (w 0x37e205bc0510596 0x20405b80cb99de 0x6d41658381126a 0x32c04040b780a2) (w 0x6d41658381126a 0x92c2a840cb80a2 0x1441c2833f1cc6 0x3adc04083ad0bf2)) (q (w 0x2dc065828b10da 0x2041d682cb0702 0x180c70740b7836a 0xeb46c48f7706c6) (w 0x37e405b865300a2 0x27aa0d1c0810fae 0x34947248d5f1ac6 0x19bc3eb83ad0d56))) (q (q (w 0x20405b86530346 0x1f5c1c780ff0c7e 0x14404083ad1bf2 0x2041d68f3c8347) (w 0x19bc0d48e9f0c7e 0x9fc0288081075a 0x194c3d681a3050e 0x154c11d424b816e)) (q (w 0x5c2278637185a 0x21b4500876d0f32 0xbec18b8eb704aa 0x1a7c650843303de) (w 0x92c6ea8f6f06da 0x194c1d68dd300a2 0x68c1438081036a 0x38146e940b7816e)))) (q (q (q (w 0x5141c5838f1a12 0x2041d681190992 0x40620d1c0b7000a 0x47444f423b80a2) (w 0xe046a38dd509a6 0x46426482cb181a 0x2dc0028051036a 0x8ec0368dd304e6)) (q (w 0x7a125c081075a 0x92c15d848f0182 0x2dc02886ab1a4a 0x7e04083ad0476) (w 0x9fc1ee842d05c5 0x14452a82bb0182 0x20418a83ad00da 0x7c32b80b70332))) (q (q (w 0x7e08c84c90476 0xaac13f831705c5 0x7c04083ad00da 0x3942be80408183) (w 0x1ec24b8c1900aa 0xdb46c481a90d26 0x1aac6928dd304fe 0x304008800500a2)) (q (w 0x8e44f580b7014a 0x2041d683170872 0xadc20d4041803e 0x8cc020868f05f2) (w 0xc5c05289eb0872 0x2dc0288081075a 0x40aa00fc0c1003e 0x30400f82cb0702))))) (q (q (q (q (w 0x2e1200fc051036a 0x170a020c00505e2 0x6a458881a30ade 0xb54020817b0746) (w 0x7bc18a8ca10872 0x6d404083ad003e 0x194c065401f816e 0x231c1c54041803e)) (q (w 0xeb408c8f17023a 0xb2c18a81ef04e6 0x3fcc17d80510512 0x10414282e32112) (w 0x8ec05b8081003e 0xb8c84481e280a3 0x20400f8041050a 0x211202ac23b016e))) (q (q (w 0xb2c1c0805500a2 0x6d400f80410512 0x27ac5e88c72803f 0x150c4228f1705f6) (w 0x324c3608539028a 0x3aec08c82e1035e 0xc540f7806d04e6 0x39dc039838b023a)) (q (w 0x1aac692801f0116 0xb2c1c08081075a 0x2fc2020cb6b0c8a 0x7c04083ad0c96) (w 0x7c0208eec80a3 0x156327801e8083 0x10e416a8f030351 0x2041d68ca11ae2)))) (q (q (q (w 0xc64028406d803e 0xe1434a4051803e 0xc9418f81a90102 0x1ee028801f0082) (w 0x14403d80730945 0x22c3558d25063e 0x7c0208081075a 0x349473b807280a3)) (q (w 0x7c04583ad0d56 0x91c5d540738102 0x349433a861f0ace 0x106c16d83ad0d56) (w 0x22c1af823700e6 0x104036805113d6 0x1b1a039c081003e 0xeb403985d30cd2))) (q (q (w 0x7c020806d0102 0x204733804080db 0x6a41b6905c80e7 0x10400f80730c42) (w 0x2041d6805113d6 0x99402a8bb08083 0x7c036864b0082 0x232a00fc081075a)) (q (w 0x1a4c30040419d2a 0x40f482187fe80a3 0x21145c0885280ab 0x1ce1178a2c80db) (w 0x1a1a03dca231f29 0x31a040c5210682 0x29747ac8bbd05b6 0x2de1728852814b)))))) (q (q (q (q (q (w 0x258a060cdbf114d 0x32e45d88ed072e 0x23c43fb8f5d11d9 0x46647188e111d2) (w 0x1aa20bdc3991b31 0xb6c5de41a38a72 0x5e43ff41a99eb2 0x6d60968984835f)) (q (w 0x22c20f1c9931029 0x3c5442241af835e 0x249481f8af6846f 0x8ee48e89210ffa) (w 0x91e42780a11241 0xb2a125c6991be1 0x3d2481742518caa 0x66c0cb886284ab))) (q (q (w 0x9e65ad88c084e7 0x2f6451885ed1945 0x299213dc0190d22 0x9ec2b580191dfa) (w 0x238c10587d884f7 0x6213fc3471046 0x9ec80c42819dfa 0x4bc01281ea84f7)) (q (w 0x1b343f3428383de 0x1b3441842858f9e 0x8840b642879032 0x32145a14289807e) (w 0x6a400085fb018e 0x1a445ec827b144e 0x164a13dc0192032 0xa2e2e285c909c6)))) (q (q (q (w 0x38ba0d8c4790361 0x141c2b842938326 0x142c10d429b8b6a 0x2cac57d421b9ba2) (w 0x86a150c5b70ebe 0x2da44468aff09fa 0x148430b89788437 0x3a843be42ab867e)) (q (w 0x2c00880151082 0xade6e887c2855f 0x5b215cc5a119c9 0x10da16bc17306ce) (w 0x2d0a15cc40f0572 0xcbc00042db8d22 0x7c20883c685bb 0x22a40ff87cc85c7))) (q (q (w 0xbb62748a6e85cb 0x108c2e381b10b89 0x1c543a8877f084a 0x6c61f487190e2e) (w 0x35e2178c0071b49 0xbde1f083e30672 0x2182c3b71b75 0x3fc2183c0190672)) (q (w 0x291416d80d506ca 0x158c2a642db9eb2 0x30d478343098a2e 0xc2e28b845310e2) (w 0x1fa43ff820f0fed 0xc661038822862b 0x218a18dc47d0a59 0x2c2a193c12d026e))))) (q (q (q (q (w 0x6a416d432b96da 0xcc61fb8fde85b7 0x20e2199c3f719a5 0x4bc0f242e585ca) (w 0x3c2c5b8433b8152 0x306c3b843458312 0x5b21a3c01f03de 0x413444943498a5e)) (q (w 0xd6e579838e8697 0x270a1afc4db0066 0xd8600f81ef1836 0xd6e1af802b06b5) (w 0x4021afc5531969 0x40400c436d8992 0xdc6264827b06df 0x26fc27a857319e5))) (q (q (w 0xfc05684710016 0x7bc00f84af06ae 0x2b61b081351a2e 0x22416f84c103a5) (w 0xb7e29a8348826b 0x7bc1a38bd72065 0xd7c3ce898d0c6a 0x4064005900b0742)) (q (w 0x185400f90490606 0xcf483a83712012 0xd1e32680190002 0x194483d8b5d04a2) (w 0xcf419a8ff704d2 0x41ea134c0190002 0x9a413683470ca2 0x419e86550596)))) (q (q (q (w 0x281405643478032 0x154c0b3898d015b 0x406465a83930016 0x1954165826904da) (w 0x41ec1a3801f2092 0x41d41b890090ca2 0x193400c8001067a 0x2c0f780ac8693)) (q (w 0xd6c2508992815b 0x9b41a383490016 0x408a1a4ccb504d2 0xd2426e8837132e) (w 0x18540568cb50aa6 0xc0c1a3865120f6 0x9a413686550596 0x412480c900920ea))) (q (q (w 0x7c00c8001067a 0x2b632683710016 0x105a134c1471601 0x621a3c6e51902) (w 0x1944095434986da 0xfd419f800086af 0xd6e00c80ad0692 0x408a1afc4a70f1d)) (q (w 0x406480485a106ae 0xd7c1a4827b015a 0x176a056c35b0032 0x20921a4c0d51632) (w 0x1204473835783ea 0x2db42ed85d71632 0x25cc2b480bb03de 0x35b8bbe)))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,178),(1,163425615864559321056148537350),(4,1026919682631073927),(7,1026919682631073931),(9,1026919682631073939),(11,657604719695413264),(12,242),(13,626472622208469602207874433178),(15,1581239),(16,100957333674368742474727496),(17,842273747377578119),(22,1094477526070321287),(27,211),(28,1139534414742757527),(29,7121280982050149761170),(30,842258352268427370),(32,8265006138415116664865),(33,1400971),(35,37222603098597377640277616519279640711),(38,1013430876934512797),(39,133602609520790),(40,75264598429080764441837767),(41,114910240563337),(42,8264852999535111446559),(43,68917073743765615859425439),(45,869298093518168209),(46,16913465464),(49,12483526684),(54,871584749322576784880501506073),(57,869290946961055897),(58,139100771729565),(59,3735528645998027023593271840337698645522653198),(61,195611150781995882031524077590),(62,58337054090517623562469515),(64,133605830910099),(67,76472122120488911333630093),(69,139104932995265),(70,544755279439118145865691332752),(76,12483428368),(77,133605763522695),(79,34156139261164601313984526),(82,626472924476817994562544238760),(83,8265010643666294120544),(85,16308559961),(86,1695927),(87,15235342471),(88,37886933063521479356941617020387041416),(91,9150449851754554531870),(93,864778000343892001),(94,138548264124550),(95,869295894763405457),(96,9150449853955188408377),(98,1139544311891460284),(99,1026919683100868776),(100,123709622419576),(101,9150666030035837517881),(103,1139544311153041589),(106,16711983320),(109,1008905284121591904),(111,66498631664601462463430801),(115,1139547611231699154),(118,708186330525489717430808944659),(119,8412584595705207955609),(120,1072111387911702669827462397966),(121,282270278373146871828672757766),(122,133606837543093),(124,126457663119507),(128,133603213631566),(132,9150666050926625734753),(133,1859759),(136,8117283551094550700171),(140,41210936217157393979016444960349552672),(143,139102516691098),(144,1008889889078911009),(146,74960522101592658541912216),(147,9334921798841533825192),(148,14765670539),(149,1035928528602734689),(154,507612242114560930430376452250),(160,120960373588107),(165,113262248255635),(174,279794095989347741577211330592),(176,869297543829495962),(180,86744597003439445391958033),(184,7121285480150742540412),(188,2398324453952106733582),(189,36574175471427282517827601),(192,14206428078128464511811598),(193,12322780866295170981919),(207,3813538712263482532463274011779211),(209,1135043461982658740),(211,1035946675645563080),(212,1139547611231649965),(213,1049465171511754958),(215,554652149332885408491537424398),(216,390660774542806199975480254115423709274138),(217,6715331001493094449206),(218,6789108968389117878408),(219,68008977151764571309482017),(221,126458669998286),(222,121508115734677),(224,8929305125891811532982),(225,8966158076696325251222),(229,121508719665298),(234,1013412731167154326),(241,564562320288991114303527608456),(268,87421711753366),(269,8412728714191080497297),(278,56825306493165181198278796),(283,8265069173412978876431),(285,41210936217151951820151936521968410656),(291,8855364983772758269967),(293,1139544311152943261),(296,1695790),(297,42041460276082867009977037173379293198),(298,67706967156870089911959585),(299,873792345753075846),(300,873796743799586950),(301,124804368777350),(302,67132504457827065467285634022837059613),(303,873791246241448070),(304,873793445264703622),(305,873797843311214726),(308,115462613950599),(311,13490135175),(312,107214464712872),(313,864778550032515136),(315,34155069282441684479819793),(316,138550948839478),(317,2039994),(318,124808663842951),(319,1008911880117420065),(320,1908937),(321,716156462586454049),(322,138550948528144),(323,138550948626460),(324,65287861012938631364616327),(325,8276094665860160089353458796740640),(326,11843318655411645177888),(327,41874576557865098696580131602163679366),(328,136905506365575),(329,8412728714192892461213),(330,869297543762387097),(331,819742553758736438),(332,239478555724302879372056982676053456799775627191435274),(333,75264044999724857205956753),(334,8412584594056007590023),(335,139104530112690),(336,5132056289260196125301374752891025),(341,133604555808915),(342,16912924726),(343,878288799226003489),(347,564568667813847574482876825616),(348,1139534413736288416),(350,95669055742090),(351,102266125508746),(352,102266259726474),(353,8412670175645214982294),(354,12987016787981905813536),(355,1523813),(356,4612122915974116999197),(357,1425454),(358,12483125315),(359,1523779),(360,9335151504415446753448),(361,124809335423180),(363,7969808679346279465096),(364,113262248444051),(365,1139547611231650008),(366,51),(367,7859263322892843270280),(369,76473708544979550105477272),(370,7084369466307731963937),(374,13577312604387052888081),(375,11843354666614263267366),(376,1094501167113879699),(378,100615985520774),(379,73450656126184428645122202),(386,1121502422638174368),(387,1532085),(388,133604958216342),(389,1094498968560287878),(394,8265006121922442043416),(396,8264843959344669401113),(397,136128400686889749762659555718424179056646),(403,864775251229229120),(405,8412728729036769140881),(406,87971601719435),(408,1094480824873951386),(409,1094480824873951402),(413,5903674260600472608903),(417,837769598330101906),(418,87971601817735),(419,76473561092630749182853276),(420,9187491977381509513361),(421,62870562857093628412641416),(423,9039881982802352586920),(424,1116998272919207993),(425,29319845686869884500394006),(426,8892357587952935248066),(427,1031410080937156639),(428,120959836577951),(429,864778000343941153),(439,12550856782),(462,8892357563211104788625),(476,1121529912375025817),(481,626472924476781960265416843416),(483,74960522106096258303393944),(486,23878683279857277890461727),(502,123617277192009961460531234),(504,557138306314228841378277933192),(506,102264380407942),(521,76472675473257231524511897),(532,1020139065046356348182167224352),(535,702645114417979425),(549,1139544311555645621),(550,14794739153262386675778),(570,1035941177416278150),(576,1013431425616298014),(582,58035339139943329654644769),(590,279807093454649707523289243680),(599,824246703410520199),(618,711654513233231905),(637,76473524235189542268297410),(641,23879015370789649801011222),(642,9335169517712632668314),(644,58035339135439730027274273),(649,139100771664029),(653,133605428469966),(660,824246703410528401),(683,123314123386405014953541657),(685,310374242490502703344517289643383903584392),(697,7564079388915934544008),(698,9187505488733100589209),(702,1026942225639678146),(723,1094500066058780819),(732,9335079443521531822237),(737,1008893188151312417),(741,846779546028187787),(744,477896845173195353846318374943),(751,1008911880251736097),(754,126456320942227),(759,1080987069696835665),(760,47153494035810483368894497),(763,13208413754460270772294),(765,139102986346675),(775,138550948593688),(785,73450656270311162935525526),(788,106115422896285),(803,131957301805228),(804,15906611389),(821,139102315061402),(822,1139516821147631786),(825,788217356233130129),(848,310372248648528833011484091986929035346056),(849,1135043461982863540),(852,1135043461982617780),(860,1139516820946329760),(866,1121530463204868153),(868,138554706690072),(872,614076899472173896322188918918),(879,74961665804228828026634297),(884,68917073743775511530954897),(885,2398346975798534291481),(886,1008893738108371040),(892,15089887040847405711394),(893,3449143),(894,139101778436253),(895,3514655),(896,3547439),(898,1139516821147680944),(900,66496823744058005826723980),(902,3449113),(903,3514649),(904,3547417),(907,3383583),(912,3547423),(913,8117513250619136376978),(916,14499591248083033849922),(917,3318087),(918,788217906391629963),(921,10551974489564368805902),(923,3481903),(927,1094484123408851079),(929,2892087),(930,1085473624679514269),(933,3547447),(935,80273610948675),(941,3547457),(943,1139534415279661201),(944,711649014735487006),(945,11142297321521979711530),(946,14765482131),(950,1080944184179867760),(952,1008911880251703329),(953,76472970819351583290286225),(956,3514703),(958,702641815480746012),(962,279807093454708262015361998880),(963,13577312604388730609711),(965,3383655),(966,1139534415279677597),(967,16309256394),(970,11806425149669892284448),(971,72846193360509894789431449),(972,80273610948714),(975,75264635367604907933286594),(979,14757953769650516557876),(981,1026944424662917323),(982,1884387),(985,136355885244595),(986,19647110820264355939139598),(989,136355885326525),(990,3579064710499651502097),(991,7969939295831846011032),(992,3383631),(996,133605831188693),(997,1094493470600011923),(1005,8855504605810728960144),(1006,1008911879848984609),(1015,684627416971264024),(1030,133601334313099),(1033,115460466196614),(1034,7969714102104837218440),(1040,299616552525263421529146122272),(1043,58034269170230913495998497),(1050,846779546229653676),(1068,945857636842258569),(1070,819735405792378934),(1072,107214598815896),(1073,864771402066083904),(1077,927821796849270862),(1078,1008886590141939808),(1079,66801121396443998319747208),(1081,24181431311140196295327758),(1083,23879015370781403396653070),(1085,127007687368839),(1094,8412728721890614984864),(1098,133605159985353),(1099,8892357587952868016288),(1100,626472924513747514806054297794),(1101,1121529913046376658),(1102,68008718901850589315121288),(1106,1026942224498704541),(1127,10201571352),(1150,869291496716894365),(1161,702645114417717281),(1165,102816284008607),(1186,1013430875927601309),(1188,87971601719431),(1206,16309223622),(1207,1094477526070411414),(1209,864778000343957537),(1210,12322934001327489499206),(1213,107212048482320),(1216,9150621011627119288416),(1217,1080966725309087856),(1220,4381461043096104420541146531512456),(1221,3449209),(1224,9150593986187708997784),(1225,1026940025743884441),(1228,36574286124867380446691360),(1229,4665330579186002438049520207462432),(1232,13872496542763753201752),(1233,133605159592083),(1234,932333094467477639),(1235,1697887849535651862),(1236,1589788262728417302),(1237,36574286196931022469922886),(1238,87971601784979),(1239,133604220297363),(1240,1026940026280878283),(1243,133605830647955),(1244,44131105699797613446176793),(1246,16926990841650492131713038),(1248,11142315338119512449038),(1249,1008911880251637793),(1250,8965991420966902775942),(1253,1135043461982617785),(1254,14027399318),(1255,14508844018487257410519054),(1258,42041460300844690331590099581383467022),(1259,76472675527300427052957836),(1261,136904768422041),(1264,2398324455051618361358),(1267,87971601793177),(1268,87971601784974),(1272,7416311780993062305928),(1273,3514721),(1274,9335174016364055011498),(1275,1085473625417785504),(1276,1085491218744606873),(1277,24181431311148993462222862),(1280,1134987379708313724),(1281,123709823385753),(1283,9335079445721964413122),(1284,1139531664957218976),(1288,106113543651481),(1289,8412728724089973891266),(1290,107214867251356),(1291,1802435),(1292,3383607),(1293,36574286156372784414244886),(1298,195611453197918226425913270294),(1300,2547999),(1302,869290946961080477),(1303,1139516820342284448),(1304,1139536064882999490),(1307,9150593972441799458873),(1308,932347937941610635),(1312,842261101920067731),(1313,16980418748),(1318,1139516821147631770),(1320,14496743571),(1322,842269348257251467),(1323,1597590),(1328,9150512907648506642489),(1330,1139547611231748312),(1332,1139543209829310624),(1338,9335079445721964552386),(1339,1103501219409182857),(1340,7563885732483294199948),(1341,8966158076695587487948),(1343,14295441555),(1348,3481969),(1350,11806208971939372072977),(1353,1116998273120780461),(1355,14497112214),(1358,767579650770084912868771586086),(1359,1508759207657734176),(1361,13872496542762679066649),(1363,1441255788969918496),(1364,1116976274834137143),(1365,120960373448863),(1366,13872496542762075086873),(1367,13208332681418425950255),(1368,1013430876934234265),(1369,8264857500385557954656),(1370,16912613392),(1372,1116999922856960055),(1373,9335079437474352136386),(1376,1445686270402904086),(1377,19647258430258388293386262),(1378,8412661165696778182803),(1381,851282596369686674),(1382,139104060407989),(1384,14497013907),(1387,1597594),(1389,1013416029702013078),(1394,1013430876934512799),(1395,869290946692645017),(1396,16309108890),(1397,3449191),(1399,14094229639),(1400,1026942225169875094),(1402,14094508182),(1405,9039931536143424225474),(1406,544757696257681158551681302668),(1407,1026944424662892738),(1408,115462613680263),(1410,8892357587952331268290),(1411,1116998273120706712),(1413,1026944424931295426),(1414,4888645092303967519637040748986520),(1415,8855279415932480438384),(1416,1121515067424448672),(1418,76472970819346636159336608),(1419,106115020226720),(1422,720663361889640587),(1424,1013428677173059743),(1425,136905573081145),(1426,1094477526070542490),(1427,869297544030929050),(1428,106115221528736),(1429,123709823721632),(1432,1013397337668722827),(1433,12987016787981636993041),(1434,869295894763380881),(1436,16309223574),(1437,1085491220019650705),(1438,133605831123098),(1439,123709152272538),(1440,139104597319868),(1442,36572404367797585294180384),(1443,19647110851799450076315670),(1444,118761350373577),(1446,133603750527158),(1447,14094540954),(1448,6973675491067398676618),(1449,1094498968359362743),(1450,1013430876196315281),(1451,990907380568522946),(1452,16926990841650492131688462),(1455,9335079428127496331421),(1457,869298094524833945),(1458,8412728726838417309849),(1459,279803768576604364068803043350),(1460,123708816728209),(1462,123708548259985),(1463,87421443252366),(1465,1589814654229102662),(1466,29319698112943136233275424),(1468,29319698112917294823981078),(1473,869295894494970001),(1475,1139516820946149533),(1477,8966144564247773454530),(1480,9335079445720152088721),(1481,55616491349509745386070151),(1482,14497235079),(1488,326709291443578763060133405436107263696928),(1489,109413756493959),(1491,111225344855148633803726895),(1492,1585386372356341792),(1493,136904298954960),(1497,15906521293),(1498,130307229155533),(1499,1139516820207960209),(1500,954879131560116373),(1502,1139547611231781084),(1503,8412634140800210690201),(1506,9298276039463033012434),(1507,16308625543),(1508,36574286156395326617550880),(1510,29319845686895725909377038),(1511,3579082724901046706193),(1513,115462278439051),(1514,139104530301141),(1516,16376553667),(1517,806232304901111955),(1519,127008090243279),(1520,7379494858986439647366),(1522,12987016787981637378080),(1523,279794095952431733781381193750),(1525,1121523315305357481),(1527,76471679376098848704438396),(1529,1139540462862344379),(1531,136905506955469),(1534,67705712670180088998838368),(1535,139102516641946),(1536,1139544860908806301),(1537,73450656270317209377054865),(1541,123705729687694),(1543,123709823819936),(1544,38219483530618670629929661365341126678),(1546,76473745632148872733720770),(1547,34155991687204313848217632),(1551,16912678936),(1552,14094033031),(1553,118761349963929),(1554,113810125045895),(1555,1139516820409286813),(1557,100953275647418391828496463),(1559,720663361889706126),(1560,1121521666105114818),(1561,139104530219221),(1562,133605831155925),(1563,118760544854169),(1565,130305953980587),(1566,824246703410585742),(1567,534854175943384603354314457224),(1568,8412584596254762442891),(1569,127007687123079),(1572,1139516821147566234),(1574,1135043461982617789),(1575,14094483479),(1576,100616052662419),(1578,8929066404872709161106),(1580,1139547611030061237),(1582,9335115471767922434203),(1583,1121523865061171353),(1584,133605428011155),(1595,14496686215),(1601,10551785325185745502233),(1602,9335174031210213744834),(1606,6715326495144419672203),(1610,4543737650481146651058823999266847),(1613,76473708738656327737770163),(1614,1008911880251326497),(1615,1139516820946133137),(1617,16376553698),(1618,1139531665762771132),(1619,1026942225639629000),(1620,869297544030838929),(1625,87421510336647),(1629,76473745663680668268716211),(1631,115462278439071),(1632,102816485294234),(1633,819754099772031030),(1636,873804443132616861),(1639,1013397337870123150),(1640,1121502422235340957),(1643,869291496448458905),(1644,869287647553724561),(1645,1139516820744831129),(1646,106114483200145),(1647,1094478076094660755),(1649,7121294492848293650486),(1651,15532703509397612847192),(1652,73450582312183234219262006),(1653,869295894964723857),(1654,869296444452053046),(1656,711654512695975969),(1658,9335079437474217869466),(1659,9150593986187239162008),(1663,873796744135131270),(1664,8966135548799832473746),(1665,1121496924475826326),(1666,10738720915),(1667,1035943376841785487),(1668,1035943376841785478),(1669,873796744672108682),(1670,16309305522),(1671,16309305525),(1672,1094498966748709010),(1673,8929066404873044705419),(1676,102815075917971),(1677,5866749245605387747352),(1679,878307482668359705),(1681,8855274904080005603375),(1684,1085473625619234989),(1688,9297870667660967288857),(1692,8855148809893817745441),(1693,58639691477383589835980938),(1694,8486511180284925698087),(1695,8412728726288393060512),(1699,927828394320977935),(1701,1121502422637977753),(1703,116010692018355),(1704,8855274911783164182555),(1705,12987070831177165439005),(1710,9150620988537844391975),(1711,8412584591307564245127),(1712,564559297937638673671957897362),(1714,837768498281513018),(1715,102816283967647),(1717,810742502202261534),(1718,56221876731642478905729159),(1719,8486448143090188738710),(1722,7748465777505060724878),(1723,67706967134359789363265632),(1724,8412584595705812050080),(1726,87421443252359),(1729,65289410570967669760229511),(1733,9335169510015111635099),(1734,1013428676904624273),(1735,8412584595705744941216),(1736,833262149740863630),(1738,8264857502583775559738),(1742,131957301805227),(1743,7748425240711105986695),(1744,87971601817747),(1745,8301958174457740894356),(1747,55919534564749182701256838),(1749,115462546604170),(1750,96217939001479),(1751,100617260753031),(1752,1121502422503882858),(1754,103366643761311),(1756,118757323251847),(1757,869297544769216672),(1758,1974499),(1760,1139547611231781052),(1761,1139544862250991788),(1762,9335133471323024957600),(1764,55617118610871343442477204),(1765,1121502421430042769),(1766,1139516821147615392),(1767,7969939295830436675730),(1768,8412728724089973784721),(1771,16926990787607296603275286),(1772,12483543070),(1775,98967590600851),(1776,810742502202245148),(1779,8892357580805304238225),(1781,72846193360509896266252482),(1783,120960373448861),(1786,138550948642846),(1790,5829855740962542395422),(1793,1117027411856695450),(1796,1080981022584717456),(1800,1013425378637856907),(1802,1139516820946280621),(1804,941344690761965702),(1805,7121294485151041167390),(1807,9187347845151808798750),(1808,842273746303697030),(1809,136903292166328),(1810,58639839069350577686372486),(1811,716156463526002742),(1812,896308694488260742),(1813,564562320289099202343851950216),(1814,7121262966551994310710),(1815,8412728714191080497306),(1816,1026944424931434690),(1817,1013429225384230936),(1818,96723215973969593341706272),(1820,120960373604556),(1822,626472622282310604104041676952),(1823,9298276039463032750258),(1824,837756402579759239),(1832,1523837),(1834,7084252339176946802713),(1836,1892398),(1837,788217906391654539),(1842,58337459954917691727519774),(1846,1117019159009247337),(1847,13087727775),(1848,824254949747802251),(1849,66498041368780108440174737),(1850,6715326496793754263686),(1856,1139540463197888699),(1858,11806425149670160793647),(1859,1139543211641364653),(1860,124806851911818),(1865,8412728729038312980637),(1867,124806650757288),(1874,9335137996364538454189),(1875,13872496542763753201720),(1876,16309223559),(1882,1094478076094898346),(1890,9150593983438795243670),(1892,73449401720558119835222150),(1894,16912728094),(1897,1013428676367556761),(1898,87421308977176),(1901,102815008792729),(1902,16309362842),(1903,810742502202212376),(1904,98967590600810),(1905,1026919682631098536),(1907,8486430115490425069607),(1908,13825949774),(1910,1974318),(1913,1769667),(1916,123709018079385),(1917,133605964857494),(1919,16309166281),(1920,87421711687819),(1922,869298093987979409),(1926,11806425149670160719904),(1932,86441110935733452277014553),(1934,7158178969948368552070),(1935,8855301948225745174700),(1937,138555110088899),(1941,869298093786661009),(1943,846779546430816403),(1944,932347937874485393),(1946,102816284008587),(1947,1288112508703596570),(1948,12987485162342346924063),(1951,54408192786748712834834463),(1953,68917073725751215135105169),(1954,8412728714190879137937),(1955,13577312602188029632529),(1956,106115020071065),(1960,68917073743777711762563266),(1961,564568668109027014758045581457),(1963,8412728728487013326993),(1964,1139547611231649980),(1965,869291496448450713),(1968,1121502422705283232),(1969,75264044999732556740444320),(1970,131956832059439),(1971,62871263855890825760325768),(1974,14508844018487257410486286),(1978,1139544311555612853),(1981,11806461178467179749408),(1982,9150404801458388541468),(1985,1013428676904345745),(1987,106113543643278),(1989,15033409632),(1994,10551893420373096783894),(2002,106113543676046),(2003,279803768724178326555694850080),(2005,1585388571379499040),(2009,1121528813870317752),(2012,76472675437228434505547921),(2016,16913268832),(2019,2914887322415409610766),(2020,8264983604474263158880),(2021,62870046285209169762017416),(2023,66800826302568819349110920),(2024,106691651544554202632413198),(2025,8264961087019841667105),(2029,16913399920),(2030,8154420235271450837128),(2033,65289853400915678606860424),(2034,102815075917974),(2035,1121530463137374361),(2036,139104060145821),(2037,1080962878159519856),(2038,138551350878272),(2039,93698687838172068329078806),(2044,1026919682966642856),(2049,10551803340134145040398),(2052,16644522104),(2053,12483493912),(2054,1139544862251032757),(2056,869298093987930257),(2059,1135009372759752872),(2060,2064570),(2061,12483739702),(2063,138549069176862),(2065,15033909344),(2067,7600896314764337471503),(2069,138553499009120),(2070,106114214731921),(2071,1008893188419747873),(2072,869297544030847121),(2073,139103322112160),(2074,8855301930079440609313),(2076,711652310518341665),(2078,711654513232846881),(2080,9150422813660022513722),(2084,12886425664),(2086,97318457401482),(2088,810742502202146832),(2089,54408008319310178454085665),(2090,1139516820207952017),(2093,1121502421430018193),(2097,10551749296938616537105),(2106,16107651184),(2109,15436562534),(2110,9298276039463033053394),(2114,133605763915936)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2577735 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd5e47383571091 0x7c4b9813906b5 0x218c0fa877c8273 0xd7e5b68d3e86b7) (w 0x2e521b0c32d0ef9 0xa343ca436da0fa 0x65c0ce8d10851b 0xf8a0e1cefb0386)) (q (w 0x16246808ca30f76 0x145c0d343718a3a 0x69a1bac4570ac2 0x103400943779692) (w 0x1442a440138812 0x3682028cc3108be 0x101c75a4381843a 0x86e11a821a8707))) (q (q (w 0xd5644b83551119 0xe161fd80ef02c1 0xf721c3c2a50871 0x35e2077c3fb01de) (w 0xd9c0e643899ec2 0x27e45858796871f 0xe8e0e48174873f 0x162424d85911799)) (q (w 0x3eac2c243a58b1e 0x21cc38b849b0efe 0xe961d2817703ba 0x38f20cfc19f03d1) (w 0x147467a43a7803e 0x6e2b285670036 0x353c00d8bb318b9 0x48058307067a)))) (q (q (q (w 0x200c3fd8a0715fe 0x64467880f0aca 0x2e5407e87ee8037 0x145408f81410a9a) (w 0x16842ea8deb09fe 0x307c00d87fb1006 0x295401187ee8283 0x1fcc56887f3028a)) (q (w 0x168455540238036 0x344c1f2828f0a3a 0x66415d8ccf1c4a 0xea60028a550166) (w 0x1fbc1d5c9a30031 0xdcc1d4801b1b5a 0x8e0ce87fb0046 0x1fba1d4c01b0755))) (q (q (w 0x6740f683a918ee 0x31521d4ced50036 0x1a40a283ad95d2 0x340f481e700d6) (w 0x30aa1d7c3a90332 0x13a41d680f10ef6 0x78405a80690ffa 0x1fdc181809100d6)) (q (w 0x2d60f78199001a 0x1da078c00d0759 0x133404f89fb0c62 0x129c3fe84e9012e) (w 0x20043f680f10936 0x50440487f70606 0x2d471080430fd2 0x2cc43e183af043e))))) (q (q (q (q (w 0x1fc41d480050332 0x504404801b0046 0x3aa400c4023a016 0x27e2db85d680ef) (w 0x1efa05ac5a1183d 0x284c080829f0a2e 0x8c3fd88030992 0x6c05a85d52016)) (q (w 0xa7c13b82b681e3 0x200c2a687bf023a 0x1fdc0a088090ff6 0x1ff42ea80230fd6) (w 0x2d416d835101e2 0x1ecc00040f18036 0x145c6e882411802 0x402c3fd880301e2))) (q (q (w 0xb6c2ea85d70046 0x3672078c01b016a 0x101c1c186e7176a 0xcf414f8dd10482) (w 0x5043fd880301e2 0x175c2ea900b0046 0x307c00c80b50036 0x2d60858ca28047)) (q (w 0x191c6e78d8b0249 0x14142d08765176a 0x6c365880f1d02 0x764011801f0282) (w 0x2e2c36440f1900e 0x176c2eb87fb1006 0x6c07887eb0456 0x37141e341018046)))) (q (q (q (w 0x1fac115810107fa 0x8c00f814101e2 0xae44fa812681e3 0x4061fe83891622) (w 0x2fcc1e18bb50381 0x200c08085a1003e 0x3c401181410036 0x170200dd00b183e)) (q (w 0x36843f740f196e6 0xc54080cf011292 0x4843ff9039083e 0x16b44eb412183de) (w 0x5066868018824b 0x7061b483231e7d 0x104464f84370dca 0x10da0f0c1ef0b5a))) (q (q (w 0x7060f784350382 0x147463085391b9d 0x4040e087ea8483 0x1ffc09087f703de) (w 0x313412086a284ef 0x10342048edf20b6 0x1fac0f0801f04ee 0x4843fb81ef0202)) (q (w 0x416c76f42418ffe 0x70420687bb0812 0x7bc08087eb0482 0x7063ff81210fee) (w 0x1a1407f83390075 0x7c401851d15e2 0x1b22120c5ab0d92 0x1ffc09087f703c2)))))) (q (q (q (q (q (w 0x1a146f7803a84ef 0x90413b851d18c2 0x4043f581e1003e 0x1fdc0f781c10ffe) (w 0x3cfc21b41c18242 0x7041e381ef20b6 0x7bc08087eb003e 0x7063ff81210fee)) (q (w 0x7840e083fb0c1d 0x1fdc0f781010fd6 0x1b22080c7ff0242 0x17c035812515d2) (w 0x34147d281890fde 0x1fdc08085c3068a 0x1fba080c1ef0242 0x10bc19689491a0a))) (q (q (w 0x1ffc0f78101207a 0x49600d87fe8203 0x7063e68095115d 0x1c6c15886fb1fdd) (w 0x60613a81df0302 0xd0c08181070b11 0x41e00085a10bf6 0x16220f0c1230035)) (q (w 0x1a1c00c42418b42 0xa7e1fe883484ef 0x285a15bceff0031 0x159c0d342b98b42) (w 0xe0e5aa8afe862b 0x62194c32919d5 0x353c70143899c7e 0x2f1c6cf43a99946)))) (q (q (q (w 0xec64e28018875f 0xece00680070002 0xd7a178c2f10031 0xede779835f8ad2) (w 0x2ec1ab81ef0ad2 0x247a1abc5df12e6 0x1fda1e1c9270d96 0x17446b541218242)) (q (w 0x1f1c0fd87c287a7 0x8440ff87ea87ab 0x39b44ac43d587aa 0x25c11387ce87b3) (w 0x23da1eec8c9204e 0x214a1f0c8410142 0xcd400c43e99bfa 0xce619c8018866b))) (q (q (w 0x621f5c6850031 0x1a4400c43ef8cfa 0x101634b801887e7 0x6220ac5170031) (w 0x19fc00c441b8a46 0xcf619e8018883b 0x62210c6930031 0xcfc00c43418682)) (q (w 0x10965748018867f 0x62213cb530031 0x2f1400c442d967a 0x11665de801888a7) (w 0x6222ecbf70031 0x1f2400c44639866 0x11b65ea801888cf 0x62237c96d0031))))) (q (q (q (q (w 0x26bc00c4479990a 0x11f661a801888f7 0x62244c7cb0031 0x318400c448f912a) (w 0x125e6888018892b 0x6224ccd0f0031 0x33a400c449f9946 0x12a666f80188947)) (q (w 0x62255cdc10031 0x340400c44bd9e46 0x131676e80188983 0x62263cefb0031) (w 0x3d6400c444b8896 0x133e7ba8018899b 0x62269d0850031 0x188c00c44e1901a))) (q (q (w 0x13a62d3801889c7 0x62275c9b70031 0x1e3c00c44ed8a36 0x13c653d801889df) (w 0x6227acb4d0031 0x2c9400c44f79d92 0x39e073801889f3 0x6227fcbd90031)) (q (w 0x32ec00c450594ca 0x142e60180188a0f 0x6207ac0f50031 0x25bc00c40c5818a) (w 0x144633b80188a1b 0x62027c04f0031 0xb400c42918522 0x145639f8018805b)))) (q (q (q (w 0x6228bc89b0031 0x33c00c41a98352 0x92e1258018819f 0x62052c0a50031) (w 0x2ac00c42f785ee 0xaae15580188157 0x62040c0810031 0xccc00c43318662)) (q (w 0x70e0e180188667 0x62028c0510031 0xb6c00c409b8136 0xc2e185801885b7) (w 0x6228dcb390031 0xdb400c43098612 0x13ee27d801886db 0x621bac3750031))) (q (q (w 0x2f1c00c437186e2 0x147e5c580188a3b 0x6205ac0b50031 0xebc00c43a98752) (w 0x661dc8018875f 0x36b2195c32b1ead 0x15fc77943b9833a 0xec418583f3089e)) (q (w 0x1eb46e1822b0446 0x194c15a82bb1b1e 0x31241fe8a43149a 0xf8a15ac64f0772) (w 0xe22185c4a91e3a 0xc2c32987ad0752 0x7c1dc8331097a 0x346405e4331856a))))))) (q (q (q (q (q (q (w 0x147c2ed43a98e5a 0x159c06a8ef30bae 0xee41d440d58456 0x16f455543a9856a) (w 0x109401b8259094a 0x2041dc891b15ae 0x87432987ad06ea 0xcc415a80d50752)) (q (w 0x36aa06ac19d0caa 0x67432a82b5806e 0xa3c36e80b48663 0xee401b8aab038a) (w 0x39c439680b301aa 0xcc415d83e307ca 0xc3c00740b3833a 0x25245fe43318626))) (q (q (w 0xee62728b748753 0x81c3e68b551151 0x115467b44a9840a 0x26b4196885c8a43) (w 0x1fcc3e685239afa 0x2e443e645279072 0x117c25f8afc8a57 0x168c4a285d90abe)) (q (w 0x5c2296c21f0312 0x1fcc3e688c1176e 0x7f410088a9102e 0x5c60f7820303ee) (w 0x13bc01b84b31c71 0x14c62d688168a5f 0x168441c88b103ee 0x152c07d8c3e8a67)))) (q (q (q (w 0x16bc242849113e2 0x4cc2be878d140e 0x15f4242854e81f7 0x121609988b5115a) (w 0xaa40298f871151 0x14fc7ee820f02de 0x12142dc845f102e 0x14cc09980fb1162)) (q (w 0x22d4456857d03de 0x82445840fb8976 0x22d42dc8a07102e 0x3c0442e4485915a) (w 0x205c248c9490702 0x82441c88a90f9a 0x7bc0fe82150426 0x20e453a8f828a67))) (q (q (w 0x205c10281f10f9a 0x121429988b10b6e 0x121645688b50fe6 0x33ac21a840b1c59) (w 0x22c2299d05519da 0x83c105852b8a56 0x14aa29dc8ad116a 0x22b445a81f703e6)) (q (w 0x22c42d9888c8a57 0x14cc3e680fb041a 0x14ec454852b1072 0x12140f788ad116a) (w 0x1e471340fb8a62 0x406a0f2c1e501c6 0x22c436a883902e2 0x5c645688b51722))))) (q (q (q (q (w 0x2a40d9870910b9 0x34661780d10146 0x344242cd7d0365 0x1b94151834e81a3) (w 0x6fc713828902d6 0x79403c81b30372 0x34429980e901c6 0x44c05881ce81a3)) (q (w 0x2a471381b310ba 0x22b445a80d10146 0x3ee42098cc28163 0x2c401f80490366) (w 0x2c607d81ef02e2 0x14ac45485331071 0x7bc05888170a76 0x22c41c187728163))) (q (q (w 0x7c410488a91072 0x22b445a8817040e 0x34605887f301f6 0x3c1471683690dc9) (w 0x1d7a0b8c411170e 0x22a410a88b10a5a 0x3ec45688b502e2 0x5c606880b10fe6)) (q (w 0x2da420882a10dc9 0x7f40fd88b11152 0x1fcc06881711072 0x7bc45688b50162) (w 0x5946d140b181f6 0x22c42eb843516ca 0x7e410084110fe6 0x22b445a883905ca)))) (q (q (q (w 0x2c43e680fb03de 0xda40b282e281a3 0x1343728da30d76 0x282467641718822) (w 0x5c445841bf8fe6 0x3ec0f781bf0426 0x3445c380b10f9a 0x13457d86e482e3)) (q (w 0x6fa144c4111656 0x5c414488b10426 0x7bc45688b5170e 0x34405887cd01f6) (w 0x1fcc2b4878c82e3 0x22a410b82111162 0x2c43e680d102e2 0x22c42b48ab081a3))) (q (q (w 0x7cc10687f31072 0x1f340688817040a 0x38ca058c0fb0162 0x1772068cb210952) (w 0x1fcc3e685010ad2 0x34441c81f103e6 0x149a068c81703de 0x22c4104820d03ee)) (q (w 0x205c0f780d101f7 0x5c60f7852281a3 0x8244588c0f0dd1 0x22b445a81710fe6) (w 0x2ac20dfc81703de 0x8343f988b116ca 0x22d40df87cd040a 0x3460688817115a)))))) (q (q (q (q (q (w 0x1fcc4588f570f99 0x20e40f881f703e6 0x205c45688b501a2 0x205c0f780fa81a3) (w 0x2c2c2b28f8281f7 0x3ec06888ad116a 0x81460587f2837f 0x205c07d81bf0f9a)) (q (w 0x81477c87f2842f 0x205c07d81bf0f9a 0xfc44f3428983de 0x14c43783b50266) (w 0x85c144857d1da6 0x6fc3e682050fe6 0x3440f788ad116a 0xd7a029c0fb102e))) (q (q (w 0x3460f788ad116a 0x7c43f981f30f9a 0x14c41c881701f6 0x1fcc456832a80a7) (w 0x22c410587cd040e 0x205c02988a9041e 0xe8c2ee4053916a 0x22d471540fb96ca)) (q (w 0x22a20dfc1ef115a 0x6e471681e51fa6 0x21407d81bf022a 0x22b445a80e301d2) (w 0x3f4a074c05303de 0x10c442e88a90676 0x7bc0e381b90226 0x38ac0dfc05300f2)))) (q (q (q (w 0x12fc0f788ad116a 0x3f8c6e840dd81ba 0x22d425f80dd16ca 0x37602981ef115a) (w 0x389a0e3c4091c59 0x71c4548fd30222 0x5d40b5857d01be 0x14c0f788ad116a)) (q (w 0x12140f78c2e81bf 0x45471688a91fa6 0x3740708f4501be 0x7bc45688b501d2) (w 0x2a442e40df80a6 0x10e445440e98146 0x35c08980e91fa6 0x7bc0298f4501be))) (q (q (w 0x217206bc8b5115a 0x19c07e81118056 0x35c350816b038f 0x7bc45688b501ba) (w 0x217206bc0df00a6 0x5ac0158053036a 0x109206ec0df03de 0x3740f2c06b00ce)) (q (w 0x79442e40dd81be 0x14c06e81130056 0x15a47e9421781be 0x6fa144ce2d1152) (w 0x22d4075808501f6 0x35c02981ef115a 0x85c0b9828901ba 0x37408a811301d2))))) (q (q (q (q (w 0x35e02981ef01be 0x38b4671855b03ad 0x22b445a83b50776 0x5940af805303de) (w 0x38c6f38f1e81bb 0x368407440df81c2 0x2a4c7e9867301be 0x264c04280dd1152)) (q (w 0x22d42b485630ade 0x57c02981ef115a 0x40c1f5408581ae 0xd9466140dd820a) (w 0xcec42e40fb8546 0x389c0b681130372 0x14c03c808503de 0x45c0e48f5282cb))) (q (q (w 0x4dc096885c82e7 0x14c0b9816d00f2 0x3f4c0f788b5115a 0x20c67688a902ca) (w 0x59604280d700a6 0xa8c0c7811101c1 0x3f41b28cc30832 0x16c454981cf03ae)) (q (w 0x7bc45688b50536 0x389a088c0530162 0x107c0888fd31e02 0x35c0a9816500a6) (w 0x3840e381cc8223 0xed41dd8e2d19c6 0x5ce0a9805303de 0x8b454980fb01d5)))) (q (q (q (w 0x3f4c07e829b1ba2 0x22b445a8e2710ba 0x4440a9805303de 0x35c0b281731152) (w 0x37a015c02b03ca 0x6cc72d822d05aa 0x37447e98e27025e 0x44401580e101c6)) (q (w 0x22d40a981731152 0x35c02981ef115a 0x7ac7e9402b82ca 0x22b445a80e31ba2) (w 0xac0b6811702ca 0x37e029808503de 0x37441e282a301d5 0x37c0748fd30536))) (q (q (w 0x35c45688b5083e 0x44c08b82d702ca 0x2140f7802b02da 0x31dc07040df80a6) (w 0xb5c06f88a91c5a 0x2140f7802b02ca 0x19c09a82c281d3 0x384074885d00d2)) (q (w 0x33b47168ce301d6 0x44c06f88a90776 0xac0b682d7022e 0x22d406b808502ca) (w 0xae02981ef115a 0x22a47e98133098d 0x21602988b519c6 0x117c42e80690269)))))))) (q (q (q (q (q (q (q (w 0x22d40e681170226 0x21402981ef115a 0x454042822c81af 0x21602980d71986) (w 0x41467188590861 0x3f4c42e88a901fa 0x7bc04281b300ce 0x12401f804b00a6)) (q (w 0x3d1401580cd01a6 0x21602988ad116a 0x22a47e981b3185d 0xfc02981ef19c6) (w 0x344042802b0092 0x22d44528052810b 0x336456802b0096 0x4540b18e2d0861))) (q (q (w 0x10c2069c05303de 0x75c04180d919da 0x3f4c45480d3019a 0xac068808502e2) (w 0x279a015c05303de 0xa5c0f34083830a 0x389c05888c103de 0x20e02981ef0106)) (q (w 0x2160f785a30bad 0x20c41c82011162 0x15a401587cd00a6 0x20c41c82011162) (w 0x86a015c02b0f9a 0x20e02988ad116a 0x1f340fc852d1071 0x22b4029802b0fe6)))) (q (q (q (w 0x14a041c083116a 0x20e2041c083010a 0x7f445487cd0922 0x20c45882150426) (w 0xac3f9805303de 0x14e0c48e2e8057 0x2a9a041c2351e85 0x406a042c8a906a2)) (q (w 0x2c62d180371bde 0x280a029c21f00a5 0xfec17b40cd8b46 0x2b0471a40d18466) (w 0x304412c826f1552 0xf8c13f8db50342 0xb2c17d83211ff2 0x193c3dd832f0982))) (q (q (w 0x3fc75286750c9a 0x127c0a0864b023a 0xdc5788281056e 0x9ac1b98a311b7a) (w 0x16b431e826d04ca 0x375a069c5a90b42 0x21041ab82751572 0x5dc4818a691122)) (q (w 0x192c0ac864f197e 0x125c212811d0afe 0x9b41b98af11de6 0x16842d6863d08da) (w 0x111c22784490b52 0x34e0698445002a 0xdc26084eb0b11 0x34c1b98e871b7a))))) (q (q (q (q (w 0x187c44c867481a7 0x16a427f82d5182a 0x34c0d483f30956 0x5a069c63d04da) (w 0x81c3fd40d78416 0x23ea06cc8df103e 0x37e0058011104e 0x3a070c01503c5)) (q (w 0x1df2074c3b50776 0x5a075c86d03ee 0x1dc207dc86d0402 0x2b9c6b541118ada) (w 0xa8c1b3800e822f 0x218a09ac437086a 0x5666d08f011292 0xc620b1c13d1565))) (q (q (w 0x39544714165842a 0x21120b2c12102ca 0x34143be4171a07a 0x21b20b9c32d1292) (w 0x6164a4832d1a0a 0x6a6828820d1bc1 0x2fba0d9c5691845 0x102c06d41b98daa)) (q (w 0x13ac07f84c6837f 0x41320e3c4970282 0x1c141f18d610086 0x22c44cc839306a2) (w 0x2bfc45f87bb08a6 0xac2a989931862 0x127c3448499115a 0x22d40e381410682)))) (q (q (q (w 0x16445a787ad085a 0x3920e4c0370b12 0x139c45d87cd073a 0x171a0e7c8b509ca) (w 0x78e01581cf16e6 0x78c45885a10559 0x122c457806b00ca 0x11bc247885d08c2)) (q (w 0x126c15b81c900ee 0x10945a7845f0b22 0xdc456842d0b12 0x71c0a083410932) (w 0x2d3a0e4c8b50f5a 0x114c2cf8bb318ba 0x50401b856715fe 0x339c45d41e388fa))) (q (q (w 0x38e40ed864d0e36 0x15fc1408611116e 0xac07388bf0a42 0x11f42a9811d0d12) (w 0x127c456846f03c6 0xc4555883902ee 0x16240d084a3026e 0xdc2a888b5038e)) (q (w 0x23044d48d528063 0x205c0bb88390062 0xac6f785891556 0x154c01b8551023a) (w 0x71c23781e31162 0x722018c8ad116a 0x22b45a78c3109e2 0x9120f2c8b5006e)))))) (q (q (q (q (q (w 0x70407180e51c5a 0x2442a88b010052 0xac0ed81dd023a 0x1dfc0ce87171072) (w 0x1dc14885530b8a 0x16f425184bb0986 0x7940bb81930342 0x126401b802b08a6)) (q (w 0x16442df88b5038e 0x1c8479b40e388ce 0x17142d4878915e2 0x154c0f188b101c6) (w 0x674251883900ee 0xdc456802b0342 0x38e2c888b5038e 0x2bbc01986110391))) (q (q (w 0xdc45a84c7098a 0x217402183708067 0x5041a081e50066 0xce23388b5038e) (w 0xce019817701c5 0x22c425c81cf16e9 0x78c4d8845f115e 0x11c4014855308fa)) (q (w 0x128c28e807708d6 0xc424d81a108c2 0x71c01984ef0b12 0x22b401581410932) (w 0xd4a018c037116a 0x230445d859b09ca 0x16fc2bf84590c96 0x1b9a019c8390056)))) (q (q (q (w 0x1b2c4608bf3010a 0xac0ed87170ea2 0x4dc01988b10ace 0x1eb42398551023a) (w 0x2ecc25088af1172 0x13bc018845508b6 0x205c03b858902ee 0xdc55588391bde)) (q (w 0xdc16980308067 0xdc13e40338066 0x2f9445d40858062 0x1eb432888af0c96) (w 0x2c438b88b10efe 0x50c41c872303b6 0x154c0198085023a 0xc4015800700ee))) (q (q (w 0xce01b858902ee 0x117c250860908e9 0x146c1f584870a72 0x217407e81030aa2) (w 0x13bc2c4806f0066 0xc401b88b5115a 0xd4c0578c4e8067 0x6840ce825b1072)) (q (w 0x10940bb827908f6 0xc401b8a31194e 0x38c445884e50b22 0x22bc45688b50066) (w 0x2d9c44440858056 0xac0ce88390216 0x22a412e88888163 0x84624872b0ca6))))) (q (q (q (q (w 0x109415a849b0086 0x16f43d685f50162 0xc442d88b3034a 0x1e243ad84e50a6e) (w 0x22c45f2877f0f82 0x154c45788ad1c62 0x15ac45f84770056 0x21422a8af1023a)) (q (w 0xae45a80370066 0xac40b85ad0559 0x36f445d901b0066 0x19443d6402b8062) (w 0xab2015c0310056 0xc43d684691462 0xcc45a802b08de 0x17c4431402b915a))) (q (q (w 0xce022816a8063 0x37ba022c0b30595 0x17b424f40858b46 0x164416240b18be6) (w 0x3c627280f081c7 0x21b207ec3fb086d 0x418c3ef41a5904e 0x3ec3b041c1909a)) (q (w 0x40642fd83428393 0x2c41c241cf8002 0x1aa44c483ea83cb 0x73429f8151022a) (w 0x8bc53c415183a6 0x2c4008899300fe 0x140a481550322 0x8bc1c3407f803e)))) (q (q (q (w 0x7c002814902b6 0x74e0588c4082ab 0x5240ad815516c6 0x3a20aac01f000a) (w 0x8bc0aa817500fa 0x1fc00f80050292 0x8bc594407d8162 0x19462f815082ab)) (q (w 0x109402181610cd6 0xa9c117801f006e 0x54c2188115001e 0x1fc0aa80b1045e) (w 0x140a4807d02a6 0x2b2c0004065803e 0x644032801f07f6 0x1f6058821a80cb))) (q (q (w 0x373a03fc3bb13ed 0x40620a8c0b11862 0x2c422f4153860e 0x56e05889b082ab) (w 0x28c2105c0b11325 0x2c456242178162 0x87e0588afe8437 0x3a116c0b11609)) (q (w 0x2c4004400f8162 0x8ce0588c308013 0x11e211ac0b1112d 0x2c42be42458162) (w 0x99605888a484bb 0x2efa136c0b10ae9 0x2c4063427d8162 0xa060588aba818f))))))) (q (q (q (q (q (q (w 0x357a144c0b11ac1 0x2c46e842978162 0xa860588dea8537 0x2bc2153c0b1194d) (w 0x2c426342c38162 0xb4e0588ee2858b 0x13a216ac0b109c5 0x2c43d542e58162)) (q (w 0xc660588a7485ef 0x13c2190c0b10739 0x2c4585433b8162 0xd7e0588e92869f) (w 0x379a1b2c0b11629 0x2c44ea43718162 0xe1605887728707 0x94a1cec0b10dd1))) (q (q (w 0x2c45af42538162 0xfc6058888c8747 0x2e42205c0b10a15 0x2c47fc44138162) (w 0x15e05880568833 0x29214ec0b10539 0x2c414940a58162 0x70e05881c28527)) (q (w 0x3ba028c0b100a1 0x2c47a840ef8162 0x4e0588012883f 0x13ea1cfc0b1073d) (w 0x2c41aa442d8162 0xcae058832a86ab 0x3d8a1dbc0b1076d 0x2c428f444f8162)))) (q (q (q (w 0xcc6058833088b7 0x20a22fc0b10a59 0x2c402940838162 0x34605880d080a7) (w 0x3a2070c0b101c1 0x2c409a40e98162 0x71e05881c6826b 0x38c20f1c0b103c5)) (q (w 0x35481140b18162 0x10d418881be81ab 0x20dfce150872 0x28bc7e0446b86ba) (w 0x3f02235c46b01b6 0x408c23582a31b9a 0xa8c0df8fc08547 0x172c0c982b4837f))) (q (q (w 0x6fc811824307f6 0x1532151c65501aa 0x94c219856d02ae 0xecc01b83fd0512) (w 0x23ec7e083070002 0x2542f7902303de 0x6fc15188450fb2 0x35432786551232)) (q (w 0x24cc4d38ea684a7 0x39c19786890dbe 0x401b849f07fa 0xc5c3ff81231f82) (w 0x24ac08582530472 0x193c49786532046 0x22c406a8845037e 0xc6c0a740d5803e))))) (q (q (q (q (w 0x2a8a0dfc4ad029a 0x3d2408b42538d12 0xb12039c22f00e6 0x77408bc11d02ee) (w 0x8be39c86ff03be 0x22ac13a86511201 0x5dc7e388f5015a 0xcea151c22f05d2)) (q (w 0x353c08f8b4f0416 0x9d40bc89010ff2 0x4183833d1156 0x10ec1518c4911ba) (w 0xac44e088c505d2 0x245208fc22f05ce 0x2f7a08fc11f0d96 0x6340e84179806e))) (q (q (w 0xca446e422f84ca 0x1f4c5b787f9072a 0x60c0488097107e 0x1de41c9843f09a2) (w 0x223c13a85fd0f22 0x192c480843d0882 0xa8c32688f48547 0x1d2c000832f06f2)) (q (w 0x223c13a85fd0f26 0x10f432589010c9e 0x10f455742a38882 0x104c3fc42b18882) (w 0x80c0fd87d311f2 0xb120fdc43b03fe 0xf9c54e42e9823a 0x1c043a58e850ec6)))) (q (q (q (w 0x9d42fb87930eb6 0x24241818441087a 0xde218dc3970546 0xcbc32e83f31646) (w 0x1b2c0008631122a 0x1c043a5879b0ec6 0xc6c3c9878b1222 0x242418182750562)) (q (w 0x1fe218dc9050546 0x4740f7822117ce 0x25c0f681e90fa6 0x7b615189090122) (w 0x1f4c47c82292065 0x197c1768ba709ba 0x1c043cd82e70c62 0x7b4268877b0f82))) (q (q (w 0xc0c21f843d033a 0x1b2c48a82a31212 0x2840fd811e83db 0x245419781ed107e) (w 0x242418186cb0002 0x194447a89050546 0x223c46e831b1202 0x7b63658904823f)) (q (w 0x8fc1c283190bb1 0x25c47c84dd0fa6 0x20fc26889750996 0x10ec21f843d0306) (w 0x154c07888f8812f 0x16a419d85910b42 0xac448080c50b4a 0x1dd4575843f087a)))))) (q (q (q (q (q (w 0x25e1518909012e 0x24444d585530a35 0xdfc0738689023a 0x41978037093e) (w 0x9d415887930e96 0x23d432889010f5a 0x7b448a83fd012e 0xa8c4848441087a)) (q (w 0x25e167888f023e 0xddc01c40f18caa 0xdc3df89150a36 0x1eb400086cb03c6) (w 0x2cc1b9843b120a 0xfcc48a4039812e 0x24143d686cb093e 0x1dd457585f71222))) (q (q (w 0x10f401c88f912ea 0x24244808441087e 0xb3c07888f50546 0x13941078a9e8073) (w 0x16b447c881d12ea 0x10fc21e85910b42 0x47e283800081e3 0xe604b86530071)) (q (w 0x63405081391f8d 0x12843a7883f11ea 0x13bc094817705ea 0x10ec10f80b1169e) (w 0xe4455888f006e 0x1d3c1a78128812f 0x25c2378ad108d2 0x10ec01b887b0ca6)))) (q (q (q (w 0xb3a04bc0391156 0x109c16641398342 0x241401c88ab006e 0xb6a04bc0970f5a) (w 0x1b2c48a824501e2 0x7c46e843b120a 0x60e48480391156 0x1d3c41f8f3915a1)) (q (w 0x3c42c4812905ea 0x237448286cb122a 0x1f043bf84e5003e 0x24442fb890110f6) (w 0x25d43ba8aeb0306 0x10f421f809711f2 0xe445584411212 0x4e421240f1806e))) (q (q (w 0xaac134874f094e 0x22ac01b80f111ea 0x4e632680f18072 0x2840c1c64f111d) (w 0x10fc21e817710ee 0x237441f820301e2 0x23e401c88ab003e 0x140c0c1418d812e)) (q (w 0x80c0c682c5023a 0x237421f843d107e 0x23e401c88ab003e 0x4e447a80f1012e) (w 0x85c0438e388273 0xc8448a84dd01ca 0x83c12482c916ea 0x7ac1c9835d02ce))))) (q (q (q (q (w 0x2e8c40e88f50722 0x121c01a8029005e 0x6740c4855308e2 0xb1428d855105ea) (w 0x10f401b8139028a 0x7c46e843b087e 0x25c47c80391156 0x16f471c402f81e2)) (q (w 0xe61ff8f2e806b 0x1752043c19d1965 0x1b43f540978536 0x153429b8ec480db) (w 0x1f440fc883c81e3 0x1fea09cc3d50fee 0x37a0c1c8411a3e 0x2d5410f40df802a))) (q (q (w 0x24d403e87e6831b 0x215469881fd03f2 0x102c3f341ed922e 0x20c42698205069e) (w 0x7b40f7891700a6 0x20c40c48b3e83f7 0xdc0fd88f3040e 0x28c50041fb83da)) (q (w 0x23cc7d283810a3a 0x84c10a88310fce 0x7b40fd89350412 0x1bec16e837a8147) (w 0x1bc140901883db 0x40c23982590342 0xdc1628af50aa2 0x71a037ca570002)))) (q (q (q (w 0x15bc52841fb8f5a 0x28a40ed420f825a 0xcf483a422186f6 0xaa40b7423f8002) (w 0x44c2b48231102a 0x92608180008463 0x7cc497832b0fc1 0x20ac4278d3903ee)) (q (w 0x9a612482e483e7 0x24bc1cc81fd1331 0x154c2b580b112c6 0x168c49742a38b22) (w 0xaa642781f303fa 0x55415184891b55 0x20241f586890a7a 0x4f409680ff109e))) (q (q (w 0x2d3c0068015058a 0x22ec20d82490b12 0x21449740ff84d2 0x4f642781f30406) (w 0x1762124c12d0585 0x1132134c3f10b66 0xbc39442b1805e 0xe01780028587)) (q (w 0x155a079c02f01e5 0xbc14c42cd805e 0xa2e017828a8533 0x6fa0d8c02f0361) (w 0x10c1f1402f805e 0xff406241bf961e 0x3164858fdb042e 0x6fa167c4a517a5))))))))) (q (q (q (q (q (q (q (q (w 0x242c1a0825907fa 0xb9623480c4837f 0x6fe00281bf1fb5 0x242c1058543059d) (w 0xdc1728548859f 0x7c0068149059e 0xb9607f876c859f 0x10c1f242cf859e)) (q (w 0xbb617282e79306 0x3fc3b681bf05cd 0x82c7698fea837f 0x2c9c25381bb0b7a) (w 0x16245a781491892 0xdc4c1804317a6 0xb9419c834100ca 0x242c0df82cf05da))) (q (q (w 0x260c16241bb803e 0x3f3a0ddc1bb037f 0x8e42b984ef0976 0x82c49787bd0fc2) (w 0x154c28e890b0136 0xa4580892100ee 0x3b12014c0370aa2 0xff412286e5080a)) (q (w 0x354c2e289650b22 0x154c01b890b0b7e 0x78a167c1bb00ee 0x1dfc167892f0f5a) (w 0xa44048c830e2e 0x22ec485855108e6 0x6ec03b8037003e 0x78c06287ac8053)))) (q (q (q (w 0x6ec03b890b0aca 0x1b941298962818b 0x25942c883fd048a 0x3144978d530b8a) (w 0x1c6c38b898b0efe 0x47409b81db1012 0x1dc0f985530052 0x7c45d890b1056)) (q (w 0x64c0ec81770376 0xa40ce884e8053 0x3160a18ada8053 0xfac3a5832f06f5) (w 0xa8c2e286890f12 0x24bc4b182a90732 0x2c40a88809109e 0x4dc0a18591054e))) (q (q (w 0x16245a78553023a 0xdc03b858f058a 0x22ec0dd80070052 0x76a014c90b003e) (w 0x1c4414c873300b2 0x2aa43c4875b0e42 0x54445d88090b8a 0x4740a381370b22)) (q (w 0x24fc1628589169e 0x3fc01b890b10f2 0x80c0ec80770aa6 0x5340d685c482a3) (w 0x1c6c38b870d0efe 0xe5409186eb1906 0x51c1c841ad8406 0x12647f541bb867a))))) (q (q (q (q (w 0x1eb4165830f0626 0xe0c25c8247008e 0x16a429782810fc2 0x118423989650f7a) (w 0x2c042a882c91242 0xa4409b820b0196 0x20ac0d6880904de 0x80c0a881770326)) (q (w 0xa4476890b03b2 0x1dc2a9851d125e 0xdc57781bb1176 0x11c043884e808f) (w 0xe5456140478a3a 0x202481a832f07ce 0x23b40998d671b6a 0x6fc08e892f0052))) (q (q (w 0x1db402184f91176 0x21e023898301fe 0x369c05a89db0f75 0xb2c1858cc10662) (w 0x1f842a484610a06 0x4f40a48bcf0416 0x13e44908087109e 0x126c03584a70b22)) (q (w 0x2d3c262811d0086 0x6fc3b6858f0b12 0x242c49780471306 0x3fc01b802911da) (w 0x3cd4147830a808f 0x10c03582cb09f2 0x11843b689210a06 0xd3c2a48077091e)))) (q (q (q (w 0x1624120849b0162 0x7d407f890b0b1e 0xdc02380851056 0x7b2043c02911da) (w 0x1c6c2b388bb1552 0x76c03b809b028e 0x7d404381771306 0x214415802911da)) (q (w 0xa608e8037008e 0x50c58782411fb5 0x11c01b8029109e 0x154405781e28053) (w 0x11c01481bf0a36 0x152014c90b006e 0x34032404783b2 0x11e023817080ab))) (q (q (w 0x142201dc01f0075 0x7c1e34065891a 0x21e0598d6c810b 0x67a057c01f0da1) (w 0x129c21240b5801a 0x68405681c68197 0x32e32887ad0196 0x71a09ec0370b11)) (q (w 0xfc2b941518102 0x5c63d68452807f 0xbc20cfc225073d 0xf4a09dc13b0556) (w 0x7bc3a28f4900fe 0x20ea0d6c5bf0b86 0x5d20ddc8c30406 0xb020bac3c104da)))))) (q (q (q (q (q (w 0x13941d241bf8ca6 0x3ac0f9c0a103c7 0x1bf443582cb0eda 0x1d8432886530c96) (w 0x111c15c886d197e 0x6fe0df8257088a 0x295c77985690291 0x9dc1ed8ad683eb)) (q (w 0xfd412b844704b6 0x285c2d68a148407 0xe640918220844b 0xc3c18689c2848f) (w 0x33c42e8807284a7 0x2b9c21b831704a6 0x92c171407383de 0x92e81e81ef0b5a))) (q (q (w 0x37d4068c19301a1 0x40f42df85c30496 0x10446fa424b83fa 0x1ac12d425387f6) (w 0xd14664858f038e 0xdc00f81891f4a 0x25241b042579a0a 0x341425e8257085e)) (q (w 0x9be125820903de 0x8240f78173085d 0x13d412b41738496 0x7bc13781730746) (w 0x387a0b9c24b003e 0x3992125c5c319ba 0x170c81e824b20b6 0x9be1e5827a8497)))) (q (q (q (w 0x2064654830520a5 0x582147c1ef1b96 0x33741698d65030e 0x372c104828f19a2) (w 0x5cc13781ef02e6 0x10bc3ea82568413 0x92c10981ef0412 0x16fc0f781fd02e6)) (q (w 0xda41ae83ea82e7 0x16fc0b9810083fb 0x5ce6d083a88203 0x58c02f838f0169) (w 0x10445c381e703d2 0x4040f781892056 0x7a40b1806902c2 0x4040f7818903ce))) (q (q (w 0x365458e886c80bf 0x2d64a483cb1a32 0x208c10281850fb1 0x40409281ef00be) (w 0x341412d81c680bf 0x7bc4a4801f03de 0x2b6c56b8d0a82c3 0x58e101819d1ace)) (q (w 0x7bc0b089491a32 0x5860f7832d00be 0x20aa026c5a30099 0xa120c2c7e1040a) (w 0xd94142420384d2 0xa1a101c20309e6 0xa1a104c4f306ca 0x80c102820904d2))))) (q (q (q (q (w 0x17c080812503de 0x167c2ec420382c2 0x56c277420987e2 0x19641048e090b9a) (w 0x56c22d8ae482b7 0x58402f81ef0412 0x2c841aa415b8406 0x56c0c282350162)) (q (w 0x17c080812503de 0x81440f415b82c2 0x404092815b0faa 0x111c260415b82c2) (w 0x7bc6d0801f0892 0x58422f804c82c3 0x58a026c05f02b6 0x1092062c19d018a))) (q (q (w 0x6740f480c500d6 0x7bc02f804d1a32 0x11440648ef2809b 0x316083901880bf) (w 0xa6c10f841506ed 0x194c32a82090a02 0x52440940c983de 0x3240058447002a)) (q (w 0x1f52064c04d003e 0xa120adc84103f2 0x2320b0c3fb0822 0x2361b38da30b46) (w 0x10dc21a831120a2 0x7bc51681f902c2 0x32426a8101024a 0x2346b54161809a)))) (q (q (q (w 0x28b421b84350622 0x32426a816104a6 0x40406a804d03de 0x7bc66e8d76811b) (w 0xfec81140c98202 0x10e413383bd010a 0x326064810103de 0x1f4005801503e9)) (q (w 0x326026801f0192 0x58600f886100f9 0x102403c81350399 0x4d401c886c826b) (w 0xc7419180db1f92 0x1415e83328073 0xc8c0b080db0072 0x3240b09023063a))) (q (q (w 0x234026810103de 0x87c2408b548073 0x1202046c8410aca 0x23604685d71b1a) (w 0x175a064c5651b19 0x7c440f834f031a 0x11c06481ef011a 0x13408081250072)) (q (w 0x170c2d184d48073 0x13ba023c04d0072 0x176410f808d8966 0x170c0ad80470bae) (w 0x404092804d0072 0x116c2eb403983de 0x1362b480478bb6 0x7bc01c80cd055e))))))) (q (q (q (q (q (q (w 0x7bc01c8569076e 0x2cd47a482708193 0x2e0c52b8ef302be 0x33652b8ef302be) (w 0x4060f78cd90071 0x10242068e97038d 0xe48088101003e 0xf7a07ec1ef01fa)) (q (w 0x49618e8419018e 0x4d20adc1371725 0x4540ad8263031e 0x7bc0668125076a) (w 0xe407e831d0202 0x377c19b80ee824b 0x40401c81250316 0x8ba077c0fd063a))) (q (q (w 0x49608a81b50096 0x98c03c81910399 0xed408a815b024a 0x45600f81c680f3) (w 0x33407780791d2e 0xc7408081ef0072 0x102480b407981fa 0xc7403c83fb0822)) (q (w 0x36a03cc10101fa 0x3366f08d6b03ee 0x11a409682170e45 0x3be01b846f0a36) (w 0x7bc02d8f2b0199 0x16e03c80c90072 0x3345db90311be9 0x32401c81ef0776)))) (q (q (q (w 0x7bc05f40fd80f2 0x2e0c6b540bf81fa 0x2fe07e80bf03de 0x29e06480a700b5) (w 0x29c066d02d0199 0x29e03c80c90072 0x3340fb840f050d 0x32403c8039014e)) (q (w 0x332053c0bf00b6 0x1e401c80a707f2 0x37d202dc05b0192 0x1ae4143902b03ee) (w 0xed4064807903de 0xed46dd803900b6 0x16e01c81ef00b6 0x1e601c80c904aa))) (q (q (w 0x4400a80fb1081 0xcc00440a78016 0x722019c137053a 0x40bc01c812d00aa) (w 0x386a05fc0c900b6 0x40bc20683bb192a 0x82c6dc816c819b 0x3ee09b80330112)) (q (w 0xeec0b582a50861 0x384714821a81fb 0x41407e8ddf0112 0x18407d80bf0392) (w 0xe40f781d103ae 0x32402d80a7205e 0xeec1c3406180f2 0x16c81780610026))))) (q (q (q (q (w 0x4e0f780390192 0x7240e980e9070d 0x18420680330026 0x1e4064805b205e) (w 0x5aa009c1ef0072 0xcc05f8013019a 0xe40f78061081a 0x1e4064805b205e)) (q (w 0x15b409b8d828027 0x5b4245854e80c3 0x9942b68061017e 0x29c817803903de) (w 0x4e00980c900b6 0x40bc18f81ad01b5 0x262c2a986b280c3 0x18619280608113))) (q (q (w 0x335c004800f0391 0x4c08981ef00c2 0x32402d902f0072 0x1840f788fd00f2) (w 0x32402d902f00f2 0x1f9c10088548013 0x8043ef400f926a 0x16c36a86cb1d9a)) (q (w 0x2822030c0c91f16 0xa5409381e5037a 0x4c030800f2046 0x7bc01c902f00f2) (w 0x3fa2009c0c900b6 0x10d421b83bb0fb6 0x4c039800903de 0x184007902f0822)))) (q (q (q (w 0x2601c80c900b6 0x136400b841b0aa1 0x3e09989e9134a 0x1df2009c51d0185) (w 0x106c436820d0b76 0x1364007855104fa 0x28444f48067134a 0x240998a57009a)) (q (w 0x71a007c1ef0072 0x3c009819d0216 0x7bc4f48067003e 0x3e00480391422) (w 0x3541798c270351 0x46a009c1ef15ce 0x1c019829d170e 0x30c26b84ee800f))) (q (q (w 0x28240678013000e 0xc2452b804d001e 0x7bc4f480670266 0x1e01c80091422) (w 0x377c7ad83bb1b91 0xd0c0a0400f81ee 0x6e482a800f04b6 0x7c66d80071292)) (q (w 0x7bc4f480670266 0x1e01c80091422 0x4e12d82590281 0xe22007c067001e) (w 0x27a2019c25b04b2 0x3c4f4405b8a3a 0x16c0998a571422 0x3e0f780390012)))))) (q (q (q (q (q (w 0xeac2b781a307d5 0x3c130841b0206 0x7bc4f4806700b6 0x4cc52b80071422) (w 0x2f82003c0390012 0x5bc0b5856d0506 0x27a458b843506d6 0x99c004813303de)) (q (w 0x1e0038039076a 0x2a413f81430431 0x9444e8009800e 0x3e0f7814303ce) (w 0x3c16b85690011 0x7ac012814303de 0x1ba004c14303de 0x7bc4a4400f8286))) (q (q (w 0x2734046850e804b 0x50c16a845b046a 0x2c00380090fba 0x5c201cc02503de) (w 0x146c01b85670abe 0x943ee803904d2 0x7bc0a18009001e 0x4e2004c00b000e)) (q (w 0x2c2b4821f16d2 0x24003835700ee 0x270c01f820a801f 0x7bc277800f0ee2) (w 0x1dc004800b000e 0x444132400f8a3a 0xd5c03b800f06be 0x26004800b000e)))) (q (q (q (w 0x4e2007c1bb1195 0x1dc4012c97300fa 0x111422f85d68073 0x11a01fc5a30b0e) (w 0x11e00380d903de 0xe74708891310c5 0x11c2af821f0162 0xfc06c8d050012)) (q (w 0x1c0f781e70266 0x81c0d98022807f 0x66c0c482730efa 0x34140048007007e) (w 0x1bb201fc03703de 0x552018c1890062 0x346a023ca5715ea 0x1f5452b81b30422))) (q (q (w 0x1c223801111be 0x98c1e2405b8012 0x14640b780490a52 0xa6c611853505be) (w 0x7bc1a48009000e 0x176c0998569152e 0x1f2024c1ef0ad2 0x8c470c40618022)) (q (w 0x240f7812d102a 0x7fc43140678ad2 0xb2a039c761002e 0x60c012407985f2) (w 0x2360038771004b 0x16b405140a7807e 0x1040c486cd027a 0x234053812102ca))))) (q (q (q (q (w 0x13840184041800e 0x1c0f78d05058a 0xfc02081330012 0xd5c04f90188063) (w 0x15a4018800703de 0x1b4c64e403f8082 0x1c018803f001e 0xadc0358fca801f)) (q (w 0x92413281a50096 0xdc09e8425169e 0x1dc400481ef0326 0x1c06f89c30bbe) (w 0xa6c2ed4031801e 0x15a477981ef14fe 0x1d84041835a807f 0x240038ef3007e))) (q (q (w 0x176a01fc0310ad2 0xfc05d807300ce 0x2400381ef0ad2 0xc400380250062) (w 0xd5c0188061004b 0xa4c05d403f800e 0x940088031007e 0x9600381ef001e)) (q (w 0x79c0a28d190759 0x1a401281ef001e 0x7bc0cc81e900d6 0x3b7a018c00f004a) (w 0x97c13082111816 0x16c00b80c304c6 0x9468c88630166 0x2400381ef001e)))) (q (q (q (w 0xfe0248024802f 0x6dc0c385a30279 0xc44318017007e 0x7bc68c8009000e) (w 0x3b5200bc00f004a 0x218c0ea8f311372 0x9468c80171472 0x2400381ef001e)) (q (w 0x1df401f80d68063 0x28e44318031036e 0x34640048007002e 0x5e0f7800f004a) (w 0x4cc05a806503cd 0x1c0f7816504fe 0x5c00780250012 0x5cc10a81588013))) (q (q (w 0x2476d81210fba 0x1c0078025002e 0x65c5ed400783de 0x26b401d40098076) (w 0x3e1e582230002 0x4bc0078fe511a5 0x66450840178446 0x234c00b8a410f32)) (q (w 0xe92007c223001e 0x8e401b87df012a 0x247c4ac84e51652 0x2fac0bc8fb31dc2) (w 0x64007884d000e 0xf200bc56f077e 0xa4426281c702a2 0x317c00f80170f5a)))))))) (q (q (q (q (q (q (w 0x1fc77040178ade 0x139c3ef82392062 0x193448f80a1074a 0xdc24c81c70596) (w 0x213400f80070c9e 0x2c0200cc7ad001e 0x32c1d88025826e 0x7cc48f4031806e)) (q (w 0x241c00080370062 0x3c426803b800e 0x3d9a01ec01912b2 0x69c1bb87df0096) (w 0xe942a98091012a 0x1a2448f84e51792 0xa2401b849f0062 0xf41658001060e))) (q (q (w 0x213400389070102 0x25643d6895d001e 0x71c00b801907b2 0x3ba00bc01f0f5a) (w 0x73c02a82170ada 0x406409b812d19fe 0x7c483800100de 0x396200cc017001e)) (q (w 0x2564007884d0076 0x3e00b80190c96 0x71c0a880b30291 0x7c085851b00ee) (w 0x9ea00bc00f0aa6 0x52428d40198166 0x3400f80050032 0x1d0c5f2400d801e)))) (q (q (q (w 0x193c197895906f6 0x25741cc80070002 0x7c45c800f100e 0x6408e851a8033) (w 0x34065891f002e 0xc608e806e801b 0x2564272899b0032 0x1c4ae83990c9e)) (q (w 0x3c403801f1172 0x5e065891f002e 0x1094409819b1ce9 0x8cc2528005006e) (w 0x34007801f120e 0xf6c15a400d802e 0xa5c01b8655075e 0x3448383070762))) (q (q (w 0x1eb400f81c70002 0x353c580400d8ca6 0x3444144017823a 0x164408f895f1aa6) (w 0x1c59985c50fbe 0x1d244f9864d12b2 0x32c1d8801706fe 0x9d413d8307120e)) (q (w 0x22e400682cb129e 0x4197801f0ca2 0x9ec06583b10156 0x1b1a00bc9070002) (w 0x7a426283e30856 0x1e640ce804300d6 0x353c03b8dcf197e 0xc1c000801f0aa6))))) (q (q (q (q (w 0x6613d89070766 0x2c9c1198db10d8d 0x6840218b4f098a 0x7c0008d4f120e) (w 0x354a01dc27b060e 0x3c644af87170efe 0x1dc4268829048a 0xad41d8819d0326)) (q (w 0x22e400389070076 0x341658807003e 0x9ec0008017123e 0xcea00bc00f0032) (w 0x66119805108ae 0x48c1cc82dd0441 0x171400e802e8077 0x1dfc0a7837d0b92))) (q (q (w 0x1c6c38b870d0df6 0x406200ec55d0732 0x2ee4739402f8796 0x104433585ad17fe) (w 0x5fc00e81c1005e 0x24ec43a803b02ee 0x257400682cb000e 0x21340918829002e)) (q (w 0x3c403801f1172 0x1bfc0768002803b 0x1d2402c809d0e1e 0xcbc123837b137a) (w 0x48c00e88d30c52 0xb2c0038875109a 0x7c45c8399001a 0x201c00b895d0aba)))) (q (q (q (w 0x4062001c829001e 0xc10e82e31992 0x20a40078017120e 0x54c2d680ce8007) (w 0x1302001c8290006 0xdc3d684eb033a 0x48c426806f058a 0x201c00f88b9023a)) (q (w 0xac43d3400d801e 0x43c0868483095a 0x17146a98aad0d6a 0x1ebc0a6814f0b92) (w 0x1d2450c870f13e6 0x4288832f06f6 0x3400ec55d0732 0x201c00b895d0006))) (q (q (w 0x24ec00f88b9001e 0x186c10b4003800e 0x145a006c2db0a0a 0x934175400f882a) (w 0x16442144017849e 0x137c2cb85c6805f 0xf6166828a8077 0xfe01d839b0df2)) (q (w 0x1067bd81ed0ea9 0xdc1d290271cb1 0x235427288c903b2 0x12646488cb0c96) (w 0x1254094825b08a5 0x16440d8404b89da 0x20ac6a887232006 0x139443c893f01fe)))))) (q (q (q (q (w 0x1560ec80a1074a 0x16b424a81290025 0x1547744013806e 0x89401b887b0026) (w 0x406432982cb03b2 0x273a02ac64b0092 0xacc1818f6d022e 0x24bc72c81d9046e)) (q (w 0x1243258055125a 0x4c0774049800e 0x1562a980ab2082 0x1bc3c0811d03d9) (w 0x13d402a805b97ca 0x232446a80c1114e 0x156325804903b2 0x47411083cf0081))) (q (q (w 0xe5c000806f065e 0x12480480550056 0x10600390232032 0x102024c2250979) (w 0xe32020d0490ca2 0x105c09f804f160e 0x1b9c2b4872316a2 0x2ecc2ea8013159a)) (q (w 0x4f45ab887b0252 0x168402480370a5e 0xcea009c1d90082 0x1562ce859f0162) (w 0x37402789cb0719 0x114c3918e89067e 0x13b409e81290096 0x12401b887b00aa)))) (w 0x19440ec80410026 0x12e2a980968027 0x406400981070081 0x27)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,178),(1,12952879201),(3,33),(4,869296994677686431),(6,1139547610426310850),(7,16711958741),(9,1117019714067316767),(11,166029410197518),(12,1121523314902794434),(13,15100739608),(14,299611716231468458128246513686),(15,1581239),(16,100957333674368742474727496),(17,123707944271896),(18,115462613704839),(20,16107659376),(21,1490998),(22,102816619290759),(23,1020139061393774920798109630496),(24,1892375),(25,76171477094579491499491462),(26,76170591731945243435171996),(27,211),(28,873803891430588449),(29,12987070831176561827872),(30,8276094665860160089348510792810521),(31,3925101312742167678799194081404364583195639833),(33,1400971),(34,12550660142),(35,116562327077014),(36,136352529596574),(37,8302025741648572588121),(38,123708078555289),(40,9187518995683692052674),(41,123708078547101),(42,127008694313154),(43,8302025731752901173407),(45,571962453883314510778910302240),(46,16913465464),(47,15101091960),(49,12483526684),(54,871584749322576817869876887582),(55,1892502),(58,139100771729565),(59,1769607),(60,792727004046802990),(61,195611150781995882031524077590),(62,123708078530705),(64,15168135315),(66,9150454358654194024600),(67,6826119562222281891975),(68,1896134748255715384),(69,139104932995265),(76,12483428368),(77,15100747911),(82,9335174021863827734696),(85,1106009),(86,1695927),(87,74960558977053760920043654),(91,9150449851754554531870),(94,138548264124550),(98,15101018294),(99,98968060395688),(101,1695883),(105,139104395567159),(113,12987503185538090393632),(115,139104932872402),(117,67705601940171652054917151),(120,9150593988386597568662),(121,34456525915544701768908806),(122,16174768309),(124,126457663119507),(132,9150666050926625734753),(133,1859759),(138,15168184506),(140,41210936217157393979016444960349552672),(148,14765670539),(149,1035928528602734689),(157,126456119419027),(158,1802394),(160,1851570),(165,113262248255635),(168,15168094355),(170,116561924391106),(174,279794095989347741577211330592),(180,86744597003439445391958033),(184,1135043460975984850),(186,616555801939017619895204610184),(188,15503917263),(189,36574175471427282517827601),(192,3813556026193075980536481566605326),(207,1085491218274836633),(213,1049465171511754958),(215,554652149332885408491537424398),(217,123709152288921),(223,9335092926828998901894),(225,127005808124054),(229,121508719665298),(231,120958762795154),(240,1013393482733314071),(241,63472774930821286742712334),(246,231450956193814),(249,63472774930821287749353503),(253,15436562614),(254,14094377141),(261,119310703411353),(263,16711360659),(267,139103053611202),(272,16926990841650492131721238),(278,1085491219483205826),(281,136903761952962),(285,41210936217151951820151936521968410656),(287,16107626608),(288,139103322128538),(290,139104932798658),(296,1695790),(300,873796743799586950),(301,124804368777350),(302,121510599205058),(310,1121515617918664857),(315,15168323762),(316,138550948839478),(317,2039994),(320,1139526168003281090),(324,58640023505268317957251218),(326,279803768576604373966018437152),(328,16711360647),(335,9334921798841399623852),(336,8892344074404938547394),(339,121510599155912),(342,16912924726),(346,13825687690),(348,16980385987),(351,102266125508746),(353,1769969634775760968),(354,1261718),(355,1523813),(357,1425454),(360,9335151504415446753448),(364,113262248444051),(366,51),(372,1261591),(375,11843354666614263267366),(379,123709622444235),(387,1532085),(389,7158183480145334190214),(394,9187514500330804592840),(400,1085466478256726161),(403,864775251229229120),(406,87971601719435),(410,12282405043),(412,12550840499),(413,127008090259660),(414,12550856883),(419,76473561092630749182853276),(421,62870562857093628412641416),(423,123709890822338),(424,1116998272919207993),(425,29319845686869884500394006),(428,120959836577951),(438,1135043460707532935),(439,12550856782),(440,1085484072456175761),(442,136904634441934),(443,1035946675645587662),(449,5131994386817142767799981299720206),(467,76473708774696118665044120),(472,873801144060690566),(473,13020651667),(476,34155733468823776722993184),(481,16913121358),(486,23878683279857277890461727),(492,1117024664419123305),(494,62266800991123899653939215),(496,927848736225615887),(500,9150296712870456139806),(502,123617277192009961460531234),(503,16443531443),(505,16980582645),(514,16980549845),(522,1745107),(526,16443400371),(527,8302025743848804311234),(528,16712114389),(530,1654938),(534,1139534414810308802),(549,139103389049013),(551,9187491972986416152736),(556,139104932954332),(557,123709890896066),(558,16711950541),(561,16980394197),(563,15168413909),(567,1769670),(586,14765236371),(588,1851573),(590,279807093454649707523289243680),(591,1999074),(597,139104932954300),(599,824246703410520199),(610,1908890),(614,139104932823228),(615,139103389016245),(617,15101141152),(624,10671538315),(630,14765695182),(631,1802442),(635,7158178969397471821958),(641,23879015370789649801011222),(646,102816619380886),(648,115),(649,139100771664029),(650,109413957820551),(653,1769622),(654,1171591),(656,1117015867454496920),(663,14765662414),(754,126456320942227),(759,1080987069696835665),(804,15906611389),(821,139102315061402),(822,1139516821147631786),(852,1135043461982617780),(866,1121530463204868153),(893,3449143),(894,139101778436253),(895,3514655),(898,1139516821147680944),(907,3383583),(912,3547423),(913,8117513250619136376978),(923,3481903),(933,3547447),(950,1080944184179867760),(952,1008911880251703329),(962,279807093454708262015361998880),(963,13577312604388730609711),(970,11806425149669892284448),(975,75264635367604907933286594),(982,1884387),(986,19647110820264355939139598),(989,136355885326525),(991,7969939295831846011032),(992,3383631),(1040,299616552525263421529146122272),(1050,846779546229653676),(1073,864771402066083904),(1213,107212048482320),(1216,9150621011627119288416),(1221,3449209),(1224,9150593986187708997784),(1232,13872496542763753201752),(1235,1697887849535651862),(1264,2398324455051618361358),(1273,3514721),(1288,106113543651481),(1291,1802435),(1292,3383607),(1293,36574286156372784414244886),(1298,195611453197918226425913270294),(1300,2547999),(1307,9150593972441799458873),(1323,1597590),(1328,9150512907648506642489),(1339,1103501219409182857),(1348,3481969),(1350,11806208971939372072977),(1365,120960373448863),(1366,13872496542762075086873),(1370,16912613392),(1377,19647258430258388293386262),(1399,14094229639),(1402,14094508182),(1408,115462613680263),(1411,1116998273120706712),(1414,4888645092303967519637040748986520),(1433,12987016787981636993041),(1437,1085491220019650705),(1440,139104597319868),(1442,36572404367797585294180384),(1443,19647110851799450076315670),(1447,14094540954),(1448,6973675491067398676618),(1452,16926990841650492131688462),(1468,29319698112917294823981078),(1488,326709291443578763060133405436107263696928),(1491,111225344855148633803726895),(1492,1585386372356341792),(1493,136904298954960),(1508,36574286156395326617550880),(1513,115462278439051),(1522,12987016787981637378080),(1523,279794095952431733781381193750),(1547,34155991687204313848217632),(1551,16912678936),(1552,14094033031),(1554,113810125045895),(1563,118760544854169),(1565,130305953980587),(1566,824246703410585742),(1569,127007687123079),(1572,1139516821147566234),(1575,14094483479),(1576,100616052662419),(1580,1139547611030061237),(1606,6715326495144419672203),(1613,76473708738656327737770163),(1618,1139531665762771132),(1631,115462278439071),(1636,873804443132616861),(1665,1121496924475826326),(1667,1035943376841785487),(1668,1035943376841785478),(1681,8855274904080005603375),(1684,1085473625619234989),(1693,58639691477383589835980938),(1694,8486511180284925698087),(1699,927828394320977935),(1701,1121502422637977753),(1703,116010692018355),(1710,9150620988537844391975),(1719,8486448143090188738710),(1722,7748465777505060724878),(1736,833262149740863630),(1751,100617260753031),(1754,103366643761311),(1758,1974499),(1767,7969939295830436675730),(1771,16926990787607296603275286),(1772,12483543070),(1809,136903292166328),(1820,120960373604556),(1824,837756402579759239),(1832,1523837),(1836,1892398),(1847,13087727775),(1867,124806650757288),(1875,13872496542763753201720),(1890,9150593983438795243670),(1894,16912728094),(1907,8486430115490425069607),(1908,13825949774),(1910,1974318),(1913,1769667),(1926,11806425149670160719904),(1932,86441110935733452277014553),(1955,13577312602188029632529),(1970,131956832059439),(1981,11806461178467179749408),(1982,9150404801458388541468),(1994,10551893420373096783894),(2003,279803768724178326555694850080),(2016,16913268832),(2024,106691651544554202632413198),(2029,16913399920),(2035,1121530463137374361),(2038,138551350878272),(2052,16644522104),(2053,12483493912),(2054,1139544862251032757),(2060,2064570),(2063,138549069176862),(2065,15033909344),(2070,106114214731921),(2072,869297544030847121),(2080,9150422813660022513722),(2084,12886425664),(2106,16107651184),(2109,15436562534)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2577735 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x154020c2f709dd 0xdc120404f82f2 0x1962d6813c80c3 0x19ac4114067905e) (w 0x4aa034c0370482 0x232c0fd8073828e 0x5dc01b82c50482 0x1fe00988d911b6)) (q (w 0x20e0bb80730589 0x19e0be817700cd 0x5dc033808300d1 0x1fc009901902fa) (w 0x1a61748ac280cf 0x1a2041cf7d102e 0x1944b58279072e 0xf441e780670106))) (q (q (w 0x1960bb807f02fa 0x19e13b812904b1 0x1cc03385a11195 0x1a63d68037028e) (w 0x85c03fc4610705 0x2840348af50aa2 0x764024864f0596 0x1c8a041c03711b2)) (q (w 0x232c046c5a100fa 0x2a247a387cf03c6 0x25e0ec81dd0e3a 0x126c03e83b91195) (w 0x154c1408e4108c2 0x146c57a8d090aa2 0x2543e78069058a 0x20c46a8615012e)))) (q (q (q (w 0x764024803701f2 0x2b446488d111b2 0x15442c8807e80d3 0x2ac03985c515ea) (w 0x1c8a039c0370256 0x1cc81185a11676 0x3ba41e683010fbe 0x77438b877f2012)) (q (w 0x193c16586d303b2 0x1f605680f9006e 0x2b403e80a11dd1 0x194034864f0596) (w 0x1684025407d8026 0x1cc34490231342 0x41ec3d6849f08c6 0x3d1c3ef80ad1dd2))) (q (q (w 0x1c5c4c58a890efe 0x3ba40ee871b0e3a 0x13945e4404b815a 0x408a039c1090156) (w 0x127c3448073011a 0x40243d68049006e 0x2b4774823f0bca 0xf6402580950fbe)) (q (w 0x1f4804823f1dd2 0x19400980690da6 0x40640ec8049015a 0x4124728801303f6) (w 0x12613d8013800e 0xcea025c2450019 0x19622a84570ad6 0x16442a9807700cd))))) (q (q (q (q (w 0x1a601b835316f2 0xdc1f982450f3d 0x9140d586be80e7 0x31203ec03707e6) (w 0x117400c407f803e 0xc8114019806e 0x192c46a40838da6 0x20c465803703c6)) (q (w 0x1fc32982cb0142 0x23600386511dd2 0xaa001c0031259 0xd340794095803e) (w 0x9d404e837f06fa 0x82c237405980b2 0x77a04bc15508ca 0x1c843a581db00b2))) (q (q (w 0x7c04681fa80b3 0x24000408d9bb2 0x41045994009811a 0x234204ec8d50f9e) (w 0x1fd43e788d902f6 0x23411382230106 0x3f4204fd0750012 0x3ba404e8d2307ba)) (q (w 0x89c32885ef0da6 0x194c165808d0446 0x2604f80030012 0x22046c60908dd) (w 0x452004d02304f6 0x26004864b0f5a 0xb2a04ec0b90595 0x42c165409f8576)))) (q (q (q (w 0x29e14482ca8147 0xb2a043c0870595 0x36bc16540a99b22 0x2ce69d82ca8163) (w 0x20d205ac2e109ed 0xb8416c40b985c2 0x2fe170834a8177 0xb2a060c2e1053d)) (q (w 0x1c00440c38616 0x2404188a68013 0x2f92004c07f003e 0x1ad43db89f3000e) (w 0x24024407f8c2a 0x27cc07184588093 0x3c3424e87590c6a 0x164431a87848107))) (q (q (w 0x20c1f384cd0956 0x3261b981fa8107 0x210a066c56f02f1 0x20f4422884f0106) (w 0x240098dd8819f 0x16b424a81ce8027 0x7480540d186e6 0x4c037811d0266)) (q (w 0x3240688063058e 0x31400390092046 0x18e80c827b06e6 0x2b605680c58056) (w 0x3263d6803701cd 0x3762068c03703c5 0xafc05440498092 0x21c054cb070792)))))) (q (q (q (q (q (w 0x27405880b3066a 0x2409d8109000a 0x31413d8e591cde 0xe4c6b740878092) (w 0x2384055803700fe 0x23c400488e9015a 0x1fe08481450012 0x154c1c9828d0475)) (q (w 0x146c28e8d6f1aea 0x1fc0848145006e 0x2b40438049018a 0x514037407f84f6) (w 0x1fc02480c5010f 0x2a203fd02320ea 0x35bc68384e103fa 0xac01b81450366))) (q (q (w 0x1fc05680630012 0x2eaa03fc27b0092 0x2762b3803706ee 0x314419684af015d) (w 0x2b47b240a98452 0x21c009407f80fe 0x1c13d807f018a 0xee01d803c8027)) (q (w 0x35d407885211c71 0x146c01b8d6f1a0e 0x2b402480c5028a 0xa843448088807b) (w 0x2a3427683470eaa 0x40241d085a1099e 0x26480590192092 0x2a40cf8eed1b7a)))) (q (q (q (w 0x314056800900a6 0x21c009803d0092 0x9ec0038049018a 0x22b473780488013) (w 0xf2c004c00900c6 0xa601480088027 0x16b43358c3b1935 0x64c20386fd00ea)) (q (w 0xce4004403d8012 0x14e1fb80088093 0x22031c4010011 0x68400440758762) (w 0x21e0c9800880ff 0x22044c19d0011 0xf6c00440998332 0x2ae1eb80088153))) (q (q (w 0x22056c1950011 0xf8c00440b187be 0x31619e80088167 0x2204fc09f0011) (w 0x100c00440d587fa 0x3665e9800881af 0x2206dcc490011 0x1c1400440dd9b6a)) (q (w 0x386289800881bf 0x22071cd4b0011 0x19b400440e78896 0x3b6694800881d3) (w 0x22077d0310011 0x332400440f1874e 0x2d605a800881e7 0x2207bcaab0011))))) (q (q (q (q (w 0xd6400440f98296 0x2e605c800881f7 0x2205dc0bb0011 0x32fc00440f581ea) (w 0x3fe1b7800881fb 0x22080c50d0011 0xb4004405780ae 0x40e28a8008805b)) (q (w 0x22082c3070011 0x204004410785a2 0x4261d980088103 0x22060c0c10011) (w 0x30c004410b8302 0x11602280088187 0x162004c6fd0011 0x2a415a40138026))) (q (q (w 0x1eb404f82510282 0x12641b6803280b3 0x37a019c03702a2 0x3a9c1c98a61014e) (w 0x1e204fc91d124a 0x1fc03a851d15de 0x1e601b80db014e 0x1dfc3d78be5013d)) (q (w 0x85c6528280813f 0xdea023caf5008e 0x11c08e813706a2 0x1dc2a9809f1432) (w 0xcbc15a80750156 0x1f423180370056 0x1e43d6849f0d12 0x4a436e80c2813f)))) (q (q (q (w 0x882053c00500fe 0x211451b8047023a 0xad404f81770156 0x118c03e8079014e) (w 0xa40158037093e 0x42412880590f5a 0x1e6000832f020a 0xcc35484670251)) (q (w 0xce24c849f006e 0x11bc063848b02e9 0x8cc0aa80d7038a 0x140a481cb006a) (w 0xad4162813d169e 0x1a2002c0370166 0xf0c766812309ca 0x1d41488c1f1f82))) (q (q (w 0x3c002817700fe 0x5440a084990066 0x1643d680290056 0x16003807904a2) (w 0x1402cc0c50001 0x1622002c0451dda 0x5c2034c59d082a 0x1403480370482)) (q (w 0x13bc25b8e3880f3 0x2d442d086e7013f 0x21c01b81410066 0x107404f40a780fe) (w 0x21c5a88b410dce 0x29a04fc5a100fe 0x1403c82510f5a 0xdc711831480f3))))))) (q (q (q (q (q (q (w 0x1de2b38076814f 0x116c22781570f7d 0xdc1628141014e 0x2a604e856708ba) (w 0x1403c80a304a2 0x9dc03b80748167 0x28c128809d0b02 0x2cc03f800500f2)) (q (w 0x1672c8059008a 0x3dea022c11d16b1 0xd8c806407785de 0x38203cc26b0182) (w 0x18c62c403d807a 0xfc1f6842280c7 0xee01d82fd05fe 0x179c2f48787127d))) (q (q (w 0x28e7b28004807f 0x2ce42283e90519 0x3063fe8395115d 0x1c6c18181ed1175) (w 0x140508f950f6a 0x24dc01d89568187 0x289469e8275100a 0x1dfc3a880a10f6a)) (q (w 0x230206bcf950e2e 0x22cc45887f30076 0x1d443bf801701ae 0x3e5438e87170e6e) (w 0xd4200bc0a10f6a 0x353c1bd8dcf048a 0x40828109065e 0x1c6c37d81230077)))) (q (q (q (w 0x2384454883d1e32 0x3fb43b880050fee 0x20c0d740d791d6 0x28403980290606) (w 0xc40614083800a 0xcbc022802a8187 0x30a022c00100de 0x30e04183510c96)) (q (w 0x248206fc2dd17cd 0x22bc09180df0c96 0x30e00280c30ffa 0x30a052c1070149) (w 0x112061c0d70ee2 0x2841568c1f072a 0x3232070c3c3000a 0x3e616282b501f2))) (q (q (w 0x30c06b877101c1 0x3e54514803a8187 0xdc762403b800a 0x1eb4231803b023a) (w 0x1dc406b80830186 0x5dc07c40838056 0x30409180e19bae 0x20c3fe88af1dce)) (q (w 0x30c06b8771000a 0x5c1ca8c1e8107 0x5c0918c1e802f 0x20c1e182ad000a) (w 0x5e06180d70ee2 0x192c06780b30051 0xe544218771000a 0x5c3f580d71072))))) (q (q (q (q (w 0xfa4017806c8107 0x286403989f310a6 0x37c1be884f0e92 0x1fac4228ecd072a) (w 0x1f4762402f800a 0x39c23180011a9e 0xbc08e806d8f5a 0x3b34041884b04ea)) (q (w 0x35c41c8771000a 0x78401d4017802e 0x5c45488e1005f 0xbe017802a8077) (w 0xa43258ee701c1 0x22bc06081e101be 0x5c0118005005e 0x3fb4475402f8076))) (q (q (w 0x28416e89e08077 0x1401d82ad0786 0x1c01780170046 0x404f80f8805f) (w 0x5c0178ecd0077 0x12c7b2401780b2 0xbe47580051fda 0x23ac01780731fd9)) (q (w 0xa402d8118805f 0x23c42ae800711c2 0x206a02dc7f711c6 0x1b401e811d003a) (w 0x23ac02d8fed0c96 0x1c017835111e2 0x238c45487f711ca 0x16e00c8f64805f)))) (q (q (q (w 0x3fb4030c08900c1 0xbe017801711d6 0x5c0a280890201 0x3e9a017c02f00db) (w 0x164415384210d8a 0x4f42628b4f02aa 0x22401b842500ca 0x3f040148007000a)) (q (w 0xf0c00b802f0096 0x7140f440838096 0x1c4035803501ba 0x109409e82b5169e) (w 0x3d9201ac089006e 0x3ea035c0050106 0xb0c3b580210936 0x1644258852508fe))) (q (q (w 0x3e9c5d38be5182e 0x1d443e0830309ca 0x2a2401f875913e6 0x8600387950eae) (w 0x22c401fc03101bd 0x1c600280070ffe 0x843fe803f115d 0xbc00b85f500e2)) (q (w 0x1c0358351000a 0x860028f650052 0x192c03983750069 0xad201fc021002e) (w 0x1ae04480dd0086 0x3da010c64b0041 0x353c24f806b0f76 0x1eb4038c001020a)))))) (q (q (q (q (q (w 0xfc00b802100e7 0x8402d80048043 0x13143248b0c807f 0x22404e80a700d6) (w 0xfc11680f50c96 0x8400b808900d2 0x15602a813c807f 0xa4162811d01bd)) (q (w 0x8401780230056 0x5c0448005000e 0x1eb403080328047 0x5c01f80230c96) (w 0x194400bc06d0042 0x1ad2011c0c90043 0x4c30a855d0f72 0x238c47488f10246))) (q (q (w 0x1441e87f71152 0x5c26480ff06a2 0x4741bd402f8a22 0xac01b8a191d8a) (w 0x1e540008751065e 0x3fc1a88005005e 0x1efa017c0170992 0x401b85a10082)) (q (w 0x1eb42318023005e 0x132407f80290042 0x1d40004023802e 0x5c3268022805f) (w 0x97427740238072 0x11c428e84a109b6 0x5046e780750466 0x132407f80370102)))) (q (q (q (w 0x5c01cc7ad0196 0x1eb4019403f8042 0xfc01080230083 0x8600b84c901fe) (w 0x2240658c250169 0x5c0108023800a 0x18441f780e8802f 0x52428e8aef017e)) (q (w 0x26442a28a770926 0x90c76285210afe 0xf401b807f1b9e 0x21400f80f90176) (w 0x3c4202800500f2 0x5c32580d50096 0x23c28e80e48043 0x1d41b8852114ee))) (q (q (w 0x90c6e780d30642 0xac24f814100fe 0x7c07c803d006e 0x22c04284630102) (w 0x1eb400b80f501aa 0x8600280211eca 0x8400b801f0075 0xa40688fc08043)) (q (w 0x14050864b0042 0xf0a00cc0190077 0x3b3200cc0190042 0x31a00cc0190042) (w 0x1aec0768433064a 0x50424f8dcf0156 0x3d400f80f9006e 0x643d68f650102))))) (q (q (q (q (w 0xf0a00cc017000a 0x11201dc0210076 0x28400d805d0732 0xf0c00b801f000a) (w 0xac00c80210076 0x847668017003e 0x5c00f80408037 0x6400d80210077)) (q (w 0x36a00dc6510033 0x1bfc05f81db02ee 0xdfc04987490fca 0x144aa8d5d0216) (w 0x2ab2010c01f01aa 0x1ee201ec399134e 0xf440289a10026 0x308419780050042))) (q (q (w 0xdc0238027023a 0x5c3d6846301aa 0x4e000851100ea 0x863f5803d10a5) (w 0x84009842d1321 0x11c6e7811d0aa6 0x40658037065e 0x204231802901aa)) (q (w 0x3c4344801f0f5a 0x64326801b0192 0x5c00f802b002e 0x6400d80388027) (w 0x4c00d803a8033 0x2d3c02840138032 0x4c0448065006e 0x8c03e80348033)))) (q (q (q (w 0x4c00c87ad001e 0x252c00e88308033 0x35460f8fc100ba 0x8c037806b023a) (w 0x1b2c00c801301e6 0x1c43d680170006 0x4c00f80190046 0x134c1a74019802e)) (q (w 0x4c00c822b00ae 0x25400b4013802e 0x14c05c40138026 0x1c00940178092) (w 0x661cb8d5c8027 0x9b47f385a90149 0x4c031800d07e6 0x6e0f98004801b))) (q (q (w 0x33401b80290786 0x347e0800d0026 0x12d42de400d8c96 0x50403a806701b2) (w 0x4c1488037041e 0x3243d6801d801e 0x140c1e14021801a 0x2d3c230849b012e)) (q (w 0x15bc01b846f084a 0x1eb400780050026 0x324010808705d2 0x334067400d801a) (w 0x407c0068013000a 0x86325800d109a 0x3401080c91d99 0x6c06588e0801b)))))))) (q (q (q (q (q (q (w 0x4c0378037064e 0x2982010c8e311da 0x6c5a380750196 0xdc181811d026e) (w 0x4c002802900de 0x2d1a013c001065e 0x24bc51b83030062 0x14000832f004e)) (q (w 0x86015800d0042 0x82013c303168d 0x2ac02340218c96 0x1ec018c11d05d2) (w 0xd61978037000a 0x32c1938b0110c5 0x23a413a803511c2 0xd601b8013000a))) (q (q (w 0x6c5308ee702b9 0x645ac401b800a 0x19d200cc0a100f6 0xdc409e80398db6) (w 0x351c0bb82fb0c26 0x2d641108b471436 0x645308ee7124a 0x127c3448463000a)) (q (w 0xc43d68141065e 0x1eb40a08463006e 0x24cc51b88208033 0x64014801b1302) (w 0xcbc24f8689006e 0x118c0408141006a 0x84002800d0f5a 0x32c01280748033)))) (q (q (q (w 0x4c01b81410032 0xcc01580210f5a 0x6600680210f5a 0x1bc427811d004d) (w 0xcbc41c80050c96 0x19c30980388037 0x1a2408e81371436 0x4c01b849f008e)) (q (w 0x1f1c231837108c6 0xbec18083e7109e 0x9d45a2807702ba 0xcbc00d87ad1096) (w 0x20e400280010212 0x3b3442980b7107a 0x1c02c800d0032 0x13c29785d48003))) (q (q (w 0x42d080130ad2 0x107c1bb85d4801b 0x118c0098569006e 0x400687ad0b42) (w 0x26c03f80bc801b 0x4084801300aa 0x1fc0544019801a 0x11741488097017a)) (q (w 0x1eb400781090026 0xcc00680190002 0x16400680190f5a 0x4c09981c28003) (w 0x8c051800d8002 0x15bc28d400f8002 0x1cc00080130266 0x3c3268001001a))))) (q (q (q (q (w 0x6fc03a80b0801b 0x30f40b38c36801f 0x2b4057802d0206 0x4041c58d030132) (w 0x400680c50262 0x10c06d40018026 0x3a006c00100fe 0x2ec01b800d1886)) (q (w 0x406a8013000a 0x11c09b8074801f 0x4c01b800d0282 0x1eb4000846301aa) (w 0x32007c00f001b 0x72006c00f0ca2 0x4c071856f011a 0x3a5a007c00d0002))) (q (q (w 0x1481680ef002e 0xcc00980010472 0x4006801f001e 0xba40b48f94802f) (w 0x3b341e18fdb156a 0x310c12d807f000a 0x4c00380370066 0x2ec001800d003e)) (q (w 0x192c00b85ef000a 0x72001c00f0002 0x1eb4006801301c6 0x1eb401980010006) (w 0x400f800d0006 0x40448a108007 0xba001c0030026 0x32c0098037004a)))) (q (q (q (w 0x8f402640038006 0x600080130006 0x110c00040038016 0x2e0088000800b) (w 0x2006c0150001 0xae405e400f888a 0x3ac62783528023 0x285c00481770b22)) (q (w 0xdc47d80bd0b1e 0x340018001000a 0x23ec272800f0016 0x4420876d11ee) (w 0x2600680030016 0xc00580110001 0xdc07e8009001a 0x2ea42374009801e))) (q (q (w 0x16440ee87170efe 0x23ec2c78a1702ee 0x3c0008005000e 0x460008841006e) (w 0xae400883e11dd9 0xc0008009017a 0x163c044800b001a 0x1934004c037001e)) (q (w 0x52400f8ba08027 0x3bcc52b85530ad2 0x1c008805f0ca2 0xc005800d0026) (w 0x1092005c0090002 0x154c08e8b7902ee 0x3c0038ef314ae 0x137427e88fb0002)))))) (q (w 0x24404984db12f6 0x2400088410016 0x3f400780050006 0x22000c037001e) (w 0x104a2 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1.H3 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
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
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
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
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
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
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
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
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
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
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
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
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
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
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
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
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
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
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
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
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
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
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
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
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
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
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1990 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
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
  have Z2170 := (m.sepC 42 (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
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
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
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
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2709 := (m.upC 52 0 [53, 60, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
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
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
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
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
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
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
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
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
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
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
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
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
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
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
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
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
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
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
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
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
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
  intro h55 h61 h95 h107 h109 h117 h123 h128
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u43 := (R u107 Z2170 107)
  have u45 := (R u109 Z2276 109)
  have u125 := (R u61 Z3124 61)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u59 := (R u63 (R u61 Z3237 61) 63)
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u31 := (R u63 (R u61 Z3240 61) 63)
  have u2 := Z3893
  have u66 := Z3894
  have u111 := (R u127 (R u109 (R u107 Z2420 107) 109) 127)
  have u119 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u123 123) u125 125) 127) u128 128)
  have good : Claims4 f s2577735 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3932,(R u1 Z9 1),(R u1 Z9 1)⟩,Z786,Z1533,Z2623⟩,⟨⟨Z283,Z4013,Z283,Z283⟩,Z949,(R u34 Z1814 34),(R (R Z2959 u123 123) u125 125)⟩,⟨⟨(R u65 Z447 65),Z4091,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1190,Z2052,Z3339⟩,⟨(R Z643 u45 45),Z1369,(R u109 Z2309 109),Z3760⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3949,(R u1 Z101 1),(R u1 Z101 1)⟩,Z808,(R (R Z1628 u31 31) u64 64),Z2691⟩,⟨⟨Z320,Z4031,Z320,Z320⟩,(R u82 Z1000 82),(R u109 Z1880 109),Z3012⟩,⟨⟨Z517,Z4110,Z517,Z517⟩,Z1224,(R u107 Z2106 107),Z3467⟩,⟨(R u109 Z664 109),Z1413,(R u109 Z2358 109),Z3830⟩⟩,⟨⟨⟨Z173,Z3968,Z173,Z173⟩,Z824,(R u34 (R u1 Z1669 1) 34),Z2799⟩,⟨⟨Z348,Z4049,Z348,Z348⟩,(R Z1075 u117 117),(R u98 Z1948 98),(R (R Z3119 u123 123) u128 128)⟩,⟨⟨Z555,Z4146,Z555,Z555⟩,Z1280,(R u98 Z2163 98),Z3566⟩,⟨Z707,Z1440,(R (R Z2456 u47 47) u64 64),Z3881⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3986,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u82 Z902 82),Z1746,(R (R Z2884 u55 55) u64 64)⟩,⟨⟨Z400,Z4067,Z400,Z400⟩,Z1129,Z2014,(R (R Z3224 u125 125) u128 128)⟩,⟨⟨Z604,Z4162,Z604,Z604⟩,(R u82 Z1322 82),(R u107 Z2252 107),Z3633⟩,⟨Z755,(R (R Z1496 u95 95) u125 125),(R Z2537 u117 117),Z3914⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3936,(R u65 Z26 65),(R u65 Z26 65)⟩,Z790,Z1538,(R u119 Z2632 119)⟩,⟨⟨Z293,Z4017,Z293,Z293⟩,Z961,(R u98 Z1828 98),Z2965⟩,⟨⟨Z455,Z4095,Z455,Z455⟩,Z1200,Z2056,Z3399⟩,⟨(R u109 Z648 109),(R (R Z1389 u95 95) u123 123),(R (R (R u109 Z2325 109) u111 111) u125 125),Z3764⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z3956 u117 117),(R u65 Z118 65),(R u65 Z118 65)⟩,Z812,Z1643,Z2697⟩,⟨⟨Z331,Z4035,Z331,Z331⟩,(R u82 Z1010 82),(R Z1901 u117 117),Z3017⟩,⟨⟨Z539,Z4134,Z539,Z539⟩,Z1228,(R u34 Z2132 34),Z3493⟩,⟨Z677,Z1425,(R u109 Z2363 109),Z3848⟩⟩,⟨⟨⟨Z184,Z3974,Z184,Z184⟩,Z829,(R u98 (R u65 Z1695 65) 98),(R Z2804 u117 117)⟩,⟨⟨Z377,Z4053,Z377,Z377⟩,(R u18 Z1088 18),Z1958,(R u63 (R u61 Z3125 61) 63)⟩,⟨⟨Z559,Z4150,Z559,Z559⟩,Z1287,(R (R (R u107 Z2217 107) u111 111) u123 123),Z3578⟩,⟨Z715,Z1446,(R (R Z2460 u47 47) u64 64),Z3899⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3992,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u82 Z909 82),(R u107 Z1780 107),(R u119 Z2891 119)⟩,⟨⟨Z404,Z4073,Z404,Z404⟩,(R (R Z1154 u31 31) u55 55),Z2021,(R Z3228 u125 125)⟩,⟨⟨Z611,Z4166,Z611,Z611⟩,(R u82 Z1329 82),(R u107 Z2256 107),Z3641⟩,⟨(R (R Z774 u95 95) u111 111),Z1503,(R u34 (R u18 Z2560 18) 34),Z3918⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3940,(R u65 Z30 65),(R u65 Z30 65)⟩,Z794,Z1542,(R Z2644 u123 123)⟩,⟨⟨Z300,Z4021,Z300,Z300⟩,Z970,(R u98 Z1838 98),Z2992⟩,⟨⟨(R Z483 u2 2),Z4099,(R Z483 u2 2),(R Z483 u2 2)⟩,Z1213,Z2061,Z3439⟩,⟨(R u109 Z653 109),(R (R Z1393 u95 95) u123 123),Z2329,Z3791⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3960,(R u65 Z128 65),(R u65 Z128 65)⟩,Z816,(R Z1653 u95 95),(R u61 Z2709 61)⟩,⟨⟨Z335,Z4041,Z335,Z335⟩,Z1023,(R u34 Z1922 34),(R (R Z3093 u59 59) u64 64)⟩,⟨⟨Z544,Z4138,Z544,Z544⟩,Z1260,(R u98 Z2148 98),Z3506⟩,⟨Z694,Z1429,Z2368,Z3860⟩⟩,⟨⟨⟨(R Z189 u66 66),Z3978,(R Z189 u66 66),(R Z189 u66 66)⟩,(R u18 (R u1 Z838 1) 18),(R u98 Z1731 98),(R u127 (R u119 Z2849 119) 127)⟩,⟨⟨Z383,Z4059,Z383,Z383⟩,(R u82 Z1108 82),(R (R Z1984 u47 47) u55 55),(R u63 (R u61 Z3137 61) 63)⟩,⟨⟨Z593,Z4154,Z593,Z593⟩,(R u18 Z1302 18),(R (R (R u107 Z2222 107) u111 111) u123 123),Z3614⟩,⟨Z720,(R u61 Z1466 61),Z2476,Z3903⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4004,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u82 (R Z916 u66 66) 82),(R u107 Z1790 107),Z2898⟩,⟨⟨(R u1 Z417 1),Z4077,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u119 Z1162 119),Z2031,Z3321⟩,⟨Z615,Z1337,Z2261,Z3670⟩,⟨Z778,Z1515,(R u98 (R u82 Z2586 82) 98),Z3922⟩⟩⟩,⟨⟨⟨⟨Z88,Z3945,Z88,Z88⟩,Z804,Z1548,Z2678⟩,⟨⟨Z314,Z4027,Z314,Z314⟩,(R u18 Z982 18),Z1850,Z2998⟩,⟨⟨(R Z509 u66 66),Z4105,(R Z509 u66 66),(R Z509 u66 66)⟩,Z1217,(R u107 Z2094 107),Z3462⟩,⟨Z658,Z1404,Z2344,Z3823⟩⟩,⟨⟨⟨Z146,Z3964,Z146,Z146⟩,Z820,(R (R Z1657 u95 95) u128 128),Z2778⟩,⟨⟨Z343,(R Z4045 u117 117),Z343,Z343⟩,Z1057,(R u98 Z1938 98),Z3112⟩,⟨⟨(R u107 Z548 107),Z4142,(R u107 Z548 107),(R u107 Z548 107)⟩,Z1268,(R u98 Z2157 98),Z3542⟩,⟨Z702,Z1436,Z2374,Z3864⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3982,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u82 (R u65 Z864 65) 82),(R u98 Z1737 98),Z2859⟩,⟨⟨Z391,Z4063,Z391,Z391⟩,(R u82 Z1119 82),(R u119 Z2003 119),(R u61 Z3184 61)⟩,⟨⟨Z598,(R Z4158 u117 117),Z598,Z598⟩,(R u18 Z1308 18),Z2240,Z3618⟩,⟨Z724,Z1481,(R (R Z2485 u111 111) u128 128),Z3909⟩⟩,⟨⟨⟨Z275,Z4009,Z275,Z275⟩,Z937,(R u34 Z1810 34),(R u61 Z2919 61)⟩,⟨⟨(R u65 Z440 65),Z4085,(R u65 Z440 65),(R u65 Z440 65)⟩,(R Z1176 u95 95),Z2044,Z3328⟩,⟨Z619,(R (R Z1363 u31 31) u59 59),Z2267,Z3686⟩,⟨Z782,Z1528,(R (R Z2616 u55 55) u59 59),Z3926⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3933,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z787,Z1534,(R u119 Z2626 119)⟩,⟨⟨Z287,Z4014,Z287,Z287⟩,Z951,(R u34 Z1815 34),(R (R Z2960 u123 123) u125 125)⟩,⟨⟨(R u65 Z449 65),Z4092,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1191,Z2053,Z3341⟩,⟨Z645,Z1370,(R u109 Z2311 109),Z3761⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3952,(R u1 Z102 1),(R u1 Z102 1)⟩,Z809,(R (R Z1629 u31 31) u64 64),Z2692⟩,⟨⟨Z328,Z4032,Z328,Z328⟩,(R u82 Z1007 82),Z1882,Z3013⟩,⟨⟨Z518,Z4111,Z518,Z518⟩,Z1225,(R u109 Z2109 109),Z3488⟩,⟨Z665,Z1421,(R u109 Z2359 109),Z3831⟩⟩,⟨⟨⟨Z174,Z3969,Z174,Z174⟩,Z825,(R u98 (R u65 Z1689 65) 98),(R Z2800 u117 117)⟩,⟨⟨Z349,Z4050,Z349,Z349⟩,(R u18 Z1081 18),(R u98 Z1949 98),(R (R Z3120 u123 123) u128 128)⟩,⟨⟨(R u107 Z556 107),Z4147,(R u107 Z556 107),(R u107 Z556 107)⟩,Z1282,(R u107 Z2200 107),Z3572⟩,⟨Z711,Z1441,(R Z2457 u47 47),Z3895⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3988,(R u65 Z226 65),(R u65 Z226 65)⟩,(R u82 Z903 82),(R Z1770 u43 43),(R u119 Z2886 119)⟩,⟨⟨Z401,Z4070,Z401,Z401⟩,Z1135,Z2016,(R (R Z3225 u125 125) u128 128)⟩,⟨⟨Z605,Z4163,Z605,Z605⟩,(R u82 Z1323 82),(R u107 Z2253 107),Z3635⟩,⟨(R Z771 u95 95),(R (R Z1497 u95 95) u125 125),(R Z2539 u117 117),Z3915⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3937,(R u65 Z27 65),(R u65 Z27 65)⟩,Z791,Z1539,(R u119 Z2633 119)⟩,⟨⟨(R Z295 u66 66),Z4018,(R Z295 u66 66),(R Z295 u66 66)⟩,Z963,(R u98 Z1829 98),Z2968⟩,⟨⟨Z460,Z4096,Z460,Z460⟩,Z1202,Z2057,Z3420⟩,⟨Z650,(R (R Z1390 u95 95) u123 123),(R (R (R u109 Z2326 109) u111 111) u125 125),Z3784⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3957,(R u65 Z125 65),(R u65 Z125 65)⟩,Z813,Z1644,Z2699⟩,⟨⟨Z332,Z4036,Z332,Z332⟩,(R u82 Z1011 82),Z1905,Z3071⟩,⟨⟨Z541,Z4135,Z541,Z541⟩,Z1230,(R u34 Z2134 34),Z3495⟩,⟨Z678,Z1426,(R u109 Z2364 109),Z3849⟩⟩,⟨⟨⟨Z185,Z3975,Z185,Z185⟩,Z830,(R u34 Z1723 34),(R u127 (R u119 Z2837 119) 127)⟩,⟨⟨Z378,Z4056,Z378,Z378⟩,(R u18 Z1089 18),(R (R Z1979 u47 47) u55 55),(R u63 (R u61 Z3126 61) 63)⟩,⟨⟨Z565,Z4151,Z565,Z565⟩,Z1288,(R (R u107 Z2218 107) u111 111),Z3579⟩,⟨Z716,Z1447,(R Z2461 u64 64),Z3900⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3994,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u82 Z910 82),(R u107 Z1781 107),(R u119 Z2892 119)⟩,⟨⟨Z405,(R Z4074 u117 117),Z405,Z405⟩,(R (R Z1155 u31 31) u55 55),Z2025,Z3317⟩,⟨⟨Z612,Z4167,Z612,Z612⟩,(R u82 Z1331 82),(R u107 Z2257 107),Z3644⟩,⟨(R (R Z775 u95 95) u111 111),Z1512,(R u34 (R u18 Z2561 18) 34),Z3919⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3942,(R u65 Z31 65),(R u65 Z31 65)⟩,Z795,Z1545,Z2647⟩,⟨⟨Z308,Z4022,Z308,Z308⟩,(R u18 Z971 18),(R u98 Z1839 98),Z2994⟩,⟨⟨Z486,Z4100,Z486,Z486⟩,Z1214,Z2062,Z3445⟩,⟨(R u109 Z654 109),Z1394,Z2341,Z3792⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3961,(R u65 Z129 65),(R u65 Z129 65)⟩,Z817,(R (R Z1654 u95 95) u128 128),(R u61 Z2720 61)⟩,⟨⟨Z340,Z4042,Z340,Z340⟩,Z1038,(R u98 Z1932 98),(R (R Z3094 u59 59) u64 64)⟩,⟨⟨(R u107 Z545 107),Z4139,(R u107 Z545 107),(R u107 Z545 107)⟩,Z1262,(R u98 Z2151 98),Z3536⟩,⟨Z695,Z1430,Z2369,Z3861⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3979,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u18 (R u1 Z840 1) 18),(R u98 Z1732 98),(R u127 (R u119 Z2850 119) 127)⟩,⟨⟨Z385,(R Z4060 u117 117),Z385,Z385⟩,(R u82 Z1109 82),(R u119 Z1990 119),(R u63 (R u61 Z3139 61) 63)⟩,⟨⟨Z594,Z4155,Z594,Z594⟩,(R u18 Z1303 18),Z2223,Z3615⟩,⟨Z721,(R u61 Z1467 61),Z2479,Z3904⟩⟩,⟨⟨⟨Z244,Z4006,Z244,Z244⟩,Z917,(R u107 Z1792 107),Z2901⟩,⟨⟨(R u1 Z423 1),Z4078,(R u1 Z423 1),(R u1 Z423 1)⟩,(R u119 Z1165 119),Z2039,Z3324⟩,⟨Z616,Z1341,Z2262,Z3680⟩,⟨Z779,Z1516,(R u98 (R u82 Z2587 82) 98),Z3923⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3946,(R u1 Z89 1),(R u1 Z89 1)⟩,Z805,Z1551,Z2681⟩,⟨⟨Z315,Z4028,Z315,Z315⟩,(R u82 Z997 82),Z1852,Z3003⟩,⟨⟨(R Z510 u66 66),Z4107,(R Z510 u66 66),(R Z510 u66 66)⟩,Z1218,(R u109 Z2096 109),Z3463⟩,⟨(R u109 Z659 109),Z1406,Z2345,Z3826⟩⟩,⟨⟨⟨Z159,Z3965,Z159,Z159⟩,Z821,Z1659,Z2793⟩,⟨⟨Z344,Z4046,Z344,Z344⟩,Z1063,(R u98 Z1942 98),Z3113⟩,⟨⟨Z550,(R Z4143 u117 117),Z550,Z550⟩,Z1273,(R u98 Z2158 98),Z3543⟩,⟨Z703,Z1437,Z2375,Z3866⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3983,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u82 (R u65 Z866 65) 82),(R u98 Z1739 98),(R (R Z2880 u55 55) u64 64)⟩,⟨⟨Z394,Z4064,Z394,Z394⟩,(R u82 Z1120 82),(R Z2006 u111 111),Z3220⟩,⟨⟨Z599,(R Z4159 u117 117),Z599,Z599⟩,Z1311,Z2241,Z3619⟩,⟨(R (R Z747 u31 31) u47 47),Z1490,(R (R Z2486 u111 111) u128 128),Z3911⟩⟩,⟨⟨⟨Z276,Z4010,Z276,Z276⟩,Z940,(R u34 Z1811 34),Z2946⟩,⟨⟨(R u65 Z441 65),Z4086,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1182,Z2045,Z3333⟩,⟨Z620,(R (R Z1364 u31 31) u59 59),Z2268,Z3688⟩,⟨Z783,Z1529,(R (R Z2619 u55 55) u59 59),Z3927⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3934,(R u65 Z24 65),(R u65 Z24 65)⟩,Z788,Z1535,(R u119 Z2627 119)⟩,⟨⟨Z288,Z4015,Z288,Z288⟩,Z952,(R u98 Z1826 98),(R (R Z2961 u123 123) u125 125)⟩,⟨⟨(R u65 Z450 65),(R Z4093 u117 117),(R u65 Z450 65),(R u65 Z450 65)⟩,Z1192,Z2054,Z3357⟩,⟨Z646,Z1381,(R (R (R u109 Z2323 109) u111 111) u125 125),Z3762⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3954,(R u65 Z115 65),(R u65 Z115 65)⟩,Z810,(R (R Z1630 u31 31) u64 64),Z2693⟩,⟨⟨Z329,Z4033,Z329,Z329⟩,(R u82 Z1008 82),(R u109 Z1887 109),Z3015⟩,⟨⟨Z524,Z4112,Z524,Z524⟩,Z1226,(R u34 Z2128 34),Z3489⟩,⟨Z671,Z1423,(R u109 Z2361 109),Z3832⟩⟩,⟨⟨⟨Z175,Z3972,Z175,Z175⟩,Z826,(R u98 (R u65 Z1692 65) 98),(R Z2801 u117 117)⟩,⟨⟨Z350,Z4051,Z350,Z350⟩,(R u18 Z1082 18),(R u98 Z1950 98),(R Z3121 u123 123)⟩,⟨⟨(R u107 Z557 107),Z4148,(R u107 Z557 107),(R u107 Z557 107)⟩,Z1285,(R u107 Z2205 107),Z3575⟩,⟨Z713,Z1442,(R (R Z2458 u47 47) u64 64),Z3896⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3990,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u82 Z906 82),(R u107 Z1777 107),(R u119 Z2888 119)⟩,⟨⟨Z402,Z4071,Z402,Z402⟩,(R (R Z1151 u31 31) u55 55),Z2019,(R (R Z3226 u125 125) u128 128)⟩,⟨⟨Z607,Z4164,Z607,Z607⟩,(R u82 Z1325 82),(R u107 Z2254 107),Z3637⟩,⟨(R Z772 u111 111),(R (R Z1499 u95 95) u125 125),(R u34 (R u18 Z2551 18) 34),Z3916⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3938,(R u65 Z28 65),(R u65 Z28 65)⟩,Z792,Z1540,Z2636⟩,⟨⟨(R Z296 u66 66),Z4019,(R Z296 u66 66),(R Z296 u66 66)⟩,Z966,(R u98 Z1836 98),Z2969⟩,⟨⟨Z471,Z4097,Z471,Z471⟩,Z1210,Z2058,Z3434⟩,⟨(R u109 Z651 109),(R Z1391 u123 123),(R (R u109 Z2327 109) u125 125),Z3787⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3958,(R u65 Z126 65),(R u65 Z126 65)⟩,Z814,Z1646,(R u61 Z2705 61)⟩,⟨⟨Z333,Z4037,Z333,Z333⟩,(R u82 Z1012 82),(R u34 Z1916 34),Z3091⟩,⟨⟨(R u107 Z542 107),(R Z4136 u117 117),(R u107 Z542 107),(R u107 Z542 107)⟩,Z1231,(R u34 Z2135 34),Z3496⟩,⟨Z690,Z1427,(R u109 Z2365 109),Z3854⟩⟩,⟨⟨⟨Z186,(R Z3976 u117 117),Z186,Z186⟩,(R u18 (R u1 Z833 1) 18),(R u34 (R Z1729 u2 2) 34),(R u127 (R u119 Z2840 119) 127)⟩,⟨⟨Z380,Z4057,Z380,Z380⟩,(R u82 Z1103 82),(R (R Z1982 u47 47) u55 55),(R u63 (R u61 Z3128 61) 63)⟩,⟨⟨Z588,Z4152,Z588,Z588⟩,(R u18 Z1290 18),(R (R (R u107 Z2219 107) u111 111) u123 123),Z3602⟩,⟨Z718,(R u61 Z1456 61),Z2472,Z3901⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4000,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u82 Z912 82),Z1782,(R u119 Z2895 119)⟩,⟨⟨(R u1 Z411 1),Z4075,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1156,Z2026,Z3318⟩,⟨Z613,(R u82 Z1332 82),(R u107 Z2258 107),Z3649⟩,⟨(R (R Z776 u95 95) u111 111),Z1513,(R u98 (R u82 Z2577 82) 98),Z3920⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3943,(R u65 Z32 65),(R u65 Z32 65)⟩,Z796,Z1546,Z2652⟩,⟨⟨Z309,Z4025,Z309,Z309⟩,(R u18 Z972 18),(R u98 Z1840 98),Z2995⟩,⟨⟨Z497,Z4101,Z497,Z497⟩,Z1215,(R u109 (R u107 Z2091 107) 109),Z3452⟩,⟨Z656,Z1400,Z2342,Z3813⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3962,(R u65 Z130 65),(R u65 Z130 65)⟩,Z818,(R (R Z1655 u95 95) u128 128),Z2753⟩,⟨⟨Z341,Z4043,Z341,Z341⟩,Z1051,(R u98 Z1936 98),(R (R Z3096 u59 59) u64 64)⟩,⟨⟨Z546,Z4140,Z546,Z546⟩,Z1265,(R u98 Z2152 98),Z3539⟩,⟨Z700,Z1432,Z2370,Z3862⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3980,(R Z191 u66 66),(R Z191 u66 66)⟩,(R u82 (R u65 Z859 65) 82),(R u98 Z1735 98),(R u127 (R u119 Z2852 119) 127)⟩,⟨⟨Z386,Z4061,Z386,Z386⟩,(R u82 Z1113 82),(R u119 Z1996 119),Z3177⟩,⟨⟨Z595,Z4156,Z595,Z595⟩,(R u18 Z1305 18),Z2235,Z3616⟩,⟨Z722,Z1478,(R (R Z2482 u111 111) u128 128),Z3905⟩⟩,⟨⟨⟨Z255,(R Z4007 u117 117),Z255,Z255⟩,Z935,Z1795,(R Z2911 u128 128)⟩,⟨⟨(R u65 Z434 65),Z4079,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u119 Z1168 119),Z2041,Z3325⟩,⟨Z617,Z1349,Z2265,Z3683⟩,⟨Z780,Z1525,Z2594,Z3924⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z3947,(R u1 Z91 1),(R u1 Z91 1)⟩,Z806,Z1552,Z2682⟩,⟨⟨Z317,(R Z4029 u117 117),Z317,Z317⟩,(R u82 Z998 82),Z1868,Z3004⟩,⟨⟨Z512,Z4108,Z512,Z512⟩,Z1222,(R u109 (R u107 Z2102 107) 109),Z3464⟩,⟨(R u109 Z660 109),Z1407,(R u109 Z2356 109),Z3828⟩⟩,⟨⟨⟨(R Z165 u2 2),Z3966,(R Z165 u2 2),(R Z165 u2 2)⟩,Z822,(R u34 (R u1 Z1663 1) 34),Z2794⟩,⟨⟨Z346,Z4047,Z346,Z346⟩,(R Z1072 u117 117),(R u98 Z1943 98),Z3117⟩,⟨⟨(R u107 Z551 107),(R Z4144 u117 117),(R u107 Z551 107),(R u107 Z551 107)⟩,Z1274,(R u98 Z2160 98),Z3559⟩,⟨Z704,Z1438,Z2381,Z3868⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3984,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u18 (R Z900 u2 2) 18),(R u98 Z1742 98),(R (R Z2881 u55 55) u64 64)⟩,⟨⟨Z395,Z4065,Z395,Z395⟩,(R u82 Z1121 82),Z2011,Z3222⟩,⟨⟨Z600,(R Z4160 u117 117),Z600,Z600⟩,(R u82 Z1316 82),Z2242,Z3620⟩,⟨(R (R Z748 u31 31) u47 47),(R Z1494 u95 95),(R Z2487 u128 128),Z3912⟩⟩,⟨⟨⟨Z281,Z4011,Z281,Z281⟩,Z941,(R u34 Z1812 34),Z2947⟩,⟨⟨(R u65 Z443 65),Z4089,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1184,Z2046,Z3335⟩,⟨Z621,(R (R Z1366 u31 31) u59 59),Z2269,Z3756⟩,⟨Z784,Z1530,(R (R Z2620 u55 55) u59 59),Z3928⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),(R Z3935 u117 117),(R u65 Z25 65),(R u65 Z25 65)⟩,Z789,Z1536,Z2630⟩,⟨⟨Z289,Z4016,Z289,Z289⟩,Z960,(R u98 Z1827 98),(R (R Z2964 u123 123) u125 125)⟩,⟨⟨(R u65 Z452 65),(R Z4094 u117 117),(R u65 Z452 65),(R u65 Z452 65)⟩,Z1197,Z2055,Z3395⟩,⟨Z647,(R Z1388 u95 95),(R (R u109 Z2324 109) u111 111),Z3763⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3955,(R u65 Z116 65),(R u65 Z116 65)⟩,Z811,(R (R Z1631 u31 31) u64 64),Z2696⟩,⟨⟨Z330,Z4034,Z330,Z330⟩,(R u82 Z1009 82),(R u109 Z1893 109),Z3016⟩,⟨⟨Z529,Z4113,Z529,Z529⟩,Z1227,(R u34 Z2131 34),Z3491⟩,⟨Z676,Z1424,(R u109 Z2362 109),Z3847⟩⟩,⟨⟨⟨Z176,Z3973,Z176,Z176⟩,Z827,(R u98 (R u65 Z1694 65) 98),(R Z2802 u117 117)⟩,⟨⟨Z351,Z4052,Z351,Z351⟩,(R u18 Z1087 18),Z1955,(R (R Z3122 u123 123) u128 128)⟩,⟨⟨(R u107 Z558 107),Z4149,(R u107 Z558 107),(R u107 Z558 107)⟩,Z1286,(R u107 Z2211 107),Z3577⟩,⟨Z714,Z1444,(R (R Z2459 u47 47) u64 64),Z3897⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3991,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u82 Z907 82),Z1779,(R u119 Z2889 119)⟩,⟨⟨Z403,Z4072,Z403,Z403⟩,(R (R Z1153 u31 31) u55 55),Z2020,(R (R Z3227 u125 125) u128 128)⟩,⟨⟨Z610,Z4165,Z610,Z610⟩,(R u82 Z1328 82),(R u107 Z2255 107),Z3639⟩,⟨(R (R Z773 u95 95) u111 111),Z1500,(R u34 (R u18 Z2557 18) 34),Z3917⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3939,(R u65 Z29 65),(R u65 Z29 65)⟩,Z793,Z1541,(R u119 Z2639 119)⟩,⟨⟨(R Z298 u66 66),Z4020,(R Z298 u66 66),(R Z298 u66 66)⟩,Z967,(R u98 Z1837 98),Z2990⟩,⟨⟨Z472,Z4098,Z472,Z472⟩,Z1211,Z2060,Z3437⟩,⟨Z652,(R (R Z1392 u95 95) u123 123),(R (R (R u109 Z2328 109) u111 111) u125 125),Z3789⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3959,(R u65 Z127 65),(R u65 Z127 65)⟩,Z815,Z1649,(R u61 Z2708 61)⟩,⟨⟨Z334,Z4038,Z334,Z334⟩,Z1021,(R u34 Z1918 34),(R (R Z3092 u59 59) u64 64)⟩,⟨⟨Z543,Z4137,Z543,Z543⟩,Z1235,(R u98 Z2145 98),Z3500⟩,⟨Z692,Z1428,Z2367,Z3858⟩⟩,⟨⟨⟨Z187,Z3977,Z187,Z187⟩,(R u18 (R u1 Z836 1) 18),(R u98 Z1730 98),(R u127 (R u119 Z2841 119) 127)⟩,⟨⟨Z382,Z4058,Z382,Z382⟩,(R u82 Z1107 82),(R (R Z1983 u47 47) u55 55),(R u63 (R u61 Z3135 61) 63)⟩,⟨⟨Z590,(R Z4153 u117 117),Z590,Z590⟩,(R u18 Z1299 18),(R (R (R u107 Z2221 107) u111 111) u123 123),Z3613⟩,⟨Z719,(R u61 Z1457 61),Z2474,Z3902⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4003,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u82 Z914 82),(R u107 Z1789 107),Z2897⟩,⟨⟨(R u1 Z414 1),Z4076,(R u1 Z414 1),(R u1 Z414 1)⟩,(R u119 Z1159 119),Z2028,Z3319⟩,⟨Z614,(R u82 Z1334 82),(R u107 Z2259 107),Z3651⟩,⟨Z777,Z1514,(R u98 (R u82 Z2583 82) 98),Z3921⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z3944,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,Z797,Z1547,Z2664⟩,⟨⟨Z310,Z4026,Z310,Z310⟩,(R u18 Z981 18),(R u98 Z1841 98),Z2997⟩,⟨⟨Z498,Z4102,Z498,Z498⟩,Z1216,(R u107 Z2093 107),Z3460⟩,⟨(R u109 Z657 109),Z1401,Z2343,Z3817⟩⟩,⟨⟨⟨Z139,Z3963,Z139,Z139⟩,Z819,(R (R Z1656 u95 95) u128 128),Z2755⟩,⟨⟨Z342,Z4044,Z342,Z342⟩,Z1052,(R u98 Z1937 98),Z3111⟩,⟨⟨(R u107 Z547 107),Z4141,(R u107 Z547 107),(R u107 Z547 107)⟩,Z1267,(R u98 Z2154 98),Z3540⟩,⟨Z701,Z1433,Z2371,Z3863⟩⟩,⟨⟨⟨Z194,Z3981,Z194,Z194⟩,(R u82 (R u65 Z862 65) 82),(R u98 Z1736 98),(R u119 (R Z2855 u117 117) 119)⟩,⟨⟨Z389,Z4062,Z389,Z389⟩,(R u82 Z1115 82),(R u119 Z2000 119),(R u61 Z3183 61)⟩,⟨⟨Z597,Z4157,Z597,Z597⟩,(R u18 Z1306 18),Z2236,Z3617⟩,⟨Z723,Z1479,(R (R Z2484 u111 111) u128 128),Z3906⟩⟩,⟨⟨⟨Z262,(R Z4008 u117 117),Z262,Z262⟩,Z936,Z1799,Z2912⟩,⟨⟨(R u65 Z437 65),Z4080,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u119 Z1171 119),Z2042,Z3327⟩,⟨Z618,Z1355,Z2266,Z3684⟩,⟨Z781,Z1527,(R (R Z2615 u55 55) u59 59),Z3925⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3948,(R u1 Z100 1),(R u1 Z100 1)⟩,Z807,Z1606,Z2690⟩,⟨⟨Z318,Z4030,Z318,Z318⟩,(R u82 Z999 82),(R Z1877 u45 45),Z3007⟩,⟨⟨Z513,(R Z4109 u117 117),Z513,Z513⟩,Z1223,(R u109 (R u107 Z2103 107) 109),Z3465⟩,⟨(R u109 Z663 109),Z1412,(R u109 Z2357 109),Z3829⟩⟩,⟨⟨⟨Z172,Z3967,Z172,Z172⟩,Z823,(R u34 (R u1 Z1666 1) 34),Z2795⟩,⟨⟨Z347,Z4048,Z347,Z347⟩,(R Z1074 u117 117),(R u98 Z1944 98),(R (R Z3118 u123 123) u128 128)⟩,⟨⟨(R u107 Z554 107),Z4145,(R u107 Z554 107),(R u107 Z554 107)⟩,Z1277,(R u98 Z2161 98),Z3560⟩,⟨Z705,Z1439,Z2435,Z3875⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3985,(R u65 Z221 65),(R u65 Z221 65)⟩,(R u82 Z901 82),(R u98 (R Z1745 u66 66) 98),(R (R Z2883 u55 55) u64 64)⟩,⟨⟨Z399,Z4066,Z399,Z399⟩,Z1126,Z2013,Z3223⟩,⟨⟨Z601,(R Z4161 u117 117),Z601,Z601⟩,(R u82 Z1319 82),(R u107 Z2250 107),Z3632⟩,⟨(R (R Z749 u31 31) u47 47),(R (R Z1495 u95 95) u125 125),Z2488,(R Z3913 u117 117)⟩⟩,⟨⟨⟨Z282,Z4012,Z282,Z282⟩,Z948,(R u34 Z1813 34),Z2948⟩,⟨⟨(R u65 Z446 65),Z4090,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1187,Z2051,Z3337⟩,⟨Z632,(R (R Z1367 u31 31) u59 59),Z2275,Z3758⟩,⟨Z785,Z1532,(R u119 Z2621 119),Z3931⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
