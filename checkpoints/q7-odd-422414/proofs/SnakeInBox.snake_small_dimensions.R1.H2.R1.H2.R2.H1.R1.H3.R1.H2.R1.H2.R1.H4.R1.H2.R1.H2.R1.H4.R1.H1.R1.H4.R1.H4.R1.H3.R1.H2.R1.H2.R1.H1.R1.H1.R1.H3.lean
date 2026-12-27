import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def s2574519 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 102266258800686) (lf 90119) (lf 90119)) (lf 106113677861009) (lf 1745097) (lf 66528037642313)) (node (node (lf 25840603766799) (lf 16643981379) (lf 25840603766799) (lf 25840603766799)) (lf 129204361732267) (lf 5436448781) (lf 134706483716307)) (node (lf 46731190542357) (lf 106114751783081) (lf 133605092925651) (lf 3178821)) (node (lf 8043618172539877081226) (lf 106115288604825) (lf 68725987057755) (lf 10201563160))) (node (node (node (lf 11208302727) (lf 12885426230) (lf 11208302727) (lf 11208302727)) (lf 10773348927599370633250) (lf 118211393151111) (lf 1925227)) (node (node (lf 113811198713999) (lf 15369683030) (lf 113811198713999) (lf 113811198713999)) (lf 4094042157) (lf 43985767317518) (lf 134706483601589)) (node (lf 118207768879239) (lf 1466419) (lf 5973385237) (lf 3342697)) (node (lf 8117288054694580748428) (lf 12550758555) (lf 1008927827197264028) (lf 136349911810076))) (node (node (node (lf 110512261177481) (lf 113262180548666) (lf 110512261177481) (lf 110512261177481)) (lf 56628003266567) (lf 13490512009) (lf 1941613)) (node (node (lf 114908697059469) (lf 15369764960) (lf 114908697059469) (lf 114908697059469)) (lf 26391433527334) (lf 62127843434513) (lf 8120901689)) (node (lf 6789122479188201341064) (lf 4094107701) (lf 14430126230) (lf 105562780467216)) (node (lf 35736342749213) (lf 103916399665309) (lf 123709823778976) (lf 128653464518686))) (node (node (node (lf 13624369291) (lf 123158187999296) (lf 13624369291) (lf 13624369291)) (lf 11342766217) (lf 129207314784459) (lf 62129655578704)) (node (node (lf 3422724115) (lf 1876092) (lf 3422724115) (lf 3422724115)) (lf 62125695688749) (lf 123709085556881) (lf 3326211)) (node (lf 120407194837147) (lf 3825655847) (lf 50583642456138) (lf 95667712540696)) (node (lf 53330676293657) (lf 35738154893344) (lf 1892455) (lf 14630469667)))) (node (node (node (node (lf 1138823) (lf 117659421818926) (lf 1138823) (lf 1138823)) (lf 7084274890716363292816) (lf 1876181) (lf 132506789404873)) (node (node (lf 43432789794827) (lf 123159127523406) (lf 43432789794827) (lf 43432789794827)) (lf 102816082649227) (lf 14832738507) (lf 134156727894226)) (node (lf 99516339658901) (lf 132503030849681) (lf 133605361377491) (lf 3293509)) (node (lf 121506840682651) (lf 864792845361676440) (lf 68725987057741) (lf 10469425180))) (node (node (node (lf 13355835527) (lf 14630469686) (lf 13355835527) (lf 13355835527)) (lf 1417385) (lf 1035941177416278150) (lf 59380809351210)) (node (node (lf 113810124955783) (lf 133055269191766) (lf 113810124955783) (lf 113810124955783)) (lf 11879686315) (lf 114912858300559) (lf 991347)) (node (lf 963853893275631750) (lf 63225878470707) (lf 14295916693) (lf 3309941)) (node (lf 8117414157133615890572) (lf 35738222026805) (lf 53332555735073) (lf 95668115193886))) (node (node (node (lf 1138699) (lf 12483076154) (lf 1138699) (lf 1138699)) (lf 127005338427527) (lf 1044949476249747592) (lf 68727060930637)) (node (node (lf 114909770817679) (lf 133055940280416) (lf 114909770817679) (lf 114909770817679)) (lf 97318524510375) (lf 53331750363153) (lf 136905641238713)) (node (lf 828750302635278472) (lf 12416622771) (lf 53332287348821) (lf 123154966773776)) (node (lf 53328528793625) (lf 864795044787683500) (lf 133606435250403) (lf 10604216350))) (node (node (node (lf 86321394720907) (lf 131954281152576) (lf 86321394720907) (lf 86321394720907)) (lf 15637815465) (lf 120410416439435) (lf 132507057856721)) (node (node (lf 10403094675) (lf 136354877866086) (lf 10403094675) (lf 10403094675)) (lf 35737416622097) (lf 132505178546321) (lf 3178789)) (node (lf 120407060603019) (lf 35737953558569) (lf 121510733439179) (lf 10201096216)) (node (lf 123705863954589) (lf 12953559217) (lf 128108608643271) (lf 15435874339)))) (node (node (node (node (lf 1335435) (lf 15369355310) (lf 1335435) (lf 1335435)) (lf 319523) (lf 98531217821732469624815622) (lf 128108608430249)) (node (node (lf 87420906365067) (lf 128656685744206) (lf 87420906365067) (lf 87420906365067)) (lf 6862972516324592599178) (lf 15906513101) (lf 133605831098546)) (node (lf 954862087519248530) (lf 106114751733905) (lf 981902380739747986) (lf 3162443)) (node (lf 121508719730843) (lf 32989308665898) (lf 123709890977949) (lf 117658213859356))) (node (node (node (lf 13745036271623) (lf 15435874358) (lf 13745036271623) (lf 13745036271623)) (lf 1876141) (lf 5973286983) (lf 130307900137643)) (node (node (lf 7600842263877932630150) (lf 14630559834) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 12685025453) (lf 114363102478478) (lf 942183)) (node (lf 3246879176145877778440) (lf 133602810945683) (lf 1098999269653364884) (lf 3219847)) (node (lf 10805829783) (lf 68723570860085) (lf 53332220182560) (lf 10603749406))) (node (node (node (lf 9597722763) (lf 131953878499386) (lf 9597722763) (lf 9597722763)) (lf 1384489) (lf 58829979639883) (lf 132507057873069)) (node (node (lf 114910844559497) (lf 15436914790) (lf 114910844559497) (lf 114910844559497)) (lf 11879702671) (lf 114912858316945) (lf 136905574121656)) (node (lf 50029859676187) (lf 12685090997) (lf 66526426882073) (lf 131951059927056)) (node (lf 18143888220177) (lf 1581215) (lf 827491) (lf 1335350))) (node (node (node (lf 112710479093899) (lf 13825065027) (lf 112710479093899) (lf 112710479093899)) (lf 8560118009301034123400) (lf 981897982156300426) (lf 132506990739632)) (node (node (lf 12013723795) (lf 15704490090) (lf 12013723795) (lf 12013723795)) (lf 62125695672337) (lf 8855378520966094717072) (lf 3309861)) (node (lf 102815008776331) (lf 35737953542169) (lf 120960977617098) (lf 123155503644696)) (node (lf 123705863954577) (lf 106115288670369) (lf 127558852821158) (lf 16107462768)))) (node (node (node (node (lf 4764803079) (lf 133052584837166) (lf 4764803079) (lf 4764803079)) (lf 1368227) (lf 127008023060679) (lf 136904835670185)) (node (node (lf 96216999387271) (lf 13825441870) (lf 96216999387271) (lf 96216999387271)) (lf 1417261) (lf 15906480269) (lf 68727597867061)) (node (lf 87421443301523) (lf 7084346957107568115856) (lf 1744981) (lf 3342675)) (node (lf 121506572181645) (lf 12685107379) (lf 123709890863261) (lf 126454307012636))) (node (node (node (lf 92919001325703) (lf 16643981366) (lf 92919001325703) (lf 92919001325703)) (lf 30239724216359) (lf 7047159881) (lf 1062978719843958954)) (node (node (lf 1187857) (lf 131956025983066) (lf 1187857) (lf 1187857)) (lf 15906349229) (lf 53331750412365) (lf 843831)) (node (lf 101715631349911) (lf 8929061900174174208146) (lf 5839151175) (lf 10939924496)) (node (lf 720663361889681550) (lf 68723839311917) (lf 123709823778976) (lf 123155906297886))) (node (node (node (lf 10403045515) (lf 12885450816) (lf 10403045515) (lf 10403045515)) (lf 7046832169) (lf 99740291233316286277107722) (lf 1080994218402152620)) (node (node (lf 7674638256168252850316) (lf 16241279077) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 792729753094504590) (lf 132506252353743) (lf 68727262117948)) (node (lf 32437673615371) (lf 16443220149) (lf 66526963769369) (lf 85772107743256)) (node (lf 53328528777233) (lf 105565599940766) (lf 1876195) (lf 12886237248))) (node (node (node (lf 918828891648401546) (lf 15435874371) (lf 918828891648401546) (lf 918828891648401546)) (lf 58827831894059) (lf 1679437) (lf 1990771)) (node (node (lf 14161436819) (lf 136355683172466) (lf 14161436819) (lf 14161436819)) (lf 91880723694654925561987088) (lf 1728595) (lf 3326257)) (node (lf 6862900449933387776138) (lf 94300641405253634983526424) (lf 120410617757850) (lf 128653061865496)) (node (lf 123705863938201) (lf 680003) (lf 1908841) (lf 16644333688))))) (node (node (node (node (node (lf 155655) (lf 105564793733166) (lf 155655) (lf 155655)) (lf 123705863905425) (lf 1876169) (lf 66528037642281)) (node (node (lf 43432789811215) (lf 1015875) (lf 43432789811215) (lf 43432789811215)) (lf 102815948431499) (lf 7315628109) (lf 134706483716275)) (node (lf 86321931657363) (lf 97318524493969) (lf 118211795902611) (lf 3195205)) (node (lf 2213753419977885646860) (lf 136902151184553) (lf 53332555816989) (lf 86871887822876))) (node (node (node (lf 13355786375) (lf 548918) (lf 13355786375) (lf 13355786375)) (lf 1384611) (lf 127007486173319) (lf 59930565173323)) (node (node (lf 96217938911371) (lf 126458199326806) (lf 96217938911371) (lf 96217938911371)) (lf 3288702989) (lf 43985767284750) (lf 136905641074869)) (node (lf 118208171532435) (lf 32439284441139) (lf 7852433429) (lf 3309933)) (node (lf 8117414157133615939732) (lf 102816351084699) (lf 995415378645057692) (lf 10469998620))) (node (node (node (lf 110512261243017) (lf 117660227125306) (lf 110512261243017) (lf 110512261243017)) (lf 88859811120682653817520134) (lf 15638077641) (lf 68727060930667)) (node (node (lf 97316511015049) (lf 126458870415456) (lf 97316511015049) (lf 97316511015049)) (lf 26391433527310) (lf 62128917192781) (lf 66528306077785)) (node (lf 720660063086346376) (lf 3825639445) (lf 118211594469526) (lf 113259361976336)) (node (lf 53328528793629) (lf 103916399599773) (lf 1859683) (lf 131951999451166))) (node (node (node (lf 13624500363) (lf 15369502784) (lf 13624500363) (lf 13624500363)) (lf 15637749927) (lf 120410282221707) (lf 62129655578672)) (node (node (lf 5570256915) (lf 128658296356966) (lf 5570256915) (lf 5570256915)) (lf 35737416622121) (lf 132505178579089) (lf 3350935)) (node (lf 102814874558611) (lf 3691405351) (lf 50583642456090) (lf 10200989720)) (node (lf 53330676293649) (lf 35738154827808) (lf 7047274535) (lf 14631067738)))) (node (node (node (node (lf 1204359) (lf 119858445107246) (lf 1204359) (lf 1204359)) (lf 8265006124671624773784) (lf 125358554317000) (lf 132506789404841)) (node (node (lf 25840603750407) (lf 13825253454) (lf 25840603750407) (lf 25840603750407)) (lf 129205167055019) (lf 15906480331) (lf 134156727894194)) (node (lf 117108525703317) (lf 106114751766673) (lf 120410953375891) (lf 3342661)) (node (lf 86322065875085) (lf 1116998273120764072) (lf 68725987057693) (lf 102265050841116))) (node (node (node (lf 11208417415) (lf 15033172022) (lf 11208417415) (lf 11208417415)) (lf 1482921) (lf 1035945575462789254) (lf 59380809154602)) (node (node (lf 113811198697607) (lf 136353804124246) (lf 113811198697607) (lf 113811198697607)) (lf 12684992683) (lf 114912858267791) (lf 991335)) (node (lf 963857191810515078) (lf 92487031301390908245950482) (lf 16443482325) (lf 3342709)) (node (lf 1302559) (lf 35738222026797) (lf 53332488683600) (lf 10603642910))) (node (node (node (lf 5033287691) (lf 15369453626) (lf 5033287691) (lf 5033287691)) (lf 783718705347707014) (lf 1663051) (lf 68727060930605)) (node (node (lf 114910844559503) (lf 136354475212896) (lf 114910844559503) (lf 114910844559503)) (lf 11879702699) (lf 62128917192721) (lf 16712106216)) (node (lf 828750302635262088) (lf 12685058227) (lf 53332287348809) (lf 15369109520)) (node (lf 35736342749201) (lf 851282596235411612) (lf 1053968771944571042) (lf 11677319203))) (node (node (node (lf 95117487743115) (lf 133053792796736) (lf 95117487743115) (lf 95117487743115)) (lf 12416524425) (lf 129206509461643) (lf 132507057660081)) (node (node (lf 12013707411) (lf 15436054630) (lf 12013707411) (lf 12013707411)) (lf 62126769446959) (lf 132506252353681) (lf 3195173)) (node (lf 120409073885339) (lf 35737953558553) (lf 121510733439131) (lf 113259898847256)) (node (lf 88521357598865) (lf 12953526449) (lf 128108608643239) (lf 15436374118)))) (node (node (node (node (lf 1335443) (lf 126455514972206) (lf 1335443) (lf 1335443)) (lf 352291) (lf 118211393167559) (lf 136905372803273)) (node (node (lf 96216999387275) (lf 131955220676686) (lf 96216999387275) (lf 96216999387275)) (lf 8633913991695816810658) (lf 14027432077) (lf 2007157)) (node (lf 30238650343447) (lf 132504104607913) (lf 1089988771796639890) (lf 3244363)) (node (lf 121506840682637) (lf 32989308665882) (lf 121510733455517) (lf 119857237147676))) (node (node (node (lf 40133852274697) (lf 15704342582) (lf 40133852274697) (lf 40133852274697)) (lf 1876149) (lf 7047028807) (lf 129207851638955)) (node (node (lf 7600842271574581174410) (lf 15369715802) (lf 7600842271574581174410) (lf 7600842271574581174410)) (lf 11879686285) (lf 114363102445710) (lf 942167)) (node (lf 88520954929301) (lf 133603213598867) (lf 1761367) (lf 83572547584016)) (node (lf 10671579287) (lf 68723570860077) (lf 436899747296051232) (lf 113260301500446))) (node (node (node (lf 10403029131) (lf 133053390143546) (lf 10403029131) (lf 10403029131)) (lf 3288670247) (lf 58829979607051) (lf 130307900154029)) (node (node (lf 6493974569610265067656) (lf 15705350250) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 11745452199) (lf 123709085573321) (lf 16712007864)) (node (lf 50031738724379) (lf 12416622741) (lf 53332287332377) (lf 133050571571216)) (node (lf 35736342732825) (lf 1532079) (lf 860261) (lf 12482723875))) (node (node (node (lf 95118293082253) (lf 14362001475) (lf 95118293082253) (lf 95118293082253)) (lf 1400875) (lf 1053955576194228362) (lf 132506990543024)) (node (node (lf 14161207443) (lf 133057014022256) (lf 14161207443) (lf 14161207443)) (lf 35737416572945) (lf 8855446076609906966672) (lf 3326245)) (node (lf 120407194820747) (lf 35737953443865) (lf 990912328639266970) (lf 10201374744)) (node (lf 123708011454623) (lf 869298094524989600) (lf 1044962122311188646) (lf 16241279011)))) (node (node (node (node (lf 4764852231) (lf 136351119769646) (lf 4764852231) (lf 4764852231)) (lf 1400995) (lf 118210990497927) (lf 8855486620552901755048)) (node (node (lf 113809185431687) (lf 119861129461846) (lf 113809185431687) (lf 113809185431687)) (lf 3288703019) (lf 8707854109071898132620) (lf 112434528969722038816768052)) (node (lf 118207768879251) (lf 8855301943827497320616) (lf 5973385299) (lf 3211609)) (node (lf 121508719730837) (lf 12685107371) (lf 1008927827197329612) (lf 128653330300956))) (node (node (node (lf 110511187370119) (lf 1015862) (lf 110511187370119) (lf 110511187370119)) (lf 56628003282983) (lf 5973286921) (lf 129758144315562)) (node (node (lf 2951695242168969052168) (lf 133055537627226) (lf 2951695242168969052168) (lf 2951695242168969052168)) (lf 15906218125) (lf 53331750412361) (lf 712759)) (node (lf 101715094462601) (lf 1482805) (lf 118211661586583) (lf 95667175669776)) (node (lf 1318945) (lf 68723839311901) (lf 15101296800) (lf 10604027934))) (node (node (node (lf 11476787339) (lf 113262583201856) (lf 11476787339) (lf 11476787339)) (lf 7046897705) (lf 120410416455883) (lf 1067481769849749676)) (node (node (lf 7674638256168252850312) (lf 16242221170) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 1450033) (lf 123709085573265) (lf 68726725247036)) (node (lf 50031738740763) (lf 16443154581) (lf 103972048106303450790821912) (lf 86871619387416)) (node (lf 53330676293661) (lf 1581121) (lf 1908965) (lf 13825761358))) (node (node (node (lf 918828892453707914) (lf 15704342595) (lf 918828892453707914) (lf 918828892453707914)) (lf 58827831861259) (lf 5436448843) (lf 7852679251)) (node (node (lf 7748434236364146507923) (lf 16241361010) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 106114751783085) (lf 63228026216531) (lf 3162419)) (node (lf 8043618172539944263826) (lf 106115288703129) (lf 1810525) (lf 131951596797976)) (node (lf 106113677893777) (lf 811075) (lf 66528037642343) (lf 1015843))))) (node (node (node (node (node (lf 155659) (lf 11677491246) (lf 155659) (lf 155659)) (lf 123708011454617) (lf 1745101) (lf 108807751456828358694338600)) (node (node (lf 43433863553039) (lf 117661569302606) (lf 43433863553039) (lf 43433863553039)) (lf 129205167038635) (lf 6241755149) (lf 134706483585203)) (node (lf 117108257235091) (lf 132503030849705) (lf 133605361361107) (lf 3227973)) (node (lf 3394471143134332141588) (lf 136902151184537) (lf 68725718605853) (lf 10940022812))) (node (node (node (lf 10134610055) (lf 13825065014) (lf 10134610055) (lf 10134610055)) (lf 1417379) (lf 127008023044231) (lf 59930564976683)) (node (node (lf 113810124955787) (lf 128657222615126) (lf 113810124955787) (lf 113810124955787)) (lf 7315365933) (lf 43435675926542) (lf 1103514964915290292)) (node (lf 118208171532423) (lf 63225878454323) (lf 14832804051) (lf 3285391)) (node (lf 8117414157133615939724) (lf 846779546229620890) (lf 1008927826794610844) (lf 10603487262))) (node (node (node (lf 900812294115631238) (lf 119859250413626) (lf 900812294115631238) (lf 900812294115631238)) (lf 127005338443943) (lf 14027399305) (lf 68726792478797)) (node (node (lf 114908697059465) (lf 128657893703776) (lf 114908697059465) (lf 114908697059465)) (lf 26391433494542) (lf 53331750395921) (lf 66528305946681)) (node (lf 828750302635278484) (lf 7852204085) (lf 14430027926) (lf 117657408552976)) (node (lf 18144022437905) (lf 106115557138589) (lf 63229100089443) (lf 133051511095326))) (node (node (node (lf 7453250302387237781643) (lf 126456722931776) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 12416589993) (lf 129206375243915) (lf 62129655382064)) (node (node (lf 5570453523) (lf 131956831289446) (lf 5570453523) (lf 5570453523)) (lf 26941189333009) (lf 132506252353737) (lf 3211529)) (node (lf 120407060603027) (lf 252231819058266134) (lf 50583642390554) (lf 102264782405656)) (node (lf 88521357631641) (lf 35737886392352) (lf 6912794663) (lf 15033720928)))) (node (node (node (node (lf 1335431) (lf 123156980039726) (lf 1335431) (lf 1335431)) (lf 8265006124671624773776) (lf 1630279) (lf 136904835915977)) (node (node (lf 43432789794823) (lf 15369617486) (lf 43432789794823) (lf 43432789794823)) (lf 129204361715851) (lf 13758980237) (lf 134156727763122)) (node (lf 117110136348821) (lf 132504104607917) (lf 133605092909203) (lf 3211591)) (node (lf 103914386186389) (lf 1531963) (lf 123709890978005) (lf 105563585773596))) (node (node (node (lf 13355901063) (lf 827446) (lf 13355901063) (lf 13355901063)) (lf 1876137) (lf 1646665) (lf 58830449360938)) (node (node (lf 113811198828687) (lf 14362312790) (lf 113811198828687) (lf 113811198828687)) (lf 11611234445) (lf 114363102478534) (lf 991319)) (node (lf 1253401) (lf 102816485367955) (lf 14832803989) (lf 3252619)) (node (lf 10805829787) (lf 35738222026781) (lf 53332488683552) (lf 102265185058846))) (node (node (node (lf 5033385995) (lf 126456320278586) (lf 5033385995) (lf 5033385995)) (lf 1035920284480454790) (lf 58829174317131) (lf 110016382146554406048989228)) (node (node (lf 97316510998665) (lf 15033401440) (lf 97316510998665) (lf 97316510998665)) (lf 97318524510351) (lf 123709085573325) (lf 136905574121656)) (node (lf 1269787) (lf 12148170901) (lf 66526963769431) (lf 126453501706256)) (node (lf 53328528793617) (lf 1581243) (lf 1089997568963535010) (lf 11678277678))) (node (node (node (lf 112709673787531) (lf 136352327729216) (lf 112709673787531) (lf 112709673787531)) (lf 15637881001) (lf 129207314768011) (lf 132506789224625)) (node (node (lf 14161191059) (lf 131957099724906) (lf 14161191059) (lf 14161191059)) (lf 62125695688721) (lf 8855446076609906966728) (lf 3227941)) (node (lf 102815008776339) (lf 66524816023607) (lf 121510733373595) (lf 117657945423896)) (node (lf 123705863954585) (lf 12953526433) (lf 128108608413863) (lf 15704809578)))) (node (node (node (node (lf 89070240874630) (lf 128654538260526) (lf 89070240874630) (lf 89070240874630)) (lf 417827) (lf 127007486189767) (lf 136905372803241)) (node (node (lf 113809185431691) (lf 133054732320846) (lf 113809185431691) (lf 113809185431691)) (lf 8633859947400709554314) (lf 15906611405) (lf 68727597867123)) (node (lf 47830836387863) (lf 132503030800529) (lf 1089990970819895442) (lf 3162451)) (node (lf 121508719763613) (lf 32989308600346) (lf 121510733389981) (lf 123155772080156))) (node (node (node (lf 9740205152083657170950) (lf 16107044918) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 1026919682631073954) (lf 5973352521) (lf 129758144512202)) (node (node (lf 7600842271574581174406) (lf 126458467762266) (lf 7600842271574581174406) (lf 7600842271574581174406)) (lf 15906250925) (lf 113813011087502) (lf 942135)) (node (lf 84122774184073) (lf 837768498751226002) (lf 5973401683) (lf 85771570872336)) (node (lf 10671579279) (lf 68723570860061) (lf 123709890896033) (lf 117658348077086))) (node (node (node (lf 11476770955) (lf 136351925076026) (lf 11476770955) (lf 11476770955)) (lf 3825541159) (lf 99739700883462732043010058) (lf 132507057627309)) (node (node (lf 7674566190327676371080) (lf 16107044965) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 11745452175) (lf 132505178595529) (lf 68727262249052)) (node (lf 32437673615379) (lf 16443187381) (lf 66526963769417) (lf 136349106503696)) (node (lf 53328528777241) (lf 1532063) (lf 893029) (lf 12483584058))) (node (node (node (lf 112710479126669) (lf 14630469699) (lf 112710479126669) (lf 112710479126669)) (lf 58827026571307) (lf 1053962173263995018) (lf 132506722107568)) (node (node (lf 12013756563) (lf 136355548954736) (lf 12013756563) (lf 12013756563)) (lf 62126769446953) (lf 8855446076609906933904) (lf 3211559)) (node (lf 120409073868947) (lf 66524816023593) (lf 120960977617050) (lf 15369175064)) (node (lf 88521223381137) (lf 581699) (lf 127558852591782) (lf 16241680498)))) (node (node (node (node (lf 9597689991) (lf 11677958190) (lf 9597689991) (lf 9597689991)) (lf 1466531) (lf 127007083520135) (lf 9150634525732254580904)) (node (node (lf 96217938927759) (lf 123159664394326) (lf 96217938927759) (lf 96217938927759)) (lf 4094009387) (lf 1695823) (lf 136905641320661)) (node (lf 87421443301511) (lf 8855234388183685070992) (lf 6241853525) (lf 3318163)) (node (lf 121508719730829) (lf 12550824107) (lf 8265136760400524181660) (lf 131951865233436))) (node (node (node (lf 92919001391241) (lf 105565599039546) (lf 92919001391241) (lf 92919001391241)) (lf 30239724199943) (lf 14027399367) (lf 1062978719843958954)) (node (node (lf 79724190736521) (lf 136354072559706) (lf 79724190736521) (lf 79724190736521)) (lf 8707709976289488486540) (lf 62128917192783) (lf 2039929)) (node (lf 101715094446217) (lf 3825639475) (lf 14430126278) (lf 9664118800)) (node (lf 18144022470681) (lf 106115557187757) (lf 123709823778976) (lf 15369224222))) (node (node (node (lf 13624270987) (lf 117660629778496) (lf 13624270987) (lf 13624270987)) (lf 11879653543) (lf 129206509478091) (lf 1080994217999302828)) (node (node (lf 7674638256168252833928) (lf 16643981413) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 35737416622125) (lf 132505178595473) (lf 3162371)) (node (lf 87421711769747) (lf 9002857885867424759956) (lf 1794139) (lf 10200834072)) (node (lf 35736342700049) (lf 292766964886405152) (lf 1941733) (lf 14362001443))) (node (node (node (lf 918828892453732493) (lf 16107044931) (lf 918828892453732493) (lf 918828892453732493)) (lf 90068884478223274941366282) (lf 6241755211) (lf 7852679219)) (node (node (lf 1220629) (lf 16644014200) (lf 1220629) (lf 1220629)) (lf 97318524526737) (lf 102158438002440724053245970) (lf 3211577)) (node (lf 8043618172539944263818) (lf 136902151184565) (lf 53332555817045) (lf 133051108442136)) (node (lf 123705863938193) (lf 11953940565911115726914) (lf 62129454243913) (lf 1335420))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 113261375242286) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 123708011454609) (lf 1876173) (lf 136905372803303)) (node (node (lf 25840603750411) (lf 119860592590926) (lf 25840603750411) (lf 25840603750411)) (lf 129204227498123) (lf 14027432139) (lf 133605898215603)) (node (lf 99516339626131) (lf 132504104607919) (lf 133604958691475) (lf 3260741)) (node (lf 3394471143134332141580) (lf 136901614182553) (lf 68725987057749) (lf 95667980976156))) (node (node (node (lf 11208351879) (lf 14362001462) (lf 11208351879) (lf 11208351879)) (lf 1482915) (lf 963883583378350214) (lf 59380809351242)) (node (node (lf 113811198697611) (lf 131955757547606) (lf 113811198697611) (lf 113811198697611)) (lf 7315234829) (lf 114912858300615) (lf 1117027413064843444)) (node (lf 711652314142883974) (lf 32439284424723) (lf 16443416787) (lf 3277173)) (node (lf 8117414155484147122316) (lf 1548349) (lf 1843297) (lf 10940039198))) (node (node (node (lf 900812294652502150) (lf 123157785346106) (lf 900812294652502150) (lf 900812294652502150)) (lf 127004935774343) (lf 15638012041) (lf 68726792478765)) (node (node (lf 97317584773263) (lf 131956428636256) (lf 97317584773263) (lf 97317584773263)) (lf 25841342136334) (lf 62128917192777) (lf 66527500640313)) (node (lf 828746454143238280) (lf 7852236853) (lf 118211594469526) (lf 119856431841296)) (node (lf 35736342749209) (lf 106115557073053) (lf 106994141352965631956762658) (lf 136350046027806))) (node (node (node (lf 9887797121270329483274) (lf 128655746220096) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 11879653513) (lf 129207314800843) (lf 62129386946608)) (node (node (lf 10134659219) (lf 133056342933606) (lf 10134659219) (lf 10134659219)) (lf 62125695688745) (lf 123709085524113) (lf 3293453)) (node (lf 102814874558603) (lf 1515577) (lf 50033282596890) (lf 105563317338136)) (node (lf 88521357631633) (lf 12953559225) (lf 468430992672604198) (lf 1876131)))) (node (node (node (node (lf 1204363) (lf 11677769774) (lf 1204363) (lf 1204363)) (lf 8265006124671624741008) (lf 56630687948871) (lf 136904835915945)) (node (node (lf 43433863667727) (lf 126457662455886) (lf 43433863667727) (lf 43433863667727)) (lf 129205167022219) (lf 14832771277) (lf 1099011914909499570)) (node (lf 954862087250813074) (lf 132503030833297) (lf 133605361344659) (lf 3342663)) (node (lf 121506572230805) (lf 33539064422427) (lf 123709890977997) (lf 113260167282716))) (node (node (node (lf 13356032135) (lf 1876022) (lf 13356032135) (lf 13356032135)) (lf 1482925) (lf 5436416071) (lf 130307900334251)) (node (node (lf 6420178585566483398790) (lf 123159932829786) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 15906218155) (lf 936862535504150670) (lf 991287)) (node (lf 3246879176145877778452) (lf 133603213615283) (lf 16443416725) (lf 3187075)) (node (lf 88521357582479) (lf 68723839311931) (lf 53332488618016) (lf 105563719991326))) (node (node (node (lf 5033517067) (lf 128655343566906) (lf 5033517067) (lf 5033517067)) (lf 1035923583015338118) (lf 58829979623499) (lf 132507057873101)) (node (node (lf 114910844559501) (lf 15435874405) (lf 114910844559501) (lf 114910844559501)) (lf 11879702695) (lf 132505178595533) (lf 16712106168)) (node (lf 32437673631771) (lf 16443154611) (lf 53332287348761) (lf 128652524994576)) (node (lf 53330676293663) (lf 1581231) (lf 1089999767986790562) (lf 442403))) (node (node (node (lf 95118293049483) (lf 12885917760) (lf 95118293049483) (lf 95118293049483)) (lf 15637749897) (lf 1053962173398221003) (lf 132506990739664)) (node (node (lf 10403111059) (lf 136355146301546) (lf 10403111059) (lf 10403111059)) (lf 62126769446957) (lf 8265082710607389065360) (lf 3260709)) (node (lf 120407194820755) (lf 66524279136281) (lf 120410684874907) (lf 119856968712216)) (node (lf 106113677910161) (lf 12953460897) (lf 127558852821190) (lf 16107044899)))) (node (node (node (node (lf 1105927) (lf 131953073193006) (lf 1105927) (lf 1105927)) (lf 811043) (lf 113812943986823) (lf 132506789159081)) (node (node (lf 87420906365063) (lf 136353267253326) (lf 87420906365063) (lf 87420906365063)) (lf 8633913990596238000266) (lf 14832738445) (lf 68727597867093)) (node (lf 47832447049751) (lf 132504104607889) (lf 1089990970954113170) (lf 3277139)) (node (lf 103914386137229) (lf 32438948806682) (lf 123709890928797) (lf 15369207836))) (node (node (node (lf 84122371432583) (lf 16241279030) (lf 84122371432583) (lf 84122371432583)) (lf 1368103) (lf 7047094345) (lf 129758144512170)) (node (node (lf 7600842271574514024582) (lf 128657491050586) (lf 7600842271574514024582) (lf 7600842271574514024582)) (lf 12684992653) (lf 1712209) (lf 843863)) (node (lf 101715094462613) (lf 1089970077883973778) (lf 5973401671) (lf 86871082516496)) (node (lf 10671546511) (lf 68723839311925) (lf 15101296848) (lf 119857371365406))) (node (node (node (lf 13624254603) (lf 12483264570) (lf 13624254603) (lf 13624254603)) (lf 3825606697) (lf 99740291179273090748661770) (lf 1080994218402152652)) (node (node (lf 7674638247921714299016) (lf 16108003440) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 11745419407) (lf 114912858284177) (lf 68727262249020)) (node (lf 50029859659795) (lf 12685058197) (lf 53332287234073) (lf 9664692240)) (node (lf 35736342732817) (lf 1433759) (lf 958565) (lf 12885426211))) (node (node (node (lf 112711552966797) (lf 15033172035) (lf 112711552966797) (lf 112711552966797)) (lf 58827831877675) (lf 1053962173398212746) (lf 1085497268139327664)) (node (node (lf 14161240211) (lf 16107143280) (lf 14161240211) (lf 14161240211)) (lf 62126769446929) (lf 8855446076609772716176) (lf 3244331)) (node (lf 120409073868939) (lf 66524816023577) (lf 120960977551514) (lf 126454038577176)) (node (lf 106113677893785) (lf 614467) (lf 127008761233574) (lf 16643981347)))) (node (node (node (node (lf 10134560903) (lf 12482723894) (lf 10134560903) (lf 10134560903)) (lf 1859747) (lf 127008023109831) (lf 9150666052578913616040)) (node (node (lf 113810124972175) (lf 14362124374) (lf 113810124972175) (lf 113810124972175)) (lf 7315234859) (lf 43985767317574) (lf 136905641320629)) (node (lf 118208171548823) (lf 8855301943827363070096) (lf 7852466261) (lf 3342691)) (node (lf 6936696433977169445004) (lf 12550824091) (lf 1008927827197329564) (lf 133051376877596))) (node (node (node (lf 110511187435657) (lf 12482797626) (lf 110511187435657) (lf 110511187435657)) (lf 56628540203047) (lf 15638012103) (lf 129207784521898)) (node (node (lf 97316511015053) (lf 14630748250) (lf 97316511015053) (lf 97316511015053)) (lf 1433647) (lf 53331750412305) (lf 8121131065)) (node (lf 101715631349897) (lf 4094074931) (lf 118211594469526) (lf 102264245534736)) (node (lf 18144022470673) (lf 106115557187741) (lf 15101198496) (lf 126454441230366))) (node (node (node (lf 11476885643) (lf 119859653066816) (lf 11476885643) (lf 11476885643)) (lf 12416524455) (lf 113813212455051) (lf 1974385)) (node (node (lf 1204243) (lf 16644874360) (lf 1204243) (lf 1204243)) (lf 26941189365777) (lf 132506252353741) (lf 3187075)) (node (lf 87421711769739) (lf 3825655859) (lf 51133398212635) (lf 10939990040)) (node (lf 53328528744465) (lf 35738154893360) (lf 2007269) (lf 14362632278))) (node (node (node (lf 1171471) (lf 16241279043) (lf 1171471) (lf 1171471)) (lf 90068884532266470469812234) (lf 7315529805) (lf 64329148424243)) (node (lf 15944596496403) (lf 132503030849709) (lf 120410953392339) (lf 3350935)) (node (lf 8043618171440365453450) (lf 136901614280857) (lf 53332555817037) (lf 136349643374616)) (node (lf 123708011454621) (lf 1679561) (lf 62129454243881) (lf 11677384750))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x203247fc5090a79 0x200a480c74905da 0x1d02481c2ed05ee 0x2416481873b05d6) (w 0x12c2483c4bd093d 0x14f2484c4b5087a 0x204161490b881a 0x243e17483e4921b)) (q (w 0x2ba488c3ad07c5 0x1344258491380b6 0x245e17b83e4922b 0x56c423491986d6) (w 0x24762e485ee9237 0x1d3248fc1cf0b61 0x15c2490c8e50996 0x98c30f492388ce))) (q (q (w 0x249e01284b2924b 0x24a626884d70815 0x102a495c49b0815 0x12dc2d8492d88be) (w 0x24c63408634925f 0x1512499c2eb07c9 0x1ab440449358242 0x1aec41c49379036)) (q (w 0x1abc41349398d5a 0x20c249dc9391156 0x23a249ec6ab0d5e 0x23a649e88390d72) (w 0x1d2249ec2790585 0x199a49fc1cf0396 0x1b1e1f285b10d8e 0x250610e83330029)))) (q (q (q (w 0x1ba437dc72f0df5 0xf7a4a1c2210656 0xd543534945875e 0x252621e8544928f) (w 0x10f421484cf0815 0x25361a483349297 0x73c4a7c3af07c1 0x254e26c85be92a3)) (q (w 0x25561e883cf0f51 0x16fa4abc7df0029 0x5a400a495989ca 0x256e3ea884502ca) (w 0x59c3f1c7e30029 0x256e4ad816b02c6 0x524aec7fd0029 0x1f9400a47d98fb2))) (q (q (w 0x1f563ea80148fcb 0x1bcc1fe86e30e15 0x2586269840a92bf 0x25824b1c41f0959) (w 0x3c0bd49618b1e 0x1334205417b82fa 0x102c3f3801482fb 0x259619083928fcf)) (q (w 0x259e44b86af1049 0x21744b4c6bb1041 0x1eac35d87b492d7 0x1f463e8801492db) (w 0x2174413836d1155 0x25be35d883a9157 0x20ac413854d1071 0x25ce1c2814a92e3))))) (q (q (q (q (w 0x20ac430836d1195 0x22843ef823492eb 0x23843fe82348fbf 0x1ed435687c68ffb) (w 0x1eac35787c692ef 0x88437186f292f3 0xff41a1870b0dc7 0x1bce23485768687)) (q (w 0x207a4bdc0f30ae9 0xa2c31d497d87aa 0x2084357886c8517 0x20ac35788ca92ff) (w 0x260e07a80149303 0x12ca4c2c5c90c6d 0x13ec2b149878826 0x229c30388a29313))) (q (q (w 0x14b40cd81109317 0x174057498d86ae 0x15c24c7c4b3095a 0xeb43d1499188d2) (w 0xeb44294993875e 0xeec40e49958f3e 0x1f3400a49978f0e 0x1f6e3ed80149333)) (q (w 0x1a224cdc5950341 0x19d24cec5d90bbe 0x140c2a0499f9296 0x97413186749343) (w 0x176c2ef86cc9347 0x18431d85ce934b 0x20242a6881a934f 0x23342c288ae9353)))) (q (q (q (w 0xae431d49ab8f2a 0x124432e49ad8556 0x101427b49af8bba 0x108c25944f78802) (w 0x26ce1dd83e09363 0x26d61da82790729 0x34a4dbc3290725 0x18a24dcc05500b6)) (q (w 0x13fc29f49bb8c86 0x26fe1328318937b 0x11224e0c6430da9 0x177432d49c384da) (w 0x271e1da86da938b 0x1b724e4c279058d 0x1c37489cb8e5e 0xb6c33949cd8442))) (q (q (w 0x27461da86d8939f 0x1b7636f86dd000d 0x16ca36fc43d0855 0x190c36d45b38ab2) (w 0x275601684b293a7 0x1f924ebc3290721 0x1b7c25849d982de 0x9cc1ca46df896a)) (q (w 0x277629285a493b7 0xf924efc2db07c5 0xdb43bf49e185b6 0x9e440d49e386d6) (w 0xdb440149e590aa 0x135420549e78ffe 0x27ae11f82c693d3 0x1b6a4f6c57b0da9)))))) (q (q (q (q (q (w 0x17642e649ef8c82 0x18431f45cd843e 0x190436b49f180be 0x27d623384b493e7) (w 0x27de02d805d0c7d 0x199a4fcc36d07c9 0xeb41f049fb85da 0x27fe1b687ae93fb)) (q (w 0xb0a500c07f0585 0x8fc1624a0385da 0x281e08d853e940b 0x1c52504c1750ae9) (w 0x1c4238ac7010e5e 0xff422a87010e5e 0x1c462c6896088ab 0x2662397c4d90b6d))) (q (q (w 0x15e24b0c0a9015a 0xba43a84a0b88ce 0xafc1758a0d902e 0x28364828a0c941f) (w 0x21b2508c9050cc9 0x104c2a24a1386de 0x285e2848578942b 0x12d250cc6430cc9)) (q (w 0x1642584a1b883e 0x287e209840a943b 0x1e32510c58f0815 0x2b42584a23876a) (w 0x289e20984ac944b 0x102a514c50b0a81 0x8bc18f4a2b88b6 0x19cc134861c863f)))) (q (q (q (w 0x10842a3461d8cde 0x273e32089ce945b 0x102a517c4890ae9 0xd543524a318a4a) (w 0x1502519c6cb0da6 0x16345104a3581ee 0xb0a51bc5b71443 0x6c42dd4a39810a)) (q (w 0xd9c2fc86d29477 0x28fe1a48388947b 0x1b2c367826d0c35 0x290e16d86669483) (w 0x17c2522c6430cc1 0x134c0be4a478496 0x1d7e3af801482fb 0xff400389cb0e01))) (q (q (w 0x40407f80330062 0xc60e8812f0262 0xce19183271399 0x67a07fc3590d4d) (w 0x16ea080c06f078e 0x52097c5410a4a 0x139420541318446 0x1b2c2ef8a328447)) (q (w 0x16fc24785ba864f 0x257e4af82208e03 0x1b2c4e5c6930db1 0x292e2c286da9493) (w 0x102a2e5c5d90b95 0x1682020c22d0082 0x16c22cfc59f080a 0x18425a45a18996))))) (q (q (q (q (w 0x293e2848540949b 0x15d4528c52b0d11 0x119c2564a538a0a 0x103c403817d14ab) (w 0x103440885c91026 0x29662c8857494af 0x296e365826d0d9d 0x1ffc52ec0810e79)) (q (w 0x28be517857894bf 0x17d2530c3af0725 0x1a22531c443087a 0x53c1ca4a658b92) (w 0x15c4030847294cf 0x7f42784a698aea 0x101420085b70b76 0x196e24a865a94d7))) (q (q (w 0x1282536c53b0a61 0x190c3134a6f897a 0x8c220804694e3 0x19d253ac26b14e7) (w 0x56c2b24a778c0e 0x88e26f822294f3 0x29ee22881510ac9 0x19d433782b50cb5)) (q (w 0x29fe25f85b094fb 0x2a0639981bf0eb1 0x37406c801d008d 0x2a0e2c08564803b) (w 0x2a162598027131d 0x11250ec0611439 0x24141f24a8784d6 0x2a2e04f84b29513)))) (q (q (q (w 0x2a362fe84c70cc1 0x1a7411a86510c3d 0xc843464a8f8d42 0x2a4e25f84a09523) (w 0x1a40324a958106 0x2a6630585f0952f 0x16b254dc5590b59 0x69c3c34a9d8b02)) (q (w 0x1b5436b8585074e 0x2a862c086d4953f 0x2072551c58b0b59 0xff2552c6931542) (w 0xdc0a0470b8e16 0x2aa6552880c954f 0x8d432e82471531 0x2aae01785f09533))) (q (q (w 0x2a641148a8f0bde 0x10142e486890d42 0x2ab63208aa09533 0xf82557c81d0d26) (w 0x25544014ab183c2 0x2ad625b85ae9567 0x204c55bc6b90ffd 0x2aee33486ca9573)) (q (w 0x2af640183af1001 0x1e1a55fc28f1281 0x3c1484ac18b0a 0xed41c94ac3866a) (w 0x2b1e1ea87a8958b 0x2b2602b8061153d 0x127a565c6ab1035 0x54c1c94acd881e))))))) (q (q (q (q (q (q (w 0xb42a04acf876a 0x12dc2564ad18a7a 0x2b560f085ac95a7 0x298256bc6b71011) (w 0xa42564ad982b6 0x12dc2d54adb8962 0x108401284b495bb 0xf5455e4a2d945a)) (q (w 0x2b6a55ec7a912aa 0x265c1f04adf89b2 0xe8e1d1829095c3 0x18fa571cabf0669) (w 0x3c400a8ae31592 0x204454c86410a82 0x14bc35086930f9a 0x1a2440e86910a56))) (q (q (w 0x291a564cab90b92 0x291e2e48229151e 0x17bc213872f1551 0x291c32e82350c16) (w 0x1014320880b1592 0x1a843e688111532 0x2ae42e486890a56 0x15c40308982948f)) (q (w 0x1a442958a4714a6 0x2ae42e48a990d12 0x14f24c1c8110f9a 0x1b52523cad10852) (w 0x2b6c2154a8f8d26 0x12f43324a99895a 0x2b262fc86609553 0x2b8e02d8abf0521)))) (q (q (q (w 0x2b9624884950b6d 0x17c1d14ae78816 0x2ba62b8880a8747 0x17c40178abf1585) (w 0x8d4353860f0bde 0x1a24348863f069e 0x122c3298ab90b92 0x20443e689830816)) (q (w 0x2b0e0ad85629307 0x2b72575c5271481 0x140456b4add8b02 0x1cec0e687a895db) (w 0x2bc62c0856095df 0x102a573c50115cd 0x112c2b04aeb95d6 0x1e1c31f858515e7))) (q (q (w 0x201c25e85aa95eb 0xabc225863e95ef 0x2be6202865d0ac2 0x202457dc6bb0ffd) (w 0x17c412f86d295fb 0xe744a64aff8c1e 0x8d434f868b0d9e 0x18fc40887cd15fe)) (q (w 0x2c06205848b0ca6 0x1a7c20586530469 0x2bfc3678b038a4e 0xa4431f4b058b92) (w 0x18fc1d18576960f 0x102c24584950ca6 0xff21d1c5c90a0a 0x172458047058e0a))))) (q (q (q (q (w 0x260c07c88111572 0x1604557868b15f2 0x207455c85c909f2 0x2bd2557c8111306) (w 0xe741cc82bb034e 0x8d42948525073e 0x3e41a48511066a 0x2bfc5828b030d16)) (q (w 0x1574557880d15ce 0x207455c85c909f2 0x2abe3e688111306 0x17c2f882470029) (w 0x2c0c31f85770c1e 0x102c345848b092a 0x202c282850f0746 0x260c40887cd155e))) (q (q (w 0x17ba557cab90b92 0x258c57b4ac99592 0x2a9434580f90a22 0x20742c085c90aba) (w 0x17c4212824a954b 0xcd257ac61f0bde 0x2bd411587cd073a 0x26a42868a8f0d16)) (q (w 0x18fc40e8581154a 0x1f34205848b0922 0x17244c186411022 0x2a9655788171572) (w 0xbc00a846b084d 0x187c31f85ef0be2 0x109a57ac229055e 0x17bc57bc5f1005e)))) (q (q (q (w 0x2a94280893695f3 0x17da552caaf1306 0x2a7a492c5ef124a 0x3b440e868b0d26) (w 0x125424c80f701f2 0x1904408840b0a22 0x157455c85c91306 0x202c2848936953f)) (q (w 0x2a965578983154a 0x2b9e4c1881115cd 0x2a7e552880d153e 0x10142838af50cb9) (w 0x2b9c4c187cd153e 0x20442e48aa5101a 0x2aaa54fcaaf1572 0x17c11580150c3e))) (q (q (w 0x1a2c31f85770d4e 0x102c1d1848b092a 0x2a7c40585050a1e 0x20443e68aaf124a) (w 0xe8e55c85c91306 0x12c254fc6070d95 0x54235863f15c6 0x9c2594aa58b92)) (q (w 0x172455284230bee 0x2aae2388b06954b 0x24213824b0bed 0x182c11a832f1556) (w 0x2b72555c5c915f2 0x1cbc552880d1352 0x2aac40e86510f9a 0x1494405868b153e)))))) (q (q (q (q (q (w 0x141c28285010a4e 0xe8c328864f0816 0x17244c188110f9a 0x112c57843a39572) (w 0xdbc10287609307 0x158a1b7c7ff13ce 0x16042d74aa5829a 0x7340f18ab29557)) (q (w 0x2b764d98802955f 0x2004571c15b072d 0x2bd6557873a95cf 0x2a62580c03701a9) (w 0x102c0be8b0388ba 0x7cc4cb8802960b 0x16dc2df8599132f 0x16ec0f48996960f))) (q (q (w 0xff24cbcb07091e 0x11842b847098e12 0x1a441a786a6960f 0x7cc3804b098d12) (w 0x279e4f383e09617 0x2aca586c69f0d19 0x204a559c1c903c2 0x20c2504b0f9596)) (q (w 0x2c4e04184a29623 0x1cea38ac71507f9 0x73c0e68803062e 0x2c5e0bb8578962b) (w 0x241a563cac71001 0x54c2b24b19881e 0x200c1bb8ae09637 0x13c410182070ec2)))) (q (q (q (w 0x6ec2db840514d6 0xe745734ae18b76 0x200a573c32104e6 0xe4258ecabd13ce) (w 0xe745738801157a 0x2b1a573c32104e6 0x14c2563c15102a6 0x18c2384b1f8216)) (q (w 0x16da590c6370c6a 0x2c962448b23890e 0x3d400a8ad1126d 0x1a7434887cd14a6) (w 0x101403184710d12 0x2c9e20f853c8f9b 0x1f342338ae71015 0x18d43488985103a))) (q (q (w 0x1f3655c83a30b92 0x11844058ae71039 0x18d440887cd0816 0x2ae44c285c90d22) (w 0x181c33747cd8746 0x2ca61b583e495cf 0x2af40dd89e71035 0x255440185bb0d96)) (q (w 0x158c563878693cf 0x172e10f85ca9657 0x92a19cc21d0671 0x864127424b8432) (w 0x1a962ef86a4849f 0xcda2e7c21f0b9d 0x86c1484337843a 0xa4e10d82928523))))) (q (q (q (q (w 0xa5214bc21b052d 0x86412642958436 0xcd610e8334849b 0x1a9a4a3c5df128d) (w 0x176c30d46a78bbe 0x187e2ed861e8c37 0x195a32ec5dd0cb9 0x177432c46578bba)) (q (w 0x253610e894c8cb3 0x2582506c3db1419 0x14ac07f4961814a 0x9f6109827c81ff) (w 0x1162208c3f50821 0xfdc22b445987ee 0x9fe109827e88af 0x1a6a302c5d30c09))) (q (q (w 0x854195469b8bae 0x19362ea864c8657 0x90a27ec3f909f9 0x85c2e342438422) (w 0x171e08d89a0842f 0x250a4b9c20512e5 0x165c5354943842a 0x269e10f89a69343)) (q (w 0x882003c6e1000d 0x1bac11046e18dd2 0x1bae37682208dd3 0x882376c6ef0441) (w 0x1c0c1fe42218de2 0xff638383fc8ddf 0x1bba374c7310dd1 0x1cb437546ef8e62)))) (q (q (q (w 0x1bc639687048dd7 0xff2376c7250dd9 0x1c7437343fd8e4a 0x1c0e38e87088dcf) (w 0x1a37cc6ff0df1 0x86400a40078dfe 0x89e11380148433 0x5210fc21f0029)) (q (w 0x87400a421b8436 0x8961128014843b 0x5237fc7a70029 0x1fd400a47058fd6) (w 0x1c263f880148e0f 0x5238ec7850029 0x1fb400a47258ff2 0x5639c80148e5b))) (q (q (w 0x8d2006c00d0469 0x4c11a40118022 0x17441fd82168027 0x8d62ec85ce842f) (w 0x269a07fc5df01fd 0x73453f45cf80be 0x102c57688128e63 0x18d239cc8110f9a)) (q (w 0x2caa3c2c681164a 0x2b2a3d3c57b0b32 0x1e9c2db84df1482 0x1ce427c88131022) (w 0xe8c3c247eb8f9a 0x202c3f587cd0e72 0x1cec0418abc8f0b 0x12dc27083950946)))))))) (q (q (q (q (q (q (q (w 0x200414882ad0936 0x9cc02f814d0742 0x118431d858f0aee 0x18d452b8807103a) (w 0x14242308809160a 0x1f341d188110f0a 0x253239cc739080a 0x108c49286cf073a)) (q (w 0x11c410d868b0e5e 0x141429285070a4e 0x261459280630816 0x172431a88110f9a) (w 0x2b3239cc7390746 0x190c40e478588a2 0x1ce440a85fb0cc2 0x1fae40b8aeb1036))) (q (q (w 0x12dc26c8785100d 0x1ce42e586888fdb 0x1fd634e8b0e8fe3 0x1fe6408840b0fe2) (w 0x1ce440a87ed0fd5 0x204420585011012 0x1e1a3f5c4b71026 0x16da3f6c58503fe)) (q (w 0x1fe4292880b0fd6 0x1a223f5c8110816 0x102c3f585050fea 0x1fae39c85cb1022) (w 0x1fd6008800d0439 0x15823fcc4890961 0x1e9c2db49a788a2 0x204452084f909be)))) (q (q (q (w 0x202c58787f10fd6 0x295e24a86728fe3 0x29ae28880f90d15 0xed440183cd1001) (w 0x29fe3c386d90776 0x2074349857b0b32 0x202255ec7eb0fe2 0x13344038a470f0a)) (q (w 0x204c55e85b7096e 0x1ce43f588151016 0x13e43d3880a8f0b 0x28461e68a108f4f) (w 0x1b5c2b3838f0c55 0x2af61d783e2871f 0x1144508838f1001 0x133440b88070c86))) (q (q (w 0x16dc25b84e109be 0x202c3f5881d0f4e 0x13e43498739102a 0xe4a1c7c7f10f0a) (w 0x2c8c2b8478582b6 0x2c4c3d447a78b1e 0x15dc403840f035a 0x138424384cd0e76)) (q (w 0x204c38085b7096e 0x116c54c41ad8b1e 0x14240d688088fe3 0x6b63f5838f0f4e) (w 0x1a421c7c52514a1 0x29c23d3c68b0a4e 0x17423a47eb88a2 0x1ffa400c4b3095a))))) (q (q (q (q (w 0x1b2c508c81b0d5e 0x2bec404853d0bd2 0x2946292852b071e 0x2b440998a3b024d) (w 0x2bf407585bb0a82 0x2c72565c68d0a62 0x128439d808312aa 0x207424e8ae109d6)) (q (w 0x16ec0dd85b7096e 0x2b2c34e881b159b 0x1274534880b08a2 0x20442058a51102a) (w 0xcd2565c739035a 0x190c3328903079a 0x3ac40b873b103a 0x1cbc25b84db069a))) (q (q (w 0x205434685b70a62 0xad44e24ae18e72 0x2b82575c66f0cea 0x201c408840b14a2) (w 0x205a570c1ad1596 0x240a576c81514e2 0x1fb633286d50fda 0x2bb42258ae995d2)) (q (w 0x136c40b873b0c86 0x16ec397881d096e 0x201c57086930b6e 0x294440a85c31596) (w 0x1ce40d688110816 0x202c2288acc9597 0x1a7440d880714d2 0x6b4565868914a2)))) (q (q (q (w 0x1ce440a88110816 0x190c2538ae8959b 0x136c40b89250e76 0x207425b8acd0e5e) (w 0x1a4c34e85b70b76 0x294440a8acb0d12 0x1ce40d688110816 0x154408b80309597)) (q (w 0x1ffc1b787610f0e 0x279c10281ff1036 0x19942fc89030d96 0x190c22784530cc2) (w 0x1f2c402880f15da 0x205c2db84b70b76 0x16142b04031902a 0x2a7c4d08787103a))) (q (q (w 0x20544038451126e 0x1b8c34c881a86df 0x17e412c82f10d96 0x85c33086650e3e) (w 0x1f2c40780310fda 0x190c2db84b70b76 0x1cec40e8817102a 0x16dc1b7872f09b6)) (q (w 0x1404293880b1012 0x19e456584f90a0a 0x20442058a510bc2 0x29c2018c739035a) (w 0xee437142f18b86 0x113e1da8a4a86df 0x2c9a2a8c69d153d 0x108c4cc47cb8a02)))))) (q (q (q (q (q (w 0x240e2c28a7a8fdb 0x7a456089970db5 0x2c443d449978e02 0x2b1c2b24997932e) (w 0x11442bd85990f0e 0x205c321899693cf 0x12dc27084df0e76 0xc422889e70b6e)) (q (w 0x2bf239cc739102a 0x13342db848912c6 0x265e54285f4899b 0x6b439c84cd100d) (w 0x130458841ad8062 0x1ce602d8294899b 0x1c624f3c3bb07c5 0x344cc4719800e))) (q (q (w 0x1a32525c0110026 0x8dc2fa4a5189f2 0x5fe005817e950b 0x29f20d6c1ad1039) (w 0x277c33a4ac18c0e 0x121c2b849df8c0e 0x2b1e2c785b70a12 0xc40d6880b15fa)) (q (w 0x6b64e088148063 0x1ffa565c67f0ac5 0x2b8640c8acd8d6a 0x19043394ae98062) (w 0x2c1616d86db15f7 0x2b3a587c1530ac5 0x54c1da86d91596 0x2c761dd86d89597)))) (q (q (q (w 0x18fc591c2af0cb9 0x2412596c6351657 0x9c10c4b2f83fa 0x193438187229663) (w 0x1744cc42a5854a 0x1c8e23385768c9b 0x150456880ef1331 0x2cce2b8857500c2)) (q (w 0xd9c1f24b3589fe 0x287456d8998966f 0x190c36b456f8ade 0x2cee228849e9673) (w 0x257a59ec58513a1 0x1b3a324c64b0c92 0x1acc404464b966e 0x2cb62338b2c967f))) (q (q (w 0x2b2a5a0c6930d9d 0x2a244014acb8b0a 0x5442c285629513 0x694074810e9687) (w 0xa42a34b458352 0x292e4088a4a968f 0x18d238ac71509f9 0x6c2084b4995e6)) (q (w 0x2d2e08f85408037 0x2d225a6c4f90ac1 0x2d263e685c909f2 0x14f25a7c26f0291) (w 0x14525a8c40d09f2 0x2d4e2a2853d01e6 0x18242f74b558832 0x13e42b14b578832))))) (q (q (q (q (w 0x2d6e015824a96b3 0x15125aec4190bdd 0x17245ab4b5f8832 0x38e07184fc96c3) (w 0x2d8e21f843d0cdd 0x2d9633984430ce1 0x15825b3c11f0a89 0x127a071ca8301c6)) (q (w 0x38a00dc4a10036 0x1b5432283fd0e2e 0x38e2288805101e 0x19d21fec4251269) (w 0x17245844645862e 0x2da62e486348e2f 0x204420585050f99 0x1ea40b0857496d7))) (q (q (w 0x193c230863496db 0x142c0b4899896df 0x425b8c5710aee 0x123406a4b73878a) (w 0x2dde000841096eb 0xfca599c5091665 0x1b8c3904b79862e 0x2dee2308b6a8e43)) (q (w 0x1b625bec4190a79 0x73c1f04b7f875e 0x1c5c20087cc9703 0x2df43e64b839022) (w 0x2e1e1558290970b 0x19725c4c169142d 0x18fc1d182af07fe 0xcd25c5c5c916d2)))) (q (q (q (w 0x10fc2f84b8d869e 0x12f42d84b8f8bee 0x2e4e1b383e09723 0x2c825cac3590d4d) (w 0x2e5e2e48b690912 0x16da5ccc4250a89 0x5344b24b9b8446 0x14425cec5750d1a)) (q (w 0x1b625cfc471001e 0xbd41ef46c58d8a 0x1a6434b864906ea 0x2ba21bac6db0db2) (w 0x2d4a34bc5b709ca 0x2d5234cc401087a 0x18245754b558802 0x13e45a14ba187fe))) (q (q (w 0x2e9622884a09747 0x28ca5d3c58b0b5d 0x28ca5d4c4010c26 0x164c2054bab8802) (w 0x12545914bad8b2a 0x277a591c6350c7e 0x1bdc13e49df956a 0x4945cc427d8dd6)) (q (w 0x2ec60928544975f 0x92a5d9c4bd0b5d 0x2ed62f885ef005e 0x12dc25e8ac1102d) (w 0x2bfc5da4bb79022 0x2eee32786349773 0xa425dec6130815 0x18d431f865300be))))))) (q (q (q (q (q (q (w 0x2f0630685ee977f 0x28ca5aec60d16b9 0x181c54f8bc38a56 0x2f1e327866e978b) (w 0x1b4a5e4c2651495 0x181c5dc4bcb870a 0x2f3e0b28574979b 0x2dc423189990a16)) (q (w 0xac12f824a97a3 0x1b4c5e9c5450be6 0x28ca5ebc41917ab 0x1a925ecc4010886) (w 0x78c2d74bdb86b2 0x2f7e154831897bb 0x29125f0c40115d1 0x88c5e34be3897a))) (q (q (w 0x18341d18b48978f 0x14f21d1c81d0b02 0x2ae23e6c7cd087e 0xe8e5088ae10746) (w 0x204c5a4c5c91771 0xe8c3ff86b917cb 0x1f321d1cae11422 0x2dec5c547cd8a12)) (q (w 0x1adc40986070c1a 0x2ae23e6c7cd1012 0x1a425bdc509170a 0x1adc5f24b858a1e) (w 0x1f345bd8be59012 0x203450883a31016 0x2b5440143a395c2 0x12fc40b873b0c8a)))) (q (q (q (w 0x1f362d584b7097a 0x2dee32a830f0ced 0x291a5f3c3af13bd 0x184c2c08b4d093a) (w 0x28445f188170c0e 0x2fa62fc881508a2 0x292a5f5c5811381 0x2bac33783870caa)) (q (w 0x16ac3e684b70ec2 0x1f3640e85811422 0x19e42ab855301c5 0x1cea071c58115c2) (w 0x12dc25f8aeb16f6 0x2d2c3d481cf0b5e 0x2ed452588030d02 0x38c3b08387070a))) (q (q (w 0x14cc2c088130f9a 0x2fac40b86d30d3e 0x20745f486cb0d26 0x2adc5088ae1102a) (w 0x38e1d1880d15fa 0xd2407a839f0669 0x125424585708f9b 0x181c52288169007)) (q (w 0x17e421f8a47176e 0x14f440e8815093a 0x15ec54786ca9497 0x2a3e40e86431666) (w 0x2b0455bc48f0815 0x1b2c34e8ab90832 0x14f45258a8f102e 0x20544088b330a12))))) (q (q (q (q (w 0x202c5088ae115fa 0x38e40683a301c6 0xe8e34f832f0d19 0x2f22525c07301a5) (w 0x2a3e33786750ca2 0x16fc2d181ff165d 0x29ac3444b2f8b6e 0x1574597866694d7)) (q (w 0x110c2fc83ff17c2 0x2cbe57080e30062 0x2cbc40588ff15ad 0xc43068813087e) (w 0x2b5e5088ae101c6 0x16dc2df81fd0b45 0x81c56e878696f7 0x1cec2df81bb03fa))) (q (q (w 0x1b3c1b38ad70982 0x38c0188443103a 0x1cea56bca1115c2 0x157459784c116f6) (w 0xc422183ff17c2 0x29fa56ecae101c6 0x2b7440585b70b22 0x110c40e8ad70d26)) (q (w 0x29fe57080e30062 0xf9256bc5c916b9 0x2b5c55c4add8376 0x28440718ae10062) (w 0x6b45088ae117ca 0x29fc3658693103a 0x7fc54441ad9422 0x2a3c5754a7f8376)))) (q (q (q (w 0x184c36586d30d3e 0x20440d688170446 0x2b8401883ff17c2 0x16da0d6ca1101c6) (w 0x2b840188a898886 0x139c53f4a8f81c6 0x1b4c1b385b70b76 0x1e1c2bd8a11151e)) (q (w 0x2b8407180310b0a 0x28460d6881d1016 0x205c5088b3315f9 0x2b840d6857b0d2e) (w 0x107c2f740e381c6 0x13e0278454835b 0xa4222ac45d0815 0x1a8c3674697855e))) (q (q (w 0x108449385449423 0x29fe04a84b4924f 0x2662547c5270815 0x248a597c09b012a) (w 0x1b2a5bdc52b0a4e 0x2dec55d4bb78886 0x249c32684b29577 0x15da326c41f12c6)) (q (w 0x3cc2a24bc9975a 0x1936593841f0c9a 0x2f96200841316a5 0x18fc5f4c05b0961) (w 0x10542564beb88d6 0x2eee22e8bba97db 0x248c2bb80f70add 0x41407d456f88ce)))))) (q (q (q (q (q (w 0x2fbe34a86d8820b 0x2fc617782f50dc5 0x102a5f9c44b0961 0x1ca434d4bf58a0e) (w 0x1f2c20547038e06 0x193439d84d109ae 0x2e2a394c811155e 0x1ca42d74b8b88ce)) (q (w 0x201c57e864d096e 0x147c381472981c6 0x10fc2564347868e 0x2fe623584b097ef) (w 0x1a225fdcb2f1332 0x2ffe2808bfd8d3a 0xd1e36d83470da9 0x135c259841717f5))) (q (q (w 0x4640a14bfb965e 0x13445b54c018206 0x119c5978bfb0962 0x143c0ba857896d7) (w 0x20343948ab897f7 0x117448a472995c2 0x2ae6245866e922b 0x27a2601c45d0959)) (q (w 0x184c57549e9899e 0x301e20584d5180b 0x1502604c4d5144d 0x181c5a44c0b8a1a) (w 0x2c0e1ff8b029693 0x19d2606c0f11299 0xd2c19a4c0f84ca 0x2ae655c8aea9823)))) (q (q (q (w 0x13a609c4891461 0x17145768629151a 0x190c0718805101e 0x6b2027c815102e) (w 0x206c40985c58c0e 0x2cb240dc6a90d62 0x945cc85cd177e 0x2dc40b58421096a)) (q (w 0x102a5b8c4670aee 0x17dc221802b17a2 0x6b459a864d0a8a 0x8d40278813083e) (w 0x161c2bd881116e2 0x202c2c587870b12 0x2034394881d0b02 0x2cfc40c80e3100e))) (q (q (w 0x16c4406404f9032 0x1ca42bd856f096e 0xa42326c0e3100e 0x173431a863f0ca2) (w 0x2dec32689a9153e 0x102c0b5816909fe 0x119c26784d50aee 0x15ec408856f1246)) (q (w 0x1604405858b0f0e 0x38c403880d0e52 0x201c40d88088adf 0x15bc11a86b301c6) (w 0x13e40e8819009e 0x202c027857b1665 0x2034394881d0b02 0x143c5e7404f95fa))))) (q (q (q (q (w 0x15140798b268adf 0x9742fa464d883e 0x26a61c386d29037 0x10545e04b338c1e) (w 0x2cfe12e824a966b 0x12ca5b8c4910815 0x11a43f64b7b882e 0x2b223f6c4b10966)) (q (w 0x112c2538aed0b86 0x135c20585050ae2 0x1cec59787ed09a2 0x13c2d48811155e) (w 0x15ec2c587870ade 0x202c5c588150c86 0x2b8440687290b02 0x207440b80e3100e))) (q (q (w 0x2cbc4b08aee9593 0x2b2426e8af492c3 0x2b842b789610fda 0x1604405858b0f0e) (w 0x13c394857b103a 0x1fb60718807101a 0xb4205810b0285 0x116c4cc84170046)) (q (w 0x204425884b308d2 0x258455987610376 0x162c3c38ae10ade 0x15ec40e85811016) (w 0x201c406804f0e52 0x1be417c4ab381c6 0x18ac2ff870b0536 0x73c3308665151a)))) (q (q (q (w 0x15d422581610f52 0x102c32185050ae2 0x2dac26884d7102a 0x201440788110e76) (w 0x13c2c485870b52 0x162c3c38ae10ade 0x160440580e3100e 0x1ca42bd880d103a)) (q (w 0x13c55788171566 0xa6e3f68813101a 0x36c2828b1516d9 0x266420b80230816) (w 0x12c4259846908b6 0x6ec408829b09ba 0x15bc4b08aaf0e76 0x38c403857b15c2))) (q (q (w 0x1604405858b0f0e 0x20340278729103a 0xa6e0be85be809f 0x2044071880717c2) (w 0x105e02781fd05f3 0x16a6209850d0a79 0x13a2ffc17d0b6d 0x249c4c742f985f2)) (q (w 0x18344cb46f98826 0x1adc49b8813082a 0xbe40f486f91012 0x13c5f0817d15d2) (w 0x105c40880e3100e 0x105e2b4853c85f3 0x2f840be8413095a 0x2ba440880e3100e))))))))) (q (q (q (q (q (q (q (q (w 0x168c2db4729809e 0x38c4038be102fa 0xc41ff82f91022 0x1ca40278acd1032) (w 0x20445f0817d0b6e 0x2bf402780e3100e 0x38e209853c809f 0x14ac20542f98a12)) (q (w 0x1cee1f785be8e53 0x1b4a3c3c3ed0da5 0x162c36c47ed8706 0x203e2468078901b) (w 0x1972408c5c91249 0x862409c6a7045e 0x151240ac02b01e6 0x107c47448178842))) (q (q (w 0x14841a1481d9276 0x61412b82a30902 0x5743e842a3830e 0x120613982c28687) (w 0x20e2290c6431065 0xbac363437786ee 0x24de08f8762924b 0x2a724b0c5830b5d)) (q (w 0x156449b49978ab2 0x24de2d3883912e2 0x20ea4ccc5c90c7d 0x180c3244aaf8776) (w 0x57c1a146018c02 0x180e2a785b08687 0x20a2324c2f707c5 0x2e4441a4ab388ce)))) (q (q (q (w 0x2b3604782c29593 0xf8a570ca9b0ec5 0x5640034ae985d6 0xd1436c4aed82aa) (w 0x102a577c3b707c2 0x16dc57ac5990b2e 0x29d413786d295fb 0x443e84a7594e6)) (q (w 0x1e2258ac82f0026 0x2c52557c599155e 0xf5c3d54b15801a 0x2dae1748abc965f) (w 0x29c25a4b6d83c6 0x15dc07b85709717 0x2f0612285f0977f 0x11d25e7c0ad0965))) (q (q (w 0x20bc58a4bd1890e 0x2f8626d85bc962b 0x35406c826714e5 0xf1c1e28b14982b) (w 0x69407481a8982f 0x9bc223801c81d3 0x98c1264c1981ba 0x26c04a87d09837)) (q (w 0x2da42e48b2a983b 0x1f444a08b849657 0xcbc34f868a970b 0x1b0e36186d4983f) (w 0x6840d182b700f1 0x308e0a989b49843 0x1f42612c4510ac9 0x2c52613c0ef143a))))) (q (q (q (q (w 0x102a614c37b0702 0x3bc2a04c2b882a 0x30be0ec8782985b 0x1e0a618c0af0961) (w 0x9e43144c33876a 0x108404d84b2986b 0x30e611b82c4986f 0x2faa5e1cbc30d95)) (q (w 0xbdc3334c3b8922 0x14f440a8544987b 0x18b2620c5f7187f 0xabc4e24c4384f2) (w 0x311e24384ee988b 0x872624c1250fc9 0x149455b4c4b81e2 0x1a22626c5790aee))) (q (q (w 0x12ca627c691171a 0x191c36b4bd197a2 0x314e284869098a3 0x1424344834f0d21) (w 0x315419a869098ab 0xbdc55e4c578a12 0x316e239857298b3 0x317609281230fc5)) (q (w 0x17bc2fb82630495 0x318620f854498bf 0x2442631c1e10edd 0x40c0a2491183ae) (w 0x27660b989d898cb 0x1972633c4430da5 0x1a5c31a4c69892a 0x48c3af46978c7e)))) (q (q (q (w 0x107c2fb4c6b8eda 0x12c421e8c4c98db 0x10642054c6f896a 0x31ce20f8c5e98e3) (w 0x8ee120823b1399 0x198a120c2ed0e7d 0x31d636989cd8bf2 0x234263bc2eb1651)) (q (w 0x31e62ec85db035a 0x151263dc41f0be9 0xd9c3674c7d887e 0x9c01485f698ff) (w 0x2400781289903 0x2fce25b8bf29907 0x230a289c5250a25 0x181c2f84c85847e))) (q (q (w 0xc8c1d88390990f 0x32262cb817c8647 0x32362dd8c8b8b7e 0xf8a647c4db0b7d) (w 0x243c3a34c9185d2 0x180630086649927 0x19ba64ac43f0855 0x122c31f4c978c26)) (q (w 0x130461e4c998c6e 0x2140478736987b 0x1ecc04087429937 0x12f43a14c9b9936) (w 0x20aa64ec6670996 0xeec5744c85990a 0x32861dd8794993f 0x21843d781cd0e81)))))) (q (q (q (q (q (w 0x329632886369947 0x329e41486bb1135 0x198441a86bb1315 0x320421184b3096e) (w 0x17842fc846b043a 0x242138c5e9953 0x14141e98ca908e2 0x3294520840b17fe)) (q (w 0x18dc320863f1932 0xd243fa894d050a 0x1b2c2ed8a5b0d9e 0x32a6345868901f2) (w 0x1efc3d98b190f71 0x328a655c7b50f86 0x32b60dd80dd127e 0x2392657ca0d07c9))) (q (q (w 0xf9417588a70d6e 0x32c6656804f06ce 0x216c42e8b1910c1 0x32ac658886910ca) (w 0xf541e983cd0b6e 0x25345358b2d0ad2 0x112c345868901f2 0x21844828c9c9633)) (q (w 0x32766568caf10d2 0x1eac655c6b90f7d 0x37437c8c9d195b 0x31f41c481390b7e) (w 0xd9c1ea83d3079a 0x2c6422184470bf2 0x100430684470886 0x18dc15d82b51952)))) (q (q (q (w 0xa146528c990c7e 0x1b3c1a487f5129a 0x3e436585db14b6 0x216a37cc68b0d12) (w 0x198433184bd05d6 0x327622186d09633 0x32a642d808f0f5d 0x212c008800d0fa9)) (q (w 0x149428a4caf8026 0x4437f4cb18ad6 0x1ef400987bd001a 0x4400987d89967) (w 0x251a65ac863001a 0x271265bc68b0f4e 0x19c433a8cb98922 0x32f625f85ae9977))) (q (q (w 0x5b60b681710fb1 0x17c20b8c5c90bed 0x14942884cbf8b92 0x330e01d81429983) (w 0x331625f84cb1125 0x331e2c085830f45 0x332645e85590edd 0x11ca665c2230ce9)) (q (w 0x32666c579145e 0x22fa667c37d0706 0x331e66387930b16 0x33462dd87010b45) (w 0x2aaa669c69d02f9 0x1a4c5284cd58996 0xffc20085a294a3 0x26ae66389aa99af))))) (q (q (q (q (w 0x49a663c6430f81 0x102a66cc54115a2 0x32ca66dc4e109ce 0xa046524cdd855e) (w 0x33860b4857699bf 0x12dc2df4ce388da 0xffc27a4ce58376 0x101427744f389e6)) (q (w 0x339e35d87aa89eb 0x33a604a809b0dfd 0x1a2a675c38f0b6d 0x50a676c3550692) (w 0x33c61008cef807e 0x2e82679c2070b7d 0xd267ac4010446 0x16c4251843b0032))) (q (q (w 0x19c200cc4bf0176 0x17a429e40358c0e 0x10ee03081788177 0x1efa67bc4e90815) (w 0x2c2144cf98c0e 0x1be267dc51516a6 0x16043db4cfd8b92 0xcd4007869699ff)) (q (w 0x1a7c55f8cb3048a 0x34062e486890d22 0x1a7c681caff1965 0x172461d4d058b92) (w 0x11ac595846b16d2 0x1a2c54f80f90dfe 0x30ee21185c91a0a 0x2da437f845d17e9)))) (q (q (q (w 0x1ef461d82af050e 0x1bfa5fac4150846 0x3264235840b0a0e 0x17243de8bf50c7e) (w 0x17c25fac4150846 0x34046598c3b8c1e 0x326422e8b690ca6 0x1a2434e869f0816)) (q (w 0x108c2e487bd17ea 0xe9c0d34bf5882a 0x107c5fa89769a0b 0x69e0d38c3292ef) (w 0x2fd6213800b0a21 0x30ce212850d0dfd 0x2fd6205846117e9 0x2e7c287846d0dfd))) (q (q (w 0x18fc1578d02973f 0xffc20e8b9f16d2 0x1a7c34e89770b92 0x183c66e4d0792f2) (w 0x2fd457c8c9916d2 0x1ef46198d070816 0x1a7c34e89770b92 0xbc6804af992f2)) (q (w 0xabc659860f0be2 0x2fd64bc85c916d2 0x10342db89070f71 0x122c57387c30f66) (w 0x2fd422584870912 0x25dc3de840b1932 0x17244bc869f0d3a 0x1b5c2bd81a697eb))))))) (q (q (q (q (q (q (w 0x190415d82b90daa 0x8a45da82810c6e 0x3ac3d68d030b92 0x107437f894101ea) (w 0x2be43488bf50c1a 0x25e42e486930d3e 0x3e419a41a78f92 0x17240d386f8883b)) (q (w 0xf4c5dc41a792f2 0x3264205860d15f3 0x1a7434f8335157e 0x3c00485c90f7a) (w 0x172437c8979034e 0x10645cf4bf592f2 0x1ef431f8c990816 0x1a440d3800912ee))) (q (q (w 0x25de2e48bf50f4e 0x1a7c4bb82871a05 0x25e40d38bf50d16 0x182420541a78b92) (w 0xffc59542878c9e 0x317a4bbc2870c3e 0x69c2e48009051a 0x3e412486fe973f)) (q (w 0x307c344868b0522 0x9241484bf58d3e 0x1a2c07c832f0dfe 0x1a844bb4c338d12) (w 0x18c46598bf51866 0x17dc13187bd055e 0x2e7c0d3891d0b92 0x8bc5fa897892ef)))) (q (q (q (w 0x2e7c0d385c90bee 0x30ce0058c5e97eb 0x32cc14085270a22 0x17dc48e826317ea) (w 0x118461f85c9034e 0x1e9c353860d0816 0x2e7c3de841d0d16 0x32cc142897716d2)) (q (w 0x17242fb826317ea 0xcd220ec1a7123a 0x107434849779866 0x32cc140828512ee) (w 0x17242fb826317ea 0xcd220ec1a7123a 0x198a4bbc22f07a6 0x320406b873705da))) (q (q (w 0x1a2c4bb87a918be 0x100422184470d4e 0x17dc13185f90c3e 0x1f0c32081a7123a) (w 0x197415d82b5045e 0x172420e86371932 0x102c34e86f88f53 0x32640d3891d0c1a)) (q (w 0x1ea43de85c9083a 0x1ea430389788f53 0x1e9a3d4c1a7123a 0x32941438cb30662) (w 0x24742fb82630f7a 0x172420e8637034e 0x1a7440849778f52 0x18342054b9f8802))))) (q (q (q (q (w 0x1a245cf8b0917eb 0x69c48e87bd01f2 0x1ea42e4841d1932 0x183440947a992ee) (w 0x1ea434587a70816 0x107431b8c9912ee 0x1ef42e481a7123a 0x10760308180834f)) (q (w 0x1f1a3d4c4670961 0x2ca22a6c54d0da6 0x110c30f481383c2 0x16ec221872892ef) (w 0xce25cfc5bf0e02 0xce61a7868501f2 0x30ce200840509e1 0x291a66ec45111e1))) (q (q (w 0x1de2680c53d087e 0x112681c8c50a9e 0xf146594d07888a 0x18043334d09878e) (w 0xc4c1868cb28c03 0x25e435c8cf89a17 0x3c45c64cf98f56 0x1e9c28085410d12)) (q (w 0xe0c1be8cb2971b 0x343e0d387c49a1b 0x185465d4d118f7e 0x345617b86649a27) (w 0x345e29e843f0da5 0x1ee268cc4410089 0x24fe49f873703c6 0x309a68dc0cd0295)))) (q (q (q (w 0x5140a5801f01a2 0x34761f98d1b033e 0x347e189830d1629 0x354412848d0961) (w 0x1ffc03f808f14be 0xc4453984b29a43 0x23c52f8d21104a 0xf3c3ff83ef00fe)) (q (w 0x2092690c3d10f56 0x20da691c835097a 0x9cc31d4d25930a 0x13444124d279066) (w 0x34a63ff808f14be 0x19b441a84b70ccd 0xfac36985f905b6 0x1cf426586669a57))) (q (q (w 0x1a8c58a830b1a5b 0xb6c6964d2f85b6 0x2fac1484d31906a 0x190c41288330c6e) (w 0x17343338663097a 0x2c5434f883b0cba 0x2fae41a83cf079a 0x2fac698c30b1a61)) (q (w 0x20d4697840b0c1a 0x17e436782db105e 0x20ac1f586d304d2 0x2fae1f78d2b0b7e) (w 0x347c30986a30815 0x1b4c367882f17d6 0x1ac441b4beb87d6 0x347c303869f1062)))))) (q (q (q (q (q (w 0x20cc20f8c029a5f 0x12f43218827104a 0x20dc33386630d66 0x17e416d869f1076) (w 0x9a45f583ff0c36 0x16fc4158d2f106a 0x1b3c36983ef1a56 0x34c458a4beb87d6)) (q (w 0x20ac6978beb1807 0x17e41348d2b0b7e 0xfac1f786cf0da6 0x300e68f8c0297d7) (w 0xb6c60183111a59 0x20da601cd1f106a 0x190441989850d52 0xb0c332827304f2))) (q (q (w 0x1ffc52f873d0996 0xc2c1888b149a57 0x34ac2fd88309a5b 0x347c41a82db1806) (w 0x16442dd4c039a5a 0x23a43208d249a57 0x1e241da86db17de 0x15ec41c85911076)) (q (w 0x112c4cc88e89a4b 0x56c3548565106e 0x20e42bd8d251052 0x9cc13c88330b76) (w 0xb6c601882b0586 0x1ffc1e6881f07de 0x1eac52f8beb1072 0x300e69683cf07a2)))) (q (q (q (w 0x349624384910c75 0x344697c01f0089 0xc72698c14b028a 0xe4a699c22319b6) (w 0x34de1da8d35829e 0xd7441d87890642 0x34cc295852d0b2e 0xfac1e7882f0e76)) (q (w 0x8ac1e6881f07d2 0xf443d58c03045e 0x16ce0e485b28e77 0x14b42d98d310ec5) (w 0x34c625b857b0802 0x2092699c1090295 0x16cc3b14d39811e 0x102c2d284451a66))) (q (q (w 0x8ac41c83eb1a62 0xfbc1e887ab1806 0x2fac39d882b0af6 0x16ce247882f096e) (w 0x12fc41a83170e79 0x2092698c5af1766 0x13e429e8d31103a 0x15ec2d689710ac6)) (q (w 0x34ee5f5873b1056 0x3f4190869306b9 0xed40c283930db2 0x2eb43c4883b01fb) (w 0xfac4178d3b1052 0x300c1e6881f07d2 0x3cc60e435d8af6 0x12cc29e8545131e))))) (q (q (q (q (w 0x25c44128413124e 0xf441e785ad1a62 0x2fac39d882b0af6 0xd761ae85b38b66) (w 0x20a43c485b31759 0x20bc1ae815b029e 0xf443d583cd103e 0x16ce01f8d3286bb)) (q (w 0x18fc41b85c911d1 0x114402f88330d52 0x3bc53c841d0302 0x16cc5d68829028a) (w 0x347468d8825033e 0x1cf43b187890212 0xd740e681c90386 0x20bc2bd873b1056))) (q (q (w 0xf3440f83e907d6 0x1eac6018beb1072 0x34ba1aec3ef07a2 0x34cc0d481451a36) (w 0x30c22d9c22b0212 0x1cee1e883cf15b6 0x3a40868a2b0839 0x287439d880f0352)) (q (w 0x20bc39e8731104a 0x8bc1e887ab079a 0x20ca515c5bd1056 0x20dc5da82790b92) (w 0x348435488e90586 0xb6c417810d0816 0x8ac30f83cd103e 0x1d8c2ac8a2b062e)))) (q (q (q (w 0x2fac2de88391056 0xfbc1f48c0306ba 0x14c2618c3cf0ffe 0x24ec41b85010d42) (w 0x1d420588390d52 0x20bc5158c310352 0x300c2d987630ab2 0x16f441583eb07d2)) (q (w 0x2fac41c83ef06ba 0x1cf439888248d43 0x123403a80710e76 0x68c0d2810d0816) (w 0x16cc3b185590d42 0x20e41f483eb105e 0x20ac1e887ab1806 0x2fac1f7835d0b7a))) (q (q (w 0x3f62c580fc8b67 0x300c1f483eb1076 0x70c1e6881f029e 0x16f441583d10f56) (w 0x3f2350c3ef06ba 0x1e2441d81c3029e 0x207c1f483eb0b66 0xf443d58c03079a)) (q (w 0xfbc1ae85bd1056 0x16ce40e84b281fb 0x7242d98b911049 0x346c41a87630ab2) (w 0x14c03c8317017e 0x1a843c481a30352 0x8bc41c83e907d6 0x20ac1e887ab1806)))))))) (q (q (q (q (q (q (q (w 0x2fac1f7835d0b7a 0x2b2203cc0fd07fe 0x2fe398873d062e 0x20dc304891d1741) (w 0xc7435488e9103a 0x2fc41285b3183a 0x3f4117822b079e 0x2fac41c8559020e)) (q (w 0x1e2408487630392 0x20ac03c8c030d42 0x1eac1f7835d0b7a 0x112c693407987a2) (w 0xb0c250864104f2 0xb6c18b88350cca 0x1e425b83cd103e 0x1eac1e787ff011e))) (q (q (w 0x16ec41540bf87a2 0x3f61e887ab039a 0x1aa4474891d106d 0x12dc41c8b13081a) (w 0x24f441941078e7a 0x2fc18e866d020e 0xf3c3ff82db011e 0x8ac5f583cd103e)) (q (w 0xf443d58c03045e 0x20742fa40bf80f2 0x19b4162823711d2 0xf3c3ff82db063a) (w 0x300c117822b17d6 0x41e05f882500f2 0x102c28c86011075 0x135c268835d906a)))) (q (q (q (w 0x208c4178107062e 0x20e416d882d0f9e 0x12dc601833b17d6 0x41e05f882500f2) (w 0x34a418b84d706b9 0x2fc412810714be 0x300c19d8079096e 0xf443d58beb1072)) (q (w 0x1f3c411882f079e 0x16ea03cc2db105a 0xf8a05fc6cf0a56 0x67a083c3ad03b6) (w 0x34cc0a183510366 0x4743e8435d8212 0x14ac5ed43eb8232 0x16ce07b8cb08ab3))) (q (q (w 0x196a2dec057101d 0x24fc65146018bba 0x1a8604f8ce88cb7 0x173a398c0130fe9) (w 0x100c5d445cf8bb2 0xa1e2ee82868e77 0x1c523fac99d1611 0x175c38143f987f2)) (q (w 0x1c562ed8b9e8e07 0x344a407c1db1545 0x7941ae481d8452 0x1fc61ff87f086bb) (w 0x2d211dc2110475 0x1e8a059c0b30012 0x32ba05ac8cd0386 0x1a9c345493f9096))))) (q (q (q (q (w 0x945a34a2b8f4e 0x2400581789593 0x24742e48af69613 0x5fe004817e95ef) (w 0x306a5a3c46718dd 0x1d5a2f6c02f0bda 0x2fba5cfc899097e 0x121c2384ba9876a)) (q (w 0x300e2ee8b2097d7 0x306e2ed85dd0ce1 0x187a618c1d50f19 0x1cda651c5f1171e) (w 0x274a657c7b9040e 0x18c1484cb18b0a 0xa42674c6370c6a 0x26145b480630552))) (q (q (w 0x181639086049a27 0x2222390c3590d99 0x1bfa68dc7490982 0x197268ec0ab014e) (w 0x1c92690c6371932 0x237c00680110026 0x2423586de9a4f 0x34be22380469a53)) (q (w 0x26260a885851311 0x87a698c4c11431 0x176400680110026 0x34f600982189a77) (w 0x225269fc5270d49 0x23b26a0c7530982 0x22e4449879d1206 0x22f26a1c7c311ee)))) (q (q (q (w 0x2fda6a2c7a10b0a 0x274a5fbc61b0886 0x14243444d478b02 0x352e2848ad09a93) (w 0x15da6a6c58b1765 0xeec4e94d4f82d6 0x354e2368b169aa3 0x1b3a634cc690c75)) (q (w 0xbb439b4d559396 0x158c52886d89aaf 0x2a662338a9894a3 0x1f146acc1a70f81) (w 0xe0c30786d29ab7 0x190c34a86d69abb 0x17c0318a169abf 0x14cc0928c6a9ac3))) (q (q (w 0x44009875e98d7 0x358e3ba800d0eea 0x4c008800d0e59 0x3410d4d6591a6) (w 0x343ed4d678026 0x35a644680130022 0x2ed26b5c14f0f25 0x2041624d6d8c0e)) (q (w 0x9e40a7879a9adf 0x18aa6b8c3910726 0x1144457462b84f2 0x56c6b54d739112) (w 0x35d62288a789ad7 0x2252518ca3115a1 0x1ae44734d77810a 0x45c089876c91cf)))))) (q (q (q (q (q (w 0x207c13c88328227 0x211c54d8764822f 0x4c00687e49537 0x56c3c14d798022) (w 0x4544134d7b82a6 0x1d22089c1130ec6 0x5208ac1c50392 0x23046bc4d7d8022)) (q (w 0x4c00687049183 0x24326bcc8d10022 0x137433a4d7f84f2 0x360e21f88fe9b03) (w 0x34026c2c43d11fd 0x17a4078821d08d2 0xe3c6a588ff0d1a 0x285c6c1840b0a56))) (q (q (w 0x14242ba8a2f149e 0x362662585409b0f 0xf826c5c2eb07bd 0x19726c6c36b038e) (w 0x48410d4d8f8932 0xdfc0934d918236 0xb126c9c00f0012 0x1d42cd4d95811e)) (q (w 0x1b4a6cbc1a3033e 0x1aec4544d998c0e 0x1c543694d9b8d6a 0x36760f687158d9e) (w 0x367e2ef85db0d95 0x3686507890510d1 0x24f4419823f11c5 0x99418d4da3858a)))) (q (q (q (w 0x369e00783349b4b 0x36406a82670635 0x36ae07885409b53 0x16fa207c40f0945) (w 0xad406c4dad83da 0x2043da4daf8576 0xdbe1db836e9b63 0x1c2a6d9cbf10e55)) (q (w 0x1a6a6dac5890b0e 0x18fa6d9c3451b66 0x10e42d84db788da 0x16aa6dcc4c70cc2) (w 0x58c4ab46c38d86 0x36f6034819e9b77 0x228a391c16b0e45 0x36fe35c8d9b0b92))) (q (q (w 0x26c2504c50f1411 0x59c10f409b8136 0x226c2b787909b83 0x370e2bd85810b16) (w 0x2b6a6e2c467177d 0x1afc1f04dc788ce 0x56436e4dc98db2 0x1b7616d8abc82b3)) (q (w 0x22a26e5c6070d99 0x22ac1f049d793ae 0x373642e81cf075e 0x172461dc2451875) (w 0x374635c88a29b9f 0x374e34f87df1b9e 0x37564138d8d0ed9 0x22944138dbf0d15))))) (q (q (q (q (w 0x375c6e9893a9baf 0x275c4528281104e 0x9cc42e83af104e 0x1b6c4e783e28503) (w 0xd41578cba939f 0x374e2f088a71316 0x37344dd8a9f114d 0x13ac3394dcd84e6)) (q (w 0x72c32087451baf 0x9cc16583e10c52 0xebc4dd88a70b86 0x22aa6ecc5c304e6) (w 0x376445383671b96 0x21746e6889d1376 0x172c2e182730f6a 0x210c140868b0c42))) (q (q (w 0xc1417f87de9b9b 0x228c59c88a71ba6 0x1a4c49d86b90d3e 0x21741d788271b9a) (w 0x275c42182810c42 0x21741d7882704e6 0x117431d42819086 0x1a4c4f949d78c9e)) (q (w 0x24ec6df86f90c6e 0x229442e83af104e 0x2ce65a086d68c6f 0x18de31b8d9b104d) (w 0x16fc2dd859719b5 0x37363a287911683 0xf840dd81cb0382 0xebc4508b81113a)))) (q (q (q (w 0x37444134dd38f6a 0x376e0e58c589bb3 0x2ce26eec4510c4d 0xebc6cc88a70c86) (w 0x37646e988ab06ce 0x210c140863710ba 0x7046e6889c8503 0x22840dd81cf0396)) (q (w 0x37361af83928c6f 0x374e34887a70a21 0x15926efc36d129d 0xa026f0c6db0c4a) (w 0x1544111428187ae 0x37960ff85ba9bc7 0x1b3a6f3cd350f21 0x32c26f4c69f06fa))) (q (q (w 0xf3c1404cb1876a 0x2e8626a8ba08503 0x514699801f0255 0x7e198834d0692) (w 0x29840ad8d2b1135 0xd3632488a68693 0x15d44a683391b95 0x210c5f3857b1b86)) (q (w 0x24ec35c88a3069a 0x29840a6815b1136 0x7e40fa889d0e8a 0xebc1408321104e) (w 0x375219cc1bb1086 0xce46f3434d875e 0xebc1408321069a 0xce642187b510ba))))))) (q (q (q (q (q (q (w 0xcd2530c5510815 0x210c5f38dc3003e 0x375662c88429b87 0x15bc0a1803f1759) (w 0x7c19a80f101d6 0x226c6ea87451142 0xa0419087b515b2 0x370c453401f9086)) (q (w 0x24ec35c88a3003e 0x217419c8281104e 0x3ae1a487b4803f 0xa04190801f1bcd) (w 0x210c3da885d075e 0xd262bd89ca803f 0x7c44e80eb1bcd 0x21741d782810642))) (q (q (w 0x18dc19c88430f6a 0x210c1a687b510ba 0x209c6cd87b510ba 0x170200fc3cf07ae) (w 0xeb469a40eb89d6 0xce63098cca8503 0xf8200fc01f1159 0x2ddc22c434d9b9a)) (q (w 0x17061758abc88b3 0xb045bbc3630721 0x370e228862a9a6b 0x7c1ec4dcd8c86) (w 0x379e30686d29bab 0x5842bb84610816 0x2dfc2bd85811136 0x25140ed83670f22)))) (q (q (q (w 0x226e6e888a1157a 0x226c175898b1771 0x36fc37c86930d3a 0x22b46cd8dd10bc2) (w 0xb0244dc8271012 0x29826f5c94506c2 0xd433a849109d2 0xba4453898b0e8a)) (q (w 0x9e46f582db05d6 0x17846cd889b114a 0x228444e893b1ba2 0x7c40488271086) (w 0x226e6ea885d115a 0x1d140f884eb0b7d 0x227617582e9114e 0x2512530c5f91769))) (q (q (w 0x375444d8809113a 0x210c00f88ad10ba 0x36743b648ab9156 0x22744a2836706d6) (w 0x21746ea889b1156 0x22b400f8809104e 0x2ddc163489b9086 0x229c4c58d80913b)) (q (w 0xb9c01983909157 0x21cc16d88ab05c2 0x34d444287dd113e 0x22c04780810e8a) (w 0x7c404889d010e 0xb8641386b91086 0x1b841cb815502b1 0x8f40aac3630472))))) (q (q (q (q (w 0x1f7444f8873058e 0xec41d988271012 0x44c019836482b3 0x22ac1b3838505ce) (w 0x21cc16082db07e6 0x44e41387dd113e 0x1f7444f887302a9 0x1d140fd81130116)) (q (w 0x22c0478081110a 0xec43c88159010e 0xb841d383b50766 0x7c40488270d72) (w 0x21e44d8843115a 0x3264205860d1771 0x36fc45186f90d3a 0x9cc13c88a50d72))) (q (q (w 0x209c42188a1010e 0x24ec6cd801f1012 0x16fa00fc7b5104e 0xed4406408783fe) (w 0x226c1e8801e8117 0x3ae0f880ea803f 0x1b3a089c20717c1 0x2045014155870a)) (q (w 0x16040ad8a5082b3 0x27dc02f8c6e8583 0x119c34b82e18c7e 0x56c4b282c086cb) (w 0x1bbc38d855a8583 0xaa415a863a8723 0x19d432a8bbc8ab7 0x138c67b471b8ce6)))) (q (q (q (w 0x1f7a406c71b1013 0x362421c315061e 0x13a433a489b80e6 0x7d40d2489d8c12) (w 0x17ee2fd8666913f 0x1b4a451c57b1765 0x22ac3a24a039726 0x178c1624b7785d6)) (q (w 0x2e4e3208dc28bc7 0x16fa5dec2030b75 0x33de2cb8be18446 0x22f269ac36d07c1) (w 0x22f26cec8fd0b02 0x2c526dfc8fd153a 0x27e26e1c3c10786 0x10342fa4dd185d2))) (q (q (w 0x37b63058d809bab 0x37be2d685350ac5 0x1b626f8c2e91219 0x194c31d4df38b02) (w 0x37d61dd878e8ca7 0x37de34286870df1 0x37e615c82b10069 0x20d2329c2850ca5)) (q (w 0x1126fdc8310c0e 0x12f43a84dfd888e 0x17d2662ccc50e86 0x1adc4184dff8c1e) (w 0xc5433a4e018d76 0x1eaa701c4dd0c2a 0xddc3b14d399a72 0x284c3b3437793c6)))))) (q (q (q (q (q (w 0x8dc6ea49e393c6 0x37561428ca49427 0x1b3a6b3c0111acd 0x115431a4e0586fe) (w 0x243c1b082c488ab 0xc3c18a87309c0f 0x382e1b689329c13 0x28e2554c2eb1551)) (q (w 0xdb439e4e0d85d2 0x16043a34e0f8eaa 0x2ecc4344e118eae 0x33fe67f87c89c27) (w 0x38563ce83bb11ed 0x385e3ce81511171 0x29ea2a1c4290a85 0x34d43e34e198b06))) (q (q (w 0x56c6f74d358f56 0xde637e83789bdf 0x1bf644381530f1d 0x1e8270dc2690631) (w 0x6270ec7890d5e 0x11fc15240198dca 0x226a152c6d50db2 0x59c6dd447f861e)) (q (w 0x226e03981a48dcb 0x36ee1f089331c29 0x35f270fc36f1b69 0x1e7a6bec00d0026) (w 0xd3c3984e218b16 0x1e841dd88fc9c47 0x2400581809c4b 0x38a626e847e9c4f)))) (q (q (q (w 0x682715c15b103d 0x3a420e4e2d80ea 0x42c0d04e2f8936 0x4240a04e318b26) (w 0x27964f288ee9c67 0x3652026c04d08ad 0x38d61f2845786c2 0x19d271bc23f1b29)) (q (w 0x4240a24e398c16 0x37b618a8dec9c77 0x38f60b381630fc9 0x69271fc06901a9) (w 0x78c39a4e2f9c5e 0x1ad46884e4183b6 0x1a7c3674d118d72 0x32ca722c37f1c87))) (q (q (w 0x224a723c3c30782 0x225a724c8910c86 0x349a725c82506da 0x52a726cb1506da) (w 0x25bc4564e4f8216 0x37667008dd892df 0x4400680130e39 0x1f1c35587be9ca3)) (q (w 0x3400987089ca7 0x21d44af4e558022 0x22da3f0c8b10fc2 0x6824afc8f10b02) (w 0x253215bc3c9056e 0x395e344868b01f2 0x1b3272ccc4715cd 0x70c3c64e5b8d3e))))) (q (q (q (q (w 0x2b8e13c8ae29cbb 0x2a0a72fc5f917c5 0x59c3ec4e618896 0x39961548d669cc7) (w 0x1ad43834e6784d2 0x2c5400680110026 0x39ae35a87aa9cd3 0x1ac44184e6d8f8a)) (q (w 0x239c41b4e6f8d6a 0x70c3c548e79cde 0x386670c87889ce3 0x34ea739c4510999) (w 0x1abc6934e75861a 0x39de1bd83811852 0x39e645e86af1051 0x39ee0e181cd0e69))) (q (q (w 0x1f0a73ec24b1945 0x1cc46e94d579aae 0x344066849a9cff 0x2d605a87c89d03) (w 0x3a0e428827911d9 0x3a1641d86af11f9 0x30be73d8c2f0e6d 0x1eb273dc4bd1431)) (q (w 0x2142743c841011e 0x34443d542418482 0x3a2e35787549d13 0x3a3640f86af10a9) (w 0x4c2747c1bf0f29 0x35fc3aa4e9188da 0x3a560e68a9c9d27 0x21a274bc1cd1555)))) (q (q (q (w 0x1d9a74cc77b03c2 0x1d6a74dc1cf0392 0x23d274ec1cf03c2 0x1dda74fc8350d5e) (w 0x39fa750c7630d72 0x1f8a73fc0131a76 0x3a8e0098011001a 0x3a960e481c30eb1)) (q (w 0x3a943ad81d50f05 0x395646b8e5483ab 0x2c62751c8b31d45 0x1d2c6be4b198bf2) (w 0x35f62c587a08e97 0x3a963c7858b1131 0x3a9e3c0854f1159 0x3aa618583171ca9))) (q (q (w 0x1d6a6becd7d11f9 0x1cca755c1cd03be 0x3aae75587370392 0x3ab63d086ad0f21) (w 0x1b6a757ce491131 0x43a758c8991c92 0x3ace0cf81a50a5a 0x3ad60fd830b07e5)) (q (w 0x3ade1e383c51d45 0x132c75cc2ed1431 0x3af64d7863a9d77 0x18f275fc5811765) (w 0xab403b82bb08e2 0x18f62448064855b 0xfe275ac3c71d69 0x16b407285530aae)))))))))) (q (q (q (q (w 0x2aac23d8ae30ac6 0x56c2c081c914f2 0x215c0ad88be9d83 0x3b16247859a9d87) (w 0x2dca763c9b50f1d 0x12fc3a94b73878e 0x9e44784ec9912a 0x11ac53f4ecb90ae)) (q (w 0x3b365d988f294ff 0x107c593852716a5 0x3b46147863e9d9f 0x34f2769c90d0ea9) (w 0x68a69ec011001a 0x182c65d4ed583f6 0x3b6611483131daf 0x3b6e0fb8b7307e5))) (q (q (w 0xfca76ec0b701b1 0x86c31f4edf85b6 0x39463cb8e509dc3 0x3b8e3bd854f114d) (w 0x2292772c9d31171 0x12446d74d039a06 0x22f2773c6590cae 0x2152774c8b50d56)) (q (w 0x11140234a9b9536 0x2c3a775c0d301b2 0x35dc3a94eed89f2 0x34be1378d2e9aef) (w 0x34726c7c2bb1b1d 0xafc6d040ad815a 0x31ae08f8c6a9a3b 0x39da6c3c5db1b0d)))) (q (q (q (w 0xc447544da1870a 0x33d62018cf49cef 0x2f625e3c407178d 0x174c3024bd98806) (w 0xce620083388ba7 0x3242302c1f51681 0x72c4874ea98396 0x267e60d899e9ddf)) (q (w 0x1c6a019c2150065 0x8c4406471b8462 0x70c4b0480d861e 0x13d620084f492c3) (w 0x359a778c9cb1481 0x2145494ef3855e 0x3bde39f88411deb 0x1eda77cc6431189))) (q (w 0xbb46984c239846 0x3a0c176874e9df7 0x54c3d14efd84f2 0x21142c2878a9dff) (w 0x3c0e2cb85ba9e03 0x1d6a782c1c50e69 0x6f43d14a819502 0xf078f92)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,15089733908562725388294),(6,1026919682631073927),(8,1026919682631073931),(9,1026919682631073939),(10,657604719695413264),(12,7950944748877132174942234143236110),(13,98531217821736868208263240),(14,515043509127709532471063355532),(15,14362820694),(24,1094498417932353582),(25,2028404386284037923462673126735878),(26,1121528814205984944),(32,954875282531164297),(38,12175328513094859710491),(39,1425454),(60,12953460790),(67,123709018349725),(69,563013731605766173),(77,1040445877024596103),(86,932341339932188702),(89,927837191354318991),(90,1008893188419584033),(93,1049465722005807314),(95,1121520016569073824),(113,118211594543305),(116,8117414157133615882380),(117,1085491220019667089),(126,8117436675124839587857),(127,136355885326525),(128,58337054090517623562469515),(130,64383048328715367900954771),(131,436884901942657053),(137,1013430876330533009),(138,1008885483583037465),(139,1053944571010342955),(151,1013428127953846422),(152,92918531571846),(170,136905573802137),(172,508932599234945041),(182,7084391984856363483200),(184,1094503917571063974),(189,981886983952629915),(190,1026944424327389391),(191,981886983818403975),(211,1094503917570736158),(214,1044962122311327951),(234,711654513232846881),(267,194621209362531),(268,91819019944070),(269,94018043199622),(270,98416089710726),(271,124804368777350),(272,14905419600110310195234),(273,1085492869623087313),(274,95117554827398),(275,99515601338502),(282,16242262243),(285,2089335797133173826439968242941962),(288,8855274904080005603375),(289,10847144912192706764806),(293,95668787273862),(294,126455112851590),(295,126455515504774),(318,2150183021712667094620374800023562),(319,10994736881380184383498),(320,292766414727798813),(323,8892398125847945208020),(325,1062978718233223343),(328,837765199746654346),(329,1053944579064430763),(330,1053937981860438154),(331,1053944578930204810),(333,1026944424327372960),(337,9135411188751258165245873797788206449078548275226),(338,20771540470983943131799324541116284994),(342,581900130816645208529855160458),(347,4462605538907061055616509398958228),(352,73446855664506345412321311),(368,71032804635591001771688075),(376,1022385842474016842),(380,1094495120404373705),(399,8855301946026721869968),(401,562982392705753130),(403,136905439903956),(405,11289920813158069854226),(410,102266662445202),(411,133052988022930),(412,9187564041576979701936),(417,716158662817660982),(419,20771621605574722358532351492748804162),(420,134705006485564),(422,2398346977999168208922),(430,6678437513345541177480),(434,71032804635591001771557038),(439,123617277192009961460531234),(442,20771641885506027784754795814830178338),(443,136349642924089),(444,118479157797546218477649944),(455,133605831188693),(456,2434136767347830231678982132613144),(465,1121529911972421813),(501,716156463526002742),(508,282280555275775397087943393298),(510,127008022667399),(519,463918595744325646),(520,12027736550504451858438),(523,995415928602190022),(526,8043694749126906568850),(541,7490215850328657715346),(551,563009333156601885),(554,71335294353922738880110792),(555,2914842299064660647967),(556,54837267154132689459542323985201561671),(575,72845455256526777952116878),(576,94011465785358),(614,508950193568473105),(633,1080987069898670224),(634,1008923428546789520),(635,1080987070167130256),(638,12470512451469814947858),(649,1089992620221554834),(656,1053911039865626678),(673,69521167673662057521266822),(678,70124486651089690659840030),(680,1121529914053157077),(684,134706416558269),(685,129206173704365),(695,1094495670428213395),(719,123160135155868),(720,508960090112655377),(724,1094492920844198035),(729,133055739748507),(734,111611974123661),(736,4612194960923368480800),(738,9187564043226314367183),(739,118211795427475),(741,15705358563),(742,16242229475),(743,1090000867430719627),(745,297137347494716228791800496162),(753,472934588944343054),(758,15637995687),(765,544997684231667760),(767,1026944424864284879),(768,130307833176236),(769,436896997979717657),(770,1026944420635943057),(781,1080992019110232232),(782,74962293209726508034818248),(783,1117024664621220008),(789,486447588594638895),(795,963817603619627039),(798,66800715464475091397607563),(802,1085495067505336465),(804,508942496047562769),(805,1121530451996311584),(806,127008023109779),(809,1058458625931436205),(811,131957302051020),(812,131957302050988),(813,1008911880251637793),(814,131957301805228),(843,8670987639222433071242),(844,1089990971021205705),(845,13724918087124272185396),(848,932325396946477086),(850,134706416484532),(851,136355885252788),(865,37783396461469490047844432),(866,4612231004565807792185),(867,36574175444396339576045600),(878,797205857883873312),(879,8486466158039661658246),(880,14315123789751604543522),(881,15089887040847405711394),(882,7896048723000072126550),(883,3318029),(884,14499591230488700059682),(885,14647165183078376472610),(886,14794739135668052885538),(887,14499591248083033849922),(888,14647165200672710262850),(889,990912328437547147),(892,1121530463943221474),(893,3186995),(894,8043708243427744768027),(895,711649014735487006),(896,15101173920),(897,297140974714950986839901093940),(898,1035908187906162790),(899,1089951383434608754),(900,1080944184179867760),(901,15052993570294320398402),(904,8412728729038447321295),(906,136904298660000),(907,74962366992199753001500882),(908,12507189738243388162054),(909,9187564032779745624237),(910,702641815480746012),(912,1121523863249158325),(913,8670960626971927077021),(914,1116972981198831736),(916,1103507267864068296),(918,1053922586415644778),(919,132506252443855),(920,1026919683100868776),(924,1053937981860438159),(925,136905439977673),(933,810742502202146832),(943,684627416971264024),(962,409860555399381023),(963,136904768495777),(979,133605831123122),(980,1058466322915647630),(997,1094501717474189519),(998,12416606363),(1000,80273610948662),(1002,837749804301860922),(1004,864771402066083904),(1005,927821796849270862),(1007,963869287847886934),(1008,539769061058762446553242501160),(1009,981864992377716826),(1010,1008886590141939808),(1011,7822338331537795268742),(1013,4612194984015730270287),(1014,136904768495785),(1016,8486488679886492393677),(1018,1117026313418997970),(1020,995409880751382670),(1022,98967590600828),(1024,8634058125577939419334),(1025,130306826453197),(1028,1085492868750647441),(1030,1121528812594897041),(1031,563003285641371677),(1032,614091710584585833374241325254),(1033,436884901674221593),(1034,116009685147786),(1035,118211392749703),(1037,1044962120431968425),(1038,1121528814071316649),(1057,8892294512816187121750),(1101,66497856833787026402918545),(1102,1085494517279621265),(1103,66497856761726133561598092),(1105,995357646566055968),(1109,616558824733213519332892262486),(1120,1008905284121591904),(1139,1982694),(1140,2031846),(1151,133605361377478),(1152,8264925050529462878257),(1153,4612167953620597465117),(1154,864786795631353905),(1155,508960089509019718),(1156,113813011112078),(1157,14430126151),(1158,216198623455862801),(1159,292764765259038737),(1160,292766414593564689),(1161,6420237140058287759494),(1162,1058459725644046478),(1163,508942495779127313),(1164,4169256924872855199761),(1165,8264979067335235330075),(1166,1094503917638443206),(1167,436897547735801887),(1168,8855473062466563088465),(1169,1058466873409683663),(1170,36574175444396339576037408),(1171,118211460325511),(1172,1026937277300465809),(1173,584376615431939793531317059724),(1174,8412670174545636294795),(1175,114905475383328),(1176,9039999100585275711690),(1177,508942495779250208),(1178,118210788794503),(1179,9150301215920327696438),(1180,2031703),(1181,2031830),(1182,481917598943272974),(1183,837768498281513018),(1184,1094477525801844870),(1185,282280554095039643588122443794),(1186,562985691509096496),(1187,136355885252793),(1188,118211527385238),(1189,72846267160992591470190726),(1190,102266997989522),(1191,562985691509096480),(1192,4612122903329330626591),(1193,132506252337312),(1194,12952387614),(1195,963850593868234838),(1196,132506252288160),(1197,707150362641645626),(1198,80273610948732),(1199,1053962166686457949),(1200,436899197002965021),(1201,1040449725382910154),(1202,98410317701146),(1203,16644685902),(1204,12885614656),(1205,14362869824),(1206,14362591262),(1207,1753212),(1208,1117015867252219958),(1209,9187491964736656015496),(1210,1117015865775882297),(1211,1117024664621293736),(1212,16644292638),(1213,990912324880752787),(1214,10670784566),(1215,16644571200),(1216,16644833376),(1217,914299450343252050),(1218,1094504467595583658),(1219,968388282987126926),(1220,4612203982418153299997),(1221,9187528005075795230806),(1222,121508719665298),(1223,62871780463815627174445190),(1224,990912328639307915),(1225,85766269542459),(1226,8929061886975671803965),(1227,4612231007314720849945),(1228,1094503917571096746),(1229,66196252509633430609363084),(1230,16309330130),(1231,72846340956976084891861126),(1232,1080987619922919581),(1233,132505111175335),(1234,16711983288),(1235,481935743771099215),(1236,136904768299161),(1237,123159933321309),(1238,129206173802669),(1239,131957301846188),(1240,1040445877024571527),(1241,562985691307573277),(1242,4612167936026263920666),(1243,517946946456313882),(1244,6494024117452704669832),(1245,563012083009732650),(1246,986406530189934742),(1247,7084382987553988771984),(1248,563013732679901276),(1249,7674750867052342616200),(1250,130307833036972),(1251,563009333223710749),(1252,481917598876090382),(1253,134698563764284),(1254,128100688822320),(1255,72845455040316606268276768),(1256,563013731270221853),(1257,563012083009683516),(1258,936862532081139847),(1259,1085496716705767594),(1260,8265127720761850642528),(1261,94012271190042),(1262,1008927826727501980),(1263,616566985867583820107105140768),(1264,97311141593120),(1265,1116998270905163831),(1266,9150639005139001606187),(1267,562985690770702365),(1268,1085492868750647503),(1269,463901001343385614),(1270,121504424427628),(1271,130300517253180),(1272,129207784136843),(1273,130300517449788),(1274,1058466322848465038),(1275,129207784038539),(1276,544971292731113504),(1277,508963937866604561),(1278,292766415130460189),(1279,7084261359569871495198),(1280,78618302996522),(1281,1121523854926643232),(1282,463901001410535438),(1283,968389381894381715),(1284,1094495670428459155),(1285,1058466323049865370),(1286,1080959577744744497),(1287,1080943079768596527),(1288,136903493353653),(1289,127558851551271),(1290,118211393167510),(1291,1094495120404332698),(1292,563012083009585200),(1293,1040449725315760270),(1294,114363102093451),(1295,8412683688093565944007),(1296,1026944424931451080),(1297,7084252354570109820987),(1298,936862535503962271),(1299,968388282987135177),(1300,120410952876179),(1301,1117026313418735794),(1302,968389382498762887),(1303,120410617782426),(1304,8412710711340396249223),(1305,1121529363693338836),(1306,118207903088787),(1307,1026944424797143240),(1308,355810761995796497),(1309,123709823377559),(1310,16710967353),(1311,864792845294567576),(1312,9187577558973267345608),(1313,97314363211856),(1314,563012083009781840),(1315,1035946125889749192),(1316,1121523858953437244),(1317,53199119357155448965939336),(1318,932353984919879819),(1319,133605361377430),(1320,73448811145479500027363354),(1321,1094498968963555482),(1322,1058466322915647686),(1323,1085489020191482032),(1324,1013430326775750810),(1325,16712106153),(1326,648548036309671951),(1327,783705503623798799),(1328,1040455770414841961),(1329,127007620407462),(1330,1099011915513651410),(1331,270248416054075421),(1332,8634067138824709456076),(1333,9003105606939157643476),(1334,73752592532275843088703636),(1335,508960089509019662),(1336,563012083009732682),(1337,109412682498185),(1338,136902553567369),(1339,1121528813870252208),(1340,414381198463688735),(1341,3948017612972643049501),(1342,8892384613399460028624),(1343,1058459725174284427),(1344,5829873772406635765784),(1345,563003285842771994),(1346,127558852591655),(1347,900821639964467334),(1348,128108205932745),(1349,936862535235395729),(1350,508966138433773641),(1351,1103507267192979656),(1352,134156727762995),(1353,436892599530430478),(1354,436892599530545169),(1355,61057026490673648194666635),(1356,71032878391039350506381512),(1357,74961665795205130460020768),(1358,563003285842886688),(1359,136905574195431),(1360,563013732344275035),(1361,563003285641101341),(1362,85218325913682),(1363,55616491349509745386070151),(1364,4169450602749730758703),(1365,563003285842821152),(1366,1067421838948966491),(1367,8302030241391251529782),(1368,436884902009831449),(1369,1058459725509378102),(1370,114905475416096),(1371,1026942225304133832),(1372,1085496168627699915),(1373,616566986089566315569118585039),(1374,562985691509030944),(1375,8966176068551625236614),(1376,75264524655623515829674192),(1377,414381199000559647),(1378,562982392370012186),(1379,1094498419207758029),(1380,118211594018951),(1381,563013181447299101),(1382,355810761995796511),(1383,562999985160208413),(1384,14430126215),(1385,113813011087441),(1386,436899747295928345),(1387,9187573052624927908041),(1388,4612095881731566354463),(1389,114363102478471),(1390,88515048570928),(1391,1085491219147604103),(1392,5608355187295103926304),(1393,3948013091778883608607),(1394,15906644173),(1395,1121528814205984976),(1396,508942496047685664),(1397,1085496168627699916),(1398,123615100291544634567647238),(1399,563000535318700064),(1400,563003285842837578),(1401,111606604980306),(1402,1026944424931295389),(1403,73450914556265487358607560),(1404,1121523866068074683),(1405,132505111232621),(1406,1026944424058880157),(1407,136904701657257),(1408,62870046267194771252543623),(1409,8671005660219488985293),(1410,8892267460976148185137),(1411,1058466873409683661),(1412,837756402579759239),(1413,123708817023135),(1414,1121529911972372658),(1415,414381199000559645),(1416,360331405865246737),(1417,360331405596811281),(1418,98967590600758),(1419,986403780672577675),(1420,70427529915863775872557103),(1421,414381198463688733),(1422,563013731270271005),(1423,9003002017000365203609),(1424,8707921672962785788108),(1425,1080993118353596618),(1426,15101173963),(1427,127008023134415),(1428,292764215570333721),(1429,8966198612941531087050),(1430,8855495625552529318092),(1431,11744493598),(1432,91819019985034),(1433,136904701190297),(1434,1121523315976560841),(1435,101709188038688),(1436,1121497470674501692),(1437,481935193277063238),(1438,563013731203112989),(1439,97318457368710),(1440,1026944420837302417),(1441,562999986703556637),(1442,544757697290793403921059741836),(1443,8670996655768945770638),(1444,9187573055923731357870),(1445,118211594150041),(1446,116004651491402),(1447,8597011493599558443158),(1448,14429085767),(1449,1089990971021230278),(1450,1089998118048161993),(1451,1085494518957662409),(1452,116004651491354),(1453,95668787273879),(1454,1121523315976626377),(1455,127008023060630),(1456,8966203116541158547657),(1457,132506990485703),(1458,132506990485680),(1459,118210788843673),(1460,1094504467595583690),(1461,4611978784841914384401),(1462,4612122903329330552849),(1463,1085496717980950733),(1464,1067478470241165512),(1465,8412584596254762442891),(1466,62871706699349633019265160),(1467,41376562317021060765335333297044447248),(1468,8892199941622528737425),(1469,936862535436583047),(1470,127008023134409),(1471,563013731270271035),(1472,436884902009831455),(1473,74962366992199751793229870),(1474,73450582456301171074187318),(1475,851282595832750218),(1476,8966104026352293486731),(1477,932356186829086859),(1478,1094498968695120058),(1479,127008761258150),(1480,508960090113040416),(1481,8744238626131537256495),(1482,136355885252797),(1483,73450951463264434129682638),(1484,127008022642823),(1485,1085492869623152852),(1486,73753441105024531137265723),(1487,927820696397815889),(1488,1085496168560582857),(1489,950328246959071261),(1490,481935193277063182),(1491,563003285104230429),(1492,4612231017210392829981),(1493,1121529363693338825),(1494,1026942225773822109),(1495,127008022716551),(1496,118210788843655),(1497,508960090381475872),(1498,1044962122310992040),(1499,136905573933257),(1500,1121523866068074670),(1501,1085496717980852429),(1502,123709823328401),(1503,120960977551507),(1504,1044962122311000233),(1505,1121529363693338845),(1506,9187568552323835527389),(1507,8892389116998885998797),(1508,8412701696994047139994),(1509,136904768495769),(1510,1121528813870399662),(1511,936862535235526815),(1512,70730204160228680669446282),(1513,70126220951342272520593582),(1514,75264192600716640523960494),(1515,75264192600716640523985070),(1516,136905439715529),(1517,134706416484541),(1518,436899746759057425),(1519,7084346957107501006992),(1520,1085492869623087264),(1521,4612194984016132972623),(1522,1089990971021189321),(1523,5050916748228279694518374927654944),(1524,936862535503929483),(1525,981899631557959818),(1526,1040445877025063113),(1527,563016481593065532),(1528,123616834470152191827386402),(1529,113808983597131),(1530,9187528014429429596364),(1531,8855486620551492485288),(1532,1058460275534053515),(1533,1094495119531794579),(1534,1121529913046376658),(1535,1121529913046393045),(1536,5903674262249740066952),(1537,8671001163217602461900),(1538,9187564044874373759177),(1539,75264524655621865488376012),(1540,1085485721589465289),(1541,133605092409491),(1542,102266997989527),(1543,1085495067505270953),(1544,103916332540050),(1545,1026942225236975816),(1546,62871485144761566481203340),(1547,869298643206905910),(1548,70427603630808318149271692),(1549,16175112368),(1550,932325396946477110),(1551,1121529913046163637),(1552,544755278406032920444406988938),(1553,539789614310468513734682984477),(1554,481935743771074586),(1555,7674777865008324853814),(1556,869296444452053046),(1557,8523422699330979070151),(1558,118211594117267),(1559,711654512695975969),(1560,7084252339176946802713),(1561,1080981022584717456),(1562,486447590205251631),(1563,968388282986668167),(1564,91812442529806),(1565,1121523315976298665),(1566,508963937799643153),(1567,118210788909194),(1568,1040455773166551178),(1569,481939041164943407),(1570,130307833036971),(1571,8265082710607321956496),(1572,67707778714526292569571424),(1573,98416425255046),(1574,8412701700842472407194),(1575,1094498968359354514),(1576,563013732276863021),(1577,1094498968963571890),(1578,1094498968963571893),(1579,8966135553749580988562),(1580,4612194960923368357905),(1581,579422437386256546727319519370),(1582,8043748777478558138458),(1583,1040455772025503878),(1584,127008023109782),(1585,8043465016613079097377),(1586,6789122481387425939603),(1587,136903225057464),(1588,8855495622802609111210),(1589,968361341193633816),(1590,1040455773166624934),(1591,8412701699742960402574),(1592,8523422700980582056135),(1593,8523413693780991524998),(1594,1121497469869195312),(1595,4169256924873861890073),(1596,125908511481958),(1597,1044962121573064870),(1598,128107534688406),(1599,16712106041),(1600,127008760782983),(1601,117657945956491),(1602,1035951066040360999),(1603,1121528813870399654),(1604,8412728729037776216221),(1605,8412728729037641613469),(1606,1026944423991443613),(1607,123708950970513),(1608,292766964282294289),(1609,65891770236650222722080800),(1610,1049465171377447046),(1611,1121528814205796553),(1612,129207784546474),(1613,927828394320977935),(1614,1121530461661241528),(1615,4612194960922563051549),(1616,8264843975289668640829),(1617,9150666051479267508390),(1618,1085496717980573866),(1619,14631485530),(1620,7600923336362504347663),(1621,126454440845342),(1622,15436333086),(1623,7121168378859754864656),(1624,4612194984015260246045),(1625,810742502202261534),(1626,864790096045736000),(1627,1117026313418776754),(1628,130307833077932),(1629,1085496168627437740),(1630,436899746691678225),(1631,1094503917638443174),(1632,995415378779332754),(1633,7416311777694326096007),(1634,1080977169931051089),(1635,8633787863964255625246),(1636,9150566928848098377817),(1637,8892375604000980631728),(1638,8634062630277010899082),(1639,9187505475537685807239),(1640,1013429777154179228),(1641,75264672270106852683555023),(1642,4612194978517701885969),(1643,121510666248348),(1644,968389379210018962),(1645,1026944424327389329),(1646,1053910488633172043),(1647,1085496717980590253),(1648,990912328102027403),(1649,1058466873409249419),(1650,15100157985),(1651,10603913246),(1652,8707921672960638042284),(1653,1094498969366208720),(1654,133605830893749),(1655,7416311777694326096017),(1656,7416460396482029322385),(1657,123709018349713),(1658,1085496168560730313),(1659,8892357587952934846621),(1660,132506788806686),(1661,599232500292500700848365093064),(1662,1121530463943221479),(1663,981871586695684126),(1664,1049465171444646094),(1665,8634085150470546735193),(1666,8117274542246028476477),(1667,941344690761965702),(1668,7121294485151041167390),(1669,8892199937224012447774),(1670,9187347845151808798750),(1671,1058472916629209118),(1672,129203219914782),(1673,73450951463264431780536494),(1674,508966136890007569),(1675,1121514518809747640),(1676,896308694488260742),(1677,8265069165717538734161),(1678,1080969473349263407),(1679,1085473625149415478),(1680,1080993118353195178),(1681,1080977166776803382),(1682,129206643695786),(1683,1116991675178483832),(1684,8671005660219421343883),(1685,123709756276893),(1686,869293696008462390),(1687,128103306305670),(1688,4612194984014454849553),(1689,6789217058629136621704),(1690,9150296665039216836638),(1691,562982392370028573),(1692,927828388281180175),(1693,124806650757288),(1694,1026919682631073959),(1695,134706416476340),(1696,8929151952371149840465),(1697,72544183235002225621434480),(1698,9150566931049000927325),(1699,4612194984015663161404),(1700,1099011914909573335),(1701,133605361377415),(1702,4612194978516896579613),(1703,990912328102273181),(1704,4612194984015327404061),(1705,1058466323049701515),(1706,1121497470674370620),(1707,8855148803289835233310),(1708,1094501713648107550),(1709,1040418382992457758),(1710,136904701386921),(1711,4612231017211802509372),(1712,1094495120404078731),(1713,810742502202212376),(1714,1053941280395296874),(1715,1026919682631098536),(1716,927840490828922958),(1717,981870484633411611),(1718,9187564043226314031272),(1719,216198623187427345),(1720,70727916101855220691492895),(1721,8265123242997524987979),(1722,3948017612972643278879),(1723,8929151952371149299727),(1724,1035926881885814886),(1725,711654509138894875),(1726,1116978477548707933),(1727,3947868970543292342289),(1728,1085495067438088337),(1729,1094502817254269129),(1730,1094495120404390089),(1731,1094502817254269082),(1732,968389380619190406),(1733,508942496047759407),(1734,292766964819157017),(1735,16108069005),(1736,968367938397724810),(1737,9187311814154826997899),(1738,355810761995763743),(1739,4543799557155107736773363735101585),(1740,136905372786872),(1741,16242098231),(1742,1117012562409168989),(1743,2040037),(1744,106115288629401),(1745,8634112086849180000270),(1746,8855301948225745174700),(1747,102266662445195),(1748,4868293345967603203088656224075916),(1749,118211594313875),(1750,123709018071193),(1751,8744693534779314937998),(1752,7895918079570966880271),(1753,19940793260981850140194676532354359330),(1754,123315045737123898500644930),(1755,1058470171944239243),(1756,508966138030923808),(1757,8855139752660340957216),(1758,56825417187140972093513867),(1759,9150566911255912316960),(1760,8375664068916520566918),(1761,851283145185796150),(1762,1058466873409659027),(1763,1058466322915647623),(1764,4612231004564197179424),(1765,1121530463808970936),(1766,37783101309053013278023727),(1767,9187573052624927580329),(1768,4464404830053214715921),(1769,8966135553199758000274),(1770,1085496717980688557),(1771,1085497267669303441),(1772,1884374),(1773,4612194960923368349713),(1774,486447590205513807),(1775,4612230989720387510304),(1776,37782879880570133077647386),(1777,75264598474125008059506897),(1778,123709823656093),(1779,136904701452472),(1780,136905506693301),(1781,37781330205429361757511722),(1782,1085494517682217105),(1783,29319845736439718850330655),(1784,292759817121161233),(1785,563013731606028348),(1786,7600761188634916823101),(1787,1121529913650340019),(1788,1121528813870096557),(1789,1121524407836917814),(1790,1049431081818857606),(1791,1121523314097201318),(1792,1884247),(1793,1121528812259319953),(1794,136905573703833),(1795,19647073926784454924312590),(1796,8892357563211104788625),(1797,4464621008333423632416),(1798,355820107844632593),(1799,1116971876787626000),(1800,981863890114289680),(1801,72542633163501801642131488),(1802,1080949679992610877),(1803,8855419025868774957083),(1804,47152055005101508593631263),(1805,8597047526795563597968),(1806,16644276252),(1807,20771215915288153484462613428554760226),(1808,8928926761944420720733),(1809,1103507265045233832),(1810,1116978477548445757),(1811,981886983952621703),(1812,72845418363038630533013646),(1813,837719562094108699),(1814,66498483964537087903039633),(1815,321263112565330333312722423503567937839244),(1816,66196547657538609962229900),(1817,55617266144289887205113992),(1818,23878683261842879380979743),(1819,3800385093794521276447),(1820,1085494517749383337),(1821,6789217058629136621718),(1822,8264983604474263158880),(1823,62870046285209169762017416),(1824,702640713217089569),(1825,136905506619573),(1826,136905506594969),(1827,6973711525362110013470),(1828,8855491110951476633678),(1829,1117005962520567865),(1830,9150395803062139101241),(1831,7859141725703172726920),(1832,810742502202245148),(1833,136354878177310),(1834,1080962878159519856),(1835,1099011914909302969),(1836,5050916749743348250800121921994896),(1837,1121529913448792245),(1838,7084252339176946802719),(1839,8596745750431660777551),(1840,914299450343251994),(1841,58035339130936131205513280),(1842,1026919682966642856),(1843,1049464069583937707),(1844,1089996466230231208),(1845,10604142622),(1846,16241639454),(1847,1884275),(1848,6862891410292029530143),(1849,4169446095851568226321),(1850,8892353066758370107560),(1851,869293696008462448),(1852,16644784218),(1853,4612194984015663063088),(1854,74962256293718159831400582),(1855,73450656238788712510881960),(1856,71334740848004539675189385),(1857,8855491099955487432747),(1858,2031740),(1859,7600896314764337471503),(1860,15771877406),(1861,136349105971216),(1862,16644522042),(1863,8264843959342521901073),(1864,8670956114573656211590),(1865,614061785242755238289490698271),(1866,4612122917624927739921),(1867,4612122917624390869009),(1868,8855301930079440609313),(1869,864774697848676383),(1870,711652310518341665),(1871,16644964464),(1872,15436283928),(1873,981883686357368922),(1874,927827291655610446),(1875,963853891463290969),(1876,292766964282286097),(1877,711652313672720417),(1878,136353804419100),(1879,1080992567254687822),(1880,8855491110949261787196),(1881,465519862336850895076083253388),(1882,869295894763380881),(1883,8043649714780571410522),(1884,4612194984014521950225),(1885,4612194984015662800913),(1886,8855495616205539344554),(1887,4612194978517702271008),(1888,170160127129874611701270814802008139358233),(1889,981886981669904411),(1890,1008927827197329617),(1891,510078448904709590268682559514),(1892,8929151952371149709393),(1893,1053944575707963435),(1894,73148867037304135663345696),(1895,9039994594235728453839),(1896,1058470170803527819),(1897,74958714018858583900635167),(1898,66498041368780108440174737),(1899,8892384612846214152361),(1900,1085496168560468137),(1901,564558995374124356240726499467),(1902,34564106502593652944883161886815764614),(1903,869298094524858417),(1904,8670987639219748421766),(1905,8855401009271242760281),(1906,72543592520302671315025980),(1907,8855504637145870639246),(1908,136354878668890),(1909,435805674616520401644369838214),(1910,950310105017442333),(1911,292764765259030545),(1912,616566683599825459231232589884),(1913,1067478468093370536),(1914,436892599530676241),(1915,62266542547520500072398895),(1916,8634085101539662078048),(1917,4612194984014454841361),(1918,594281947880267333963476230187),(1919,702629717698109467),(1920,8043618171438351753274),(1921,123709353623709),(1922,5756032687487743918105),(1923,711654511353274393)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2574519,get4 s2574519 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2574519 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3c263e181bd0f39 0x3c12785c3c51181 0x103a782ca81037a 0x3c044e9440f8982) (w 0x1e640a988b49e03 0x36fe6df88ca9e1b 0x30bc3a48e8f0f71 0x16fc683814a985f)) (q (w 0x3a3e784877a9a0f 0x15d2784c1bd0f29 0xb342584f0f8a12 0x14242b84f118c76) (w 0x1f0461187829e27 0x6f43cf4c238f5a 0x4bc66d4f158efa 0x2df65be840a825f))) (q (q (w 0x3c5e2a2870118e1 0x1fd278cc4f9148d 0xc1214f1b871e 0x85437489430dea) (w 0x17442ea8c348007 0xa8419f82530006 0x24f45718395058e 0x1cda001c15b04f2)) (q (w 0x3c14540878303a2 0x35ec6b587b6842b 0xcfe0a98c2484a7 0x86a001c08f0005) (w 0x86c69045d181de 0x3a6c74e87ae8bab 0x3c160ef87409503 0x3c7641e81e10ec9)))) (q (q (q (w 0x227a78fc52b0d19 0x7d46de489f80d2 0x1e340b18e629e43 0x5b60b687af0386) (w 0x1d9a731c09517f1 0x7d40a04f059e0a 0x39743d74f238206 0x36de1468db69cbb)) (q (w 0x1e0a792c1f5033d 0x397672e81db039e 0x3c9e42d81cf0f65 0x3ca643281cf0f7d) (w 0x58c795c1cf0dfd 0x1f620b6ce5d02da 0xfc06a4f2b9e56 0x2fa60318be89e5b))) (q (q (w 0x3cbe2c083af1b91 0x87c113821d1455 0x2b4e2258ad29e63 0x10630b80410891) (w 0x1e3230bc9e90959 0x1a42799c86f0b16 0x1cca79ac0f501ee 0x5b279bc1e303c2)) (q (w 0x398a0b6ce5d02ce 0x76c38e4f3989ba 0x3cf61c7859a9e77 0x39043c681d90e81) (w 0x39061d782c083b3 0x3cfe2338c4d14a9 0x29027a0c05d0965 0x14042a04f438d3a))))) (q (q (q (q (w 0x15e27a3c17d1e8b 0x118c2b84f498a76 0x3d3629481429e97 0x19ba7a7cbd909e1) (w 0x10a27a8c5db0bba 0x2945fc4f53887e 0x30fc10f8c6c97f3 0x29a27aac41f0c9a)) (q (w 0x11b42b84f4b9e96 0x13fc0be4f5794d2 0x3c0778c5a9eb3 0x3d6e22582f098b7) (w 0x268c16780210495 0x182433a85f50892 0x4fc13583888043 0x112436986cb06aa))) (q (q (w 0x16fc20a860d0f0e 0x1fd46098b22827f 0x303434642cf871e 0x15047aec6cf1347) (w 0x3d860fc8cd69ebf 0x14942958b271481 0x3d96269817d1ec7 0x3d9e39e8c59103d)) (q (w 0x75c3994f699076 0x10142828a689ed7 0x74c0ee873494d3 0x3dbe05281b89edb) (w 0x1d627b8c1231815 0x8942ea4f6b9ed6 0x14fe20d853e8bab 0x22b22eac21f0ba9)))) (q (q (q (w 0xacc03d4f739aa2 0xf9203dc0d501b6 0x31c447f4f7586ee 0x2ec62108bb09eef) (w 0x1a2a7bcc36b121d 0x28fe3678a5b147e 0x20cc3c489b5103d 0x1cf461e88349ef7)) (q (w 0x3d446034f7d904a 0x21446a888569eff 0x229a7c0c78b109e 0x3dce3c888a51ee6) (w 0x181c2f8825d1039 0x7b42dd481d9ada 0x3e162808a469f07 0xe243694f878aa2))) (q (q (w 0x2a7c57f86070d46 0x3e2e0f985ba9f13 0x3d8a7c6caf50b75 0xf5c6394f639b3e) (w 0x3e4651d85409f1f 0x16ea7c9c4750969 0x10f429e4f959442 0x3e665108a689f2f)) (q (w 0x3e6e52385c9189d 0x28aa7cec36b129d 0x363c31d4f9f866a 0x3e8e33388349f43) (w 0x50c0a483530221 0x3e9e24886349f4b 0x20ca7b5cf6d1ed5 0x3b2c51c4fa98d5e)))))) (q (q (q (q (q (w 0x208251cc7571132 0x26d43c449e393c6 0x22fa765c83b1066 0x3eae4788899184a) (w 0x11ba77fceff117d 0x264c1ee4fad8912 0x207c4fc885487bb 0x3b9445b43dd87ba)) (q (w 0x3db40eb87589dcb 0xf761bb82e907ba 0x3db640f8a051099 0x213c42b89030f15) (w 0x1eb47d7c8451082 0xa401285449f63 0x3eae77f8faa9f67 0x217c4338cb110dd))) (q (q (w 0x1e6a7dac8690f1a 0x32c43e14fb7984a 0x3ee63db87c10f06 0x21044278a7b0f15) (w 0x273a7ddc7ad108a 0xddc1f049cf9326 0x22646ba88be9f7b 0x30927dfc7c911e2)) (q (w 0x70439a4fc19af6 0x32c43b74fc38396 0x3ee40de8e8f0ef2 0x1ef46ba88d29963) (w 0x234e11188b3111a 0x1cfa747c0830ead 0x7f441e87651232 0x24660dd81ff03f2)))) (q (q (q (w 0x13e47298ac31dd1 0x10fc30986090a7a 0x16d47a88a7d15ea 0x13e456146098af6) (w 0x234c30485be9dd3 0x2182304c5970af6 0x3f164368767132e 0x3f147dec3af1f79)) (q (w 0x1dbc6648ad49f8f 0x2b567e388af10be 0x20847e3c6b910c9 0x3f2e35c88b49f93) (w 0x13d47624fcd9052 0x3f4613c8dea9f9f 0x3f4e448885b104a 0x21ba7eac1bb0b5d))) (q (q (w 0x1ee25eec8cd17ba 0x3f5e4628d7314f2 0x1ecc4488d7f0e85 0x1dc408a87b89fb3) (w 0x114454a41159d56 0x20cc71b88e29d57 0xebc69a4e378f82 0x2aac4624d358f5e)) (q (w 0x3c9c4444fdb9aea 0x23140e788669e4f 0x3f7e0e7885e9fbb 0x3f8642d83af1d61) (w 0x222442d81e30e85 0x1d1c0f1885e9fc7 0x3f5e7eb88ae9fcb 0x1eda7f3cd750f85))))) (q (q (q (q (w 0x3f743e04fdf9fbe 0x22fc4e7885e9fd3 0x3fb6175893c9fd7 0x3fbe7da886315e9) (w 0x1e343b381bd0f5d 0x3fce0e387589fe3 0x3092658ccb11f72 0x1f2277fc8bf1dfe)) (q (w 0x7847e44ff59aea 0x318c42f4ff79d42 0x219c0f0877898c7 0x217c1d78ee49ff3) (w 0x3f867f088989dcb 0x22e27d4cfa911dd 0x73c5d94fe79fce 0x3ff67768a469ff7))) (q (q (w 0x259c7c382231582 0x22342bd8cd70f1e 0x7a44ac4fff910e 0xe3c2d1500195ea) (w 0x400e5cb85c9092a 0x209480186b9111d 0x3ffe44690011ffe 0x3ea42288b1b1c39)) (q (w 0x2c6c7068734a00b 0x4012803c45104f2 0x1e6a802ce790af6 0x1e32803d007161e) (w 0x401e8038867067e 0x40263a382791c19 0x13e480388b710be 0x334456081f1148e)))) (q (q (q (w 0x40146cf8f870446 0xf5c0278fff0af6 0x3bfc4784fff99ae 0x13ac18c8cba9dff) (w 0x16fc11682310bb6 0xf5c7ff81e92002 0x18545ef4fff87a2 0x2f1c30e863b0ce6)) (q (w 0x7c42038ae50912 0x149466885a30b6a 0xf5c66b9003148e 0x367c7cf461d87a2) (w 0x187480082330bb2 0x8ce1c68f711ffe 0x1b4c3038f191685 0x7044a783671c96))) (q (q (w 0xf3c4da804e9c97 0x1bf44488e4b10b6 0x226444387b30f1e 0x20cc0e08dde8dfb) (w 0x3f043e0879b11de 0x33440dd89ce9c97 0x1bf47258f8711a6 0x273e119857b19ae)) (q (w 0x35ec4e78c2510cd 0x15ec1198cd70dfa 0x392e6b589b4939f 0x39e47c388d31fd5) (w 0x1edc42f87930382 0x15ec1198cd7139e 0x3e7e7e08fa8939f 0x2b045accb59148d))))))) (q (q (q (q (q (q (w 0x3e7c6cf8f8711a6 0x15ec66b86fd1af6 0x392c3c948d38466 0x13c46987b7116e) (w 0x3bfc11989cf079e 0x335c119857b0dfa 0xfbc16583d88dfb 0x2b94244863b0ce6)) (q (w 0x149466885a30b6a 0x335c37e9003148e 0xe2237ec233071a 0x1b2c36983050d3e) (w 0x2bd47de86130672 0x234e2da81f91ea2 0x234a4e7c5d91805 0x25645b08fc90376))) (q (q (w 0xf642cc89cf15ea 0x2c3447e48d3871a 0x33643fe89f901e2 0xf6416d83051076) (w 0x34045b1899f0ca2 0x13e42a0853d15a2 0x22fc3e4886f1586 0x2d841c6857b11a6)) (q (w 0x25640fc81bb0b2e 0x8cc30489cf15ea 0x25640ff86fd0b32 0x166430489cf15ea) (w 0x1d0a119c2330dfa 0x892304c1e716d6 0x27145188daf0122 0x223a37ec673092a)))) (q (q (q (w 0x1ae42958897153e 0x1bf4247859b1e5e 0x2af416d82e90e86 0x18244468f71104a) (w 0x222444383d7009e 0x166a304c2330b3e 0x1824469c3ff0802 0xb6c7e946098466)) (q (w 0xf5c027888d0dfa 0x14942cd848f1ee2 0x3f8c0f0876b1696 0x222446986090376) (w 0x28fa304c85b0466 0x2b5456085cb1396 0x7941d7857b1ea2 0x267e2cf81e71f9e))) (q (q (w 0x267a51fd009116d 0x2e4c3a7499f8466 0x2af416d82e90ce6 0x36f251fcfcf147e) (w 0x87c0d983350696 0x14ac1c785410d1a 0x166c51885250a5a 0x167c60d86fd091e)) (q (w 0x1b7437ecf7111a6 0x13c3048233147e 0x267e4cf838d07ae 0x1b3c70781e312e9) (w 0xf7c36c83670d26 0xebc2bd8fcf160a 0x393408f8e3a947f 0xd9c34986cf06ee))))) (q (q (q (q (w 0xc3c586c3df0db2 0x28fc37e82db062a 0xe34119859f0af6 0x267e4cf81bb075e) (w 0x33b251fc69f153d 0x1a7c51f86cf0b96 0x1bf418a830f196a 0x1d044bf859f03ce)) (q (w 0x219c43084511dea 0xf5c027899f10be 0x18263048233071a 0x3cdc3b881dd0e91) (w 0x19bc1548e1a933f 0x166c24a863b0ce6 0x3d4446985251826 0x2d8e7b88f9a96c3))) (q (q (w 0x123c24a86dd0ce5 0x2d8c2928b6b8b36 0x182411988d3071a 0x156c18a8b0c9807) (w 0x12245b0867305b6 0x14942cd848f092a 0xe342bd83d716c6 0x182411988d30b3e)) (q (w 0x2c3660181bb075e 0x166c24a8b971f8d 0xe344108b630a4a 0x1824586823311a6) (w 0xba451c460987a2 0x23aa51cc38d0eae 0x28fc7424b0d8d72 0x1bf418a830f0ffa)))) (q (q (q (w 0x28e40f3883b161a 0x13c43782330b3e 0x1bf6304838d07ae 0x166c24a8b971619) (w 0x1bf441d8b630a4a 0x8cc30488d3071a 0x2e7c5ee87568c13 0xf4430446fd919a)) (q (w 0x17a408d8c4e8c13 0x3ba251cc53d0a82 0x28e45234b0d8af6 0x15ec69a8ad5161a) (w 0x8cc32d88d3071a 0x2b0c67c4ad58c12 0x2b545608a4709f2 0x18247a88a7d11a6))) (q (q (w 0x2b561198fcf0af6 0x39e44148be71f95 0x15ec56a88af10be 0x2b5630482330cb6) (w 0x216c3d78d7510cd 0x15ec5828abc961b 0xc843c24b05875e 0x14ac2a8868d1a6a)) (q (w 0x2c14247859b0a4a 0xe3c5b54785875e 0x8cc30487850b96 0x16b43628b808f0b) (w 0x13c13c8acc8d8b 0x1c0c1a28950960b 0x16b436c84bb0a3e 0x166c23c83af0b5e)))))) (q (q (q (q (q (w 0x22f45f385cb071e 0x21d43db88870d8a 0x15ec1d78785115e 0xd1611986090cf2) (w 0x15ec1a28b0d10bd 0x33e453e43458c12 0x15444bc47038f7a 0x8cc381848f0b36)) (q (w 0x35d47ee47038c12 0xc241ec47858af6 0x166c24784950ce6 0x1e1438185cb071e) (w 0xd147938ad5071a 0x22ba381c2330c12 0xd1438187859fbe 0x3cf21a2c6090466))) (q (q (w 0x1c0e5cb85c9092a 0x27ba43ac9650d19 0x14ac43a49518af6 0x19cc247859b0a4a) (w 0x56c1d782330dba 0xd143048e8912a2 0x3a241a246dd875e 0x1ae441548758c12)) (q (w 0x21d40e789519186 0x8cc1a287030dba 0x21d67748a468dbb 0x1c0c46989658af6) (w 0x1b743d78233068a 0xd9c6aa43458c12 0x295a56acb810dbb 0x2b5445e4a57891e)))) (q (q (q (w 0x217c7ef83af0d8a 0x15ec1a288af0f6e 0x3c6a1a2c2330c12 0x15447624ad58b86) (w 0x34347214b0d9582 0x295c5b0c30d1a16 0x2c342e5838f0b36 0x182411987bd12f2)) (q (w 0x30944624b63868a 0x3ea25c0c88916d7 0x15ec4b3815b184a 0x56c2bd8b80973f) (w 0xc1c7ec804e9703 0x2f7652b82db062e 0xc5c1838b050e9d 0x2f7465e8a5705b6))) (q (q (w 0x1e2582c57b1702 0x295c18b874d0d72 0x7342e5838f0b36 0x300e35c8d789703) (w 0x2c145ee8b8116d5 0x2c342e5838f0b36 0x2d8c0ad8b9f1b3e 0xd1430482330af6)) (q (w 0x2c143818e52960b 0x291a5b1c6090466 0x295c2cd8b6b8a4a 0x18244698b6316c2) (w 0x8cc5828703068a 0x12242ad8a56868b 0x234c4b2834496c3 0xd161198b050e06))))) (q (q (q (q (w 0xc341f88e431a75 0x125452b86350626 0x2c07885428627 0x150e2928a3887e3) (w 0x3f324b2c31714ad 0x28e64598e79161a 0xd1451c87031f99 0x15ec7df43458466)) (q (w 0x28e438188749473 0x1f2411988d30af6 0x8ce1a288bf0c12 0x20ea1a2c3f11299) (w 0xd1436743f18d72 0xd16292852b0d1a 0x3ea2304c99d16f9 0x182243ace9f13a6))) (q (q (w 0x38742cb8599169a 0x190c4b38451089e 0x15ec7d488e91d3e 0x1fdc2e9499d8466) (w 0x286421c82590d86 0x178432185ab0cc2 0x3ea41d883b3097a 0x21d44c088e91d3e)) (q (w 0x8cc2bd899d12ce 0x13e457946c39cf2 0x291c7768798933b 0x1aac2bd8cd72006) (w 0x26745954a398d86 0x235c4728717133b 0x267430448d78af6 0x233c1ba499d8af6)))) (q (q (q (w 0x10b443287e910f2 0x15ec4ce88d115ea 0x28e42cb859911ae 0x1fa611986c30d56) (w 0x1fa63f483af12fd 0x335c8018ffd0f41 0x1fa63f486c30af6 0x165c2cc899d11d1)) (q (w 0x1fa636182330fd2 0x1fa446bc70311d1 0x8a45ad47e98d86 0xb3c5c783cf1e2e) (w 0x2e5c2e489cf0cba 0x400c0ff85990b2e 0x1b0c11988e9059f 0x1fa636188d70fd2))) (q (q (w 0x1aac45a89ef172d 0x267645e857b075e 0x22d2167c2cf0e05 0x267442f82cf0d56) (w 0x8cc36187e9117a 0x367c5fa86ca859f 0x16fa361c5970b32 0x1fa652081e9176e)) (q (w 0x253c4cec1bb0b7d 0x22424f7c3670886 0xcfc3ce4a399d8e 0x6ec38a4b0591da) (w 0xbac1ef8abd06ce 0x1c561d78a39160a 0x54c3cd89d30f39 0x400c7f783af0e2a)))))))) (q (q (q (q (q (q (q (w 0x2f5238ac57b19ae 0x182430684190d02 0x165c2cc86c315ea 0x8cc1eb804f0e2a) (w 0x334238ac2cf1b3e 0x253c0dd8cb10a86 0xe3436786cb06ce 0x400c7f783af1396)) (q (w 0xb3c119857b19ae 0x1a042f745438e2a 0x18242f7c60d0832 0x1c562cc86c315ea) (w 0xb3c6cf85430b2e 0xbac36e83de8a87 0x15142f4868a960b 0x253c74c811f129a))) (q (q (w 0x1a4c36786cb06ce 0xe347b888c70db2 0x2c161eb804f160a 0x2c1443489d310cd) (w 0x2d3621c85d2960b 0x28642d5866105ce 0x219c4308643097a 0xecc3eb885b10d2)) (q (w 0x13c58283af0762 0xb9e2f086bd07ae 0x146c25c84bb07f1 0x2f8c12c8b4c960b) (w 0x218425e8a190b56 0x1f5c42d886910ce 0x9661d783b10766 0x1f023ebc9d31fcd)))) (q (q (q (w 0x1f5c47688671ff6 0x9641738fd71fc2 0x15ec2f085430e06 0x96616786bd0466) (w 0xb9e44786b91049 0x150e47186b91065 0x3bc23ebc9cb0fd1 0x964119857b19ae)) (q (w 0x15ec3eb82cf1b3e 0x9641678d9f0466 0x1fa61d78fc88faf 0x1a423ebc2590fae) (w 0x2d362a08d17181a 0x272c36789ef0d95 0x335c6bd8b5893df 0x15ec4f74b598af6))) (q (q (w 0x34024f7cd9f15ea 0x27bc3d78a491dd2 0xb3c12c857b16b2 0x1f5e12c87e90fae) (w 0xb3c11983491481 0x291c292859b080e 0x1fa412c87d711a6 0x367c520425984b2)) (q (w 0x319c3408bd28faf 0x9623f4c60d0832 0x149454849ef87a2 0x1b3c1f68cd11ae2) (w 0x272c1e7804f1f72 0xed47db4a918af6 0x400c6bd8a911472 0x13c4f782330af6))))) (q (q (q (q (w 0x28e612c82cf079e 0x1b0c30487e90b7d 0x165c2cc81ff15ea 0x367c1e78a390fd3) (w 0x1a2251cc2cf04b2 0x1daa548c6cb0bd2 0x222c3d988911d82 0x37343e04b5b9112)) (q (w 0x7247ed4b638f86 0x23b44628779097a 0xe145ad8b631aea 0x1d0a5bec6790d9e) (w 0x2d6c75d83851d6a 0x222444988911ad2 0x2e060e48bb296b7 0x3ad43a781cd1765))) (q (q (w 0x35945c08779070a 0x2d8c6ba88ed118a 0x13c5be869f16b6 0x19e42bd8533079e) (w 0x1f0a5adc59f1aba 0x1c0c5ad4b63998e 0xb3c12c82331472 0x2b0c6564a3993de)) (q (w 0x2bd45a68b5b89f2 0xe342bd85cb16b2 0x28e44f782cf1b3e 0x335c2218086969b) (w 0x2df66cf8a410d96 0x2d6651c89ef16b1 0x333c15683c71d65 0x1a0409380091c4e)))) (q (q (q (w 0x25241c2853d0a1a 0x2bd42df8c67087a 0x2df434f8b5903fe 0x367c119838d169a) (w 0x28e44f782cf04b2 0x239435c883484b3 0x2d365ad8a46855b 0x2d325acc6b90e79)) (q (w 0x27bc51c825911a6 0x367c3f442598af6 0x2a4429e47e9879e 0x28e6292852b13df) (w 0x1c542bd90031dc9 0x22cc16782331472 0x1c0c772471584b2 0x964119857b0e2a))) (q (q (w 0x335c4e587d68e2b 0x217c1d782330af6 0x272e16782590e2a 0x6ec0fe8c590e8d) (w 0xd9c17b83de969b 0x16fc66d8c670e8e 0x272c2cb8af5169a 0x8cc45c88b3059e)) (q (w 0x272e12c885f075e 0x10a4580cfb31601 0x3f94631811f0a8a 0x125c2d781bb1fbe) (w 0x291c292859b091e 0x12f446987150af6 0x22e444389cb115e 0x308a38ac23304b2)))))) (q (q (q (q (q (w 0x13c45b8b0b1c96 0x335c3c990030816 0xe343f48a39079e 0xb3c38a82591166) (w 0x3b7a3f4c2591f9a 0x7243b78a19070a 0x3adc25e83d10f6e 0x22dc5d981bb1aba)) (q (w 0xb3c38a857b0e06 0x221c3f488af0b3e 0x1c5611982591172 0x1a0459189c1116d) (w 0x96445c857b148e 0x122411987d70d26 0x234c38a83450b36 0x9663f4838d059e))) (q (q (w 0x9642bd90031f55 0x3a142f786c2859f 0x165c2cc8af50c12 0xb3e12c88e1059e) (w 0x233444c84bd1fa9 0x6e408f8780868b 0x1bf45d9809103c2 0x2ebc4ae815f068a)) (q (w 0x114453c87c91ee2 0x167c466870311e2 0x22fc44c857b059e 0x8cc12c88f710de) (w 0xd1627385be8467 0x8cc1f8c3f111d5 0xf447fa423384b2 0x15ec167870311e2)))) (q (q (q (w 0x8cc12c8899117e 0x3fca119c25907e2 0x3be446342598382 0x231c4e988c4859f) (w 0x1bf6148863a8bdf 0x1c5644384bd1171 0x1fa627382030b7d 0x3ea249ac41b1269)) (q (w 0x33242d649cb934e 0x176c5da4b4d915e 0x2312116c5d9045a 0xcfc3ca45db9ff2) (w 0x3a7c5d98980867f 0x1e540e087b896b7 0x1a425bece5d10c2 0x2e7e2a08c4f01e2))) (q (q (w 0x50a5dbc3091139 0x1f0a5e9c1030236 0x1e4a5eac7b3097a 0x22225eec85f03b6) (w 0xcfe46288af067e 0x2fd64cf8f0510c1 0x2e3c2a2802b18bd 0xd12658c5c90832)) (q (w 0x25346994345840e 0x3dd44bf4cc7866a 0x6ec2d18a5705b6 0x1eba664c59f19a2) (w 0x216c433878d14f6 0x2abc4fc8e24999f 0x295c16d8ccf07c6 0x6ec66481ed0af6))))) (q (q (q (q (w 0x33262cf85a319a2 0x13c41e83dd0e7d 0xf7609383d707aa 0x1f415d82b30ce1) (w 0xe7c1ce80b300ca 0xf745a58fbb07a6 0x3c42f48aeb09d6 0x150429e8a471896)) (q (w 0x14ac1c78a310d1a 0x332420484050a4a 0x3eb466b82330af6 0x3e0441e407d8b3e) (w 0x38541758f748577 0xf54667837707c2 0x382c71243dd8af6 0x1f22557ce15155e))) (q (q (w 0x1e8c53dc8f114f6 0xf740184cc99132 0x15ec11982bb07a6 0xf762cf807d19ae) (w 0x33b63ad81d30f05 0x342e4bf825907aa 0x9667f8825919d9 0x1f415d8d0b07b9)) (q (w 0x22621eec57b0466 0xeec53d4ced9bea 0x333c55783e294f7 0xf4c0188d1d0af6) (w 0x168c66b820307aa 0x1f411982bb07ba 0x3a121eec57b0b3e 0xf74668487590ea)))) (q (q (q (w 0x35443e143dd8b3e 0xf740dd8cd0955f 0x1fac42843dd8b3e 0x342e420884f10ae) (w 0x21d46768a7b1c39 0x170c68583d5199e 0x15ec03e83dd071e 0x400c474407d8466)) (q (w 0x21ba03ec07d07bb 0x39e243ac7a30382 0xf447d8407d80fa 0x1f41e6807d0466) (w 0x269c2a1407d87ba 0xf7652384f905ce 0x367c1118ac11f9a 0x167c03e857b1f0e))) (q (q (w 0xf4c15d4a7b99ae 0xaee1ea82ba999f 0x216c7248ced0db5 0x1e7469887349a6b) (w 0x39cc3a04d698f36 0x219c3d788691ae3 0x347469a8d6913ce 0x33b46c64d359992)) (q (w 0x216c3b587b3104a 0x1dec1b588349ad3 0xeec57489b31b7b 0x1e7463b87589beb) (w 0x1eba6facdf50f12 0x37d43c688671206 0x34d41018cc91ad2 0x15ec66780310576))))))) (q (q (q (q (q (q (w 0x6ec53d8cd70466 0x354445c42bb8b3e 0x22fc3c9885f116e 0xaee53d857b0576) (w 0x1e4e6cf8a391e85 0x21443d68e730e7d 0x28e61e68841109e 0x22dc45c8efb0e8d)) (q (w 0xc451c8887117e 0xaec5858207079e 0x29ec3c985a319a2 0x167c03e8cd70466) (w 0x2b344f387ae8577 0x1e6404789ea8f27 0x35a43c987830f12 0x226456687c88f27))) (q (q (w 0xc6401882030f26 0x9cc16d855b0596 0xc4c31d8a570c2a 0x291c609861d178e) (w 0x6ec2d184951b3e 0xaec8018b6b19a2 0xc62cf807d19ae 0x32a443289eb1041)) (q (w 0xc449887d68597 0x2dac60985a3092a 0x367c15d9003148e 0x102a018ccd700fa) (w 0x166467a85b51ea2 0x32f4423407d8b2e 0xf5415dc8410e7e 0x6ec119857b03ce)))) (q (q (q (w 0x211a189c03100fa 0x213c3d6873f1d56 0x33622cfc3d31082 0x8a476b461d9b56) (w 0x7d41e98a9a8f27 0x1f40dd857b0b3e 0x167e18980310466 0x2112498cd9f1619)) (q (w 0x24c4119859f07a6 0x19ca2cfc03100fa 0x27ae5ef8a57188a 0xe9403283fd1281) (w 0x3d4453e860b13d6 0x3f3c10780b30576 0x6ec7d682330af6 0x1f40c98189032a))) (q (q (w 0x3dd20c9c3130062 0x3c7a4f5c1bb05b6 0x295c2058a398a4a 0x149430e49eb93d6) (w 0xcbc7048a570816 0x6ec1168fc513d6 0x7d454d81f500fa 0x6ec119857b0326)) (q (w 0xc403e893111a6 0x324a0c9c59f0626 0x20a45a6836d03ea 0x13c0c9885f117a) (w 0x6ec2bd89310b3e 0x3a120c9c03100fa 0x1f40c988e1161a 0xf4c425407d8062))))) (q (q (q (q (w 0x165c2cc8cf50816 0x1abc58688548327 0xc40c9884b103e 0x32f439b41938466) (w 0x2a542288fa88627 0x1d54357873c86db 0x26044b3831306da 0xdb67a88ac08627)) (q (w 0x2bd20c9c3d30325 0x212c15d859f99ea 0x8b420542bb8af6 0x22f62cb859919ea) (w 0x238642d8cbd0e81 0x3f3c1b683d50625 0x8cc2bd82bb117a 0x24fa15dc1930062))) (q (q (w 0x3a32189c30f062a 0x167c49889eb8466 0x29ee01882331096 0x171c0cf8069043d) (w 0x102c518852d071e 0x234c36089e114ae 0x1abc1d38ae10b5a 0x3ea4612814d0d8a)) (q (w 0x2c142d64a958af6 0x2a5446e85610942 0x3ea42288c2502ae 0x14cc4b38979011e) (w 0x13c4c0822d0cf2 0x22f403e82bb07aa 0x15ec018819314f6 0x22f44988e8512fe)))) (q (q (q (w 0x39e203ec1930062 0x1f4459859f1262 0x22f44c0407d8062 0x167e1ea8f268577) (w 0x25fc459c1cf12f1 0x8cc74682bb07aa 0x24c4018819300fa 0x1f60188193117a)) (q (w 0x88c602419391d2 0xaee2cc8d9f15ea 0x29ee2288f190ac1 0xaec469857b07b9) (w 0x172c1c780310326 0x1f603e8fcd00fa 0x1f40c9c3cd13d5 0xf7645e89308577))) (q (q (w 0x3bda45ec1ff17c1 0x22f4423859b12ca 0x2104427804f08a2 0x172c1c783cd1096) (w 0xaec11983cf07ba 0x211215dc07d0062 0x8cc15d83dd879a 0x1664304407d80fa)) (q (w 0x2b543f542bb8b2e 0x215c42889a709f2 0x212e2bd8841109e 0xbac7058ce51431) (w 0x225c4488893104a 0x13c4e5889910b6 0xf4c15d84f90af6 0x347464d84808577)))))) (q (q (q (q (q (w 0x22f60b1821e8903 0x2d6a0b6c16d1c79 0x259c4c0897f1166 0x212c15d857b07aa) (w 0xaee119803100fa 0x2bd2425c4bd11d9 0x18246cf868116ba 0x18262cb85990d86)) (q (w 0x85c38f8bf11431 0x274c25e83b714e2 0x20f4428884708a2 0x2104427884910ae) (w 0x231a10bc5e10fa6 0x1b0e46688c50fd6 0x22644488e490c51 0x1f4e1228dfe8e3f))) (q (q (w 0x1fae3488ad11281 0x212621282490bed 0x19e42bd83d3042d 0xaec304807d0466) (w 0xa541d242178062 0x2ccc66c800f02c6 0x37040cf48b39a76 0xe2409c81370236)) (q (w 0x166c24b88b30452 0x27bc369852b0d06 0x2b4429e85e907aa 0x170c68583a30a82) (w 0x1f40188609042e 0x22f2459c2bb0466 0x114442548bd82ce 0x1512425c4a50946)))) (q (q (q (w 0x1b3c2f48d3b1b26 0xf5414186cb14b6 0x24c645e821f074a 0xe224b2c57b1549) (w 0xa5452d86cf045e 0x2e640908965074a 0xb3c46649658012 0x1a044b289309397)) (q (w 0x22cc27c850d0d0e 0xaec10b85c31a16 0x22ce119807d0062 0x37468e83e511c1) (w 0x3694135859b091e 0x296c369852b06ce 0x15ec2e186c31502 0x183c1ea8b33009e))) (q (q (w 0x170c1198d0b1d62 0x6540ce83a70af6 0x22cc1e183c11a76 0xc430485c31a16) (w 0x85c15d823300fa 0x13c1758e7a833b 0x215c41e8851108e 0x1f6a361c841109e)) (q (w 0x2ee2459c16702c6 0x201c4498e491632 0x201e30488991112 0x272c17589cd1771) (w 0x23860278861118e 0x58c0b68bb30e11 0x86c1d2416d82ce 0x1fae3f589410a1a))))) (q (q (q (q (w 0xa0c032807f1095 0x10340b687eb0022 0xf544708c5f15fe 0x1b0c4038c1f092e) (w 0x5b6203857b0c12 0x5b400484251881 0x5145c0875e82db 0x4472a80130d92)) (q (w 0x1a2c29d88c11c8e 0xe6462f8aff0d22 0xf0c60f83d51772 0x30fc30785f2892f) (w 0x125c0048425001a 0x5b40cd83c3032a 0x1b0c60f8407100e 0xe3c2cd857b0c12))) (q (q (w 0xaec3048217033a 0x1f47d680310466 0xf4c554880a82db 0x190c73c8609115e) (w 0x211442f88b71172 0x8cc0b68887117e 0x64c0b6c07d0062 0x21047438a6e8327)) (q (w 0x11441e7804f07a2 0x21044278851108e 0x64c1ee8609079a 0x1f4018823302da) (w 0x38dc17588ec82db 0x6760b688e88327 0x85e42686b9103d 0x16fa0c9c19310cd)))) (q (q (q (w 0x14f40fc82bb887a 0x158427c86910c3a 0x13c1ea819308a2 0x2bd417385cb07a6) (w 0x67411982171b3e 0x15ec018807d02da 0x5b41198217079a 0xd1c2cf85ac87bb)) (q (w 0x3924449888f151a 0x222444588711132 0x8cc1e98216892f 0x29ec0c9459f82da) (w 0x125c2cf804f07aa 0x85c35e86790af6 0x11e44698233033a 0x172c1c783dd0b36))) (q (q (w 0x85c1e6807d02da 0x1eda0c9c16d0466 0x20a41ea8a05011e 0x2114443885f05d6) (w 0x202c1e688b50466 0x64c42288b90b3e 0x1f6119807d02da 0x5b624a84890515)) (q (w 0x23a20c9c3d313d5 0x1f44e78af51962 0x64e01885990326 0x64e0c988d700f9) (w 0x67620384090b35 0x1824119c233042d 0x19444df428b8062 0x325c19c86d303fa))))))))) (q (q (q (q (q (q (q (q (w 0x367c111861312b2 0x7f424083a487bb 0xe920c4c1950312 0x197415781670786) (w 0x1a045918b2108e2 0x110c21e86cb0a7a 0x13c2cc81890b7e 0x367c57a83dd07aa)) (q (w 0x1f414583d30b2e 0x3d8415d41898062 0x6246fb861d0a7a 0xa2c6cf8af507aa) (w 0xf34018807d0326 0x8ca0c4c1930516 0x6560c4807d0e06 0xd9c1a98add1b2d))) (q (q (w 0x359c34f86cf0596 0x9cc1cd83a117be 0x18ec16d83d50c2a 0x67452b866f0ca6) (w 0x13c2448495091e 0x20d20b6c59b02da 0x1f5a0cec8e5047e 0x5b431a8a470d02)) (q (w 0x122424a81930062 0x1c0c5b5859b032a 0xc603e818911a6 0xc601883cd0329) (w 0x16fa03ec1cd1979 0x216a0b6c4e703e2 0x75c39b41899c26 0x76c46341938f06)))) (q (q (q (w 0x73c3e341958f3a 0x73c3d542339196 0x1854337423f9056 0xaee0b3819e8517) (w 0x13ac0c9cfc30325 0x33ea165c1bb0b7e 0xe6e0188a4716d6 0xe8635786b511f1)) (q (w 0xe8441b86a91071 0x101e275875287bb 0xe6a240cb5515e9 0x1cec5e2839b9442) (w 0x125e46d88a90b6e 0x28422ccc6150fd9 0x161458d459f86fa 0x1c6a304c4510be7))) (q (q (w 0x156c33946c3861a 0x180433b47038ca2 0x2132300c22904ca 0x1cba3f5c799076a) (w 0x2c823f6c3391442 0x20ca334c4df0cd2 0x1614587480788a2 0x2e6c52b85a29017)) (q (w 0x21361e7804e9097 0x26a454cdb10e89 0x19342a28127156a 0x235e4738d9b083e) (w 0x232446b8bb31129 0x6ec10381ef0402 0x235e2fc8a8483df 0x238650d80951ea9))))) (q (q (q (q (w 0x17e430389fb11e5 0x107c40c824b0bea 0x23843a98963096e 0x23961d08d9b11ce) (w 0x232478a89ab0b5d 0xf9c71385bb0346 0x14a436783cd07da 0x102c5938ecf1462)) (q (w 0x39b425984b7090e 0x205c0928121004a 0x366c20f88db17ca 0x31b247cc3a111ce) (w 0x107c2338235187e 0xbac16c804e9263 0x181c47983e505b6 0x71c1b582350c66))) (q (q (w 0x39b43be85f70bea 0x484012802b10d6 0x24c440b88f9024a 0x366c20f83a10012) (w 0x160447d48f991ce 0x214c26d8a791192 0x23cc17b83d30ea6 0x17e462f844b0cce)) (q (w 0x23cc45d8235035a 0x12dc1d08ecf153e 0x23e47aa846b1002 0x366c20f8b53080a) (w 0xf5c3e2480191ce 0x107c62f88010f8b 0x23e47aa846b046a 0x3d542348d9b11ce)))) (q (q (q (w 0x200647c8d9b11ce 0x11ac11a83cf18bd 0x23e4400886b1eaa 0x20064738d9b083e) (w 0x2e2c1d08d5d11c9 0x366c0048801083e 0x31fc77748e591ce 0x1d4c472886b1d9e)) (q (w 0x29404a88191cda 0x200450d841f1716 0x23966cd83a111ce 0x30e247ccfb31ea9) (w 0x3cfc4798a6305da 0x31cc27f82350c2e 0x16447287531032 0x3ecc47c88e11716))) (q (q (w 0x258c50d807f164e 0x366c46d841f1002 0x115c499480191ce 0x35044fd48e185d6) (w 0x2322472c8010ea6 0x24c625b84bd0b7e 0x23243cf8d4d11f5 0x156473485bb1d6a)) (q (w 0x199c16d83f306b2 0x236c47282011262 0x1b3c6ae8801112a 0x36644798bcb0bf2) (w 0x25961d088e7070a 0x3ad446481c30f3d 0xd642ac8e690b76 0x1b3c46d8a4307e6)))))) (q (q (q (q (q (w 0x6ec4988bcb0bf2 0x35741e88e6d12ca 0x239c1c28d9911e6 0x273e40088950742) (w 0x6fc4648f8d0f3d 0x6ec4e78753039a 0x236c1e88e6d12ca 0x239c1d08bcb0c1a)) (q (w 0x53c1a64965909a 0x2656429879f132a 0x10c423e851d0721 0x128c250891f0b5e) (w 0x1d4c7648e6d0106 0x7e40fa81e51192 0x1aec357887f11b2 0x21ac0968801112a))) (q (q (w 0x26524e7c1bb12ca 0x259443589eb87a6 0x6ec4e787c513df 0x273e25f84a28f8b) (w 0x1d4c6bb88c9081a 0x47c0f581ed0a8a 0x27ee6cd8801112a 0x39a432889e10069)) (q (w 0x35b41aa8367046a 0x23844798a9f1b32 0x1f1440c89fb1cda 0x225447388db1666) (w 0x259443583a11002 0x1ba400c47c58376 0x20c17b83e30772 0x2af41ea88528033)))) (q (q (q (w 0x13a4fdc96510d6 0x290e1758a1187ae 0x27ee4b2886b13f6 0x2a7c6cc83551a7d) (w 0x2d2c4fd88f314f7 0x27ee1d08d9b11ce 0xaac383805905b1 0x2a160d081a901ee)) (q (w 0x4f4383809301a5 0x15ec2d74a8d81da 0x1cc5468a85152b 0xf9416d82f70ea6) (w 0x1f144f786cb0bda 0x21ac470804f097a 0xd9c400889512ca 0x236c1d083871cd2))) (q (q (w 0xe844738a7b11e6 0x1b3c69f89fb1cda 0x15042a28b991a7e 0x27be1d088e71b36) (w 0xdfc0a2835b0d9d 0x27be3e283a113de 0x1e7c429806f0575 0xf841d383bb075e)) (q (w 0xdfc1c381371cd2 0x21ac1d088db06ce 0x46c38387c512ca 0xaee6cd89ef0242) (w 0xebc542c3d310a5 0x1d4c1b48018951b 0x23640cf806907c2 0x2a343e2812d0fe6))))) (q (q (q (q (w 0x366447988e1009e 0x22544fd8e6d11ce 0x46c38382bb1002 0x259443589ef0242) (w 0x68200cc3a11b36 0x1145d6836980d2 0x641ac86d10c1a 0x1c1c46d8aab1176)) (q (w 0x12f44f781210236 0x22544738d9911e6 0x42419d822b1002 0x366c15d87c51a66) (w 0x160445d40198742 0x1c1c00c81690b5e 0x12f44f781210236 0x366c15d8d9911e6))) (q (q (w 0x200444a83a111ce 0x20046a688948033 0x239c6cc8ecc8677 0xe8415d8801112a) (w 0xbf41818e689537 0x24c0d0813501a6 0x19243a94aa580d2 0x160445d8169154a)) (q (w 0x1e7c00c8a9b0af6 0x23840278a8d0676 0x1c1c15d8d9911e6 0x236c4f7811b0242) (w 0x366c400889511ce 0x1f144b2886b0742 0x13a00cc9fb1cda 0x23844ca82bb87a6)))) (q (q (q (w 0x2f145ec88f315ea 0x6446485bb0b7e 0x239c46d89fb1cda 0x21ac1d08801112a) (w 0x2ba200cc7c512ca 0x6447d433b874e 0x1b3c1b383de8033 0xd6c0a2470785d6)) (q (w 0x23cc3838d3f06fe 0x214c47d8a7b075e 0x2d2c1eb83d51032 0xe846cd88e7023e) (w 0xd6e3e2896510d6 0x23243a986050f3d 0x39b40e781cb0382 0x2594435801906b6))) (q (q (w 0x1644240401991b6 0x128a240c8db06b7 0x2e6c29387c59216 0x20c48b88f3153e) (w 0x16dc0fe84b70ea6 0x239c46d84810b76 0x71c1b58801112a 0x366c1d080190efa)) (q (w 0x643be81c713d6 0x19d477784069217 0x23cc1f2860705b6 0xe84485881911c2) (w 0xdac400889511ce 0x101e00c877d038e 0x247c2ab8e1f11f5 0x19d46c684b70b5e))))))) (q (q (q (q (q (q (w 0xf9430382db05c6 0x21fc46c88e111e6 0x225447383a10fe6 0x1df40e3836b1002) (w 0x242e20388c90032 0x32406080e919b1 0xf4c16c89950792 0xe24328862f048a)) (q (w 0x3e243518527046a 0x102c54f8d990a56 0xc2401a86750922 0xe8446d8607176e) (w 0x1df40e383db1b36 0x39b4485804f0032 0x155c38540c191ce 0xea454240c98aa6))) (q (q (w 0xf924b2cbf1048b 0x25946c64995838e 0x242c02787f30192 0xdac20388c9132a) (w 0x236443f80190efa 0x2ecc23e801a92cb 0x363200dc4bd0e1e 0x2fc4485804f048a)) (q (w 0x1fcc35d81c70036 0x101c46488f3132a 0x225400c877d06d6 0x259446c86b91002) (w 0x1df420388c90aae 0x12f42d888f30032 0x200444a80c111e6 0x232400c877d038e)))) (q (q (q (w 0xe2200dce6d080e 0x36643e980c186aa 0x23cc251840d153e 0x1d4c7648083122e) (w 0x2324485804f0036 0xf6c1b581c7080e 0x200444a88e70742 0x6e00c877d1cda)) (q (w 0x160445d8a7b0ae1 0x2a4c2d7844b0af6 0xe844008895097e 0x1f12122c8fb11ce) (w 0x232424b8a7b096e 0xe8404181c5048a 0x225447386bb1b36 0x91600c877d1002))) (q (q (w 0x194411a83cf1ad9 0x138c205859f1cd2 0xc5c322889d006a 0x181c2cc82450ea6) (w 0x91647383a111b6 0x13b4203c2070b75 0x2f645e18a33080a 0x12c0468718892f)) (q (w 0x158c2b284a309fa 0x14f40a880df081a 0x28c429288bb024e 0x16ec3cf857b1442) (w 0x81c4d08519025e 0x21fc46d84ed0816 0x225435d8d9b0fe6 0x21ac12280191002))))) (q (q (q (q (w 0x12e25b8e6d0036 0x13f6435808f1099 0x1bbc389870d08b1 0x161c2c085570de2) (w 0x128c2508bb30b62 0x7ba22cc1c917c6 0x11620f7c1fb1c42 0x11e427088c909fa)) (q (w 0x2f6424b85f90096 0x21fc46c88db096e 0x200444a86bb0d72 0x91447980190efa) (w 0x21ac1d087531cda 0x2eaa025c8fb0036 0x2e020fdc01d1832 0x1e7c67988c90b16))) (q (q (w 0x2f6c1f9445980e6 0x39a41be859f0d9e 0x225446d81fb08b2 0x23cc00c877d1002) (w 0x239c1d08d5d048a 0x17e433341fb91f6 0x39a41be86d308b3 0x236c0fd82db0616)) (q (w 0x24c447383a11aba 0x200444a824511e6 0x23220fdc86b0ea6 0x12c0fd820703de) (w 0x21ac12288f311f6 0x12e3a98e6d0036 0x7be00d83cf10d5 0xbb447288d71b29)))) (q (q (q (w 0x128c20681ef1032 0x12c05c80830982 0x6c435824511e6 0x39b4400889511ce) (w 0x21ac63b88188037 0x643be83d107ae 0x12042dd404b8036 0x7840e988c90f3e)) (q (w 0xf4443541ef8376 0x1df4473804b03de 0x12e6cd801b0032 0x1e7c0b08a7b0ae9) (w 0x15ec2c0858b1176 0x214c0f088fb17ce 0x1df41e883d510d6 0x12c479801b0032))) (q (q (w 0x3e4200cc8e70742 0x644648a7b178a 0x239c00d804b11e6 0x6646d83a11b36) (w 0xfe2025c0950965 0x19920f7c51b0a6a 0x7ee26185af0906 0x1b4c3678613151d)) (q (w 0xe8604784a2848b 0x120625c857f0b5d 0x29da241c6130ce9 0xd224bcae7056a) (w 0x96c2e944fd8ca2 0x6600c883684b7 0x6822ccc0951c7d 0x187a2cfc06902be)))))) (q (q (q (q (q (w 0x8f4019470f8456 0xb7c1728ae3058e 0xce13c80811afe 0x112c11ec08f0949) (w 0x1d4e03f84a48e33 0x12d23bec4b7093d 0x3cc666479f97a2 0x130425147c582ea)) (q (w 0x1fce2c28a508fa7 0x200609281230fb1 0x2f7a40cc4510acd 0x1ea431f80c7059a) (w 0x122423842cd88ce 0x23146bf87b8906f 0x185460748538e92 0xddc4f1486b8da6))) (q (q (w 0x22561d689b690ff 0x2c245dc9b71041 0x26a2058c1b907ae 0x12dc25048c98c2a) (w 0x56c2b348d78b6e 0x30942bd88d691b3 0x368c7b648d788a2 0x18d42438b2091b7)) (q (w 0x23ce0e38b2891cb 0x1ed247dc4dd0ce5 0x18de31b801f07aa 0x18dc42e83cd003d) (w 0x242e4ac8f8c8c6f 0x245e03a84e301b9 0x20ca498c1030341 0x1c824b2c8a50d76)))) (q (q (q (w 0x3aa43a2472186a2 0x37e439087df1bda 0x1ae44c588a7074e 0xba470347218f6a) (w 0x1f7e31b87451152 0x210c1d180f7044d 0x22ac26e8a1d0136 0xf5445386b90fbe)) (q (w 0xf4c02783cd10ba 0x22a62f486ca9087 0xa5439c8063096a 0xf4c117869f183e) (w 0x183c34e86ca8e73 0xa0c5f48d671252 0x198c2e18a609157 0x229c32182eb0c52))) (q (q (w 0xaa4157803512de 0x217449d8dd90452 0x9cc1e9804f079a 0x37c43a2498b803e) (w 0x1ce44c582951156 0x24ec6ec88a104e6 0xf543da88271b36 0xf4c02783cd10ba)) (q (w 0x2dda455c965003e 0x2f324c5c2db05d2 0x1c841d28a9f0d06 0x366c49d8dd9114e) (w 0xf3442e83d5104e 0x22ac00f83d3009e 0x192e31b864a8e43 0x25bc5dc86431399))))) (q (q (q (q (w 0x24ec6ec864b0d06 0x7c1e983cd10ba 0x22ac1d288271b36 0x13c4c589650e42) (w 0x7c1e6885d07a6 0xcec49d88270d72 0xf4c02786370e42 0xcee00f83cd10ba)) (q (w 0xedc1dc84370ba5 0x1b5c331866504a2 0x115464c86411de6 0x229c349869d0816) (w 0x25bc60f86f9166a 0x22843ee85c91692 0x262c6cd86af1bb2 0xf3442e83d3009e))) (q (q (w 0x24ec41386b9003e 0x3dcc2c28ca684a3 0x255c37281750f22 0x286425b8a1d0136) (w 0x1f7c4b286b91316 0xf3442e83d3009e 0xcec421865f07aa 0x366c6ec893b04a2)) (q (w 0x946456801f104e 0x29dc3a285511011 0x38d445082db05d2 0x94444288e1114e) (w 0xf4c3da885d009e 0x18dc00f83d5079a 0x209c6cd893b1bb2 0x8ac117831a84a3)))) (q (q (q (w 0xcee26585ae8637 0x1b4a2e9c37d1cb5 0x30aa060c6cb0182 0x24a425884b308b6) (w 0x1b960fc890a8c97 0x181c3698355153d 0x1c8e5d687228e43 0x1a16342839f0ae9)) (q (w 0x14942b580f70a21 0x1e467be88208e8b 0x15e4531850f1661 0x14ac49447dd989a) (w 0x5bc07a80af0d1a 0x1f742b58c5f043e 0x1f7e25684b5045a 0x2c24295839f0d19))) (q (q (w 0x9c5318bad0816 0x1f742b587df0152 0x8b4256848f096a 0xf3468e82c4873f) (w 0xb1c77e82408ad7 0x8dc2b58241858a 0x313402784d514c6 0x16c04a80591332)) (q (w 0x1fc256822d073e 0x152c385439f896a 0x2a8c41d454b8a92 0x1f765f788388ad7) (w 0x15d23efc4e51441 0x2c4221dc5710876 0x59c384482788a2 0x240c47b484382c6)))))))) (q (q (q (q (q (q (w 0x221661187c890bb 0x239a450ce9b10c1 0x1fc50248ab8a12 0xfec313887a915b) (w 0x1ac400c462787ee 0x255e1d48bf091cf 0x2fa41578631052d 0x2b4c2d7429785b2)) (q (w 0x17b414b42af94f2 0x360447d84b10966 0xa5e26e83090142 0x2dd2170c46705c1) (w 0x3bc4bd45ed890e 0x262e0fa8cee92f7 0x24224cac2eb0cc9 0x280425849a188ce))) (q (q (w 0x184630884489353 0x3724e6c163033d 0x29bc44c49e38402 0x27742bc49eb919a) (w 0x72c32449dd8aee 0x230c0e4877693df 0x71c45049fb8f7e 0x280654087710f72)) (q (w 0x1cca518c3a71be5 0xbac50c4a338a9e 0x2a06359801894c3 0x2a1657a81fd0b75) (w 0x1452546c3bb1d51 0x2f543304a8f8a4e 0x23dc175886e9527 0x2a3e54786ce9537)))) (q (q (q (w 0x1ee2552c4650c75 0x59c1b44ac199fe 0x2b360dd8b7d0cb6 0x231a569cca110c1) (w 0x196a56accc51a36 0x8d256ec1bb01a6 0x2b866368a1b08d6 0x3baa582c9210b5d)) (q (w 0x128a035c00900d6 0xcfc42345378a6e 0x2234205433f9356 0x219a446c4e709b6) (w 0x198454d82eb0c86 0x1f3c37646618cce 0x148c2eb869b0e4e 0x2c7457786db054e))) (q (q (w 0x339c0a88187030a 0x161435686b30d76 0x26cc1dd83e304ae 0x21820c3c6bb1042) (w 0x37ba12bc85b1d56 0x201c26642a78b02 0x20d455a84968baf 0x2032376c58119aa)) (q (w 0x1c4c02647278aa2 0x1bc42b085630c86 0x131c2a48535068e 0x16bc2d68bb30986) (w 0x20b441186ad0d66 0x20d4026c5810d76 0x2a04376873d0e4e 0x14cc6ec86ad1072))))) (q (q (q (q (w 0x125a29ac6bb1056 0x20922a4c2311bc6 0x23c15d46ed8536 0x7f478186ec8de3) (w 0x8c437883d314be 0x198c21b825a8463 0x9fc3218a61086f 0x1bd437b82430002)) (q (w 0xedc12a86e90dd6 0x24cc57482c3058a 0x8c415d800185d6 0x20b429a8549106a) (w 0x20e43e787891bb2 0x1aec29982990f56 0x25a40c386ad0d6e 0x2cdc6e542319502))) (q (q (w 0x9946cc42438d3e 0x32ec16d82431cfe 0x1ab441c855d0c0e 0x376454085c9105e) (w 0x2121c6bb0a66 0x90c41a89bb04ea 0x2a042e185c91066 0x37643e786ad0d6e)) (q (w 0x635d882d0a66 0x460f8aff1cfd 0x2a042ae83d3009e 0x14cc6ec86ad1072) (w 0x2092000c6bb105e 0x13c52f808f1c06 0x2a14415424387a6 0x20bc2fa8415009a)))) (q (q (q (w 0x376435d8825106a 0x7f406d42558a66 0x134530882b096e 0x1254682404d8d76) (w 0x58c076840b1b1e 0x1a443d3845507c6 0x2afc59a828f0436 0x1344b285c91a42)) (q (w 0x95412e824704c2 0x297c04782eb104a 0x90c41a83d3009e 0x1ab441c8a810c1e) (w 0x1aec41785331bb2 0x10147c9404d80fe 0x58c45e85110846 0x1ce41d2424382ce))) (q (q (w 0x13c04788250486 0x17241d1832f00fe 0x2c546e183d3183e 0x1e246ec8001009a) (w 0x1aec29987ab1072 0x8c4540855d0d5a 0x2bf2000c969030e 0x207a026c6cb19a6)) (q (w 0x20d2000c6bb0002 0x121c25942319b32 0x24044294243896a 0x19fc6f94255918e) (w 0x16040ad83931586 0xe8e30a867484ff 0x263a22ac5dd1de5 0xe041f945358096)))))) (q (q (q (q (q (w 0x6fc3a045dd8622 0x19fe0c9878d0f5e 0x2f1a00dc6b50035 0x134c09f46eb880a) (w 0x1bc6270888c827f 0xce22eec2010bb9 0x79c2cf43398806 0x167e4c88f4a8807)) (q (w 0x3bf237ac9911ead 0x10047b146f7871a 0x1ce600787c48e27 0x29f2035c22900d5) (w 0x367c5e147c59ea2 0x214e2008f42900f 0x1802446c0f318b5 0x84c13e426d84da))) (q (q (w 0x3e607c854084fb 0x10229ac0090a69 0x20bc37640418802 0x102620488528c03) (w 0x10207cc0f101f1 0x1364334404189d2 0xe041bd800c89d3 0x29dc3938cb88cd3)) (q (w 0x24cc50846ed806a 0x214e4ff87aa8e4f 0x30fa480c929186d 0x31cc636841f0012) (w 0x24245b884b092d3 0x27fe340853c9323 0x314252fc681164d 0x30e402743b38766)))) (q (q (q (w 0x81c74787c894fb 0x2c42542c8cd03e6 0x1ed224ec49d1ae6 0x11ba3dac7bf0d6e) (w 0x12743a4446f890e 0x127646288890f72 0x2a6e02c805d1899 0x153c75385810edd)) (q (w 0x2afe29985b10b5e 0x2a42577cf1d108d 0x3c243b84a918d3a 0x19745904b0b83aa) (w 0x19cc733866e961b 0x2c3e64c864f11ca 0x6040bd80530351 0xade15b81a282f7))) (q (q (w 0x51c0a282010089 0x92c12e8792828f 0x1e4e0ad88188403 0x1a4240ccb590e99) (w 0xa4207cc50d01f2 0x27c40c04b199b4e 0x143419986909637 0x24ae224892a9653)) (q (w 0x23c2598c0590301 0x2d3645f88570f26 0x22fa5acc8990f92 0x23dc4f58b5b99ba) (w 0x300c58a49eb9132 0x6ec0d28b7c96d7 0x8ce119886c96e3 0x226a429c8530f8d))))) (q (q (q (q (w 0x3ea25bac14d03ea 0x2dde73c89671bba 0x1dfa5c0c3af1b19 0x2ee63b18bab8d5e) (w 0x2f4a5e1c11b1e45 0x214c1f24bc783ea 0x22625edc2eb0f5e 0x23c4494bdf8b02)) (q (w 0x1a4c5184be18f86 0x3ee08d80fa9463 0x264c3c583bb10ad 0x5ee0bd81a29327) (w 0xf925efcbdf110d 0x144c2bc4be386e6 0x115431f45138aee 0x7d453944558c6a))) (q (q (w 0x1f625f2c0d901ae 0x16c2601c17302de 0x1ca42db4c0583be 0x13643758a9f027e) (w 0x160443746eb8c0e 0x2e1e5c3863a8e53 0x1e5443081d70e91 0x12f442d41d983b2)) (q (w 0x11b45c44c0f90d2 0x3d411583349713 0x14ac368868d0c36 0x172420589dd0a0a) (w 0x119c59185d9175a 0x285c2e885408bb3 0x18ec56d8be90a12 0x176424a848f1606)))) (q (q (q (w 0x17462338b230b92 0x21422ecc5091859 0x2bfc22a49dd897a 0xc141d14b038b92) (w 0xa2e327828a8747 0x1a42611c69f0df1 0x15d462580ef043e 0x1424568846d0a82)) (q (w 0x308c22a4c2b9e26 0x16c425d8db4985b 0x30ac2e54c398b5a 0xe4c1908c531883) (w 0x31162848575029a 0x11b40788d4b0439 0xe4c0a68a17149e 0x1a2434685cb0642))) (w 0x31142bd86d90d26 0xc458a12 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,58034269075629479643529248),(1,2312459644815663563120083932143647),(3,15089733908562725388294),(6,1026919682631073927),(8,1026919682631073931),(9,1026919682631073939),(10,657604719695413264),(12,1982578),(13,16241639479),(14,515043509127709532471063355532),(15,14362820694),(16,1085494517749588166),(24,1094496220117393614),(25,17780452909908651570057190087237705738),(26,1121528814205984944),(32,8892249488366194991249),(37,936862535235281035),(38,616567590367977160247350984861),(39,1425454),(53,53199119357152700186869899),(60,12953460790),(61,515044717463179285298995609736),(62,436899746691670033),(67,123709018349725),(69,563013731605766173),(77,1040445877024596103),(86,932341339932188702),(88,510079659085119510680716787846),(89,927837191354318991),(90,1008893188419584033),(93,1049465722005807314),(95,1121520016569073824),(96,1121523863450353816),(100,123314123386405014953541657),(113,118211594543305),(116,8117414157133615882380),(117,1085491220019667089),(124,133605831139475),(125,64987511238522682488291475),(126,8117436675124839587857),(127,136355885326525),(128,58337054090517623562469515),(130,64383048328715367900954771),(131,436884901942657053),(137,1013430876330533009),(138,1008893188151312417),(139,1053944571010342955),(151,68917073721255861844885649),(152,92918531571846),(159,1121523315909451977),(163,495234353174107023802549567622),(170,136905573802137),(172,508932599234945041),(182,123708548309137),(184,1094503917571063974),(189,4462669911486872350414054800654482),(190,1026944424327389391),(191,981886983818403975),(195,58034269075629479643316253),(196,72543150100180579761258528),(201,711654512695713825),(202,8855446047466539458593),(206,1080990361922691111),(211,1094503917570736158),(214,1044962122311327951),(234,711654513232846881),(236,1008911880117420065),(247,34458075608697675058839570),(253,508960089374588960),(256,8892384612846079893638),(266,711654513233231905),(267,15436562490),(268,91819019944070),(269,94018043199622),(270,98416089710726),(271,124804368777350),(272,14905419600110310195234),(273,1085492869623087313),(274,95117554827398),(275,99515601338502),(278,15504023726),(280,1121523313157210166),(281,9150593972440189042721),(282,16242262243),(285,2089335797133173826439968242941962),(286,355825057190502431),(287,1008893182312103969),(288,72544183090852945235066894),(289,113813212414094),(290,9187564041576040202424),(293,95668787273862),(294,126455112851590),(295,126455515504774),(296,1753174),(297,981871590654828571),(298,4868357728521052536720790210961455),(299,554659404363592176053975769105),(300,864778000343957537),(301,297137347494716231541116469282),(310,8892384607350803603625),(318,262473513392659557448776220682),(319,37783175050993310567456799),(320,292766414727798813),(323,8892398125847945208020),(325,9187564045424129581225),(328,837765199746654346),(329,1053944579064430763),(330,1053937981860438154),(331,1085481322133446801),(333,1026944424327372960),(337,9135411188751258165245873797788206449078548275226),(338,20771540470983943131799324541116284994),(339,37782510941182860168790047),(342,16108011632),(343,512567021671301089449495232543),(347,544751652587908354480348020884),(349,1531950),(352,73446855664506345412321311),(357,8892344040316050350113),(358,4766925871952262943298156806602913),(359,8855491120847081283680),(368,8670996659618042208395),(371,15436726350),(376,1022385842474016842),(380,1094495120404373705),(393,8892168412026620747834),(397,1080969475833340078),(399,8855301946026721869968),(401,562982392705753130),(403,136905439903956),(405,11289920813158069854226),(410,102266662445202),(411,133052988022930),(412,1121528813467541680),(413,508960090381090833),(415,70730425570698809547391072),(417,716158662817660982),(418,123708548587665),(419,20771621605574722358532351492748804162),(420,134705006485564),(422,2398346977999168208922),(429,73148535509391543813988509),(430,6678437513345541177480),(434,71032804635591001771557038),(436,66496823744058005491163275),(438,9187564044875917402320),(439,123617277192009961460531234),(442,20771641885506027784754795814830178338),(443,136349642924089),(444,118479157797546218477649944),(455,133605831188693),(456,2434136767347830231678982132613144),(461,69521647356570215724466376),(463,601708682713224841146840694958),(464,360331405596942367),(465,1121528812326477993),(473,563013732276854829),(494,2031858),(501,716156463526002742),(504,1884284),(508,282280555275775397087943393298),(510,127008022667399),(513,8117283551094550700171),(515,123709823656081),(516,1121529913986040021),(519,4169428079254035374094),(520,12027736550504451858438),(523,995415928602190022),(526,8043694749126906568850),(539,19940712116484829814986598075997716514),(541,66499000698567076326113426),(551,563009333156601885),(554,1058470170803470504),(555,2914842299064660647967),(556,128100688592944),(567,1053962173599563979),(575,72845455256526777952116878),(576,436899196936232992),(577,1121528812326690992),(587,1121528813870252205),(590,579423646275164632418259566672),(614,508950193568473105),(628,72846451650959024357851345),(633,1080987069898670224),(634,1008923428546789520),(635,1080987070167130256),(638,9187564045425672847533),(649,8929210537655118545042),(656,1053911039865626678),(666,7674777888649368551563),(667,400868200961138702),(671,968389382095683719),(673,15705358442),(676,9187573055923462873261),(677,123314123386405015691821122),(678,70124486651089690659840030),(680,1121529914053157077),(684,134706416558269),(685,129206173704365),(693,436897545990701085),(695,1094495670428213395),(716,62871780292669494613074056),(719,1053963273782313099),(720,508960090112655377),(724,1094492920844198035),(729,133055739748507),(734,111611974123661),(736,4612194960923368480800),(738,9187564043226314367183),(739,118211795427475),(741,15705358563),(742,16242229475),(743,1090000867430719627),(744,338961617621986880832025938319984727376056),(745,1121529913448865973),(746,1080993112984207494),(747,70726329821487465503121425),(748,1094495120403947667),(749,8634085138375918829601),(750,869298093518168209),(753,472934588944343054),(758,7564079388915934544008),(759,72544183261979289003458620),(761,562999986166915101),(765,544997684231667760),(767,1026944424864284879),(768,1013426475128963126),(769,436896997979717657),(770,1026944420635943057),(772,4612167953620597694493),(776,8523332621290513440904),(779,8892357580805170086086),(781,1080992019110232232),(782,968389380619354264),(783,1117024664621220008),(787,15704358979),(789,486447588594638895),(795,14362001441),(798,66800715464475091397607563),(802,1085495067505336465),(804,508942496047562769),(805,69823878784447326914224270),(806,127008023109779),(809,1058458625931436205),(811,131957302051020),(812,131957302050988),(813,1008911880251637793),(814,131957301805228),(816,72544183117857504394608687),(820,8412584594056007590023),(831,864778000343892001),(834,9039999091788108751027),(843,8670987639222433071242),(844,1089990971021205705),(845,13724918087124272185396),(848,932325396946477086),(850,134706416484532),(851,136355885252788),(865,9187564032779745763501),(866,309521583406471128460841713695),(867,36574175444396339576045600),(878,1121465032866496569),(879,8486466158039661658246),(880,14315123789751604543522),(881,15089887040847405711394),(882,1085492869622636697),(883,3318029),(884,14499591230488700059682),(885,75264524660127115457077455),(886,75264598474126657527873681),(887,14499591248083033849922),(888,1013426478417846350),(889,990912328437547147),(890,990912328639283339),(891,72544182901655031775617067),(892,1121530463943221474),(893,3186995),(894,71335294236807155785498762),(895,711649014735487006),(896,15101173920),(897,1085496716772851885),(898,1035908187906162790),(899,9187577489143204642863),(900,1080944184179867760),(901,15052993570294320398402),(903,1117024664621220021),(904,8412728729038447321295),(905,9187559534128390643919),(906,8855419053355559501905),(907,74962366992199753001500882),(908,914274159763513375),(909,9187564032779745624237),(910,702641815480746012),(911,8855491110949664440362),(912,136905372786869),(913,71032804604059206840443037),(914,1116972981198831736),(915,716134467521413152),(916,864744461010952256),(918,1053922586415644778),(919,132506252443855),(920,1026919683100868776),(924,8634062628076712550547),(925,136905439977673),(930,121510397894811),(933,810742502202146832),(937,78620383592518),(943,684627416971264024),(958,114904267309126),(962,8265123235304366096417),(963,136904768495777),(968,8855365002466603892790),(969,3948013104425213583391),(975,8634058125027579117706),(979,133605831123122),(980,1058466322915647630),(986,126458199785502),(994,1085496168627806416),(997,1094501717474189519),(998,12416606363),(1000,80273610948662),(1001,508950193299922958),(1002,837749804301860922),(1003,1121530463741853896),(1004,864771402066083904),(1005,927821796849270862),(1006,9150148073741452017718),(1007,8892357587952935330001),(1008,539769061058762446553242501160),(1009,981864992377716826),(1010,1008886590141939808),(1011,7822338331537795268742),(1012,123708548259985),(1013,8486340029207381065789),(1014,75264524628598618926473392),(1016,8486488679886492393677),(1017,73448811145478948190920730),(1018,1117026313418997970),(1020,995409880751382670),(1022,98967590600828),(1024,7932964730244871307328),(1025,130306826453197),(1027,136905439903965),(1028,1085492868750647441),(1029,562999986703786013),(1030,1121528812594897041),(1031,563003285641371677),(1032,614091710584585833374241325254),(1033,436884901674221593),(1034,116009685147786),(1035,118211392749703),(1036,15436218384),(1037,1044962120431968425),(1038,9187564044875917443246),(1043,3948013103325701726225),(1051,995415378242396298),(1057,8855279414832968810608),(1060,1040455773166362759),(1061,72846193360508796485894300),(1062,1581102),(1065,1116998271307816990),(1070,72539681729485454631493661),(1077,1121528813937361065),(1082,864776898683871263),(1087,136352327991353),(1090,70730204065628346663690270),(1094,70730278001249820706267283),(1098,4243043903368260198426),(1101,66497856833787026402918545),(1102,1085494517279621265),(1103,66497856761726133561598091),(1104,8265006119717513207839),(1105,995357646566055968),(1108,1121530463137849543),(1109,126458535796947),(1110,644071375254192175),(1113,7600900817820719300686),(1117,7084067673450014531610),(1118,1022419930287661190),(1120,1008905284121591904),(1124,136905372278937),(1129,123160135155913),(1131,8301516768362507747342),(1132,409872651033993247),(1133,8634112156668168364046),(1136,34155069282441135797829663),(1138,8707921672962785812686),(1139,1982567),(1140,2031846),(1145,292764215570325529),(1148,1040449725315276938),(1149,1085497266461343889),(1151,133605361377478),(1152,8412683688093565460615),(1153,4612167953620597465117),(1154,864786795631353905),(1155,508960089509019718),(1156,113813011112078),(1157,1085492869622661277),(1158,216198623455862801),(1159,292764765259038737),(1160,292766414593564689),(1161,6420237140058287759494),(1162,1058459725644046478),(1163,72845344589573134576918664),(1164,68008940267284170283630647),(1165,8264979067335235330075),(1166,1094503917638443206),(1167,436897547735801887),(1168,8855473062466563088465),(1169,1058466873409683663),(1170,36574175444396339576037408),(1171,118211460325511),(1172,1026937277300465809),(1173,39216931959250222094769221038484062344),(1174,8412670174545636294795),(1175,114905475383328),(1176,66496823744058005826723980),(1177,508942495779250208),(1178,118210990121095),(1179,9150301215920327696438),(1180,2031703),(1181,2031830),(1182,481917598943272974),(1183,837768498281513018),(1184,1094477525801844870),(1185,282280554095039643588122443794),(1186,562985691509096496),(1187,136355885252793),(1188,118211527385238),(1189,72846267160992591470190726),(1190,102266997989522),(1191,562985691509096480),(1192,15436873824),(1193,132506252337312),(1194,12952387614),(1195,1012669107979486760398422941730),(1196,132506252288160),(1197,707150362641645626),(1198,80273610948732),(1199,1053962166686457949),(1200,436899197002965021),(1201,1040449725382910154),(1202,15705227370),(1203,16644685902),(1204,1040455773166624942),(1205,14362869824),(1206,14362591262),(1207,1753212),(1208,1117015867252219958),(1209,9187491964736656015496),(1210,1117015865775882297),(1211,1117024664621293736),(1212,16644292638),(1213,120960977133715),(1214,10670784566),(1215,16644571200),(1216,16644833376),(1217,914299450343252050),(1218,1094504467595583658),(1219,968388282987126926),(1220,4612203982418153299997),(1221,7416298266895443984529),(1222,121508719665298),(1223,62871780463815627174445190),(1224,8744783628215493673102),(1225,102265050898493),(1226,508966136890007599),(1227,4612231007314720849945),(1228,1094503917571096746),(1229,66196252509633430609363084),(1230,15101198369),(1231,1008889889078911009),(1232,1058466322848489614),(1233,9003105598140916899991),(1234,16711983288),(1235,481935743771099215),(1236,7674777890839935180842),(1237,123159933321309),(1238,129206173802669),(1239,131957301846188),(1240,1040445877024571527),(1241,562985691307573277),(1242,4612167936026263920666),(1243,517946946456313882),(1244,6494024117452704669832),(1245,563012083009732650),(1246,986406530189934742),(1247,7084382987553988771984),(1248,563013732679901276),(1249,7674750867052342616200),(1250,130307833036972),(1251,563009333223710749),(1252,481917598876090382),(1253,1080992568462647392),(1254,56826413324833400558870668),(1255,436892599261995022),(1256,563013731270221853),(1257,563012083009683516),(1258,936862532081139847),(1259,1085496716705767594),(1260,8265127720761850642528),(1261,94012271190042),(1262,8855274878243026100282),(1263,616566985867583820107105140768),(1264,97311141593120),(1265,62871263855890825760309384),(1266,9150639005139001606187),(1267,562985690770702365),(1268,1085492868750647503),(1269,72544183262030423676387342),(1270,121504424427628),(1271,508942496047554577),(1272,129207784136843),(1273,130300517449788),(1274,1058466322848465038),(1275,129207784038539),(1276,544971292731113504),(1277,8486511167094544711713),(1278,292766415130460189),(1279,1103515514604019910),(1280,1008911880251703329),(1281,1121523854926643232),(1282,463901001410535438),(1283,968389381894381715),(1284,1094495670428459155),(1285,1058466323049865370),(1286,1080959577744744497),(1287,1080943079768596527),(1288,1302574),(1289,127558851551271),(1290,118211393167510),(1291,1094495120404332698),(1292,563012083009585200),(1293,1040449725315760270),(1294,114363102093451),(1295,8412683688093565944007),(1296,1026944424931451080),(1297,7084252354570109820987),(1298,936862535503962271),(1299,968388282987135177),(1300,120410952876179),(1301,1117026313418735794),(1302,968389382498762887),(1303,120410617782426),(1304,1103485820943999067),(1305,5608458770086332391440),(1306,118207903088787),(1307,1026944424797143240),(1308,133605495578802),(1309,123709823377559),(1310,16710967353),(1311,1121529914053157045),(1312,9187577558973267345608),(1313,87418758242353),(1314,563012083009781840),(1315,1035946125889749192),(1316,1121523858953437244),(1317,53199119357155448965939336),(1318,932353984919879819),(1319,133605361377430),(1320,73448811145479500027363354),(1321,1094498968963555482),(1322,1058466322915647686),(1323,132505983885488),(1324,1013430326775750810),(1325,16712106153),(1326,648548036309671951),(1327,9039999097835959804111),(1328,4612194984014522097711),(1329,127007620407462),(1330,1099011915513651410),(1331,270248416054075421),(1332,8966171583096624423118),(1333,9003105606939157643476),(1334,73752592532275843088703636),(1335,508960089509019662),(1336,563012083009732682),(1337,109412682498185),(1338,136902553567369),(1339,1121528813870252208),(1340,414381198463688735),(1341,1121529364297343187),(1342,95668719190030),(1343,1058459725174284427),(1344,1982551),(1345,563003285842771994),(1346,7121168360168057593871),(1347,900821639964467334),(1348,128108205932745),(1349,936862535235395729),(1350,4611978778243770851345),(1351,9187568539678109270162),(1352,9187573050424696651975),(1353,594273484366372778784796188702),(1354,121502545084448),(1355,61057026490673648194666635),(1356,71032878391039350506381512),(1357,8412701700842337722507),(1358,563003285842886688),(1359,136905574195431),(1360,563013732344275035),(1361,563003285641101341),(1362,1062978718434410635),(1363,55616491349509745386070151),(1364,4169450602749730758703),(1365,563003285842821152),(1366,1067421838948966491),(1367,594258976039025263973394268189),(1368,436884902009831449),(1369,1058459725509378102),(1370,114905475416096),(1371,1026942225304133832),(1372,1085496168627699915),(1373,616566986089566315569118585039),(1374,562985691509030944),(1375,8043465016612877893664),(1376,1008926173902381086),(1377,414381199000559647),(1378,562982392370012186),(1379,1094498419207758029),(1380,118211594018951),(1381,563013181447299101),(1382,554663635604321152065554440225),(1383,562999985160208413),(1384,14430126215),(1385,8265006121920630620221),(1386,1080987069696835665),(1387,9187573052624927908041),(1388,4612095881731566354463),(1389,114363102478471),(1390,554655172533157426116802183201),(1391,1085491219147604103),(1392,73148535450834849361936523),(1393,3948013091778883608607),(1394,15906644173),(1395,1121528814205984976),(1396,508942496047685664),(1397,1085496168627699916),(1398,123615100291544634567647238),(1399,8265006138415116664865),(1400,563003285842837578),(1401,111606604980306),(1402,1026944424931295389),(1403,73450914556265487358607560),(1404,1121523866068074683),(1405,132505111232621),(1406,1026944424058880157),(1407,136904701657257),(1408,64987437370481044064665735),(1409,9187573052624927801524),(1410,72544035327726084820795424),(1411,1058466873409683661),(1412,837756402579759239),(1413,8264852999535111446559),(1414,72544220164525770350887084),(1415,596758131740188882953326665908),(1416,360331405865246737),(1417,360331405596811281),(1418,98967590600758),(1419,986403780672577675),(1420,6862999541770848927915),(1421,71032730812567764683939986),(1422,563013731270271005),(1423,9003002017000365203609),(1424,8707921672962785788108),(1425,1080993118353596618),(1426,15101173963),(1427,127008023134415),(1428,1094498968694907027),(1429,8966198612941531087050),(1430,8855495625552529318092),(1431,11744493598),(1432,8043618172539877081231),(1433,136904701190297),(1434,1121523315976560841),(1435,101709188038688),(1436,1121497470674501692),(1437,481935193277063238),(1438,563013731203112989),(1439,97318457368710),(1440,1026944420837302417),(1441,562999986703556637),(1442,544757697290793403921059741836),(1443,8670996655768945770638),(1444,9187573055923731357870),(1445,118211594150041),(1446,70730204065609650000224287),(1447,8597011493599558443158),(1448,14429085767),(1449,1089990971021230278),(1450,1089998118048161993),(1451,1085494518957662409),(1452,70730204155715732508737618),(1453,1053962167894270027),(1454,1121523315976626377),(1455,127008023060630),(1456,1085496717645291693),(1457,8855491084563197567006),(1458,132506990485680),(1459,118210788843673),(1460,1094504467595583690),(1461,126455918198952),(1462,4612122903329330552849),(1463,1085496717980950733),(1464,554663635604325655665584472097),(1465,8412584596254762442891),(1466,66497856833785376866967579),(1467,9150639022733335036002),(1468,8892199941622528737425),(1469,936862535436583047),(1470,1008911880251736097),(1471,563013731270271035),(1472,4611978784842451247129),(1473,74962366992199751793229870),(1474,73450582456301171074187318),(1475,71335294236808805858263178),(1476,8966176086146227085451),(1477,932356186829086859),(1478,1094498968695120058),(1479,127008761258150),(1480,508960090113040416),(1481,8744238626131537256495),(1482,136355885252797),(1483,73450951463264434129682638),(1484,127008022642823),(1485,1085492869623152852),(1486,73753441105024531137265723),(1487,1094498968695095482),(1488,1085496168560582857),(1489,950328246959071261),(1490,481935193277063182),(1491,563003285104230429),(1492,4612231017210392829981),(1493,136349642842136),(1494,1026942225773822109),(1495,127008022716551),(1496,118211392823431),(1497,508960090381475872),(1498,1044962122310992040),(1499,1085494517279613073),(1500,16644243480),(1501,1085496717980852429),(1502,123709823328401),(1503,120960977551507),(1504,1044962122311000233),(1505,64986551913254707258335368),(1506,9187568552323835527389),(1507,7932807100959110078600),(1508,8412701696994047139994),(1509,136904768495769),(1510,1121528813870399662),(1511,936862535235526815),(1512,70730204160228680669446282),(1513,7932820613957418115208),(1514,8855364983771751915550),(1515,75264192600716640523985070),(1516,136905439715529),(1517,614076293754570188337744969758),(1518,8043645193034236903457),(1519,981897974974750798),(1520,8855364983772758269967),(1521,292760366809874457),(1522,515043206896254627164032450700),(1523,5050916748228279694518374927654944),(1524,114363102224523),(1525,981899631557959818),(1526,1040445877025063113),(1527,563016481593065532),(1528,123616834470152191827386402),(1529,113808983597131),(1530,1008911879848984609),(1531,8855486620551492485288),(1532,1058460275534192779),(1533,1094495119531794579),(1534,1121529913046376658),(1535,1121529913046393045),(1536,5903674262249740066952),(1537,8080538682834816122944),(1538,436897547735474193),(1539,75264524655621865488376012),(1540,1085485721589465289),(1541,133605092409491),(1542,102266997989527),(1543,8855365002463449587776),(1544,103916332540050),(1545,1026942225236975816),(1546,62871485144761566481203340),(1547,869298643206905910),(1548,70427603630808318149271692),(1549,16175112368),(1550,932325396946477110),(1551,1121529913046163637),(1552,544755278406032920444406988938),(1553,1121529913650462901),(1554,481935743771074586),(1555,7674777865008324853814),(1556,869296444452053046),(1557,1094503916833038551),(1558,9187573052624592257192),(1559,1008893188419747873),(1560,7084252339176946802713),(1561,1080981022584717456),(1562,486447590205251631),(1563,968388282986668167),(1564,1010196854678518973768973959200),(1565,1121523315976298665),(1566,508963937799643153),(1567,118210788909194),(1568,8966153572546472796375),(1569,481939041164943407),(1570,73450730030269153040367675),(1571,8265082710607321956496),(1572,67707778714526292569571424),(1573,98416425255046),(1574,8412701700842472407194),(1575,1094498968359354514),(1577,1094498968963571890),(1578,1094498968963571893),(1579,8966135553749580988562),(1580,4612194960923368357905),(1582,8043748777478558138458),(1583,1040455772025503878),(1584,127008023109782),(1585,8043645190835213647905),(1586,6789122481387425939603),(1587,136903225057464),(1588,8855495622802609111210),(1589,968361341193633816),(1590,1040455773166624934),(1591,8412701699742960402574),(1592,8523422700980582056135),(1593,8523413693780991524998),(1594,1121497469869195312),(1595,4169256924873861890073),(1596,125908511481958),(1597,1044962121573064870),(1598,128107534688406),(1600,127008760782983),(1601,117657945956491),(1602,1035951066040360999),(1603,1121528813870399654),(1604,8412728729037776216221),(1605,8412728729037641613469),(1606,1026944423991443613),(1607,123708950970513),(1608,292766964282294289),(1610,1049465171377447046),(1611,1121528814205796553),(1612,129207784546474),(1613,927828394320977935),(1614,1121530461661241528),(1615,4612194960922563051549),(1617,9150666051479267508390),(1618,1085496717980573866),(1619,14631485530),(1620,7600923336362504347663),(1621,126454440845342),(1622,15436333086),(1623,7121168378859754864656),(1625,810742502202261534),(1626,864790096045736000),(1627,1117026313418776754),(1629,1085496168627437740),(1630,436899746691678225),(1631,1094503917638443174),(1632,995415378779332754),(1633,7416311777694326096007),(1635,56221655267120906954227848),(1637,8892375604000980631728),(1638,8634062630277010899082),(1640,1013429777154179228),(1642,4612194978517701885969),(1643,121510666248348),(1644,968389379210018962),(1645,1026944424327389329),(1647,1085496717980590253),(1648,990912328102027403),(1649,1058466873409249419),(1652,8707921672960638042284),(1653,1094498969366208720),(1654,927827290380312637),(1656,7416460396482029322385),(1659,8892357587952934846621),(1660,132506788806686),(1662,1121530463943221479),(1663,981871586695684126),(1664,1049465171444646094),(1665,8634085150470546735193),(1667,557128634464950065476003823750),(1668,7121294485151041167390),(1670,9187347845151808798750),(1671,1058472916629209118),(1672,129203219914782),(1673,73450951463264431780536494),(1674,508966136890007569),(1675,1121514518809747640),(1676,896308694488260742),(1678,1080969473349263407),(1679,1085473625149415478),(1681,1080977166776803382),(1682,129206643695786),(1683,1116991675178483832),(1684,8671005660219421343883),(1685,123709756276893),(1686,869293696008462390),(1687,128103306305670),(1688,4612194984014454849553),(1689,6789217058629136621704),(1691,562982392370028573),(1692,927828388281180175),(1693,124806650757288),(1694,1026919682631073959),(1697,72544183235002225621434480),(1698,9150566931049000927325),(1699,4612194984015663161404),(1700,1099011914909573335),(1701,133605361377415),(1703,990912328102273181),(1704,4612194984015327404061),(1705,1058466323049701515),(1706,1121497470674370620),(1707,8855148803289835233310),(1708,1094501713648107550),(1709,1040418382992457758),(1710,136904701386921),(1711,4612231017211802509372),(1712,1094495120404078731),(1713,810742502202212376),(1714,1053941280395296874),(1715,1026919682631098536),(1717,981870484633411611),(1719,216198623187427345),(1720,475412500584538248063121621023),(1721,8265123242997524987979),(1722,3948017612972643278879),(1724,1035926881885814886),(1725,711654509138894875),(1726,1116978477548707933),(1727,3947868970543292342289),(1728,1085495067438088337),(1729,1094502817254269129),(1730,1094495120404390089),(1731,1094502817254269082),(1732,968389380619190406),(1733,508942496047759407),(1734,292766964819157017),(1736,968367938397724810),(1737,9187311814154826997899),(1738,355810761995763743),(1739,4543799557155107736773363735101585),(1740,136905372786872),(1742,1117012562409168989),(1743,2040037),(1744,106115288629401),(1746,8855301948225745174700),(1748,4868293345967603203088656224075916),(1750,123709018071193),(1751,8744693534779314937998),(1753,19940793260981850140194676532354359330),(1755,1058470171944280203),(1756,508966138030923808),(1757,8855139752660340957216),(1758,1080947480969355321),(1759,9150593986731289804832),(1761,851283145185796150),(1762,1058466873409659027),(1763,1058466322915647623),(1764,4612231004564197179424),(1765,1121530463808970936),(1766,37783101309053013278023727),(1767,9187573052624927580329),(1768,4464404830053214715921),(1769,8966135553199758000274),(1770,1085496717980688557),(1771,1085497267669303441),(1772,1884374),(1773,4612194960923368349713),(1775,4612230989720387510304),(1776,37782879880570133077647386),(1778,123709823656093),(1779,136904701452472),(1780,136905506693301),(1781,37781330205429361757511722),(1785,563013731606028348),(1787,1121529913650340019),(1789,1121524407836917814),(1790,1049431081818857606),(1792,1884247),(1793,1121528812259319953),(1794,136905573703833),(1796,8892357563211104788625),(1798,355820107844632593),(1800,981863890114289680),(1803,8855419025868774957083),(1804,47152055005101508593631263),(1806,16644276252),(1809,1103507265045233832),(1811,981886983952621703),(1812,72845418363038630533013646),(1813,837719562094108699),(1814,66498483964537087903039633),(1815,321263112565330333312722423503567937839244),(1816,66196547657538609962229900),(1817,55617266144289887205113992),(1818,23878683261842879380979743),(1820,1085494517749383337),(1823,62870046285209169762017416),(1824,73446855664506345747865631),(1826,136905506594969),(1828,8855491110951476633678),(1831,7859141725703172726920),(1832,810742502202245148),(1833,136354878177310),(1835,1099011914909302969),(1836,5050916749743348250800121921994896),(1839,8596745750431660777551),(1840,914299450343251994),(1841,1058460275534078091),(1842,1026919682966642856),(1844,1089996466230231208),(1845,10604142622),(1846,16241639454),(1847,1884275),(1848,6862891410292029530143),(1850,8892353066758370107560),(1851,869293696008462448),(1852,16644784218),(1854,74962256293718159831400582),(1855,73450656238788712510881960),(1856,71334740848004539675189385),(1857,8855491099955487432747),(1858,2031740),(1860,15771877406),(1861,136349105971216),(1862,16644522042),(1864,8670956114573656211590),(1865,614061785242755238289490698271),(1866,4612122917624927739921),(1867,4612122917624390869009),(1870,711652310518341665),(1871,16644964464),(1872,15436283928),(1873,981883686357368922),(1874,927827291655610446),(1876,292766964282286097),(1877,3948040130970779901969),(1878,136353804419100),(1879,1080992567254687822),(1881,465519862336850895076083253388),(1882,869295894763380881),(1883,8043649714780571410522),(1884,4612194984014521950225),(1885,4612194984015662800913),(1886,8855495616205539344554),(1887,4612194978517702271008),(1889,981886981669904411),(1890,1008927827197329617),(1893,8633778820477157236762),(1896,1058470170803527819),(1897,74958714018858583900635167),(1898,66498041368780108440174737),(1900,1085496168560468137),(1901,564558995374124356240726499467),(1902,34564106502593652944883161886815764614),(1904,8670987639219748421766),(1905,8855401009271242760281),(1907,8855504637145870639246),(1908,950310105017442335),(1911,292764765259030545),(1917,4612194984014454841361),(1920,539798077934985043193031524410),(1923,711654511353274393),(1925,67706967192906584519057504),(1926,8486484144393913065499),(1927,1094495670428688538),(1928,71335294263840300300902575),(1929,1094495670428688586),(1936,56825306493165181198278795),(1938,56825306493165181198278796),(1939,8265069192108837552161),(1940,8486367051903113371681),(1941,58034269170230913495998497),(1942,62871558931738411075223692),(1944,1117026308049682566),(1945,864776896872423488),(1946,133605830647955),(1948,1085496716705276043),(1949,47153494035810483368894497),(1952,936862535571259531),(1954,133605092925590),(1955,73450656270314461604733078),(1956,8080642289268698595479),(1958,7859263322892843270280),(1959,75264561576121164908560528),(1961,1049465170840576134),(1962,1040449725315235974),(1964,68917073739273562312286415),(1965,1022428724232855659),(1966,9187577560621192265879),(1967,9187577560621528006842),(1970,616566683526024983688425119951),(1971,56220363837385565165502496),(1972,6862837375893064040480),(1973,702645114417717281),(1975,7637672709877644050571),(1976,133605092483219),(1978,1116976274834063392),(1979,73450766964291902170104012),(1980,2398324453402418028561),(1981,70729023338881491644309530),(1983,75264524655613069126918348),(1985,123709823377561),(1986,8966153565948933161160),(1989,123709823656095),(1990,1026944423521681565),(1991,8523413693780991402118),(1994,1026944424797077664),(1995,118211594559689),(1996,601709589665870997346227699912),(1998,4611978784842451255321),(2000,1080993116742566029),(2001,1080921090542714928),(2002,64078972100324597892792456),(2003,1058470171273437386),(2004,16644915306),(2006,1053963823470985419),(2007,70730204155715732373979167),(2009,14429577351),(2010,72544183234994528905068603),(2019,126456722620471),(2020,15436611648),(2022,15436824666),(2024,37782879758955350617096239),(2036,8634085138376321482785),(2038,4169446081556575019022),(2043,1035933477612822561)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2574519 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x9f2524c3af1491 0xa8a002c943000a 0x3d0460442a3886a 0x2732628c41313d2) (w 0x1a4c4e049cd8206 0x31fe01b8a4a98b7 0x258a649c329159d 0x2c9c292817d1e82)) (q (w 0x122450f4ca1883e 0x1ef40be84b10966 0x2ca43508d56943f 0x1fc32f8885140a) (w 0x32c616d8a04910b 0x1fc44287c30ce6 0x2b2442c5cb0f7e 0x172c442804f01f2))) (q (q (w 0x1efc65088f8910b 0x287a65cc7ab0d72 0x304c59347138e26 0x107c50d84b309a6) (w 0x32e43de87131ca6 0x3ddc65647138f7a 0x1c4c018858f0b1a 0x2aba389c96d0f7a)) (q (w 0x2bd43c187c90af6 0x64a557c7af0f7a 0xf8432082db1bae 0xeec1efc6db07be) (w 0x297c2e246db8f5e 0x25b44bc86cb0062 0x1a4c6e545c599f2 0xf7c1b388530db2)))) (q (q (q (w 0x15ec1ed83bb155e 0x1ef457a87830f92 0x28842e243df9ab2 0xf343d645c58f7a) (w 0x1ebc2e28b63138e 0x1f242bd81a707be 0x39b43de8af50f06 0xf7e4a9839a834f)) (q (w 0x17160d388e70f7d 0x15ec1b383ed0db5 0x1ef457a87830f92 0x102c5b08cb28db7) (w 0x1b4c34e869f0c2a 0x17143de86db0d9e 0x1b0c58e87ae8db7 0x1a7c30a8cb30af6))) (q (q (w 0x1f2436786d30d26 0x172c1c78af50f06 0x16d436d85c5034e 0xc343d748538f7a) (w 0x1a7c58e86771966 0x1eaa52fc6930d92 0x29ac0188a1f110a 0x1254429826d14be)) (q (w 0x1b6c2e5838f0816 0x1f24510857b0b6a 0x69c3de8af50f06 0xf7c3da426d8b8a) (w 0x394c3de81a704da 0x69e2e28713034e 0x186a136c2d1009d 0x1cf2168c4430cda))))) (q (q (q (q (w 0x50a1efc8350bae 0x4a1a9c14906a6 0x35ec3c545c584ca 0x175e6b5884502a2) (w 0x217a36dcc77009d 0x126a3dac76f06d6 0x72c39e485380ba 0x38ac41448859042)) (q (w 0x1f0c0e0879c943f 0x29ae2608d1494bf 0x258c259805d1ea9 0x285c0184aaf924e) (w 0x32e633c873a96c3 0x331601a849114ed 0x120e20589e90905 0x141434687cd0d9d))) (q (q (w 0x13544f48c4d0d3a 0x172479a44d588ce 0x19e24280668f9b 0x172420c8c3f171d) (w 0x14046c487a6890b 0x21b41d788fc9993 0x2c3e5b78b0e91fb 0x1b3a5b7ced91ce9)) (q (w 0x76c3b34ccf9cae 0x1e52669c7590ee2 0x1fa45104cdd83a6 0x136c26c8d1c99cb) (w 0x19441328d7899cf 0xffc64b8ccb15d6 0x1b4c46884010446 0x1cec30986cb0d3e)))) (q (q (q (w 0x33ce1378dfc99df 0x21a43a881cb0f85 0x221644287aa99eb 0x107c67cc46b1715) (w 0x123c2b84cfb9eaa 0x361428484ef188e 0x25c08e81b889df 0x43c1ab81a4988f)) (q (w 0x3012682c00f00d2 0x2eb44914c05897e 0x10045a385051612 0x23ac1dd8798968f) (w 0x34562c58d509a17 0x319c367852f0815 0x231c2e088cc8a5f 0x1fc47bf4c67908e))) (q (q (w 0x346e01289d48fe3 0x692690ce01003d 0xaf603b82bd092a 0x34d62358be90c75) (w 0x34fe07980ef1415 0x914293845f0c2d 0x1e5a4d2c9a50a7a 0x69c43187978382)) (q (w 0x1fa42df85bb025e 0x2df412c867f0376 0x218c3cb87bc825f 0x1b45f480648f2f) (w 0x1b604a8a1d08be 0x3ab23dec7e91f29 0x29143cd48638a66 0x1f5c3658a650bf2)))))) (q (q (q (q (q (w 0x12dc295852510c6 0x2ef43f485bf19a2 0x64c12c88750376 0x2df4165879d0f06) (w 0x8ac18f419387b6 0x39bc6cc83dc8597 0x189436b431f8cf2 0x3f3434585670d26)) (q (w 0x36642e58dd918ae 0x18841b3831f0032 0x92456482d890c7 0x20a4284859f0fa2) (w 0x1b64312857b0ace 0x24ec47486bf0dae 0x37c07288631072 0x1bec18f80190656))) (q (q (w 0xbdc1b386e1106a 0xc8419e82db05e6 0x2af41f0827304ee 0x20b43e783950726) (w 0x32440278621071a 0xbce1d7834d075e 0xc7e09281230e49 0xcae28483d5189d)) (q (w 0x3fe60880ff0d19 0xf8235fc87f129d 0x1b86357886d11fa 0xf541eb89e50c59) (w 0x11b4477832b0b86 0xc7c0b985790896 0x9442848a4f0246 0x1abc35a80190d76)))) (q (q (q (w 0x1e845a08754863f 0x7840e981dd1302 0xcae0dd86af11be 0x94463080310b75) (w 0x18b635a80190d76 0x1bee0af80910371 0x311c431cf710e49 0x1c9243ac11f0df6)) (q (w 0x1bec43a815d175e 0x76c3d081e30eaa 0x23a418f862d1302 0x21b4195877f023e) (w 0x9440dd86af07a2 0xcae35a80190d76 0x1abc04b809110c5 0x1ad400c86bb04a2))) (q (q (w 0x21d661288ee90c7 0x1f342e489f10e49 0x38740bf858310ea 0x39e447486b50032) (w 0x158a0bfc14d0d5e 0x10942a384f91b3a 0x5fc37d815d0e4a 0x225c43181b9029a)) (q (w 0x1abc1ea8e7918c2 0x94408f862d1302 0x5fe474831f0d76 0xf5442a8b6d1d09) (w 0x21b41eb804f0eaa 0x26040bf86af07a2 0x47c18f88e90c5a 0x41a0bfc6bb04a2))))) (q (q (q (q (w 0x26043aa8e1d05d2 0x5fc0f681eb03ca 0xf5c02783d510aa 0x41e35783d110da) (w 0x5fe62f853b189d 0xcac083887f0dc1 0x1abc1ea83d110aa 0x7ae35787c7020f)) (q (w 0xc7e25b85b715a9 0x2ebc5a4820114c5 0x8b427a84910816 0xf5c2128b3e8403) (w 0x802116c91d197e 0xd453b880907ae 0x10f44ff8b568403 0x302195caeb0816))) (q (q (w 0x2a7c5b786811696 0x994303822d147e 0xbfc69e462d9b32 0x99431685f1103a) (w 0x181c51f8d99045a 0x27a4100422d9b3e 0x367c1168ccb14ee 0x94408386070aa2)) (q (w 0x80635a80190d76 0x2a7c2058ad70655 0x181c60d8cc50aa2 0x34f469d8c86845b) (w 0xbfc18683d88657 0x28fc6cf82650656 0x1aec128822d1b32 0x8041c686b50032)))) (q (q (q (w 0x3a140e58abc8be3 0xc24183875510da 0x80435785f10f8e 0xc5c749462d85b6) (w 0x1f1c7428fd112fe 0x13c47782db0402 0x1ad400c85c90be2 0xc5c76946e18d5e)) (q (w 0x18b4370485592fe 0x32645c6840a8c5b 0x237c13989e50dc3 0x37ac42a486396ae) (w 0x1aec1288e8510c6 0x1f1c1c686b50032 0xb6c10086af0be2 0x3a1242ac04f0c5a))) (q (q (w 0x56c431c34d075e 0x21b462a81cb1cf2 0xbfc18387551a4e 0x18b442a8309060a) (w 0x1ad400c86bb04a2 0x80435785f10f8e 0xd361d7834c8c5b 0x56c1a683cf12fd)) (q (w 0x80435787c71cf2 0x8ca42ac5f11d0a 0x1abc0dd85bb079e 0x215610085f110aa) (w 0x21d65ca8c110d15 0x36746a281ff1301 0x3a1473c86af0ac6 0xfcc4a68cb691fb))))))) (q (q (q (q (q (q (w 0x13e4286887511fa 0x1aec1288b8d0fea 0x18b41c686b50032 0x8043e38e7902b6) (w 0xd3243ac5f10d5e 0x21b43e3815b0466 0x1d543bf8bbd0d5e 0x21b41d78ea91b1a)) (q (w 0x21540278e8510ea 0x1abc2f887c71cf2 0x90c20548558402 0x315c79a857490db) (w 0x1aec12888550a12 0x21561c686b50032 0x176628485d90ae9 0x167c2ec8d4b0e49))) (q (q (w 0x1abc35d82510a12 0x176635a80190b92 0x21d635d8b2704a1 0x13ac4c08d9d1ae9) (w 0x1f1c25b8b110eaa 0x23bc43a889708a2 0x1abc35a80190b92 0x80442a85d91cf2)) (q (w 0x2bec5bb48fd8be2 0x17242e1887511fa 0x21542ec86b50032 0x1f1a43ac5f10c5a) (w 0x1abc2e488ef0f26 0x80442a85d91cf2 0x6443a84f90be2 0x112c46c48fd8d6a)))) (q (q (q (w 0x23f444b841f0c2e 0x39e443a84f90a02 0x1aec12888550bb2 0x8043e386b50032) (w 0x176635785f111be 0xc442ac41f155d 0x21d43e589e890eb 0x17a433a48fd8062)) (q (w 0x18b41c688ff173e 0x237c2ec88fd0a12 0x1aec12886af0be2 0x26024f2c6b50032) (w 0x279425b87df0b5e 0x237c2ec88fd0af6 0x1aec12886af0be2 0x38724f2c6b50032))) (q (q (w 0x2eb44c089f18386 0x1aec1288d850fbe 0x1abc46f86b50032 0x1d5444e8bac93ff) (w 0x26040e181cd0f42 0x27940dd89ff0b7e 0x237c31685d911fa 0x1abc10085f10f8e)) (q (w 0x1ad400c86bb04a2 0x1c1415a85c48403 0x172c5c48c970cea 0x1b2c1aa8d4b173e) (w 0x23445d686131a2e 0x33bc51045c58a12 0x10042d245d991a2 0x1640bc45f187fe))))) (q (q (q (q (w 0x1ea45058d3f036e 0x172c2ec85f1148e 0x17142848a4f173e 0x80447486b9071a) (w 0x1ad400c86bb04a2 0x291c26a85ca8b8b 0x14242e28d85173e 0x1ad400c86bb04a2)) (q (w 0x23a435c88d1071a 0x1a747ae45c58402 0x39922ecc54113d2 0x102c52b89d70516) (w 0xa2e7ae869d0d3e 0xc340278fd110c9 0xb6c10086b905fe 0x1b3c606868e8be3))) (q (q (w 0x35e42f88a568c5b 0x18b434e869f0816 0x150c2e587c50c2a 0x150420988eb0516) (w 0x171401885d90a7a 0x80447486b911a2 0x94435a8019071a 0x2b0c3df428b8d76)) (q (w 0x304c25880a50bb3 0x27a4493870518a2 0xa2c27c850d0a02 0x15ec2e28fcd0062) (w 0x1ad400c86bb04a2 0xa2e10086b911a2 0x150c3df8033009d 0x275c7e680a5014e)))) (q (q (q (w 0x2fa478984b11032 0x944267845f00da 0x21e435a80190d76 0xa2c35c8201119e) (w 0x1a747af40338092 0x1a3e20585c58a02 0x15023d4c46b1812 0x18b6280869d0c5a)) (q (w 0xcc3d485cb180e 0x1ad400c86bb04a2 0x23a435c88d1071a 0x16a438240338402) (w 0x17144f4840b124e 0x3c44148489d91a2 0x117432787030ce6 0x1c12148c4cf13ae))) (q (q (w 0x172c2678adb01f2 0xcc35c889d0522 0x6435d8251071a 0x3e610088e90d6a) (w 0x17c46bc869f199d 0x2ae424586150ce6 0x150c26788eb01f2 0x1ae444e82910b96)) (q (w 0x9441c688e90066 0x80435a80190d76 0x3e630a886a8067 0xdfc1d78ab11d41) (w 0x37a4367886506ce 0x230c07c8d790d3e 0x1ad400c88eb0b6e 0x80435c88e90516)))))) (q (q (q (q (q (w 0x21ae1e88ff68be3 0x11fc37d8fb30e09 0x78c0ed874d0f32 0x21ac08f83d110ca) (w 0x1aec12886b91ee2 0x11fe0dd86b50032 0xe143cc8eb50e99 0x27ec79481c3039a)) (q (w 0x16dc461847f0f7e 0x1ae410088e90516 0x1404361447f8be2 0x1ad400c8bcb1a02) (w 0x1b0e35d825111d2 0xcc361834d10c9 0x1ae42f888eb08fe 0x3c3c7e6486b8402))) (q (q (w 0x1efc435814d02b6 0x6435d82510d72 0x21ae14582010d6a 0x29240dc8fb31ea5) (w 0x15140a68f0d03ca 0x3f342c08563023e 0x47c5a58a4f09f2 0xcc361886510d6)) (q (w 0x1aec12885b71186 0x23a414585f111d6 0x80435c86b50032 0x1ae47ce88ea83cb) (w 0x8040f28ea108fe 0x11fe1e8886483cb 0x79610086b903ca 0x9442848c41173d)))) (q (q (q (w 0xe3435a80190d76 0x1c0a361c28b0402 0x35d453c85430896 0x3f342c081e50f7e) (w 0x230c2f888eb0d86 0xcc447828b0b6e 0x3e120f2c6b90402 0x3e12145c22309ca)) (q (w 0x16041f845f18802 0x230c447807d0d87 0x17c440488190516 0x94435a80190066) (w 0x1ae446881e50d76 0x3e5c523486b8402 0x11fe0f1847e913b 0x23ac2c085af0d72))) (q (q (w 0x206414588c3096e 0x6401985f11012 0x79435d82510d6a 0x1ae443587bf11a2) (w 0x13bc7e6486b8402 0xa2c2f8880910d6 0x804468803303ca 0x6435d82510d72)) (q (w 0x27ec5d940338d6a 0x2e243828f710236 0x291c2bd83ff0b4a 0x172c5278d4b1856) (w 0xab41c6888f173e 0x1aec12885090066 0x1ae446186b50032 0x123c50e870483cb))))) (q (q (q (q (w 0x102c4918a0b1a7e 0x352c5cf82f90b96 0x79428488d1149e 0x6435d8251071a) (w 0x248a0f2c6b90d6a 0x1a342e58c0d0ba2 0x1a742f88bff149e 0xcc1c681e50802)) (q (w 0x1aec128850911d2 0x31120f2c6b50032 0x23ac61585910fd6 0x14240f28b9f0b96) (w 0x1ad400c86bb04a2 0x1e620f2c6b9071a 0x2e0475042019016 0x7a40fc88650f7e))) (q (q (w 0x227427c82011bca 0x23ac7e685b70b76 0x1aec12881e50062 0x80635c86b50032) (w 0x13be46185810bb1 0x160435c8b7f10c9 0xf4434981e51f9a 0x7944758fcd09de)) (q (w 0x13be35c82011186 0x100c40c81df1765 0x2d2c3828ea1021e 0x223c01982ad1ee2) (w 0x80446185810be2 0x79401888eb1f9a 0x2b44474869f0d72 0x1aec12884ef09f2)))) (q (q (q (w 0x3ca2087c6b50032 0x43c55589fb1796 0x3f3427784f91a02 0x1aec12881e511d6) (w 0x80446184bd11d2 0x1ae44478033055a 0x43c3f586d8821f 0x230c2c0838d0d26)) (q (w 0x7944758fcd0402 0xf444fd410f8d72 0x1c1a0efc6cf070a 0x3ca41eb804f075e) (w 0xcc15681df10ca 0x23ac10088c3021e 0x16045d986b911d2 0xab447582011186))) (q (q (w 0x1ae44478fcd0066 0xb043df410f83ca 0x7947e686b50032 0x1ae44758865075e) (w 0x8060ed89fc83bf 0x2fdc493846b0ba9 0x1b2c2d484430b96 0x9443eb8ccf14b6)) (q (w 0xe3435a80190d76 0x13be08788e90066 0x43c46889ed0bfd 0x1a7434986b911d6) (w 0x1ad400c88e909de 0x174455088c28ba3 0x13bc34981e51f9a 0x244a2e8c6b911d6)))))))) (q (q (q (q (q (q (q (w 0x1341e787871b2e 0xe9c1d787eb10ca 0x12c431d8273072a 0x3bc073845d02b6) (w 0x3dc42a0840b0f7e 0x249c382850d0b52 0x190432185431a6a 0xe3435d82510ba2)) (q (w 0x3f344688033055a 0x1ae4475810f03ca 0x6447484ef0d3a 0x8a437e404d8d6a) (w 0x16a4205861b08ba 0x34d41e789270e0a 0x94432086430a86 0xcc156838d0d76))) (q (q (w 0x1ae4475810f11a2 0x13435a80190d3a 0x174636a84ef11d2 0x1604277869303be) (w 0x1ae447581e51f9a 0x13bc34985d083bf 0x23ac0f28fcd0b02 0x290c63a45d98d72)) (q (w 0x1c1237ec8e9055a 0x190c2a18bf9124e 0x3dc42ec88650dfa 0x6435d825103be) (w 0x43c01982ad0d6a 0x13436486b911d6 0x1922026c4ef11d2 0x7a443288190fd6)))) (q (q (q (w 0xab41c681f303e2 0x16fc0dd88eb0066 0x77e35c804d1186 0x56c35c834d11d5) (w 0x21922ecc1e51f9a 0x77c3df85d90ba2 0x17fc2df857b0376 0x43c468804d1186)) (q (w 0x1a7434986b911d6 0x1ad400c88e909de 0x1efc0e68b04809b 0x160449488190066) (w 0x1a74026817d1186 0x1ad400c88e909de 0x7947e6810f11a2 0x2ad20efc6b911d6))) (q (q (w 0x1340be88c30b02 0x6447484ef0d3a 0x3f3408788d10d6a 0x11fc35c88eb03ca) (w 0x24a4461881903be 0x1ae4468804d02fa 0x23a4277869d021e 0x87a026c6b50032)) (q (w 0x28bc092812302e6 0x1bea087c509149e 0xbdc3ab41df83ce 0x7964a783e511ee) (w 0x107e20f8c7910d9 0x14f223fcb270a02 0x268c36844ef9152 0x140405d862c8ba3))))) (q (q (q (q (w 0x315c087843a8177 0xf1c009443b8a12 0x2a4429e45d9878a 0x17a45cf462d8816) (w 0x17a459446498a7a 0x2d02324c53d0c92 0x1f7c2df46c983fa 0xb8c5f146fd8b76)) (q (w 0x1e664df8d988e0f 0x15c23efc1990295 0x1fae250844b152a 0x119c21080ab0969) (w 0x1086134881a8157 0x2e92102c2050b7d 0x1aac3bb480b896e 0x1b24399481b8efe))) (q (q (w 0x2e6c280889c90d7 0x1d7a436c72f0b6e 0x3142447c5a918a2 0x21b447348a98802) (w 0x1d6a468c7770eea 0x1e1c10449a38362 0x6ac01885910172 0x1e1e4d987668173)) (q (w 0x6ec05c8733040e 0x268c01885910eb2 0x1b4c0188367149e 0xe6c309873b12b2) (w 0x206c3c0877511a2 0x1004447873a8173 0x28143b1473b8eea 0xfb43c3488f8ec2)))) (q (q (q (w 0x14ac36783670376 0x8223c3c9530e5e 0x31c4478307144a 0x2c9416d84b100fe) (w 0x1d643c3840b1096 0x249c39d8a3715ea 0x2e4397895309b2 0x1e043ba87771036)) (q (w 0x31e26c88548173 0x2882183c8ff11f9 0x14941838b530042 0x1dfa010c5b70a7a) (w 0x645e283078d52 0x8420c8a2110ea 0x8605c87750b6e 0x1d9a183c3070031))) (q (q (w 0xed41dd8765079a 0x1d9239dc5850db2 0x1d6c4a78eef0576 0x1d646f281e90ece) (w 0x8427587330e76 0x1a4c2dd81bb0f02 0x366454f8bc506ce 0xc1e05c8775060e)) (q (w 0x2b4437a897b0ebd 0x1dbc51084ff0a82 0x13943ba8223060e 0x1dba183c02109be) (w 0x1dd43bc8f991676 0x2ca466c473b8ed6 0x17245c6838f1476 0x150429e840d0e76)))))) (q (q (q (q (q (w 0x88c27283070a02 0x2e40638021096e 0x17043c040218eea 0x1d943b380210ef6) (w 0x2e61eb876107aa 0xc1e3bc8fd10f01 0x642e28f770061 0x3a8435a81eb1942)) (q (w 0x2882272c7630eea 0x1c04272473b9b0a 0x2e40dd81b91476 0xc1a05cc3d50356) (w 0x1d841758ea11332 0xeb44db801907ae 0x18402f815f0eb2 0x1d9c3b180b9029a))) (q (q (w 0x843bd83d50eca 0xb1450987d28173 0x28143bb86670bf2 0x1d8450684c10ec6) (w 0x29405187330ed6 0x1dec05c807f0122 0x1d7a051c7670042 0x13400c8baf1ee2)) (q (w 0x28c3b287630d6a 0x1ad43b140a387aa 0x72c43540b98032 0x1d6c3b3877504b2) (w 0x123c43a43078146 0x2ec306840b1442 0x280a272c57b1492 0x1d9c3b283af060e)))) (q (q (q (w 0x336c17b87328f0f 0x1e1c2fc80bb0cce 0x1e0427285b7096e 0x2e43b287670eea) (w 0x2ee5dc80210ef6 0x13961d786dd129d 0x10242ff857b0f02 0x1d9c01087751772)) (q (w 0x2ec18380b90eca 0x1e1e05d881a8dbb 0x336c1d789ef0e65 0x1e1c20485b70f02) (w 0x1d9c010877b0eea 0x2e43b280a30eb6 0x148c6d947878176 0x1b640a7818506ea))) (q (q (w 0x1d644c98abd129e 0xc421685910f02 0x1b743c3857b0736 0x2e433c83070176) (w 0x1dcc3b4875d0eca 0x1d9c010877b0eea 0xaea05cc0a30eb6 0x1dec2c8825915d2)) (q (w 0x2e405187670042 0x23e409f847e8177 0x3a843578ca10efe 0x2ec01887630d72) (w 0x6c3b140bb8eea 0x2ee05d80a3060f 0x3a8401884d310e9 0xeec3ac859115ea))))) (q (q (q (q (w 0x1dd43c087670176 0xd6c473877686eb 0x2ec1dd875906ea 0x2ee3b387750f02) (w 0xdd60938fb316f5 0xe6e3b188e10575 0x1dac0be87cb1d41 0xe6c3b3442d8eea)) (q (w 0x843bd80a30eb6 0x16dc21685bb0376 0x28c18380b90176 0x2e65d1876e8147) (w 0x28a05dc73b0061 0x23fc05c4307879a 0x1d6c589840d0a7a 0x7cc3ac87810e66))) (q (q (w 0x2ec2dd8de5040e 0x12dc3b580a30eea 0x15dc58481268173 0x151429e8b5301e6) (w 0x2c4c588840d0896 0x7cc3998c330eb6 0x1dac2dd8de5040e 0x28c05c84b70042)) (q (w 0x123c7a7439b860e 0x1dbc6498780885b 0xd143648a210eb2 0x2e400c839b085a) (w 0x1d9405187630eea 0x6a05cc021060e 0x3cc0938b0916c2 0x112c20685450a7a)))) (q (q (q (w 0x130404184a11626 0x81c0f987330eb6 0x2e42db85bf010e 0x1d8c010877b0ed6) (w 0x1e0205cc3070146 0xca600c8329158a 0xe6e05c88551d41 0x5f43b184090651)) (q (w 0x16ec0f9875b029e 0xe6c7b28de50eb2 0x28c3ba80210172 0x62010c3070eca) (w 0xca628083078d6a 0xe6c0be8021164e 0x2eac3b187750172 0xc246c040218ec6))) (q (q (w 0x5c60b880188173 0x1b821cdcd050805 0x1de41398ad70b92 0x641758d471bd6) (w 0x41c01986b50ef6 0xebc35d876d1d42 0xf541eb8aef0ec2 0xf6c3b187750f02)) (q (w 0x3052291c7711d3a 0x1b76268824300ea 0x24a420584131515 0x1d8c35d876c8dc3) (w 0x142c04b875e8eb3 0x1d7663585410372 0x32ea183cb89060d 0x1ac069877b1a5e))))))) (q (q (q (q (q (q (w 0x1e047e882db05d6 0x1a418387790012 0xf54577875d0122 0x5841eb87610eb2) (w 0x334c3b185230ede 0x6ec1ed899f1d3a 0x164c7bb43078ee2 0x15bc66c47598b2a)) (q (w 0x6c28487750eb2 0x6e1e88ea10ec6 0x2c2a3aecc530031 0x1d9c1e8875b0036) (w 0xb0400c401b860e 0x1cf404188248583 0x1d540e688ca8ec3 0x9e440f47698f8e))) (q (q (w 0x1db612886bb12ca 0x8d22efc5df1c45 0x1dce303881d0ba6 0x623bac4d90961) (w 0xf443d546918d22 0xc46c18a208eef 0x1f2e5cb80188f0f 0x1f4e0dd8b790229)) (q (w 0x6240dc5d70ac5 0x323c33f484b9816 0x1ebc0a788ba90d7 0x223e3c6886f076a) (w 0x323c3de80311779 0x64473c96b11a3 0x19fc3cb81bb111e 0x25b2447cb7d04b2)))) (q (q (q (w 0x18da4a9c1bb11a2 0x1e5c12c88d10326 0x6ec5be867f0382 0x1e5c0dd89530f7a) (w 0x64e5be82590cfe 0x1ef624b8a3f0655 0x1e5c0dd819311cd 0x64e5be82590cfe)) (q (w 0x13a0d3c1a71779 0xf3c45043a38746 0xc1e18387668f2f 0x22863ec81e30029) (w 0x20f2473c94f103d 0x3ed441e488f911e 0x1cdc0e3873292a7 0x7740e5875a8e67))) (q (q (w 0x13a457b41cb8e66 0x24c54b47338b92 0x267e0e18ba692b3 0x624d1c363072d) (w 0x17246114985930a 0x14262848018937f 0x62197c32f0031 0x1a7c00c43318662)) (q (w 0x1a2e34580188d3f 0x62344c6890031 0x172400c468d8d1a 0x1a9633c86a48b93) (w 0x8d24a0c9410031 0x1a0c00c42358cf2 0x1a1e34380188d07 0xcda340c6810031))))) (q (q (q (q (w 0x19e428a43378cf2 0x140628080188a2b 0x62282c5050031 0x19e428b45078a0e) (w 0x143e28780188a2f 0x62286c50d0031 0xccc00c469d8d3a 0x173e33c85ce8667)) (q (w 0x17324f2ca170031 0x19e419345cd8cf2 0x27b65298018864f 0x623fac7f50031) (w 0x1c5c00c49fb958e 0x27f633c8b528e2f 0x622a8c5510031 0x2e0c00c491d923a))) (q (q (w 0xe3e1c7801893ff 0x623d3c7a70031 0x19e45e24a0397fe 0x285e56b80189427) (w 0x62512cb490031 0x19e45aa4a4396d2 0x23fe47f8018948b 0x2f62529cb9d0031)) (q (w 0x19e434c4a578cf2 0x29965fd80188d33 0x62408c8110031 0xbe400c45a98b52) (w 0x15be2b7801885f3 0x6254acc570031 0x1be400c4a9798aa 0x2a8659580188df3)))) (q (q (q (w 0x62558cc1f0031 0x19e44034ac5970a 0x156633c8558900f 0x622d9c6790b65) (w 0x33ac00c4ac799fa 0x28ae51580189593 0x6256bcaf70031 0x352400c4af79a96)) (q (w 0x2c165c6801895f7 0x62584cc4f0031 0x361c00c4b2b9ac2 0x2d266c28018967f) (w 0x62527ca4f0031 0x374c00c4b539a26 0x2946528801896ab 0x624ccc9990031))) (q (q (w 0x373c00c4a099412 0x2da633c8e6896af 0x62204c4090031 0x3d1c00c4b6d9e62) (w 0xf7633c83dc96ef 0x62018c0310031 0x29a400c4b79973e 0x2dee789801894d3)) (q (w 0x6251fca3f0031 0x3dc400c4b7f9eee 0x2e166fb80189707 0x6253dc67914f5) (w 0x37a400c4b8d9cfe 0x2e5e65f8018972b 0x622e9c5d30031 0x1a1400c439f873e)))))) (q (q (q (q (q (w 0x2a0633c8a808d0b 0x2a3a376c6ed0031 0x152400c4a8f8cf2 0x1fce3f980188a93) (w 0x62570c67915c1 0x2ff400c4a919522 0x144e33c8512973b 0x62389c7130031)) (q (w 0x2c0c00c4b6196c2 0x2e7e61180189607 0x625c4cb890031 0x2ca400c44d589aa) (w 0x2ee672080189653 0x625e2cc2d0031 0x10ec00c48fd91fa 0x121624280188877))) (q (q (w 0x6243ac8750031 0x3fc00c47cd8f9a 0x18b6316801881ff 0x623d4c7a90031) (w 0xa2c00c417f82fe 0x17462e880188517 0x6223fc47f0031 0x332400c45c58b8a)) (q (w 0x2f8e7a2801897b3 0x62116c22d0031 0x43c00c45f18be2 0x2d1e5a38018821f) (w 0xd6a324c6490031 0x21b400c435b8cf2 0x28e651c801890db 0x6239dc73b0031)))) (q (q (q (w 0x19e421640bb8176 0x19e63478018885b 0x62347c7590031 0x234400c47598f0e) (w 0x1ef63de80188f0f 0x620c9c1930031 0x1ccc00c48d19c8a 0x664df80188e67)) (q (w 0x21824dfcce51779 0x1ae43824bf798ce 0x2fee2848ccc97f3 0x16141da8de10729) (w 0xbf40084bfd82a6 0x6040d242fd8606 0x10dc332430381d2 0x148e0f08522886f))) (q (q (w 0x1f025ffc6b51069 0x1dda604c79b0386 0xf444104c0b8386 0xed44be4c0d8f56) (w 0x7cc0f6887e9837 0x7ce03c83f283db 0x7ca60fc1e91a55 0x73c3b18821070a)) (q (w 0x37cc4144c238392 0x278c20584871792 0x1a4c0c681970216 0x1b4c52d814b0c32) (w 0x1e2460b883b007a 0xf441d387ab0386 0x6ec417838507e6 0x7240f08c0c9857))))) (q (q (q (q (w 0x7340f18c0c985b 0x1a41f54c339056 0x20e2620c1b901aa 0x302c4154c458d5a) (w 0x20ac5de873c9817 0x6f40e181bf0ec6 0x313e3c483d10f56 0x24ea605cc0b0f11)) (q (w 0xe9c3ee415582aa 0x20ec0dd81f3017e 0xf345d4881e98a3 0x336c62883851072) (w 0x6ec41787870b7e 0x5525d4c57b1076 0x2ea44178cdb0a56 0x6f43b181bf0e7a))) (q (q (w 0x6ec6058c4f0b7e 0x5561e887ab0f12 0x20d41eb8d8b0ffd 0xeec1b385bf09d6) (w 0x6ec0e087ab1076 0x76c41581d70e7a 0x6f63c481551042 0x149405f8b4b1275)) (q (w 0x1d8c4df8bbd19a2 0x6ec0e087ab03a6 0x76c41581d70e7a 0x20bc3c481551042) (w 0x1f7c2dc40bf837a 0x8fc03c882082ab 0x6f60dd814107d6 0x34b4620823f1041)))) (q (q (q (w 0x5540de81090316 0x6ec06a80db00d2 0x311c11f41bd817e 0x40c1f987d11042) (w 0x1a40dd81970316 0x6ec0a581bf817e 0x393c66d40cf819e 0x2fc0dd882f019e)) (q (w 0x1f7e0dd814a819f 0x2ea615883d50791 0x47c2978c4504a1 0x20bc0d281b9091e) (w 0x522605c0bf0376 0x2ea4605815f07d6 0x4246968821047e 0x33c06986050fbe))) (q (q (w 0x2fc0dd882f037a 0x24404b87d0819f 0x6ec0128148837b 0x20cc4cc88e89753) (w 0x20a42c089d317de 0x1f4402d805d0aee 0x66c0c688391752 0x20841f98c2b074e)) (q (w 0x202441a81bd047e 0x32c41d810b0206 0x2fc302882b019e 0x1f42065c82f0376) (w 0x2ea602c80ef004a 0x32e0dd80cb0295 0x2084605c605047d 0x310605f882f1a5a))))))))) (q (q (q (q (q (q (q (q (w 0x6ec06e8155037d 0x32e3ef80cb017e 0x32c05f81091881 0x33c3ef8103037a) (w 0x20246d240cb817e 0x1f42067c0d301aa 0x50c081818b188e 0x2fc03481bb07d6)) (q (w 0x1cc61488211816 0x55606580bf105e 0x2fc0dd882f1681 0x6fe15883c88317) (w 0x34c1ea835d1e4a 0x8fc1f5809102be 0x2fc0dd83db0316 0x62e065813702aa))) (q (q (w 0x305c0698ba9033d 0x6ec1bd83811a5a 0x8fa1aec137017e 0x62c41047df9682) (w 0x62e0aa80cb06ba 0x2fac332855b0a41 0x8fc37d81b902c2 0x202466d8b15106a)) (q (w 0xb6c13284b71252 0x20ec41780d301aa 0x42c1a981550196 0x2fc0dd818b0286) (w 0xd740de87de86bb 0x62c0a18103105e 0x9421aec0bf0376 0x20e47d985218d5a)))) (q (q (q (w 0x34b406980cb070a 0x5541a9835d1042 0x14822adc1bb0316 0x16415e840b1292) (w 0x34c2ad87d100b6 0x34b441c8c1701ba 0x20841c283811852 0xd4c085810306ba)) (q (w 0x32c0aa818b0286 0x32e05f81bb105e 0x102c3e8805b0579 0x20bc0cf810b0206) (w 0x31920aac0bf0376 0xe2c11f81bd0232 0x8bc0aa8c171042 0x5120aac0bf0376))) (q (q (w 0x208411f81bd0232 0x4247928351078a 0x2fc0dd8155162a 0x3dc2a0893a82ab) (w 0x55402c87d101de 0x30c01e8037007e 0x20d20aac0cb017a 0x26b433988331fda)) (q (w 0xdfc0a2418b8572 0x2eb441b818b162a 0x1ffc4be8f250342 0x27c1a181190206) (w 0x8fc0de809d0122 0x20ac0aa8c2b1042 0xfc05f81bb105e 0x31403f803d006e))))) (q (q (q (q (w 0x181406580bd0186 0x2fa04ec0bf105e 0x36205ec82f0c0a 0x2c5420582b1091e) (w 0x1a3407f83590d3a 0x1f72061cc11105e 0x330406185590d9e 0x100c034857b175a)) (q (w 0x4d408f83eb0232 0x8fc1a181b90276 0xe9c60b8dc31042 0x2fc41d81bb105e) (w 0x32c01e8037007e 0xfaa061c0bd013a 0xd0c0dc81351e42 0x32c01b80bf0376))) (q (q (w 0x7ca062c0c3013a 0x31411f88210276 0x32c06181bb017a 0x12dc4b885aa8233) (w 0x30a418580d90a82 0x208404e85b3028a 0x3143d58c23047e 0x4642bd80bd1056)) (q (w 0x6ec06180bf033e 0x22f407a894c82ab 0x102c295838f0d1a 0x30a418580d9091e) (w 0x51c05f81bb105e 0x6ec05f819f0e8a 0x102c49487f881eb 0x55407a803117c6)))) (q (q (q (w 0x30c04e803d006e 0x2f4062823f1042 0xfc41780bf175a 0x51204ec1190196) (w 0x6ec04e80731852 0x31411f8821017e 0xfca04ec119017a 0x6ec084813d1a5a)) (q (w 0x30a41f940f5817e 0x2740d48073019a 0x31411f882101ea 0x6ec06580bd0186) (w 0x6ec07e409d817e 0x20aa05ec09d0e7a 0x2214061c1e31f06 0x27439e80bd1042))) (q (q (w 0xd9c4a2897c817b 0x36b422282f70296 0x20ac3728af5106a 0x20bc410888503c6) (w 0x1cf405f883b0376 0x2472062c0bd013a 0x286441888330d52 0xf3c3ff82ed0bf6)) (q (w 0x10f422289731072 0x20d427984f10886 0x27439e80c51076 0x32e05e848f096e) (w 0x33641581cd0eed 0x1cf405f80cb0dca 0x32e41780c5013a 0x32c64480cd0e79)))))) (q (q (q (q (q (w 0x2f404e80bf105e 0x81406640bd818a 0x27439e80c5017a 0x31622c85f4817b) (w 0x944260840f1062 0x20ac3728545106a 0xf4441081e305d2 0xfac4178029004e)) (q (w 0x1ffc04e873d010a 0x2f408187d107ae 0x2082013c825017e 0x6e41e8818f0186) (w 0x1cf40dd83eb004e 0x9e05f80bd013a 0x17431d864114d5 0x2fbc38b402980b6))) (q (q (w 0x1c04297857b1072 0x6e409b85bb0b7e 0x144420788310052 0x2f4081810b04a2) (w 0x57c69583af010a 0x1b9441a8efb1066 0xf4441081e31056 0x2fc1eb87ff105e)) (q (w 0x20ec1ea881f0376 0x2bd2014c09d0e7a 0x47c2dd85bf1292 0x20840f1882b0052) (w 0x2fc0dd882f07a2 0x2094013809d0e7a 0x1444359868c804f 0x4dc2a2894704a2)))) (q (q (q (w 0x16440f9843d070a 0x16ec2df819b15ea 0x42c0dd83cd066a 0x221405e81030212) (w 0x9c3d581cd1056 0x20bc05f809d0e7a 0x6ec417829a804f 0x9c05f80bd0216)) (q (w 0x9e04e873d1866 0x1cf40e281dd1819 0x27652b8f8c8053 0x16fc57a84e70051) (w 0x2fc0dd882f0b76 0x20aa014c0270ec6 0x9c3b18029185a 0x2f641786c88053))) (q (q (w 0x2fe01486bf1041 0x30e0ff8c8b1bc9 0x1eac065ceef0575 0x33405f881e819b) (w 0x20ec26985bf03d2 0x2f439e882f15ea 0x3dd2066c87f1042 0x1cbc410883505ee)) (q (w 0x2f439e80291bca 0x334269808681eb 0x21e41780f515ea 0x20c066cb2f0ffd) (w 0xf7401840f5810a 0x164426980fd9276 0x20bc2dd85bf15ea 0x20ca0a3c1e90233))))) (q (q (q (q (w 0x20ec2bd8a431382 0x1b2c3498cf7106a 0x16fc2dd8af50886 0x5560a3882f03d2) (w 0x55207ac0f5081d 0x20c43808aa10cae 0x322c018825101ea 0x33dc2cb8601106a)) (q (w 0x1cf44178c1f0b76 0x3eb20aac1e9017a 0x3d44188155123a 0x1804018883504a2) (w 0x322c67b8443087a 0x307c2dd8af50b2e 0x7a42df80bd0e7a 0x51c2df809d105e))) (q (q (w 0x2cda04ec82f03d2 0x149c41a86cf05ee 0x20bc59380c70bfe 0x181c3c840c78052) (w 0xf4c47340f58bf2 0xd9c48787ff1076 0x208406380f50da6 0x2f41ad873d1bca)) (q (w 0x20bc1ee86b304a2 0x20ea07ace6f0052 0x51e6cc8367129e 0x1cf404e8ddb0f55) (w 0x208441d8835017a 0x55640f882f0186 0x20ec17b80291579 0x20820c5c0bd0e7a)))) (q (q (q (w 0x2c4a0c5c18b1bca 0x56c12885630a72 0x15ec2c888290062 0x55441284c10316) (w 0x3d404e87ab106a 0x55605e873d103e 0x366466582650181 0x62e6ec85510c0e)) (q (w 0x55407a882f0dca 0x332c2e98d1e831f 0x63c69085510c0e 0x63e0aa80f5105e) (w 0x21b20dec5910061 0x7760de8b9b0aa2 0x55407a882f031e 0x3e430980c0831f))) (q (q (w 0x8fe26c86e515fa 0x20bc0aa818f0186 0x21c0fc8c8c82ab 0x63e0aa8087905e) (w 0x16ea14dc1551271 0x7e414d8251037a 0x63c0aa80f5017e 0x6f46f240bf903e)) (q (w 0x2fc49d818f01ea 0x2ed205fc83b02aa 0x17246ae815587a6 0x20c400088330c1a) (w 0x1304128840f104e 0x20ec3008761037a 0x20bc57a85971916 0xe3404e87ab0052))))))) (q (q (q (q (q (q (w 0x3d441a873d017e 0x20a405e81190b76 0x20bc48541199a56 0xf4c3ff41198232) (w 0x1cf405f8eef031f 0x7e40ff887f1042 0x2743d580bd0232 0x20bc0ee818a8537)) (q (w 0xa6c08c81ff03f2 0x20bc14d823f01ea 0x20ca0c5c11903fe 0x10dc41486430e46) (w 0x56441d829d0002 0xd0409f83d30ffe 0xf8c1f28dd90d6e 0x1eac014882f0f9e))) (q (q (w 0xbdc05f838d013a 0x4640ff8821106a 0x21c35e80bd0e7a 0x17fa11fc5330316) (w 0x31e41780c70812 0x1cf4063823f04a1 0x62c08c81ff1042 0x31e05e80f5010e)) (q (w 0x376450a85a906e9 0x31c57a85b5027e 0x4640fc809d105e 0x1e4204ec0f5010e) (w 0xa414d83e5147a 0x4640ff882105ee 0x1cf40c58835013a 0xcc746409d817a)))) (q (q (q (w 0x1e2c0ed8846817b 0x94c4db40c7907a 0xdec1c080108233 0x1f940e680148317) (w 0x246388c5e847f 0xaf660a853c8537 0x33721a1c1231891 0x30c4430435b83c2)) (q (w 0x1ee21adc30706b6 0x3c4527435d83aa 0xdd654a80f18eba 0x20d439e8e0901ad) (w 0x16bc41784bd097e 0x306c36c40d78052 0x1b4c2df813919b2 0x2743c4883b0fea))) (q (q (w 0x17402b80d71056 0xbe43e88441104a 0x15ec5a48af711fe 0x15d44f28a2f0816) (w 0x2a5c2848b3f13da 0x1d741998afb0d26 0x35e41785cb06ea 0xdd43ae868515f5)) (q (w 0x1f446a980d68717 0x293c5178af716fe 0xdd43ae83330a12 0x2bdc56240d7905e) (w 0x35a199c37502ee 0x35e1c58333071e 0x2bdc3e880ef149d 0x14245bd857500c2))))) (q (q (q (q (w 0x282c55a8c268667 0x2c9c51085cb1056 0x1424417802905f2 0x2bdc199857b01ae) (w 0x271c41d438b949e 0x207c3c4863b0c82 0x1f446a98b891656 0xccc2bd856d01de)) (q (w 0xfae2848a4f15ee 0x23404480070191 0x127c25285ad0972 0xa441187cf105a) (w 0x209420683330af6 0x37c225838b11fe 0x48c3d5811b0ec6 0x279423680d7043e))) (q (q (w 0x1e57b8a4f07d6 0x1ffc1e989d1103d 0x2743c4883b047a 0x1eac34980071056) (w 0x87c62581230d1a 0xfac4f2844b08da 0xccc2bd80d70a12 0x293c47f840d15ee)) (q (w 0x1b62003c38b104a 0x2eb43c483b50af6 0x35c2e584191076 0xfae199882f11fe) (w 0x34dc3d589370b59 0x1a4c34685d10642 0x1424014881f07d6 0x1e242f48a4f0af6)))) (q (q (q (w 0x20ec510882b175a 0x23fc06b85cb0832 0x35e0038333105e 0x2c5c225823d031d) (w 0xf5439c87ab0fa2 0x2bdc284800701ae 0x209452788ff081a 0x25a473740078716)) (q (w 0x63e1848cc481af 0xcce0b281690fa1 0x1f621c5ca9d11ed 0x78c3ec43eb9e76) (w 0x502207c0150fca 0x28cc3a440398072 0x20ac7bc8748894b 0xcaa290c8610ee2))) (q (q (w 0xbfc6cc8a9f06aa 0x36744654305860a 0x5bc0b987d486ab 0x264c511886e82df) (w 0x156e1d38d5e8a73 0x237a2b6c15b136d 0x165e41786af1b3e 0x2542d5cf2b0fc9)) (q (w 0x24a402545b38cb6 0x22a449686168b6b 0x165c2da46018b2e 0x25449484ae8b6b) (w 0x21844b0878c895f 0x298c23f465790be 0x2ba2342c5e115c2 0x141420546bf875a)))))) (q (q (q (q (q (w 0x346c121823514c6 0x165c01285f713ea 0x15c03081a08bef 0x22bc46c88468df7) (w 0x12be2cb84ae8e47 0x20f21b4c1f506d1 0x376229cc5391326 0x4ac016802b0bee)) (q (w 0x5c46ec473981e6 0x101401284b508ea 0x145c01580090a22 0x3cc095802d0e72) (w 0x1d2470885ae8e73 0x1e461e6865a8e8b 0x1f423eecab51a35 0x215402587df97f2))) (q (q (w 0x14ec07989291202 0x12e2cb87390a02 0x67616286650339 0x199667d85c918bd) (w 0x1ce429d812111d2 0x34741f28fc88feb 0x32741b383850cb6 0x18ec34084910816)) (q (w 0x244c23589f70c02 0x140402780af131e 0x25723fcc5970cca 0x1f943f1863f1306) (w 0x29c10d87ff843e 0x3cc27c87f50ff2 0x1ce4090804b0a76 0x12d423587de8feb)))) (q (q (q (w 0x3cc09086650fea 0x1f72332c7390a76 0x3f341f887f58b02 0x5c4025811512a2) (w 0x49c39c853b0056 0x1c8a025c0f30cca 0x30844d58e6b0b5e 0xf4c0c083cf041e)) (q (w 0x49c004811509f2 0x1f720c0c0f30896 0x215a107c7b919fe 0x20a2332c8d90fea) (w 0x1c8c33287dd8d6a 0x14ec01284b50896 0x3cc0938115041e 0x243a107c4f90e72))) (q (q (w 0x20a43a3885f0f6a 0x1d5c7bc886e8ccb 0x14823dac7811076 0xf3433287b50fea) (w 0x12dc0c0804f041e 0x4540128927096a 0x14a420280f3024e 0x14ec02589fd0a4a)) (q (w 0x37446ce41818e72 0x9144ba85af0e52 0x16ba107c59706ce 0x20ea290c8610e52) (w 0x83c41586659556 0x12dc29082e907ca 0x1d12107c2bf131e 0x13c4c7820f096e))))) (q (q (q (q (w 0x27f420283cd07a6 0x1ca60fb81a08a43 0x211a3dac9ab1035 0x26da3fcc5af1586) (w 0x20ac39188470abe 0x3b0c4db88568abf 0x1fe42af85811076 0x1ed40fb817b074e)) (q (w 0x263c25b8745041e 0xaba107c4f9057e 0x1f944ae87d50b02 0x1484107804f19f2) (w 0x27f42928529080a 0x2154737420f8fba 0x83e4fe820f09ee 0x1bfc2358ab50959))) (q (q (w 0x83e10787b919fe 0x12d402c80510e51 0x8fc37f42af88d6 0x196c61782af047f) (w 0x3cc0c08121041e 0x12c4fe85250a52 0x18fa0c0c7390a76 0x36443ff420f95e6)) (q (w 0x1ce407984f90242 0x13de35a883a855f 0x1ad441545218fea 0x12c3ee85210abf) (w 0xabe07982af024e 0x14863d681c90ec9 0xabc391c6b50051 0x14ec0c08a7f0096)))) (q (q (q (w 0x8a44d7404b8e72 0x173431d8a630496 0xb8467c805b1536 0x165c52a89f508ce) (w 0x86c10f863e8303 0x119c01286170302 0x12c28484ff13ea 0x165c39c853b01e6)) (q (w 0x6066368e6e8097 0x142411a82af902a 0x35a30bc7390096 0x8d429d86171716) (w 0x35e02587390a12 0x8d406b8469055d 0x35e39c85090096 0x205447c8a63083d))) (q (q (w 0xabe29d8aaf0bc2 0x6b434086cb03d5 0x14042f0841f0886 0x107e1d383a4835b) (w 0x13c6ab8a7d0189 0x1f0c0d6807f015a 0x3cc28089e91252 0x14ec55784b70f56)) (q (w 0x39ac2cb8739195a 0x22fc46c8856815b 0x20a446c881e818b 0x2e2c1e9844b0d6a) (w 0x30fc737823518e6 0x12c05684f90056 0x6b606b87390a76 0x110e0dd86fb16f9)))))))) (q (q (q (q (q (q (w 0x1ce411a81ad0301 0x1b4474541818096 0x92c6b7825f0e7a 0x3a7a0d6c2370bd6) (w 0x68409c86cf0cc2 0x17d434285f900a2 0x1a041e68d1d035a 0x12dc1e9804f18e6)) (q (w 0xda42808601155e 0x3cc004812702ce 0x14ec02580ad0302 0x132c0ce41ad8e72) (w 0xfc46b78643190a 0x150c02782ed0102 0x6b440c83d3055a 0x2b4025816706d2))) (q (q (w 0x1ce429d85010c02 0x6040798009024e 0x6b619d8c84833b 0x20417682c51356) (w 0xf4c0278819055a 0x97c1e9824a8c2f 0x11fc34284450296 0x198655785e10012)) (q (w 0x28341f18687083d 0x29c02d865718e6 0x1804004820d0cc2 0xf3455784b70a02) (w 0x83402c8a4c841b 0x35c0ce85b50c2e 0x6042808601015a 0x2409387390a76)))) (q (q (q (w 0x25dc2fa419d81e6 0x2abc1e988d10496 0x4442da822b0c2e 0x44628086010012) (w 0x59c0d280550749 0x1b3c1f1897e841b 0xf3468e820d074e 0x13c63986870d02)) (q (w 0x1404300800907a6 0x3f247548818841b 0x107e02783a7077e 0x1bc2de80510969) (w 0x8341e9841f034a 0x24a42cc420d82ce 0x4dc09a8111041a 0x35c29d819d0266))) (q (q (w 0x1ce40c08501015a 0x165c0798009024e 0x7d47968c128223 0x24a404a84af00d2) (w 0x3b1425941338b2e 0x298c55b419d8a02 0xab2106c597155e 0x8dc1068819035a)) (q (w 0x13c1e68d1d058a 0x4cc0ce807f014e 0x4ce2bd85010c02 0x167422f848f0959) (w 0x140406b81110266 0x49c39c853b0302 0x3f32088c0f30012 0x22ba099c2171586))))) (q (q (q (q (w 0x2abc25b87f90b5e 0x5fa099c4f90266 0x1b3c008868105f6 0x35741c28edb172a) (w 0x22fc7088c5910be 0x39e455789291356 0x22bc4228fcd1172 0x49c09985010c02)) (q (w 0x60408880f30012 0x1ce429d80d7015a 0xd8c39e419d8b2e 0x199c37b82ed072e) (w 0x23b41b18ae2835b 0x31ec2fc81ad106a 0x286c03f8241046e 0x9542c083f102b6))) (q (q (w 0x23642258b8b009e 0x8362c08856835b 0x112c2574237908e 0x67411b88d9035a) (w 0x4cc280860109f2 0x35c05681810222 0x67639c853b0096 0x3f3402686c31055)) (q (w 0x67425b8855042e 0x35c05681110266 0x102a056c7390a76 0x12bc22f80571e5a) (w 0x4462cb8929012a 0x31ca099c04d042d 0x1b3c3408133079e 0x1e443578769070a)))) (q (q (q (w 0x6ec01481110cb6 0x3cc0048127015a 0x1ce40c085010a76 0x1f7c012879e815b) (w 0x12c06b853b01e6 0x60428080ad055e 0x3d64259404b8e72 0x286c73740ad8f3e)) (q (w 0x2b62cb80ac81af 0x2b401288f90fbd 0x12c39c853b01e6 0x2bc1e987d4815b) (w 0x112c2df820311b2 0x13e452a84ad0fc6 0x1bfc09387390a76 0x3cc02580ad004a))) (q (q (w 0x604254863e8303 0x3cc012821b043e 0x89c5b44181815a 0x14040798131044a) (w 0x60402584b302fa 0x6762cb87390a76 0xf3c10486b5010d 0x136426d8a410b76)) (q (w 0x140429384d31826 0x25da043c59702fa 0xb2c21083890d9e 0x31b431983cf05b2) (w 0x136c25a80870bea 0x12cc0be852709b2 0x3bbc43440878b2e 0x339c33387c30ea2)))))) (q (q (q (w 0x136c25b836707da 0x1b3c1ee41ad89b2 0x17e42dd81ad046f 0x21c0278e6f0bea) (w 0x1404293819d0242 0x12d4269817d1826 0x205405681810966 0x165c02587390a76)) (q (w 0x1f0c5ed87ae810f 0x5f41ee8500815b 0x21c29d85350b2e 0x14d20c0c7390096) (w 0x67639c80870a76 0x149454781390b75 0x6740be84ff0a02 0x49c02587390302))) (q (w 0x165c07980870012 0x16ec09c82368303 0x5f460985010a4e 0x29c5c584b309a6) (w 0x21c00481270302 0x3cc39c853b0096 0x149451d804b8b2e 0x43c59702fa))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,58034269075629479643529248),(1,2312459644815663563120083932143647),(2,18943649122957368540276134029824450600),(3,120410952581174),(6,1026919682631073927),(8,1026919682631073931),(9,1026919682631073939),(10,657604719695413264),(12,1121525515335147634),(13,8265127751547974066200),(14,515043509127709532471063355532),(15,14362820694),(16,123709487775768),(19,10268098593),(20,442401),(24,995415378846400626),(25,16173719607),(26,1121528814205984944),(28,55616823422429918951276679),(32,8892249488366194991249),(37,116012369559703),(38,15435522103),(39,1425454),(51,9887873682463994781706),(53,53199119357152700186869899),(54,936862535705043083),(60,12953460790),(61,515044717463179285298995609736),(62,436899746691670033),(67,1013425928662540439),(69,563013731605766173),(77,1040445877024596103),(78,15100780598),(81,1013428126544494616),(85,8670956121173276352647),(86,74962256118040382444666910),(88,510079659085119510680716787846),(89,927837191354318991),(90,1008893188419584033),(92,1085495067438080145),(93,68917073748280761432785010),(94,136355616604215),(95,123707541659702),(96,1121523863450353816),(97,1026944423991713949),(98,8043618153843279872031),(99,8265006138415385100321),(100,123314123386405014953541657),(101,842208868204535825),(102,3624255518),(103,310372747068464913259505458817844649230472),(107,968387732895285363),(113,118211594543305),(116,8117414157133615882380),(117,1085491220019667089),(120,1017933926738583666),(122,123705595158582),(124,136905372598441),(125,64987511238522682488291475),(126,136354274689230),(127,74961555222847426533671026),(128,58337054090517623562469515),(130,64383048328715367900954771),(131,16644300855),(135,8375808215993789177970),(136,64080706283422559432220811),(137,1013430876330533009),(138,1008893188151312417),(139,1053944571010342955),(140,65892287042749350055206967),(151,7932964729695451136033),(152,92918531571846),(153,15436562487),(159,1121523315909451977),(163,75264524642021446139691040),(170,1044962122311098536),(172,508932599234945041),(182,123708548309137),(183,8080511661237051899962),(184,1058472919313989746),(189,4462669911486872350414054800654482),(190,1026944424327389391),(191,4685796232327918636607165634232434),(195,58034269075629479643316253),(196,72543150100180579761258528),(197,8412584594056007590027),(199,9187564043224904753297),(201,864778000343646241),(202,8855446047466539458593),(211,8301935639966459764766),(222,8302030246898272804978),(223,864795044787683505),(229,711652313672458273),(234,711654513232846881),(236,1008911880117420065),(238,616566985757479884046579507314),(239,716158662482206859),(242,8855085709465013911584),(245,16643448862),(246,1117016413451837497),(247,34458075608697675058839570),(249,869298094524858422),(253,508960089374588960),(256,436884901942722589),(258,123709018349721),(262,837722863246729274),(263,8670987621623938113618),(266,711654513233231905),(267,15436562490),(268,91819019944070),(269,94018043199622),(270,98416089710726),(271,124804368777350),(272,14905419600110310195234),(273,1085492869623087313),(274,95117554827398),(275,99515601338502),(278,9187564043225575850098),(280,1121523313157210166),(281,9150593972440189042721),(282,15705333875),(285,2089335797133173826439968242941962),(286,355825057190502431),(287,67705675727151245697269793),(288,72544183090852945235066894),(289,113813212414094),(290,9187564041576040202424),(293,95668787273862),(294,126455112851590),(295,126455515504774),(296,1753174),(297,981871590654828571),(299,554659404363592176053975769105),(300,864778000343957537),(301,297137347494716231541116469282),(310,11879440430),(318,262473513392659557448776220682),(319,37783175050993310567456799),(320,292766414727798813),(323,8892398125847945208020),(325,596756620582909859418164805746),(328,8892389103253648261258),(329,1053944579064430763),(330,1053937981860438154),(331,1085481322133446801),(333,571997215260460432664879808651),(337,1115162498626862554142646482961081441754259482),(338,20771540470983943131799324541116284994),(339,37782510941182860168790047),(342,16108011632),(347,544751652587908354480348020884),(349,1531950),(350,532377693172809480414463901836),(352,37783138157505163148353567),(358,4766925871952262943298156806602913),(359,8855491120847081283680),(360,1049465171041722536),(368,8670996659618042208395),(371,15436726350),(376,1022385842474016842),(377,37782879758955349073412113),(380,986406529787306098),(382,8412526042863006523531),(385,4462669911486872350414054800588938),(386,9187564043226448273583),(387,1008911879848075288),(393,8892168412026620747834),(397,1080969475833340078),(399,1080984870673580113),(401,562982392705753130),(403,136904768651379),(404,118211795902519),(405,75264524642111064458494120),(407,102816485367922),(408,99517816004722),(409,986374640459890742),(410,102266662445202),(411,98968060182643),(412,1121528813467541680),(413,508960090381090833),(415,70730425570698809547391072),(417,8265109706363072757856),(418,123708548587665),(419,20771621605574722358532351492748804162),(420,134705006485564),(422,4611978784842451255322),(425,815239503753166984),(426,1117015867520909405),(429,1008911880117485601),(430,8264852999535111446558),(434,71032804635591001771557038),(436,66496713050082214595928203),(438,9187564044875917402320),(439,123617277192009961460531234),(442,1017933926738903154),(443,136349642924089),(444,118479157797546218477649944),(453,8854941611871271845920),(455,124259646742642),(456,2434136767347830231678982132613144),(461,4462655047742924050855373231497355),(463,571995099381985655736910594162),(464,360331405596942367),(465,1121528812326428718),(473,563013732276854829),(494,2031731),(495,72544182901672625974984735),(501,58034195383254618657792033),(504,1884284),(508,282280555275775397087943393298),(510,127008022667399),(513,8117283551094550700171),(515,123709823656081),(516,1121528264047370354),(519,67706930105748257946779681),(520,12027736550504451858438),(523,995415928602190022),(526,8043694749126906568850),(534,75264487703576477149823091),(539,2434168959531839468935591106019362),(541,544759813907214513786699530354),(545,554663636010172039685301428257),(551,563009333156601885),(554,1058470170803470504),(555,2914842299064660647967),(556,128100688592944),(567,1053962173599563979),(575,69823399115051613505339494),(576,436899196936232992),(577,75264524628591471295561904),(578,8671010164368401842290),(587,1121528813870252205),(590,579423646275164632418259566672),(594,8264825971336050040848),(614,508950193568473105),(618,616566986015747814076620333170),(626,9187041549242675453984),(628,72846451650959024357851345),(631,9187577554025263587538),(633,1080987069898670224),(634,1008923428546789520),(635,1015923),(638,9187564045425672847533),(640,118211795902578),(642,120410819158130),(643,117112149532786),(644,120410953375858),(646,118211661160562),(647,120410684416114),(649,8080637785666051260531),(650,981901281160478835),(651,981902380672106611),(656,6862900447730471485473),(657,8264825945497660825633),(663,9187505484335053996181),(666,7674777888649368551563),(667,400868200961138702),(668,105565599793213),(671,968389382095683719),(673,15705358442),(676,9187564043226246914162),(677,123314123386405015691821122),(678,70124486651089690659840030),(680,1121528813870293106),(684,134705007009907),(685,6973432276343803748459),(687,15033327712),(693,436897545990701085),(694,4243160997508596293663),(695,990912325082046578),(715,229),(716,62871780292669494613074056),(719,1053963273782313099),(720,508960090112655377),(724,968387732828217458),(725,67706930159792552986853409),(729,554659706595276793534137548833),(736,4612194960923368480800),(738,1121514519010951282),(739,118211795427475),(740,129208120270962),(741,15705358563),(742,15436898419),(743,1062974317032202355),(744,75264635327069211141005426),(745,1121523863517569138),(746,1080993112984207494),(747,8043618172539943247899),(748,8412584596254762442899),(749,8634085138375918829601),(750,869298093518168209),(751,134702188298408),(753,472934588944343054),(758,7564079388915934544008),(759,72544183261979289003458620),(760,1035946126091075698),(761,562999986166915101),(763,571994494623927941041799487623),(765,544997684231667760),(767,1026944424864284879),(768,8892299034010014236811),(769,436896997979717657),(770,1026944420635943057),(772,4612167953620597694493),(776,8523332621290513440904),(781,1080992019110232232),(782,968389380619354264),(783,1117024664621220008),(787,15704358979),(789,486447588594638895),(790,616563963442885808728456102002),(795,14362001441),(798,66800715464475091397607563),(802,1085495067505336465),(804,8597223188074167689330),(805,69823878784447326914224270),(806,127008023109779),(809,1058458625931436205),(812,131957302050988),(813,1008911880251637793),(814,131957301805228),(818,436899197003153440),(820,8412584594056007590023),(828,75264044954694361174982770),(831,864778000343892001),(832,134705409843314),(833,134705409581170),(834,69823399124062662661619851),(836,134155586912370),(837,134155586650226),(838,134154512908402),(839,69823878793458374996631666),(840,124258908258418),(843,8670987639222433071242),(844,981902930294153331),(845,13724918087124272185396),(846,136905641074802),(847,136905640812658),(848,932325396946477086),(850,134704402956403),(851,136355885252788),(863,4169256927072885145629),(866,309521583406471128460841713695),(867,36574175444396339576045600),(868,125359426347153),(877,6419975880146635980825),(878,62569475050789542951002254),(879,8486466158039661658246),(880,68916704772862492212977809),(881,15089887040847405711394),(882,1085492869622636697),(883,3318029),(884,14499591230488700059682),(885,75264524660127115457077455),(886,75264524655623512339390578),(887,14499591248083033849922),(888,1013426478417846350),(889,990912328437547147),(890,990912328639283339),(892,1121530463406276722),(893,8117481711128026448011),(894,1085492869623144608),(896,15101173920),(897,1085496716772851885),(898,1035908187906162790),(899,292759817054060569),(900,1080944184179867760),(901,15052993570294320398402),(903,1117024664621220021),(904,8412728729038447321295),(905,8855450586803382140958),(906,8855419053355559501905),(907,74962071826278524797993074),(908,914274159763513375),(909,9187564032779745624237),(910,702641815480746012),(911,8855491110949664440362),(912,136905372786869),(913,942113),(914,1116972981198831736),(915,716134467521413152),(916,66498041229166870657138828),(918,1053922586415644778),(919,132506252443855),(920,1026919683100868776),(921,40047760311273757084720126559883165810),(925,68917073748282960858718322),(933,810742502202146832),(937,78620383592518),(940,70428341721281187605495922),(942,1017933926738837618),(943,684627416971264024),(944,927820691699654671),(948,9150593953747551846433),(950,1053959973031501867),(953,75264524655623513480536238),(954,1085491219147604110),(955,12952453150),(958,114904267309126),(962,8265123235304366096417),(963,68917073721228923340202098),(969,3948013104425213583391),(971,8264929558523847909407),(972,616566985868011708808265302160),(979,124259109585010),(980,41377110011420721765582238084974600306),(990,75264524642111066337509490),(994,1085496168627806416),(997,71335294367430789385797746),(998,1058472916428152946),(1000,80273610948662),(1001,596754805902741702082668199969),(1002,837749804301860922),(1003,1121530463741853896),(1004,864771402066083904),(1005,927821796849270862),(1006,14630674522),(1007,126453636219014),(1008,539769061058762446553242501160),(1009,981864992377716826),(1010,1008886590141939808),(1011,7822338331537795268742),(1012,123708548259985),(1013,66196436693305054948753422),(1014,75264524628598618926473392),(1016,5050916749138848424991060429242575),(1017,53801811172329814988398618),(1022,98967590600828),(1024,7932964730244871307328),(1025,130306826453197),(1027,136904768725107),(1028,1085492868750647441),(1029,941311152100073486),(1030,1121528812594897041),(1031,563003285641371677),(1032,614090803705735665615608791154),(1033,436884901674221593),(1035,118211392749703),(1036,15436218384),(1038,9187564044875917443246),(1057,8855279414832968810608),(1060,1040455773166362759),(1061,118207567519858),(1062,1581102),(1065,71334740861516985543000203),(1066,127008023118031),(1070,72539681729485454631493661),(1073,9149877826975000952858),(1077,68009715170148506821427233),(1078,72846267160999739034099826),(1082,8523391177432659263602),(1087,136352327991353),(1094,70730278001249820706267283),(1095,7084387480707046834209),(1098,4243043903368260198426),(1101,66497856833787026402918545),(1102,1035946125889773774),(1103,66497856761726133561598091),(1104,58033826439365945212018721),(1105,995357646566055968),(1109,126458535796947),(1110,644071375254192175),(1113,7600900817820719300686),(1117,7084067673450014531610),(1120,1008905284121591904),(1124,136905372278937),(1128,136901345615986),(1129,123160135155913),(1131,8301516768362507747342),(1132,409872651033993247),(1133,8634112156668168364046),(1136,34155069282441135797829663),(1138,8707921672962785812686),(1140,2031846),(1145,292764215570325529),(1149,1085497266461343889),(1150,72846304054485687295729778),(1151,120410953269362),(1153,4612167953620597465117),(1154,864786795631353905),(1155,508960089509019718),(1156,113813011112078),(1158,216198623455862801),(1159,292764765259038737),(1160,292766414593564689),(1162,1058459725644046478),(1163,72845344589573134576918664),(1164,68008940267284170283630647),(1165,8264979067335235330075),(1166,1058473471284658290),(1167,436897547735801887),(1168,8855473062466563088465),(1169,1058466873409683663),(1170,36574175444396339576037408),(1171,118211460325511),(1172,1026937277300465809),(1173,39216931959250222094769221038484062344),(1175,114905475383328),(1176,66496823744058005826723980),(1177,508942495779250208),(1178,118210990121095),(1180,2031703),(1181,2031830),(1182,481917598943272974),(1183,837768498281513018),(1184,842271545871089778),(1185,282280554095039643588122443794),(1186,562985691509096496),(1188,118211527385238),(1189,72846267160992591470190726),(1190,102266997989522),(1191,562985691509096480),(1192,15436873824),(1193,72544183234994530919088192),(1194,12952387614),(1195,1012669107979486760398422941730),(1196,61057211016662830317445259),(1197,707150362641645626),(1198,80273610948732),(1199,1053962166686457949),(1201,1040449725382910154),(1202,15705227370),(1203,16644685902),(1204,1040455773166624942),(1205,14362869824),(1206,14362591262),(1207,1753212),(1208,1117015867252219958),(1211,1117024664621293736),(1212,16644292638),(1213,120960977133715),(1215,16644571200),(1216,16644833376),(1218,1062978720179241074),(1219,968388282987126926),(1220,4612203982418153299997),(1221,7416298266895443984529),(1222,121508719665298),(1223,62871780463815627174445190),(1224,8744783628215493673102),(1226,508966136890007599),(1227,4612231007314720849945),(1228,1058472919582457970),(1229,66196252509633430609363084),(1230,15101198369),(1231,563003285104222237),(1232,1058466322848489614),(1233,265742617403514906),(1234,616568195162869804197345689739),(1235,481935743771099215),(1236,7674777890839935180842),(1237,123159933321309),(1238,129206173802669),(1239,131957301846188),(1240,1040445877024571527),(1241,562985691307573277),(1242,4612167936026263920666),(1243,517946946456313882),(1244,6494024117452704669832),(1245,563012083009732650),(1246,986406530189934742),(1247,1026944424796692625),(1249,7674750867052342616200),(1250,130307833036972),(1251,563009333223710749),(1252,481917598876090382),(1253,1080992568462647392),(1254,56826413324833400894414988),(1255,436892599261995022),(1257,563012083009683516),(1258,936862532081139847),(1259,1085496716705767594),(1260,8265127720761850642528),(1261,94012271190042),(1262,8855274878243026100282),(1263,616566985867583820107105140768),(1264,97311141593120),(1265,62871263855890825760309384),(1266,986406529451376754),(1267,562985690770702365),(1268,1085492868750647503),(1269,72544183262030423676387342),(1270,1017933926604423282),(1271,508942496047554577),(1272,1116978476004679711),(1273,130300517449788),(1274,1058466322848465038),(1275,129207784038539),(1276,544971292731113504),(1277,1013430327111688306),(1278,981902930495455347),(1279,74962071826268626642419758),(1280,1008911880251703329),(1281,1121520566459342962),(1282,463901001410535438),(1283,968389381894381715),(1284,990912327095312498),(1287,1080943079768596527),(1288,1302574),(1289,9187564043226448633971),(1290,118211393167510),(1291,9187537021627811831922),(1292,563012083009585200),(1293,1040449725315760270),(1294,114363102093451),(1295,981886976972283931),(1296,1026944424931451080),(1298,9187564045425672831090),(1299,968388282987135177),(1300,120410952876179),(1301,1117016964482875506),(1302,968389382498762887),(1303,120410617782426),(1304,1103485820943999067),(1306,118207903088787),(1307,1026944424797143240),(1308,121510330515570),(1311,1121528813870030962),(1313,1062978720179503218),(1314,1040451375120064627),(1315,1035946125889749192),(1316,9187523452546557943867),(1317,53199119357155448965939336),(1319,120410952876146),(1320,53801811172330366824841242),(1321,73752592550288586625744955),(1324,1013430326775750810),(1325,16712106153),(1326,648548036309671951),(1327,8855148809891133005857),(1328,4612194984014522097711),(1330,986399381619105906),(1331,270248416054075421),(1332,8634067138824910782578),(1333,508966136822898705),(1334,73752592532275843088703636),(1335,508960089509019662),(1336,563012083009732682),(1337,109412682498185),(1338,136902553567369),(1339,1121528813870252208),(1340,414381198463688735),(1341,1121528813870276723),(1344,942167),(1345,563003285842771994),(1346,7121168360168057593871),(1347,900821639964467334),(1348,128108205932745),(1349,936862535235395729),(1350,4611978778243770851345),(1352,9187518997333362139250),(1353,594273484366372778784796188702),(1354,8338914727845094899826),(1355,1017933926738862194),(1356,71032878391039350506381512),(1358,563003285842886688),(1359,136905574195431),(1360,8855495628300301713522),(1361,563003285641101341),(1362,1062978718434410635),(1363,55616491349509745386070151),(1364,4169450602749730758703),(1365,563003285842821152),(1366,1067421838948966491),(1368,1121520564580032626),(1369,1058459725509378102),(1370,114905475416096),(1372,1085496168627699915),(1373,616566986089566315569118585039),(1374,562985691509030944),(1375,8043465016612877893664),(1376,1008926173902381086),(1377,414381199000559647),(1378,68312389324379838768627766),(1379,1121530463406317682),(1380,1017937225139748978),(1381,563013181447299101),(1382,554663635604321152065554440225),(1383,562999985160208413),(1384,14430126215),(1385,8265006121920630620221),(1386,1080987069696835665),(1387,71032952232058840738758770),(1388,4612095881731566354463),(1389,114363102478471),(1390,554655172533157426116802183201),(1391,1085491219147604103),(1393,3948013091778883608607),(1394,15906644173),(1395,1121528814205984976),(1396,508942496047685664),(1397,1085496168627699916),(1398,123615100291544634567647238),(1399,8265006138415116664865),(1400,563003285842837578),(1402,1026944424931295389),(1403,120410952753266),(1404,1121523866068074683),(1405,1099002568590942322),(1406,1026944424058880157),(1407,136904701657257),(1408,64987437370481044064665735),(1409,9187537021626939244658),(1410,1017931727581429874),(1411,1058466873409683661),(1412,1017928976990093426),(1413,8264852999535111446559),(1414,72544220164525770350887084),(1415,72846451628441024945823924),(1416,360331405865246737),(1417,360331405596811281),(1418,98967590600758),(1419,986403780672577675),(1420,6862999541770848927915),(1421,71032730812567764683939986),(1422,563013731270271005),(1423,9003002017000365203609),(1424,8707921672962785788108),(1425,1080993118353596618),(1426,15101173963),(1427,127008023134415),(1428,1017931725836279922),(1430,8855495625552529318092),(1432,8043618172539877081231),(1433,136904701190297),(1434,1121523315976560841),(1435,101709188038688),(1436,1121497470674501692),(1437,481935193277063238),(1438,563013731203112989),(1439,1049459124130234482),(1440,1026944420837302417),(1441,562999986703556637),(1442,544757697290793403921059741836),(1443,39050697307853656492086834695792287858),(1444,986406529921523826),(1445,118211594150041),(1446,70730204065609650000224287),(1447,8597011493599558443158),(1448,14429085767),(1449,71335294367411545180586098),(1450,8338910223695174844530),(1451,9187537021625127215218),(1452,70730204155715732508737618),(1453,1053962167894270027),(1454,1121523315976626377),(1455,127008023060630),(1456,8154429267762761384050),(1457,8855491084563197567006),(1458,132506990485680),(1459,118210788843673),(1461,126455918198952),(1462,1116972981198831730),(1463,72846414748464225292026033),(1464,554663635604325655665584472097),(1465,8412584596254762442891),(1466,66497856833785376866967579),(1467,68917073721255864999002226),(1468,1017931727380103282),(1469,990912328974811250),(1470,1008911880251736097),(1471,69823878784448976517693554),(1472,4611978784842451247129),(1473,118208171499634),(1474,1121525513992953970),(1475,71335294236808805858263178),(1476,8670956121169920614514),(1477,932356186829086859),(1478,68916815462319288170643570),(1479,127008761258150),(1480,508960090113040416),(1481,8744238626131537256495),(1482,136902151151730),(1483,1058473471284396146),(1484,127008022642823),(1486,1121520566325100658),(1487,1121525514999603314),(1488,1085496168560582857),(1489,950328246959071261),(1490,481935193277063182),(1491,563003285104230429),(1493,136349642842136),(1494,1026942225773822109),(1495,127008022716551),(1496,118211392823431),(1497,508960090381475872),(1498,1044962122310992040),(1499,1085494517279613073),(1500,37783138157505163483897887),(1501,1085496717980852429),(1502,123709823328401),(1503,120960977551507),(1504,1044962122311000233),(1505,64986551913254707258335368),(1506,9187537018878160076914),(1507,7932807100959110078600),(1508,8412701696994047139994),(1509,136904768495769),(1510,1121528813870399662),(1511,936862535235526815),(1512,70730204160228680669446282),(1513,7932820613957418115208),(1514,8855364983771751915550),(1515,75264192600716640523985070),(1516,8338896712343852466290),(1518,8043645193034236903457),(1519,981897974974750798),(1520,8855364983772758269967),(1521,118211795402866),(1522,515043206896254627164032450700),(1523,5050916748228279694518374927654944),(1524,114363102224523),(1526,1040445877025063113),(1527,563016481593065532),(1528,123616834470152191827386402),(1529,113808983597131),(1530,1008911879848984609),(1531,72543814183016161840848928),(1533,70730241089747271422132338),(1534,563008783400787997),(1535,16107069552),(1536,5903674262249740066952),(1537,8080538682834816122944),(1538,436897547668365329),(1539,75264524655621865488376012),(1540,8633787881006215995425),(1543,8855365002463449587776),(1544,103916332540050),(1545,1026942225236975816),(1547,869298643206905910),(1548,70427603630808318149271692),(1550,932325396946477110),(1554,481935743771074586),(1559,1008893188419747873),(1562,486447590205251631),(1563,968388282986668167),(1564,1010196854678518973768973959200),(1565,1121523315976298665),(1566,508963937799643153),(1569,481939041164943407),(1573,98416425255046),(1574,8412701700842472407194),(1581,1103450635766685788),(1582,8043748777478558138458),(1583,1040455772025503878),(1584,127008023109782),(1585,8043645190835213647905),(1588,8855495622802609111210),(1589,968361341193633816),(1591,8412701699742960402574),(1595,4169256924873861890073),(1597,1044962121573064870),(1598,128107534688406),(1599,435807185773817442327222927495),(1600,127008760782983),(1601,117657945956491),(1603,1121528813870399654),(1606,1026944423991443613),(1607,123708950970513),(1608,292766964282294289),(1610,1049465171377447046),(1612,129207784546474),(1613,927828394320977935),(1614,1121530461661241528),(1615,4612194960922563051549),(1617,9150666051479267508390),(1618,1085496717980573866),(1619,14631485530),(1620,7600923336362504347663),(1621,126454440845342),(1622,15436333086),(1623,7121168378859754864656),(1624,797193762584780814),(1625,810742502202261534),(1626,864790096045736000),(1628,136905372541043),(1630,436899746691678225),(1632,995415378779332754),(1633,7416311777694326096007),(1634,1121528813870227632),(1635,56221655267120906954227848),(1637,8892375604000980631728),(1640,1013429777154179228),(1642,4612194978517701885969),(1643,121510666248348),(1644,968389379210018962),(1645,1026944424327389329),(1647,1085496717980590253),(1648,990912328102027403),(1649,1058466873409249419),(1652,8707921672960638042284),(1654,927827290380312637),(1656,7416460396482029322385),(1657,128102769434758),(1658,8855301933380123099169),(1659,8892357587952934846621),(1663,981871586695684126),(1664,1049465171444646094),(1665,8634085150470546735193),(1667,557128634464950065476003823750),(1668,7121294485151041167390),(1669,1035913683047817277),(1670,9187347845151808798750),(1671,1058472916629209118),(1672,129203219914782),(1674,4612194984015662948381),(1675,1121514518809747640),(1676,896308694488260742),(1677,114363102060679),(1678,1080969473349263407),(1681,1080977166776803382),(1682,129206643695786),(1684,8671005660219421343883),(1685,123709756276893),(1687,128103306305670),(1688,4612194984014454849553),(1689,6789217058629136621704),(1690,1062978718636040331),(1691,562982392370028573),(1692,927828388281180175),(1693,124806650757288),(1694,1026919682631073959),(1695,1058466322848080019),(1697,72544183235002225621434480),(1699,4612194984015663161404),(1703,990912328102273181),(1705,1058466323049701515),(1706,1121497470674370620),(1709,1040418382992457758),(1710,136904701386921),(1711,4612231017211802509372),(1713,810742502202212376),(1714,1053941280395296874),(1715,1026919682631098536),(1720,475412500584538248063121621023),(1721,8265123242997524987979),(1722,3948017612972643278879),(1724,1035926881885814886),(1726,1116978477548707933),(1727,3947868970543292342289),(1728,1085495067438088337),(1734,292766964819157017),(1737,9187311814154826997899),(1738,355810761995763743),(1739,4543799557155107736773363735101585),(1740,136905372786872),(1742,1117012562409168989),(1744,106115288629401),(1748,4868293345967603203088656224075916),(1750,123709018071193),(1751,8744693534779314937998),(1755,1058470171944280203),(1756,508966138030923808),(1757,8855139752660340957216),(1758,1080947480969355321),(1759,9150593986731289804832),(1762,1058466873409659027),(1763,1058466322915647623),(1764,4612231004564197179424),(1766,37783101309053013278023727),(1770,1085496717980688557),(1772,1884374),(1775,4612230989720387510304),(1778,123709823656093),(1779,136904701452472),(1781,37781330205429361757511722),(1789,1121524407836917814),(1792,1884247),(1793,1121528812259319953),(1794,136905573703833),(1798,355820107844632593),(1803,8855419025868774957083),(1804,47152055005101508593631263),(1806,16644276252),(1811,981886983952621703),(1812,72845418363038630533013646),(1814,66498483964537087903039633),(1815,321263112565330333312722423503567937839244),(1816,66196547657538609962229900),(1817,55617266144289887205113992),(1818,23878683261842879380979743),(1820,1085494517749383337),(1823,62870046285209169762017416),(1828,8855491110951476633678),(1831,7859141725703172726920),(1832,810742502202245148),(1836,5050916749743348250800121921994896),(1839,8596745750431660777551),(1840,914299450343251994),(1841,1058460275534078091),(1842,1026919682966642856),(1847,1884275),(1848,6862891410292029530143),(1851,869293696008462448),(1852,16644784218),(1854,74962256293718159831400582),(1856,71334740848004539675189385),(1857,8855491099955487432747),(1858,2031740),(1860,15771877406),(1862,16644522042),(1864,8670956114573656211590),(1866,4612122917624927739921),(1867,4612122917624390869009),(1871,16644964464),(1872,15436283928),(1873,981883686357368922),(1874,927827291655610446),(1876,292766964282286097),(1877,3948040130970779901969),(1879,1080992567254687822),(1881,465519862336850895076083253388),(1882,869295894763380881),(1883,8043649714780571410522),(1884,4612194984014521950225),(1885,4612194984015662800913),(1886,8855495616205539344554),(1887,4612194978517702271008),(1893,8633778820477157236762),(1896,1058470170803527819),(1898,66498041368780108440174737),(1900,1085496168560468137),(1901,564558995374124356240726499467),(1902,34564106502593652944883161886815764614),(1904,8670987639219748421766),(1905,8855401009271242760281),(1907,8855504637145870639246),(1908,950310105017442335),(1911,292764765259030545),(1917,4612194984014454841361),(1920,539798077934985043193031524410),(1923,711654511353274393),(1925,67706967192906584519057504),(1928,71335294263840300300902575),(1938,56825306493165181198278796),(1939,8265069192108837552161),(1940,8486367051903113371681),(1945,864776896872423488),(1948,1085496716705276043),(1956,8080642289268698595479),(1958,7859263322892843270280),(1962,1040449725315235974),(1965,1022428724232855659),(1971,56220363837385565165502496),(1972,6862837375893064040480),(1973,702645114417717281),(1975,7637672709877644050571),(1981,70729023338881491644309530),(1989,123709823656095),(1991,8523413693780991402118),(2000,1080993116742566029),(2001,1080921090542714928),(2002,64078972100324597892792456),(2003,1058470171273437386),(2004,16644915306),(2007,70730204155715732373979167),(2009,14429577351),(2010,72544183234994528905068603),(2019,126456722620471),(2020,15436611648),(2022,15436824666),(2024,37782879758955350617096239),(2036,8634085138376321482785)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2574519 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4e60798dad0251 0x14ec2df81af0965 0x27520c0c0870096 0x12c0c081390152) (w 0x12942d84087810e 0x4e625b84dd17ea 0x33020c0c6bb1055 0x21c0c0419d8ad2)) (q (w 0x18042af8500835b 0x14ec1a18727118e 0x1dc41b581ad04a2 0x21c025882b10c2) (w 0x1744878014835b 0x2f3c2598a8b009e 0x5419489e8802b 0x12c07981250a76))) (q (q (w 0x243c50840158b2e 0x4a468d8139035f 0x12c079801504a2 0x1cf200ac1ad010e) (w 0x29425984dd035e 0x3cc092853b0fa2 0x24bc68d41398096 0x4e412881290a9e)) (q (w 0x6b407980150ec6 0xb41218244802b 0x12c07981290152 0xdac3af41398b2e) (w 0x14ec36789a50fa2 0xd9c43f8139024a 0x5602580f3002a 0x14ec40083290c01)))) (q (q (q (w 0x4e600a88210096 0x4e40d7c6bb04a1 0x2afa00ac0151042 0x3d543ef4139896e) (w 0xf5c36d87d0846f 0x3cc384880118d6 0x20e212ac04b024a 0x3a7c157c97f124a)) (q (w 0x92c12f8c9d03d6 0x11fc1eb84b7009e 0x1a147c782350d02 0x2940d585e110aa) (w 0x241450c83f084bf 0x12cc2cb84b71252 0xab4737850107ae 0x294235825f0a86))) (q (q (w 0x12c092853b04aa 0x2f4200ac015035a 0x2a40158dd90bee 0x3cc094802d0096) (w 0x144212ac0151906 0x12ca12fc40508b6 0xb412a84670272 0x5412881290152)) (q (w 0xf4402580f3035a 0x89c5c640158096 0x11ac28b82250262 0x47c08e80f308ce) (w 0x2a62cb804b002a 0x802094c6cf1275 0x20ac3c4881f06ce 0x1bec35d896b0252))))) (q (q (q (q (w 0x149c1e883d50362 0x21c28884750a52 0x47c12f819d04a2 0x2a4079804b002a) (w 0x11a435d87d08153 0x47c08e82510152 0x5602580f3002a 0x12c0d981b718dd)) (q (w 0x22ac6ec40a98b2e 0x2a600a80a8823b 0x16040528ab50961 0x1aec415883b0fa2) (w 0x14ec0168251194e 0x54043804b01e6 0x6dc25a40a98152 0x5602580150152))) (q (q (w 0x1ae431b89690e09 0x3cc1eb821f0d76 0x2a600a80290096 0x12c0548125035d) (w 0x1bea054c0150052 0x135c3708c130a52 0x90c1e88bf506b6 0x320c29d84b50966)) (q (w 0x29400a81bb010e 0x21e2cb804b0152 0x12c043811f035d 0x15e200ac0150052) (w 0x38a025c46902d2 0x5429e4087802a 0x38e07f819e8153 0x1ea408580ff8e52)))) (q (q (q (w 0x2de42e589d70816 0x16c02c80511cde 0x165c1e68b2703ee 0x3fe0fb80fe8253) (w 0x22d43a68e9711d5 0x23a209cc7bf1186 0x27a473783cd0b8a 0x165c59381290962)) (q (w 0x545938e6e8253 0x1a320cec0090256 0x4d408486a7198e 0x6b60d2819f0a5a) (w 0xf14353810b01fd 0x335207fcc110d1a 0x3f3440c83f10052 0x2544a88133055a))) (q (q (w 0x199441441b180ca 0x806014882b0367 0x26e425b81390d72 0x2f2c13781b117d2) (w 0x26b400881f701fe 0x3e8209cc597078a 0x17c75e405580aa 0xfa402a8139143a)) (q (w 0x28e209cc3cd135a 0x42c11781a9066a 0x17c31d8991135e 0x165c02a8059143a) (w 0x12542478d348363 0x6c40d681a50cf2 0x2c9c5bc85cb00aa 0x172c09c8597002a)))))) (q (q (q (q (q (w 0x4a40ce83cd16f2 0x21c59380c303ee 0x4ac09380150096 0x2de2025c5970012) (w 0x11ac2e583cd1cde 0x4ac00a8b270096 0x1ad4100404b8012 0x440a5803d15aa)) (q (w 0xf1c0188af50316 0x266c0cf8729078a 0x165c0fb83ff00e2 0x4a604e820080ab) (w 0x260473c87691555 0xc42dc86af1d0a 0x13c40fb81290d6a 0x2f2c025812b00aa))) (q (q (w 0x2bf2094c009024e 0x2eb437a41398b2e 0x4e456a812909fe 0xf4137840b09e2) (w 0x4ac02580550086 0x10e2cb8009024e 0xc202ac59716e5 0xf3c18e41298a2a)) (q (w 0x1540cf806f00d2 0x7dc09d80431db6 0x10e2cb8009024e 0x10c0a581010315) (w 0x165c004812703ee 0xc45228e6e8087 0x8d414d88da8203 0x172a09cc597009e)))) (q (q (q (w 0xf3409c8a9516fe 0x1224205810108da 0x2cc0d28c9b00ca 0x1bc1548eb5009e) (w 0x7dc1f982db05f6 0x2f2c0d641018b2e 0x14244f283cd00ae 0x3a4409c405783ee)) (q (w 0x15da09cc00908c6 0x3d24224413b8332 0x6942c88bad09e6 0x15c1e681390276) (w 0x177416d810b026a 0x424008830104d2 0x165c0fb813707e6 0x4e65e583dc80af))) (q (q (w 0x4ee038863d0349 0x102c224841911d1 0x16ec5e5807109e6 0x15c09c8031034a) (w 0x9a4180804f1936 0xfcc08080110bba 0x4dc02581f70256 0x10c0858109026a)) (q (w 0x15e2cb8009024e 0x1c613486d311d1 0x1c4138861911d1 0x1c602a8009049e) (w 0x15403884190c21 0x1c60fb85bb09e6 0x338c231829300c9 0x39e475587548203))))) (q (q (q (q (w 0x1abc7d4898112ce 0x1ad4515419d92f2 0x1194032849b0c5e 0x13cc0598d5d033a) (w 0x8040998ad50402 0x2b54038840b0202 0xf1c0fb80b30b76 0xf3c2cb83bf00aa)) (q (w 0x4d409b804b0256 0x24093810b0212 0x65c0cd83bf1822 0x269a038c04300ae) (w 0x26044b38e791b3a 0x3fc27c86af1f52 0x12dc1ee83bf0402 0x2cc59981328167))) (q (q (w 0x26bc2bb82010c76 0x278c2dd805d096e 0x1c418889b901a6 0xf1c02a819b032e) (w 0x10c09a8057077e 0x12c004812703ee 0x2b540ce82008087 0x1ad45cb813280af)) (q (w 0x2f2c56a820100ae 0xf413782610b76 0x1540c6818b0296 0x5a40fb83c70322) (w 0x3ea202bc59702ce 0x23a47468999127a 0x13c64d81391796 0xc04038c3f305b6)))) (q (q (q (w 0xe042ee83f304d2 0x165c36440b383ee 0x126c306867881ff 0x3ad42798071033a) (w 0x16ec0848011056a 0xf3c018899902f6 0xfcc0f986b50266 0x5ea038c59703ee)) (q (w 0x7dc09b838501fa 0x10c02b816702d2 0x1c400481270096 0x17c02980570166) (w 0x10c030816902ce 0x12c00481270256 0x4430385d28087 0xc3435a8133017a))) (q (q (w 0x7dc1f983cd03e6 0xc202bc59700aa 0x1bc05e81a9000e 0xe140c583dd079a) (w 0x7dc02a8057026e 0x172476c40558b2e 0x8ac47483dd1456 0x15c30a86d280af)) (q (w 0x8ac1c083cd066a 0x49c025804300aa 0x1c92021c0090256 0x4843e883850d5e) (w 0x484112404b8086 0x2eec2cb8b0e80ab 0x1be2cb840a80af 0x5f2038c5971295))))))) (q (q (q (q (q (q (w 0x165c11140b38b2e 0x4ae2cb87168203 0x42009c5970025 0x165c00640118b2e) (w 0x4e62cb8c06801b 0x2eb20bec5971425 0x165c408418d8b2e 0x65e2cb8c4c8323)) (q (w 0x1cc20cdc59718dd 0x165c66d419d8b2e 0x6c62cb8710835b 0x332a111c59713d1) (w 0x165c302424f8b2e 0x97e2cb8d6684ab 0x2dda138c5971791 0x165c5bf429b8b2e))) (q (q (w 0xbb62cb8a208597 0x202217dc59715e9 0x165c3f643018b2e 0x9162cb8244861b) (w 0x3992194c5970dc9 0x165c49443bf8b2e 0xfb62cb864a87d3 0x34f2170c59705c1)) (q (w 0x165c334440b8b2e 0x10862cb8a36883f 0x24aa224c5970905 0x165c375445b8b2e) (w 0x11d62cb8b4088bf 0x23f223fc59709a9 0x165c31644838b2e 0xcae2cb832a894b)))) (q (q (q (w 0x1762254c5970bfd 0x165c14544af8b2e 0x12d62cb86fc8517 0x2d1a1b2c59706c9) (w 0x165c29744d38b2e 0x13c62cb89be89ab 0x1d6228bc59710d9 0x165c3c345278b2e)) (q (w 0x15a62cb86788a5f 0x2ea2dac5970d1d 0x165c39d40bb8b2e 0x17662cb87bc8b7b) (w 0xbf22fbc59719ed 0x165c06742fd8b2e 0x30e2cb80c2819f 0x7722ffc5971919))) (q (q (w 0x165c0c541dd8b2e 0x18062cb86e08317 0x1f12182c5970609 0x29c44414597891e) (w 0x3662302c3fb07ee 0x21e44fc8881166e 0x1dcc5b74611940a 0x220230ac81d006a)) (q (w 0x184442c86150d5e 0x190415f8a0510f2 0x1884313860510fa 0xfdc621804e8c0b) (w 0x3182308c83f07f6 0x184230bcb27002a 0x20fa308c3cd079e 0x21da313c3d30066))))) (q (q (q (q (w 0x18140c981cf03ba 0x8b43d882db011e 0x20fc440887307aa 0xcc35a86af0d76) (w 0x21c4313804f10b2 0x185c43941dd8c22 0x7760ee86058d76 0x18460c681650345)) (q (w 0x21ca316c5811585 0x2f34440462f8d76 0x189c35a86af0b92 0x8f20eec1dd10f6) (w 0x21e2313c3f707ea 0x1a7403746338d72 0x7760ee86328c7b 0x21f41fd83f714e1))) (q (q (w 0x5c21fdc88303ba 0x86c12f8425048e 0x1bc64c828f050a 0x2ac450b8a031652) (w 0x1abc35d888110e6 0x1ad4319887b0b92 0xf443d8424787f6 0x220a1fdc8050c4e)) (q (w 0xbac123883f1fa2 0x189e0ee887d100a 0x37ac03782731931 0x285c2e488831406) (w 0x2164175862710f6 0x1ad4357888107f6 0x20140ee887d0266 0xfee3178247107e)))) (q (q (q (w 0x21c412386050265 0x241c438424787f6 0x21f41fb83f50c2e 0x21cc35c887903ba) (w 0xf4c1ba41dd8d76 0x1df42db43fb8b92 0xfdc1fa80310c0b 0x1aec439861710e2)) (q (w 0x21dc35c88790d6a 0x10642b443f583ba 0xfd44fd88ff07a6 0x220443981dd10ee) (w 0x1ad435786bb10f2 0x16da0eec2470d72 0x77441142478062 0x2cc34e897683bb))) (q (q (w 0x326432884711362 0xe740ce8455130a 0x1a243488b09069e 0x2c004891d04c6) (w 0xd3e0b885c91902 0x2b245c284e90321 0x24742e484010f4e 0x39e45a18e1c87eb)) (q (w 0xf540fe8d0f1d0a 0xaa41f78b530632 0x137c2dd82870ce6 0x121403781911932) (w 0xfd428886170062 0x2474131834f09f2 0x924004800b0b92 0x2c94037419182e2)))))) (q (q (q (q (q (w 0x1be43068bc50d3a 0x247413185c90322 0xc4544419182e2 0x2c1464c861700de) (w 0x24740b883d305a6 0x9260c885c918be 0x13a44bb85071739 0x86423884b30166)) (q (w 0xfd4288428784c6 0x3264143800f1612 0xf4c16982d71332 0x172462f891d02e2) (w 0x4aa0c8c2490322 0x3c2888b0915f2 0x105421f841908e2 0x172464c899900de))) (q (q (w 0x1a7456342498322 0x11ac56b42878492 0x328c30f802f0432 0xbe2e4865d0452) (w 0x1cbc2388009084d 0x26142838501005e 0x10040c88c991332 0xa1c2e48249071e)) (q (w 0x343c11e8966805f 0x2f0458489ff07aa 0x329439785df0c16 0x6444cc844b081a) (w 0x1a2412487a7071e 0xb5e143802f0b92 0x8a430f81551611 0x32644c282d70cba)))) (q (q (q (w 0xa1c2e482490802 0x129c564402f805e 0x2664017800f08e2 0x172412481911932) (w 0x55605988e4805f 0x1054124c45d00dd 0xa1c3e585b6850f 0x290c0c885c902aa)) (q (w 0x2c8425385b682ab 0x290c0aa8405071e 0x2b220aac1910b92 0xe7458242878b92) (w 0x2a8439782870e66 0x100420287a7071e 0xbc0aa86310b92 0x17241158bb4850f))) (q (q (w 0x2b9403742d7866a 0x2ed218cc28702aa 0x2a84127825d0592 0x17241ff8b8f087e) (w 0xbc0aa86310322 0x16da017c319050e 0xc043394155835a 0x119c7d38dc68323)) (q (w 0x1184037425d965a 0xb2627f806e850f 0x5e62bb8bbf02f1 0x41203dc20b00f5) (w 0x137461b41058a06 0x1d040e287ae8417 0x28aa0e5c1cb0ece 0x3fc3ab43198b92))))) (q (q (q (q (w 0x3c1c0e481c5119a 0x2d7c03741c58f92 0x14345ec812a869f 0xb5a095c5c9001e) (w 0x39f216bc3350e1e 0xa3416b8a2b0456 0x14041a783ff1932 0x4ac2ea85c91612)) (q (w 0x2f8c1a742d79732 0x122c76882d6869f 0xd3c2e4864f0baa 0x18c5218b990256) (w 0x32645cc812b0436 0x2c0a031c5c9069e 0x17241a78465173e 0x8a458c406380c6))) (q (q (w 0x2e5c19882d30496 0x143459486490d22 0x32645cc80630436 0x1d4a031c5c9069e) (w 0x14dc2d8424b8896 0xb5e27a832685a7 0x123c036434f94ee 0x398a1cec0310b3a)) (q (w 0x10940b843ef87d2 0x286a1facb990056 0x146c2b043f797a2 0x12042c086ef153a) (w 0x1044463870d0392 0x2e9425b842f0b6e 0xf4c0278be1047a 0x224c018845111ee)))) (q (q (q (w 0x4943bd87c307ee 0x14cc46a80250242 0x5c00485e11172 0x7741fa88ed084a) (w 0x9ac0a243f79732 0x109e08181f917a6 0x5d60ba81770e11 0x3bc35d8a4f114d)) (q (w 0x10be41a86b5106a 0x28bc2e4864d08e5 0x2fea21fc37513ca 0x20d435d88a70c9a) (w 0x250428786910b92 0x10bc007800b17fe 0x2e0c4534471855a 0x10fc45344858d76))) (q (q (w 0x2ffc28788350d76 0x10bc00782ad08e2 0x73c1ea87c2885f 0x11c608d8540887f) (w 0x18a245c6b51705 0x1ad424244a78246 0x2ec2dd4485906a 0x1aec45385bf0bfe)) (q (w 0x13a608d884a89bf 0x214226fc4df1069 0xdac06544f59702 0x1d440ff88690ef6) (w 0x137c0fc883503fa 0x23da065c4850f86 0x21a441a80cb09ea 0x137c0fc81ff0ef6)))))))) (q (q (q (q (q (q (q (w 0x17fa065c4850f86 0x1ad406541ff83f2 0x11142df40cb906a 0x109e5e98427008a) (w 0x185c476885d1125 0x1aec15688a7005e 0x32c3ce88b9106a 0x2ffc21784850f86)) (q (w 0x20d435d88a68197 0xfe423d856489bf 0x155c2c085630b5e 0x1dec47b81c90aa6) (w 0x235406f85410236 0x231c24287c31172 0x137c28685330196 0x7241c543f9885e))) (q (q (w 0x11ec238877a88f7 0x22e426f850d07f2 0x231c24287c3085e 0x143407d43f98196) (w 0x137e0ee870a88f7 0xd1a27ac1dd0ddd 0x774576434783ba 0x8ee0ee823a8a07)) (q (w 0x322152c1dd0549 0x7741c840c983ba 0x143e0ee854a8723 0x30e2151c1dd0545) (w 0x290c47641dd83ba 0x172a288c44b08a2 0x8a414280c10bd2 0xa542e482ac8a6f)))) (q (q (q (w 0xe9c1e983a50a6e 0x23dc34985810db2 0x3364348868d001e 0x210c29e83cd0c3a) (w 0x269c476429595a2 0x49a29bc58100c6 0x143427c853707aa 0xfdc77188f7055a)) (q (w 0x14de2ae8ee3055a 0x224c2a5c6170559 0xaea29bcee30a6e 0x1f0c29e840d047a) (w 0x112c234889307aa 0x2bdc0ba87090af2 0x18120bac42f0a12 0x23b4449803108a2))) (q (q (w 0x22e415680630c2e 0x154e2a2840d02ea 0x21a22abc1f91a85 0x23da21fc8c7087e) (w 0x23b422888c715e2 0x152c449842900c6 0x154c2a2854109f2 0xab22a9c1751172)) (q (w 0x154e2a285530832 0x5d42a983f70559 0xdac0f48dba8aa7 0x32c41a877b024e) (w 0x47c2ab40cb8376 0xc401785bb0196 0x190428885608197 0x12ec1c883470a36))))) (q (q (q (q (w 0x235409684810b5e 0xfe2240c5810a66 0x1f0c09382951c2e 0x1af447b84810a6e) (w 0x231c21f838b1126 0x3a7c15683f70196 0x154c2a583d3009e 0x5d445c83cd10d2)) (q (w 0xf4c14b40cb87aa 0xa560d58b0a82eb 0x10a14bc1ab0bad 0xa541ae4043801e) (w 0xd762d38522852b 0x16ea094c1291981 0x724301438b8bee 0xa2e26c828a87ef))) (q (q (w 0x14d21fcc4690335 0x2a0400f4481882a 0x148e45d883c8a23 0x14d60dd886b16f9) (w 0x35e053846901ad 0x93432e866b05b1 0x28e419a822b045e 0x123c2e585a50c76)) (q (w 0x35c5bd837505da 0x3c004805f02d2 0x286c1e984b11212 0x11a40cd80a708d2) (w 0x141454840d7814e 0x152e12886b30a6f 0x25ac4b78f671069 0x20822a9c2510d76)))) (q (q (q (w 0x154a2abc8351ed2 0x12c45c5854b07d2 0x2405380d70dbe 0x5a40b9853508d2) (w 0x15c229ac3cf02ee 0x88c29b817d14f6 0x1b7c2588b8b0a6a 0x11a400480a701ae)) (q (w 0x3d3454381448a6b 0x267c41545298a52 0x24e229bc7891076 0x66c06b82510a6a) (w 0x1cf2053c469014e 0x35e41a882b0676 0x66e12886bb0051 0x120219dc1bb1a55))) (q (q (w 0x120605382ed0362 0x11a40cd86b513c9 0x12046ec45358052 0x289c1fc80a50de6) (w 0x11a437982ed0362 0x279430b8e6e8903 0x4742bc454b88d2 0x2b9c06b411d88d2)) (q (w 0x125441585ad12e2 0x12ac20a86bb00de 0x254053811d073e 0x944240853507f2) (w 0x15ec2a5800f0a26 0x11a42bc85770a4a 0x17340998006823b 0x5dc02c82e11a52)))))) (q (q (q (q (q (w 0xdd46ec42e1823a 0xfe62e5839f9cde 0xb8608e817705c2 0x13c35d8ecb103d) (w 0x5dc0b4814d014e 0x266402c8a1b04a2 0xb8408e805f08d2 0xb8450d82510d66)) (q (w 0x29e234811d00b2 0x87c0538dc51dc1 0x15d208ecbbf014e 0x107c71942e18a12) (w 0x34c188830b0ffa 0x1d5c437803700ea 0x233405a81cd039e 0x1bc38087c90376))) (q (q (w 0x2f8c0dd895d126a 0x71642581c50f02 0x7144258fb312b9 0x11a60dd8700838b) (w 0x3120e2c4f70389 0xf5c2a387c909f2 0x14245ad83f1084a 0x22641f884250a8e)) (q (w 0x14245a64481902e 0x90c44c853d09f2 0x3a142fa860d0ad2 0xb401587c907e2) (w 0x962408125004a 0x9601283f507e1 0x133c3278d350521 0xb62f186668057)))) (q (q (q (w 0x90e3038305069d 0x71c46382550ef5 0x1f0c52f8cf5039e 0x32454e41c790d2) (w 0xa4601e814284ab 0x1eb2182c5c91611 0x21ba1a7c83d039e 0x52a240c7c9039e)) (q (w 0x1a8c19544ab870e 0x1152289ca9f1192 0x12f43f545359a76 0xd0421c825a8a97) (w 0x10e61f183e51722 0x20ea2a9c3151c71 0x1a4c1328035155a 0x37ec54f8d990182))) (q (q (w 0x56c41e4579906a 0x193c037459d90be 0x48401b83528baf 0x177e5f7823286a7) (w 0x1f1a2f1ce710f59 0xa4357877f0392 0x16a435045f587a2 0xfa22fbc0d9003a)) (q (w 0xc2c35a85f70b8a 0xa41c18d0d00e6 0x17de0dd8115079a 0x32cc34e861900dd) (w 0x18165ca86cf0da6 0xcc6198869f0d19 0x30641308c7b0099 0xcc4659831101ba))))) (q (q (q (q (w 0x1d436e86a10a1a 0x3ad435a860509a2 0x7541e685210bee 0x169c01481bb022a) (w 0x9861e885f50392 0xb6c65984590ba5 0x1f4c5ea86b50f86 0x9840148d0907e6)) (q (w 0x34340dd85a703aa 0x11661e885f50392 0x1b34268c6930dad 0x4cc0198b630c1e) (w 0xfcc1d387c91d12 0xa468684590622 0x169c08a83cd0a42 0x7240dd85f507a2))) (q (q (w 0x2e2457b8edc8393 0x16d40c685cb1692 0x17145a2803106ea 0x1cc18586b508b3) (w 0xf3c0e4822f078e 0xf4408a81d5079a 0xa40dd85f504c2 0xe0c1f941c98b4e)) (q (w 0x1c8c5ca42618622 0x1d9416087808707 0x358c13083cd074e 0x4543b781bb0706) (w 0x72400d87230eb6 0x21d475042618b4e 0x171422c8b4507d2 0xf341e380730616)))) (q (q (q (w 0x1c8c130822f0f2e 0x45400d83db0376 0x7243ad81d50b4e 0xf440e480291756) (w 0x72635a80308037 0x7563ab81d10f45 0x9863d081d10ea9 0xb061f98eb51e15)) (q (w 0x2d1400e82f911a5 0x1ad422c85c507d2 0xdf41f388c100e6 0x6ec1e689810582) (w 0xa400d83d1079e 0x26046ae8950803b 0x7607f801d0036 0x1ad417ccb951301))) (q (q (w 0x3fc18583111182 0x6e014801b003a 0x2ea00ec5c91769 0x16ec2df8c8f0d6a) (w 0x6c14a81bb0052 0x1ad40de401b87a2 0x45410a80c30052 0x4542dd83d10036)) (q (w 0x6e0dd83d10036 0x253419a822b1a0d 0x4842968a39079a 0x2ec14d80b30236) (w 0x6c39185bf0b76 0x1ad429740bb8376 0xa40dd801b0176 0x48402181308177))))))) (q (q (q (q (q (q (w 0xe045e18149022b 0x6f60dd801b007a 0x107c03a89490fcd 0x292c06980db0316) (w 0x5ec085813d026e 0x1cc3fe421587e6 0xa561f981a506f6 0xa6e1e283c70ff9)) (q (w 0x2cc402c811b0389 0x1cc07482148623 0xa541bd87fd0622 0x6c0de829b07e6) (w 0x16410a42958376 0x1cc0d2830301d2 0xfcc1bd8ea300b3 0xf1c02c43039d6e))) (q (q (w 0x1604160837b1182 0x6c05d82950606 0x1662bd81bd0376 0x368414acfb30449) (w 0xb060b4816507e6 0x34ec181c6b506e9 0xdec1bec0290623 0x31fc11243838036)) (q (w 0x5940b482c10706 0x6ec1f98059037a 0xf3c05b42c18036 0x151421e841301b6) (w 0x4f409b841f00de 0x1d403980690216 0xfcc16081a51daa 0x2de2bd81bb0036)))) (q (q (q (w 0x4de1e283c70621 0x6f40148059016e 0x6f409b802880b3 0x2dc6d083f2816f) (w 0x292a09bc01b0376 0xa561128037052a 0x63409e894901b9 0x10c0b481a5033e)) (q (w 0x6c09b8073052a 0x4de0dd80b707e6 0x46c0818cf10c21 0x6ec00d80b7026e) (w 0x1cc51a8f24816f 0x4de08d81030026 0x1d46cb8b3117c9 0x1494094806f07d2))) (q (q (w 0x5ec2a085451316 0x4a41f480dc852b 0x226c69d42c18332 0xb0410a8a2b1662) (w 0x42c09e85410a2a 0x4dc4a68385052a 0x4dc02583f306f6 0x6c05d83f306f6)) (q (w 0x12e05b81bd0376 0x24fc0ad856d14a1 0x12bc75b8c110536 0xe9c1e283c71a12) (w 0xa402c80b70096 0x2a9a025c3cd037a 0x46c0a240598242 0x10c0a240b78212))))) (q (q (q (q (w 0x42402c80b7044e 0xc0c014405986f6 0x16047748690816f 0x1c8c0ce8d3b0ffa) (w 0x32cc460837d1d46 0x2ec1e68059127e 0xc2c0de81bb0036 0x70c460404b8096)) (q (w 0x150202cce511966 0x260209bcfa51e9a 0xc2c1f983850386 0x2ec02585dd00b2) (w 0x387209ec01b0376 0x6ec18583f3070a 0x2ec00d85dd00b2 0xe140f5813d0096))) (q (q (w 0x177402c830b07e6 0x2ec00d80290376 0x17e454940598096 0x2f2c3e18b630c2e) (w 0x7ac74481330066 0xa41de80b50bc6 0x2ec3dc80590036 0xf341e5413d8096)) (q (w 0x4f602c804b027a 0xf2a0decc091189 0x6f210ac0590096 0xa5605a8795136a) (w 0xae414a898512a1 0xf3c02782150556 0x12c3ca8847029e 0x1c8c09e80590176)))) (q (q (q (w 0xa44c28132842b 0x38741c28b38852b 0x2d414a81bd0c86 0x2ec00d82ab0572) (w 0xf2c0e1879d074e 0x4f402c804b042a 0x291a09ec3cd0e46 0x1404582853d0bd2)) (q (w 0x19c45b286730602 0x1c8c02c82b911f6 0xf2c09e83cd062e 0x1660258059079a) (w 0xdec0e186cf1c39 0x4f6025801b00b2 0x4f44f887230d3d 0xbe209ec0590096))) (q (q (w 0x53c05a83b5136e 0xa409e8795108e 0x4f605d804b00b2 0xed42c58d5503d5) (w 0x1ee400d837b0052 0x1e0c3d680b50176 0x2ec0258059027a 0x185c444404b879a)) (q (w 0xa4019884680b3 0x8bc115831d079a 0x6ec1bd83c507e6 0x6c05d804b185e) (w 0x734019873e816b 0x4f401987ac827b 0xc741e680b50052 0xf141f9822f0456)))))) (q (q (q (q (q (w 0xdec05d804b185e 0x2d61e781bb0036 0x48420f80390019 0x46c021823e8073) (w 0x2ec0258c2f0036 0x6f61e68e26827b 0xe040a0826707e5 0x2f4c68c8a068283)) (q (w 0x4f411f80f70282 0x68c0d48053037a 0x12c617801b0376 0xe040a241418176) (w 0xe409e84af0387 0x12c6178141078e 0x6ec00d80b50176 0x8fc0c58144839b))) (q (q (w 0xf1c01c813d039a 0x2ec0258c2f0282 0x5060dd801b016a 0x30bc0b48165047d) (w 0x4f41f381448317 0x6c0dd83c70072 0x2d405d804b185e 0x8c4de806e839b)) (q (w 0xe403b81430076 0x68c0d4818b0242 0x6c0dd8141039a 0x2d405d804b185e) (w 0x1de0908cc28077 0x50c0a0c4410a89 0x6ec0c68077027a 0x2ec0258c2f0036)))) (q (q (q (w 0x70c022403b8076 0x12c00d81bb0282 0x4f40dd8143027a 0x6f40cf40458036) (w 0xe41e3803b0566 0x12c61781bb016a 0xee00d80450176 0x1da209ec121102d)) (q (w 0xec1f983850d5e 0x6ec0228039078e 0x12c617801b0052 0x8fa01cc0b50176) (w 0xa201dc00d0022 0x106403740458d5e 0xe1408a8b4e8283 0x8c67941159796))) (q (q (w 0x1520c5c1490a8a 0x45401d818b0086 0x2d40dd83851796 0x30bc00d80390206) (w 0x9c200dc0bb0096 0x1143b4403988c6 0xf4405d804b0036 0x87c10e8a2a8037)) (q (w 0x1d5c0f188cc8077 0x78c461404390de 0x4ca025c8650e9a 0x34a02ac02907aa) (w 0x15205ac0db0926 0xbec2dd4055975e 0x1d040e8878c8177 0x106c4e141159ed6))))) (q (q (q (q (w 0x1d4039806f001a 0x62e0dd8b00801b 0x6ec0c585bf0cb5 0x28020c5c0550036) (w 0x6ec0c581bd8b7e 0x6f20c5c0550036 0x6f602a801b0376 0x16e417d819900ed)) (q (w 0x50c085800c80ef 0x196c01b83530292 0x62c0de812100ee 0x3602a801b0376) (w 0x6ec00685bf16f9 0x230a006c0550036 0xd3c42340779e52 0x96407f81ca8317))) (q (q (w 0x19fa0deca010333 0x6c0dd865b0176 0x2ee006844500aa 0xdc50080ff04b1) (w 0xde02a801b0176 0x2ee02a801b0331 0x164417d81290a7d 0x2c08580b30b76)) (q (w 0x2ec0908143001a 0x48409b80370376 0xdc00581bb0176 0x286431d8fe88177) (w 0x17b425b8009038a 0x9941df82db0922 0x1bc05a83530292 0xc040e38fb3126a)))) (q (q (q (w 0xdc09081430216 0x196c0068b7d1402 0x15405d81bb0036 0x3fa42ad81a4801b) (w 0x6ec0348ce302d2 0x15ca01bc65b16fa 0x16aa02ac50b02ca 0x2df4006805519c2)) (q (w 0x1c8c5b040558036 0x342d580a702d2 0x2ee02a801b16fa 0x46c081898b0319) (w 0x2df450080550176 0x233202ac01b0cb6 0x4240df40bb8902 0x4860348369034a))) (q (q (w 0x354069843d082e 0x118c718806f007e 0x28040dd806900ba 0x4de00d865b16fa) (w 0x50e0c6803f17a5 0x50c0d1834b056d 0x16ac081850b01f6 0x280400681bb026e)) (q (w 0x3ee00d865b16fa 0x3ec0b481650b55 0x3400d8b7d00aa 0x19fa07dc33b00ab) (w 0x3ec00d825909e2 0x48c514405580aa 0x7545f7826081f7 0x6c42de81ad085a))))))))) (q (q (q (q (q (q (q (q (w 0x16fc2bd858d096a 0x296401081bb0b76 0x296429c8541023e 0x22541ba41378036) (w 0x5bc10f871d0052 0x5340b981611806 0x3ec006801b026e 0x1c7444a8028826f)) (q (w 0x5cc0b08c0302de 0x3ec006801b029a 0x1d2a0a1c1370a12 0x75c0e98d6309e2) (w 0x1c7411382250262 0x65a0b2c0fb001a 0x1742a285bf087a 0x16fa0b7c11f0372))) (q (q (w 0x5bc7b58197835a 0x1d020b2c1bb02ca 0x5bc01081d1032e 0x6c0b2878d0fb2) (w 0x34ac0dd80fb001a 0x6ec09b84ff0286 0x3410f80b6826f 0x172a05bc05501f6)) (q (w 0x2e242c985950596 0xa435a82e106ea 0xfac3f240b7816e 0x76408f81b90122) (w 0x3400d80b706b6 0x15409b81bb01f6 0x5841f589d8816f 0x3ec09b80b702e6)))) (q (q (q (w 0x156006801b00aa 0x3405bc48b0fc9 0x4dc24583ea826f 0x4de00d800d0052) (w 0x36a20a1c3e90961 0x1bc24d8daf0066 0x1e8a0b2c0d5007e 0x76c0ca879b1a8e)) (q (w 0x124431d85391f6a 0x5944a4830100de 0x2f7435a8be3073a 0xa41eb80c700aa) (w 0x6e402f805300c2 0x47c0ec81370122 0x5be0dd801b06b6 0x1bc248863b067d))) (q (q (w 0x26dc1ce81651292 0xa41eb80550286 0x17c0298061029a 0x76409b80910372) (w 0xeb40dd835b023e 0x31c0b788610f2a 0x26dc5f140538036 0x21843ca83ad00a6)) (q (w 0x6e4014814d02de 0x76408f81370122 0x6c0dd835b018e 0x1ad42e2810680a7) (w 0xaa403540618052 0x1a408f80650526 0x1ae0af81df0122 0x47c62e835d1001))))) (q (q (q (q (w 0x318409940c78036 0x1b430041378052 0x15409b80c707d2 0x364133804680db) (w 0x57c1cd413781aa 0x234c24781368287 0x24403481430b36 0x340dd811f018e)) (q (w 0x59615c83c8818f 0x151c206824b0936 0x6940d0835701da 0x1f6442d81b50392) (w 0x6ec631835d026e 0x77c014800d0036 0x154030806d018e 0x3b6029807507fe))) (q (q (w 0x126a09bc15d1261 0x326423b872d1726 0x87c10d87d50fb6 0x340dd81370fc6) (w 0x1d40ef806d00aa 0x3b40e483d7009e 0x18403680c70052 0x2bba036c05300aa)) (q (w 0x3b60dd87d5026e 0x13c1758fd112b9 0x1c2431c8d6507ae 0x86c11382250262) (w 0x3400d87d9043e 0x21ba0b7c1df0052 0x318c1ae85db1a8e 0x12141eb83a7170e)))) (q (q (q (w 0x3b40b780e9026e 0x123c24383010922 0x6c0dd807500da 0x18406381df001a) (w 0x1432036c05300aa 0x3a601485410d6a 0x2d9c03784190265 0x3a43f187d906ba)) (q (w 0xa402a800d0036 0x15403080c703be 0x2da036c06d00a6 0x1b4014800d03be) (w 0x1b7430040b780a6 0xd0c0db81430392 0x18403680b7023e 0x14c02a81bb0052))) (q (q (w 0x1b60af8f6e80c3 0x6c50286170095 0x1fc01380b7809e 0xba43f2815d0372) (w 0x13c00688610e92 0x2fd408f806d07ae 0x3002063c1bb0036 0x3474111867519e6)) (q (w 0x171c03f80b705b6 0xa4450815d0372 0xf5c027806d018e 0x2fd408f800d0376) (w 0x57405840b78036 0x34207800d0376 0x2c600d8bf5023e 0x2dc063c7230061)))))) (q (q (q (q (q (w 0x6941ab8164816f 0x47c0dc80510342 0x15405b801b17ea 0x6ec03080b102be) (w 0xd409940e980a6 0xd5c01481bf020e 0x126c27981a1034a 0x6e4028805d01d2)) (q (w 0x2fd408f81bb02be 0x14c05b80b10036 0x3472074c06100aa 0x12c50282db0cea) (w 0x2d9c4a48c7d0832 0x68408580e900de 0x6e4014807f00a2 0x2c41eb815f009e))) (q (q (w 0x6c5fa811f0376 0x1540298061016e 0x104c294806e80a3 0x340dd8b670a82) (w 0x19cc68e40b1823e 0x22b425840e985b6 0x124c4b1804b01d2 0x103c09b848d0932)) (q (w 0x1b402780290162 0x47c05b805107ae 0x6ec029806117ea 0x12e02a800d0036) (w 0x1a6417d405188d2 0x14e2ff85bb0062 0x2d2c4a4852500dd 0x4540104061823e)))) (q (q (q (w 0x16ec00d805300c2 0x6ec02885bf0376 0x16ea028c04b00aa 0xa402a81bb0392) (w 0x1444ce84db0096 0x7043d6404b8096 0x14e408c40518f16 0x64c44780510052)) (q (w 0x14602580550036 0x144030c1bb08e9 0x1540dd805280a3 0x6c02580510cfe) (w 0x124c498851480a3 0x3fa2036c405091e 0x194428940b19676 0x2de248806f09da))) (q (q (w 0x5f4074c10b06d1 0x4d456e40ed8602 0x34941b4812100b6 0x173c07684ed091e) (w 0x1a450081bb11ca 0x16ac182865b16fa 0x8cc05b811b0a76 0x342148055008a)) (q (w 0x14400d8a01087a 0x3dc28a40b78096 0x29ec276840500da 0x8cc05b854100c6) (w 0x2df450081bb008a 0x15421e800d0852 0x2c402580510036 0x3c9c02a8785096e))))) (q (q (q (q (w 0x1034025801b00a2 0x1b6280853c808b 0xcc01440b78d6a 0x3446c98d3281db) (w 0x26147f4411585fa 0x159c16c8451049a 0x684248814d00be 0xf401f813509da)) (q (w 0x6ec049811501a6 0x2df40348f271402 0x269c6ad40938cb6 0xd7c56c41159582) (w 0x13a08cc2eb128a 0x73c46381190126 0x4cc11980bb022a 0x1e144fe81290d5e))) (q (q (w 0x3b40148f2700aa 0x15140c5800d0b56 0x12c028853d09f2 0xa405b80450036) (w 0x46c2a24093808a 0x14450080450126 0x2c2022c01b0096 0x121c24887231486)) (q (w 0x103421e842900de 0x1547938785096e 0x6c006804b00a2 0x62c31680ba8127) (w 0x1143d788610f0a 0x15400d804b00a2 0x24e049853d09f2 0x12c00d86b100ed)))) (q (q (q (w 0xe9c00d85228163 0x1542ce81bb02f6 0x6c0258b7d0f5e 0x5f43548232816f) (w 0x171c025801b016e 0x2df4500810b0162 0x2c7a058c04b0036 0x171c0bd80bb1462)) (q (w 0x13b405880310a02 0x24c20084050216 0x2df43c2804510c2 0x6c0dd80511402) (w 0x9a022c04b00aa 0x1a7434640278d72 0x1da049c50100a3 0x6c5008617004e))) (q (q (w 0x19fa013c0450096 0x9c26d81cb03fe 0x9e025801b008a 0x2672022c0871429) (w 0x5d40274087804e 0x1dc35582328163 0x2de00d804b010e 0x13a076c6e309bd)) (q (w 0xb6c17e807f140a 0x42409a80dd01aa 0x316c0e3411580d2 0x4471480bb0fae) (w 0x16647f4803d007e 0x28040dd80951cc6 0x2562bd865b16fa 0x234404a84e90b55))))))) (q (q (q (q (q (q (w 0x16fc500800d0062 0x381204ac01b0376 0x1c8c04a41198d46 0x1bc07b8e2c812b) (w 0x46c08185c70a82 0x42c740806e81ef 0x440d4841d056a 0xf401f81bf0242)) (q (w 0x16cc034859901b2 0x2df450081bb0b56 0x2cc406c41298cb6 0x1a40bd8369037e) (w 0x6ec08a8028826f 0x354598812082bb 0x1514214844101ba 0x4a4034813702ba))) (q (q (w 0x1c8c46884e90b56 0x2df402a800d012a 0x16fc50080770cb6 0x6c02581bb004e) (w 0x185c0634095816e 0x3dc05bc09500aa 0x40c08d81bb1316 0x31c213865a818f)) (q (w 0x12c006801b0376 0x6c08d812f0236 0x29b403640c78096 0x18ac184804e80db) (w 0x1bc24d86411dce 0xd641a8814500da 0xac47f4801108a2 0x3644cc803d007e)))) (q (q (q (w 0x5ec598805f01aa 0x9c0dd81a10886 0x3c9c02a87850316 0x16ac03480950c2e) (w 0x196c5be800d018e 0x2dc00d804b010e 0x24f47f4405f8e46 0x17402d804f1332)) (q (w 0x35416d82fd00fe 0x9c0dd813501ba 0x16ac03480950316 0x1c8c32d800d018e) (w 0x21c5be805f0212 0x522036c04b0036 0x3de01e80dd04ca 0x6fc15c885301b1))) (q (q (w 0x106403780f70022 0x9c0dd806d0a8a 0x31c2d58069012a 0x42405b865b001a) (w 0x21c5be805f0216 0x38ba036c04b0036 0xfc008806f056a 0x2cc406a80d9007a)) (q (w 0x424085806d16e2 0x16ac03480b700be 0x6ec0438b7d0cb6 0x12c02a800d0036) (w 0x12c0de80c7004e 0x17471f40278036 0x6342d5803f1692 0x142417089e508e2))))) (q (q (q (q (w 0x280400681bb02d6 0x9c00d865b16fa 0x1a401881a4807f 0x9c0dd816707de) (w 0x58c081847a8097 0x9c00685ab1282 0x15600d8b7d1402 0xc640e385fb00ed)) (q (w 0x135418082db0466 0x35406780d3096e 0x3da02fc65b0376 0x197403b8301022a) (w 0x17c02e863b1332 0x2b3401480690376 0x4401e83ef0062 0xfc02583c30782))) (q (q (w 0x2df41e9865b1402 0x9c02a828f0036 0x1dc65880dc80bf 0x1944cc849100fe) (w 0x13c02f84650c76 0xa3c03481bb07a6 0x4401e81670052 0x15402583c30782)) (q (w 0x28040138b7d007e 0x12c1cc801b0cb6 0x2df402a865b007e 0x31a2025c0270036) (w 0xc41e1846b1e72 0x12c0858acd033e 0xfc50081bb051e 0x154034802702ce)))) (q (q (q (w 0x12e00d865b16fa 0x281422d841900ed 0x126c16d826900de 0x13c01481bb01ba) (w 0x2b34085807f12b2 0xf0c1e08011007a 0x1942d9803116e2 0x59c01f800f001a)) (q (w 0x9c5be805500d2 0x202c00d865b1402 0x12c7f487850cb2 0x2dc41e18f2700fe) (w 0x3403285b30062 0x1a40b3803f001e 0x2df4013865b00aa 0xc5406e405f8036))) (q (q (w 0x4401e805f0602 0x2b341e183c10216 0x1942d9803116e2 0xfc500800d0376) (w 0x1a40138167001e 0x6c32d8b7d00aa 0x4241e0819e80bf 0x2b044e980ba80db)) (q (w 0xb0c5b8808f074e 0x42c1f48f270062 0xc54132843f0296 0xf44dc80d505b6) (w 0xa2402d804f0022 0x3fa401f82730506 0x196c034806d0096 0x28045be805502ce)))))) (q (q (q (q (q (w 0x21e0dd80270036 0x11bc1328e4f07d1 0x25601e80d501a6 0x42c088841300dd) (w 0x6940cf813b0062 0x17404a80110786 0x12c036808700be 0xfc02a816700d2)) (q (w 0x2df450080270376 0xe9201fc01b0cb6 0x59c141804b866e 0x1cc1e189cd0b56) (w 0x9c00681bb045e 0x6c32d8b7d1402 0x1b40254055807e 0x245a025c1bb004e))) (q (q (w 0x27cc552405d862a 0x17e34a8d5f1fd2 0xfc02f8a5b0465 0x280401e805d087e) (w 0x2df432d80550022 0x1a94013801b0376 0x6c01f80bb080a 0x1a940858acc80bb)) (q (w 0x17e5be8a010ab2 0x2b34255857b0bbd 0x196c500803d0376 0x3dc08a807680e7) (w 0x1bc014843d0832 0x17405d80730216 0x154008804b074e 0x1b432d803f001e)))) (q (q (q (w 0x9c5008b7d02ce 0x23a203bc01b0376 0xfc35e8037148a 0xde013801b087e) (w 0x8cc1c386190da1 0x1bc03b8041006e 0x17c039810b131a 0x12c1d380bb00ba)) (q (w 0x44007803f0cb6 0x28045be816700da 0x1540dd80270036 0x10fc50c80ba806f) (w 0x35416d8315096e 0xa3c02d89b91fd2 0x1b4008803d006e 0x280401381bb02ce))) (q (q (w 0x15400d865b16fa 0x1b41488012806f 0x16ac0b1811b0206 0x9c00681bb006e) (w 0x6c32d8b7d1402 0xcb4082403780aa 0x262c01e806f0026 0x2f4c0b1811b0206)) (q (w 0xdc03480750b56 0x28045be865b00aa 0x9c006801b0376 0x64a009c061001b) (w 0x4e00d80130e46 0x19fc2df8d2b00a5 0x6c0dd800d0026 0x2572006c02707aa))))) (q (q (q (q (w 0xcc38482eb157a 0x13c3ea87d1001a 0xf541e887d907ae 0x35413482d08027) (w 0x160403a80b51492 0x8c20d883b0ad2 0x4941e888210a8a 0x39bc474809703ce)) (q (w 0xf5402689511f9a 0x79c09281b902c2 0x6e0098baf012e 0x151c27c820d0ac5) (w 0x21140928217084a 0x4940dc814d02c2 0x6c423809703ce 0x20ea009c3d50026))) (q (q (w 0x9e175801b957a 0x143435a8821103e 0xf441ea800d0a82 0x4c09183d7009e) (w 0x39bc53d83dc806f 0xdc24285410a1a 0x2712009c0130246 0x8a41ee8671060a)) (q (w 0x29cc53a8d2f01a2 0x14f426e889d09c6 0xf740718402806f 0xc3c00880c1021a) (w 0xdc06983150cda 0xaf4180815f001e 0x24403481df023e 0x1aa008c1e70012)))) (q (q (q (w 0xc142b48a750bda 0x3c5ff82ad1d3e 0x47c15e853d087a 0x79c048806903be) (w 0xc6c0df8eb2806f 0x1a40af800f03ce 0xaba007c1df023e 0x34c53a8981020e)) (q (w 0x14f40088037001e 0x79c00682bd096e 0xf5c02783d107aa 0x77c08f80690122) (w 0x12f449240118026 0x3a7c4bf883912ce 0x30201bc981020e 0xf669786d304d6))) (q (q (w 0xdc01e800f01a5 0xf441ea81e7001a 0x24400483d7009e 0x4400a811f00d2) (w 0x302007c01303be 0x34c06a83150cda 0x3f40a14037807a 0x41c1ee80070a02)) (q (w 0x4400a800f006e 0x24400483d103ce 0x4c0ef811f00d2 0x3e00689648013) (w 0x2aac45b85090fd5 0x3c1e7804f011e 0x23c444888ed097a 0x3ea41c286171b32)))))))) (q (q (q (q (q (w 0x20cc35a854312ca 0x213a008c3d10f82 0x23c3f54013879a 0xde2bd859e802b) (w 0xf64b286170a85 0x12dc3b98e7714ed 0x16c4471874f11da 0x340c35b8c051722)) (q (w 0x1de400785a7114a 0xf3c01e88910022 0xfe20082ca8023 0x43c1654041894a) (w 0x543e0404b8d6a 0x23b42e284bd0096 0x150c01983750a12 0x441e6884f0d6a))) (q (q (w 0xf44488833001e 0x4a008c3cf009e 0x16ba009c8330066 0x4c47684bd12be) (w 0x4401e8891001e 0xf8a009cfa90023 0x26243c440158756 0x14e2828b9c807b)) (q (w 0x1560d582a70001 0x29da02dc45d0c79 0x203202ec4b705b6 0x240c3c4405f8aa2) (w 0x4600888c480c3 0x22ba035c36713c1 0x181c05c406d9236 0x27401e882880e7)))) (q (q (q (w 0x84c10882c6807b 0x1de17f867280eb 0x7a043c3210fe5 0x20c16940918d76) (w 0x209435d873d097e 0x1aec31b40838d76 0x26042c08dc8812b 0x25fc41c8e85075e)) (q (w 0x2d605e8e8d012f 0x3431b86ad0465 0x2d673c81ab016a 0x27422885f31c39) (w 0x3a340178e851f52 0x39e405a83dd017a 0x2de29c83e0816b 0x226205cc617003d))) (q (q (w 0x210444b88251bbe 0x276c16c40bb90b6 0x185c05a80ba8183 0x3449d40b59276) (w 0x96a05ac0b50177 0xeac1d48c3d0866 0x130458989ef07ca 0x31e3fb875505ee)) (q (w 0x1e22067c6ad0171 0x340cd40d19222 0x2d605a8e9e81a7 0x35625e84390ccd) (w 0x1a414689f700c9 0x23643928b1b0896 0xfd45bc84f90a1a 0x2cea032c1ab0b92))))) (q (q (q (q (w 0x194477879316a2 0x26042d785831c3a 0x23840278e8d1276 0x12f42f08839018e) (w 0x19674689671302 0x1b1c1f0895709bd 0x15f42bf86c10aaa 0x20b43e785af0b62)) (q (w 0x3a3425e80650d5e 0xf7473c898112ce 0x218c41c4065816a 0x3a12063c15b016b) (w 0x2743c48d750b0a 0x259c74680c70d5e 0x1940178fa91cf2 0x19044c2406587ba))) (q (q (w 0x36630b893a818f 0x19605d897f00ca 0x37625c85890b5d 0x1b8c071c0c903b9) (w 0x35207bc0dd06e2 0xdd449d4015802a 0x3561ee80650b92 0xc12082c6170121)) (q (w 0x17244f685050f9a 0xbb40d88bec820f 0x105426b84ac8213 0x15d401c82c88217) (w 0x3dc4a7403982d2 0x43e05e8838821b 0x12f43d08ba71d09 0x167c56887248223)))) (q (q (q (w 0x44445185090ade 0x23d444b88cb1276 0x8cc1ee8065021e 0x43e06c80d50356) (w 0x44610e821f0eb9 0x45649d86af000d 0x43e08783dd00ca 0x1a4c31485c30d15)) (q (w 0x48613b83b30c8e 0x2f4091c0071275 0x16342c782ca824b 0xb840a680b48253) (w 0x24ec74681150252 0x25fc03283dd021e 0x28605083ec80cb 0xa92032c0bb00c9))) (w 0x2d62d785ad086a 0x2ee1f4898700dd 0x43e348859f0439 0x4be47a854b1195))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,58034269075629479643529248),(1,2312459644815663563120083932143647),(2,18943649122957368540276134029824450600),(3,120410952581174),(4,1008924524702572689),(6,1761313),(7,15704342561),(8,1121524965109669994),(9,128655813328993),(10,19940712101628038112536572841211215904),(12,1121525515335147634),(13,292766414996373536),(14,8671014676762310541426),(15,14362820694),(16,123709487775768),(18,7932937717442126250098),(19,4169256927073355030560),(20,442401),(21,1085496716705767610),(22,4169428075403664547854),(23,1058472921126355058),(24,995415378846400626),(25,16173719607),(26,1121528814205984944),(27,1053962723421937757),(28,8117553798961519894667),(29,9150395788766475239538),(30,68010120696752209620549663),(31,8523382168583398826098),(32,75264155653179249926963314),(33,1008911879311949857),(34,14430101705),(37,69823841890960829098221623),(38,15435522103),(39,1425454),(40,1121513419297931378),(41,1121520566727778418),(42,58033051464419825246535711),(43,1085496717980836020),(44,1040454673654087758),(45,75264672234066509316030578),(46,1121528813869211697),(47,9187564043222757023858),(48,47152719132924158411194399),(49,1058472920454709362),(50,1117019714067316767),(51,9887873682463994781706),(53,101716704370720),(54,8265123232001669980187),(55,14228750536),(56,8892366588004559020166),(57,9187564043225038971025),(58,3154403342),(59,1085497266528444589),(60,12953460790),(61,304927564827138246954231443308949397389448),(62,436899746691670033),(65,7600707130046829297695),(67,37783138130466522349674522),(69,563013731605766173),(72,14362820663),(73,1121514519010885746),(74,14361747489),(75,74961665822193190904971296),(77,1040445877024596103),(78,15100780598),(80,8523382166934332498065),(81,1013428126544494616),(83,14698537099),(84,118211393142935),(85,8670956121173276352647),(86,74962256118040382444666910),(88,132505043869742),(89,123709286916303),(90,2535588436399407120583721549987872),(91,7084387479601428234272),(92,127007486066774),(93,7933054828629254611086),(94,136355616604215),(95,123707541659702),(96,53199193171145089526226970),(97,123708951240861),(98,8043618153843279872031),(99,1058472917434515565),(100,15052993577442018426905),(101,1080982120619196528),(102,3624255518),(103,127007486066809),(104,5755676917412376477713),(105,33),(106,9150643533478849101855),(107,8855446040868127424544),(108,16644890831),(110,563003285037490208),(113,1010196854678518968820970029081),(116,66498779098929819039178891),(117,1085491220019667089),(118,247613398103517349159771635746),(120,1017933926738583666),(122,123705595158582),(123,170157800778005888907665418252958143086617),(124,136905372598441),(125,120410952949907),(126,136354274689230),(127,15100780689),(128,132506252378321),(130,127007486066743),(131,8671010166568230797426),(132,8523409193480704614602),(133,1040445326933696657),(134,170157800778005888907739205229252981293081),(135,579424250811919991410277793906),(136,8080642258478279213170),(137,1013430876330533009),(138,136354139676786),(139,1053944571010342955),(140,136903493329049),(142,8670960626971927199878),(144,6567603902873365602349),(145,136354139619382),(146,1117025213437395058),(148,8523409193480704680050),(149,74962071826271373609713778),(151,5030631860632397765816286213046286),(152,92918531571846),(153,15436562487),(156,9187564044874642219212),(158,118211392774279),(159,1121523315909451977),(160,1040449725651321031),(163,75264524642021446139691040),(170,123709823811729),(172,508932599234945041),(182,123708548309137),(184,1058472919313989746),(188,66499000662538279307149450),(190,1121528813870358643),(191,4685796232327918636607165634232434),(192,15033172055),(195,58034269075629479643316253),(196,72543150100180579761258528),(198,121510733349021),(199,9187564043224904753297),(200,1085497266796888209),(201,864778000343646241),(206,98968060395688),(211,8301935639966459764766),(214,123709286916241),(215,1753143),(217,981838050449866784),(222,105563720712225),(229,864778000075456545),(242,8855085709465013911584),(245,16643448862),(246,1117016413451837497),(247,34458075608697675058839570),(249,869298094524858422),(253,508960089374588960),(255,123708950945945),(256,123159932698678),(258,123709018349721),(261,1085485721588998279),(263,8670987621623938113618),(267,15436562490),(268,91819019944070),(269,94018043199622),(271,124804368777350),(272,14905419600110310195234),(273,132505379938511),(275,99515601338502),(278,9187564043225575850098),(280,1121523313157210166),(282,15705333875),(283,968387729137156230),(285,255045873156951779398740230154),(286,355825057190502431),(288,72544183090852945235066894),(289,616566985868155839939326640243),(290,1121528812528042168),(291,8302016736099525312626),(292,1058462474557808840),(295,1085495068646342832),(296,1753174),(297,981871590654828571),(298,1010196854678518975418039795737),(299,554659404363592176053975769105),(302,8855495625552529318023),(303,98967590625448),(310,11879440430),(312,986399382491603098),(318,262473513392659557448776220682),(319,37783175050993310567456799),(320,292766414727798813),(323,1058466323184050376),(325,8892366595151787335794),(331,981886983817388059),(337,136128234695661931065241579828655627149338),(339,37782510941182860168790047),(342,16108011632),(349,1531950),(357,8523382168583935721586),(358,4766925871952262943298156806602913),(359,8855491120847081283680),(361,3579060207453001220110),(363,75264192569182096679108723),(368,990912328974418034),(371,15436726350),(374,123709890977992),(376,1022385842474016842),(377,37782879758955349073412113),(384,132505379938449),(387,1008911879848075288),(390,9187564039927309656240),(393,8892168412026620747834),(399,1080984870673580113),(401,562982392705753130),(403,136904768651379),(404,132506251927705),(405,9187564043223227007144),(407,102816485367922),(408,1121511768084078706),(409,986374640459890742),(410,102266662445202),(412,1121528813467541680),(418,123708548587665),(419,2535598340524258100406781188079688),(420,134705006485564),(422,4611978784842451255322),(426,1117015867520909405),(434,8670987648569691291822),(438,9187564044875917402320),(439,123617277192009961460531234),(442,1017933926738903154),(443,136349642924089),(444,118479157797546218477649944),(453,132506251952285),(455,124259646742642),(456,297135835857889432578000748568),(463,126459005591738),(464,360331405596942367),(465,1121528812326428718),(494,2031731),(495,72544182901672625974984735),(504,1884284),(506,1058472920454586482),(507,436896997979709465),(508,128658297282746),(509,8671010166568364925042),(510,127008022667399),(515,123709823656081),(516,1121528264047370354),(517,98967590600871),(520,12027736550504451858438),(528,123709756670152),(534,75264487703576477149823091),(535,131956093378672),(539,2434168959531839468935591106019362),(541,544759813907214513786699530354),(548,9187564032779678744752),(551,563009333156601885),(554,1058470170803470504),(555,2914842299064660647967),(559,9187564045425673248975),(568,118211594100883),(570,123705796829329),(575,75264524660120517112094834),(577,8892371096552592826482),(587,1121528813870252205),(590,579423646275164632418259566672),(594,75264155635162102235725938),(595,8671010164365583343730),(596,123709823811791),(614,508950193568473105),(616,134698563895356),(617,4766908538978287230469930816168050),(626,9187041549242675453984),(628,118207768846450),(631,9187577554025263587538),(632,123709756219537),(634,1769969634775760968),(635,1015923),(638,9187564045425672847533),(640,118211795902578),(641,15089702383366206349318),(642,120410819158130),(643,117112149532786),(644,120410953375858),(646,118211661160562),(647,15052993577442018517068),(648,14362820723),(651,8892366595152122929266),(659,8597196169775274377330),(663,8302003195060381950066),(666,1058456975187476648),(667,1008892083807109151),(668,105565599793213),(673,15705358442),(676,9187564043226246914162),(677,66196436765371994835517454),(678,70124486651089690659840030),(680,1121528813870293106),(681,1085494517749325969),(683,8855301948773285412896),(687,15033327712),(692,9187446934790850691186),(693,436897545990701085),(695,990912325082046578),(700,5050891977641463437409716924014646),(715,1085496168627806413),(718,8043645209524696244251),(719,1053963273782313099),(720,508960090112655377),(724,968387732828217458),(730,8523391177982414659698),(736,4612194960923368480800),(738,1121514519010951282),(740,129208120270962),(741,15705358563),(742,15436898419),(744,75264635327069211141005426),(745,1121523863517569138),(746,1080993112984207494),(747,1085497818096500936),(748,9187564043225106022514),(759,72544183261979289003458620),(760,1035946126091075698),(761,562999986166915101),(769,436896997979717657),(772,4612167953620597694493),(778,75264524664632364552954030),(779,15503909071),(781,1080992019110232232),(782,968389380619354264),(802,1085495067505336465),(809,1058458625931436205),(813,1008911880251637793),(814,131957301805228),(832,134705409843314),(833,134705409581170),(838,134154512908402),(840,124258908258418),(843,8670987639222433071242),(845,13724918087124272185396),(846,136905641074802),(847,136905640812658),(851,136355885252788),(863,4169256927072885145629),(866,309521583406471128460841713695),(883,3318029),(884,14499591230488700059682),(886,75264524655623512339390578),(888,1013426478417846350),(890,990912328639283339),(892,1121530463406276722),(897,1085496716772851885),(898,1035908187906162790),(899,292759817054060569),(905,8855450586803382140958),(906,8855419053355559501905),(908,914274159763513375),(909,9187564032779745624237),(911,8855491110949664440362),(912,136905372786869),(913,942113),(919,132506252443855),(942,1017933926738837618),(944,927820691699654671),(950,1053959973031501867),(954,1085491219147604110),(955,12952453150),(972,616566985868011708808265302160),(979,124259109585010),(1000,80273610948662),(1003,1121530463741853896),(1005,927821796849270862),(1006,14630674522),(1008,539769061058762446553242501160),(1009,981864992377716826),(1012,123708548259985),(1013,66196436693305054948753422),(1016,5050916749138848424991060429242575),(1025,130306826453197),(1027,136904768725107),(1030,1121528812594897041),(1031,563003285641371677),(1033,436884901674221593),(1036,15436218384),(1038,9187564044875917443246),(1060,1040455773166362759),(1062,1581102),(1094,70730278001249820706267283),(1102,1035946125889773774),(1103,66497856761726133561598091),(1113,7600900817820719300686),(1124,136905372278937),(1128,136901345615986),(1131,8301516768362507747342),(1136,34155069282441135797829663),(1140,2031846),(1145,292764215570325529),(1149,1085497266461343889),(1151,120410953269362),(1153,4612167953620597465117),(1158,216198623455862801),(1162,1058459725644046478),(1164,68008940267284170283630647),(1166,1058473471284658290),(1167,436897547735801887),(1168,8855473062466563088465),(1169,1058466873409683663),(1170,36574175444396339576037408),(1171,118211460325511),(1177,508942495779250208),(1181,2031830),(1183,837768498281513018),(1184,842271545871089778),(1185,282280554095039643588122443794),(1191,562985691509096480),(1192,15436873824),(1193,72544183234994530919088192),(1194,12952387614),(1197,707150362641645626),(1198,80273610948732),(1202,15705227370),(1203,16644685902),(1204,1040455773166624942),(1205,14362869824),(1206,14362591262),(1207,1753212),(1212,16644292638),(1213,120960977133715),(1215,16644571200),(1216,16644833376),(1218,1062978720179241074),(1223,62871780463815627174445190),(1226,508966136890007599),(1227,4612231007314720849945),(1232,1058466322848489614),(1233,265742617403514906),(1236,7674777890839935180842),(1237,123159933321309),(1241,562985691307573277),(1245,563012083009732650),(1251,563009333223710749),(1252,481917598876090382),(1253,1080992568462647392),(1255,436892599261995022),(1257,563012083009683516),(1259,1085496716705767594),(1262,8855274878243026100282),(1263,616566985867583820107105140768),(1264,97311141593120),(1266,986406529451376754),(1267,562985690770702365),(1269,72544183262030423676387342),(1270,1017933926604423282),(1271,508942496047554577),(1274,1058466322848465038),(1277,1013430327111688306),(1280,1008911880251703329),(1281,1121520566459342962),(1284,990912327095312498),(1287,1080943079768596527),(1288,1302574),(1290,118211393167510),(1291,9187537021627811831922),(1292,563012083009585200),(1295,981886976972283931),(1298,9187564045425672831090),(1302,968389382498762887),(1303,120410617782426),(1308,121510330515570),(1311,1121528813870030962),(1313,1062978720179503218),(1315,1035946125889749192),(1319,120410952876146),(1320,53801811172330366824841242),(1321,73752592550288586625744955),(1326,648548036309671951),(1328,4612194984014522097711),(1330,986399381619105906),(1331,270248416054075421),(1332,8634067138824910782578),(1333,508966136822898705),(1335,508960089509019662),(1339,1121528813870252208),(1340,414381198463688735),(1341,1121528813870276723),(1344,942167),(1345,563003285842771994),(1346,7121168360168057593871),(1349,936862535235395729),(1350,4611978778243770851345),(1355,1017933926738862194),(1356,71032878391039350506381512),(1358,563003285842886688),(1359,136905574195431),(1361,563003285641101341),(1364,4169450602749730758703),(1365,563003285842821152),(1368,1121520564580032626),(1369,1058459725509378102),(1372,1085496168627699915),(1373,616566986089566315569118585039),(1374,562985691509030944),(1376,1008926173902381086),(1377,414381199000559647),(1378,68312389324379838768627766),(1381,563013181447299101),(1383,562999985160208413),(1384,14430126215),(1385,8265006121920630620221),(1387,71032952232058840738758770),(1388,4612095881731566354463),(1389,114363102478471),(1391,1085491219147604103),(1393,3948013091778883608607),(1396,508942496047685664),(1397,1085496168627699916),(1399,8265006138415116664865),(1403,120410952753266),(1405,1099002568590942322),(1407,136904701657257),(1411,1058466873409683661),(1414,72544220164525770350887084),(1416,360331405865246737),(1417,360331405596811281),(1418,98967590600758),(1419,986403780672577675),(1422,563013731270271005),(1424,8707921672962785788108),(1425,1080993118353596618),(1428,1017931725836279922),(1433,136904701190297),(1434,1121523315976560841),(1435,101709188038688),(1438,563013731203112989),(1439,1049459124130234482),(1445,118211594150041),(1448,14429085767),(1450,8338910223695174844530),(1451,9187537021625127215218),(1452,70730204155715732508737618),(1453,1053962167894270027),(1454,1121523315976626377),(1455,127008023060630),(1457,8855491084563197567006),(1461,126455918198952),(1462,1116972981198831730),(1466,66497856833785376866967579),(1468,1017931727380103282),(1469,990912328974811250),(1473,118208171499634),(1474,1121525513992953970),(1482,136902151151730),(1483,1058473471284396146),(1488,1085496168560582857),(1489,950328246959071261),(1490,481935193277063182),(1496,118211392823431),(1497,508960090381475872),(1499,1085494517279613073),(1500,37783138157505163483897887),(1501,1085496717980852429),(1502,123709823328401),(1506,9187537018878160076914),(1507,7932807100959110078600),(1510,1121528813870399662),(1515,75264192600716640523985070),(1519,981897974974750798),(1523,5050916748228279694518374927654944),(1528,123616834470152191827386402),(1529,113808983597131),(1531,72543814183016161840848928),(1534,563008783400787997),(1543,8855365002463449587776),(1547,869298643206905910),(1550,932325396946477110),(1554,481935743771074586),(1562,486447590205251631),(1565,1121523315976298665),(1573,98416425255046),(1583,1040455772025503878),(1595,4169256924873861890073),(1603,1121528813870399654),(1608,292766964282294289),(1610,1049465171377447046),(1612,129207784546474),(1613,927828394320977935),(1615,4612194960922563051549),(1619,14631485530),(1620,7600923336362504347663),(1621,126454440845342),(1622,15436333086),(1623,7121168378859754864656),(1625,810742502202261534),(1626,864790096045736000),(1628,136905372541043),(1630,436899746691678225),(1634,1121528813870227632),(1640,1013429777154179228),(1643,121510666248348),(1644,968389379210018962),(1647,1085496717980590253),(1652,8707921672960638042284),(1654,927827290380312637),(1663,981871586695684126),(1664,1049465171444646094),(1669,1035913683047817277),(1671,1058472916629209118),(1672,129203219914782),(1674,4612194984015662948381),(1675,1121514518809747640),(1678,1080969473349263407),(1681,1080977166776803382),(1688,4612194984014454849553),(1690,1062978718636040331),(1691,562982392370028573),(1692,927828388281180175),(1693,124806650757288),(1695,1058466322848080019),(1699,4612194984015663161404),(1703,990912328102273181),(1705,1058466323049701515),(1709,1040418382992457758),(1710,136904701386921),(1720,475412500584538248063121621023),(1721,8265123242997524987979),(1724,1035926881885814886),(1726,1116978477548707933),(1727,3947868970543292342289),(1728,1085495067438088337),(1734,292766964819157017),(1738,355810761995763743),(1740,136905372786872),(1755,1058470171944280203),(1756,508966138030923808),(1758,1080947480969355321),(1759,9150593986731289804832),(1763,1058466322915647623),(1766,37783101309053013278023727),(1770,1085496717980688557),(1772,1884374),(1778,123709823656093),(1779,136904701452472),(1792,1884247),(1793,1121528812259319953),(1798,355820107844632593),(1804,47152055005101508593631263),(1806,16644276252),(1818,23878683261842879380979743),(1828,8855491110951476633678),(1836,5050916749743348250800121921994896),(1839,8596745750431660777551),(1840,914299450343251994),(1847,1884275),(1852,16644784218),(1857,8855491099955487432747),(1858,2031740),(1860,15771877406),(1862,16644522042),(1866,4612122917624927739921),(1871,16644964464),(1872,15436283928),(1874,927827291655610446),(1876,292766964282286097),(1877,3948040130970779901969),(1879,1080992567254687822),(1884,4612194984014521950225),(1885,4612194984015662800913),(1887,4612194978517702271008),(1896,1058470170803527819),(1900,1085496168560468137),(1911,292764765259030545),(1917,4612194984014454841361),(1920,539798077934985043193031524410),(1928,71335294263840300300902575),(1945,864776896872423488),(1948,1085496716705276043),(1965,1022428724232855659),(1981,70729023338881491644309530),(1989,123709823656095),(2001,1080921090542714928),(2004,16644915306),(2007,70730204155715732373979167),(2010,72544183234994528905068603),(2019,126456722620471),(2020,15436611648),(2022,15436824666),(2024,37782879758955350617096239)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2574519 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0xcf417782f50009 0xe5456c8abd15d2 0x160ad83af129e 0x922032c06511d1) (w 0x2ee441441358826 0x4ee50a806e826f 0x16045558bf314f1 0x29dc12187988287)) (q (w 0x19430382d7092e 0x154c390832a828b 0x12dc1004149892e 0x51403286b50292) (w 0x2bfc328840a828b 0x17245cb80571642 0x17620a4c6070032 0xdfc366414b81f2))) (q (q (w 0x52c032415d8d3e 0x58e4f0822c82bf 0x7a0b2cd9906ce 0x12dc24e81650106) (w 0x5140a481ab02be 0x2cdc366415f80ca 0x154c16d832b0d3e 0x514303849714ee)) (q (w 0x1bb20b2c15f00ca 0xc0434e86cd00d6 0x5140a4815f02ca 0x348a0a2c0650c0e) (w 0x1ad440f41498d6a 0x13dc55587dc82bf 0x5260a2855f0292 0x23da0b2c9dd1081)))) (q (q (q (w 0x59e0ad84bd069a 0x59c44c815b0699 0x56e691871502ca 0x143464c828d12b9) (w 0x285c5018b7900de 0x2d4424f41678b92 0x940b38b5b018a 0x25bc55588e1009e)) (q (w 0x2aac47b88991556 0x1a42012c15b0402 0xa343f18c4b0a1a 0xfd4501806f1932) (w 0x3162e48a1700c6 0xebc6c68db90721 0x16bc2c48587123e 0x13c06288b70c86))) (q (q (w 0x22c403286bd11c2 0x20a429988451172 0x9444388bf194e 0x1940a2814902b6) (w 0x23341a6882a804b 0x96012884700da 0x19d432786130ad1 0xbac01640c58ce6)) (q (w 0x5260128e6e828b 0x3f3410b8bb907e1 0x944a880250292 0x56e1b38d988293) (w 0x4320b3cb230aed 0xffc01f410d85ba 0x140c28785b0807f 0xcf41c9408d811a))))) (q (q (q (q (w 0x16c41f0850f17e2 0x2ecc1f18589011a 0x19435a8146811b 0x17341cf415f82be) (w 0x57e0a4815f02d3 0xde20b7c2f70029 0xc945f886e90192 0xbd414083e10b62)) (q (w 0x25ec37a821e8193 0x13bc2a08ad10a56 0x1834037417589fe 0x5d60ba832702f7) (w 0x87c0a680990181 0x1e240c6803904e2 0xb6c17780f30192 0x17a47d185450a7a))) (q (q (w 0x118419385f90bd6 0x5d41ff840508f2 0x20d43e7882d0d7a 0x8d440f883b075e) (w 0x20d4691816f0e7a 0x178440f88250f9e 0x13b403d40398d7a 0x15d45178047031a)) (q (w 0x150403f80ef0236 0x36dc2ea850b0a96 0x3a423940478356 0x15042b9888d024e) (w 0x1ee0c6806f09fe 0x1ec2028e5f064d 0x11c41985370666 0xe45ae8c3b1092)))) (q (q (q (w 0x5bc39e85c1009e 0x1f3c41d88351a46 0x52435e8825103e 0x6ac03285e102be) (w 0x5240b485110d6a 0x2dec0c78e588073 0x12942cb83d91006 0x172401f85090c0e)) (q (w 0x15ec21d404786ea 0x28bc4ad80ef0b5e 0x17a42e8869d0596 0x15745278af711fe) (w 0x1ee0b283750a12 0x17a42cf83490ba1 0x293c57b88ff043e 0xebc21785c90a12))) (q (q (w 0xdc10f409991ee 0xb2c51780ef0b5e 0x23fc2f485d10d3a 0x2bdc2e48509149e) (w 0x26604c84bd006f 0x23fc2f484d10ba1 0x3061d78509149e 0x1ec04c88991c92)) (q (w 0x6ac1ba85c9008e 0x11e03280390292 0xc245db8ad70dd9 0xf6404180998c0e) (w 0x7c03280390356 0x20b40464083808e 0x20d441d83af0f9e 0x348c00f82d3103e)))))) (q (q (q (q (q (w 0x7c04186bb104a 0x1c6ec4047808e 0x133420387548107 0x3a7c73c8451011b) (w 0x2f47d486af12ce 0x24ec1ee802f0062 0x3a6481883a8193 0x20cc001c0031099)) (q (w 0x3be4148825103e 0x17841ee802f0192 0x16ec1a282ec8193 0x112c04640f3840e) (w 0x3a7c28481290ae2 0x2f408a89671276 0xf7409180c907ba 0x2b2c41d408d8192))) (q (q (w 0x20a440f87890193 0x2a1208dc6b501ea 0x1cd43a3874f0c12 0x1e6a0afc4a31626) (w 0xd8c69b839704f2 0x13c047824116b2 0x103429e84f9079e 0x6ac01785a702be)) (q (w 0x379414b85b7096e 0x7c01885bb040e 0x57e019811b0d76 0x22644488bfd0f1d) (w 0x3794017815f110e 0x46c35d801f0062 0x7c0188de51f5e 0x3bc08d802f0d76)))) (q (q (q (w 0x3be2f0811b005e 0x10628489fb0081 0x1a4c13980c70dad 0xed42e486f9072a) (w 0x207c3c4814f1ef6 0x7c35d80bf1076 0x2341e7804f0082 0x2fe35a808d81de)) (q (w 0x112c312863b1065 0x19042db84b70942 0x1b6436b82730af6 0x34dc1da867d072a) (w 0x31e07a8789029e 0x207c07987611076 0x3bc04680bf104a 0x147421887e0811b))) (q (q (w 0x113409085b10b5e 0x143419a8d73174a 0x128c250840d0a7a 0x2b8c38a806c817f) (w 0xd8c11c80bf072e 0x4413c89c90646 0xf3c027808f13d6 0x1b65ca8033011a)) (q (w 0x2de41e7853b18bd 0x1b403183f50b92 0x19045218e4880db 0x131c22585ad068e) (w 0x2aac2c08a790986 0x222c44488991126 0x1af4046806d110e 0x5942d7406d8066))))) (q (q (q (q (w 0x357449f830b045a 0x210403e873f172a 0x211c42b88450b02 0x1b6048806d011a) (w 0x260425e83550b5d 0x2f435789671d3e 0x348a036c06d011a 0x20ac10084b70296)) (q (w 0xe2f0800280fb 0x18c09583cf02fd 0xc00985c907ea 0x20a4415807d1276) (w 0x234036881f104a 0x13a036c6b50007 0x191439e407d8742 0x12dc69184bf0c0e))) (q (q (w 0xf7410080bd904a 0x234001806d1056 0x151427f81408007 0x1424097406d8a82) (w 0x45474680331276 0x2341e7804f011e 0x2fe4b380030d6a 0x211c46682cf1869)) (q (w 0x3a0c4d189c881df 0x1854077854b00f6 0x28bc4018011029a 0xfc25285c30b92) (w 0x1aec00f850906ea 0xf3c027808d011e 0x1ee35a80bf0006 0x4430a82790e3d)))) (q (q (q (w 0x12942e185c91006 0x13c2848375007e 0x1ec0488841079e 0xc04680bf0d6a) (w 0x10341e7807c8023 0x1ee05e88250a8a 0x4b42088017024d 0x13d41c8850b0e1a)) (q (w 0x1034218847d0a7a 0x16c428e83a10942 0xf3c0278d390b5e 0x17840d5853300f6) (w 0x1af441688250006 0x23441583dd017a 0x48c00bc5110022 0xb4a03dc0030022))) (q (q (w 0x2f41e7804f1a72 0x5c003801f00f6 0xc008882b104a 0x7ca001c1ab011a) (w 0x461c28c1703ee 0xc00bc6170a21 0x1f606c800280f7 0x4603e8d5d0021)) (q (w 0x1b3c41d86930115 0x1f41c280110f12 0x26c39e4011903e 0x15bc41a87d10996) (w 0x16b425b857b14ee 0x22e2a780a70c06 0x153c045856b0f11 0x1e400f80110ec6))))))) (q (q (q (q (q (q (w 0x46001807d00f6 0x1cf4233876d02b1 0xbb441a811302f2 0x20ac061813f061a) (w 0xf3c03c804f0022 0x1f400181ab014e 0x207c153883a8023 0x20ea03ec829003e)) (q (w 0xbc3c4883317fa 0x20a403e882b0186 0x207c03d80030022 0x2e435d80030c2e) (w 0x29ec49140038006 0x3404a401182fa 0xe069800280f7 0x39ba009c0131189))) (q (q (w 0x346ec407d8006 0x130c1a38a9c8117 0xc099408d898e 0x348c55583f08123) (w 0x37c60e40959052 0x131c06b8ac303de 0x16040a18a9d0986 0x20ac416883b0402)) (q (w 0x1c04a8829106a 0x244415807d1bb2 0xc04540958006 0x10aa04ac0950117) (w 0x26844fa806f09a6 0x172c1cf8a1e8173 0x3b205ec0910006 0x146c1d884c50992)))) (q (q (q (w 0xe5455582df05ca 0x1cf46bf8e950ac6 0x1f3c416804f04f2 0x398425840bf8b02) (w 0x35e03f8d3909ba 0x272407284530475 0xa841d883971506 0x35c1618563072a)) (q (w 0x20a441d8581017e 0x20c441680bd073e 0xf3c02782790122 0xc0d585cb0026) (w 0x12dc0d940bd812a 0x1c4748079018a 0xc04a80911cde 0x25440018dd9017a))) (q (q (w 0x175a03cc08b0006 0x24440f408b8c26 0x4ea03cc079012b 0x2a603784130152) (w 0xc03e80910105 0xfc43498b3c817b 0x23a46ec80450fae 0x24404e88290f12)) (q (w 0x25403c8003017a 0x16145c28a50808b 0xfc43c4889d076a 0x27450f80310b6e) (w 0x23a40268dd91f9a 0xc02280bd00fa 0x28e2022c09500f2 0x1cbc2d185010c3a))))) (q (q (q (q (w 0x2f426c82050186 0x1e4022807d0056 0x2560018dd90356 0x376405fc28b048d) (w 0x11403c80030187 0x11603e8095017a 0xc03c81330139 0x20a41ef882480f3)) (q (w 0x299c1da83f080fb 0x24440f8789022e 0x11400183cf009e 0x414099400380f2) (w 0x1e60018777008b 0x7aa048c50b08e1 0x160465e40958006 0xc1e88e88817b))) (q (q (w 0xdd42e189ba818b 0x1eb413c87c912da 0x1f2206bc0030f86 0x1f0c06b87b71b9a) (w 0xc3d680130f66 0x25543d680c50066 0x1e400186b507a2 0x271a009c0030eee)) (q (w 0x29c0bc40798b16 0xc47c540c588ce 0x119c08480c481af 0x2be15f80ae818b) (w 0x13a06fc2bf07b1 0xafc4c740e585aa 0x3be15f8a2481db 0x1a5a07ac2bf1799)))) (q (q (q (w 0xafc62f4105857e 0x44e66f804e8213 0x13a08dc2bf19d1 0x3c44027412196ae) (w 0x4be15f83648257 0x13a09dc2bf1039 0xafc4b441419092 0x57e15f817e82b3)) (q (w 0x13a055c0ab009d 0x1cc027416587f6 0x1de03b804e80e7 0x2f5a00ec2bf0039) (w 0x2640274169857e 0x13e050804e8133 0x8e06d80231929 0x2862a7861704a1))) (q (q (w 0xf44001861712d9 0xc68840db8266 0xc42dd416f87a2 0x5fe77d884c82f3) (w 0x63e079818b8e6e 0x113c3c184750315 0x1f0c3e0818f0f6e 0x32ba0c5c7c916c6)) (q (w 0x1f0c3e4818b02fe 0xc3d687c10f66 0x4c0b780db0b4e 0x62e02081ae82ff) (w 0x4c04a81330d6a 0x1ad406b81ae831f 0x63c009817f01b6 0x15242e9832a81af)))))) (q (q (q (q (q (w 0x4cc76c86b50c0e 0x254009816f01ae 0x472001c0030eee 0x4e233825d1646) (w 0x2a204ac58109c9 0x4ac33940d78b8a 0x36e32784cf08ba 0x32e40378abb1531)) (q (w 0x4762e684670c6a 0x150203bc65100ed 0x13fc31f821b1a7e 0x2ae05384670156) (w 0x942095c273041d 0x1004224416f8d66 0x11fc05c8a9904da 0x196a05cca110056))) (q (q (w 0xb3419c417f9422 0x13642df83a30842 0x6440458674831f 0x28443d6408b8602) (w 0x4cc06a81ea8323 0x129c0af40d58006 0x57e2e483f500c6 0x2f9a0b7c61702dd)) (q (w 0xdfc19541958b02 0xb5a0cbcd991666 0x66624b84fd061e 0x2f120cdc641086d) (w 0x211a02dc6f900b6 0x67e001883d008e 0x2aac42f816512d5 0x686430886f181e)))) (q (q (q (w 0x4cc35a8165035d 0x11400181a1004a 0x4cc35a86211ab6 0x25ac1ba885e804b) (w 0x21844378c0f1556 0x238444441658006 0x940b28047118e 0x18840018d5b008a)) (q (w 0x9609986b50b92 0x920afc15f035d 0x1ad4012815f1422 0x62c01740258266) (w 0x1ad409980d5004a 0x46e32e811a804b 0x59a012c07b0049 0x46a0afc46d02e6))) (q (q (w 0x1bc306801d0452 0x41c0af810508c2 0x10f40a541058b92 0x247402b869d00de) (w 0x9430380190df2 0x4cc06a86b50b92 0x190c1dc8436804b 0x356535873e80af)) (q (w 0x1aec1288617033d 0x5841704107842e 0x15ec2c588450f16 0x35208dcbb31a8e) (w 0x210408d85390012 0x211c08387ad0c2e 0x190c001883d0d6a 0x94427885110ae))))) (q (q (q (q (w 0x35610b86bb04a2 0xc48c85391e01 0x16ec42b8025109e 0x35430b80410062) (w 0x1aec10b8e8d04a2 0x37a06ac8510d6a 0xd1c2d640df8006 0x35603d80d4820f)) (q (w 0x46e001806503d5 0xdd20afc003008d 0x344b54037806e 0xdc555885e82cb) (w 0x4cc4b58617181e 0x1ad408d886f10c2 0xde00181650006 0x1f240b2c617008d))) (q (q (w 0xc0b241678006 0x1aec1288133006e 0xdd47ad8b7a82e7 0x1ecc5d9857b1582) (w 0x59c0b98d5b008a 0x284409980370d6a 0x1f0a022c6bb04a2 0x1aec128804502ca)) (q (w 0xdc00181331422 0x5240608374808b 0x284402687b90c2e 0x272c466818104a2) (w 0x35435a8003008a 0x11601b811b004a 0x1fec30b80151131 0x178408d86bd01aa)))) (q (q (q (w 0x11401b82eb0266 0xbac55e86bb04a2 0x56022803701aa 0x12c2f4869d0ba1) (w 0xdd42848a4f11fe 0x243ce86091172 0x185c449815f0f86 0x3f4450786bb04a2)) (q (w 0x4cc00a88f711da 0xdc08d80d50d6a 0x1145fb8025008a 0x25fa00ac07b0006) (w 0x3fc6b840378006 0x185c42f8fb510b6 0x25ac02687af0082 0x21a443380371422))) (q (q (w 0x35435a80250006 0x2d6c5884037802a 0x1163e488990eae 0x2ef40fc8253069a) (w 0x16ec5088025006e 0x185c01885b7096e 0x94406a804d0082 0x46c35a80150d76)) (q (w 0x841b581e48097 0x5435d82510096 0x336201bc03701aa 0x1404298854101ce) (w 0x12c01b81ad0d3a 0x10430b80310b6e 0x284435d804d04a2 0x5406a86b50236)))))))) (q (q (q (q (q (q (q (w 0xc03280ac806f 0x94c1a6404b806e 0x2ef40fc80451f6a 0x12dc2dd80250006) (w 0x10430b80310b6e 0x12c35a80d5009a 0x11635d8251002a 0x167442d8ca911ad)) (q (w 0xc43387af10be 0x2dc0fe81e4815b 0xdac01885bb0006 0x1340208617015a) (w 0xdc02586b501aa 0x540228021004a 0x3ed2010c6bb04a2 0x7a468e853907c6))) (q (q (w 0x185c01885bb03e2 0x1340f582510082 0xdc01081ab0d76 0x35435a80250006) (w 0x2a2a00ac07b002a 0x866c084dd0046 0x82011c41500dd 0x1741f24021813e)) (q (w 0x7a41c540378b62 0x12e11187f0808b 0x20f2026c0730131 0x17600a80030066) (w 0x211c30b80470321 0xc35d803304a2 0x1ce02e80150266 0x1cc006804d02fd)))) (q (q (q (w 0x5409980030d6a 0x2d2c1c4400d8236 0x2a7c51f82650d02 0x11c3d6822d1b32) (w 0xcc12888470c2e 0x8d402e80030d76 0x4cc00a800d0276 0x1bb2019c0250236)) (q (w 0x78c0ae873f0626 0x181c001884715de 0x3409d823500ba 0x9408d8133002a) (w 0x65c183404d8066 0x233402181e1061e 0x190401a82db1fa2 0xcc007804d186a))) (q (q (w 0xc006813b0b86 0x46c0998025002a 0xdb42db400d80ba 0x9435a85510202) (w 0x3400a81330236 0x3e0ad83e0801b 0x321a00ac58b17cd 0x15d2012c21f0432)) (q (w 0x343d540338a0a 0x10e0018065006b 0x1c09b404d9422 0x1eac4158e6f1bb2) (w 0xc410881f1076 0x50c414405d801a 0x176508805c80e7 0x6345294017802e))))) (q (q (q (q (w 0x1a341908d370f12 0x1ee200869d0a0a 0x26600680030aad 0x154414807b009d) (w 0xebc04c8617003e 0x207c00188211076 0x13402e80171056 0xa400680cd001a)) (q (w 0x1441d4017801a 0x20b431080071052 0x20843588dd9106a 0x34418881f0006) (w 0x34014800d019a 0xfe42278fcc800b 0x2743c4883b0c86 0x1440f88351066))) (q (q (w 0x20ea002c00d002e 0x1eac062802f007a 0x1430b801f013a 0xf6508800d002e) (w 0x1cf441484db0841 0x7c41d82f3030e 0x1940a78617027e 0x2743c480050f56)) (q (w 0x207c0018821002e 0x2844006803d1066 0x472002c00d0052 0x2ac039401781b6) (w 0x16040958394807b 0x5c4148a1f09f6 0x20ec1d7803d003e 0x1bc2e68821103e)))) (q (q (q (w 0x19406d800d1972 0x18fa00bc0050006 0x5c072827f1566 0x1eac41d83af0b9a) (w 0x20ac0018821103e 0x2e409b4017801a 0x2084415801701ae 0x19406d883b103e)) (q (w 0x3400280030f56 0x2c5408c85a2802f 0x16dc1d18113031e 0x36c26c85bf0412) (w 0xc3d580650162 0x3400b809d000a 0x234403b8b14807b 0x16fc104803d0b9a))) (q (q (w 0x5c26c809d0746 0xc3d580650162 0x5e508800d000a 0xc41081470009) (w 0x5e00b800d103e 0x5c01ec0650199 0x12a00bc00d0006 0x53450f89ed000e)) (q (w 0x1cf4737883b05e6 0x208400280650162 0x172c419881f0006 0x340668017001a) (w 0x140a3803c802f 0x3440f80031042 0x112c2f94005802e 0x5e04e87750f12)))))) (q (q (q (q (q (w 0x1201ec50700a1 0x20d2002c00d0052 0x25c4144027804e 0x20e406788e8809f) (w 0x8d409d4051801a 0x17606f800480ab 0x198c2fe81fb020d 0x15a039c6430b02)) (q (w 0x2ae44d440578682 0x181c66284cf05b6 0x9e013881e80ef 0x208203dc50d0661) (w 0x9e0068003004e 0x1e43c44097800a 0x23ec010864103ce 0x2af416d82e90e7a))) (q (q (w 0x65400888288043 0x20a2008c83b01de 0x17340978079812a 0x207c001882100a2) (w 0x35a04cc005001a 0x4401080990056 0x14402e80051076 0x3440f80031042)) (q (w 0x20ec05380788023 0x1f4407d80788057 0xae41d8bb10056 0x4e43c481610065) (w 0x1dc2bd858b1052 0x8402a8be7032a 0x4408b883b0056 0xc410881f1056)))) (q (q (q (w 0x25c02e8005001a 0x29400b401180a2 0x2e0c41487d11076 0x207c6ec80071762) (w 0x25c008805d001a 0x1afc3c440179cde 0x1540024021813a 0x14400b801108be)) (q (w 0x25c26c814b012e 0xa40288011002e 0xe44154005801a 0x3400188210f56) (w 0x11c0414011800a 0x20843d5882b0292 0x44002800d0006 0x5e7998bb28023))) (q (q (w 0x2082015c60d02d1 0x42019c00d0006 0x6c40f40119422 0x4401982eb001a) (w 0x20a008c00d106a 0x11e737801b801a 0x3764204803102a9 0x1e241d689ef0e7a)) (q (w 0x1eac41a809d00ca 0x340018821103e 0x11c73780050022 0x1463f481a6808f) (w 0x9e0138a11008d 0xc4108021103d 0x440268021801a 0x16da023c00d106a))))) (q (q (q (q (w 0x2d7c03682ed09c2 0xa7c044827c809b 0x19f436b80c706e6 0xf841ca8d3706e2) (w 0x20b427887631076 0x20841d68005104a 0x2743c4814f0006 0x1884006881f0f56)) (q (w 0x176064882880ab 0x2743c4881f00aa 0x13844464055801a 0x13417681270b6e) (w 0x5045ae805d09e2 0x1acc00f8055046a 0x207c0138047000a 0x34008809d0f12))) (q (q (w 0x11846f3806e809b 0x14c22a84f10712 0x1724090802f0032 0x60c03381848033) (w 0xe4c373894301c2 0x9ec1b983710442 0x1d8c53383e104ee 0xeb441687cf09e2)) (q (w 0x1e240a780031042 0x3439e881f013a 0x274074878880ab 0x6441980551052) (w 0xeb44f7873d009a 0x27441287ab0f12 0x340018821103e 0x9c0088047000a)))) (q (q (q (w 0x16fc21685ba8033 0x1560018538809b 0x6600880210031 0x6600c800d1069) (w 0xbb42dd40219422 0x1cf202ec1f102da 0xc410881f01a2 0x347402681e9001a)) (q (w 0x20841758fa2809b 0x16ec25b88070bf2 0x3400181f10b7e 0x8400880470032) (w 0x140018021009a 0x8600c8011008e 0xbc02a8ae912a5 0xc07f8a1100ba))) (q (q (w 0x8400c8011004e 0x15608b8e0c809b 0x2084412873d020a 0x134002800d0006) (w 0x8400c80271422 0x15439e4047808e 0x340018821104a 0xbc5088055800a)) (q (w 0x44010804d008e 0x3441a8019004e 0xa2008c00d0052 0xe40414019801a) (w 0x3400181491056 0x2fa010c033000a 0x20c43588dd90036 0x6e0088005001a))))))) (q (q (q (q (q (q (w 0x82013c4b70b6d 0x43455e401b8036 0x6e00d80348043 0xca01ac00d103d) (w 0x440068035028e 0xd606e80e28067 0x6e02180330035 0x3e3c483ad001d)) (q (w 0x6e00680290035 0x2144e740339422 0x47c39e8545081a 0x2094415801f0012) (w 0x114540800d000a 0x2601980110036 0x1d8c38380211075 0x20b441588250012))) (q (q (w 0xc410881f0f9e 0x11400c8005001a 0x26019801b0022 0xc410800f103d) (w 0x241ee8011001a 0x13a004c0191cde 0x34001881f024a 0x48a007c0110012)) (q (w 0xf8200cc00d0012 0x6407e85bb03da 0x207c04e8789075a 0x1400680031042) (w 0x34014800f0036 0x660778dd8801f 0x3c508800d000e 0x7e008801b0012)))) (q (q (q (w 0x15dc39e83011571 0x2f9c2bd8e0d14d2 0x45c6ec86071076 0x1c0b08a11003e) (w 0x2400780110036 0xa440f80031042 0x344158005104a 0x3c04a883a8043)) (q (w 0xa440f80031042 0x20ac0108829001a 0x5441d4021801a 0x3c008801f07f2) (w 0xa440f80031042 0x3401087891056 0x20ec0438ace802b 0xc41083ad0012))) (q (q (w 0x207c00a882902a6 0xe00680210f12 0x174508801900a9 0x6c0018009000e) (w 0x3e0068011001e 0x24002802f0185 0x2600780110006 0x4042a8828b1bb1)) (q (w 0x3ac2bd8564802b 0x20cc228803300aa 0x3c41481530012 0x209400180450f12) (w 0x44002800d103e 0x161c680038036 0xa004c3cd0005 0xa14001400d865e))))) (q (q (q (q (w 0x464a08002801f 0xa00cc1770005 0xe94001401b82d6 0x8615d8002803f) (w 0xa014c3d50005 0x144ad40338786 0x10e53280028073 0xa022cb170005)) (q (w 0x2b1400140479562 0x13e6a98002809b 0xa02aca090005 0x22cc001405d8ca6) (w 0x19e6a7800280cb 0x2036ced10005 0x37540014001800a 0x1de5948002800b))) (q (q (w 0xea001c0cb0005 0x14240788a9715a2 0x1a9c1c7859e8077 0x2a5c57d85090076) (w 0x1e244f3883a8077 0x291a03cc821013a 0x186a041c5091a2e 0x95c42f408584de)) (q (w 0x20aa043c8670e82 0x465340899d7e 0x7a000c25112de 0x19c3c4401f84e6) (w 0x2ecc2c5844b0af6 0x1e4415406794de 0xbac41d8067012b 0x3afc04a40979042)))) (q (q (q (w 0x208417580971052 0x209441a80091076 0x2c1c0ba40958042 0x9440be80f514f6) (w 0x25e01086b307ba 0x181c2bc8199032d 0x178441583dd0012 0x2c7441040998cbe)) (q (w 0x16142b1867b0012 0x26404e878902a2 0x20ec04a80971052 0x20d40338824812b) (w 0x3cc75c873c80cf 0x16dc25b8c9f1042 0xf74128802b05da 0x20ac04e87890d66))) (q (q (w 0x20d411a802100ce 0x274044402b9066 0xac41489030f12 0x20cc412883b106a) (w 0x4ec1ee402b812a 0x34e404a82350056 0x1ad43d58e6f0042 0xf82015ce6f02de)) (q (w 0xb7417180f706de 0x12ec1c84067806a 0x256235806c8113 0x9c2015c7230055) (w 0x8204bc01b0216 0xa401540998276 0x18c03b81268057 0xfda031c3f50b92)))))) (q (q (q (q (q (w 0x27e4308767181e 0x1fbc47b806707c9 0x231c449877b11aa 0x66c4c240a59266) (w 0x844139829d0682 0x23c6ca82c307c6 0x8417585e10056 0x1dac1b588248157)) (q (w 0x2b40558dbc815b 0x343c010809f014a 0x2804015806304a2 0xac01086bd01de) (w 0x27e01580631276 0x745e2860d050d 0x1724010805315fe 0x2ae015802f014b))) (q (q (w 0xac031809f1276 0x18c4998fc880c7 0xac0018a010042 0x20c4691802c813f) (w 0xbac047845712a2 0x2b4010802b0006 0x1d6c1b587aa805b 0x27c7e4802d0163)) (q (w 0x19c41d402d80c6 0x27e416882b0ec6 0x254475088cf00cd 0x1d404f86b907e2) (w 0x1cf203ac08f07ca 0x8416d82e90116 0xb9c03a80208117 0x1eec3d28066813f)))) (q (q (q (w 0x1ee41f280210f92 0x27e04f875b0f66 0x22c01a836f07c5 0xdac1b987cf105a) (w 0xddc1f889511d42 0xb404f80ad0be2 0x18c7e48a010056 0x1e22016c0631bb2)) (q (w 0xd641d809d1366 0xb6c28b8527049d 0x8449983e5055a 0xac6ec85f10056) (w 0x27e031802d1f92 0x2746808ba30f11 0x20c1b586d31f9a 0xd9c1f88dd91d42))) (q (q (w 0x3f2404f83770056 0x27c058802d00c6 0x72a031c0631f92 0x18c0dd819308ea) (w 0x217a016c02b005a 0xe845d2840d11fe 0x303a031c02b0042 0x25ac03184b70296)) (q (w 0x219c430802b12fe 0x216c3d78ca9005a 0x2862031cfc90042 0x20cc41d882b1a46) (w 0xac00182eb11c2 0x15e441440838042 0xb6c71a882b000e 0x8401585e1045a))))) (q (q (q (q (w 0x1fdc033409f8cbe 0x1abc71a88dd0efe 0x20e44cb88288163 0x3a140588763000e) (w 0xac041809f1302 0x31dc00140838042 0x18c500802b0042 0x2b40b188250ed6)) (q (w 0x2804016808312ce 0x3da041c02b00c6 0xf94161837304ea 0x20943b1882b00ce) (w 0x1aec3e7882d1a72 0x20c128896f12ca 0x18c5008021005a 0x1d61b580748107))) (q (q (w 0x8f42f280671b29 0x1c4188fcd08a2 0x3a8403a87cf105a 0x842a183f112a2) (w 0x280401682e70056 0x20c6ec808300c6 0x1f24033881280eb 0x280401087bb0f4a)) (q (w 0x18c3d587b90f66 0x2e92031c0750eb6 0x104018885f004e 0x32a44bf86b910ca) (w 0x84410885b10ce 0x3fc70e40278056 0x19e74287550776 0x8b440c80ff1a15)))) (q (q (q (w 0x3bbc00182db00ce 0x238435c8e351b1a 0xac010836b0d5e 0x274030882880cf) (w 0x19c419883b000e 0x140425240618056 0x16dc37884e709c2 0x10477780310e86)) (q (w 0x1841738967015a 0xb401580a3004e 0x8c2013c0630042 0x25bc01a8c9f06ce) (w 0x24ec35d809d0f12 0x9c1288e0112d6 0x9e06980630042 0x545b189950005))) (q (q (w 0xc43e485b7096e 0x25b435c87bf0082 0x1eac010802b12f2 0xb403180270f5e) (w 0x183c56b40278052 0x3c586825f07fe 0xb82016c5c9008e 0x2fa030c02b0252)) (q (w 0x4d425940638056 0x185c01340678962 0x4e2e4801280eb 0x12dc04d82f10099) (w 0x1cf404b844b14c2 0x28440785a10f12 0x20d441588331076 0x4c05381af0ec6))))))))) (q (q (q (q (q (q (q (w 0x1d44b580210056 0x327c3c44013804e 0x1aec41a809d1076 0x944009896b0042) (w 0x4e03a800100ea 0x25a026c683153d 0x1cf43c484dd1572 0x20ac0508eef101e)) (q (w 0x94435d896f0ec6 0x181c30b8d9906ce 0x1d6015802101de 0x2ae402a8adf0049) (w 0x2e8430384d905da 0x29c015802101de 0x1ee4050803680ab 0x366403a83670eb6))) (q (q (w 0x4c30b896b00aa 0x9c30b8001004e 0x37642848a2c8027 0xac23380430baa) (w 0xde0098027014e 0xac284807719b1 0xdc2e58dd900ab 0x4c429a40378026)) (q (w 0x1c0c0218dc7044e 0xac053846708fe 0x14c02a804a8087 0xac01b80430b96) (w 0x3f2201bc013004e 0x187404940438026 0x245405d804b8a02 0x1d64798ea080ab)))) (q (q (q (w 0xf8c1b781fb04a9 0x15452e408385d6 0x156015802100fe 0x20aa03fcc770041) (w 0xf9403c83730106 0x20b43e7802105d6 0xfc47508fcd00fe 0xac0218dd90006)) (q (w 0x35e203fc0370026 0x203458a4083901a 0x25e01580471406 0x1ec01e871b1a75) (w 0x1c1400882db00ee 0x82c35c8f3900ea 0x3bbc40c84dd1c06 0xac0108ea106d6))) (q (q (w 0x11c5018082807b 0x2064701803d0b96 0x8435c836b1dde 0x2d201ec02b1d42) (w 0x146439585810d36 0x22c1db836f1056 0xf941f0803505c6 0x1f3c32f86bd0042)) (q (w 0xd6310802b105a 0x1bc12285a919b1 0xb0c1b3827313ae 0x22c02a8021006a) (w 0x3f341f8802b0096 0x1fc0218037007a 0x25a01ac0270026 0x95441540559c06))))) (q (q (q (q (w 0x3aa41b9836f00f2 0xba441687cf1dde 0x4e423c80551032 0x3f3401e80350b96) (w 0xdc01083f11d42 0x4c025804300fe 0x4c656802b004e 0x8a009c0131bb2)) (q (w 0x8400881090f4e 0x98c0ce40238056 0x2d5448e8171001a 0x2e011800b0846) (w 0x23a4013801301b1 0x3601481bd0026 0x16ba009c08f0a95 0x1292011c581011a))) (q (q (w 0xac01f8509145e 0x36004800c804f 0x4201ac02b0149 0x14243ae83f5009e) (w 0xde49d802b0b92 0x5c42d4035806a 0xf62238084802f 0x1424048804f0221)) (q (w 0xfe015800d15ee 0x203418080f91629 0xfe01f8dd88087 0x5c4344035806a) (w 0x17542328bc4802f 0xfd403b8b3300de 0xac2e4800d142e 0x32640bd801c8097)))) (q (q (q (w 0x12c010802d15fe 0xac2e486f90d3a 0x2cd4599805a803b 0xd400685c9003a) (w 0x2384173401d8056 0xc0108fc7005b 0x348c0a2404b8056 0x12c4108d391062)) (q (w 0x84015800312a2 0x7401a8001195a 0x34d45e382368097 0x24843208d0b15b6) (w 0x16bc33183e3096e 0x3f34432858105d6 0xc01083f10d72 0x3401580a908ba))) (q (q (w 0x1e245e387d0809f 0xeec56d8d350e7a 0xf8c25b84cb0c82 0x160417585af0cc6) (w 0x13c1f88fcd1042 0xc010803512a2 0xe1c369803d0bf2 0x1174468805d0a6a)) (q (w 0x12c01584090152 0xd4000801d001a 0xb141b083e4803b 0x259c75f8e84807b) (w 0x260474f8e790c2e 0x23a400e80351276 0x3bc010401d803a 0x203440c404b8056)))))) (q (q (q (q (q (w 0x1ae41748d79009f 0x234446480211c6a 0x206202ec02b001a 0x234402e8043017a) (w 0x3f341f882e70be2 0xac7e48dd912a2 0xd400e804b001a 0x11ac00880928087)) (q (w 0x275c31d813d0152 0xac006800f0ca2 0x23244688b6b001f 0x3401580431bb2) (w 0x12c656801d0096 0x1c640364043803a 0x1dc0848b6d081a 0x8449d896707ea))) (q (q (w 0x12e01585c90086 0x5645dd80950015 0x842e480050096 0x23a400e80350056) (w 0xfa002ce890086 0x3f22005c0050156 0xa00ec0050156 0xb6010802b005a)) (q (w 0x12541018d35015d 0x2a46688067124e 0xb40ff80b30952 0x2ac01580210812) (w 0x3c69d402d801a 0x23240318cd700b6 0x234401683290a2e 0x400680ab0056)))) (q (q (q (w 0x3e00e80050016 0x33442df84eb0811 0xeec648873d0406 0x3c41d809d0f12) (w 0x84055800b003a 0x2e002800d0056 0x2c474400f806e 0x13a4006400f801e)) (q (w 0xbc474401d8056 0x14015800b001e 0x25aa002c0d31d12 0x92005c0170c2e) (w 0x2bdc04880270032 0x25ac007c02b001a 0x16d4170400b8016 0x25ac00bc01b0056))) (q (q (w 0x2e7e488610016 0x2262009c0130041 0x22446768ea513a6 0x185c28480030026) (w 0x942009c1af0056 0xbac0c08e3500b2 0x840098025918e 0x9e015804c8027)) (q (w 0x3e009800f035d 0x3e0078017035d 0x43c02284890b49 0x1424048875d0022) (w 0xac029800d15ee 0x3c2e58dd90023 0x3abc36a88988027 0x15ec22580a9047a))))) (q (q (q (q (w 0x2794517840d0d26 0x142447f8afb05c2 0xac2e580530042 0x3c009801b1bb2) (w 0x1c459f8aea8027 0x23fc0088039145e 0x14c2ae8af70a12 0x4c6ec802b0b96)) (q (w 0x2e002800b001e 0x1af41f1805707c9 0x8417585e10f9e 0x3e41988351076) (w 0x462c583bb13bd 0x1bb402f83151a75 0xac303815d0132 0xe9c00f4013801a))) (q (q (w 0x841748ea9121a 0x1e2400d80130e7a 0x264013883b0022 0x1c6ec8821001e) (w 0x14015800b1056 0x430b8188800f 0x218442f886f0b02 0x38d444c400b800e)) (q (w 0x3454448400f85d6 0xbac0078e350f1e 0x8401586170006 0x17ba00fc0050002) (w 0x26ac00f88cd15a6 0x7e00280070016 0x274c3a183a7113d 0x19444887db1d76)))) (q (q (q (w 0xbac0078e3517be 0x7400183fd0062 0x84015800d0c2e 0x7c01280050002) (w 0x2e00380210016 0x4c04386170001 0x3e00280070016 0xac116806b0da5)) (q (w 0x2c00780010c0e 0x8c001400b800e 0x1ae432188cf0056 0x150c4a88fcd07e2) (w 0x435e802b0006 0xe00280070016 0x846858ea9009d 0x30945ba8818801f))) (q (q (w 0xac01882e71d56 0xcc7e68581001a 0x2064040803c803f 0x88c38d880d05b6) (w 0x1ae46bc800f003e 0x3f242a1895107e2 0x8400688c91406 0x172c001802b008e)) (q (w 0x400380050016 0x185c4124003800e 0x190c554800b8002 0x20cc41088351076) (w 0x2a007c021000a 0x3c009873d1d56 0x2e00288331052 0x20d417580731075))))))) (q (q (q (q (q (w 0x20a441686bd0056 0x3862007c8310042 0x37644148825003e 0x188c11d85e6803f) (w 0x158c2b083b702ae 0xd1c28f851b0db2 0x13242fc8a9d0722 0x2aac3378049081a)) (q (w 0x11e432a87d101da 0x2a411189270e7a 0x2c5414c801f00aa 0x380400e88c91406) (w 0x3c41d85811bb2 0x2c2e58831008e 0x208441588331052 0x840038003105a))) (q (q (w 0x1af4002800d025a 0x2aa43d940038056 0x1f245b1896d0c2e 0x1ee43d780210f86) (w 0x25b2003c0050006 0xd9c2a6400b802e 0x185c1288a9d07ca 0x1edc67f8cbd0f66)) (q (w 0x4c39b82e90016 0x181c3e480110f06 0x1ee43d78021000e 0x1eac65580050006) (w 0x23844b340038006 0x25fa003ce9f01b2 0x185c4b3400b8006 0xc003800a801f)))) (q (q (q (w 0x36469140078042 0x20ac41c8835124a 0x8400180071042 0x15ec3208106800f) (w 0x2e59f82e10cee 0xeec55182a31365 0x53400d8e1d1afa 0x1fdc46e8e850016)) (q (w 0x12ec25b82db022a 0x38d404787eb0972 0x844bf898112ce 0xac2848003000e) (w 0x48c001893b0c2e 0x222005c0030056 0x12846df80dd0a36 0x114446e85810ac2))) (q (q (w 0x340968021011e 0x3a1400786af0a66 0xc4c08fa91cf2 0xc49d80050016) (w 0x40c1fe87d0801f 0x7d40d281a300d2 0x3aac612873d029a 0x185c2c0800d104a)) (q (w 0x24ec414802b0906 0x1b141d383bb0f12 0x20e441d88290b02 0x3c410882b1066) (w 0xc00280070016 0xc4bc800311d2 0x347401e400381a6 0x1e24546883a800f))))) (q (q (q (q (w 0x25ac35d809d0e7a 0x8402084f104a2 0x2e001800d0056 0xac101852f0001) (w 0x216a007c003001a 0x1d0468e86171a62 0x1524434800f12d6 0x84433886f196a)) (q (w 0x2ccc01588d1000a 0x460058003001a 0x5468e803d00f9 0x185c64d80310b6e) (w 0xc002802b0042 0x40058011001e 0x2e4bf80018016 0x740308019043d))) (q (q (w 0x34015803b07fa 0x400180051276 0x185c10181788023 0xac0088003001a) (w 0x27419480068027 0x3a144b389031c3a 0x4c64d8fa91cf2 0x1400680210c2e)) (q (w 0x2c00880010006 0x3a000c0011276 0x1e001800d09e2 0x1e2005c0011f91) (w 0x206404082e9007a 0x400180070016 0xc7c50c40018042 0x1f0c4b687130c2e)))) (q (w 0x23445998cb30a92 0x14439b82e90056 0x25e46558021001a 0x1ebc3d587c10f92) (w 0x34c00180050002 0x90052 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.H3 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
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
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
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
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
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
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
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
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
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
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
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
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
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
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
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
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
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
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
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
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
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
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2178 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2184 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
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
  have Z2603 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2614 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2915 := (m.upC 56 0 [57, 58, 40] (by decide))
  have Z2916 := (m.upC 56 0 [57, 58, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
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
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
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
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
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
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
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
  intro h59 h91 h95 h97 h108 h126 h143
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u143 := posOk (f:=f) (i:=143) ((endpointIff z 14 (by decide)).mpr h143)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u123 := (R u59 Z3018 59)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u59 Z3233 59) 63)
  have u61 := (R u63 (R u59 Z3237 59) 63)
  have u55 := (R u63 (R u59 Z3241 59) 63)
  have u47 := (R u63 (R u59 Z3242 59) 63)
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u205 := (R u143 Z3460 143)
  have u208 := (R u143 Z3462 143)
  have u210 := (R u143 Z3463 143)
  have u212 := (R u143 Z3464 143)
  have u213 := (R u143 Z3465 143)
  have u215 := (R u143 Z3467 143)
  have u216 := (R u215 Z3620 215)
  have u167 := (R Z3688 u216 216)
  have u173 := (R Z3741 u216 216)
  have u214 := (R u213 Z3763 213)
  have u176 := (R Z3764 u216 216)
  have u179 := (R Z3791 u214 214)
  have u181 := (R Z3808 u214 214)
  have u211 := (R u212 Z3830 212)
  have u184 := (R Z3831 u214 214)
  have u209 := (R u210 Z3861 210)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3878 u214 214)
  have u206 := (R u205 Z3881 205)
  have u2 := Z3893
  have u66 := Z3894
  have u136 := (R Z3392 u206 206)
  have u140 := (R Z3432 u206 206)
  have u142 := (R Z3451 u206 206)
  have u151 := (R Z3540 u211 211)
  have u155 := (R Z3575 u209 209)
  have u157 := (R Z3591 u207 207)
  have u160 := (R Z3614 u206 206)
  have good : Claims4 f s2574519 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z4018,(R u1 Z8 1),(R u1 Z8 1)⟩,Z820,(R u98 Z1736 98),Z2664⟩,⟨⟨Z308,Z4099,Z308,Z308⟩,Z1053,(R u34 Z1918 34),Z2946⟩,⟨Z472,Z1213,Z2093,Z3632⟩,⟨Z670,Z1437,Z2332,(R Z3939 u126 126)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4035 u91 91),(R u65 Z117 65),(R u65 Z117 65)⟩,(R u18 (R Z900 u2 2) 18),Z1790,Z2700⟩,⟨⟨Z336,Z4117,Z336,Z336⟩,(R u18 Z1087 18),(R (R (R Z1982 u47 47) u55 55) u167 167),Z3001⟩,⟨Z547,Z1235,(R u34 Z2132 34),Z3800⟩,⟨Z719,(R u95 Z1487 95),(R Z2379 u126 126),Z3959⟩⟩,⟨⟨⟨Z186,Z4053,Z186,Z186⟩,Z936,(R u98 Z1829 98),Z2753⟩,⟨⟨Z383,Z4134,Z383,Z383⟩,(R (R (R Z1151 u31 31) u55 55) u151 151),Z2021,(R u59 Z3081 59)⟩,⟨Z612,(R u18 Z1299 18),(R (R (R Z2219 u108 108) u111 111) u123 123),Z3903⟩,⟨Z780,Z1532,(R (R Z2487 u108 108) u128 128),Z3976⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4070,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u82 Z999 82),Z1886,(R (R (R Z2880 u55 55) u64 64) u184 184)⟩,⟨⟨(R u1 Z414 1),(R Z4152 u126 126),(R u1 Z414 1),(R u1 Z414 1)⟩,Z1186,Z2052,Z3327⟩,⟨Z648,(R u59 Z1350 59),(R (R (R Z2297 u47 47) u61 61) u173 173),Z3922⟩,⟨Z796,(R (R (R Z1629 u31 31) u64 64) u160 160),Z2594,Z3997⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4023,(R u65 Z24 65),(R u65 Z24 65)⟩,Z824,(R u98 Z1742 98),Z2679⟩,⟨⟨Z315,Z4105,Z315,Z315⟩,Z1063,(R u98 Z1936 98),(R (R Z2959 u123 123) u125 125)⟩,⟨Z497,Z1218,Z2102,Z3639⟩,⟨Z701,(R Z1441 u91 91),Z2343,(R Z3944 u91 91)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4040 u91 91),(R u65 Z127 65),(R u65 Z127 65)⟩,(R u82 Z906 82),(R Z1795 u97 97),(R (R (R Z2722 u55 55) u61 61) u181 181)⟩,⟨⟨Z344,Z4121,Z344,Z344⟩,(R u82 Z1103 82),Z1988,(R u63 (R u59 Z3019 59) 63)⟩,⟨(R Z562 u91 91),Z1248,(R u98 Z2152 98),Z3848⟩,⟨Z723,Z1501,Z2450,Z3963⟩⟩,⟨⟨⟨Z194,Z4057,Z194,Z194⟩,Z962,(R Z1850 u108 108),Z2767⟩,⟨⟨Z388,Z4138,Z388,Z388⟩,Z1156,Z2029,Z3112⟩,⟨(R Z616 u108 108),(R u82 Z1316 82),Z2224,Z3909⟩,⟨Z784,(R Z1548 u126 126),Z2525,(R Z3980 u126 126)⟩⟩,⟨⟨⟨Z275,Z4075,Z275,Z275⟩,(R u82 Z1009 82),Z1893,Z2897⟩,⟨⟨(R u65 Z437 65),Z4156,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1190,Z2056,Z3488⟩,⟨Z653,Z1399,Z2307,Z3926⟩,⟨Z807,(R u95 Z1634 95),Z2623,Z4005⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4027,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u18 (R u1 Z833 1) 18),Z1770,Z2683⟩,⟨⟨Z328,Z4109,Z328,Z328⟩,Z1070,(R u98 Z1943 98),(R (R Z2964 u123 123) u125 125)⟩,⟨(R Z510 u66 66),Z1225,(R Z2112 u97 97),Z3661⟩,⟨Z707,(R (R (R Z1469 u31 31) u61 61) u157 157),Z2359,Z3950⟩⟩,⟨⟨⟨Z146,(R Z4044 u91 91),Z146,Z146⟩,(R u82 Z912 82),(R u34 Z1801 34),Z2736⟩,⟨⟨Z349,Z4125,Z349,Z349⟩,(R u82 Z1113 82),(R (R Z2008 u111 111) u119 119),(R u63 (R u59 Z3029 59) 63)⟩,⟨(R Z590 u140 140),Z1271,(R Z2166 u108 108),Z3868⟩,⟨(R u95 Z756 95),Z1507,(R (R (R Z2460 u47 47) u64 64) u176 176),Z3967⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4061,(R u65 Z221 65),(R u65 Z221 65)⟩,Z970,Z1866,Z2783⟩,⟨⟨Z398,Z4142,Z398,Z398⟩,(R u95 Z1163 95),Z2041,(R (R Z3121 u108 108) u123 123)⟩,⟨Z622,(R u82 Z1325 82),Z2233,Z3914⟩,⟨Z788,(R u127 (R u95 Z1589 95) 127),(R u34 (R u18 Z2551 18) 34),(R Z3984 u91 91)⟩⟩,⟨⟨⟨Z282,Z4079,Z282,Z282⟩,Z1021,(R Z1900 u97 97),(R (R Z2907 u119 119) u128 128)⟩,⟨⟨(R u65 Z446 65),(R Z4161 u126 126),(R u65 Z446 65),(R u65 Z446 65)⟩,Z1198,Z2060,Z3495⟩,⟨Z658,Z1406,(R (R Z2323 u111 111) u125 125),Z3931⟩,⟨Z812,Z1649,(R (R Z2642 u119 119) u123 123),Z4010⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z4031,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u82 (R u65 Z859 65) 82),Z1780,Z2693⟩,⟨⟨Z332,(R Z4113 u126 126),Z332,Z332⟩,Z1076,(R u98 Z1950 98),Z2978⟩,⟨Z539,Z1229,Z2117,Z3706⟩,⟨Z715,(R u95 Z1474 95),Z2370,Z3955⟩⟩,⟨⟨⟨Z175,(R Z4048 u91 91),Z175,Z175⟩,Z922,(R u34 Z1813 34),(R Z2749 u119 119)⟩,⟨⟨Z353,Z4129,Z353,Z353⟩,(R u82 Z1120 82),Z2013,(R u63 (R u59 Z3036 59) 63)⟩,⟨Z597,Z1286,(R u59 Z2184 59),Z3899⟩,⟨(R Z772 u111 111),Z1515,(R (R Z2483 u108 108) u111 111),Z3972⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4065,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u18 Z983 18),Z1877,(R Z2801 u126 126)⟩,⟨⟨Z403,Z4147,Z403,Z403⟩,(R Z1178 u119 119),Z2045,(R (R (R Z3200 u61 61) u64 64) u190 190)⟩,⟨Z632,(R u82 Z1332 82),Z2242,Z3918⟩,⟨Z792,(R u95 (R Z1600 u91 91) 95),(R u98 (R u82 Z2577 82) 98),Z3988⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4091,(R Z296 u66 66),(R Z296 u66 66)⟩,Z1038,Z1905,Z2912⟩,⟨⟨(R u65 Z452 65),Z4165,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1203,Z2064,Z3551⟩,⟨Z665,Z1418,(R (R Z2328 u111 111) u125 125),Z3935⟩,⟨Z816,(R u34 (R u1 Z1668 1) 34),Z2647,Z4014⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4019,(R u1 Z9 1),(R u1 Z9 1)⟩,Z821,(R u98 Z1737 98),Z2665⟩,⟨⟨Z309,(R Z4101 u126 126),Z309,Z309⟩,Z1057,(R u34 Z1922 34),Z2947⟩,⟨Z486,Z1214,Z2094,Z3633⟩,⟨(R Z692 u142 142),Z1438,Z2333,Z3940⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4036 u91 91),(R u65 Z118 65),(R u65 Z118 65)⟩,(R u82 Z901 82),Z1791,Z2706⟩,⟨⟨Z340,Z4118,Z340,Z340⟩,(R u18 Z1088 18),(R (R (R Z1983 u47 47) u55 55) u167 167),Z3007⟩,⟨Z551,Z1236,(R u34 Z2137 34),Z3816⟩,⟨Z720,Z1490,(R Z2380 u126 126),(R Z3960 u126 126)⟩⟩,⟨⟨⟨Z187,Z4054,Z187,Z187⟩,Z941,(R u98 Z1837 98),Z2755⟩,⟨⟨Z385,Z4135,Z385,Z385⟩,(R (R (R Z1153 u31 31) u55 55) u151 151),Z2025,Z3085⟩,⟨(R Z613 u108 108),(R u18 Z1302 18),(R (R Z2220 u108 108) u123 123),Z3906⟩,⟨Z781,Z1534,Z2488,Z3977⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4072,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u82 Z1000 82),Z1887,(R (R (R Z2881 u55 55) u64 64) u184 184)⟩,⟨⟨(R u1 Z424 1),Z4153,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1187,Z2053,Z3328⟩,⟨Z650,(R u59 Z1356 59),(R (R (R Z2299 u47 47) u61 61) u173 173),(R Z3923 u91 91)⟩,⟨Z797,(R (R (R Z1630 u31 31) u64 64) u160 160),(R u59 Z2603 59),Z3998⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4024,(R u65 Z25 65),(R u65 Z25 65)⟩,Z826,(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2680⟩,⟨⟨Z317,Z4106,Z317,Z317⟩,Z1064,(R u98 Z1937 98),(R (R Z2960 u123 123) u125 125)⟩,⟨Z498,Z1222,Z2103,Z3641⟩,⟨Z702,(R Z1442 u91 91),Z2345,Z3945⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4041 u91 91),(R u65 Z128 65),(R u65 Z128 65)⟩,(R u82 Z907 82),(R Z1796 u97 97),(R (R (R Z2724 u55 55) u61 61) u181 181)⟩,⟨⟨Z345,Z4122,Z345,Z345⟩,(R u82 Z1107 82),Z1991,(R u63 (R u59 Z3023 59) 63)⟩,⟨(R Z564 u91 91),Z1259,(R u98 Z2160 98),Z3849⟩,⟨Z724,Z1502,(R (R (R Z2456 u47 47) u64 64) u176 176),(R Z3964 u91 91)⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4058,(R u1 Z207 1),(R u1 Z207 1)⟩,(R Z964 u91 91),Z1852,Z2768⟩,⟨⟨Z389,Z4139,Z389,Z389⟩,(R u95 Z1157 95),Z2031,(R (R (R Z3118 u108 108) u123 123) u128 128)⟩,⟨(R Z617 u108 108),(R u82 Z1319 82),Z2228,Z3911⟩,⟨Z785,(R Z1551 u126 126),(R Z2537 u97 97),Z3981⟩⟩,⟨⟨⟨Z276,Z4076,Z276,Z276⟩,(R u82 Z1010 82),Z1894,Z2901⟩,⟨⟨(R u65 Z440 65),(R Z4157 u126 126),(R u65 Z440 65),(R u65 Z440 65)⟩,Z1191,Z2057,Z3489⟩,⟨Z654,Z1400,Z2309,Z3928⟩,⟨Z808,(R u95 Z1637 95),Z2624,Z4006⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4028,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u18 (R u1 Z836 1) 18),Z1777,Z2690⟩,⟨⟨Z329,Z4110,Z329,Z329⟩,Z1071,(R u98 Z1944 98),Z2965⟩,⟨Z518,Z1226,(R Z2114 u97 97),Z3665⟩,⟨Z712,(R (R (R Z1470 u31 31) u61 61) u157 157),Z2362,Z3951⟩⟩,⟨⟨⟨Z159,(R Z4045 u91 91),Z159,Z159⟩,(R u82 Z914 82),(R u34 Z1802 34),Z2745⟩,⟨⟨Z350,Z4126,Z350,Z350⟩,(R u82 Z1114 82),(R (R Z2009 u111 111) u119 119),(R u63 (R u59 Z3030 59) 63)⟩,⟨Z592,Z1280,Z2170,Z3895⟩,⟨(R u95 Z762 95),Z1509,(R (R Z2461 u64 64) u176 176),Z3969⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4062,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u18 Z971 18),Z1872,Z2789⟩,⟨⟨Z400,Z4144,Z400,Z400⟩,(R u95 Z1166 95),Z2042,(R (R (R Z3122 u108 108) u123 123) u128 128)⟩,⟨Z628,(R u82 Z1328 82),Z2236,Z3915⟩,⟨Z789,(R u127 (R u95 Z1594 95) 127),(R u34 (R u18 Z2557 18) 34),Z3985⟩⟩,⟨⟨⟨Z287,Z4081,Z287,Z287⟩,Z1023,(R Z1901 u97 97),(R (R Z2909 u119 119) u128 128)⟩,⟨⟨(R u65 Z447 65),Z4162,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1199,Z2061,Z3496⟩,⟨Z659,Z1411,(R Z2324 u111 111),Z3932⟩,⟨Z813,(R Z1658 u128 128),(R Z2644 u123 123),Z4011⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4032,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u82 (R u65 Z862 65) 82),Z1781,Z2696⟩,⟨⟨Z333,Z4114,Z333,Z333⟩,(R u18 Z1077 18),Z1955,Z2989⟩,⟨Z542,Z1230,(R u34 Z2119 34),Z3726⟩,⟨Z716,(R u95 Z1475 95),(R Z2376 u126 126),Z3956⟩⟩,⟨⟨⟨Z176,(R (R Z4049 u91 91) u126 126),Z176,Z176⟩,Z924,(R u34 Z1814 34),(R (R Z2750 u119 119) u125 125)⟩,⟨⟨(R Z378 u136 136),Z4130,(R Z378 u136 136),(R Z378 u136 136)⟩,(R u82 Z1121 82),Z2016,(R u63 (R u59 Z3037 59) 63)⟩,⟨Z599,Z1288,Z2211,Z3900⟩,⟨Z777,Z1516,(R (R (R Z2484 u108 108) u111 111) u128 128),Z3973⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4067,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u18 Z985 18),Z1880,(R Z2804 u126 126)⟩,⟨⟨Z404,Z4148,Z404,Z404⟩,Z1182,Z2046,(R (R (R Z3201 u61 61) u64 64) u190 190)⟩,⟨Z634,(R u82 Z1334 82),Z2247,Z3919⟩,⟨Z793,Z1606,(R u98 (R u82 Z2583 82) 98),Z3994⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4093,(R Z298 u66 66),(R Z298 u66 66)⟩,Z1043,(R u34 Z1906 34),(R u59 Z2915 59)⟩,⟨⟨Z455,(R Z4166 u126 126),Z455,Z455⟩,Z1210,Z2076,Z3553⟩,⟨Z667,Z1432,Z2329,Z3936⟩,⟨Z817,(R u34 (R u1 Z1669 1) 34),Z2652,(R Z4015 u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4020,(R u1 Z12 1),(R u1 Z12 1)⟩,Z822,(R u98 Z1739 98),Z2671⟩,⟨⟨Z310,Z4103,Z310,Z310⟩,Z1058,(R u34 Z1923 34),Z2948⟩,⟨Z489,Z1215,Z2096,Z3635⟩,⟨(R Z694 u142 142),Z1439,Z2339,Z3942⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4038 u91 91),(R u65 Z125 65),(R u65 Z125 65)⟩,(R u82 Z902 82),Z1792,Z2710⟩,⟨⟨Z341,Z4119,Z341,Z341⟩,(R u18 Z1094 18),(R (R (R Z1984 u47 47) u55 55) u167 167),(R Z3016 u126 126)⟩,⟨Z556,Z1242,(R u98 Z2148 98),Z3823⟩,⟨Z721,(R Z1498 u125 125),(R Z2381 u126 126),Z3961⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4055,(R Z190 u66 66),(R Z190 u66 66)⟩,Z950,(R u98 Z1838 98),Z2761⟩,⟨⟨Z386,Z4136,Z386,Z386⟩,(R (R (R Z1154 u31 31) u55 55) u151 151),Z2026,Z3087⟩,⟨(R Z614 u108 108),(R u18 Z1303 18),(R (R (R Z2221 u108 108) u111 111) u123 123),Z3907⟩,⟨Z782,Z1538,Z2499,Z3978⟩⟩,⟨⟨⟨Z244,Z4073,Z244,Z244⟩,(R u82 Z1007 82),Z1888,(R (R (R Z2883 u55 55) u64 64) u184 184)⟩,⟨⟨(R u1 Z426 1),Z4154,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1188,Z2054,Z3352⟩,⟨Z651,(R (R Z1362 u31 31) u155 155),(R (R (R Z2300 u47 47) u61 61) u173 173),Z3924⟩,⟨Z804,(R (R (R Z1631 u31 31) u64 64) u160 160),(R u59 Z2614 59),Z4000⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4025,(R u65 Z26 65),(R u65 Z26 65)⟩,Z827,Z1746,Z2681⟩,⟨⟨Z318,Z4107,Z318,Z318⟩,Z1065,(R u98 Z1938 98),(R (R Z2961 u123 123) u125 125)⟩,⟨Z504,Z1223,Z2106,Z3644⟩,⟨Z703,Z1447,Z2356,Z3946⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4042 u91 91),(R u65 Z129 65),(R u65 Z129 65)⟩,(R u82 Z909 82),Z1799,(R (R (R Z2726 u55 55) u61 61) u181 181)⟩,⟨⟨Z346,(R Z4123 u126 126),Z346,Z346⟩,(R u82 Z1108 82),(R (R Z2005 u111 111) u119 119),(R u63 (R u59 Z3024 59) 63)⟩,⟨Z565,Z1267,(R u98 Z2161 98),Z3854⟩,⟨(R u95 Z753 95),Z1503,(R (R (R Z2458 u47 47) u64 64) u176 176),Z3965⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4059,(R u1 Z212 1),(R u1 Z212 1)⟩,(R Z967 u91 91),Z1855,Z2776⟩,⟨⟨Z391,(R Z4140 u126 126),Z391,Z391⟩,Z1158,Z2039,(R (R Z3119 u123 123) u128 128)⟩,⟨Z618,(R u82 Z1322 82),Z2229,Z3912⟩,⟨Z786,(R u127 (R u95 Z1583 95) 127),(R Z2538 u97 97),Z3982⟩⟩,⟨⟨⟨Z277,Z4077,Z277,Z277⟩,(R u82 Z1011 82),Z1898,Z2904⟩,⟨⟨(R u65 Z441 65),Z4158,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1192,Z2058,Z3491⟩,⟨Z656,Z1401,Z2311,Z3929⟩,⟨Z810,(R u95 Z1638 95),Z2630,Z4008⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4029,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u18 (R u1 Z838 1) 18),Z1778,Z2691⟩,⟨⟨Z330,Z4111,Z330,Z330⟩,Z1072,(R u98 Z1948 98),Z2966⟩,⟨Z519,Z1227,(R Z2115 u97 97),Z3697⟩,⟨Z713,(R (R (R Z1471 u31 31) u61 61) u157 157),Z2364,Z3952⟩⟩,⟨⟨⟨(R Z165 u2 2),(R Z4046 u91 91),(R Z165 u2 2),(R Z165 u2 2)⟩,(R u82 (R Z916 u66 66) 82),(R u34 Z1810 34),(R (R Z2747 u119 119) u125 125)⟩,⟨⟨Z351,Z4127,Z351,Z351⟩,(R u82 Z1115 82),(R (R Z2010 u111 111) u119 119),(R u63 (R u59 Z3031 59) 63)⟩,⟨Z593,(R Z1282 u91 91),(R u59 Z2173 59),Z3896⟩,⟨(R u95 Z764 95),Z1510,Z2476,Z3970⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4063,(R u65 Z226 65),(R u65 Z226 65)⟩,(R u18 Z972 18),Z1874,Z2795⟩,⟨⟨Z401,Z4145,Z401,Z401⟩,(R u95 Z1169 95),Z2043,(R (R (R Z3198 u61 61) u64 64) u190 190)⟩,⟨Z630,(R u82 Z1329 82),Z2240,Z3916⟩,⟨Z790,(R u127 (R u95 Z1595 95) 127),(R u34 (R u18 Z2560 18) 34),Z3986⟩⟩,⟨⟨⟨Z288,Z4083,Z288,Z288⟩,Z1027,(R Z1903 u97 97),(R (R Z2910 u119 119) u128 128)⟩,⟨⟨(R u65 Z449 65),Z4163,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1200,Z2062,Z3500⟩,⟨Z663,Z1412,(R (R Z2325 u111 111) u125 125),Z3933⟩,⟨Z814,(R u34 (R u1 Z1663 1) 34),(R (R Z2645 u119 119) u123 123),Z4012⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),(R Z4033 u126 126),(R u65 Z115 65),(R u65 Z115 65)⟩,(R u82 (R u65 Z864 65) 82),Z1782,Z2697⟩,⟨⟨Z334,Z4115,Z334,Z334⟩,(R u18 Z1081 18),Z1958,Z2994⟩,⟨Z543,Z1231,(R u34 Z2128 34),Z3756⟩,⟨Z717,(R u95 Z1484 95),Z2377,Z3957⟩⟩,⟨⟨⟨Z184,Z4050,Z184,Z184⟩,Z934,(R u98 Z1826 98),(R Z2751 u125 125)⟩,⟨⟨Z380,Z4131,Z380,Z380⟩,Z1126,Z2019,Z3071⟩,⟨Z605,(R u18 Z1290 18),(R (R (R Z2217 u108 108) u111 111) u123 123),(R Z3901 u91 91)⟩,⟨Z778,Z1528,(R (R Z2485 u111 111) u128 128),Z3974⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4068,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u82 Z997 82),Z1881,(R Z2805 u126 126)⟩,⟨⟨Z405,Z4149,Z405,Z405⟩,Z1184,Z2047,Z3317⟩,⟨Z645,Z1337,Z2276,Z3920⟩,⟨Z794,(R (R Z1627 u31 31) u160 160),(R u98 (R u82 Z2586 82) 98),Z3995⟩⟩,⟨⟨⟨(R Z299 u66 66),Z4095,(R Z299 u66 66),(R Z299 u66 66)⟩,Z1046,(R u34 Z1910 34),(R u59 Z2916 59)⟩,⟨⟨Z459,(R Z4167 u126 126),Z459,Z459⟩,Z1211,Z2088,Z3582⟩,⟨Z668,Z1433,Z2330,Z3937⟩,⟨Z818,(R u34 (R Z1729 u2 2) 34),Z2653,(R Z4016 u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4022,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z823,(R u98 Z1740 98),Z2678⟩,⟨⟨Z314,Z4104,Z314,Z314⟩,Z1059,(R u98 Z1932 98),Z2958⟩,⟨Z491,Z1217,Z2100,Z3637⟩,⟨(R Z695 u142 142),Z1440,Z2341,Z3943⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4039 u91 91),(R u65 Z126 65),(R u65 Z126 65)⟩,(R u82 Z903 82),(R Z1794 u97 97),(R (R (R Z2721 u55 55) u61 61) u181 181)⟩,⟨⟨Z342,Z4120,Z342,Z342⟩,(R u18 Z1095 18),Z1985,(R Z3017 u126 126)⟩,⟨(R Z559 u91 91),Z1247,(R u98 Z2151 98),Z3847⟩,⟨Z722,Z1500,Z2435,Z3962⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4056,(R Z191 u66 66),(R Z191 u66 66)⟩,Z953,(R u98 Z1841 98),Z2762⟩,⟨⟨Z387,Z4137,Z387,Z387⟩,(R (R (R Z1155 u31 31) u55 55) u151 151),Z2028,Z3091⟩,⟨(R Z615 u108 108),(R u18 Z1306 18),(R (R Z2222 u111 111) u123 123),Z3908⟩,⟨Z783,Z1540,Z2512,Z3979⟩⟩,⟨⟨⟨(R Z270 u2 2),Z4074,(R Z270 u2 2),(R Z270 u2 2)⟩,(R u82 Z1008 82),Z1892,(R (R (R Z2884 u55 55) u64 64) u184 184)⟩,⟨⟨(R u65 Z434 65),Z4155,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1189,Z2055,Z3378⟩,⟨Z652,Z1394,(R (R (R Z2302 u47 47) u61 61) u173 173),Z3925⟩,⟨Z805,(R u95 Z1633 95),(R (R Z2617 u55 55) u179 179),Z4004⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4026,(R u65 Z28 65),(R u65 Z28 65)⟩,Z828,Z1763,Z2682⟩,⟨⟨Z320,Z4108,Z320,Z320⟩,Z1069,(R u98 Z1942 98),(R Z2962 u123 123)⟩,⟨(R Z509 u66 66),Z1224,Z2109,Z3651⟩,⟨Z704,Z1455,Z2357,Z3949⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4043 u91 91),(R u65 Z130 65),(R u65 Z130 65)⟩,(R u82 Z910 82),(R u34 Z1800 34),Z2733⟩,⟨⟨Z347,Z4124,Z347,Z347⟩,(R u82 Z1109 82),(R Z2006 u111 111),(R u63 (R u59 Z3025 59) 63)⟩,⟨(R Z588 u140 140),Z1268,(R u98 Z2163 98),Z3866⟩,⟨Z755,Z1504,(R (R (R Z2459 u47 47) u64 64) u176 176),Z3966⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4060,(R u1 Z213 1),(R u1 Z213 1)⟩,(R Z969 u91 91),Z1860,Z2782⟩,⟨⟨Z395,Z4141,Z395,Z395⟩,(R u95 Z1160 95),Z2040,(R (R (R Z3120 u108 108) u123 123) u128 128)⟩,⟨Z621,(R u82 Z1323 82),Z2230,Z3913⟩,⟨Z787,(R u127 (R u95 Z1588 95) 127),(R Z2539 u97 97),(R Z3983 u91 91)⟩⟩,⟨⟨⟨Z281,(R Z4078 u126 126),Z281,Z281⟩,(R u82 Z1012 82),(R Z1899 u97 97),(R (R Z2906 u119 119) u128 128)⟩,⟨⟨(R u65 Z443 65),Z4160,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1197,Z2059,Z3493⟩,⟨Z657,Z1404,Z2320,Z3930⟩,⟨Z811,(R u95 Z1640 95),(R (R Z2641 u119 119) u123 123),Z4009⟩⟩⟩,⟨⟨⟨⟨Z88,Z4030,Z88,Z88⟩,(R u18 (R u1 Z840 1) 18),Z1779,Z2692⟩,⟨⟨Z331,Z4112,Z331,Z331⟩,Z1074,(R u98 Z1949 98),Z2977⟩,⟨Z531,Z1228,(R Z2116 u97 97),Z3703⟩,⟨Z714,(R (R (R Z1473 u31 31) u61 61) u157 157),Z2368,Z3954⟩⟩,⟨⟨⟨Z172,(R Z4047 u91 91),Z172,Z172⟩,Z917,(R u34 Z1811 34),(R (R Z2748 u119 119) u125 125)⟩,⟨⟨Z352,Z4128,Z352,Z352⟩,(R u82 Z1119 82),Z2011,(R u63 (R u59 Z3035 59) 63)⟩,⟨Z594,(R Z1285 u91 91),(R u59 Z2178 59),Z3897⟩,⟨(R u95 Z767 95),Z1513,(R (R (R Z2482 u108 108) u111 111) u128 128),Z3971⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z4064 u126 126),(R u65 Z227 65),(R u65 Z227 65)⟩,(R u18 Z981 18),Z1875,(R Z2800 u126 126)⟩,⟨⟨Z402,Z4146,Z402,Z402⟩,(R u95 Z1172 95),Z2044,(R (R (R Z3199 u61 61) u64 64) u190 190)⟩,⟨Z631,(R u82 Z1331 82),Z2241,(R Z3917 u126 126)⟩,⟨Z791,(R u127 (R u95 Z1599 95) 127),(R u34 (R u18 Z2561 18) 34),Z3987⟩⟩,⟨⟨⟨Z293,Z4085,Z293,Z293⟩,Z1032,(R Z1904 u97 97),(R Z2911 u128 128)⟩,⟨⟨(R u65 Z450 65),(R Z4164 u126 126),(R u65 Z450 65),(R u65 Z450 65)⟩,Z1202,Z2063,Z3521⟩,⟨Z664,Z1413,(R (R Z2326 u111 111) u125 125),Z3934⟩,⟨Z815,(R u34 (R u1 Z1666 1) 34),(R (R Z2646 u119 119) u123 123),Z4013⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),(R Z4034 u91 91),(R u65 Z116 65),(R u65 Z116 65)⟩,(R u82 (R u65 Z866 65) 82),Z1789,Z2699⟩,⟨⟨Z335,Z4116,Z335,Z335⟩,(R u18 Z1083 18),(R (R (R Z1979 u47 47) u55 55) u167 167),Z2995⟩,⟨Z545,Z1234,(R u34 Z2131 34),Z3774⟩,⟨Z718,(R u95 Z1485 95),(R Z2378 u126 126),Z3958⟩⟩,⟨⟨⟨Z185,Z4051,Z185,Z185⟩,Z935,(R u98 Z1828 98),(R (R Z2752 u119 119) u125 125)⟩,⟨⟨Z382,(R Z4132 u126 126),Z382,Z382⟩,Z1129,Z2020,(R u59 Z3075 59)⟩,⟨Z608,(R u18 Z1293 18),(R (R Z2218 u108 108) u111 111),Z3902⟩,⟨Z779,Z1529,(R (R (R Z2486 u108 108) u111 111) u128 128),Z3975⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4069,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u82 Z998 82),Z1882,Z2859⟩,⟨⟨Z406,Z4150,Z406,Z406⟩,Z1185,Z2051,Z3318⟩,⟨Z646,(R u59 Z1345 59),Z2285,Z3921⟩,⟨Z795,(R (R (R Z1628 u31 31) u64 64) u160 160),(R u98 (R u82 Z2587 82) 98),Z3996⟩⟩,⟨⟨⟨Z300,Z4097,Z300,Z300⟩,Z1048,(R u34 Z1917 34),Z2922⟩,⟨Z460,Z1212,Z2091,Z3613⟩,⟨Z669,Z1436,Z2331,Z3938⟩,⟨Z819,(R u98 Z1735 98),Z2654,(R Z4017 u91 91)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
