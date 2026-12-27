import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s2576238 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 1753251) (lf 155655) (lf 155655)) (lf 127005875364007) (lf 129207314784459) (lf 8389566517)) (node (node (lf 87420906365067) (lf 128655746220096) (lf 87420906365067) (lf 87420906365067)) (lf 1360113478899417126) (lf 7852433429) (lf 3490079)) (node (lf 50029859659795) (lf 16443220149) (lf 123709890977949) (lf 3440993)) (node (lf 53328528793617) (lf 1581121) (lf 8855486620552901755048) (lf 10200834072))) (node (node (node (lf 11208302727) (lf 102266258800686) (lf 11208302727) (lf 11208302727)) (lf 12416524425) (lf 14832738507) (lf 2072701)) (node (node (lf 114908697043081) (lf 16107044931) (lf 114908697043081) (lf 114908697043081)) (lf 62126769446959) (lf 118761685926086) (lf 3408175)) (node (lf 120409073868939) (lf 101717107974297) (lf 9298167940976811278492) (lf 3539307)) (node (lf 88521357598865) (lf 581699) (lf 1941613) (lf 16241590296))) (node (node (node (lf 1138699) (lf 1491011) (lf 1138699) (lf 1138699)) (lf 102815948431499) (lf 6510223433) (lf 1974497)) (node (node (lf 5570453523) (lf 14630559834) (lf 5570453523) (lf 5570453523)) (lf 106114751766673) (lf 1008925627905638600) (lf 3408193)) (node (lf 121508719763613) (lf 103916399583387) (lf 1859683) (lf 3187075)) (node (lf 8265006124671490523280) (lf 1876169) (lf 139104396091565) (lf 128653330300956))) (node (node (node (lf 86321394720907) (lf 119859250413626) (lf 86321394720907) (lf 86321394720907)) (lf 3288702989) (lf 1008921229187940496) (lf 3178761)) (node (node (lf 119307817394313) (lf 15705350250) (lf 119307817394313) (lf 119307817394313)) (lf 1482805) (lf 120410617757850) (lf 3408207)) (node (lf 88521357615247) (lf 68723839311901) (lf 128108608643271) (lf 102264245534736)) (node (lf 1482921) (lf 5973352521) (lf 16175177937) (lf 15369224222)))) (node (node (node (node (lf 1335431) (lf 1876003) (lf 1335431) (lf 1335431)) (lf 8486285992611741450374) (lf 1053962173263995074) (lf 134706483601589)) (node (node (lf 96217938927759) (lf 1753155) (lf 96217938927759) (lf 96217938927759)) (lf 97318524510375) (lf 14295916693) (lf 3227941)) (node (lf 50031738707987) (lf 101167352135846) (lf 121510733389981) (lf 3539297)) (node (lf 53328528777241) (lf 1441187618913452064) (lf 58830516477995) (lf 102264782405656))) (node (node (node (lf 13356032135) (lf 14362722350) (lf 13356032135) (lf 13356032135)) (lf 1400875) (lf 15906513101) (lf 1711436585126035516)) (node (node (lf 7674566190327676371080) (lf 16912449603) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 62126769446953) (lf 6510288981) (lf 3522863)) (node (lf 981886983818403978) (lf 106115288703129) (lf 53332555800657) (lf 3285391)) (node (lf 123705863954577) (lf 1630403) (lf 68727060930637) (lf 10940022812))) (node (node (node (lf 5033385995) (lf 15033876576) (lf 5033385995) (lf 5033385995)) (lf 129205167055019) (lf 7583965201) (lf 3162371)) (node (node (lf 116560313385109) (lf 131956025983066) (lf 116560313385109) (lf 116560313385109)) (lf 8855301943827497320616) (lf 12765561280206010400794) (lf 3522881)) (node (lf 121508719730829) (lf 103366643761306) (lf 8634112179769926238370) (lf 3416479)) (node (lf 811043) (lf 1026937276964864194) (lf 9298226494919463764140) (lf 10603487262))) (node (node (node (lf 112710479126669) (lf 15436562490) (lf 112710479126669) (lf 112710479126669)) (lf 12684992683) (lf 1728595) (lf 3211543)) (node (node (lf 972865490711117960) (lf 1982693) (lf 972865490711117960) (lf 972865490711117960)) (lf 3825639445) (lf 68725987057755) (lf 3162451)) (node (lf 87971601793166) (lf 103916399665309) (lf 127558852821158) (lf 14362476560)) (node (lf 1876149) (lf 13490512009) (lf 16174948529) (lf 16241639454)))) (node (node (node (node (lf 106663500660870) (lf 15704342563) (lf 106663500660870) (lf 106663500660870)) (lf 3825606697) (lf 1679437) (lf 958553)) (node (node (lf 783705509597364358) (lf 15033172035) (lf 783705509597364358) (lf 783705509597364358)) (lf 96768768655502) (lf 16443482325) (lf 3162407)) (node (lf 102815008792731) (lf 12282380454) (lf 139103322218701) (lf 3309923)) (node (lf 35736342700049) (lf 12953559225) (lf 1630361895557480490) (lf 14362542104))) (node (node (node (lf 92918464454791) (lf 15369355310) (lf 92918464454791) (lf 92918464454791)) (lf 58827831894059) (lf 15906480269) (lf 16980484317)) (node (node (lf 7674638256168252833928) (lf 1753189) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 106114751783085) (lf 6510288921) (lf 3473717)) (node (lf 85837127663781805736280076) (lf 1531963) (lf 1585320401323032608) (lf 3482023)) (node (lf 123705863938201) (lf 630857) (lf 110016824881924623227781164) (lf 105563585773596))) (node (node (node (lf 13624254603) (lf 15704965226) (lf 13624254603) (lf 13624254603)) (lf 8633859947400709554314) (lf 132506252353741) (lf 3260675)) (node (node (lf 1252013892092182534) (lf 15436873824) (lf 1252013892092182534) (lf 1252013892092182534)) (lf 1378130076700524562) (lf 121510733439179) (lf 3227973)) (node (lf 8117414157133615939724) (lf 35738222026797) (lf 827491) (lf 3383707)) (node (lf 1859747) (lf 118210990497927) (lf 62129722695729) (lf 102265185058846))) (node (node (node (lf 1140973575) (lf 138550948364346) (lf 1140973575) (lf 1140973575)) (lf 11879686285) (lf 133605361361107) (lf 3375389)) (node (node (lf 7969822190145161560200) (lf 1982694) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 12416622771) (lf 68725987057749) (lf 3359067)) (node (lf 18144022470681) (lf 139100906021021) (lf 1908841) (lf 15369109520)) (node (lf 1324080283297005574) (lf 15638143177) (lf 134706483585203) (lf 1490979)))) (node (node (node (node (lf 4764852231) (lf 1982499) (lf 4764852231) (lf 4764852231)) (lf 15637749927) (lf 5436448781) (lf 729145)) (node (node (lf 97316511015049) (lf 1884227) (lf 97316511015049) (lf 97316511015049)) (lf 62125695688749) (lf 119311441748167) (lf 3244331)) (node (lf 120409073885339) (lf 3825639449) (lf 139103053652125) (lf 3359083)) (node (lf 88521357631641) (lf 12953526433) (lf 129758144512202) (lf 15369175064))) (node (node (node (lf 110511187435657) (lf 16241770542) (lf 110511187435657) (lf 110511187435657)) (lf 90068884478223274941366282) (lf 183623811121166) (lf 1139544861982818492)) (node (node (lf 3422740499) (lf 16107880560) (lf 3422740499) (lf 3422740499)) (lf 97318524493969) (lf 123709622509721) (lf 3506491)) (node (lf 121506572230805) (lf 1414163272302936090) (lf 15101304993) (lf 3252619)) (node (lf 106113677861009) (lf 1679555) (lf 139104127639757) (lf 119857237147676))) (node (node (node (lf 11476885643) (lf 105565599039546) (lf 11476885643) (lf 11476885643)) (lf 3288703019) (lf 123709085524113) (lf 3482023)) (node (node (lf 119307817394325) (lf 138553498501216) (lf 119307817394325) (lf 119307817394325)) (lf 133603213631667) (lf 120960977617098) (lf 3211591)) (node (lf 17044242358287) (lf 68723570860077) (lf 1876195) (lf 9663963152)) (node (lf 1384611) (lf 1035937878814244998) (lf 1657386792527724592) (lf 14362591262))) (node (node (node (lf 2080497675) (lf 119859653066816) (lf 2080497675) (lf 2080497675)) (lf 15906218125) (lf 1744981) (lf 3359007)) (node (node (lf 32437673631771) (lf 138554169589866) (lf 32437673631771) (lf 32437673631771)) (lf 12685090997) (lf 68725987057693) (lf 3539291)) (node (lf 18144022437905) (lf 139100905906333) (lf 132506789404873) (lf 16241524752)) (node (lf 100616656707719) (lf 1663051) (lf 134156727763122) (lf 12886237248))))) (node (node (node (node (node (lf 155659) (lf 14630469667) (lf 155659) (lf 155659)) (lf 127005338427527) (lf 120410282221707) (lf 13724936101521842143284)) (node (node (lf 96216999387275) (lf 131954281152576) (lf 96216999387275) (lf 96216999387275)) (lf 1360113478899417102) (lf 14564368595) (lf 3522847)) (node (lf 32437673615371) (lf 16443154581) (lf 139103053766869) (lf 3473761)) (node (lf 53330676293663) (lf 35738222010417) (lf 1049465172316979368) (lf 10939990040))) (node (node (node (lf 13355786375) (lf 105564793733166) (lf 13355786375) (lf 13355786375)) (lf 15637881001) (lf 15906480331) (lf 1711436585663037532)) (node (node (lf 114910844559501) (lf 16107724912) (lf 114910844559501) (lf 114910844559501)) (lf 62125695688721) (lf 14497276102) (lf 3440943)) (node (lf 837756402579759242) (lf 106115288719529) (lf 9298154428528259072156) (lf 3244397)) (node (lf 106113677910169) (lf 614467) (lf 68727060930667) (lf 138548666662936))) (node (node (node (lf 1006739467) (lf 1597622) (lf 1006739467) (lf 1006739467)) (lf 129205167038635) (lf 7583965257) (lf 1974465)) (node (node (lf 10182981059645284720658) (lf 15369715802) (lf 10182981059645284720658) (lf 10182981059645284720658)) (lf 132503030833297) (lf 1008925627771322520) (lf 3440961)) (node (lf 103914386137229) (lf 102816351084699) (lf 13060772240729089523746) (lf 3219847)) (node (lf 319523) (lf 1745101) (lf 132507057627309) (lf 131951865233436))) (node (node (node (lf 95117487743115) (lf 123157785346106) (lf 95117487743115) (lf 95117487743115)) (lf 7315267629) (lf 1080978823225868432) (lf 3522833)) (node (node (lf 119309428072601) (lf 16107044965) (lf 119309428072601) (lf 119309428072601)) (lf 3825639475) (lf 1810525) (lf 3457359)) (node (lf 87971601793166) (lf 106115557187765) (lf 128108608413863) (lf 105562780467216)) (node (lf 1876137) (lf 14027399367) (lf 16175177905) (lf 15436333086)))) (node (node (node (node (lf 1597575) (lf 1876131) (lf 1597575) (lf 1597575)) (lf 1384489) (lf 981896882577490058) (lf 1103514964915290292)) (node (node (lf 96217938911371) (lf 1753283) (lf 96217938911371) (lf 96217938911371)) (lf 792729753094504590) (lf 14832836821) (lf 3260709)) (node (lf 50031738707979) (lf 101167352135846) (lf 139103053766813) (lf 3162467)) (node (lf 35736342732817) (lf 1441187618913386528) (lf 1630362445917470794) (lf 105563317338136))) (node (node (node (lf 891803995215036551) (lf 119858445107246) (lf 891803995215036551) (lf 891803995215036551)) (lf 32438747504683) (lf 14027432077) (lf 16980549869)) (node (node (lf 7674638247921714299016) (lf 16913031292) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 62125695639569) (lf 53332287332377) (lf 3211569)) (node (lf 981886983952621706) (lf 106115288604825) (lf 53332555800609) (lf 3375473)) (node (lf 123708011454623) (lf 1663171) (lf 68727060930605) (lf 95667980976156))) (node (node (node (lf 9597722763) (lf 1491045) (lf 9597722763) (lf 9597722763)) (lf 129204361715851) (lf 62128917192781) (lf 3187075)) (node (node (lf 116560313417877) (lf 16242131034) (lf 116560313417877) (lf 116560313417877)) (lf 8855234388183685070992) (lf 1558296054712647706) (lf 3547567)) (node (lf 6936696433977169445004) (lf 102816283967642) (lf 8929260084949279064226) (lf 3473789)) (node (lf 1368227) (lf 1630279) (lf 9298240007367613317292) (lf 10940039198))) (node (node (node (lf 112711552966797) (lf 128655343566906) (lf 112711552966797) (lf 112711552966797)) (lf 11611234445) (lf 1522262859110170642) (lf 3277079)) (node (node (lf 972878685320454292) (lf 16913309820) (lf 972878685320454292) (lf 972878685320454292)) (lf 7852204085) (lf 53332555816989) (lf 3277139)) (node (lf 10738720910) (lf 139100906021045) (lf 1044962122311188646) (lf 119856431841296)) (node (lf 1026919682631073954) (lf 14564335817) (lf 1085497268139327664) (lf 138549069316126)))) (node (node (node (node (lf 1105927) (lf 15704809578) (lf 1105927) (lf 1105927)) (lf 11879653543) (lf 5436448843) (lf 958521)) (node (node (lf 1187857) (lf 15033983072) (lf 1187857) (lf 1187857)) (lf 96218677297294) (lf 14832803989) (lf 3211559)) (node (lf 120407194837147) (lf 1515577) (lf 123709890863261) (lf 3342691)) (node (lf 53328528744465) (lf 12953559217) (lf 130307900334251) (lf 119856968712216))) (node (node (node (lf 110510650499207) (lf 15436464174) (lf 110510650499207) (lf 110510650499207)) (lf 58827026554891) (lf 8707854109071898132620) (lf 16980484285)) (node (node (lf 1543675923) (lf 1876182) (lf 1543675923) (lf 1543675923)) (lf 97318524526737) (lf 123709622509781) (lf 3359035)) (node (lf 121506840682651) (lf 33539064422427) (lf 1585320401054597152) (lf 3506545)) (node (lf 106113677893777) (lf 696393) (lf 139104396091627) (lf 10469531676))) (node (node (node (lf 10403045515) (lf 16107618416) (lf 10403045515) (lf 10403045515)) (lf 8633913990596238000266) (lf 123709085556881) (lf 3293443)) (node (node (lf 1253401) (lf 128657893703776) (lf 1253401) (lf 1253401)) (lf 102816619602099) (lf 121510733439131) (lf 3293509)) (node (lf 8117414155484147122316) (lf 35738222026781) (lf 860261) (lf 83572547584016)) (node (lf 434217) (lf 127007083520135) (lf 62129454063665) (lf 105563719991326))) (node (node (node (lf 25840603766799) (lf 12885450816) (lf 25840603766799) (lf 25840603766799)) (lf 15906250925) (lf 133605361377491) (lf 3391773)) (node (node (lf 1269787) (lf 16913318012) (lf 1269787) (lf 1269787)) (lf 12685058227) (lf 53332555767837) (lf 3391835)) (node (lf 18144022470673) (lf 106115557138589) (lf 7584161865) (lf 15436218384)) (node (lf 100617059377319) (lf 14564270217) (lf 133605898215603) (lf 1491107)))) (node (node (node (node (lf 2617434119) (lf 1982627) (lf 2617434119) (lf 2617434119)) (lf 12416589993) (lf 7315628109) (lf 7852597337)) (node (node (lf 114908697059465) (lf 1884355) (lf 114908697059465) (lf 114908697059465)) (lf 35737416622121) (lf 118761685926086) (lf 3309867)) (node (lf 102815008776331) (lf 4362543145) (lf 9298167940976811344076) (lf 3391851)) (node (lf 88521357631633) (lf 12953460897) (lf 129758144512170) (lf 15436283928))) (node (node (node (lf 110512261177481) (lf 138550143057966) (lf 110512261177481) (lf 110512261177481)) (lf 102816082665643) (lf 183623408467982) (lf 2072817)) (node (node (lf 5570224147) (lf 1982678) (lf 5570224147) (lf 5570224147)) (lf 132503030849705) (lf 119311441666201) (lf 3522875)) (node (lf 121506572230797) (lf 1414162721943142426) (lf 15101272273) (lf 3375481)) (node (lf 123705863905425) (lf 1745091) (lf 139104127639725) (lf 123155772080156))) (node (node (node (lf 13624369291) (lf 12482797626) (lf 13624369291) (lf 13624369291)) (lf 4094009387) (lf 132505178546321) (lf 3514795)) (node (node (lf 101715094446217) (lf 1884261) (lf 101715094446217) (lf 101715094446217)) (lf 837769598330101922) (lf 120960977617050) (lf 3342663)) (node (lf 1288047087694594070) (lf 68723570860061) (lf 1908965) (lf 10939924496)) (node (lf 1417379) (lf 1646665) (lf 1657386792259289136) (lf 119857371365406))) (node (node (node (lf 2080497671) (lf 123158187999296) (lf 2080497671) (lf 2080497671)) (lf 8707709976289488486540) (lf 5973385299) (lf 3408159)) (node (node (lf 50029859676187) (lf 16242311280) (lf 50029859676187) (lf 50029859676187)) (lf 12416622741) (lf 123709890978005) (lf 3318163)) (node (lf 35736342749209) (lf 9298023808194401697964) (lf 132506789404841) (lf 138548129792016)) (node (lf 127005875314855) (lf 7181393995) (lf 133605831098546) (lf 1335363))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 14631067738) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 127005875298439) (lf 129206375243915) (lf 139104664576213)) (node (node (lf 87420906365063) (lf 16241918016) (lf 87420906365063) (lf 87420906365063)) (lf 1360113478899384334) (lf 14832804051) (lf 3178789)) (node (lf 50029859659787) (lf 9002857885867424759956) (lf 121510733455517) (lf 3490145)) (node (lf 18143888220177) (lf 35737953509409) (lf 1080992018976014504) (lf 95667712540696))) (node (node (node (lf 11208351879) (lf 11677491246) (lf 11208351879) (lf 11208351879)) (lf 15637749897) (lf 13758980237) (lf 1711436585663037500)) (node (node (lf 114910844559497) (lf 1982531) (lf 114910844559497) (lf 114910844559497)) (lf 62126769446957) (lf 14430126278) (lf 3457327)) (node (lf 981871590655615114) (lf 106115288719513) (lf 9298167940976408625308) (lf 3309933)) (node (lf 123705863954585) (lf 680003) (lf 62129722712109) (lf 86871887822876))) (node (node (node (lf 1812062219) (lf 1753270) (lf 1812062219) (lf 1812062219)) (lf 129204227498123) (lf 7584096337) (lf 1843393)) (node (node (lf 99516339658901) (lf 15436824666) (lf 99516339658901) (lf 99516339658901)) (lf 106114751733905) (lf 1794139) (lf 3473729)) (node (lf 121506572181645) (lf 103366643826858) (lf 1594329250314862626) (lf 3375485)) (node (lf 352291) (lf 1876173) (lf 9298240007368016167116) (lf 16241623068))) (node (node (node (lf 95118293049483) (lf 12483076154) (lf 95118293049483) (lf 95118293049483)) (lf 7315234829) (lf 1080987069898653840) (lf 3277077)) (node (node (lf 119309428007049) (lf 16108003440) (lf 119309428007049) (lf 119309428007049)) (lf 4094074931) (lf 53332555817045) (lf 3490127)) (node (lf 87971601793166) (lf 106115557187757) (lf 127008828350631) (lf 9664225296)) (node (lf 1482925) (lf 14564270279) (lf 16175145169) (lf 128653464518686)))) (node (node (node (node (lf 1335435) (lf 1884195) (lf 1335435) (lf 1335435)) (lf 3288670247) (lf 1053954476615417994) (lf 1135041811574325428)) (node (node (lf 96217938911367) (lf 14630469699) (lf 96217938911367) (lf 96217938911367)) (lf 96768768688294) (lf 16443449557) (lf 3309861)) (node (lf 85231410240267290920763402) (lf 12349530290) (lf 139103322218709) (lf 3195235)) (node (lf 53328528777233) (lf 1441187618644951072) (lf 1630362445917470762) (lf 10201096216))) (node (node (node (lf 9740205152083120300038) (lf 123156980039726) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 58827026571307) (lf 15906611405) (lf 16980549853)) (node (node (lf 7674638256168252850316) (lf 14631485530) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 62126769446929) (lf 6510288969) (lf 3162419)) (node (lf 1286173) (lf 864792845495992488) (lf 1585320401323098192) (lf 3408241)) (node (lf 88521223381137) (lf 1728707) (lf 110016382146554406048989228) (lf 12215091228))) (node (node (node (lf 10403029131) (lf 1876150) (lf 10403029131) (lf 10403029131)) (lf 129205167022219) (lf 62128917192777) (lf 3195139)) (node (node (lf 17044108140563) (lf 138553095848026) (lf 17044108140563) (lf 17044108140563)) (lf 8855301943827363070096) (lf 1558296054712582170) (lf 3178821)) (node (lf 8117288054694580748428) (lf 1548349) (lf 8929278099347788546210) (lf 3506557)) (node (lf 1400995) (lf 1468213065706651654) (lf 1974385) (lf 95668115193886))) (node (node (node (lf 774704907479523466) (lf 131953878499386) (lf 774704907479523466) (lf 774704907479523466)) (lf 15906218155) (lf 120410953392339) (lf 3522841)) (node (node (lf 972878684850651272) (lf 15705358442) (lf 972878684850651272) (lf 972878684850651272)) (lf 4094074901) (lf 68725718605909) (lf 3293523)) (node (lf 10671571086) (lf 103916399599773) (lf 127558852591782) (lf 123154966773776)) (node (lf 1368103) (lf 15638077641) (lf 134706483716307) (lf 11677319203)))) (node (node (node (node (lf 1543626759) (lf 16107044899) (lf 1543626759) (lf 1543626759)) (lf 12416524455) (lf 6241755211) (lf 860249)) (node (node (lf 82209907429036952849072136) (lf 1876035) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 1450033) (lf 16443416725) (lf 3309863)) (node (lf 102814874558603) (lf 35737953542169) (lf 139103322218653) (lf 3309929)) (node (lf 53330676293657) (lf 12953559201) (lf 130307900137643) (lf 123155503644696))) (node (node (node (lf 110511187370119) (lf 128654538260526) (lf 110511187370119) (lf 110511187370119)) (lf 58827831861259) (lf 183623811153990) (lf 16980353213)) (node (node (lf 5570207763) (lf 1884374) (lf 5570207763) (lf 5570207763)) (lf 132503030849709) (lf 119311441764505) (lf 3391803)) (node (lf 86322065875085) (lf 1414163272303001642) (lf 15101305049) (lf 3539313)) (node (lf 123705863938193) (lf 11953940565911115726914) (lf 132507057873101) (lf 13087506460))) (node (node (node (lf 11476787339) (lf 1982646) (lf 11476787339) (lf 11476787339)) (lf 8633913991695749628042) (lf 132505178579089) (lf 3326211)) (node (node (lf 48932092846101) (lf 131956428636256) (lf 48932092846101) (lf 48932092846101)) (lf 133602945179827) (lf 121510733373595) (lf 3342661)) (node (lf 8117414157133615890572) (lf 68723839311931) (lf 893029) (lf 85771570872336)) (node (lf 434221) (lf 127008023044231) (lf 1657386792527921232) (lf 10603749406))) (node (node (node (lf 2080514063) (lf 13087801408) (lf 2080514063) (lf 2080514063)) (lf 12684992653) (lf 981902380739748034) (lf 3490077)) (node (node (lf 17044376608787) (lf 131957099724906) (lf 17044376608787) (lf 17044376608787)) (lf 12148170901) (lf 68725987057741) (lf 3473755)) (node (lf 35736342749213) (lf 106115557073053) (lf 7584161833) (lf 128652524994576)) (node (lf 96218610196615) (lf 15638012041) (lf 134156727894226) (lf 12482723875)))) (node (node (node (node (lf 4764917767) (lf 16912769148) (lf 4764917767) (lf 4764917767)) (lf 11879653513) (lf 7315496973) (lf 7047159865)) (node (node (lf 114910844559503) (lf 15704342595) (lf 114910844559503) (lf 114910844559503)) (lf 62125695688745) (lf 118761685926086) (lf 3326251)) (node (lf 120407194820747) (lf 4362543129) (lf 8265136760400524181660) (lf 3457387)) (node (lf 106113677910173) (lf 869298094524989600) (lf 129758144315562) (lf 128653061865496))) (node (node (node (lf 900812294115631238) (lf 12483739706) (lf 900812294115631238) (lf 900812294115631238)) (lf 96218878664843) (lf 1712209) (lf 2072801)) (node (node (lf 3422773267) (lf 16913186940) (lf 3422773267) (lf 3422773267)) (lf 106114751783057) (lf 123709622493337) (lf 3350935)) (node (lf 121508719730843) (lf 103916399648939) (lf 15101272225) (lf 3424633)) (node (lf 8265006124671624773784) (lf 1679561) (lf 130307900154029) (lf 15369207836))) (node (node (node (lf 13624500363) (lf 13087752250) (lf 13624500363) (lf 13624500363)) (lf 7315234859) (lf 132506252353681) (lf 3547567)) (node (node (lf 119307280490633) (lf 1884389) (lf 119307280490633) (lf 119307280490633)) (lf 1089971177462849698) (lf 120960977551514) (lf 3342667)) (node (lf 1288047087694594062) (lf 68723839311925) (lf 1941733) (lf 95667175669776)) (node (lf 1482915) (lf 7047028807) (lf 16175177961) (lf 123155906297886))) (node (node (node (lf 3154239495) (lf 15369502784) (lf 3154239495) (lf 3154239495)) (lf 1433647) (lf 7852433491) (lf 3440927)) (node (node (lf 50031738724379) (lf 138554572243056) (lf 50031738724379) (lf 50031738724379)) (lf 16443187381) (lf 123709890977997) (lf 3375457)) (node (lf 53328528793625) (lf 9298010295745849426076) (lf 128108608430249) (lf 85772107743256)) (node (lf 127004935774343) (lf 7181262859) (lf 2007157) (lf 1597603))))) (node (node (node (node (node (lf 1138823) (lf 15033720928) (lf 1138823) (lf 1138823)) (lf 6715398561535624495238) (lf 129207314768011) (lf 139104664576181)) (node (node (lf 96216999387271) (lf 138551351017536) (lf 96216999387271) (lf 96216999387271)) (lf 1360112928808026126) (lf 16443416787) (lf 3195173)) (node (lf 50031738740763) (lf 101717107957927) (lf 139103053766861) (lf 3514795)) (node (lf 35736342732825) (lf 1441187618913452080) (lf 1925227) (lf 12215058456))) (node (node (node (lf 13355835527) (lf 13087653934) (lf 13355835527) (lf 13355835527)) (lf 8560118009301034123400) (lf 14832771277) (lf 1711436585662906428)) (node (node (lf 6493974569610265067656) (lf 1982659) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 62125695672337) (lf 1777753) (lf 3506479)) (node (lf 981886983952629915) (lf 101717107875993) (lf 1843297) (lf 3342701)) (node (lf 106113677910161) (lf 811075) (lf 68726792478765) (lf 10469269532))) (node (node (node (lf 2885902347) (lf 14631223386) (lf 2885902347) (lf 2885902347)) (lf 102816082649227) (lf 6510223377) (lf 138554573062336)) (node (node (lf 117108525703317) (lf 128657491050586) (lf 117108525703317) (lf 117108525703317)) (lf 132503030800529) (lf 1558296054712647754) (lf 3506497)) (node (lf 121508719730837) (lf 103366643826842) (lf 133606435250403) (lf 3391869)) (node (lf 417827) (lf 1876181) (lf 9298240007368016167084) (lf 138548935098396))) (node (node (node (lf 95118293082253) (lf 15369453626) (lf 95118293082253) (lf 95118293082253)) (lf 11879686315) (lf 1080987069898621072) (lf 3162391)) (node (node (lf 828750302635262088) (lf 1982565) (lf 828750302635262088) (lf 828750302635262088)) (lf 4094107701) (lf 53332555817037) (lf 3539279)) (node (lf 10738720922) (lf 106115557187741) (lf 127558852821190) (lf 13087408144)) (node (lf 1876141) (lf 15638012103) (lf 16175145137) (lf 131951999451166)))) (node (node (node (node (lf 1597579) (lf 1884323) (lf 1597579) (lf 1597579)) (lf 3825541159) (lf 1053962173196812426) (lf 958569)) (node (node (lf 711647915559436422) (lf 14631329882) (lf 711647915559436422) (lf 711647915559436422)) (lf 96768768688270) (lf 14564368533) (lf 3326245)) (node (lf 87421711769739) (lf 12349530278) (lf 123709890928797) (lf 3228003)) (node (lf 53330676293661) (lf 11806208974138999439392) (lf 1630362445917274154) (lf 13087473688))) (node (node (node (lf 84122371432583) (lf 11677769774) (lf 84122371432583) (lf 84122371432583)) (lf 58827831877675) (lf 14832738445) (lf 16980549821)) (node (node (lf 7674638256168252850312) (lf 15034138720) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 91882494582086001678942224) (lf 53332287234073) (lf 3309875)) (node (lf 85837127663781805736280084) (lf 864792845361676440) (lf 1585320401323098144) (lf 3457393)) (node (lf 106113677893785) (lf 1859779) (lf 110016824868412175078228012) (lf 102265050841116))) (node (node (node (lf 11476770955) (lf 1884342) (lf 11476770955) (lf 11476770955)) (lf 6862972516324592599178) (lf 62128917192721) (lf 3227907)) (node (node (lf 17044108140551) (lf 15369764960) (lf 17044108140551) (lf 17044108140551)) (lf 1466419) (lf 1558295504352788506) (lf 3195205)) (node (lf 8117414157133615939732) (lf 35738222026805) (lf 1876069) (lf 3539325)) (node (lf 1466531) (lf 127008023060679) (lf 62129722695761) (lf 12215107614))) (node (node (node (lf 1171471) (lf 16241868858) (lf 1171471) (lf 1171471)) (lf 12685025453) (lf 133605092925651) (lf 3244315)) (node (node (lf 972878685320454280) (lf 16108011632) (lf 972878685320454280) (lf 972878685320454280)) (lf 93091568025198314593337364) (lf 68725718605853) (lf 3342675)) (node (lf 1318945) (lf 139100906021037) (lf 127008761233574) (lf 9664503824)) (node (lf 25841275035655) (lf 14027399305) (lf 134706483716275) (lf 11678277678)))) (node (node (node (node (lf 2617368583) (lf 16107462768) (lf 2617368583) (lf 2617368583)) (lf 11342766217) (lf 6241787981) (lf 860217)) (node (node (lf 79724190736521) (lf 1876163) (lf 79724190736521) (lf 79724190736521)) (lf 35737416622125) (lf 9003002018649834406036) (lf 3326247)) (node (lf 120407060603019) (lf 4362543157) (lf 139103053717661) (lf 3342697)) (node (lf 53330676293649) (lf 12953526449) (lf 129207851638955) (lf 10201374744))) (node (node (node (lf 92919001391241) (lf 131953073193006) (lf 92919001391241) (lf 92919001391241)) (lf 90067113590792198824411146) (lf 183623811153934) (lf 139104664395965)) (node (node (lf 1812127763) (lf 15705227370) (lf 1812127763) (lf 1812127763)) (lf 106114751783081) (lf 123709622509769) (lf 3473723)) (node (lf 103914386186389) (lf 1414163272303001626) (lf 15101305041) (lf 3178869)) (node (lf 123708011454621) (lf 1646787) (lf 132507057873069) (lf 14362574876))) (node (node (node (lf 13624270987) (lf 16912924796) (lf 13624270987) (lf 13624270987)) (lf 1417261) (lf 132506252353737) (lf 3350935)) (node (node (lf 84628054252200188107194376) (lf 16242180192) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 133603213615283) (lf 120410684874907) (lf 3162439)) (node (lf 1302559) (lf 68723570860085) (lf 958565) (lf 86871082516496)) (node (lf 10773348927599370633250) (lf 963880284776317062) (lf 1657386792527921200) (lf 13087522846))) (node (node (node (lf 3154255887) (lf 14362869824) (lf 3154255887) (lf 3154255887)) (lf 15906349229) (lf 1089990970819895490) (lf 3522845)) (node (node (lf 17044376608779) (lf 16242262122) (lf 17044376608779) (lf 17044376608779)) (lf 16443154611) (lf 53332555702301) (lf 3490139)) (node (lf 53328528793629) (lf 139100905971869) (lf 13282160193960214593576) (lf 131951059927056)) (node (lf 127005338443943) (lf 8560262142083443769480) (lf 134156727894194) (lf 12483584058)))) (node (node (node (node (lf 9597689991) (lf 12215238702) (lf 9597689991) (lf 9597689991)) (lf 15637815465) (lf 14027432139) (lf 1693417238545760312)) (node (node (lf 97316510998665) (lf 15705071722) (lf 97316510998665) (lf 97316510998665)) (lf 35737416622097) (lf 14497276114) (lf 3359023)) (node (lf 120409073901723) (lf 106115288719541) (lf 9298167940976811344028) (lf 3506539)) (node (lf 123705863954589) (lf 1597507) (lf 129207784521898) (lf 131951596797976))) (node (node (node (lf 900812294652502150) (lf 12886392896) (lf 900812294652502150) (lf 900812294652502150)) (lf 129204361732267) (lf 6510223437) (lf 2072769)) (node (node (lf 5570256915) (lf 123159932829786) (lf 5570256915) (lf 5570256915)) (lf 132503030849681) (lf 123709622395033) (lf 3375425)) (node (lf 121506840682637) (lf 103916399648923) (lf 1013430876934635680) (lf 3449251)) (node (lf 8265006124671624741008) (lf 1745097) (lf 139104396091597) (lf 15436316700))) (node (node (node (lf 7453250302387237781643) (lf 14362820666) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 4094042157) (lf 1080987069898653896) (lf 3383707)) (node (node (lf 119309428007061) (lf 15704342629) (lf 119309428007061) (lf 119309428007061)) (lf 1089973376486105250) (lf 990912328639266970) (lf 3359055)) (node (lf 1288047087694561294) (lf 68723839311917) (lf 2007269) (lf 12214992912)) (node (lf 1417385) (lf 4899528713) (lf 132507057856721) (lf 10604027934))) (node (node (node (lf 3154370575) (lf 15436611648) (lf 3154370575) (lf 3154370575)) (lf 26941189349391) (lf 5973385237) (lf 3473695)) (node (node (lf 32437673615379) (lf 16913416316) (lf 32437673615379) (lf 32437673615379)) (lf 12685058197) (lf 139103322218715) (lf 3408225)) (node (lf 35736342749201) (lf 9298023808193998979228) (lf 1080992019110461640) (lf 86871619387416)) (node (lf 100617059360903) (lf 99740291233316286277107722) (lf 8389566549) (lf 1753123))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x20b2480c4730935 0x16ba481c76d0546 0xab441145af8aaa 0xa843b149058546) (w 0x10d2482c9050eba 0xfac1e44907888a 0x19e63a886789213 0x12c43cd490b8d7e)) (q (w 0x243e3a886be921b 0x244646a84b10f3d 0x1b22489c10702b5 0x24561c686c98cba) (w 0x1b1a486c90d11a1 0x245e340838d0cb6 0x218a39ec73f0e79 0xfac261473f820e))) (q (q (w 0x246e2a385669233 0x1a7a48ec4bb0791 0x19e437e491f8ea2 0x1aca491c15f1243) (w 0x249e37e89258ea2 0x24a6477844f0ee5 0xc3234fc90f0d3d 0x8642c2492b8626)) (q (w 0x24be20f8908925b 0x1a0a498c7510e55 0x92414946838cba 0x24d611483489267) (w 0x1caa49bc2d90619 0xa841c64939923e 0x232427587c29277 0x1a94398867e927b)))) (q (q (q (w 0x25061a987c2927f 0x250e1c483530f71 0x25163e682490fa1 0x214a4a3c10702b9) (w 0xc2a4a4c8ef03f6 0x252e0fd856d0446 0x1db24a6c2310505 0x176a4a7c18302fe)) (q (w 0x1cac1c685330c3a 0x15b230ec6bf0dfa 0x73c00849518406 0x25560d4816a92a7) (w 0x255e46585471189 0xb4434287410d59 0x12342fa46ad83ae 0x256e2378959893e))) (q (q (w 0x18324aec355070d 0xd5c312495f85fa 0x15d42eb49618c02 0x8401f4963853a) (w 0xf8c1f584a292cb 0x25a602b859c92cf 0xad42db896b851e 0x24fc0ae496d847e)) (q (w 0x25c617882da92df 0xcd44b9c9250d7d 0x25d60c183550712 0x15a24bbc39902d5) (w 0x242c0af49798402 0xca40f5497b8716 0x1d1c3a486fe92fb 0x26061b8834692ff))))) (q (q (q (q (w 0x424c1c1670f99 0x424c2c88b1002 0x207c42187f30116 0x26263838704930f) (w 0x2636298898b8d8e 0x1cc4371498f8716 0x1b9638386e48dc7 0xa1421c89918d4e)) (q (w 0x265649085309327 0x265e3a387490d81 0x1bc24ccc1170021 0x267637e899b8ea2) (w 0x1ad24cfc65b0d71 0x268e33d89a18e92 0x21824cfc99f0ded 0x266642e87f71332))) (q (q (w 0x201644788050021 0x26664cc8119022a 0x424d2c99b0e89 0x424d3c81d1156) (w 0x423fcc8750ff2 0x42403c8071126 0x1a2a3fbc85d0fee 0x30c0eb86650e52)) (q (w 0xed432b86d48187 0x14341e446658d1e 0xcac4be450d8a22 0x247625a891c8a23) (w 0x1a924bec98b0715 0x1b1414286a58cb2 0x26ae00781229353 0x1362405c80b0021)))) (q (q (q (w 0xcda4d6c3ab075a 0x1fcc00849af859e 0x197435447f39086 0x26c611e828e8d53) (w 0xf224d9c2010621 0x1d243a349b58a0e 0x196e32d8680936f 0x1a06459880103d5)) (q (w 0x7aa400c6cd0769 0x211240ec8eb103a 0x195c34749b98972 0xba436a865783ae) (w 0x22c0b4468f876a 0x26f62af85f69377 0x1641a249bf8ab2 0x1541a549c1868e))) (q (q (w 0x271648f86fc9387 0x73c18849c7850a 0x46c40249c98396 0x92414649cb823e) (w 0x273e045816c939b 0xeb425249d18236 0x9242ce49d38752 0x275e2a3859a93ab)) (q (w 0xa424ecc9a90715 0x1d4436f49db8402 0x10e44efc6fd13bb 0x278e3a486f293c3) (w 0x19fa4f2c5470bf5 0x15ec2b649e78dc6 0x4dc06549e983ee 0x27b6100856c93d7)))))) (q (q (q (q (q (w 0x1f1a4f7c2010525 0x1efa4f8c35506a6 0x27d643489f386a6 0x27de3e2835310dd) (w 0x27e63d583611075 0x424fdc91702bd 0x424fec7ef104e 0x27fe4e989c99392)) (q (w 0x22fa500c2f50195 0x17d2501c7bb01f6 0xa3a502c5590abe 0x72c1044a07848e) (w 0x1f8c07c87be8413 0xb4c1a24a0990d2 0x19643974a0b86c6 0x16c2ce854c941b))) (q (q (w 0x13bc45f4a0f801e 0x1672508c7bb11b2 0x172a509c26904ee 0x1c6250ac55d0852) (w 0x8c419c4a178ea2 0xa7c1c64a1986b6 0x28764d4838c9437 0x29a50fc9390bad)) (q (w 0x1c62510c04f00aa 0x288e2c685d71262 0x1c62512c19902cd 0x7941964719921e) (w 0xeb424e490f83be 0x265c1c4449d8752 0x28a611183f6944f 0xd1a515c55d0b91)))) (q (q (q (w 0x59a516c2f105f2 0x25cc19b4a2f833a 0x1d043244a318712 0x75c00286851467) (w 0x28de1168233146b 0x47c4e580850ed5 0x28e611882869397 0x28ee141869f0715)) (q (w 0x192632586490009 0x94a325c9b70e59 0x1d243504a3d84ce 0xce2520c6b5147f) (w 0x197435d497392e6 0x7442ac854a8cbb 0x1aee49287448a97 0x290e02c805b0b3d))) (q (q (w 0x291611485a10b35 0x291e02a80570b3d 0x1b7a524c5b30b35 0x196436246df9262) (w 0x17641c686598e5e 0x24c615182808e5f 0x292e02c805502d1 0x1c724dac5031369)) (q (w 0x293e35b8a4d8e62 0x2946134826f051d 0x163a529c213051d 0x293c19c4a558462) (w 0x1d2438d4a4f8b1e 0x24e649c828294af 0x138238dca3f0e35 0x1ba251fc3ab075a))))) (q (q (q (q (w 0x1dda374c6cd0e82 0xa8452cc837053e 0x241452c4a5b84fa 0x29762d1862894b3) (w 0x176252fc47309c1 0x287c1424a618b46 0x298e27e83c8943f 0x5a2532c35b0f61)) (q (w 0x1292533c28f00b2 0x122c1e44a698052 0x109c4b3849f14d7 0x29be0f282cc94db) (w 0x29c625984b70791 0x59a539c2cf0621 0x77c1974a758a7a 0x29e62ce888094ef))) (q (q (w 0x298a53dc4850791 0x1d243704a7d89f6 0x92c14946b58d6a 0x2a0649c85d894ff) (w 0x2a0e18682150411 0x1e0c0084a858622 0x1d1431447838f1e 0x28cc366465f8cbe)) (q (w 0x1832366c3b5000a 0x4231bc6370602 0x115c1e441d983b2 0x28ce040816888af) (w 0xd2a543c2d90621 0xd941a44a8985b2 0x199633281d69517 0x2a3604081a902d1)))) (q (q (q (w 0xf5a2a4c5590a91 0x25f42974a8f87ca 0x147c1e1852092fb 0x148622785328a3f) (w 0x127a548c7070e65 0x24742514a9388e6 0x2a5e24885f4952b 0x2a6625283e5093d)) (q (w 0x120420e82650cc9 0x189c31483170636 0x1d141c4812f0262 0x14ba132c6bf0ce2) (w 0x108426d441d9242 0xb642fd467189c2 0x2a762b2854a9537 0xce254fc7490cf5))) (q (q (w 0x16c2064aa19346 0xe22551c4db09b2 0x17c43054aa586c2 0x10b42e445f185ee) (w 0x182e32f86f08b93 0x277c296465f898e 0x162a378c445086e 0xfa401f4aa78b46)) (q (w 0x2aae1108aa98046 0xf22379ca9f0de5 0x115a25ec4bf097a 0x3ec266445188a2) (w 0x174206445787f6 0x46433884e10692 0x1c7439886f4897f 0x1cc62c884c70e3b))))))) (q (q (q (q (q (q (w 0x8f40f54a9f87f6 0x2ab610181f70022 0x2abe17b83010689 0x574490c9210a65) (w 0x2ace03a84471563 0x2c4056801f007d 0x2ade27484cc956b 0xdfa529ca530525)) (q (w 0x14ba55cc6450c7a 0x2af62658abb933a 0x5aa55fc5b90b31 0x2a443824ac18342) (w 0x2b0e15485d69523 0x1762562c2d90bed 0x15d45614ac7888a 0x2b2622285309587))) (q (q (w 0x18240f585b70b09 0x2040d081629597 0x14cc4ef8434959b 0x2486490815a959f) (w 0x2a22568c4450ba9 0x15ec2b44ad3849a 0x14ca56bc1fb15ab 0xc9c1874ad98882)) (q (w 0xed256ec1f915b7 0xbc07346d58daa 0x172c0fe8ad495bf 0xa42b441fd83d6) (w 0x77c565856715ab 0x17d4304860503fa 0x18a2570c3c30a8e 0x5bc0b34ae3932e)))) (q (q (q (w 0x2b9e126895295cb 0x2ba638486c91549 0x14ba575c16f02d1 0xd6c19b4ae995d2) (w 0x1754548852c95db 0x2bc61a1824e95df 0x127a579c6df0ba9 0x151c4ac4af5891a)) (q (w 0xf5c2b349599066 0x151c0ef8acb15ef 0x7ac2bd8af69597 0x209c4ac8acb0b96) (w 0x1fbc4188ae10786 0x151c2fa86050c12 0xa418749599066 0x2b8602c8af09597))) (q (q (w 0x17d42fd82f70c19 0x20cc57bc54715e3 0x20c44ac83c90b72 0x26742984959904e) (w 0x2bee10d830e95f3 0x167a57ec3230615 0x7ec2b44aff849e 0x167c57084dc9603)) (q (w 0xf24211842d0b7a 0xed2570c54708e2 0x183c31146d18da2 0x1c14383874d1607) (w 0x13a42228aef0a5a 0x5bc07547059076 0x1d1c3a486ff0a62 0x257c30683030c46))))) (q (q (q (q (w 0x192c31147478bfa 0x2c1630a86110baa 0x15a416a83d5040d 0x2c1e2c281eb0ace) (w 0x7ec584cae705b5 0x151c2b3856907aa 0xc3c5844b0b83c2 0x2c2c10c856f07aa)) (q (w 0x2c1c0f086470a22 0x1e1422287470bee 0x1c1425388290962 0x16f42cf883b09d2) (w 0x1fbc1e484230b72 0x151c2d088271062 0x144629388371066 0x159c2b4802907ad))) (q (q (w 0x1d1e0ef85850e0b 0x20a2583c6fd0a59 0x25642888b0988de 0x159c496856e8a23) (w 0x2c2e2b885d4925b 0x144441584731051 0x184c312451192b2 0x1afc3a28389161b)) (q (w 0x41c19c86b30ea2 0x5b441187cd06aa 0x164322816f1042 0x14fc1148055049a) (w 0x10b4214859f1076 0xf2400884230b72 0x1fbc237849907aa 0x25642d088271062)))) (q (q (q (w 0xc041a346b38a8e 0x256441384748ea3 0x144441686b3098a 0x20cc4188547125a) (w 0x1d1c31e85ca961f 0x1acc4138b0f0786 0x151c4968511105a 0x2b52288c8331062)) (q (w 0x1640f080110b0a 0x17dc2cf84dd0c1a 0x2b8421185b9085a 0x144441584710792) (w 0x209c41887ef125a 0x1446419854712b2 0x15ba359c40b15fd 0x1acc00383d7040e))) (q (q (w 0x15ec0f582d505ae 0x121c2fb85470e0a 0x16d41e4847108de 0x20c43f785110b6e) (w 0x20cc2a38959104e 0x1ace083833a8a23 0x13623a3c02f0151 0x16024acc40109fa)) (q (w 0x41c26645818432 0x1b4e36983b495c3 0x43c0b580850021 0x260c3e687ab0eba) (w 0x5bc0c1818f032e 0x14c24c1c8270fde 0x2c3e21b8aff93be 0x111c0c08b1180ea)))))) (q (q (q (q (q (w 0x1ba637483b49627 0x1bda58ac9e10a65 0x48427046f78e0e 0x125e0638496962f) (w 0x102a58cc4b3093d 0x2c6e2cd859900ba 0x93a58ec367068d 0x20a258fc33d04d2)) (q (w 0x17d42468b21893e 0x42591c8330a8e 0x1fbc496882907aa 0x2bc23f7c8271062) (w 0x20c459187ef0c76 0x275c2a3859900ba 0x5723f7c5111066 0xa41884b2580ea))) (q (q (w 0x2ca61e58438964f 0x25922a5c3af0a95 0xea454e4965842e 0x15260e88548953b) (w 0x81a16fc1cf05bd 0xeb423a42078396 0x15360e8854c88eb 0xb721ebc3a907ad)) (q (w 0xeb423b42dd839e 0x93e0e6824e88ef 0x942129c1cd04a5 0xeac2054251839a) (w 0xf661d483d88817 0x257a16dc1cf05b5 0x157c306495f8abe 0x9560e682548c1b)))) (q (q (q (w 0x1022206c3ab0819 0xeac20744098756 0x24be1d5892e881f 0x16122bfc55b0afd) (w 0x15742e545858ab6 0x17162ae85c48b97 0x160a2e3c55d0b8d 0x73c4b845838ab6)) (q (w 0x29661c08a5892e3 0x2a3a51ec1cd1479 0x157c2f84a8f8752 0x18de24886368be3) (w 0x8e20e7c1cf163d 0x154c2bb4239838a 0x15de2ab86028aa7 0xffa1e6c3a10799))) (q (q (w 0x71c16843ff8746 0x16c62aa85b085a3 0x11aa2d6c5550b59 0x71411b446b874a) (w 0x7c60e181f0846f 0x150a2a2c1c90a89 0x22c53f45438392 0x1ab60e386ac8c07)) (q (w 0x2ab2536c9d314d9 0x7445074a7f839a 0x28de0e28a36941f 0x120fec00903f9) (w 0x195400246538ca6 0x193632680048cab 0x12327c64f0009 0x1a140eb40058ca2))))) (q (q (q (q (w 0x1a1634381d68ca3 0x75a343c68903ad 0x1a340eb46898d16 0xbbe35882ee83af) (w 0x19ca1dac6cf0769 0x1c1c33a46738e92 0x198e36586628ceb 0x19da336c6cb0cd9)) (q (w 0x1d0438546778d96 0x1a363a086d68d17 0x1a42333c7410ccd 0x1d0c38646918e82) (w 0x19363a1864c8d63 0xed2342c7430d09 0x1ce438743b58e86 0x193e39c864e8d97))) (q (q (w 0x1b42343c7390d0d 0x1ca400246cf8e72 0x1a263948688800b 0x194a368c6fb0dd9) (w 0x1bec36946538df6 0x1a5e35e86968da7 0x195234ec6bd0d39 0x72c00846558d7a)) (q (w 0x7760ee80108397 0x420e8c1d10021 0x76c00841cd839a 0x1af63fd801083b7) (w 0x4236bc7cb0021 0x206c00846ed901e 0x1c1e40b80108df7 0x42385c7a90021)))) (q (q (q (w 0x1d6c008470d9026 0x2600481ea8023 0x7aa006c00d03d5 0xe9c2a241eb8ffa) (w 0x150e1d385428a8b 0x150a2a2c5510a89 0x225c40545438aa2 0x1ca61d785488e1f)) (q (w 0x17c22a6c5590a99 0x157c31b45f1890e 0x7461d781d08c6f 0x7aa35ec39f0d79) (w 0x1f5c36b41eb912e 0x1bb644d86ec8daf 0x1c1a37dc8a70df5 0x1ed438547079146))) (q (q (w 0x1c3644f870c8e17 0x283a008c7670021 0x604559473980b2 0x7f62ae81fc8e83) (w 0x1741e484710815 0x1d2610282da8e87 0x1d6e4a983d508e9 0x16142b480290395)) (q (w 0x1d6c2fb860d03c2 0x100431e8641125a 0x20c441387430786 0x16644eb805d0fde) (w 0x1d0e41985110a8e 0xcda3b3c9e30dc1 0x3f457647a99342 0x1fee35d86248f97)))))))) (q (q (q (q (q (q (q (w 0x254a3fec0250621 0x133a405c00d0012 0xc741c6480f87f6 0x205e02c82509027) (w 0xd2c1a3826904a1 0x225e199858e9037 0x226e1c586590bb1 0x227e03a86f302b9)) (q (w 0x283e16886530d5d 0x2a5a3d4c7a90cf5 0x121c2fd4a97890a 0x279c0ae4aad8bee) (w 0x133a559c43b13cf 0x12cc4144aed8de6 0x20c41e48b091642 0xd7c32b4b09904e))) (q (q (w 0x18a44d284cc963f 0x2c861ad84ef01fa 0x1992595c3cb1259 0x115a596c5750ae6) (w 0x15044964b2f89de 0x285c21a858b0796 0x24142ec872b13ba 0x162a598c43d08a6)) (q (w 0x1d145788a170a82 0x27e432f862908d2 0xf0c41884e30a26 0x182c22b4b338c42) (w 0x18843d589f909de 0xc74224872e8c17 0x6d43c2875d120a 0x1cbe0b788230362)))) (q (q (q (w 0x6a436489050715 0x13bc31487cd0e9e 0x1cbc3d589f90c16 0x2cc4599853f02de) (w 0x190441188370b46 0x20cc41883fb0c8a 0x18843a188351612 0x1cbe2a085fa8c17)) (q (w 0x9423aec205061d 0x192c3124b3180aa 0xc740c38aa49667 0x1b2441484b90f0a) (w 0x13bc1b086290e9e 0x2b1259ac6451046 0x18942a0881f0bfa 0x1b0450b89b7154e))) (q (q (w 0x2cde2d183890d7e 0x103c136826b0865 0xb641a289c104a2 0x20d42628b37069a) (w 0x33403c8a0e966f 0x57419b8961002a 0x19e449289b702b6 0xd541c486bf0d82)) (q (w 0x207c59b8821020e 0x168c3f6882502f6 0x20d41fd831d106e 0x2a9c38e84ce941f) (w 0x24b4252854108d2 0x3cc08789fd07aa 0xfec41b883114ea 0x2cde3a188351066))))) (q (q (q (q (w 0x2ce61a680f302a1 0x1e1459b8a0f0f99 0x2cd43d588290972 0x191429d85351046) (w 0x20dc2d1860b1612 0x27f2305c743106a 0x17e2507c00d0012 0x19043054b3588d2)) (q (w 0x2cde22485d88c17 0x1d44f3c9e7086d 0x1d422489e69677 0xb3c234872e967b) (w 0x182c31e883a8e5f 0x2cfe1fd88348c17 0x227e1fd889f0999 0x2d062d183fb1641))) (q (q (w 0x2c825a1c2cf1255 0x295c2c54b458b46 0xd5408c8820968f 0x2d2655283890f56) (w 0x5ec3d581130f99 0x2d2618e8b49030e 0x1e145a5c4b9093d 0x162c39086c91692)) (q (w 0x136457883f90a82 0x168c41484730ce2 0x1904411883b106e 0x20d441886450c7a) (w 0x20ac27e83c30e86 0x1292305cb090c16 0xf2c21a474387aa 0x2d2636483889613)))) (q (q (q (w 0x197a5a3cb470dc1 0x10ea5a6c5a307f6 0xfec2634b4f8dc6 0x56c485838896a3) (w 0x2d5613685ca96a7 0x940e54b578b3e 0x2d6e167830c96b3 0x2d762d686d30e49)) (q (w 0x5aa5afc08502d5 0x16a43324b61834a 0x168c2ea4b638b56 0x1be432e87ca96cb) (w 0xfe407984dc96cf 0x2dae234849e96d3 0x2db61c686590bb5 0x2dbe07d84ef0995))) (q (q (w 0x12925b8c0c902a9 0x9c2524b738796 0x13b627686d296eb 0x1bbc1e683b308d5) (w 0x11405f86550db6 0x241c26384cd0032 0x162c12e85b096ef 0x20c4507425d8b22)) (q (w 0x283e0c7897c8b63 0x2d42374c6e908d5 0x641e64b5188d2 0x111421b890716f3) (w 0x6432a86da96f7 0x145c28c83c896fb 0x2e0623484c696ff 0x11a42cc83f9098d)))))) (q (q (q (q (q (w 0x2dea5c1c7ef0a8e 0x20d41fd861515e6 0x2bce25685a10a22 0x1b9a5c2c31703ad) (w 0x11bc24b4b878d92 0x2fc32a44978c0a 0x2e2602380190db6 0x2dec48384c7099a)) (q (w 0x15cc1fd858f0de2 0x16842888aef106a 0x2e2e22287ed104a 0x1c445bd8545168d) (w 0x2d1e1da86d30db2 0x2dee1e583fb159d 0x2de25c6c1fb15b5 0xed421b84350db2))) (q (q (w 0xe225c7c4ad0a52 0x241430e4b91832a 0x1e140d781ad1046 0x14cc27584b10f56) (w 0x126a5c9c16f0a62 0x241c26383cb08d2 0xf3c2bc8566972b 0x151c1e78566972f)) (q (w 0x2e6e1de8b1a9733 0xf3c21a8b83167d 0x17542d084a30796 0x266c50686151066) (w 0x129c37e870313ba 0x16642028b1a973b 0xc342a3846f0eb6 0xc9441a84a3093e)))) (q (q (q (w 0x20cc40f85a10b46 0x208c31f883b160a 0x11145ce85311306 0x129c2628827106e) (w 0x12c43c288391052 0x2e762a38b96960b 0x2b6c2d84b9f8a22 0x17e425082d50aca)) (q (w 0xf24302846f0bea 0x20c441385bf0b82 0x11ac36887108b7f 0x131c2c580bf0a8a) (w 0x1d144cd8a17156e 0xc8418646d18c46 0x12840fd85f30b62 0x15e45cb83cf0ada))) (q (q (w 0x1b4441d85c10b7e 0x16845cf883507f6 0x15ba2dfc8331072 0x10144fe83d5040a) (w 0x209c2a385991636 0x10dc5bc84348b83 0x16441aa823695b7 0x1b2452685450712)) (q (w 0x1bd42d386990e22 0x1b4436786d30df2 0xfec0208411098e 0x11bc41a89fd0792) (w 0x17041ea83cf08d2 0x207c2df84a3093e 0x260c30c86111066 0x190c31d88231076))))) (q (q (q (q (w 0x12a42588785160a 0x209c2538829095a 0x1314412882f1062 0x2e2456d44119072) (w 0x1bc426384cd120e 0x246c41a83fb0b1e 0x2bbc1ed83cf0ae2 0x1fb441285a11716)) (q (w 0x2e0a2dfc833088a 0x131441385471736 0xfec5bb86f08da3 0x285c2df86d1106a) (w 0x1bf441989dd1336 0x2094222852d1052 0x16fe20888390fda 0x190c368c9831045))) (q (q (w 0x17065cf85c09307 0x14ba577c5ff0c45 0xecc56d4b059306 0x193437586d908d6) (w 0x11400c80bf000a 0x10d421b84cd098e 0x14b437e89dd1336 0xd3449a88208767)) (q (w 0x150431383550b22 0x18ec57888231076 0x1bfc50b89b70c86 0x11e423e8b050dfa) (w 0x3cc05f84690dd2 0x20bc41884cd098e 0x170441a83fb104a 0x266c2628839103e)))) (q (q (q (w 0x10fc4c1852f0dfa 0x20d41fd83b30882 0x20a4419881f0b82 0x209420885bf106e) (w 0xece41c84c50fda 0x20d4208c5470b31 0x20cc5c783f907f6 0x13942738825105e)) (q (w 0x1fb61e784a28b7f 0x1b6429484a715e6 0x209441784ad076a 0x24d641984e509ce) (w 0xe240348b39099d 0x127c411890508d2 0x20c441383c90c7e 0x12c43c284970a56))) (q (q (w 0x20e427184e91076 0x20dc25384eb0f56 0x98c2d783fb0fda 0x1cac5c985d50bb6) (w 0x277436489e30e06 0x16fc37386e10dc6 0x129c2748837126a 0x1b3c39188390a52)) (q (w 0x139c412882f095a 0x97224bc83309ca 0xfec5c786e114ae 0x125c2e685c1106a) (w 0x18544198545103e 0x1b4c39187110c32 0x20bc41484ad0d9e 0x139c41c84c5104a))))))) (q (q (q (q (q (q (w 0x9761d984e509d2 0xfec41a8b990a21 0x15cc1da86d915b6 0x20bc2d085d50ae2) (w 0x241a24bc833104a 0x2c6c1fc83bd1656 0x1b42295c5470b32 0x14ac59f45bf8c7e)) (q (w 0x209c419849715b6 0x20dc22284c51062 0x209441783b50db2 0x181423785f4892f) (w 0x1b3e1e7856c8b83 0xecc274863b1075 0x246c3958b0a8da3 0x2d1c56d883513ba))) (q (q (w 0x1b6422288331072 0xed6412882f076a 0xb5449ac6070bed 0x16ec2be85b115e7) (w 0xfec41a85471236 0x20e41ed83cf076a 0x14ca1dac5a11066 0x175439989890b7e)) (q (w 0x20d41fd8b470ae6 0x20bc2d083b50a22 0x13942738839104a 0x9741d984e91076) (w 0x20dc222881f1052 0x283424b43b58da2 0x14cc37e870313ba 0x20dc22283db0b7e)))) (q (q (q (w 0x14460fd830e892f 0xddc1c485b10626 0x16c6411834d06f2 0x16c431c85ed0949) (w 0xfec56783cb125a 0x1b244ee852b106a 0x16fc29987090dfa 0x11141da84970c7e)) (q (w 0x20cc40f86d1106e 0x20ec3d5825d1052 0x139c27484e509d6 0x131441c83b309c6) (w 0x1fba12ec831104e 0x16621d9c473173a 0x321dac5b50802 0x1094054449786e6))) (q (q (w 0x16c3a189fc8a57 0x20e423984d909b6 0x20ac41484e31066 0x10542c545b184ba) (w 0x2a4c41c44158836 0x1b461e7849a8b7f 0x1fbe313897f0a5d 0xd544fc84bf1041)) (q (w 0x1bfc4db8627069a 0x190c4c188230a5e 0xecc3108473104e 0xe244c5852e8767) (w 0xd545a48708897f 0x190c4c188230a5e 0x184c2fc82d91042 0x207c41983b30bfa))))) (q (q (q (q (w 0x2bda1d9c83908e6 0x1752410c8311646 0x208441a85a31606 0x1c0c37f8a0d136e) (w 0xecc41b84450a5a 0x11cc41985b10c42 0x97441588291072 0xfe458484a48767)) (q (w 0xf3c252482189b2 0x1bf44ee8821136a 0x18ec41b84450a5a 0x20e423983b31076) (w 0x20c441388291066 0xece2d8825d1056 0x20a22d8c11714bd 0x20ac1d984a70b7e))) (q (q (w 0xdc113425d84ba 0x48420384de8767 0x16fe50080ec89bf 0x208610283d30add) (w 0x209e2b783e70ad1 0x283a417c95f0619 0xc04306483186a6 0x10442108b1a906b)) (q (w 0xf5425148378a8e 0x27e64ca815a9307 0x9344fec1150691 0x15c41e58566941f) (w 0x17e407989ae9607 0xc6c4ae4b0589b6 0xaa41c34b098552 0x18042ff8b630636)))) (q (q (q (w 0x172a585c6290c4e 0x2c6e2cf85990486 0x2c8e1b282430691 0x20ca2d4c5a90ba9) (w 0x20e430584b70fda 0x97612e882d1052 0xc2a416c2d91381 0x14141e4483385b2)) (q (w 0x10b45aa4b2b8a12 0x8e259cc5990b3e 0x128a343c6870d32 0x1b7c2ec469987a2) (w 0x18a25a3c437167f 0x13e41ad853112fe 0x159c01482069693 0xbc416f4b558ad2))) (q (q (w 0x8145b1c311061e 0x128c0378b2896ef 0x16845a44b7982da 0x122c21389089693) (w 0x2e0e1aa83889213 0x2afa5c4c3550715 0x15c42b34abf8802 0x2e3e01b80ee9717)) (q (w 0x2e52513ca270c4d 0x1bf45c9c9dd1336 0x2e5e4c48532972b 0x2d925ccc2d9068d) (w 0x19c0534b9b888a 0x5660ac84ca973b 0x150c5cfc68b0ca1 0x2e8e136824e9743)))))) (q (q (q (q (q (w 0x24b25d2ca910bb1 0x12925d3c5e507da 0xefc28e4ba988d2 0xa9415486569757) (w 0x1ab25d7c38d175b 0x10845354bb185c6 0x2ed60908ad29767 0x130248ac9150e11)) (q (w 0x13025dbc3bd0786 0x108453d4bb987e2 0x2eee16785f694f7 0x2ef62ea8a910a65) (w 0x24b25dfc48308ed 0x176a5e0c56707e2 0x113c2908a919522 0x2f164a983469787))) (q (q (w 0xc2a4cfc99f0671 0x2e942904bc7859e 0x6343f74ba5889e 0x2a442994bc989f2) (w 0x2f2e22285da9523 0x2f361f8821f0b09 0x32a5e7c0fd0995 0x151c4964bd18912)) (q (w 0xa44101854897a7 0x15b442745498492 0x1eb427c885697ab 0x1d7c429819b0c76) (w 0x21525ebc447088a 0xd2441e4bd988e6 0xdc43d64bdb869a 0x2f7627484eb10ae)))) (q (q (q (w 0xa8440f8987051d 0x178c1474bdf852a 0x24542994be18b3a 0x185c2ed4915863a) (w 0xe225f2c38d17c7 0x1e1c1a98be7863a 0x66c0d0883d0f5a 0x207c3af8169048e)) (q (w 0xa84156805500b2 0x1b245068be517be 0x111429987090e06 0x184c3134bdf8fe6) (w 0x1b244db88570712 0x214c38486ff0c76 0x20f41a98bdf0a5e 0x47442384eb0236))) (q (q (w 0x2fa63f9810f0f5a 0x11fc17480b50185 0x132c108826101aa 0xe241c58131025e) (w 0x1bf436486771336 0x132a05ac3530e12 0x994061c99b16d6 0x214c31d8857108a)) (q (w 0x2d429883e1088a 0xd4c2758be9094e 0x4743d6883d108e 0x2104079810f0236) (w 0x3563f9884b0fe2 0x98420c847f0d1d 0x986098812f0422 0xba604080850fe5))))) (q (q (q (q (w 0x60c3af87cf02d6 0x214223fc16f032e 0x19de2d085a30b3a 0x1a3e1c58b8917b5) (w 0x128a5edc2290505 0x9c4228be98972 0x2f6c3474beb82d6 0x20fa347c6c90d52)) (q (w 0xa8c14f88530c86 0x13a426e884697b7 0x13e45744bed89c6 0x1b2418e8aa495d3) (w 0x20fc27c852f0e12 0x66c0d387870f5a 0x12c43c34bef8342 0x2fc25f9c1a317e3))) (q (q (w 0x15c45ea4bf18342 0xe343628a0d0bb6 0x1d7c18e84490322 0x21401280270f0e) (w 0x14c0b087f317d6 0x20fc32088530542 0x19dc59b4beb8c8a 0x29d42514bf580ae)) (q (w 0x2b943474a75804e 0x1d7c02a8bf50e6a 0x2fac53a87f3151a 0x20fc42b88530542) (w 0x1bc322863d0c82 0x2fb42984a75908a 0x2fae23f868f0e12 0x2f7c4ee84a716f1)))) (q (q (q (w 0x215c31d88530c3a 0x2114037847f17d6 0x111c5ed805300ae 0x2043af8a751092) (w 0x2fcc0b34bdf8fe6 0x2fac5728ba497d7 0x190c42b88530cee 0x2f6c5ef883f0c7e)) (q (w 0x15c02a80530ebe 0x29d442487f30102 0x130c1f88bd497bf 0x1a341e64beb8346) (w 0xb9c107868d8ca2 0xe34141828504b6 0xf7c5f5883f0716 0x198c4ee80950872))) (q (q (w 0x1c2437e86c90d52 0x1fc40b3816f0a66 0x94009806f1096 0x12942518483094e) (w 0x21242238027108a 0x2143af8bdb14ea 0xf7c3464beb97be 0x10e412d82e7041e)) (q (w 0xe341418285012a 0x1aa433189dd0716 0x14cc38486fd0d92 0x111c42587f108fe) (w 0x27ac073409597b6 0x16140f0832b073a 0x15b45e683f10986 0x25441f8643109e))))))))) (q (q (q (q (q (q (q (q (w 0x129c2418beb02c2 0x9c25284a30ebe 0x4c0428025003e 0x1bc53a884917be) (w 0xf2c58a4663908a 0x1a3624f84a5094e 0x14ca4f5c2490695 0x277421c4a758962)) (q (w 0x2344c34bdf8d7e 0x213a331c663103e 0x213a4c3c4a507aa 0x3840158beb8406) (w 0x2f4407640e18932 0x99c16681e10436 0xa401182930522 0x5ac4c380e10946))) (q (q (w 0x2ca425140e18cc6 0x129c5e8c9dd1653 0x207c03b80950c3a 0xab406a801301c2) (w 0x214c424883f0382 0x5bc31d863d0c7e 0x256049866302d6 0x11a42658bd9108d)) (q (w 0x1640e640e181e6 0xe6c147898717e7 0xc14004439b9086 0x8ec1a085fd0576) (w 0x191c14982910686 0x364534883d1792 0x3545c4836101c6 0x207c1cd883f0382)))) (q (q (q (w 0x127c34684a700ee 0x1bf4364899b01c2 0x212427c85310e12 0x198c0b5816f109a) (w 0x25442b87ad0126 0x213c1ea87f28127 0x17641fc867700b2 0x1b144ee8a0d086a)) (q (w 0xc741e5838f0d7e 0x214c3c384a306c2 0x19040d2853d107e 0x5ac0b780930c8a) (w 0x25442b87ad0cc6 0x1645f587f28127 0x2f6c40f828f0522 0x24e3318093052a))) (q (q (w 0x2f6c40f8beb0521 0x26345c44095852a 0x12c448a40d989d2 0x20fc3f98787012a) (w 0x67408781991092 0x5ac0b78093033e 0x151c2cf40938cc6 0x38631e8856812b)) (q (w 0xe3e27584ef1092 0x2f9a1cdc35b0c51 0x6843c3816f0d92 0x66c3d6883d06a6) (w 0x198c0b581a7107e 0x2f5c29749158ebe 0x6843c38a750962 0x5ac0b789551092))))) (q (q (q (q (w 0x2454384875f0cc6 0x12c45f74915823e 0x1e1c0b7863b10ae 0x5ac4aa88490342) (w 0x13324c6c75f0cc6 0x266c4288bc987f6 0x29d414786fd0492 0x214c1508445103e)) (q (w 0x3cc0038129131a 0x1e1c0d3883f02de 0x1eb41c782950342 0x212448a88470336) (w 0x1d7c331816b12aa 0x2554424816f01aa 0x198c0b581a7107e 0x2fc442440d58ebe))) (q (q (w 0x1d7c331816b12aa 0x1c243648812922b 0x1e1c1c789150a5e 0x3540cd87ad0342) (w 0x255442481a7107e 0x198c0b5816f0ebe 0x2f5c25888309027 0xe2c363898914ea)) (q (w 0x211c08f883d06a6 0x1eb40d087871026 0x69c41f80d50336 0x5bc3af89551092) (w 0x24c06ac66302d6 0x24e06a8447108a 0x1762409c3fb10a1 0x127c22484d70cee)))) (q (q (q (w 0x215c331816b0a7a 0x190442982ad0c7a 0x2114322883f01aa 0x249450683390452) (w 0xd4c5c486bf0d8a 0x47c089883d0f5a 0xab431e885701e6 0x20fc06a864110a6)) (q (w 0x135e04988490c8a 0x17f433b83430bf1 0x189c31483f908d2 0x266c4db84cd0996) (w 0xe2c35f86c110aa 0xd841c782ad01e6 0x18f442b812d0252 0x20fc06a864110a6))) (q (q (w 0x211c04988490c8a 0x5aa48ac00709ae 0x24543d6898d833e 0x245604988490cc6) (w 0x2e2253ac10f0fe5 0x16c41e867715c6 0x214c156811b00b2 0x211c1c780d50c82)) (q (w 0x191441f836109ae 0x24c424863d10ae 0x245453a87ad0fe6 0x3560b7816a8127) (w 0x198c0b686630126 0xe3e126834a8127 0x298226bca5d10a1 0x18641c646638cb2)))))) (q (q (q (q (q (w 0x247c38486bf0a5e 0x11fc03f82830d1e 0x207c11480930f9e 0xd2402e8bed048e) (w 0xd843d68115069a 0x187a33bc355107a 0x1c0439e85538aa6 0x1b4c25885ff0a5e)) (q (w 0x6b4220843f0f0e 0x212c420843d015a 0x297c1fd8846922b 0x211442a807f086e) (w 0x245429886fd13ba 0x1d7c0eb86570e2e 0xa7c15083830536 0x207c5f68677052a))) (q (q (w 0x15402e804f048e 0x454507834910a2 0xd7c1aa87ad107a 0x1fc41a6836106ba) (w 0x24c3e7847f1096 0x743298b848cef 0x10e40ae815f016e 0x1fc4420829700fe)) (q (w 0x24c3e7847f1096 0x7432947178422 0x2c9421c815f016e 0x1a1435582af00ea) (w 0x98c31442af83ae 0x210418b82ae8d57 0x1f3c23f884b0fe2 0xabe38b82110126)))) (q (q (q (w 0x20c147824b09ad 0x1aac15782ad0ebe 0x1a0c0208717103e 0x1bfc4db86fd13ba) (w 0x1b241c582950712 0x11fc33b85310e12 0x135e05e86ac855f 0x3e419c892504c9)) (q (w 0xfd451585ea84cb 0x1eb40d68965077a 0x2b4055883d04ca 0x13c123823d0496) (w 0xafc14782910452 0x11043af88530106 0x1fc44208447088a 0x188404987cf1096))) (q (q (w 0xabc21e867708fe 0x12c418e84be8d57 0x245634f82828e2f 0x1b4c25485ff0fdd) (w 0x90400682e103ae 0xdc3d68265107a 0xa6c05680ab035a 0x13c51d8295052e)) (q (w 0x2104426822900aa 0x1c5c3c3884b0fe2 0x24c3e7847f0cee 0x2dc00d8a3484cb) (w 0xa1c0ae815f062e 0x1b2435486830712 0x28ae51d829b052e 0x1b4c0eb86010c4d))))) (q (q (q (q (w 0x1c243a7852f0952 0x28ec14b829b1456 0xc5c3008a269457 0x2dc0f78654970b) (w 0x19e448f815d050a 0xa6c1c5897b0d7e 0x17cc16e41ef80fe 0xd2c1a4849f05e6)) (q (w 0x8ac428883d0b3e 0x2e140f781d7045a 0x211425486d30daa 0x111c3af8265094e) (w 0x10fc03f8a2b087a 0x1aac40f82af0882 0x11fc020867717da 0x1fc442580930f9e))) (q (q (w 0x17fc31341ef9082 0xe2418b81d70da6 0x1c2437f86c9136e 0x25f429782970536) (w 0x2104220843f03de 0x19dc23f884b0fe2 0x2fb4355881f055e 0xc5c254866483df)) (q (w 0x1afc37e83890a5e 0x194c5c281d6845b 0x57c21d80f5003a 0x8b433c89dd02ba) (w 0x1e1c05681ad0f5a 0x21041578717087a 0x10423f884b0fe2 0x14402b83f90cee)))) (q (q (q (w 0xa5404987cf00fe 0xa7c3af829b052e 0x9965ec884481eb 0x211c20184071546) (w 0x210c07a84e309d2 0x12a4278897c81eb 0x7405b86550daa 0x1b9c33c843b02ba)) (q (w 0xe2c347897b0d7e 0x1fc4420807f01ea 0x24c3e7847f1096 0x3d61fc86770082) (w 0xb7627a843f055d 0x2112347c441055d 0x101c55183c908da 0x138c27488470806))) (q (q (w 0xb7407a83db0d1e 0x1d7a07ac84d1086 0x10dc4298075057e 0xa5404987cf14c2) (w 0x1d7c15f885285bb 0x214416e8447088a 0x15c14783f9080e 0xda400642dd80ba)) (q (w 0x1eb441e834906da 0x211c55b80fb020e 0x27744cd8a0d05ba 0x84c1c586bf0d8a) (w 0x207c1478293052a 0xfe402b805d01ea 0x24c3e7884d03de 0x211a07ac67708fe))))))) (q (q (q (q (q (q (w 0x13e427487ad022e 0xa5c14d822c83df 0x57433c86bf0716 0x207c21f807f0d1e) (w 0x3cc0f782af0d56 0x1fc4420867701ea 0x24c3e7847f1096 0x3fc081865481eb)) (q (w 0x8b61ae838883df 0xbac31342af862e 0x194216ec35d0712 0x2e22175c2970536) (w 0xa4a33bc35512e6 0x165e101856f0b2e 0x40608081050ca5 0x1326298899d0991))) (q (q (w 0x1a3e289850f0791 0xe22355c4eb1061 0x75a4bdc34f062a 0xd2a515c2970536) (w 0x1fca5c2c34905e6 0x195a5ebc84d001a 0x4641a44bd98636 0x2f5e0048bd697b7)) (q (w 0x17d25c5c5411715 0xa42246c48d0906 0xafc1474be7810e 0x65c14f80d897d7) (w 0x2fb62a3848c81b3 0x298a5f7c48308e9 0x28f41494a638916 0xafc1484a3d8522)))) (q (q (q (w 0x2fd60fb856897e3 0x16425fbc4e30a5d 0x26742634bf987f6 0xd125fec52f17f7) (w 0x108c2054bff85ae 0x10da600c59f0b36 0x21345eb49df93be 0x2b410e8aa897af)) (q (w 0xdcc5eb4c038152 0xfd455a4c0586ea 0x2d5a603c0b1044a 0x188a5abc4110a8e) (w 0x9c251461b8c36 0x302e0fb828c9813 0x3036194832b17ad 0x1e92607c0fb02b9))) (q (q (w 0x1aec52e4c11831a 0x24e235dc35b1432 0x118249cca610462 0x122c26d4c13883e) (w 0x25cc1c54c158792 0x305e179837e92e7 0x94a5dfcbbf0945 0xbdc16d4c1983be)) (q (w 0x189260dc5fb0bea 0xf941ec4c1d8b4e 0x3086252849f183f 0x17ea611c4730bf5) (w 0x309623985f505ee 0x17ea51ac25b1469 0x309e2398c2505b6 0x2e2260ac6711829))))) (q (q (q (q (w 0xc3a331c2ad0cc6 0xd1c42f4c298402 0xa4a615c34d06aa 0x81a616c1cd0396) (w 0x30be2b3856f0432 0xe2a618c1950f25 0xcd2619c3530316 0x2e8c2cc4c359482)) (q (w 0x1c6c2c74ba38b3e 0x30de1f8856c8e37 0x175a61cc3cf0791 0x1a7c1404b339666) (w 0x30ee1fc85908d3f 0x30f61f883e70945 0x307a61fc35b0f85 0x307e252849f004e))) (q (q (w 0xa1a620c2770b95 0x15412a4c35986a 0x94013856e84ab 0x3116261849e9887) (w 0xa0419a81ed178d 0x29ca5e3c6a90cba 0x9ec0064c4783da 0x193434981f09893)) (q (w 0x166c211859e9897 0x1dc03f8756989b 0x314622485da989f 0x1db25dec4451779) (w 0x277c2994c538892 0x6043b149df888a 0x137262ac87b0fa6 0x59a62bc40109fa)))) (q (q (q (w 0x3e43e14c598222 0x14ba62dc86d0fce 0x16dc2cd4c5d89f2 0x1c1eb8c2e98bf) (w 0x253c62a4c618816 0x10da631c16f0162 0x31041a44c65888a 0x1f4a620cc4d0b36)) (q (w 0x2cfc4834c6780fe 0x167c2cd83f90b42 0x2437d4b3f888a 0x22634c8e9001a) (w 0x1fda635c2b70562 0x31b6433800d0012 0x10da637c08d02d5 0x31ce2668c718ece))) (q (q (w 0x240e681cb0519 0x23a63ac1eb001a 0x14c5ac4c7780a6 0xd245acc28f051a) (w 0x31d463dc23b18f3 0x11da63ec7d70fc2 0x1b5a63fc4d3090a 0x32063f08009001a)) (q (w 0xfec53086df086d 0x2400687f89907 0x7fc1884c8590fa 0x17dc556895e990f) (w 0x322e04687f89913 0x3236045808d03b9 0x732645c08b1915 0xa34148823d011a)))))) (q (q (q (q (q (w 0x38c0b54c8f856a 0x46c3fc4c91893e 0xbc4183832c9927 0x209c1eb4c95842a) (w 0x32662a3856e992f 0xd1264dc5470ad1 0x8541464c9d85f2 0x6845af4c9f8436)) (q (w 0x328e24284749943 0x329627086710819 0x28f201ac03501d1 0x166a653c293047e) (w 0x29441a44ca98b76 0xbc464e4cab8476 0x86c10a828a993b 0x13a427587c68517))) (q (q (w 0x32be2398128995b 0x1182658c4450a65 0x120c2614cb38786 0x32de258877c996b) (w 0x160a65cc4b10f25 0xbc41884583987a 0x218c27587ae9977 0x32fe4ee8436997b)) (q (w 0x330632b87130a89 0x10da661c3fb0869 0x22c0084cc587f6 0x2efa663c08d0112) (w 0x5b2664ca690052 0x2d3c37a4ccb811a 0x14ca5a7c4c70796 0x2144ff4ccd888e)))) (q (q (q (w 0x2efc5ba4ccf8102 0x47c4ff8cd1804e 0x11dc6224cd38236 0x233223bc3bd0786) (w 0x311665687b909f2 0x46c0b480550691 0x335602b8a5e995b 0x300266bc36b0689)) (q (w 0x17f459a4c018492 0xef41df8522966b 0x28466228a1099b3 0x2e9266dc5a30fc9) (w 0xa4266ec4b10326 0x2f9a66fcc430406 0x91c0e68c8103ea 0x72a0fac7d70476))) (q (q (w 0xa3c14680870106 0xf220fac7d703ea 0x117a670c45308b2 0x177e21483ed0bbe) (w 0x338e15d82b51901 0x9cc0ef81e518f9 0x8fc62f4ce584ee 0x33a608b84dc99cf)) (q (w 0x1742cc4ceb880e 0xefc6594ced8b36 0x11941de84669967 0xa4402a825288cb) (w 0x8540ef8c9f08cf 0xb1c6404cef8436 0x16c0914cf18586 0x33d61fd87da99e7))))) (q (q (q (q (w 0x136a22dc45b0791 0xfc42c24cf78232 0xb4267dc22319f3 0x1a5435781f103a6) (w 0xce400b80bd0ca6 0x24941408283066a 0x8c41c386bf123e 0xa0c022833883a7)) (q (w 0x74c35f891f124a 0x16320e9c231070e 0x13a43ed4cfd8462 0xfc41f2891a99ff) (w 0x340e0fd82da9a03 0x2b9c640857b0ad2 0x10442cf8b5704da 0x17aa573c5470fae))) (q (q (w 0x54c3d24d058af6 0x172c590827904ee 0x2d52683c7eb0b42 0x88c1874d098b0a) (w 0x1b5c1ea87d89a17 0x1b5a687c05d1a1b 0x2bc2688c475080e 0xf4c68885f50c56)) (q (w 0x166c3f083bf079e 0x1612688c5471a1e 0x7f438281df18be 0x182430286d707aa) (w 0x166c20384710bea 0x343c6268d110792 0x7f62a387d70fc2 0x1f4467282d916a9)))) (q (q (q (w 0x320462f85851a0e 0xf245568a970b36 0x151c3eb87e1189a 0x15a40fd87ce9a0f) (w 0x341c0ef85cb0af6 0x17042fa8609092a 0x1c02d83d708de 0xf240fe87db0816)) (q (w 0x343c2cd8c4d1a22 0x151c3f087d707f2 0x17d43048ae683fb 0xf0c556846f0b82) (w 0x32241864ae78a8e 0x16145aa82d51a0f 0x342c2b44d0f83c2 0x32042fb82db03f6))) (q (q (w 0x16d42dc8d0f0c1a 0x9341eb8ae70792 0x1f843eb80070496 0x7f42cf841104da) (w 0x1f620fecd0d0a8e 0xb6a0fec1fd079e 0x15e41e44ae7861e 0xef45ab4d0d8b6a)) (q (w 0x2ab43038d0d0b0a 0x30bc64082d50bee 0x17412582450822 0x8643f087d7000e) (w 0x7f448d85470ade 0x1b5c101824e985f 0x1f3a687c5f705ae 0xbdc17e8d11861a)))))))) (q (q (q (q (q (q (q (w 0x151c2b781e51a1e 0x1b5a17bcc2f03fa 0x2ab430647498e92 0x30bc3a48d0f8bee) (w 0xbdc64086210486 0x246c2a3856f0432 0x1d242b74d1383fa 0x247c3958c508e93)) (q (w 0x2ac3ab82a30502 0xfb41fa86d71886 0x1fac31d87e70b0a 0x9ac11f87cd1a26) (w 0x30bc17b8c8104ce 0x8640f685710452 0x7f448d85470ade 0x17dc16a87ce85ef))) (q (q (w 0x8642dd8c810c0e 0x166c0fe891b0ade 0xb6a617c54705ee 0x33960f2820119ca) (w 0x1d5c62782a3143d 0x15c43a48a470156 0x7f42b781ed1236 0x151c17b859b0b42)) (q (w 0xb643e747498f9a 0x18342fb8ce50e92 0x16141df83ed07ea 0x7f448d856f0432) (w 0x9e413981e50fce 0x166c6178c4d0b96 0x54a3a4c54705ee 0x80c36b805100b6)))) (q (q (q (w 0x1f6c59087a518c2 0x17d43e8846f08e2 0xb5416b82f305ea 0x320454b8aad0c12) (w 0x1d242bc8c5f1a1a 0x1f843eb8c2f0fd6 0x7f448d856f0432 0x16842cf83f9189a)) (q (w 0x7f62a382f70b36 0x161217bc05b0255 0x7fc015460987da 0x12c43c8402b811a) (w 0x12c43bf4749915e 0xefc1e184628f9b 0x30be1fd88f8943f 0x27fa630c9ff1309))) (q (q (w 0x33960b68ccb0116 0x128a686c0550519 0xdcc6404d1387b2 0x92c4b54d1586ea) (w 0x3436686829092d7 0x1f8c68bc1fd0fd1 0x87c10c82909a33 0x5b408d8c608433)) (q (w 0x138c26d8a109a37 0xa41f4803c9a3b 0x1f7268fc4a301de 0x253e4a78757032e) (w 0x1672690c44510a5 0x1cac5e54d238452 0xb041628bd69797 0x349e03f815e9a4b))))) (q (q (q (q (w 0x263e1a9818f131d 0x1532531c4b714c5 0x15742e4454d875e 0x16062ad85808b93) (w 0x3152606c3251819 0xeac5d9494f929e 0x29ee1d68a7a9767 0x1d6a39cc5590e71)) (q (w 0x2c54a475b875a 0x31564d68aa2952b 0x1ba2578ca0515e1 0x55c63146e9874a) (w 0x305651f8c1498c7 0x16642cd805d0815 0x202e0f5880a9a53 0x152238bc1950e2d))) (q (q (w 0x3f405a45498016 0x23640bb87c6816b 0x34b600381229a57 0xf5a697c361144d) (w 0x2b5648d854715aa 0x5b4698c0070251 0x34d64c4852e9a67 0x1d5269bc4470ef5)) (q (w 0xc7c63a4d39888e 0x3c3fc4d3b8646 0x34fe20f840a9a7b 0x34a26a0c2f30619) (w 0x26dc52e4d438aba 0x8f40ed4d458dfe 0x34f669e82d5190a 0x1ec26a3c5a30b19)))) (q (q (q (w 0x1645ac4d498312 0x15a441385849a97 0x15c41e589ec9a9b 0x22c08781689a9f) (w 0x299e0458a669aa3 0x93a6a9c3fb0fc9 0x35562cd859900ba 0x172a4aac08912a9)) (q (w 0x1bb26abc59b189a 0xadc1588c6b001a 0x325e64b856e98d7 0x29e61fc83fb14f1) (w 0x35662a685f309c1 0x26126adc5a31749 0x16726aec00b13a6 0x26943134d5f8b42))) (q (q (w 0xd8c63a4d6196de 0x205c1a34d6386ca 0x205e1b181e51416 0x16426b2c2d91911) (w 0xfec65f471d8e3a 0x343c0fd87289acf 0x35ae16c88331ad3 0x34ea6b6c51314e1)) (q (w 0x340e84d3b8ab2 0x202a6b7c5590012 0x11243bc4d7185a6 0xd2402d81249ae7) (w 0x35de1248c789aeb 0x2c6a2a5c2030a95 0x2c6e1d783ab0772 0x2b226bcc4730be9)))))) (q (q (q (q (q (w 0x33c32a4d7b9a8a 0x35fe08c84dc9afb 0x29826c0c407162d 0x35c2325ca5d0c96) (w 0x360e1a5834906da 0xd126c2c0870525 0x21c36b4d8785b2 0x274c1f28a6a9b13)) (q (w 0x32c26c5c49f094a 0x941874d8d9312 0xd2c0298a509b1f 0x9cc2cd4d91868a) (w 0xa8c3ab4d939aae 0x365e100830a9b2b 0x35c26ccc2051a99 0x366e186830f03f6))) (q (q (w 0x1f8a6cec1fb192d 0xd941b18c8103f6 0x132c59a86269b3f 0xc8c6cf830a966b) (w 0x367e1b283631902 0x367e6cf82d90fd1 0x1f926d0c2b71815 0x1f3a6d1c7e903fa)) (q (w 0x327c6b74d9f9b3e 0x88c6cd4da5993a 0x2b126d3c1fb0ad2 0x17452f47518ea2) (w 0x26a41c34da980b2 0x1e6400687829b57 0x1c326d6c7990012 0x36be470800d0012)))) (q (q (q (w 0x343a6d8c0090399 0x25326d9c3231ade 0x3e43dc4db580ee 0x36e60ae89471b6f) (w 0x1c6e118871b1299 0xcdc11880f90f81 0x36e433d89a1066a 0x293e1188a4e9b77)) (q (w 0x36da6dec3fb117d 0x8a41464db7820e 0x20f411888509b7f 0x3400488069b83) (w 0x6340c487529b87 0x3f408387a49b8b 0x372666288509b8f 0x372e141893f128d))) (q (q (w 0xa0a6e1c8cf1b85 0x2437649c5938a 0x10da6e6c8dd001a 0x136a6e7c2831322) (w 0x19c623986711b16 0x37461f383f11201 0xfae1f183eb1201 0x10ea6e9c07f1245)) (q (w 0x16bc2eb4dd580fe 0x375e16b89348b5f 0x361a654c2431951 0x1fc3ee4dd98486) (w 0x3776150838a9bb7 0x364a6efc07f0509 0x25da6f0c59b0bc6 0x25de1868311004a))))) (q (q (q (q (w 0xcd419b80470471 0x10c621885ca9bc7 0x53c0a580690a35 0xa7c03989fa9bcb) (w 0xfbc04d803c9bcf 0x1540258c489bd3 0x296c48288828097 0x2b8e571895c94b7)) (q (w 0x33f2624c21b0591 0x8741644deb8b46 0xa326f6c0ad0152 0x2bc26f7c345060e) (w 0x37c61d783ad0776 0x37ce1b282411b0d 0x35861b084ef1ac1 0x29da6fac2d90bf1))) (q (q (w 0x267c2664a7783ca 0xd3c18b81d2899b 0x9e413980ac9bef 0x77c0f68d4c9bf3) (w 0x37ee114824f0502 0x151c20889d700ba 0x138c0a84dfd84fa 0x41c039815c9bff)) (q (w 0x16242cf88b69c03 0x16261fc85410452 0x2e82701c11302cd 0x18a41318ba18c02) (w 0x13c436942638c4e 0x2e4618e8b909c0b 0x261258fc35d163d 0x2240b54e07821e)))) (q (q (q (w 0x65c3ec87691c13 0x16a2705c16f0306 0x380c3db45a98896 0x380e27484f9115a) (w 0x63c3ec8c590f6d 0xe34706c16f0306 0xc4c49b88449c1f 0x384e2228a609c23)) (q (w 0x13c436a4e158e56 0x17f45dd4e1789ea 0x95c1148d569777 0x21126f1cde3066a) (w 0x22d44ae83131852 0x166c6768dfa9c33 0x105c3694dfb8c82 0x175c2ec85ff0ae6))) (q (q (w 0x37ec2d086250c52 0x1b1448f89b7141a 0xc2a70dc6bf0d82 0x378c10082cf1912) (w 0x22dc45a85411052 0x378e2a187130d3a 0x24946f1827d1c35 0x150445888890d7e)) (q (w 0x1c4445b8621116a 0x217c32088b90a86 0x18945e3874e9c3b 0x20a42d5822b1c3f) (w 0xc4c18b86130cae 0x38744ae8b091c32 0x1ffc458885f06aa 0x190445c85430e26))))))) (q (q (q (q (q (q (w 0x24da2d5c8bb108a 0x22ec2d58b099aca 0x16ae3108541108a 0x381256cc4ad15b1) (w 0xb543404e0589ea 0x381e70381669c33 0x15bc1488027192d 0x25e410085e71c3b)) (q (w 0x15044148647108a 0x1a02710c621116a 0x8ac62f8ba10416 0xb3c16a83350452) (w 0x1ffc45885fd0bee 0x93a5d0c8b70a82 0x166c67685ad04ae 0x189431385a10836))) (q (q (w 0x191c42285cd1742 0x26dc710827d1176 0x150435f86c1124a 0x1b2c39188b70c42) (w 0x381a20dc85f0a86 0x1da45d0c7b71942 0x65c0c787910fb2 0x381e0b781950306)) (q (w 0x217c1aa841b1712 0x106e2d588af0702 0x16ae4228b091175 0x106e31085410836) (w 0x378a711cad91c09 0x188471088450c82 0x378e45d86bf124a 0x98c4b084f50b59)))) (q (q (q (w 0xbac45c8641115e 0x378c150829b052e 0xe043ff88b106aa 0x150c36587230d16) (w 0x98e36089b70836 0x22d42a082011c39 0x1e445d087d88d97 0x22bc5c88183031e)) (q (w 0x1da4157864102de 0xa8414f82eb1172 0x98c42286cb1052 0xa542d5885f06aa) (w 0x22c42a1868b0836 0x98e31085410ffe 0x330220dc7110a89 0x343460c45438c02))) (q (q (w 0x2112391cd4d051a 0x382c1c483131b2e 0xa0c00b81f09723 0x15ec5fa40178502) (w 0x353410f87229743 0x1c8e42289790402 0x98c2c388b50a82 0xc4c3098e1e9833)) (q (w 0xa84118884503a6 0x217c1aa8c191052 0x22e42d187ff1112 0x18842a085ab04c6) (w 0x25e42f386ca9833 0x3072660c8b50a82 0xc6c5e386570e9e 0x37dc0e983130c26))))) (q (q (q (q (w 0x380a60ec23106aa 0x1d141c4862702de 0x25d449287d90d7e 0x180468782cf066a) (w 0x307417582e1062e 0x22c444483550462 0x22bc13185410ffe 0x151434587130c82)) (q (w 0x211445d8cc11052 0x217a131c6211832 0x211445d82631612 0x30a2131c5410c42) (w 0x25e41008d4d0446 0x18ec45a85411833 0x33061058d4c983b 0x111430e4de383da))) (q (q (w 0x8a41e58b3e9c07 0x82c0fd80170ade 0x18ac2fb82d50d02 0x150448f8dfd0b76) (w 0x22ec31e88af116a 0x211460e88290542 0x1c4c34b863b1172 0x2cfe13188bd0a8a)) (q (w 0x24ec1a8834f17b1 0x5a5ecc2a10716 0x22dc11882811bc6 0x2f6435f891f167e) (w 0x15043ff88b110be 0x307441482a1116a 0x1a5c31d88b9108a 0x22bc70385450e26)))) (q (q (q (w 0x2cfe13188bd0c7a 0x247c00b82051981 0x270435f8229130a 0xb641c6862f068a) (w 0x381c59f8e11158a 0x20a438982a10d2e 0x211460e88bb0a8a 0x18f431d88af1172)) (q (w 0x22d42a08263117a 0x15a410c8d4c84c7 0x186e30d852c967f 0x1fc3ec4c1d9c0a) (w 0x378e02d89849983 0x1b2c11480171051 0x77c105821f1aae 0x22d42a085691a9a))) (q (q (w 0x1a5c42286430c7e 0x98c43b85450e26 0x33060b68cc09c17 0x1bc2cf8c6100b6) (w 0x20a414082850452 0x382c0f68201040a 0x382e42288b50a82 0x342e2b48d0b1a99)) (q (w 0x1b4c25485ff0c3d 0x38462ed85a9089a 0x381429685cf0c45 0x38442b986150c1e) (w 0x26dc39e89890e56 0x1a8435186a7123e 0x22bc45888891c16 0x22e431f88bd0c8a)))))) (q (q (q (q (w 0x21dc2a287110c86 0x8c400b45cf84c6 0x35ac365885f1052 0x784105821f0446) (w 0x22d42a085691a9a 0x22ec42286430c7e 0x21dc2a287130d2e 0x1832351c8b704c6)) (q (w 0x2b1454d8a0b090e 0xa04114823110be 0x1a8c0f682011052 0x211431f88b50a82) (w 0x22dc13188771176 0x1a8e7028622890f 0x29842eb844d0c1e 0x1a8448f89b70e56))) (q (q (w 0x222445b85a3090e 0x22f432288af1162 0x1c4432188b90c7e 0x121e13188770a8a) (w 0x173c48f86171795 0x191445784871c16 0x98c43b86431172 0x77c6cc8984890f)) (q (w 0x162413f8c648b9f 0xb6442f8357066a 0x195c1708d0f059e 0x1c4c414829d0532) (w 0x211445d85450d96 0x22bc2a087ff1162 0x22e431f88bd0c8a 0xa5413188770c86)))) (q (q (q (w 0x9fe4ee8925090e 0x189c30f84ad1c09 0x217c4b083570ba2 0x195c1708d0f05b2) (w 0x20a414e82990a86 0x151436587110e26 0x22c444488451176 0x191445785410ffe)) (q (w 0x190c45c863f117a 0x121c14a826310ee 0xa7613f87450e76 0xe742cd8ced039d) (w 0x16842d181b9116e 0xc6468786250f22 0x195c3b482e105ce 0x1c4c41482990546))) (q (w 0x184c45d85450d96 0xa741898211108a 0x121c14a827f0e8a 0x18fc32188bd1172) (w 0x1ffc458826310ee 0x1cf8a82 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,14794586003383372562438),(4,1026919682631073927),(6,1026919682631073931),(8,79174099320848),(11,11143157505202449629224),(21,7305734908138730094727),(26,7969898751338826858631),(37,584376614251204040031361687691),(73,1491103),(74,1094503917571096746),(90,58654213782778251633642296189116481565),(97,15237983500607276408858),(106,10671472673),(108,309514329630138468605683425297),(112,15100985468),(122,819731556628963393),(128,122407096840658888262115334),(172,104575478007447634317598735),(229,106663836205190),(230,106664104640646),(231,1753187),(232,15234842758),(233,2170381255323172849328379369218082),(235,14905419600110310195234),(236,106663970422918),(237,106664238858374),(238,106664775729286),(245,107214464712872),(247,123615100291544634567647238),(248,161630893957126),(250,56523923687580201645121566),(254,1094503917570736158),(259,819750800968704134),(260,1035923583082487942),(268,128104850071694),(278,11806479192865420779552),(283,10994520702001000833034),(284,10994736874783114616842),(295,837765199746654346),(296,1053937981860438154),(297,1053944578930204810),(298,1053944579064422543),(302,1425454),(304,212523165492200682788326650029407069528578917757329434),(306,14698569910),(325,833262149740863630),(343,1441220604597805088),(360,168228769128466),(365,102266796671155),(366,114859759342597481028821024),(367,133053390684339),(372,100066229624975),(373,117269494144196338226946082),(375,128150416794022560659816468),(379,981896331680530587),(455,1058448728715903115),(461,14020088505352482938909),(473,70124486732194071539032209),(474,1085496717980950733),(486,179225227747334),(491,117661167575174),(492,126457260597382),(501,1094495120404390089),(511,12175328519691929477130),(516,128657491853515),(517,119860459298954),(518,128656552321162),(519,128657491845258),(520,1094504467595583690),(522,1630361895557636173),(525,3309667),(526,1292586425544015904),(536,1135039063398908045),(552,8892357587952331268290),(555,12765628834750780399645),(557,72846193301957052991029393),(562,131956429430928),(563,70729023428980979902275750),(565,185823102918674),(570,119861130461395),(571,8929233057853151486104),(575,100062068219937),(582,133605831155925),(587,68915893012521213693763723),(590,14497276099),(606,8412728726838417309849),(607,29319845722916825407619104),(612,240188176272891670371462545434),(614,27808651491857247890653210),(619,3689583029963033215003),(623,8670960626972128403595),(630,1002769214442788679370135896130),(646,9335079445721964413122),(648,127005942538409),(655,1135030266232520860),(656,12987016787981636993041),(661,62871706699349633019265160),(673,37783248851484801260388386),(674,2900067),(676,68613440138143526198296711),(677,1089995916138832007),(678,16242262243),(681,931039717146520359992090361896),(699,1675407238955171892),(703,131957033582792),(704,1080992019110232231),(705,128108541436072),(706,131957033337000),(715,71032915212461105579409543),(724,13577366650333038387277),(725,138553633456315),(726,13429734148749316948012),(727,7464827991973284322505618016829484),(728,8966104026352293486731),(735,65289816507437976481112200),(736,1139544311555875029),(738,1135039063399416012),(739,1135039063399415980),(740,1135037413930541228),(741,1135039063399170220),(743,72544072590570980107460746),(751,130307766091985),(760,16443400371),(769,1058442130840871051),(772,131957033410728),(773,1094498417932353582),(774,138554908508340),(781,940940819941187561208723243088),(782,124523528821360612035919904),(795,16443482301),(804,14351864145614343323654),(805,37783101309053563100954672),(806,14499438098204019736582),(807,14647012050793696149510),(808,14315123789751604543522),(809,14942159955973048975366),(810,15089733908562725388294),(811,15089887040847405711394),(812,3023169),(813,3514655),(814,3547451),(815,37782916774058281973399612),(817,309519165923712737481087778833),(818,2028448957264014187371642338213922),(819,3186967),(822,3547417),(824,1094500068475199642),(825,3416349),(826,3514653),(827,37781330205425513064038426),(828,3383583),(832,117659825176744),(833,3547423),(834,14499591230488700059682),(835,2150183021712667094620374800023562),(836,14794739135668052885538),(837,3187043),(838,7933045760948537917454),(839,8412728729037172129949),(840,3186983),(843,3350823),(844,118761685852295),(846,3350827),(847,1445681871819456550),(849,8215316761691995404733564278341698),(850,3481903),(852,3547439),(853,29319808829428677921341469),(854,3689583029963033214994),(856,3219811),(857,11584965138294637936671),(858,2744635),(861,309519165923766777377276010522),(862,9262121027),(868,3547457),(870,2028448957264014187361744988487686),(871,1044962121573015718),(872,1040450275608510665),(873,14942313105852063088706),(874,15052993570294320398402),(875,86870680715294),(879,3023183),(881,3481935),(882,3514703),(884,3689727162745442861074),(886,15436169350),(888,4169401060405654667278),(889,2842911),(891,3514715),(893,16241475718),(898,8560329705974331408578),(899,131950657454192),(901,85771169087516),(902,128652122570858),(903,15369060486),(907,436899745752383513),(908,2974017),(909,32644945066125572801159182),(910,1562807901146923050),(913,72544183293560019651870895),(916,15705358563),(919,133597307232307),(920,32342381650910976496189482),(924,1090000867430719627),(926,3449209),(927,8264979067335235330075),(928,436897544447148049),(929,127008023134343),(931,62870046267194771252543623),(932,123159664853081),(936,73450582312183786861117594),(941,69823509818040105039192202),(942,127005942538375),(947,2842959),(961,83572145831960),(980,1292566082363998234),(997,11585118278274758623261),(998,711652310518538270),(1014,127008090284233),(1015,37783211944482009621430304),(1017,12214943878),(1019,102263843504186),(1020,105562378387520),(1021,1418702609883955260),(1022,100617260490887),(1024,14315123807345938333762),(1026,119856029548634),(1027,123154564431968),(1029,1026919683100868776),(1031,1558304301049856026),(1033,128655075008587),(1035,70729281732942006387622062),(1037,8633918497494601515146),(1038,1135006073687965820),(1040,1040455772226904199),(1043,127008761258150),(1046,1094478076094898315),(1047,1135041810500346034),(1048,29319845722916825340444701),(1049,1094477526137757862),(1050,138554908508349),(1051,73450951463264434129682626),(1099,109411771653769707727052827),(1101,34156139261156903793066016),(1103,32342160285446053338234897),(1152,1094495120471548102),(1153,8264925050529462878257),(1154,864786795631353905),(1155,1504264404458881094),(1156,1026942225639678146),(1157,2629919),(1158,126458870825049),(1159,105565532897453),(1160,1080987066072694873),(1161,10551947470165694996502),(1162,1445681871819456526),(1163,1292568830941724704),(1164,1008925627771396248),(1165,1094503917638443206),(1166,8412692696941886718105),(1167,3383599),(1168,29319698112917294823981078),(1169,1589788262728384526),(1170,3383611),(1171,2892091),(1172,1080990364070584401),(1173,12282380345),(1174,8855477612254001168582),(1175,1026940026280878283),(1176,11142342353119804178449),(1177,1058448728514674830),(1178,1139544311555596466),(1179,133603213639863),(1180,309519165923712734181814820878),(1181,11806425149669892284448),(1182,8855419025868775497821),(1183,2482463),(1184,8855139778499468304443),(1185,792347517355601883927392223264),(1186,8670739917045080899614),(1187,10551947470165694996494),(1188,131952738099312),(1189,1040440377856114857),(1190,11142315338119512449038),(1191,1008911880251637793),(1192,1044962120431952007),(1193,106664641511558),(1194,123706803478673),(1195,129207851761754),(1196,1058469622188753101),(1197,133605831139541),(1198,11806479192865622130736),(1199,138554908508345),(1200,1711436585125765173),(1201,1657386792527454249),(1202,109962371203209),(1203,14430118089),(1204,1062978716085379211),(1205,1062978716488294539),(1206,1085496714558021771),(1207,1364608281359892494),(1208,102266998014131),(1209,19647258443765338347929626),(1210,309514328670813196232205615135),(1211,869295345343127687),(1212,1044962122311065775),(1213,11806208973589042167833),(1214,29319845722916825407553568),(1215,3121505),(1216,1139513522008596634),(1217,127008090284167),(1218,14362427526),(1219,118211594338439),(1220,3514721),(1221,2892097),(1222,123705729720462),(1223,29319845686888028321480733),(1224,2744623),(1225,2951794330158877687822),(1226,1292586425543950368),(1227,3121473),(1228,707150362641645626),(1229,3383643),(1230,2892123),(1231,1562782060006162458),(1232,3416379),(1233,2580767),(1234,3121499),(1235,138547727220860),(1236,1445681871819423758),(1237,878304192523108507),(1238,14765744323),(1239,1414228693312036890),(1240,792729753295634571),(1241,127005875388591),(1242,9335079443522806939842),(1243,3416445),(1244,123709622239385),(1245,788217906391629963),(1246,133606032556210),(1247,16309330098),(1248,103366643826827),(1249,842270997189091467),(1250,1589797059895312398),(1251,1589797059895279630),(1252,106664909947014),(1253,6899798441129872670736),(1254,1058448728581857446),(1255,96217939001483),(1256,102816082550923),(1257,1761475),(1258,1062978718233223343),(1259,1094504467595583658),(1260,19647258394225192422604814),(1261,1040432131049119886),(1262,3383631),(1263,4169401058205691543566),(1264,194069171585038),(1265,3416411),(1266,1094503917571162290),(1267,2951812335760220307470),(1268,1085494517078286505),(1269,1058448728716075162),(1270,1044962120432017583),(1271,1040432130981970062),(1272,1134992872366907451),(1273,1035913680564756539),(1274,1035930179346112573),(1275,1089973374874558525),(1276,29319845686869884500394006),(1277,19647110820264355939139598),(1278,846779545692643467),(1279,118209782038662),(1280,116560246309013),(1281,8265123215508995563547),(1282,16309330130),(1283,842269899086741643),(1284,1035930179481075739),(1286,3481969),(1287,1058449279075721355),(1288,1135030266030686301),(1289,129206173802669),(1290,1135039063399211180),(1291,3383659),(1292,94905289007684416478355482),(1293,11806208971939372072977),(1294,19647110820272602746191886),(1295,131955691233424),(1296,6494024117452704669832),(1297,34156139382775536758947882),(1298,87421711761561),(1299,37783211921949166198521888),(1300,65289669010057027776749704),(1301,122105197422654854925770786),(1302,102816753819802),(1303,106113543676058),(1304,19647258443769736931311642),(1305,720663361889640587),(1306,16616688737389691836617105506075492358),(1307,2170465435547780508135207559380998),(1308,11142315338119445266446),(1309,19647258394225192691040270),(1310,8633913992245169733770),(1311,14698438810),(1312,2580783),(1313,129207784136843),(1314,129207783759915),(1315,129207784038539),(1316,1139543212648317098),(1317,94018982895755),(1318,3481963),(1319,32644945066126123295170586),(1320,103915594293390),(1321,96218677321870),(1322,13355929156954310008879),(1323,3416427),(1324,1080959577744744497),(1325,8855301942176215605295),(1326,14020088508102268911676),(1327,1094495120404332698),(1328,13577366650333239574576),(1329,68917073748282960992985282),(1330,7084252354570109820987),(1331,792729752423358603),(1332,118211594215559),(1333,8412710712439907877058),(1334,1026942225505468625),(1335,8855301946026721869968),(1336,8412728726839155589314),(1337,12282282035),(1338,819742553893200006),(1339,105565532823704),(1340,8707727987383959380032),(1341,1026942225236975816),(1342,8412728729038447247554),(1343,69823878671839741896646823),(1344,34156139261147557071765518),(1345,8486326530506415726726),(1346,1035928531555958918),(1347,133603213631654),(1348,1094477526070542490),(1349,869297544030929050),(1350,1013397337668722827),(1351,119311374540934),(1352,34155991763778153507848224),(1353,133605361385687),(1354,8412683683694915035271),(1355,133605831188693),(1356,14430126281),(1357,1094498968359362743),(1358,133056142303399),(1359,3948044635120968810538),(1360,1292566082363932698),(1361,8634067138824709439682),(1362,11806479192865420607517),(1363,13356005721448725102666),(1364,109412682498185),(1365,109413823348873),(1366,133605831123122),(1367,134702725243050),(1368,29319698112917294823981070),(1369,2730433392477196206094),(1370,515043509127709532471063355532),(1371,12765709902292852490266),(1372,1013413832088191132),(1373,1562802403186245664),(1374,29319845736440270149648410),(1375,1139539913509396685),(1376,87421443252366),(1377,1657386792527601705),(1378,1099011914909311159),(1379,1657386792527863856),(1380,1585329197751697440),(1381,109413756493959),(1382,716157013416091787),(1383,3579064711052293357600),(1384,1657386792527921249),(1385,8966176068551893532811),(1386,8966176093294126874824),(1387,1085494518957400233),(1388,193520556646432),(1389,1504381501306388552),(1390,100616656593031),(1391,6789122479188067098759),(1392,12765561280205473407007),(1393,309517654212968340240143417392),(1394,10671570977),(1395,837770697841729702),(1396,37782510927659966457446429),(1397,87421510336545),(1398,1292583126337929242),(1399,1711436585126035541),(1400,1135040711928479954),(1401,1139544311555612853),(1402,134704604553426),(1403,76171292811814382176207058),(1404,1562802403186180128),(1405,100617193595046),(1406,869295345343209638),(1407,1508759207657734176),(1408,1044962122311065769),(1409,127008760471623),(1410,777500098112323837167787278395),(1411,1855536378965327952),(1412,1135040711928275127),(1413,517282369375238866231122870084985850134562),(1414,1711436585125773369),(1415,3579082725450802528270),(1416,29319845686892974311727121),(1417,436899746356125713),(1418,3579064711052024610830),(1419,986403780672577675),(1420,123709488275666),(1421,1135039063264878779),(1422,869297544366366874),(1423,123617277192009961460531234),(1424,4612172457219889520669),(1425,1058452027854921882),(1426,1288047087694594065),(1427,109413689344135),(1428,1504321037226606606),(1429,8412710713539151020189),(1430,2292172282847133573443739837628450),(1431,12765709907790410276893),(1432,1053937981860438159),(1433,37783212016548400826122288),(1434,7708172377343631389729685710012442),(1435,1657386792527462417),(1436,9298240006267967611082),(1437,2951812335760220307473),(1438,4169297444625050714129),(1439,8855477611151066710158),(1440,4612194984015260246045),(1441,12281389107),(1442,37783101309053012942479389),(1443,4169450593403546238990),(1444,71633466935078354268979229),(1445,123709488251033),(1446,37783101309053563839332412),(1447,7342218522535402225678),(1448,1558361476728324187),(1449,19647258430245742634549270),(1450,8560329705972183711912),(1451,76171292834334579537576138),(1452,873795096478564507),(1453,12349530163),(1454,2271899778577775247328590166507564),(1455,87971601719431),(1456,123705729687694),(1457,133053390708902),(1458,13577366650333239771216),(1459,12802603387139589029917),(1460,120960976511003),(1461,14497275987),(1462,34155991687204313848217632),(1463,12765709898993713274909),(1464,544757697290793403921059741836),(1465,14430126151),(1466,118211594018951),(1467,1089998115900416135),(1468,12323397936965664063568),(1469,60148007565958772825915424),(1470,98832305488410670100766730),(1471,9335079443521531822237),(1472,1558361475721683018),(1473,11806479192865622130720),(1474,102816485294234),(1475,2744641),(1476,11806479192865622065184),(1477,127006881423459),(1478,127005875314841),(1479,7969822195093433688209),(1480,792351448504734321265416347708),(1481,1022603762376592208827599511626),(1482,874050957662346575839704604746),(1483,1932097572362125344),(1484,1094478076094898330),(1485,13577366650333239771233),(1486,53199119357155448965939336),(1487,13097638680886774136866),(1488,1085494518957334697),(1489,8670987639222433071242),(1490,34156139337730741036646417),(1491,8597223195222067519686),(1492,14430027859),(1493,8265136760399987286172),(1494,123616834470152191827386402),(1495,8296297843674519892463142905856032),(1496,3689605547961170067474),(1497,1026942225639629000),(1498,8966176086144348250251),(1499,123159866687693),(1500,1049461873044013268),(1501,133605830336563),(1502,4169450606599229603872),(1503,1089990971021222086),(1504,8855477612254001307846),(1505,34155991763778151360233489),(1506,7158183480143924772998),(1507,1072111691360620170398830813226),(1508,1558304301117038618),(1510,131957033476273),(1511,12765561280206010277917),(1512,1860105407788875790),(1513,73451099037217024275710150),(1514,127556637868198),(1515,100067639132328),(1516,8296297843674519892464791837753376),(1517,986391685037899933),(1518,6973711533054597242971),(1519,176476985540622),(1520,8892389100502855794830),(1521,1657386790648487984),(1522,111232981829703800906448928),(1523,792729752825897095),(1524,123709488152729),(1525,1085463728873414798),(1526,1094503917571219669),(1527,119861331804371),(1528,1085463728604979342),(1529,106664104779910),(1530,1044962122311000233),(1531,1585388571379564576),(1532,1630361895557619754),(1533,1589821252104241226),(1534,29319845736440270149992480),(1535,1094478076094881962),(1536,8670987648018593210506),(1537,62871485144761566481203340),(1538,869298644146520221),(1539,70427603630808318149271692),(1540,118761685377159),(1541,1040428282691272873),(1542,106115288629401),(1543,10551947455322220896270),(1544,5829873742162616893457),(1545,1008921229120831632),(1546,8412701705241055789210),(1547,9298023808193931870364),(1548,1080990919330029743),(1549,1094498968359354550),(1550,551320579881437792454710525436746195861570),(1551,126458267320463),(1552,126458267320454),(1553,1094498968963571890),(1554,1094498968963571893),(1555,8966135553749580988598),(1556,127005942538415),(1557,7896008188952144519229),(1558,873794544507895942),(1559,1135035757280059467),(1560,8043465016613079097377),(1561,11806208973588706598929),(1562,18136064235225958058344462),(1563,1040450824424702118),(1564,69823878766432928203858114),(1565,1630414672719790122),(1566,15638126793),(1567,8855139785649448001595),(1568,76171182131347188388020378),(1569,127008760782983),(1570,1135026963334570077),(1571,12281339943),(1572,8855301948225745174700),(1573,19948751938826356519944198),(1574,129207784546474),(1575,86871082655759),(1576,1657386792259026961),(1577,1008885488952279121),(1578,1053963273782313164),(1579,1058469622188712090),(1580,102815075917981),(1581,8855274911783164182555),(1582,12987070831177165439005),(1583,1085496717980573866),(1584,12282052742),(1585,554660008826812758685718421535),(1586,1504264404458881038),(1587,864777994169081871),(1588,133052987965608),(1589,8486529200736387342511),(1590,837768498281513018),(1591,96218006151303),(1592,190770636734478),(1593,3394610781114079592462),(1594,8412526042313250930856),(1595,711653962940539014),(1596,7158183480145401471146),(1597,7158183480145401471149),(1598,465521978694990563564387024926),(1599,133055739748507),(1600,810742502202261534),(1601,37783101309053013345042446),(1602,864790096045736000),(1603,100617260753031),(1604,1135040711928258738),(1605,864787346394046528),(1606,873797845257543823),(1607,8892204438074592379039),(1608,7933045809332352131214),(1609,7084391984856363483200),(1610,105565532872871),(1611,1040455773099180166),(1612,1094503917571063974),(1613,1094503917638443174),(1614,102816753819818),(1615,101716571013289),(1616,87421443252359),(1617,121510666354899),(1618,1053962723422060682),(1619,6862977020473640075402),(1620,1139539913509134509),(1621,842269349196808334),(1622,846779545021571211),(1623,73450176591902203897405578),(1624,1585329197751664672),(1625,123159598211216),(1626,1008925627704213656),(1627,702645111263797276),(1628,981868288160776281),(1629,101717107974310),(1630,8264979100320718872634),(1631,227054520451086),(1632,963854992182468623),(1633,1504261105521393734),(1634,1504261105521393678),(1635,96217938911248),(1636,1089990971020861575),(1637,96217939001479),(1638,1585320401054203921),(1639,968374535870095503),(1640,1089990971020664967),(1641,73147945028910506480722063),(1642,8966104026349072146571),(1643,1139513522210095274),(1644,1135028616763613340),(1645,8633787863964255625246),(1646,4169450602747650056209),(1647,1040455770549117063),(1648,8412728724089973784721),(1649,8892141388779454971934),(1650,968374536943952026),(1651,1085496717980590253),(1652,990912328102027403),(1653,1058466873409249419),(1654,129758144512139),(1655,1053944579802652841),(1656,8892141388778314014750),(1657,914332989542072475),(1658,981871587366625310),(1659,990912328639144093),(1660,131957033476264),(1661,131957033476281),(1662,13355929156955920621615),(1663,8043492053604476100638),(1664,1094503917571219657),(1665,8523233530552564129959),(1666,8892393620047616409769),(1667,1135040711928242354),(1668,72544072590563283458965672),(1669,1080990919330029734),(1670,96768768655499),(1671,1135040711928217778),(1672,101167016427550),(1673,1035946675981058182),(1674,7121294485151041167390),(1675,129208119705630),(1676,15771877406),(1677,842273746303697030),(1678,9298167934925336166493),(1679,534855083523247080757034950800),(1680,131953609941073),(1681,129758144315435),(1682,869294795721678993),(1683,1288055334098952214),(1684,1062978719844090060),(1685,9298167905236373741599),(1686,837756402579759239),(1687,37783211921949165929889821),(1688,981886983818403975),(1689,8043618173089699971207),(1690,1932097572630626336),(1691,1134986279256858705),(1692,702640713217220636),(1693,68613661539609205741576364),(1694,4929100957977402469016370397888576),(1695,119860794843274),(1696,103916198355125),(1697,1058471821681836236),(1698,13023964328121953124412),(1699,13356005721448725102634),(1700,7084252339176946802713),(1701,873795096478441611),(1702,1080990919329906854),(1703,1040432130981437511),(1704,788217906391654539),(1705,1053929180330811422),(1706,8707921672960638042284),(1707,9298240006267967209642),(1708,8634098664021563957402),(1709,309519165923789311318398599185),(1710,1597578),(1711,129206173646957),(1712,37783211917454912755327005),(1713,68915893012529460567990440),(1714,9298253512116429856951),(1715,1860045476083662862),(1716,623995230677273731467394228391),(1717,623995230677291748065262600361),(1718,68917073748281861346967709),(1719,124806650757288),(1720,8412557571359201657000),(1721,133050571563089),(1722,65893947393870761792094364),(1723,8670843516337842946223),(1724,1099011914909573335),(1725,37783101309056312685330464),(1726,1012654900665982928595003260938),(1727,990912328102273181),(1728,1058466323049701515),(1729,68915671624569631903293594),(1730,788223404419457159),(1731,1094478076094898346),(1732,6457072074263658315806),(1733,1026942225505468620),(1734,1932106369059192864),(1735,101167351849095),(1736,6899884020519922909323),(1737,9298240006267967250602),(1738,5829819707764255350814),(1739,1040432681274720431),(1741,8523422685585540047020),(1742,8523413693229625057414),(1743,869298644481982494),(1744,1040437628540108969),(1745,127004197077022),(1746,8375664084311025746090),(1747,69823878815958778800079017),(1748,1094495120404078731),(1749,19647258430254539801411598),(1750,810742502202212376),(1751,1053941280395296874),(1752,68915929865476964667949194),(1753,623995229164649726271867469996),(1754,11142315338119512449041),(1755,981870484633411611),(1756,86446239585456102966550542),(1757,38884340828257813667862648739894386702),(1758,1008926170479853643),(1759,96768768655403),(1760,1053944579600277547),(1761,1008905284121591904),(1762,684626314707345437),(1763,711654509138894875),(1764,12323478983612450865166),(1765,225322920576877649162462814222),(1766,126455918198952),(1767,2951812344557387202574),(1768,1094502817254269129),(1769,1589796509132775446),(1770,1504242962169978911),(1771,1139544311555645621),(1772,8966176069101918019757),(1773,1008893184392421391),(1774,11806425149670160719904),(1775,1360113478899384351),(1776,1135036313881682090),(1777,117661368541318),(1778,41875225666782005104206695762565955729),(1779,19647110815760756311769105),(1780,941344690694856838),(1781,109412398870107956040917039),(1782,4868293345967603203088656224075916),(1783,56826413437437686773571754),(1784,16913424579),(1785,8965986917367544127627),(1786,1099011913835569335),(1787,264939118081437491310331551778),(1788,8744693534779314937998),(1789,50183144071448678265491975613448585263),(1790,6125889411706154261399130761199663),(1791,6936696433977169379421),(1792,86441553675605619815735313),(1793,15200626076825239814176),(1794,122408351372412926619615298),(1795,117654254264353),(1796,96218006151313),(1798,963873131104575521),(1799,96721961617860342659350576),(1801,13577366650333239713840),(1802,15200680128819680256048),(1803,123315045737123898500644930),(1804,8966081490760427208872),(1805,2482882998388219901117649700951444745789455002526386880559),(1809,1002837821905420541758345330720)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2576238,get4 s2576238 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2576238 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x22d2131c2471b21 0xa762e6827f9832 0x175c11785ff1659 0x163420a862512c2) (w 0x1b1450b89b7141a 0x257457186bf0d82 0x2112117c5a306aa 0x1bc660429d853a)) (q (w 0xd5433b8a3b01e6 0x15c42b488b48633 0x386c0eb435783da 0x1b044db833112c2) (w 0x10563628a0d12c6 0x105442f8de31881 0x8a42cf8d5704ae 0x342c0f682050502))) (q (q (w 0x1ffc4588889116a 0x105631088290b9a 0x121e30b86131665 0x37ec2d08415070e) (w 0x217c1aa88b51052 0x261220ac6210b56 0x175c2d0858999da 0xe1c6858617040a)) (q (w 0x105448f86bf0e56 0x22d42d5885f06aa 0xa7443b85cd0c8e 0x105645b88450c42) (w 0x343a2e8c2291b0d 0x8a456282d9155e 0x73c6f5858d10be 0x217a2ffc5a30c42)))) (q (q (q (w 0x8bc140834d0ba2 0x183c30b83570c4a 0x1aa439587450bae 0x22ec2ff8721142e) (w 0x73c3ff88b11112 0x168c14e882910ee 0x2b1a1abc845082a 0x381c70144158b42)) (q (w 0x1a040fd8d0a8ba3 0x16ec31585f705aa 0x22d442285cd1bfa 0x1a022ddc91f1176) (w 0x2b143178dd91b4e 0x16ba2ffc8b31bae 0x112c1a886170e4e 0x18741c5838d17b2))) (q (q (w 0x217c2dd86bf0e56 0x22d470388bb0bfe 0x1ffc45888b7108a 0x22bc14e882910ee) (w 0xd461ab88bd0c7a 0x5e3288691002d 0x16940f68d4d0416 0x8c467e8df70502)) (q (w 0x112e50b891f0b9a 0xd144e085cf04a1 0x217c56282d90c5e 0x222445a88bb0896) (w 0x17340e787ff1162 0x21dc42285871052 0xd441ab88bd053a 0x18f42e888ae853b))))) (q (q (q (q (w 0xd5c45e829d06a3 0x4643db429d90ee 0x22d21abc3611856 0x22dc225c8bb0a8e) (w 0xc4c49b45a5853a 0x2c344ae45af9c1e 0x1cd439686c9136e 0x16ee2d1835514c2)) (q (w 0x26242ed86150a65 0x173e36286c7141a 0xe3430b86191521 0x18f44578e070b9e) (w 0x8ba2ddc5bb117a 0x8be1aa85a3090e 0x73c3ff88b11112 0x18f422288ae890f))) (q (q (w 0x217c2dd8487117a 0x26dc5868386890f 0x16ee39a872d0d92 0x185c3128997070d) (w 0xd342dd85d70c1e 0x163411488451b0e 0x161c2a681cf0b46 0x38342e785ae8b77)) (q (w 0x30ea2d7c845115e 0x11142d745d18452 0x16ec45e863d115e 0x16942c3854d090e) (w 0x121e14e8877142e 0xd7c45684ed03ad 0x18941ab841706ba 0x15d42b982d90c46)))) (q (q (q (w 0x8bc2eb885f0c1e 0x22c444485a314c2 0x22f2117c1cf0ffe 0x1534422822f06a2) (w 0x1cac3a285a50b0e 0x8be43b829d090e 0x343414880871309 0xd46125828e853b)) (q (w 0x112c60c4357948e 0x173445b8845116a 0x21dc11782a11052 0x13b60418a06890f) (w 0xa742d2c2031309 0x20a42e687228b5f 0x161c43b822f0542 0x16ee45a8331090e))) (q (q (w 0xa722ffc0831361 0x16ec39488450402 0x1da41508829052a 0x161c43b822f055a) (w 0x9fc422429d890e 0x9fc2d7872884ff 0x161c14e885f09da 0xab44148769090e)) (q (w 0x21dc11782950542 0x13a4298422f8b9a 0x163450b8e1484ff 0x168c0e7828d0452) (w 0xac470c830a853b 0x22dc14e8397056e 0x80460c88bb0896 0x22bc2e68845116a)))))) (q (q (q (q (q (w 0x8bc31f88bd0c8a 0x195436d83cc853b 0x2e6c6a78438890f 0x285c372872b088a) (w 0x22dc2d1858d0e3e 0xa44225822900de 0x21141008c19051a 0x191445785cd039e)) (q (w 0xa54117863f117a 0x2ba14ec8b5053a 0x24b40d38ba707ea 0x1fc1e587d90ace) (w 0x22cc632890700de 0x16be32288af0b9a 0xd9c52e84f90f6d 0x10542c445bb869a))) (q (q (w 0x10562e68d0b040a 0x167c1fc8de10b5d 0xa0403b82290ed2 0x277468581ed050a) (w 0x105439a872b0d52 0x20a432288af0b9a 0x112c45a8845053a 0x2c220ac22f0c7e)) (q (w 0xfe413c8acf02de 0xf8c1f48b570b96 0x246c56a83cb077a 0x1c12315c5710c2a) (w 0xfe45ab83bd0b0a 0x2b4439589dd0b5e 0x7ec2c485a10c56 0x1da46858445040a)))) (q (q (q (w 0x112c20a82950546 0x22bc31f85cd1116 0x211414e88290c8a 0x105611788bb116a) (w 0x11343698e0515dd 0x1d1439585d50b52 0x174c2b98c1c8b53 0x22ba2d4c7450b52)) (q (w 0x105445b86451c26 0x16be117863f117a 0x217c11485bb1b0d 0x285c4db8deb0b1a) (w 0x22bc0e7872b0e5a 0x18fc45e85a30c8a 0x16a44b081d68b1b 0x1c7c50b89890e8a))) (q (q (w 0x16a614c85a31bd6 0x7ec3408df31309 0xb6440b8a87040a 0x258c2d785a910be) (w 0x105445b85a30b1a 0x20a442288b51176 0x18fc45788bd053a 0x22c4444822f0c8a)) (q (w 0xf22117c1cf0ffe 0xed4621859707a6 0x189c27488ad130a 0xb3c55685f70bfa) (w 0x16646768229066a 0x22bc44588b313ae 0x190c43b83550c82 0x8bc45c863b117a))))) (q (q (q (q (w 0xd5c2d28568853b 0x22e414e85e30bba 0x84c5aa429d845e 0xa421e9c5e70ad2) (w 0x26dc14e441583fe 0x151c35f86c1124a 0x10566c78414853b 0x189a2c6c10f1465)) (q (w 0x322cbc97d0c22 0x8a46ce898518be 0xb541e483351042 0x2c142fb8471059e) (w 0x22d4422888b1166 0x22ec27186bf124a 0x165c27488ad076a 0x217c5c486c1136e))) (q (q (w 0x190c43b8e070b56 0x18ec45e8641115e 0x169611788b90896 0x18942d6822b0631) (w 0x381439285a50bfa 0x20a456c859709ea 0x1b1c14e89b71312 0x22c44448b890d82)) (q (w 0x22bc70388b5117a 0x22ec32188770c82 0x22dc22585ab10be 0x8ae11788b90c76) (w 0xf6c18cc5dd0e09 0x28ac1148e050b36 0x262441483350a5e 0x1afc363829d124a)))) (q (q (q (w 0x18442fb8389059e 0x22242fe86130c02 0x22f444587ff1162 0x19044578e07116a) (w 0x217c45d864310ee 0x18ec45b844b0b56 0x1696115822f1172 0xa7434082d51721)) (q (w 0x19044578ce71742 0x22d4422864310ee 0x112c2d5885f1176 0xa7611788b90c76) (w 0x289c3a686191a69 0x2b645ae45ab8c4e 0x1b1c4db89890c4a 0xc642c445ad8d82))) (q (q (w 0xc4c702875d07b6 0x16b415783891456 0xa5c2d584f509e2 0x8ac2d2829d1052) (w 0x22c444488b70896 0x18ec45e888b0ffe 0x22bc70388b5108a 0x22e432188770c82)) (q (w 0x7bc0ae422b845e 0x4c046806f0fb2 0x1ffc4448985147a 0x21dc32088af1c0e) (w 0x22d4100885f0c86 0xa7611788b9108a 0xfe41e584470869 0xafc26e856d0ed2))))))) (q (q (q (q (q (q (w 0xa7468681170bce 0x22241008ad91c2e 0x381c45a88451162 0x138c2c3864310ee) (w 0x13e43db84e9115a 0x18ec45e8641115e 0x135a14ec22f1172 0x169c33b83350636)) (q (w 0x33f46fb823103a6 0x222442f829d1052 0x8ac0e787ff1162 0x285c4ee89250cf2) (w 0x165c36389890d7e 0x381c1c586c1136e 0x18ec45e864310ee 0x8bc45c8641115e))) (q (q (w 0xd2c2e884dc853b 0x1edc14e82d90232 0x138c27484f9115a 0x1b0450b89b70b2e) (w 0x22f40e7838b0d7e 0x22bc70388450c76 0x22ec32188770c82 0xa76115822f1172)) (q (w 0x16ac3098611097d 0x1f6416789748633 0x94c4c28c8f190e 0xa3468683130452) (w 0x211444582011852 0xa541158587116a 0x22f43218877053a 0x22e432088af0c76)))) (q (q (q (w 0x164221ac85f045e 0x249450b833916d2 0xabc71181d68897 0x8c422586bf0dfa) (w 0x10d4414829b052e 0x1ffc458888910be 0x138c14e822b039e 0x381c18c84e9115a)) (q (w 0x1904457864310ee 0x8bc45c863b117a 0xa4401389e8839f 0x94453f8681130a) (w 0x1374134836900ba 0xb6408c83470696 0x13e445687b7039e 0xa5418c84e309d2))) (q (q (w 0x22cc1158587053a 0x211431d88bd1116 0x19044578e07116a 0x22e445d864310ee) (w 0x81454341cf845e 0xb644e089850457 0x73c1a6835510be 0x21dc42288b51176)) (q (w 0x22e431d8643117a 0x9454341cf845e 0xa760888a2e845f 0x1672081c1030c91) (w 0x314221ac5b50802 0x2ab423a444b855a 0x278c59a44bf8bf6 0x1bf456444d7936e))))) (q (q (q (q (w 0x541f086cc8b13 0x106402184810166 0x56c29785310c4e 0x1d14098812f02ba) (w 0x249433a865b1312 0x3e427c83370d72 0x13a44fc404386b6 0x1bcc22b412f820e)) (q (w 0x1afc33c8b248263 0x2f3a20cc2ad0716 0x3e419b448189d6 0x1c243418b248b2f) (w 0x3fc08145a58a62 0x40e0dc839c81ff 0x169e274810709ad 0x325a2d5c3fb0999))) (q (q (w 0x381451545ad8a8e 0x41c4d785a68b5f 0x16ee1fd8ae08b4f 0xcd222dc45508b5) (w 0x2f45d845d18462 0x2b205ec339066a 0x13a456445d380ce 0x17ee10087288bc7)) (q (w 0x173e1c684450b9d 0x373a315c2231601 0x175a33ac07707f6 0xbe418546778c2e) (w 0x1fc4a346cb85e6 0x1c1635c865b0d9b 0xce2391c3fb14a9 0x1c96118894d1482)))) (q (q (q (w 0x1076274841d1c01 0x1c9e1b4836d17ad 0x248c299473b83ee 0x1e4612389fc8e9b) (w 0x19ea3ffc3cb0ad9 0xa4412e482189ae 0x22c602781529053 0x9722dec5bd0b39)) (q (w 0x9246c248b39956 0x16f612185bc92eb 0x261622384450eed 0x1f3a4cbc07f050d) (w 0xc743c349b180fe 0xae40f9829093fb 0x7ac0068db0940f 0x28be00681249417))) (q (q (w 0x290616182c71015 0x23a252ac1011455 0x1dc3bc4a7f940a 0xa7c03b8a3a958f) (w 0x2b8e0e5830a95a3 0x1d8a577c4451105 0xfec2644b0180ee 0x23cc46288ed09d2)) (q (w 0x2cb61fd8ab68993 0x2cce3bd84e90ed5 0x23f259accff0fd5 0x23225aec7c306c2) (w 0x24ea5b4c7c301f6 0x303a4c5cac91316 0x2e862758b918262 0x2e9e27b84f30da9)))))) (q (q (q (q (q (w 0xc625e5c4e30a61 0x1a0c6074bd989f2 0x36622380d8983b 0xc3a615c2311101) (w 0xe3461dc1ed0626 0x7ec4194c8f850a 0x330650685d6992f 0x5422e9c2c30ba5)) (q (w 0x1c0924ce780ce 0x34d601b80a699ff 0x2d761c4893b16b9 0x4aa6a7c4f90f89) (w 0xd3413d4d85800e 0x3666083883c9b23 0x339a6cec0690299 0xbdc2194ce786f2))) (q (q (w 0x1414063814c85ef 0x369e06280e68a0b 0xc3a571c95315c5 0x1c1ec4db1842e) (w 0x37de1b78dd89bc7 0x3425c7c327171d 0x13a418c46698cd2 0x7140e182869bf7)) (q (w 0x380e16a830c9bfb 0x4544034e078642 0xbde17b81509c17 0x2fc327866f0219) (w 0x63c0cb8754817f 0x1ca410281d0821b 0x19be27488f28c9f 0x58a706c2d7068d)))) (q (q (q (w 0xda46404163810a 0x31c0784e0f86da 0x34004870a9c23 0x2b360878acc9c27) (w 0x385600680090e0d 0x2304401888d0cc9 0x386627286d48ccb 0x386e47c84e9118d)) (q (w 0x38761bd82750299 0xebc00783ab1745 0x388608586529c3f 0xc9c6d8cdb101dd) (w 0x38860848e209c47 0x1aca712c1770f61 0x13ac3d846b38462 0x199e33388009c4f))) (q (q (w 0x2b8222bc4eb08ad 0x1fe238ec2310e3a 0x99c5054e29822a 0x38b65e487e49c57) (w 0x5dc717c0f902b9 0x307660e86f89c63 0x2cf222bc45702ee 0x38c259ec3fb01f6)) (q (w 0x21ac3f287c100fe 0x1fc0bb8db89c63 0x38ce43087db0f72 0x26562758995181d) (w 0x38d610f82130ad1 0x38de0bb81810ea9 0x1f9a103c2071a99 0xa140ae8d959b2a))))) (q (q (q (q (w 0x38ca71cc6a90d06 0x34ac3f54e3b981e 0x21b411888f49a57 0x21c44a387ea9c7b) (w 0x314c03b89389c7f 0x30745974e418eda 0x16fe2df830c983b 0x304671b8c110ead)) (q (w 0x1f9a721c07f0fa1 0x39163e887eb1272 0x282a61ac2311869 0x1eba723cd570aba) (w 0x392e6dc8e499c76 0x1dc2726c55d1aa9 0x16845404e4f8302 0x5cc3dd4a818452))) (q (q (w 0x1d8407c87549ca3 0x10da729cc5b0546 0x1f2c3e84e558dce 0x38fc2988d391c76) (w 0x268432d89891c66 0xa1462786a10d4e 0x1ea46dc4d39989e 0x280c46c87bb06b6)) (q (w 0x284469c88630fba 0x26543b547a9989e 0x26544644a038eaa 0x6047004d398f86) (w 0x1bdc32d8ae11666 0x10760c0841c9c77 0x395e3cf81951105 0x39660c1817d0f15)))) (q (q (q (w 0x396e0c181950efd 0x1e4c3c486cd0efd 0x3400488049cbb 0x5f40bb877c900b) (w 0x1dfc0c487a49cbf 0x239470a4e619cbe 0x1d84366876a9c2b 0x15d40e18c4a9cc7)) (q (w 0x15d615185db050a 0x312e43686cd1191 0x3972402c8c31009 0x12c43a94e5d8962) (w 0x39962978531088e 0x37143be81930ea9 0x25413684109b8b 0x39a625887a29ccf))) (q (q (w 0x39263e88e431c91 0x34da735c4b10f11 0x39b6299852f09d2 0x39b473284e91cd1) (w 0x1f1c03f8c0e9cdb 0x14c422289109cdf 0x1dfa488c5270a5e 0x1d4a738c1810326)) (q (w 0x39ce738875702fa 0xa1273ac0770ed5 0x23243b58e750546 0x39de1838d4c9ceb) (w 0x64c3c984e90f45 0x1bcc5e44e799666 0x32273dc15d0de7 0x39f60a581510926)))))))) (q (q (q (q (q (q (q (w 0x39fe0d982c10739 0x386c46482a31ab5 0x356e31084e91666 0x3762740c5471611) (w 0x256c57b4e8386ca 0x11cc5028e858a8e 0x12940148c209d0f 0x11cc7438e89861e)) (q (w 0x12345784e8b839e 0x2a4c25285651d1b 0x2bc2747c473061e 0x3a3c3948d7915ea) (w 0x3a2e74581cf08e6 0x257a747c48d0985 0x26143464af595ea 0x5540338e91989e))) (q (q (w 0xf442618b2b091e 0x19c42528c211a5a 0x2bd42fa8d6f1526 0x11cc5028df10a4e) (w 0xf0c2488c54891f 0x10b46c5495f92be 0x16c02684d904f6 0x35bc4a986711b52)) (q (w 0x3a1c4af85f50bf2 0x11cc502848f0e86 0x73c1cc83970722 0x190c745831f1be2) (w 0x1442247c17d01a6 0xc8c744895f8646 0x123e24781cf08e6 0x1cc22782a31271)))) (q (q (q (w 0x2b2432188b89d17 0x13a436686790dfa 0x3a4e45688bd10be 0x1a0c72489131c65) (w 0x149c50889110e12 0x398c1518c4a9c93 0x1c243548683050a 0x313c4c285331d2b)) (q (w 0x392c0ac8e329d2f 0x1c2437e86831336 0x149c5088e491222 0x14cc7368cb882b3) (w 0x26140ae86790dfa 0x55407981b3189e 0x261458a415382a6 0x32e46664e33989e))) (q (q (w 0x33367328e6d1666 0x13a408384b11579 0x5f4402881d18da 0x38fe71f88cc9c93) (w 0x392e16081b31569 0x399618f880b1b65 0x248e62789231999 0x39b662789850871)) (q (w 0x24b44ee83cb1c96 0x109c48883bd0dfa 0x1940a984e30a36 0x79c1ba82050396) (w 0x17cc72480c91a9a 0x37c4293830d05aa 0x11a40ac8e9308de 0x34c0be848f0c86))))) (q (q (q (q (w 0x54c1de851a9c97 0x72c25180650986 0x322418882050aca 0xc7c0648df10a4e) (w 0x17cc73b415388de 0xc7c1c88e4902a6 0x34c23481591c96 0x190c0be848f1d26)) (q (w 0x392e1ba8e7e82a7 0xc3c73fc5650949 0x3a641e78e8e9d33 0x3a3e29384a5093e) (w 0x3a4257acaf50bf1 0x171422f804b015e 0xf3c55484c30786 0x254c74284a5093e))) (q (q (w 0xe641cb839115ea 0x28143a18e8f063e 0x3a4c069852702a6 0x37c4321817d091e) (w 0x7b472e8e9682a7 0x3334384830f0d06 0x34c0ac8e491c96 0x3a2257ac64302fa)) (q (w 0xc3416a8af508d2 0x54c0be848f1d26 0xe84024857495eb 0x312c7318439086e) (w 0x1a0c4ee8a0d02ba 0x1c0c06680cf0d52 0x333449187090dfa 0x5f40698c4f130a)))) (q (q (q (w 0x109c6fc827a8aeb 0x4ac02c80530a36 0x15d40338de502aa 0x11bc0ac8e490192) (w 0x3a4c069852708d2 0xc7c321817d091e 0x2bd41c883970732 0xf0c22f80ae8aeb)) (q (w 0xf4425384c31c66 0x129424f83cb1552 0xe5c2ba8c21183e 0x190c0a98af50732) (w 0x123c74980d30a4e 0x28544b4415382fa 0x15d603080b1014e 0x248e6278e951999))) (q (q (w 0x2c44b389191a25 0x56449181b300c2 0x11a423789ff0c86 0x7b410b81f90426) (w 0xc8c293830f1d12 0x34c749815312be 0x23320a9c48f02fa 0x14ca0acc871020e)) (q (w 0x109c28d448f9252 0x2aac1f984a29233 0xf0c2614923807e 0x7846b48afc92bf) (w 0x285618f8db292d3 0x2aa616c8e83061a 0x2a1c555c20518c1 0x1ca46b78df315eb)))))) (q (q (q (q (q (w 0xb6455488171a1e 0x2bf41918d6a95fb 0x2aa616c8aa9102e 0x1aea0a9c27d02a6) (w 0x125a625c4f901f2 0x353c47f449786ea 0x14cc22288fa9a27 0x19e437e848e9ad3)) (q (w 0x379622387789b67 0x23e2719c07f13bd 0x35a2724c8710462 0x11044004d699ba6) (w 0x205447184f10c92 0x111420b88fd1142 0xffa20bc52f0a66 0x1b6c36e83cd0762))) (q (q (w 0x111471986cd0872 0x21bc40c865500fe 0x1a0c4ee88fb114a 0xec620b87090dfa) (w 0x1041ffcaab16c5 0x33406783b10dbb 0x12c42c3817d1ad2 0x265a555c1530c86)) (q (w 0x1c24354886f0462 0x33c36e84170762 0x7b40be8d69019a 0x54c555854d1a9a) (w 0x23c21d8c4b10c86 0xec61d8841782a6 0xec4191851111e1 0xf2c5d443b182a6)))) (q (q (q (w 0x265e03f8ba08dbb 0x1d3603f84450e99 0xf544c18cfb0ad5 0xd24183824118c2) (w 0x35bc6204aab868e 0x2efc74c4ba19646 0x48402d859f153a 0x72c169824d1742)) (q (w 0xc34187820513a6 0x2e862ad8566953b 0x8a454583cb1b36 0x277414380f31cda) (w 0x1c2437e86a91c72 0x7b462789850a66 0x11dc2e24ba9861e 0x18c545827b0242))) (q (q (w 0x31a41b282c10482 0x72c54e854d1752 0xc3418782d3040a 0x2aaa23bc9d30a4e) (w 0x5740798b230a9a 0x111429987090d06 0xe44634807f11f6 0x190c0e78477063e)) (q (w 0x34c0be81530762 0x35142974417882e 0x6cc1ce447789f2 0x77c6cd4aab86ce) (w 0x105c478832303c6 0x32fa0a9c1530762 0x54a1d8c6fd088e 0x9342cf41538962))))) (q (q (q (q (w 0x2ea646e880a882f 0x23b45dfc07f1869 0x240e54cbf90d2 0x38ca6a2c00d03d6) (w 0x18fc0a94d6987f6 0x12941f284c282a7 0x32f44304dd3893e 0x151414c8b9e997b)) (q (w 0x37ac530896112c6 0x26dc68c87e50b46 0x1c0c37f8a17141a 0x1f9c22285330dfa) (w 0x1fac3ef87c90c86 0x320214cc1530fa2 0x183c3124b9f9c06 0x249450687451736))) (q (q (w 0xb3c1a685d10d6e 0x2e7c1628969073a 0x1fac0fe87e50b46 0x1f8c72586430fce) (w 0x32225cfc1530fa2 0x258c2d44e399cee 0x33f450b872b14c2 0x2e7c1918e390a82)) (q (w 0x1f540fe87e50b46 0x1f8c22287df0f92 0x1fac3e886430fce 0x39c43ab87e902a6) (w 0x34c14c816f1cc2 0x150a14cc4b102a6 0x258c52e862306b2 0x285c50689b71bd6)))) (q (q (q (w 0x14bc37e87030dfe 0x18fc14c4b9f8b46 0x39766e383368533 0x1fa2731c4450fcd) (w 0x54c14c8e6d926e 0x37cc11586d69ce3 0xc8c18f8c810fd2 0x39de0a98e710532)) (q (w 0x3a0e6ec87291ac9 0x32041b28e770fd2 0x54c738831f0646 0x271a0a9c63f0532) (w 0xa6603985210546 0x10a4e3ce031b59 0x343c3be8e71859e 0x1d4c4e381e51c96))) (q (q (w 0x151c6a681ed0532 0x1e243c687810f2e 0x39de321879f0f46 0x1df4742ce4b138d) (w 0x1e747458c4b0ea6 0x1e7c3d187891cee 0x39de28881530c86 0x39847258153138d)) (q (w 0x13c2ef8c069d1f 0x355c2b48d55049e 0x3a3a2efc1fb0a8e 0x39dc0c087530a22) (w 0x9cc1654c0782a6 0x6bc24b839c9cef 0x1574703800c892f 0x280c1518d389d1f))))))) (q (q (q (q (q (q (w 0x125c4c28c4f0f52 0x1574293827d1cee 0x1ea416081028f53 0x399c6878407059e) (w 0x33b474781e504ee 0x151c6a681ed0396 0x40e3ae8df10c86 0x36bc4058e8b0ee1)) (q (w 0x3854636881d1a1e 0x19c40e747a99ade 0x21b420e88c9022e 0xc3c0f6829911fa) (w 0x356c08b8150883b 0x1d643bb8b9f09c6 0x1dd43bd87610ede 0x6bc1ba8065083a))) (q (q (w 0x1f0a032c1e70c86 0x228440a88e30086 0xa6447e886d083b 0xc3418782cf03da) (w 0x1d8462587768eb3 0x1d643ba87550ef6 0x380c3d481db00ca 0x40c321875d1be2)) (q (w 0x35e41eb4065980e 0x159c5cf84e91186 0x157c2a7855b1012 0x36bc687880b0782) (w 0x35bc70a8c6d103a 0x40c3ae86431c0e 0x1744718454f980e 0x32c438486830cba)))) (q (q (q (w 0x190c18682cf083a 0xe741a68e4b0206 0x1940dc854f0582 0x11dc3d7441d980e) (w 0x190c20e886d10d6 0xe741a68e4b0206 0x1940dc854f0582 0x363435c441d980e)) (q (w 0x1f1c11880f90672 0x107443888f911fa 0x392c160839d069a 0x40c03281b90a9e) (w 0xe72032cc070c86 0x33b4747827704e6 0x190c2a38d4d0396 0x24e220ec75d1be2))) (q (q (w 0x125c14a8985189e 0x1d843bb87710022 0x1d7471b87750ef6 0x5bc20e86430302) (w 0x190c7038e1488ef 0x1a8452b8722892f 0x1fc6bc8287100a 0x7b42af82310b46)) (q (w 0xc3c4058d6f1b5e 0x125c0e7830d1c0e 0x31b224bc41d1c96 0x125e72584971c0e) (w 0x392c24b8e071039 0xb3c0f68bbe892f 0xe741a6830d061e 0x1ef4703800d0582))))) (q (q (q (q (w 0x11dc24b87c10f5e 0x1940b78177083a 0x37c4603875d15c6 0xdf61be839c80cb) (w 0x2182032c51100c9 0x31a223bc7af01f6 0x39c43e2449786ea 0x229440c88e710de)) (q (w 0x1f122a7c8ff061a 0xa643bc46a182ee 0x1d6618781ed11f6 0x55459c8c7f1d31) (w 0x247404f84050296 0xbd407580e70df6 0x274c18688e918d2 0x1d64725876f9176))) (q (q (w 0x1d743218511073a 0x391c6aa4759835e 0x1dc61b983751ade 0x1e8413e85110eb2) (w 0x1d660a980650c86 0x1de4725875d0edd 0x1dc41ce87590302 0x54c3d081af04fa)) (q (w 0x1d6603285110c86 0x1d6403286a10a9d 0x10e458185da8eb3 0x1a9c48f86e50e56) (w 0x23ec03f8445050a 0x35340f6839d052a 0x1dbe0d785110a9a 0x14443b78373092d)))) (q (q (q (w 0x1d640a980650f42 0x1942a784978c86 0x19603284970d42 0x286224bcc110a9d) (w 0x38ea2a7c67b1342 0x1ccc733879307f2 0x14442ec89c71d0e 0x1e243a9844f0546)) (q (w 0x33b42d086430f3e 0x1d244c181530f06 0x151c03284a70a4e 0x271c16285de8d43) (w 0x9f43508e4b0366 0x1e8432181530a4e 0x2d6c02145df82a6 0x1e8c2ef8e5f0efa))) (q (q (w 0x1e5c3c0878d0f12 0x144420e45df82a6 0x3ac06282de883b 0x6bc20e86a1861a) (w 0x14440814733894e 0x40e2ef841d02de 0xb7c01e82f501d9 0x177c399849685bf)) (q (w 0x280217ac10300ca 0xc3424f80eb0912 0xbd40dc88bb092f 0x129c2ef87330206) (w 0x3a2c42f410380ca 0x3a2c3a942f5917a 0x1e243d1879f0f3a 0x1da417a88b88bbf)))))) (q (q (q (q (q (w 0xf42df42f5916e 0x7ec68f83cf035e 0x127c18784a308de 0x129c2ef82f51306) (w 0x312c7428cb68e67 0x1e8c3ce87890f3e 0x190c08180650e66 0x18443fd475982a6)) (q (w 0xe74167834d0ba2 0x6cc3ac82c512d2 0x1e7462585a3196e 0x1ccc3c487a30f3e) (w 0x54c03286430206 0x10ec35a86b28eb3 0xf2c402807f07f6 0x2a4c1678daf18da))) (q (q (w 0x73c1868e070946 0x129c5c78e4b094e 0x312c42f46b58372 0x22dc45c87b7117a) (w 0x6e435a876f892e 0x129c0a987330eb2 0x1ad6081864300ca 0x260c25183cf05bd)) (q (w 0x129c2ef82f5061a 0x129c35042df8a22 0x1e840dc876f0372 0x190c08186b505be) (w 0x1960a98065094e 0x5740f68e531bbd 0x1c243548683061e 0x54c3cd41038a66)))) (q (q (q (w 0x17cc74488b485bf 0xb2c1338de105eb 0x9f41868771073a 0xa643b94511835e) (w 0xa6618781ed11de 0x190c14c81810ee5 0x36c4288429980ca 0xb7c0d78299094e)) (q (w 0x40a14cc0650c86 0x190c6088c4f130a 0xa410441038532 0x129c0e784a3061e) (w 0x11bc10b85be8a23 0x144445a849f061e 0x9f414c8103094e 0x3782081c06505be))) (q (q (w 0x1dc41ce82cb04ce 0x19408188f08533 0xb2e62782828207 0x202a16fc06505bd) (w 0xc3416a8d6f1c9a 0x2b8c51085748a23 0x144456e8037058a 0x9f43218e4b0372)) (q (w 0xbd42cd45759be2 0xb041ce826904ee 0x40c0dc830d0a22 0xbd616f827d00ca) (w 0x7840ef82c506f9 0x6e42ba82f506fb 0x194478810305be 0x23b474587728207))))) (q (q (q (q (w 0x190c477886911e6 0xc3416a8ba885eb 0xc3c0f68cbe8a23 0x25a41ce82cf069a) (w 0xbd47258511058a 0xb7c0818065035e 0x236c02187be85bf 0x21a4479880d1132)) (q (w 0x23b462587be8087 0x190c477886911e6 0x40e081806505be 0x23c216fc5a311ed) (w 0x3912032c10300ca 0x36543ab844f189e 0x7ec40541038fce 0xbd61868e07061e))) (q (q (w 0x1f8432181031c96 0x7f43f281530efe 0x371c2d5410380ca 0x19745ad85d08a23) (w 0x190c3f38a5d0e9e 0x40c3d284f906b6 0x1f443f581fd0fca 0x1f8c03287e900ca)) (q (w 0x16a400b406580ca 0x1cac3a2896312c2 0x37ac3908a170d52 0x151c3ce82310b46) (w 0x1e043cb8e390a82 0xc7c6d682570f1a 0x1e7c3c487a30646 0x54c03283250c86)))) (q (q (q (w 0x54c03283250f36 0x54c03283250f42 0xc9449b40178c7e 0x2bf2081c8f100cb) (w 0x5c13e87a1192e 0x7f60a9879b02a6 0xc8c13e8afd0f41 0x7f60a9801703fa)) (q (w 0x72c6878df31add 0x20cc6f88969102e 0x2a2a12bc2d91d02 0x1bec6cd8241022a) (w 0x15a22bac32511d2 0x232a2d4c1fb043e 0x2a2c47b8121132e 0x366c0fd8241153a))) (q (q (w 0x23a43e286fb061e 0x1d7412b86431176 0x95c2ba827d064a 0x7f4192875d04fa) (w 0x25bc1414257802e 0x16fe3de8e128b57 0x177e1b381af0739 0x95c00b810303f9)) (q (w 0xc943ae85748207 0x40c03281770f8a 0x194478801703fa 0x19631f801703fa) (w 0x54c3bf83251cd9 0x337200bc065002e 0x298461f40658b46 0x1f0a081c231178e))))))))) (q (q (q (q (q (q (q (q (w 0x23220a9c755089e 0xa8c08141fd94ba 0x40e3aa87c10f86 0x21ac43682a300c9) (w 0x1202032c7890ec2 0x93a12bccb916ce 0x54c081424f9496 0xd6c16f86288207)) (q (w 0x1bfc50689b70206 0x344c29787090e06 0x23fc6e2806511f6 0x43c6c78ae282a7) (w 0x67416fc16702d6 0x399a240cdf1002e 0x15740b6880b00b6 0x7ec5718ced148e))) (q (q (w 0xc3418782d5040a 0x37c400b85758a8e 0x2e9452282808d43 0x2f3c3b546b58546) (w 0x266c35a87610eaa 0x14bc38486fd0d52 0x11a423985f31422 0xc3418781ed1d12)) (q (w 0x371429388b511de 0x1cce32186a10902 0x2a4c23482cf04ad 0x39ac3a48e89061a) (w 0x1ccc2538e69196e 0x95e24085270d42 0x231c07988e10ce1 0xd6c3e583370ba2)))) (q (q (q (w 0xc3416780650206 0x24c447e40658cba 0x2834032877b1c92 0x14cc38487030d52) (w 0x73c18781ed130a 0x190c12b84811b8a 0x333449387ca80cb 0xc3454982cf1972)) (q (w 0x39a465b8e6b0e92 0x37142938065094e 0x274c16f40658902 0x19400b819d1176) (w 0x1bc39c816c8207 0xa8c5d282850b42 0x1aa43bc83ff0d6a 0x14bc187870903da))) (q (q (w 0x190c00b88fb1a26 0x33b44c28b4884af 0xc3c251856513fe 0x39a465b8e6b0e92) (w 0x190c2938257094e 0x40c6e2806516ee 0x1de403b89e084af 0x128c1e589851222)) (q (w 0x39a465b874909f2 0x371412b8153094e 0x19432185270206 0xb7a032c06511e2) (w 0x5aa081c1a71be2 0x4740b441538102 0x1d7457142578102 0x17142148df885bf))))) (q (q (q (q (w 0x54c16f44818b8e 0x37c40328017034e 0x1a84104830e8d43 0x2d7c13e810306fa) (w 0x40e00b8065034e 0x22ec104cccf02d5 0x19400b81a70206 0x3bc6d8803c80cb)) (q (w 0xedc1dd84c10207 0x14c6c78ae313fe 0xdf60d1816702d6 0x59c0b5805318c1) (w 0x1940d1837d1942 0x59a032c0170a4e 0xede0ce837d821e 0x23121ddc5471c71))) (q (q (w 0x14b437e899b0996 0x102c5d184c91cf2 0x17cc2b384c3077a 0x129c67d846908de) (w 0x26140e784a316ea 0x9401383110c86 0x59c0b580f30226 0x9f40ce83b718c2)) (q (w 0x19419280170a4e 0x4745028670833b 0x17cc2b543b788e6 0x1a861cc80648993) (w 0x1d0a35ac0530121 0x5ac02986b5195e 0x5c13e81cf02ce 0x2dd2399c6a1033a)))) (q (q (q (w 0x4a44ff873988e6 0x1d660b3816b00a6 0x6743508733116a 0x76c732419d802e) (w 0x1c3e38783231be2 0x5c0ce81a716be 0xfbc01f406580ca 0x1921f7c0a7015a)) (q (w 0x5c0ce81a702a6 0x5aa0cec8bb00cb 0x2ddc35ac1670d6a 0x1a84032801704fa) (w 0x672032c06511e2 0x5c03281a70412 0x67600f8de880cb 0x296a218c2790861))) (q (q (w 0xacc2ff46a184fa 0x1cce0078d5c8bff 0x16323aec8dd18d5 0xb4c3a8458d8336) (w 0x1dbe17c8d408ea3 0x379a2a1c1c90a85 0x5cc59e477182fe 0x1e5e0f08d6a8f03)) (q (w 0x150a0d1c1a302d5 0x63c57445438aae 0x1fee0bb89948f53 0x5aa40bc447086d) (w 0x22ea45bc16719a6 0x732493c065126e 0xd946f98d8712ee 0x22ec16c8a151be2)))))) (q (q (q (q (q (w 0x249e0328017124e 0x72c02a83950691 0x5b4399830f1b1e 0x47c6648d1a9263) (w 0xe64187893102c2 0x22dc4938065002e 0x5e00b892700ca 0x37cc74182050e1d)) (q (w 0x2a1c1868a1506ca 0x5e032801705b2 0x5a032c26d1415 0x34cc61041618c7e) (w 0x363c4ff426d983e 0x22de0b3816b00a6 0x22ba493ce4111a5 0x1362498c64502c2))) (q (q (w 0x390249cc4db19e6 0x153c0ae49699206 0x25be1d685f48a9f 0x2f6a4bbc0fd0f8d) (w 0x9dc6ab499586ce 0x1efc07e88c4932f 0x27360f989cc938f 0x31e24f0c2011a99)) (q (w 0x972501c2491636 0x39443ee4a199852 0x14ba522cc110eda 0x240c46a4a4b89d2) (w 0x128a52dc1a70356 0xb644784a8b8796 0x23142fe8d78953b 0xd6c1cd84ef0c4a)))) (q (q (q (w 0x1dcc66e88d08737 0x6bc0d981b70f36 0xe6c4bf8c5c836f 0x15cc35181d68737) (w 0x26dc2ea89610c1e 0xaac38186ff141a 0x1dcc494848f054e 0xe6c3df81b70366)) (q (w 0x226440688d1121a 0x2f220dbc16f11b6 0x29c424f41d781fa 0x218a153c47312b2) (w 0x2364155c8d5124e 0x69e0d581a714b6 0xfe40d5c47309b1 0x1aec52784e31422))) (q (q (w 0x234c1ad80f90b46 0xe6e3dd88630fba 0x165a247c4ef09ad 0x58446b46a386b6) (w 0x23641cd88d4924f 0x1c6e1fd871a8737 0xf5467d84c90621 0x31845ba8983040a)) (q (w 0x22dc0b3810f02d6 0x1b4636883c88993 0x1d624b0c4b9092d 0x129c5b544c98992) (w 0x20ec0b088d88eb3 0x25fe54b8af09077 0x7c252dc4731272 0x1a1435686930002))))) (q (q (q (q (w 0x155467e4001838e 0xb9410680010aa2 0x1acc19c828704be 0x1a94000c231129a) (w 0x19ec33f89a114ae 0xb3c35941c7820e 0x97e0b088d0841b 0x2f22172c4670519)) (q (w 0x13ac5648467933a 0x36dc3ed455581fa 0x97c12e46859b8e 0x1dc6de8dce84bf) (w 0x1fc0e386cc8d27 0x9743228926838f 0x14860c085208d67 0x249e31f8aa90d65))) (q (q (w 0x69a12fc64504bd 0x224c321863f0aea 0x1a8a0d3c3990c8a 0x15d618682cf0e0a) (w 0x1eec2a38a5b117e 0x20ec43186430736 0x1f741cc816f0c7e 0x24c4359825f034e)) (q (w 0x249c12e81610c8a 0x22fc32d8e008e0b 0x7b41428e870d4e 0x240c03982ab061e) (w 0x1f7438281b30eda 0x20ec0b78399034e 0x190c46a89310c7e 0x249c12e816110c6)))) (q (q (q (w 0x69e12f86b30c8a 0x1e5445f81710ae9 0x1eec2a3841d14b6 0x1f7441d88630736) (w 0x97c35981a70992 0x191431f89310c86 0x6ce493825d02c2 0xaae46a89030555)) (q (w 0xb544058e4b12d1 0x234c187830d03f6 0x218c46788d504ba 0x202c7258298883b) (w 0xc3c18681fb05aa 0x20ec0d9841d0a8e 0x97c35981a7119e 0x584322863f0c86))) (q (q (w 0x17120d9c92704ba 0x2c412a827b0852 0x15b212ac92307de 0x260c10283d519f6) (w 0xe6c155806704aa 0xc8c73283bb0722 0x13240d98397064a 0x233c359825f034e)) (q (w 0x249c12e81611262 0x1914321863f1076 0x6ce11d8a0a834f 0x24dc1c88e831429) (w 0x956478863f05b2 0xe4469d823b1bdd 0x95460c8c29072e 0x1d7212ac1a70c86))))))) (q (q (q (q (q (q (w 0x69c478830d05aa 0xa6612a886884bf 0x10c2f981af036d 0x12c3f185a1183e) (w 0x373411e828f0116 0xa6447988dd11de 0x22d4167816f0c8a 0xe7416a8d0d03e6)) (q (w 0x37c420a895304aa 0x69c12f863f11e2 0x3432021c30d0c86 0x393c63a41b783e6) (w 0x335212fc1f31a2a 0xa666d4828f16b2 0x23cc462865d0b4d 0x14cc3f187090dfe))) (q (q (w 0x347c3cd42ab90d2 0x18fc15584a70962 0xe5445b834d04aa 0x34340f98643130a) (w 0x23c420a8ae30532 0x10c1c988b513a6 0x97c18742ab834e 0xaac522837506e6)) (q (w 0x69c32288b5116e 0x97e02183950726 0x3732155c08306a1 0xa3c02783ef1c0e) (w 0x23c457185ff0106 0x22d44e9830f03e6 0x10c1c98415072a 0x1914468825f034e)))) (q (q (q (w 0x355a021c1a71852 0x1fec3df425f839a 0x1bc73e87e312ae 0x26141478b590862) (w 0x1ca42ff823d12d6 0x299c1838c89142a 0x18fc3878d0d0532 0xe5c18f81a70c86)) (q (w 0x10c1c883250732 0x8f647888b513a6 0x36cc3f189471189 0x2dd42518473094e) (w 0x9c0378b63116a 0x21c434808d1ce6 0x69c1cb81ff0522 0xc943218255047a))) (q (q (w 0x1d0c0e7423d8086 0x18fc38783110be6 0x34ec11f854d1a1a 0x27841cb8201051a) (w 0x10c19181a7047a 0x1914468823d8c86 0xc442f9874284ab 0x8fc2a688af0e1e)) (q (w 0x8044f08d0d051a 0xc8c11e8dc304aa 0x69c021831f072e 0x10e31f86430c8a) (w 0x69e72c8e5b0fa5 0x1e2211ec1930ec5 0x343a12ac859032a 0xb6456987290ea2))))) (q (q (q (q (w 0xb645418a86860f 0xc8e08d8306863f 0x1b1a192c19b02cd 0x359457143519b1a) (w 0x2b021b9cdf103a2 0xd5443740898112 0x1dcc04487e286eb 0xe562228cc28723)) (q (w 0xe6e02185270c8d 0x28bc0f9828b1065 0xdac1b7812100a6 0xb641238d870696) (w 0x5dc71487b08777 0x28ea20acc930fa6 0xd2c1a38229069a 0x46c08a87a4883b))) (q (q (w 0x169e088870a8aeb 0x24ea2e2c69f0715 0x113470c469f8d92 0x334299852f0caa) (w 0x185c34f46b38962 0xa842998a910e12 0x97437fc4450d3f 0x176c32c893a8e0b)) (q (w 0x1c3e15086150c32 0x21fc3828751888a 0x1f8a382c25d0086 0x1d7643f818302ce) (w 0x8f43c547fb82de 0x10c3fd8704847b 0x20ee02980d48ff7 0x73a491ce250fa5)))) (q (q (q (w 0x1f8a493c4a7093e 0x1c140c1816f02d6 0x1fec029804310fe 0x273c382c8ef0dda) (w 0x91c54e834a8ff7 0x11e40698dd29263 0x1bbc335846b01a2 0x5405d8655000a)) (q (w 0x11a43418913128e 0x149c2978abd0e12 0x25ec5d74479820e 0x19e422686bf0daa) (w 0x187a226c15b1242 0x1cf42b9897b0aee 0x1c0439b88010d92 0x33c35986490e12))) (q (q (w 0x41c18e844d019a 0x15ce01b800c889b 0x1dcc6e681ad19cd 0x185c1878bc303e6) (w 0x23c4703838d0626 0x339c2b980a68aef 0xab43b98061035a 0x15da2b9c8dd052a)) (q (w 0x381c037857306a2 0x15cc2bb461f91e2 0x19e46d986bf0106 0x1e6c703861f128e) (w 0x13ac27287bf089a 0x231423c84e309ce 0x23c445a80410c42 0x113646d8899101a)))))) (q (q (q (q (q (w 0x16222bbc8dd0ce1 0x162608384cb1336 0xab42b980830ee5 0x14a427587bf16da) (w 0x249c234858909c6 0x185430c890d1c0e 0x1f8c2bb88c5089a 0x21fc45a88f110d2)) (q (w 0x1fec49885270086 0x1e6a226c7050736 0x13ac15687170722 0x1efc4fa88c50d56) (w 0xe46021887f10d2 0x13ac49480b50a61 0x24343df88c50342 0x21fc40688db10d2))) (q (q (w 0x43c08e839102d6 0x149c02181570236 0xeec47840b580a6 0x2d621c8c11511ba) (w 0x1b245068be5052a 0x14a629987090e06 0x6b41ec89670159 0x49c14a82ad0ee6)) (q (w 0x185430c847316da 0x73c24f84a311e2 0x111429484a7121a 0x10c05a839110fe) (w 0x3c382839b0a4e 0x113402c8053009a 0xe460d6814a816b 0x21e205ac0b50dd9)))) (q (q (q (w 0x60c3d2439b9c4e 0x136a226c923031e 0x60c3f145298a16 0x10c3ae457390fe) (w 0x162605a857782de 0x187e440880f10f1 0x1624376883b0ae5 0x1b5a2c4c043016a)) (q (w 0x105620a86b38306 0x23ba359c6b30ff1 0x1d9c66145898b12 0x1c062838d8a8ddf) (w 0xc7a382c2b50019 0x23c416c834b048e 0x1d764ff88b48e6f 0xd5418c47378e6e))) (q (q (w 0x23cc486c4e90ff7 0x10c31d886910fe 0x6da39bc7370b12 0x37841ab41b78576) (w 0x292468743578496 0x7440e681dd12a6 0xaec0f9828c9247 0x1cde39b88c49253)) (q (w 0xdca2d7c2af0b5d 0x11cc45a4307860e 0x1cde39b88f109b6 0x24c643f87fb11e5) (w 0x138c183896990d2 0x1cde47880430e6e 0x1cdc4bdc63b0b11 0x267608e89fe8e6f))))) (q (q (q (q (w 0x164557863b1a1d 0x2b14556847513fe 0x1cdc2c482d91536 0x231250ac72911e2) (w 0x18ec337c9690cde 0x25a60218a150b12 0x45c26c870114b5 0x2a6c502895300b6)) (q (w 0x274c2398c23133a 0x23c43948969116a 0x327449b49698e6e 0x4544e08a1306fe) (w 0x18ec1b9805b00b2 0x16cc3374a1385b2 0x248c02d80590b3a 0x162445a8a1313a6))) (q (q (w 0x10c39b88f112d2 0x14c02c8be0942b 0x37c44918a5b80b6 0x122c24f4a678c76) (w 0x22d423984d90a4a 0x45c2ce85b30b6a 0x387c491805b00b2 0x1cdc29380431426)) (q (w 0x285447889690b12 0x1cdc478896914ce 0x6543a945258b12 0x45420a45b3832e) (w 0x15dc2924415889a 0x1cde41d875c8aef 0x1cdc02185730a49 0x146a292c5250aee)))) (q (q (q (w 0x6343b14577952e 0x21f2086c10d0f62 0xcda0c6c7e10306 0x1b1c35c83891686) (w 0x1d7616785d08e6f 0xa44149821b0365 0x20ee01484a28367 0x13624b4c2470695)) (q (w 0x12240744a138806 0x24ec15089a8942b 0x299e5d08bc09353 0x2a0e24c854d1259) (w 0x270a509ca1318a9 0x270e68d82d90236 0x2ce235ac2090d69 0x29ee54b8af114f6))) (q (q (w 0x20f4331c4490cc5 0x214c42b88510ebe 0x2a760c587529523 0x1aee46386bb10c1) (w 0x2aa61e1847118a9 0x2b060c381910ea9 0x97a54eca9d0ef9 0x7646a641db83b6)) (q (w 0x8c4568425f8396 0x76e0e881da95c7 0x2972574c2ad166d 0x6440084afd86c2) (w 0x240424e8c389607 0x21b457e88709637 0x1c1a59bc7af10d6 0x228c1e44b3d8236)))))))) (q (q (q (q (q (q (w 0x19641c348a391ca 0x2d0e08d8a8c8cb3 0x3a407782fb0195 0x266c26588469693) (w 0x2b0454e4b5b8d7e 0x9741508852953b 0x19d25b3c295051e 0x23e43bd88cd1c92)) (q (w 0x1bbe3778bc88ceb 0x2e7e47c8bc91199 0x10224bbc9771199 0x7f446344098842) (w 0xfec1188dce83fb 0x2e7c26581fc9743 0x1a225d2c9b713c6 0x9642ab86eb0422))) (q (q (w 0x11f42358b8905ba 0x221a235c3890c4e 0x1ec443c88811682 0x2d043f3447d9106) (w 0x155e3ed87e50f4a 0xcdc0e280c108d5 0x26844f88339174a 0x19ec33c86bf136e)) (q (w 0x155c6db8db90183 0x5fc0ba875488d7 0x1bae08384ca8d13 0x1e745a0c3550e2d) (w 0xf625d2c8d31102 0x2ea60b684a31812 0x14c248cccb31231 0x2ebe46c8887032e)))) (q (q (q (w 0x1f743e98b410efd 0x2efe0c1883e9683 0x2f0646981831101 0x1bba5e1c18310f1) (w 0x65c3ba46ef820e 0x2f6e37b8736978f 0x1f925e1cbc30fb5 0x266c5e44be19782)) (q (w 0x2e243d686bf01fa 0x1bdc114873716ce 0x11ac57084cd00de 0x11f42ab8dc706aa) (w 0x2974429446b87f6 0x1ee25b3c99b0e8a 0x1f4a603c7db02ea 0x5c63d8878b02e2))) (q (q (w 0x133261fc17b0ef9 0x312e1fd80fd06b6 0x7f2618cc3110f1 0x1f9a62ac87906aa) (w 0x2f22635c8c90b76 0x285c4cd83fb112e 0x2b3465087f6912f 0x216412a81970ec2)) (q (w 0x325e15a825c98ff 0x148a657c17b10e9 0x20dc2a3842d152e 0x32e61188c4a996f) (w 0x32fe118835515a1 0x2082288c2310a21 0x5d46dd86cd059e 0x14443f287c100fe))))) (q (q (q (q (w 0x350a288c3551b8e 0x26bc26b48218ab2 0xef41df851a9993 0x164439784c6999b) (w 0x24941fd82310ba2 0x234a2e8ca171336 0x2e2435f85d1121a 0x302404845d186aa)) (q (w 0x1cbe5e388d28123 0x14c25e3cca10e19 0x111c03b83b18762 0x127c4f18b8099a7) (w 0x205e03b88170dc2 0x2e060998ce50125 0x32343ad81d11a1d 0x5ac24283d9021e))) (q (q (w 0x127c63784a302ce 0x2e04646cccd0a3e 0x6646464b818a3e 0x19045c04c8d8a3e) (w 0x3356486876c9703 0x8c426680f302cd 0x2e9266ec35507f6 0x66c2c68cdd178e)) (q (w 0x9742e8829f19aa 0x190428f84e31702 0x174418c88be8ba3 0x17461aa864109c6) (w 0x16cc3ca81910ed9 0x5bc6468e090b67 0x5ac08780909703 0x2e960b7809182ce)))) (q (q (q (w 0x24a5e3c195100d 0x5bc5c08ba50412 0x1746320851f0ba2 0x27fc5c0c19906f9) (w 0x19bc25889830f16 0x20fc24f846917fa 0x21e41fd887b0662 0x1e2c646825c974b)) (q (w 0x21e42718193102e 0x82441f481790f6 0x2e940b788170ec6 0x174443c888107f6) (w 0x1746320851f09c6 0x2c9a048c1990121 0x20dc2cc83d90be6 0x121428d842d0842))) (q (q (w 0x205e666849f0946 0x190c2e886410126 0x1dec14f86748ba3 0x131a33ac3311a6e) (w 0x2ebc37e899b16d6 0xfec46c8d370ef6 0x66c1048856964f 0x2ebc3bd4b27964e)) (q (w 0x215a5b5c8d91a6e 0x138c59388f9102e 0x174446686410a3e 0x24343ee45d18c86) (w 0x2c9e04381cc902f 0x15da5d2cbc3117d 0x15de41b8547085a 0x33224d7c9af0bf1)))))) (q (q (q (q (q (w 0x2ebe35f86c1124a 0x31822d2c4470b49 0x8044c18c8d9a1a 0x2f6e5ed8bc89993) (w 0x335608388d31092 0x205e1aa88170632 0x10ec03785d31901 0x146c37a84270dc6)) (q (w 0x11a424283cb098e 0x381c24f84a3171e 0x1f945a083fb0f9e 0x205c4a7816f0a3e) (w 0xafc6644b4189c6 0x8c44688cdd84ba 0x60c1fd84cd1092 0x253c5a08bc1020e))) (q (q (w 0x2d062718355102e 0x16943668cdd0ec5 0x9725e0c10710f6 0xf2c2ff843b00fe) (w 0x381c2518b8f001a 0x2f040b7894f034e 0x20fc43f898318c2 0x1be437a86830dc6)) (q (w 0x220408383fb1792 0x2d0443e887b0fa6 0x267c3754b4189c6 0x21fc1aa87e3020e) (w 0x10b4210859d0452 0x127c23484850a36 0x17442718b410aee 0x2f0c3fd499f8c82)))) (q (q (q (w 0x138c4cf88bf10f2 0x25fa4cfc5d10c82 0x190c4cf497f8a82 0x215c4ed866e933f) (w 0x1b34037825d057e 0x2e7c37c86831c7e 0x60c2d2877b0662 0x1fac4668107110e)) (q (w 0x23ca4edc4e311b2 0x19044ed8b418aee 0x215a2e8c99f0ba2 0x190c2e8499f8086) (w 0xcc4548883e8ba3 0x2a4629c84c893b7 0x2f224edc33113b6 0x62c3ba8bc196ce))) (q (q (w 0x1b4266ec35501fa 0x2d3442846d1940a 0x143c28986d108d2 0x214c1aa8cdd0f5a) (w 0x276c0b784c9107e 0x276e27185d10662 0x126c28785131871 0x2c8423487ad140a)) (q (w 0x21441fd85a3169a 0x138c41f885306aa 0x276c0d484c89873 0x13262e88c390662) (w 0xd545a684690da1 0x1f4c3f2850f0a26 0x138c26485570fce 0x11ac3ba44c98ba2))))) (q (q (q (w 0x55c34480c1164a 0x1fb41e440c1820e 0xb3c2fe85f70ab2 0x19743a283370c4e) (w 0x11a437586f91336 0x11ae28785130da2 0x41c2e884e30182 0x381c60140c186aa)) (q (w 0x16146b7804f13da 0x17fc04182b913de 0x14dc29c81d11a1a 0x144412e8c190402) (w 0x1a3a288c4e319b2 0x11ac28845578fda 0x174427183550182 0x3064c1810702ae))) (q (w 0x150c12e820b13c1 0x1c8c31183590a82 0x29343a28b4d0b16 0x1b4437a899b08d2) (w 0x144c1fd85a31792 0x11f444188810a1e 0x13240838c390182 0x60c5d109c6)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,60153936233631115725027925917840916494),(2,14794586003383372562438),(4,1026919682631073927),(6,1026919682631073931),(8,79174099320848),(11,1135013221251162159),(21,7305734908138730094727),(26,7969898751338826858631),(33,1581239),(37,584376614251204040031361687691),(50,1067478468093370536),(68,96217938993297),(72,65289927142855427415548048),(73,1491103),(74,1094503917571096746),(90,72544035503384063548071968),(94,777456570030584210928213245992),(95,1683603422718953213516427619811334),(96,188590986420601027730520638800014775155584643621412923),(97,15237983500607276408858),(106,10671472673),(108,37782510941170765541007377),(112,15100985468),(122,819731556628963393),(127,117570471193471488694116358),(128,122407096840658888262115334),(129,534850550051491076043279827078),(134,864776900026572833),(151,309514329630138465305336471574),(152,10588913034053053308957),(169,87971601719435),(172,9298140900131283918875),(176,106115153797167),(177,720663361889640583),(184,7084261378817700397089),(198,1031429878388105249),(206,114910240563337),(209,106113543643278),(211,864778000075071521),(213,1094495670428688586),(217,68915671633582329186009230),(219,1085468127255666827),(227,3948013091778682159135),(229,106663836205190),(230,106664104640646),(231,214),(232,15234842758),(233,2170381255323172849328379369218082),(235,12765628834750780629021),(236,106663970422918),(237,9298240006265819447430),(238,106664775729286),(245,107214464712872),(247,123615100291544634567647238),(248,161630893957126),(250,56523923687580201645121566),(254,940906974040123966614305194044),(259,72544072590553387317395590),(260,968374535937319057),(262,94907281256061970101428255),(268,128104850071694),(277,1094501715594895495),(278,11806479192865420779552),(279,1094477526070321287),(283,10994520702001000833034),(284,10994736874783114616842),(286,7084234350619175419937),(295,6862972516324592582815),(296,1053937981860438154),(297,1053944578930204810),(298,7084387477404552478753),(299,986376289995858059),(302,1425454),(303,8855477611152341549190),(304,212523165492200682788326650029407069528578917757329434),(305,842270998598623371),(306,14698569910),(310,69521278376646695999234204),(319,12987070831177367158816),(325,833262149740863630),(332,73450324183873591472152715),(334,106115422740637),(339,73450914538247790649860290),(341,1058442681200550027),(343,1441220604597805088),(357,11142545068429752524842),(360,168228769128466),(365,102266796671155),(366,114859759342597481028821024),(367,1040438178900009098),(370,8633913992795529773222),(372,100066229624975),(373,117269494144196338226946082),(375,128150416794022560659816468),(378,73450766964272658568806553),(379,321263112565330333312722423503567937839244),(387,76171292789272191763169414),(396,4612122918173140287520),(399,8966153550553756844166),(401,76171292789272191763210379),(402,87421711761553),(424,1445717609303179296),(427,1135036313881665675),(441,9298253490675684294790),(442,1089973372794183741),(446,87971601817739),(455,1058448728715903115),(456,56825306493165181198278796),(458,12322934006826255736902),(461,8043645193034236928064),(472,29319845686892974311612430),(473,70124486732194071539032209),(474,1085496717980950733),(475,1094495120403980427),(477,5132051337498636936644635561001099),(486,179225227747334),(489,8892371099298955665582),(491,117661167575174),(492,126457260597382),(501,1094495120404390089),(503,435805674616520401644369838214),(511,1089998115900416138),(516,128657693294795),(517,119860459298954),(518,128656552321162),(519,128657491845258),(520,1094504467595583690),(522,58035339135439730027274273),(523,1058470170803527819),(524,34154552751076428336021521),(525,3309667),(526,463043377573595008880301309966),(536,138554573168781),(538,1085496717511073962),(549,1657386792259166225),(550,864778000343506977),(552,8892357587952331268290),(555,3948040130967558660110),(557,8892357580805304238225),(562,131956429430928),(563,1589829498508632090),(570,119861130461395),(571,8043618171433854951451),(572,292658954307662985905368006735748684570634),(575,100062068219937),(576,76171182140358783877128334),(579,21763284487978060213207046),(582,133605831155925),(583,1032515441575152628214060523546),(587,65289927187904618030137497),(590,14497276099),(606,8412728726838417309849),(607,1094498968896454834),(614,27808651491857247890653210),(619,1032515441575152628765896966170),(623,8670960626972128403595),(630,842269899086766219),(642,66196547657538609962229900),(646,9335079445721964413122),(655,1135030266232520860),(656,12987016787981636984849),(658,126456119214177),(660,1139531116342124698),(661,62871706699349633019265160),(673,563014281495674920),(674,2900067),(676,68613440138143526198296711),(677,1089995916138832007),(678,16242262243),(679,2535566137458255851763176300560398),(681,931039717146520359992090361896),(682,34156102444244243623182365),(683,571997215223593968314986545309),(697,1035933478015475745),(698,842258351797813276),(699,623995230714383416589069009090),(703,131957033582792),(704,1080992019110232231),(705,128108541436072),(706,131957033337000),(708,1080990366688133217),(710,87421711687819),(715,11584825526706189361181),(722,3579082699059637731345),(723,6899798441129537486876),(724,1040455771018895529),(725,14508844018487257410519054),(726,8966176092743229816966),(727,3568289389565677743199059641352937964952633376),(728,8966104026352293486731),(729,1008889889078911009),(733,12765628834750780629023),(734,1058458625931436205),(735,810742502202245148),(736,1139544311555875029),(738,19647258394225192691089440),(739,1135039063399415980),(740,1135037413930541228),(741,1135039063399170220),(743,4169401045560099995680),(744,5111768931825248716213776148873275),(745,72845455256526777952116878),(751,7121285486749087408281),(753,12987070839973862924320),(760,16443400371),(765,1053967119656804519),(767,96218878451851),(769,1058442130840871051),(772,131957033410728),(773,1094498417932353582),(774,138554908508340),(781,940940819941187561208723243088),(782,124523528821360612035919904),(783,104580717454782197068726298),(789,1040455771153162409),(795,16443482301),(804,14351864145614343323654),(805,37783101309053563100954672),(806,14499438098204019736582),(807,1053967119656738954),(808,14315123789751604543522),(809,14942159955973048975366),(810,15089733908562725388294),(811,15089887040847405711394),(812,1661864000654606384),(813,3514655),(814,3547451),(815,37782916774058281973399612),(817,37783101309038718284464145),(818,539769061058762446553242501160),(819,10293733599277256081474),(820,1765424249612419078),(822,3547417),(823,76170813119885828766310432),(824,1094500068475199642),(825,3416349),(826,5111746641950376894593562957013039),(827,1657386792527536176),(828,3383583),(832,117659825176744),(833,3547423),(834,981871590654828571),(835,2150183021712667094620374800023562),(836,702640711069343775),(837,3187043),(838,7933045760948537917454),(839,8412728729037172129949),(840,3186983),(841,4543799525417410410631884586696721),(843,3350823),(844,118761685852295),(846,3350827),(847,34155733468824325874638880),(848,1080969473349263407),(849,11585118260681968443421),(850,3481903),(852,3547439),(853,29319808829428677921341469),(854,3689583029963033214994),(856,3219811),(857,7084261368920888057889),(858,7932924206095166333062),(861,38884340902553863061991737743418564634),(862,9262121027),(868,3547457),(869,103916131229862),(870,10551947470166701637663),(871,1044962121573015718),(872,601708682528739388760551686338),(873,14942313105852063088706),(874,15052993570294320398402),(875,86870680715294),(878,14429085767),(879,3023183),(881,3481935),(882,3514703),(884,3689727162745442861074),(885,12765561280206010277919),(886,15436169350),(887,32342160285472444234817567),(888,4169401060405654667278),(889,1292591923102179354),(891,3514715),(893,16241475718),(895,4169401058205087686688),(896,9335079443522807062738),(898,72846193157824270782759051),(899,131950657454192),(901,85771169087516),(902,128652122570858),(903,4169365025010022211616),(907,436899745752383513),(908,2974017),(909,32644945142686766466457614),(910,264948790484262715057731133471),(913,13355929156955450859567),(914,32340979549718945017839630),(915,851283146125410461),(916,15705358563),(919,8634085111984552419361),(920,32342381650910976496189482),(921,195),(923,129361814499863264477052954),(924,1094495120403849351),(925,69822439794277894671622301),(926,3449209),(927,8264979067335235330075),(928,436897544447148049),(929,127008023134343),(931,62870046267194771252543623),(932,123159664853081),(934,34155733468806181718056982),(936,4169401058754843500576),(940,14429134931),(941,69823509818040105039192202),(942,11585361481450796834863),(947,2842959),(951,12685074613),(952,2398328957001978265617),(960,4169446095848346984465),(961,83572145831960),(968,846779546028187787),(971,76171292807286590339997865),(980,4612122915974116999197),(997,11585118278274758623261),(998,711652310518538270),(1014,127008090284233),(1015,37783211944482009621430304),(1017,12214943878),(1019,102263843504186),(1020,105562378387520),(1021,4612122918173140279328),(1022,100617260490887),(1023,127558852329543),(1024,14315123807345938333762),(1026,981883686357368922),(1027,123154564431968),(1029,1026919683100868776),(1031,1558304301049856026),(1033,128655075008587),(1035,4746638492149272704744289257087008),(1037,8633918497494601515146),(1038,1135006073687965820),(1040,129207985979596),(1043,127008761258150),(1044,96768164479022),(1046,1094478076094898315),(1047,1135041810500346034),(1048,29319845722916825340444701),(1049,1094477526137757862),(1050,138554908508349),(1051,73450951463264434129682626),(1053,118761685573767),(1099,124825575853866127322488891),(1101,34156139261156903793066016),(1103,32342160285446053338234897),(1105,1080980472493310064),(1112,66497856824778177679360139),(1113,842268248410013742),(1115,968375087236645023),(1152,1094495120471548102),(1153,8264925050529462878257),(1154,864786795631353905),(1155,1504264404458881094),(1156,1026942225639678146),(1157,2629919),(1158,4612122917623384465440),(1159,105565532897453),(1160,12987588775371487281184),(1161,10551947470165694996502),(1162,1445681871819456526),(1163,1292568830941724704),(1164,9298167940976811319440),(1165,1094503917638443206),(1166,8412692696941886718105),(1167,3383599),(1168,29319698112917294823981078),(1169,8966203116538674888838),(1170,3383611),(1171,1720409),(1172,1085468127255675049),(1173,12282380345),(1174,8855477612254001168582),(1175,1026940026280878283),(1176,76170813002740005343813664),(1177,1058448728514674830),(1178,1139544311555596466),(1179,133603213639863),(1180,8117553796211801309340),(1181,11806425149669892284448),(1182,8855419025868775497821),(1183,2482463),(1184,8855139778499468304443),(1185,792347517355601883927392223264),(1186,8670739917045080899614),(1187,10551947470165694996494),(1188,131952738099312),(1189,1040440377856114857),(1190,11142315338119512449038),(1191,1008911880251637793),(1192,1044962120431952007),(1193,106664641511558),(1194,123706803478673),(1195,129207851761754),(1196,1058469622188753101),(1197,133605831139541),(1198,11806479192865622130736),(1199,1008925627301560472),(1200,68010010282037533673226393),(1201,1657386792527454249),(1202,109962371203209),(1203,14430118089),(1204,842270998598467723),(1205,1062978716488294539),(1206,1085496714558021771),(1207,134156727894211),(1208,102266998014131),(1209,19647258443765338347929626),(1210,8670811983992216232071),(1211,9298140883638609731611),(1212,1044962122311065775),(1213,1139537161843949665),(1214,29319845722916825407553568),(1215,1135040711592919139),(1216,1139513522008596634),(1217,127008090284167),(1218,131951059804241),(1219,118211594338439),(1220,3514721),(1221,34155733486830477442932768),(1222,123705729720462),(1223,29319845686888028321480733),(1224,2744623),(1225,2951794330158877687822),(1226,986394433816969373),(1227,76171182140359338062487722),(1228,707150362641645626),(1229,3383643),(1230,8080642278820653785222),(1231,16913014908),(1232,3416379),(1233,2580767),(1234,3121499),(1235,138547727220860),(1236,34154552733070276633559054),(1237,878304192523108507),(1238,14765744323),(1239,94909679945346522674585626),(1240,100066161713167),(1241,127005875388591),(1242,9335079443522806939842),(1243,3416445),(1244,123709622239385),(1245,788217906391629963),(1246,133606032556210),(1247,16309330098),(1248,103366643826827),(1249,8965959893569145757830),(1250,1589797059895312398),(1251,1035947771532107803),(1252,106664909947014),(1253,6899798441129872670736),(1254,8670811988390934077609),(1255,96217939001483),(1256,102816082550923),(1257,1761475),(1258,1062978718233223343),(1259,1094504467595583658),(1260,19647258394225192422604814),(1262,3383631),(1263,4169401058205691543566),(1264,8855477611151603654824),(1265,3416411),(1266,1094503917571162290),(1267,2951812335760220307470),(1268,1085494517078286505),(1269,1058448728716075162),(1270,1044962120432017583),(1271,1040432130981970062),(1272,1134992872366907451),(1273,1035913680564756539),(1274,1035930179346112573),(1275,1089973374874558525),(1276,29319845686869884500394006),(1277,19647110820264355939139598),(1278,100065759207481),(1279,118209782038662),(1280,116560246309013),(1281,76171182131326297667141807),(1282,16309330130),(1283,824254950418817166),(1284,1035930179481075739),(1285,1026919682631098536),(1286,3481969),(1287,1058449279075721355),(1288,1135030266030686301),(1289,1053963273782313099),(1290,7969952822572371615880),(1291,3383659),(1292,127005942538286),(1293,11806208971939372072977),(1294,19647110820272602746191886),(1295,131955691233424),(1296,6494024117452704669832),(1297,34156139382775536758947882),(1298,87421711761561),(1299,37783211921949166198521888),(1300,65289669010057027776749704),(1301,122105197422654854925770786),(1302,102816753819802),(1303,564566551012904980684949651611),(1304,19647258443769736931311642),(1305,720663361889640587),(1306,16616688737389691836617105506075492358),(1307,2170465435547780508135207559380998),(1308,11142315338119445266446),(1309,19647258394225192691040270),(1310,8633913992245169733770),(1311,14698438810),(1312,8892357563211104788625),(1313,129207784136843),(1314,1008893188419747873),(1315,129207784038539),(1316,1139543212648317098),(1317,12987070831177367224352),(1318,3481963),(1319,32644945066126123295170586),(1320,103915594293390),(1321,96218677321870),(1322,136128068075627420567365118791552516448262),(1323,3416427),(1324,1080959577744744497),(1325,1085496714557874315),(1326,14020088508102268911676),(1327,1094495120404332698),(1328,13577366650333239574576),(1329,68917073748282960992985282),(1330,7084252354570109820987),(1331,1080990919330308294),(1332,118211594215559),(1333,8412710712439907877058),(1334,1026942225505468625),(1335,8855301946026721869968),(1336,8412728726839155589314),(1337,12282282035),(1338,819742553893200006),(1339,105565532823704),(1340,8707727987383959380032),(1341,623995230898868873924032831688),(1342,8412728729038447247554),(1343,1876178),(1344,71635164107590728847581198),(1345,4908937406033245095285073406222536),(1346,1035928531555958918),(1347,133603213631654),(1348,1094477526070542490),(1349,14497275975),(1350,1013397337668722827),(1351,119311374540934),(1352,4929219814729981008542865412251807),(1353,133605361385687),(1354,8412683683694915035271),(1355,133605831188693),(1356,14430126281),(1357,1094498968359362743),(1358,702645114417717281),(1359,3948044635120968810538),(1360,1292566082363932698),(1361,8634067138824709439682),(1362,11806479192865420607517),(1363,13356005721448725102666),(1364,1094503367077224661),(1365,7121285486749087408273),(1366,133605831123122),(1367,134702725243050),(1368,29319698112917294823981070),(1369,2730433392477196206094),(1370,515043509127709532471063355532),(1371,12765709902292852490266),(1372,1013413832088191132),(1373,1562802403186245664),(1374,29319845736440270149648410),(1375,1139539913509396685),(1376,702640711069343769),(1377,1657386792527601705),(1378,1099011914909311159),(1379,133050571022351),(1380,1585329197751697440),(1381,109413756493959),(1382,716158662683533451),(1383,3579064711052293357600),(1384,2398346971401226027025),(1385,8966176068551893532811),(1386,8966176093294126874824),(1387,1085494518957400233),(1388,193520556646432),(1389,1504381501306388552),(1390,100616656593031),(1391,6789122479188067098759),(1392,12765561280205473407007),(1393,32341164021669329054728209),(1394,10671570977),(1395,837770697841729702),(1396,1657386792527601681),(1397,87421510336545),(1398,1292583126337929242),(1399,1080969470195408960),(1400,1135040711928479954),(1401,1139544311555612853),(1402,1094501715594895498),(1403,76171292811814382176207058),(1404,1562802403186180128),(1405,100617193595046),(1406,114852565058373786924490781),(1407,1508759207657734176),(1408,864770297587687439),(1409,5313283863648569401369),(1410,777500098112323837167787278395),(1411,1855536378965327952),(1412,1135040711928275127),(1413,517282369375238866231122870084985850134562),(1414,1711436585125773369),(1415,3579082725450802528270),(1416,29319845686892974311727121),(1417,436899746356125713),(1418,3579064711052024610830),(1419,986403780672577675),(1420,123709488275666),(1421,601708682971479263127449272524),(1422,869297544366366874),(1423,123617277192009961460531234),(1424,4612172457219889520669),(1425,1058452027854921882),(1426,1288047087694594065),(1427,7158124924552071995530),(1428,1504321037226606606),(1429,8412710713539151020189),(1430,12765709907790813421594),(1431,12765709907790410276893),(1432,1053937981860438159),(1433,9298140877039728304144),(1434,9298140884736309698590),(1435,7707939643711617683618049972248634),(1436,9298240006267967611082),(1437,2951812335760220307473),(1438,8855279415932480438384),(1439,8855477611151066710158),(1440,623995230714351889742208450684),(1441,1013412731167056011),(1442,37783101309053012942479389),(1443,4169450593403546238990),(1444,7969948290934929301640),(1445,123709488251033),(1446,37783101309053563839332412),(1447,7342218522535402225678),(1448,1558361476728324187),(1449,19647258430245742634549270),(1450,8560329705972183711912),(1451,76171292834334579537576138),(1452,873795096478564507),(1453,11843791580102031720474),(1454,792357796324418850233786949664),(1455,87971601719431),(1456,123705729687694),(1457,133053390708902),(1458,13577366650333239771216),(1459,104883170108448320330104892),(1460,8855419025868774957083),(1461,106394770294012396300107868),(1462,34155991687204313848217632),(1463,12765709898993713274909),(1464,544757697290793403921059741836),(1465,14430126151),(1466,118211594018951),(1467,1089998115900416135),(1468,12323397936965664063568),(1469,60148007565958772825915424),(1470,98832305488410670100766730),(1471,9335079443521531822237),(1472,87421711753355),(1473,11806479192865622130720),(1474,102816485294234),(1475,2744641),(1476,11806479192865622065184),(1477,127006881423459),(1478,127005875314841),(1479,7969817691493806317713),(1480,32342160285446053338259470),(1481,1022603762376592208827599511626),(1482,874050957662346575839704604746),(1483,1932097572362125344),(1484,1094478076094898330),(1485,13577366650333239771233),(1486,53199119357155448965939336),(1487,104581381609640741120475162),(1488,32342123342433154566053902),(1489,8670987639222433071242),(1490,8265123235304366096417),(1491,123314123386407213708361757),(1492,8486475169636828831898),(1493,8265136760399987286172),(1494,123616834470152191827386402),(1495,794830952076856124832513220634),(1496,3689605547961170067474),(1497,1026942225639629000),(1498,8966176086144348250251),(1499,123159866687693),(1500,1049461873044013268),(1501,133605830336563),(1502,4169450606599229603872),(1503,864791190523093023),(1504,594266229593942951750187581466),(1505,8043645194133748531233),(1506,7158183480143924772998),(1507,8264762915442097659929),(1508,1558304301117038618),(1509,1585388571379499040),(1510,131957033476273),(1511,12765561280206010277917),(1512,1860105407788875790),(1513,73451099037217024275710150),(1514,127556637868198),(1515,100067639132328),(1516,4612122903329397538845),(1517,3711945904445314210286026642161690),(1518,6973711533054597242971),(1519,176476985540622),(1520,8634085138376321482785),(1521,1657386790648487984),(1522,111232981829703800906448928),(1523,792729752825897095),(1524,123709488152729),(1525,1085463728873414798),(1526,1094503917571219669),(1527,119861331804371),(1528,1085463728604979342),(1529,106664104779910),(1530,1044962122311000233),(1531,1585388571379564576),(1532,1630361895557619754),(1533,1589821252104241226),(1534,29319845736440270149992480),(1535,1094478076094881962),(1536,8670987648018593210506),(1537,62871485144761566481203340),(1538,869298644146520221),(1539,8043492070646436339745),(1540,118761685377159),(1541,1040428282691272873),(1542,106115288629401),(1543,10551947455322220896270),(1544,711654512695975969),(1545,1008921229120831632),(1546,8412701705241055789210),(1547,9298023808193931870364),(1548,1080990919330029743),(1549,1094498968359354550),(1550,37782879876034095910985742),(1551,126458267320463),(1552,126458267320454),(1553,1094498968963571890),(1554,1094498968963571893),(1555,8966135553749580988598),(1556,127005942538415),(1557,8633940952812857188395),(1558,873794544507895942),(1559,1135035757280059467),(1560,8043645190835213647905),(1561,11806208973588706598929),(1562,32340979549720044529565710),(1563,1040450824424702118),(1565,12281389095),(1566,15638126793),(1567,5756068733877083168796),(1568,76171182131347188388020378),(1569,127008760782983),(1570,1135026963334570077),(1571,12281339943),(1572,8855301948225745174700),(1573,37782879880570133010530333),(1574,129207784546474),(1575,86871082655759),(1576,1657386792259026961),(1577,1008885488952279121),(1578,7707909931336695836263705259753531),(1579,1058469622188712090),(1580,102815075917981),(1581,8855274911783164182555),(1582,12987070831177165439005),(1583,1085496717980573866),(1584,12282052742),(1585,554660008826812758685718421535),(1586,1504264404458881038),(1587,864777994169081871),(1588,133052987965608),(1589,856727050778152074438997934139),(1590,837768498281513018),(1591,96218006151303),(1592,190770636734478),(1593,3394610781114079592462),(1594,8412526042313250930856),(1595,711653962940539014),(1596,7158183480145401471146),(1597,7158183480145401471149),(1598,465521978694990563564387024926),(1599,58035302246456279263821857),(1600,810742502202261534),(1601,37783101309053013345042446),(1602,864790096045736000),(1603,100617260753031),(1604,1135040711928258738),(1605,864787346394046528),(1606,824255500577456262),(1607,792372905793825371783038238734),(1608,7933045809332352131214),(1609,7084391984856363483200),(1610,105565532872871),(1611,132503030833198),(1612,1094503917571063974),(1613,1094503917638443174),(1614,102816753819818),(1615,101716571013289),(1616,87421443252359),(1617,121510666354899),(1618,1053962723422060682),(1619,6862977020473640075402),(1620,1139539913509134509),(1621,842269349196808334),(1622,846779545021571211),(1623,878307482668359705),(1624,1585329197751664672),(1625,123159598211216),(1626,1008925627704213656),(1627,623995230714383414939600044188),(1628,37782879880570133010571293),(1629,101717107974310),(1630,8265123232005697019962),(1631,37782879758955350080094225),(1632,1914091971288039472),(1633,1504261105521393734),(1634,1504261105521393678),(1635,96217938911248),(1636,8523368657783107223727),(1637,96217939001479),(1638,1135030266232520905),(1639,968374535870095503),(1640,1089990971020664967),(1641,3579082722150455705617),(1642,38884462374172303450855658329364234271),(1643,1139513522210095274),(1644,1135028616763613340),(1645,8633787863964255625246),(1647,1040455770549117063),(1648,8412728724089973784721),(1649,8892141388779454971934),(1651,76472675437228434505547921),(1652,990912328102027403),(1653,1058466873409249419),(1654,129758144512139),(1655,1053944579802652841),(1656,8892141388778314014750),(1658,981871587366625310),(1659,990912328639144093),(1660,131957033476264),(1661,131957033476281),(1663,981871590655615111),(1664,1094503917571219657),(1665,8523233530552564129959),(1666,8892393620047616409769),(1667,1135040711928242354),(1668,72544072590563283458965672),(1669,1080990919330029734),(1670,96768768655499),(1671,1135040711928217778),(1672,101167016427550),(1675,129208119705630),(1676,15771877406),(1677,842273746303697030),(1678,9298167934925336166493),(1680,131953609941073),(1681,129758144315435),(1682,869294795721678993),(1683,1288055334098952214),(1684,1062978719844090060),(1685,9298167906338033598497),(1686,837756402579759239),(1687,37783211921949165929889821),(1688,981886983818403975),(1690,53198971783200660266270860),(1694,4929100957977402469016370397888576),(1695,119860794843274),(1698,1026919682631073959),(1699,13356005721448725102634),(1700,7084252339176946802713),(1701,873795096478441611),(1702,1080990919329906854),(1703,1089956880120029277),(1704,788217906391654539),(1705,1053929180330811422),(1706,8707921672960638042284),(1708,8634098664021563957402),(1711,129206173646957),(1712,37783211917454912755327005),(1713,68915893012529460567990440),(1714,9298253512116429856951),(1715,1860045476083662862),(1716,279806791223248859705035194399),(1718,68917073748281861346967709),(1719,124806650757288),(1720,8412557571359201657000),(1721,133050571563089),(1722,65893947393870761792094364),(1723,8670843516337842946223),(1724,1099011914909573335),(1725,37783101309056312685330464),(1726,1012654900665982928595003260938),(1727,990912328102273181),(1728,1058466323049701515),(1729,68915671624569631903293594),(1730,981886983952621703),(1731,1094478076094898346),(1732,6457072074263658315806),(1733,1026942225505468620),(1735,101167351849095),(1736,8707655931444491026493),(1737,9298240006267967250602),(1739,1040432681274720431),(1740,837769592356200475),(1741,8523422685585540047020),(1742,66498483964537087903039633),(1743,869298644481982494),(1744,1040437628540108969),(1745,127004197077022),(1746,8375664084311025746090),(1747,6789217058629136621704),(1748,1094495120404078731),(1749,19647258430254539801411598),(1754,11142315338119512449041),(1755,981870484633411611),(1756,86446239585456102966550542),(1758,1008926170479853643),(1759,96768768655403),(1760,1053944579600277547),(1761,1008905284121591904),(1763,711654509138894875),(1764,12323478983612450865166),(1765,225322920576877649162462814222),(1767,2951812344557387202574),(1768,1094502817254269129),(1770,1504242962169978911),(1771,1139544311555645621),(1772,8966176069101918019757),(1773,1008893184392421391),(1774,11806425149670160719904),(1776,1135036313881682090),(1777,126457260597387),(1778,133050571432017),(1782,4868293345967603203088656224075916),(1784,16913424579),(1786,1099011913835569335),(1787,9335147005211651268781),(1789,4612122917623384473632),(1790,166029410197518),(1791,6936696433977169379421),(1794,122408351372412926619615298),(1795,133602945179801),(1796,96218006151313),(1797,8264983604474263158880),(1798,1094478076094881946),(1799,6973711525362110013470),(1800,65289853400915678606860424),(1802,1080962878159519856),(1803,123315045737123898500644930),(1805,9298212975316300472413),(1806,41875144472763757057525538908229812372),(1808,122407096840672632358789126),(1809,972878136168677529),(1813,1026919682966642856),(1814,104580717184511244448808986),(1815,10551803340134145040398),(1817,34155733468821026131673119),(1818,127008761061545),(1822,8855491099955487432747),(1825,837756396002205711),(1828,9298212957725321977899),(1834,237499880914958),(1835,8855301930079440609313),(1836,864774697848676383),(1837,711652310518341665),(1838,94906506713487256108621874),(1840,711654513232846881),(1841,1080950778497736734),(1845,837753100084912186),(1847,708177870553815886262413033503),(1850,91282754799923772919242790),(1853,32342160285446053338234894),(1854,56826155070416369027842188),(1855,1040456322922463399),(1856,9298253517067184988343),(1860,1035946125889568951),(1862,1135040711928520914)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2576238 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x33645d48d3107b1 0x43c4e443598946 0x67c0b581671812 0x2eec313435986b2) (w 0xd5443f446b866e 0x266c32e874508d6 0x1f8c08386eb0df2 0x11a4427835908fb)) (q (w 0x3043948a9715e2 0x2a42060c33109c6 0xc4c6cb44c98662 0x5d455282cf04ba) (w 0x36dc3dc83370d76 0x1f6c2ab83550662 0x197442388c50992 0x21e462a874f0d92))) (q (q (w 0x138c06088c31192 0xf2c66140c18ba2 0x11a43a2849b13ba 0x21442228b4d14ba) (w 0x16ea264c84910a6 0x14463e7885116ce 0x3062e880c10c8d 0x186c2ea45bb8c8a)) (q (w 0x225c37e872b0e8a 0x214c42884450b46 0x16ec02184c91092 0x132606085d109c6) (w 0x13242ddc043108d 0xfe432f40c18182 0x184c5c144c988d2 0x346436481751ac2)))) (q (q (q (w 0x11a45e783590df2 0x127c42787bf10fe 0x30419884e3196e 0x2d5c2d084c88bab) (w 0xd5441b8af70993 0x138c472888311de 0x20dc26486d08c4f 0x30c3a244c989c6)) (q (w 0x203444c88db1616 0x41c5d7887f020e 0x1a3c1ac83db1a32 0x138c264884f11ba) (w 0x143c28986270662 0x30e2e880c10baa 0xd5443e855710fd 0x1dca061c5d50186))) (q (q (w 0x65c0b785730412 0x213c468887f0cde 0x30406185770662 0x7a42ac8d0e8187) (w 0x132632280c286b3 0x15dc2eac043109d 0x30406184c90c4f 0x9cc0558e748187)) (q (w 0x1aa4205805704ba 0x246c3a783f507da 0x7b410086290b96 0x16842168431079e) (w 0x20dc53d8b39104e 0xd544ab8847118a 0x15da218c8c309c6 0x10c443c88c50c8a))))) (q (q (q (q (w 0x3062e880c10186 0x162c5cd83cb1715 0x277450b8a0d1986 0x168c22287450e96) (w 0x2f22061c3fb14ba 0x17da218ca5d134a 0x1be42a0865d041a 0x41c1fd8bc90e3a)) (q (w 0x13266a984c6841b 0x1d1a337ccdb0fcd 0x26cc42b46bb9812 0x392419b825d059e) (w 0xfec37c84cd0cba 0x25dc4f888f9173e 0x233419884e3196e 0x30447585570182))) (q (q (w 0x60c57c8ae08e3b 0x20364e7825c8e8f 0x1fac087819b0cea 0x111447c83fb0e8e) (w 0x2daa48dc8cd11b2 0x246c5c986fd1466 0x1fac4c189a7021e 0x111447c83fb0e8e)) (q (w 0x1c7428f88d90aee 0x23f444388cd09c6 0x97238ec5d10182 0x1c74479491b990e) (w 0x1e8a38ec6450182 0x26ec3bd80910326 0x260c4d3810f0b1a 0x2a2c377495782de)))) (q (q (q (w 0x1bf456489570fd6 0x111447c83fb1726 0x1c7428f88d90aee 0x174447e88cd09c6) (w 0x30606088f30182 0x5d461f45d18a6a 0x1c762f983108ddf 0x31845ba8c43004a)) (q (w 0x5ac087809312af 0x21224bbc19902ce 0xafc6df447f88fe 0xfec12e84cd0402) (w 0x1f744698107041a 0x7b461a825c934b 0xc341878c29059e 0x2b4058806f01ca))) (q (q (w 0x26940c187e519e2 0x253c23f8e070c1a 0x191c1aa881702de 0xafc0728c6288ff) (w 0x1bf412e852f1852 0x18344cd8763041a 0x41c7038ae10e82 0x22043e9883f07f6)) (q (w 0x191c253847f10f6 0x109c28f84e312ee 0x130c2bb851b085e 0x3042e88ccd0916) (w 0x43c4ab884681cb 0x8360cc816702d6 0xd541068bc30631 0x130c0728879117e)))))) (q (q (q (q (q (w 0x122c666851f09c6 0x30aa072c5d10182 0x11ac12e833b06aa 0x19743a2808d059e) (w 0x1be44cd89c91a0e 0x3cc08784cb109e 0x1ca40cc816702d6 0x834394847c841b)) (q (w 0x1ca45788469118a 0xc44487420d8986 0x7c012824f01ce 0x307c49185f3011a) (w 0x59c0b580550272 0x191c0cc85990b3a 0x4e624584c30662 0x4e446885731261))) (q (q (w 0x834210842d09c6 0x146c666851f09c6 0x3942e880c10916 0x5b4099816a81cb) (w 0x83602188488273 0x132c386846916e9 0x190c429424f9792 0x1bf4296842f888a)) (q (w 0x211c021824f1336 0x68c0b380f3021e 0x3920d1c1af0086 0x225c583424f8c86) (w 0x214428885a3088a 0x68c021824f10a6 0x834666848b0986 0x129c2e8851f01ca)))) (q (q (q (w 0x10c42384e30182 0x168c39141a381ca 0x11ae22288c8849f 0x3940d185d10c4d) (w 0x68e63588f481cb 0x221a23ec3fb154d 0x255c42b447f933e 0x6640b58167021e)) (q (w 0x60c55d8ae08a23 0x183428887ea8c1b 0x236444388f907f6 0x130c5a088f3119a) (w 0x333428f84a709c6 0x174407280c10916 0x304072899e8183 0xcc44fa87368183))) (q (q (w 0x39626586f7109e 0x2a52288c63d0181 0x75c42845d187a2 0x75e4cd88470f5a) (w 0x212441f818f0f59 0x4a46f184a28c4f 0x14741de87239752 0x2d5240bc7290b82)) (q (w 0x225e2ac81e30ab6 0x2d3a498c63b0181 0x4e41fd84a300de 0x25de46284e311da) (w 0x2460cc82090121 0x1eb442885551091 0x1c7460c499f90a6 0xd4c39b49a58402))))) (q (q (q (q (w 0x1bf4488887b0f76 0x3cc265899b0dee 0x11a40e0808102da 0x127c4d286b518c2) (w 0x13320e0c983133e 0x8c4488c0fd06a6 0x26ee46987bb1b7a 0x1f0c387c70f0d3d)) (q (w 0x276e4dd8985131e 0x22043d885551105 0x1a844ed887b13eb 0x269412e86b50342) (w 0x260c0e0849f133e 0x127c4d2825c8343 0x11144c782a1108e 0x21e43dc88bf1192))) (q (q (w 0x269424f41a18342 0x189c0e0c9830d6a 0x138c40b81a102de 0x24c428883310182) (w 0xfec5ca8ac88343 0x205e42988511092 0x262c18e80910f31 0x2dfc45188cf10fa)) (q (w 0x2694251825d079e 0x145c36884e3102e 0x2a2c48340918a32 0xfec26386f50dc6) (w 0x70442988511092 0x11a4271809102de 0x24628c85170da2 0x230c4c7c7ed16fd)))) (q (q (q (w 0x68449885110122 0x25dc0d040918182 0x246048849f08d2 0x1eec3ee835319a9) (w 0x18641c441a190f6 0x1bf456487c306a6 0x2af437c899b0d92 0x27d424f84690996)) (q (w 0x1f720d0cdc70342 0x113443d87bb02ea 0x211a0d0c1a112ef 0x36dc56489890e6e) (w 0x22fc3ed88c906a6 0x25dc0d088790f72 0x24428884e31262 0x267e467898e8343))) (q (q (w 0x228a264c6eb0991 0x266c37e8ac90fda 0x1b44234899f0992 0x138c06085190a2e) (w 0x234448388ee8a2f 0x1bd425186e30796 0x23b408383fb1792 0x145e27185170fc6)) (q (w 0x263a451cbbf0f9d 0x23424c7c99f031a 0x267e3f1887f0306 0x14440608517131e) (w 0x68649881a10122 0xa541508cc904b9 0x1b2450688c517ca 0x2b243848703108e))))))) (q (q (q (q (q (q (w 0x22fc4648bc3088a 0x24449881a110f2 0x2f6a048c4e30a22 0x1f4c3f287cf06a6) (w 0x20da0d0cdc70f4a 0x271c07245118c62 0x144443f849f08d2 0x145e04880c109c6)) (q (w 0x1454048851111a1 0x147228bc5170182 0x20dc2a3842d0b82 0x145c31e88be931f) (w 0xef45d545178182 0x276c198872293b7 0x149c0608091131e 0x39443f49f58a2e))) (q (q (w 0x11a44fa88c51b8e 0x304271898f093e 0x39628b85270122 0x4e431d8c090b11) (w 0x3024fac511109e 0x1a644bd4a338a22 0x28cc42788dd16fe 0x145c04880c101ca)) (q (w 0x145e125825c81cb 0x14444bdc63d11a1 0x1c8a519c0910182 0x394226851113b6) (w 0x149c19880c10122 0x24451989f51466 0x28cc28885730182 0x246060809101ca)))) (q (q (q (w 0x3962d9823d10f5 0x2a7a11ec2310675 0x359c37e444d8462 0x31945be8ada8a4f) (w 0xfec661810b0212 0xe943e487e51c5a 0x242264c4450992 0x21ea048c0c10c7e)) (q (w 0x75c37e45739376 0xe1a0ebc6270a5e 0xc4c14686c9052a 0x30a410086f90452) (w 0x9744688bc9099a 0x21246de80fd06a6 0x234c43d87bb0ae6 0x15ce048853509c6))) (q (q (w 0x9b64768b5104d9 0x2694648808b12ad 0x1bf44cd826d1852 0x129c04489850a5a) (w 0x1e4408847884db 0x1a0c4cd8db91792 0x68438486fd074a 0x25dc6e3852f157a)) (q (w 0x129c0eb833104da 0x5b466787548343 0x2f2466980f301fa 0xa84355426d87f6) (w 0x11e644087c111ea 0x14bc37e899b04d9 0x13344a0888284db 0x59c03780f30de2))))) (q (q (q (q (w 0xfec136816f02d6 0x119c297426d8462 0x11e413689771b8e 0x15cc0eb81a104ba) (w 0x130c49884a709c6 0x24429a848b13b6 0x167411f880a8343 0x75e6438e0715ba)) (q (w 0x9741508be3070d 0x1c0c3648a0d03ae 0x1624222852d0e12 0x213c43f88ef13e6) (w 0x138c0d0898f11a2 0x276c2618931094e 0x1474210842d078a 0x24424580c10a6a))) (q (q (w 0xc3c0ff80b48343 0xe2418988471852 0xa84384825d0d92 0x63c1a988310a5e) (w 0x21e445f87b91192 0x129c27185350342 0x373a05ac9310122 0x4e40378ccf18a6)) (q (w 0x1f740bd81c68343 0x97415082310342 0x36f442488d113da 0x23420d0c79511a6) (w 0xfc41f281a11a02 0x21ec46a8b7f123a 0x14544988091119e 0x68606080b50a32)))) (q (q (q (w 0x19342a281c50b21 0x1b6408581090d62 0x2b6c5e483a10032 0x27744cd8a17120e) (w 0x1114378852d0dfa 0x66428885307f6 0xfec015860d0fc5 0x27b4476887f0b12)) (q (w 0x25f419989c48213 0x26142d98abd0a5a 0x1bc66784690d42 0x42e27181391b16) (w 0x266c36684c90345 0x1c2437e868313ba 0x138c0858e5b0a5e 0x1bc09c8c668347))) (q (q (w 0x220444183fb0de2 0x64084825d0346 0xf6c1f883f307ca 0x129c27184c30782) (w 0x126453340198916 0x24742ac8a0511ba 0x145449880910032 0x68406080b50a32)) (q (w 0x42c015825c8033 0x11a44cd86eb0fc6 0x11142968d8b0dfa 0x213c43f88ef0b12) (w 0xf041f983e51a02 0x122c25384e30986 0x157441b88dc8057 0x68400c802b123a)))))) (q (q (q (q (q (w 0x146428a89310122 0x211a00cc0c1016a 0x262c462825d13da 0xf946188793063a) (w 0x23245bf891d07e2 0x644618879117e 0x24c405a85150a32 0x6604880c109c6)) (q (w 0xe32015c9ed04b9 0x18fc00c409193fa 0x18b46f840198182 0x641d783ad0bea) (w 0x2b1416c882e8033 0x306320851e816b 0x2bc4084c54108f9 0x1d14234810b942e))) (q (q (w 0x21b41b08b37169a 0x21ac43887af10b2 0x214c57e87ac8273 0x1b044db885710a2) (w 0x68641f89fd0712 0xc7455284d70d81 0x1f0c3cf87e716d2 0x19bc03f841c8347)) (q (w 0x26dc26b862901e6 0x68c150838b0d82 0x1fac0988e6e8347 0x10c2098c7c711f2) (w 0x22043d887d301f6 0x4c609881a31106 0x62c3c18b430ea5 0x2a3456041a3830e)))) (q (q (q (w 0x68c3be870b0aea 0x61c3d241a382ae 0x21454e41d78efe 0x68e0d1823f82d6) (w 0x1bbc0eb426d907e 0xd844d3417182e2 0x59c6568c930b4e 0x7044c181a1069a)) (q (w 0x1eb41b088568383 0x138c41f81a103af 0x98c3658ab88343 0x182a131c9c10402) (w 0x27041a682630262 0x6844c182d906e6 0x30409c8cd90382 0x14d429c84e30032))) (q (q (w 0x2c240d041318a3e 0x30409c81310e52 0x9b2098c4e30032 0x1ec40c287630412) (w 0x4c40b881a30f16 0x30409c851f0a72 0x10c2098c4e30032 0x269c3868c9306c2)) (q (w 0x3cc08d8b3d0b4e 0x6945b081671812 0x14e428f41a18972 0x215c5e08850834b) (w 0x70407d87ac8383 0x138c41f81d70f9e 0x128c2b28d068383 0x12e40e082d90622))))) (q (q (q (q (w 0x686271851f0342 0x1ca44278d65092d 0x4c425c81a50342 0x147c06080190272) (w 0x12146c5413189c6 0x4c409cc3c70786 0x6862428b188263 0x4c465b801910d1)) (q (w 0x2a1c41d831e8383 0x5ac11789c883af 0x213a131c84f0646 0xd1c55c8a2d061a) (w 0x16f42f9824d024a 0x190424f8b390b3a 0x148c21684210382 0x4c428f8cb70342))) (q (q (w 0x32dc0e082630a6a 0x4c60d2851f0262 0x6863e38175110d 0x211c0e0c3131851) (w 0x33646ee860b0712 0x7f43a786c90a3e 0x21e446687b906c2 0x59a0fec8c909c6)) (q (w 0x1f6c3c98b611396 0x98e0ba81870316 0x69413181fd1189 0x64430851f0182) (w 0x30609888790f72 0x4c40608cb71189 0x3182060c51f0c8a 0x22c02f41319386)))) (q (q (q (w 0x73202fc3490fee 0x334a02fc05f139e 0x1d8443181a587f6 0x24a0fec86b04ba) (w 0x260c02f81fd0262 0x333424584c280bf 0x2184098884684c7 0x66c131898300be)) (q (w 0x102400c84e30332 0x4fc099814102de 0x202a02fc0c10c82 0x2c4209fc2d70476) (w 0x260c4a9426d888e 0xf1e3c883470647 0x33240db8e070e09 0x219c41e898313fe))) (q (q (w 0x2f120dfc1bf078e 0x332441e43c78f22 0x6fc15f8983078e 0x190409981410032) (w 0x220dfc05f0182 0x8ec16b83d513d2 0xf6e1a48347078e 0x57451580cf0201)) (q (w 0x1b24341838d1a4e 0xc741ae852f0e12 0x218c3c483191cd6 0x216c42c87d11c86) (w 0x127a080c7f510ca 0xf4e1e984098be6 0x9042e48d051015 0xb6444b83d30646)))))))) (q (q (q (q (q (q (q (w 0x7f41a4834705ae 0x5bc00c84e31232 0x30432081330282 0xe3416e82ea8647) (w 0x266c34586c90e8a 0x7242a885450df2 0x21441fd8a9f098e 0x127c41f846913fa)) (q (w 0xd241a3822905b2 0x138c19181ad0202 0x4cc0a0816f0032 0x17c12e80c10c82) (w 0x2e6442341bf837e 0x640df81c990c2 0x6fe06081330282 0x50400c83db1079))) (q (q (w 0x38c61483c50266 0x1904245851b04c6 0x212216ec1bf0182 0xc8e35389890a5e) (w 0x8a4141829f0ebd 0x2e6441f83230692 0x97425384e303fa 0xb7412e8c4f0392)) (q (w 0x640df8263035a 0x1904099814102de 0x215a02fc05f0182 0x4cc02f88711732) (w 0x17e06080190282 0x2f240228071017d 0x27744cd8437098e 0xfec22385310dfa)))) (q (q (q (w 0x1147048760808b 0x216c3fa812d02ae 0xa446868b2680e3 0x20f415f8201051a) (w 0x1c43e8826d0ec2 0xfec320886309c6 0x2243b0407190d6 0x9540c181970fa2)) (q (w 0x17c42c886300e2 0x1c600c80c10c82 0x1f543e480450ead 0x204c13640458fca) (w 0x2fe42480450ebe 0x4fe1a4813f068d 0x316409684e3017d 0x304320805f00e2))) (q (q (w 0xb644d941418032 0x5060388141037f 0x2d620e4c20317cd 0x73212ac115039a) (w 0x98e0fb8c0b1a1a 0x207464283191b85 0xda41a684e304c6 0x72412a83c706da)) (q (w 0x1c43208141057e 0x6346e141418182 0xda41b6826318ea 0xafc0e48255078e) (w 0x1c462c8141129e 0x1c6060864100be 0x21840a0c1bf108d 0x7f2038c0710032))))) (q (q (q (q (w 0x227a0c6c4e30c82 0xa7c16c841d01e6 0x21ec3b687dd017e 0x1dd20fecc4f11a6) (w 0x98e2d2815d0de6 0x2e64136c34d0631 0x313c022826301e6 0x22040d28762808b)) (q (w 0x23e40d2877a84c7 0x7f405f8263008a 0x19040968c5904ba 0x30400c84e3031a) (w 0x20f2022c07100be 0xb1c63640bf8412 0xc9c17a418d8586 0x696703886718da))) (q (q (w 0x10b42e9804b12ad 0x52c249851b084e 0x6340d281df00ce 0x39ec07988671c0e) (w 0x40418c834d107a 0x138c05f87d11c86 0x1c412e804500be 0x218c42c887110d6)) (q (w 0x12e00c80c10c82 0x94205fc9531035 0x254a080c06100ce 0x3d405680b1003e) (w 0x52c249851b084e 0xd2416b8a410202 0x3cc18c834d068e 0x97403f88511cf6)))) (q (q (q (w 0x11a45a740f589c6 0x1f3a0c6c49f0946 0x3164424889701ea 0x12c320805f008a) (w 0x63207ac0c100e2 0x3d441f41a5894e 0x2fcc5cc40f590ae 0x88405341fd9b0e)) (q (w 0x282c5988797058e 0xda40a4836d0696 0xd6411581fd027a 0x17c06080f505b2) (w 0x116025804500e2 0x211c115826d03f9 0x190445f804b90c2 0x138c02288cd10f2))) (q (q (w 0x31fc3e840458032 0x3d642c88630306 0x31620a4c6411091 0x52445180c100be) (w 0x11400c864101ea 0x88451041498182 0x270c3cb821b129e 0xdb440d834b1416)) (q (w 0xd640fe813d06d2 0x3d40a482d90456 0x1c4320804500be 0x213c022c0190182) (w 0x1ca400c88691612 0x4445124045808a 0x116321804480bf 0x11f43118ac30a85)))))) (q (q (q (q (q (w 0x266c5068a4d0e8a 0x2d34263835f0dea 0x1b42038c5a307f6 0x52628785131ada) (w 0x1cac3a2861b1735 0x168c38f8a171312 0x25fc23e4221888a 0x11a40a488630442)) (q (w 0x21c442c886d00e2 0x526271886710d6 0x98e37a8a4d08f9 0x2392136c5350aad) (w 0x9b4470887d00e2 0x1564136407190ae 0x11a4271807085bb 0x1c628782dd15e2))) (q (q (w 0x8ac562863703f9 0x2142038c2dd00e2 0x17cc1a28229153e 0x1c432342dd88d2) (w 0x6406080450292 0x52622288f480e3 0x15ba17ac3d512a1 0xd12191c3d50406)) (q (w 0x1e441e3c953039a 0xf6e08a81d087a7 0x10ec21c83fb0291 0x5244c882828293) (w 0x119e11581fc8293 0x2fc1e3c115078d 0x13260fe884688f3 0x15f43b5803b07ed)))) (q (q (q (w 0x192c402843d0892 0x13241a6836906da 0x50441582a10d32 0x138c6b6868f079e) (w 0x231c43c88cd1186 0x270c5e1403b9192 0x8ac0258999017e 0xec45f8847037e)) (q (w 0x21e443088cd09c6 0x114060801900e2 0x1fdc02082368077 0x96c19187130d3a) (w 0x2a9c2c785410a8a 0xfec2d180c30442 0x21ac438886d10c6 0x2dd2020c27d09c6))) (q (q (w 0xe7409983470be6 0x161415b82190446 0xf5410183230ada 0x1914020836707a6) (w 0x97400b883c8083 0xf2c0a4401790c6 0xa5416284a5189e 0x122c261832b0bbe)) (q (w 0xd1c2f98849093e 0x9741b383490452 0x1c60b788168097 0x39f41958e350bbd) (w 0xb5c23c8349009e 0x2fe1b383c7068e 0x2fc0d784c300e1 0xf1c271804b152e))))) (q (q (q (q (w 0x2f5c1b381fd053a 0x11e41a4824103fa 0xd9c1e3834705ae 0x19146668041002e) (w 0x30401d8019008a 0xf5416e84a48097 0x24b42a084e30456 0x5c66683d506ce)) (q (w 0x121428d83c50032 0x19146668041094a 0x64022803b0182 0xec2dd804b07aa) (w 0x21a4584884e802f 0x5e00c80170e52 0x21a201dc2470399 0x10600c80170aee))) (q (q (w 0x35b434787ed10d1 0x10400c88670182 0x127c2f98c008083 0x1161248791068a) (w 0x4f462084090695 0x19044108a71008a 0x5c12480c10a26 0x10b421089d4808b)) (q (w 0x1c60c18ac88097 0x12142488df5109d 0x1142bb804b0a36 0x1fb2022c041002e) (w 0x151c44b8a7b1ada 0x3040228017109e 0xf6c18340bf8c82 0x2d46b6868f0d32)))) (q (q (q (w 0x2fc16c8e8106b2 0x10400b80c10a1e 0x2fc2bb884e817f 0x1c43e740c1802e) (w 0x35ba038c8531092 0x2a1c26181f91c0e 0x167412689ff03ae 0x2d421684210b7a)) (q (w 0x15dc66681390a36 0x12446fa4017802e 0x5c06040b5890a 0x5e0208045017e) (w 0x6441e40418c7a 0x2fe2888016808b 0x3063d88b911101 0x2ff2061c63b002d))) (q (q (w 0x11142538acf0dba 0x214c313881707f6 0x138c423884910a2 0x1f3a061c0c30082) (w 0x1b7426341398126 0x1bf44ee899b1986 0x4f61fd84451592 0x213c00b863d131d)) (q (w 0x62c3ab40c38186 0x63c46a41418f4a 0x60c3e741498f86 0x5bc62c81bf9092) (w 0xbd41f889828443 0x129c34f423787a6 0x1bf411b8b9304ba 0x1c41fd8b7f088a))))))) (q (q (q (q (q (q (w 0x2124428809310a6 0x138c41b8847109a 0x30c28a804506e2 0x213c00b86310c76) (w 0x1c4110804480e3 0x11600b80c30a2a 0x1e44318840b13a9 0x20fa038c3710a32)) (q (w 0xfec0c64045808a 0x5c31f80448187 0x88667a87e4808b 0x63c31d813d10d9) (w 0x138c3d7863d10c6 0x21ac4308859002e 0x1fb4292413d8032 0xac43442378d32))) (q (q (w 0xf943c4831d1316 0x21b411b84bb07e2 0x2dfc431863b01ea 0x219c42c813d0a2a) (w 0x11400b801909c6 0xfec63884c68057 0x2b1457a872881eb 0xb6431a862d1382)) (q (w 0xae02280170056 0x6401580bf10d1 0x4f626181d6817f 0xc341938009063d) (w 0xf14025813d1c0e 0x1044ed898f0a3a 0x5c6fb80b505b2 0x10602280bf0056)))) (q (q (q (w 0x313c35085ab0fc5 0x8401280a7129e 0x8a412e8a871892 0x444099813b126e) (w 0x2e640fe8d8701e6 0x14541b8807108ce 0x2fc6fb863b0082 0x10c00b80450056)) (q (w 0x2a6c3f94017808a 0xebc1d6800b001e 0x5e00c801710ba 0x28c200cc6890281) (w 0xae1888313059e 0x972020c2011852 0xebc4b74045851e 0x1c60cf87b08097))) (q (q (w 0x21844358b910f5d 0x2fe4d58a3e816b 0x1bea099c0610299 0x4ee0b5816700a6) (w 0x4f645388e904d9 0x50625584af0da9 0x75e4a3890b1705 0x37741c483131431)) (q (w 0x96e68686fa846f 0x80441c8ac70509 0x10e2136c85503da 0x15c41368ac70ffe) (w 0x247c4ee8a0d0896 0xab46b986bf0d8a 0x6a4104429d8ef2 0xb7645d8855056f))))) (q (q (q (q (w 0x97460c808d03a1 0xc4c0298387053a 0x23c445b816b02ce 0x22ec42a8043110a) (w 0xc1e16e864111f6 0x1bec13689d116c5 0x1afc14e891f04ba 0x5bc29e838b1306)) (q (w 0x190447d82dd060e 0x2154021888511e2 0x190447d426d9176 0x10c44282ad05bb) (w 0xa8416e430790aa 0x1de44aa883906b3 0x21540218885060e 0xffc08f8cd0860f))) (q (q (w 0x5ac0b380530df6 0xebe42a88bb11e2 0xd841e2c63d11fd 0xebc0cf83c78f8a) (w 0x10c442830704da 0xf1c442426d90aa 0x7c2183c8550086 0x1a5453b8d710416)) (q (w 0x7b4329830f0622 0x5741428283008e 0x3340678679123e 0xa7c1c687710d7e) (w 0x1532105c17f00e6 0x35c410d862b139a 0x804614831114ee 0xc74105825d075f)))) (q (q (q (w 0x206445288e90f42 0x2154021888511e2 0xd22105c26d0fd2 0x6cc123826f00a6) (w 0xc8419386fb18d2 0x23a41008c2904b6 0x23c442a84b91306 0xa7416e41b39176)) (q (w 0x6cc41c829f0716 0x23c410581b1060e 0x10c442877902fe 0xa7613687e910aa) (w 0x3e4592865b0e6d 0x5fc0d887c513ee 0x1fa442a8043110a 0x2d8a16ec86f04da))) (q (q (w 0x7b45b143078402 0x1afc48f8285078f 0x20e4039829f1436 0x1fa40bf88f1060e) (w 0x22143d0831d04da 0x1ce3bc88550086 0xa763bc829d05ba 0x1ce3bc820b00e5)) (q (w 0xab46b98bdf0719 0x40c47d831300ea 0x260c1e583cf0c82 0xa7403984b917d2) (w 0x2214478877902fe 0x1fa442a88bb0086 0x303c465407384da 0x14fc09e8a7d0f8a)))))) (q (q (q (q (q (w 0x19e44ee8439087a 0x9b43f488a711d2 0xf2c25c80730376 0x22ec4788be9079e) (w 0x974100825a8417 0x10c44282950542 0x190447d84b91306 0xa7642a88f11176)) (q (w 0x18c09e811502a1 0xc3c6cd84970396 0x2e24189834d10de 0x2214453838d0716) (w 0x23fc25c89830086 0x22ec03981bb0c7a 0xa74474885511e2 0x8040d98b628397))) (q (q (w 0x1afa0d9c85511e2 0x20e403f81cb0416 0x72e13687e90366 0x15340e8836d141d) (w 0xc445b18d4d1ae2 0x7b421e89928417 0x1f1409e820b0a7e 0x20e403f81cb02ea)) (q (w 0xf2c320829d0366 0x12e45f48b8f1306 0x221447888e90376 0x1fa442a88bb0086) (w 0x22120d9c07304da 0x80441c804306b2 0x28720e5c85511e2 0x1fa40bd81cb00fe)))) (q (q (q (w 0x6cc3d0831d04da 0x20e40f68043110a 0x72e42a88f10402 0x5340a886cb0191) (w 0x542105c15d01e6 0xd3443781c904aa 0xe245c1829504ba 0x19e435f838d1276)) (q (w 0x18f403488ff0416 0x4f429f84b314e2 0x23c445388e9036a 0x9b43f4817b00e6) (w 0x22140d987a1063a 0x72c42a88bb0086 0x1fb209ec64111f6 0x303c4658a7d096e))) (q (q (w 0x22ec47888a711d2 0xf12105c26d0fd2 0x9b43f4817b154a 0x21540218885063a) (w 0x10ec22183cc84ab 0x137436d83f9086e 0x3dc06788cb0caa 0x303c10580f3016e)) (q (w 0x19e44ee815d02be 0x4f43e282550d7e 0x1e840bd8819114a 0x221413687e90366) (w 0x190447d88550086 0x24ec12d825c81ef 0x12cc6048bd10d7e 0x3dc21e8ce1013a))))) (q (q (q (q (w 0x23a4037864111f6 0x1fa40bd8073114e 0x6cc3d0831d04da 0x215445d8043110a) (w 0xa54414413d8396 0x2f4435f838d1276 0x23ec21e8ce10966 0x229c474864101ee)) (q (w 0x9b43f4817b00e6 0x22140d987a1063a 0x72c42a88bb0086 0x92c1ff40f7827a) (w 0xafc6a6854d1266 0x97450389ef0522 0x72c09e80f700fe 0x9b43f488f110aa))) (q (q (w 0x11ec374407380e6 0x6c05b80d081ef 0x4f60af828502ba 0x4f45e884130ccd) (w 0x27741e5807f0876 0x1afc2518679123e 0x239c2588619071a 0x60c45d84a7114a)) (q (w 0x1fa442a8161110a 0x10e209ec07311ae 0x10c442416180fe 0x117a0e5c8550367) (w 0x3794299420b883e 0x360a12ac6c71312 0x30a4478425b8232 0x18545cb426d90aa)))) (q (q (q (w 0x113c1c68b6d0d8e 0xacc47d8779032e 0x86c1788c69056a 0xa5413683130622) (w 0x72c03988d7051a 0x9b642a88f10402 0x2d8a14ec23b16c5 0xe044748327075e)) (q (w 0x21544788201061e 0xa7463442dd8396 0xc44178826d05ba 0x21544788201061e) (w 0x6c1078a3484db 0xa1414180b7008e 0x1a0c354815f02ba 0xe2c03f815f85ce))) (q (q (w 0x206445288e7071a 0x1b2413688390396 0x1cc46b85330e12 0x35c1ef802c841f) (w 0x34418a838905da 0x1433082eb0cd6 0x2dc00e80490c92 0x349c0b0843702ba)) (q (w 0x83c14f829b00fe 0x1b24341866d13ba 0x239c29987090dfa 0x1cc46b8819114a) (w 0xb613688390396 0xd7406bc63b11fd 0x7c4143420f8396 0x1aa403f8653008e))))))))) (q (q (q (q (q (q (q (q (w 0x1a443418d27016e 0xccc1a4886e853b 0xa7400d82870452 0xd341078a2b05d6) (w 0x206445288e70712 0x3cc0e5829b00fe 0x20e43418d270d52 0x385c18c420f84da)) (q (w 0x229447380d7053b 0x195c0e5807311ae 0xa5c14d881911ce 0x72c1c1826d1072) (w 0x11040e5820f062e 0x83e03988d7005a 0x1c2429785af01ad 0x206445288e7041e))) (q (q (w 0x110413688390396 0x83e03988d7005a 0x1c5418b86010aa5 0x23fc70b8e050cae) (w 0x206445288e70c76 0xa6c2e6807311ae 0x72c1368839052e 0x1cf44c482dd8a5e)) (q (w 0x110410786c30d8e 0x83e03988d7005a 0x19e439e86fd05b9 0x1fc107815d0cfa) (w 0xb4220826d1072 0x1952107c07311ae 0xa0c05b801b008e 0x247c693815d050a)))) (q (q (q (w 0x2c7a023c07f0cf2 0xe2c40c88e70636 0x23fc70b81cb071a 0x235c45288e70c76) (w 0x385c06b42dd80e6 0x239c16e86bf008e 0x9b441c8819114a 0x1cc46b802d0882)) (q (w 0x57c1c6402d841e 0x14bc4be87090d92 0x239c03f820f005a 0x1cc46b8819114a) (w 0x1fa413688390396 0x12b4254813c805b 0x9b441c807311ae 0x232c27480c2808f))) (q (q (w 0x16dc1e488f708da 0x235c45388e90b86 0xa72061c49f00e6 0xc8432b8d9b06ea) (w 0x239c4748c6905c2 0x235c42a8819114a 0x289a09ec1cb00e6 0x9ec1a6836d1a9e)) (q (w 0x2d8c37d824100c6 0x215406185eb0ac6 0xa7c3bc87e900fe 0x184430c81cb1072) (w 0xa5425183cf1306 0x9b403988d7008e 0xb445d88f1094e 0x15ec19383b280c7))))) (q (q (q (q (w 0x4f406b40c383f6 0x30c25682970536 0x1cc46b84b10f42 0x9b441c829f0ef2) (w 0xb402382950396 0x35a023c85511e2 0x1b9a023c04700c6 0x5841c6838b02be)) (q (w 0x128c5e883cb0d7e 0x72c40c88a511ce 0x20e403f88bb094e 0x232a031c7e904da) (w 0x2f4423686fd04fe 0x1fc03988d7093e 0x129c3f4826d1072 0xa7c3bc845b1176))) (q (q (w 0x20e4016843d00c6 0x229c02381cb04da 0x34ba016c0d711d2 0x1e840cc87c509f2) (w 0x4ec25886190c22 0x1cc46b88bb1306 0x23c4253802d0396 0xf1c6d5404781ae)) (q (w 0x1e843bc831d053e 0x59c512806f0336 0x13e44ce87c502da 0xd5448683191196) (w 0x20e40e5807311ae 0x23c442a8b7704da 0x18e06b886f005a 0x2f6206bc1110649)))) (q (q (q (w 0x72c03988d706c2 0xc7412a838c8277 0x1e84023807311ae 0x35c3bc829f00be) (w 0x18ec47f813b0f8a 0x9b441c802d00c6 0x235a016c8bb0396 0x23ec0e580730dfe)) (q (w 0x11e1368839005a 0x72c039875111ad 0xb447d826d1072 0x57c1c5402d808e) (w 0x323a023c6c9071a 0x1bea031c6c90d52 0x1f143bc8acd1942 0x63c0cb87e90f42))) (q (q (w 0x72c0168183032a 0x2c2016c07311ae 0xe3a039c0e91212 0x37405840d78236) (w 0x4f6034813b829a 0x16120afc24914a5 0x1fc55941cb83c2 0x9562228b14841f)) (q (w 0x131a136c19f18b1 0x1ff4542427f89d2 0x98e1318b2e853b 0x13a443d84ef00e1) (w 0x32ac529800c80e3 0x111c1d842dd848e 0xb9e100856e85c3 0xbb618883430525)))))) (q (q (q (q (q (w 0xc1e00680091859 0x10ca192c9fd107d 0x222a199c04f00ba 0x13fc00b4343893a) (w 0xfe407989e686b3 0x41c576894686eb 0xebe15a8c7a871f 0xec64ba82d70a95)) (q (w 0xece043802f015d 0x2c4a1e2c5131b39 0x2c21e3c4e907f6 0x2d21e6c06908aa) (w 0x79416440b5997a 0xac463c43df83c2 0x10c2158c23b06ca 0x1fc48a43f189de))) (q (q (w 0x11d21ffc2a11276 0x21e2204c48509a6 0xfec59d44139286 0x10863bb88f5130a) (w 0x2352221cd8711f5 0x8040ff863d0b12 0xdac1b78e148897 0x385417c830c88ab)) (q (w 0x119e0f988e51ae2 0x19e40ae806f14a1 0xc341898aa50d7e 0xcfc59e87e702ea) (w 0x112c47e81ff01e6 0xdb43e183651106 0x2a2447d433f88ce 0xcfe2338269067e)))) (q (q (q (w 0x112e19f8b9911f5 0x110a233c1150e0d 0x112c19f870700b2 0x2a1c47d433f83fe) (w 0xc9c70a433f867e 0x301c43c44438642 0x21b2209c8610826 0x21ea225c8c9020e)) (q (w 0xa8414044799cb2 0x11ee15d8c0a8503 0x133a245c34f1759 0x107c295449788d2) (w 0x12be01780e88957 0x39c07583f314d5 0xa54150882887e7 0x132615a880a8987))) (q (q (w 0x11e2165c6a10595 0x69c3ca87dd02f6 0x11e6149825c834f 0x133647e82a1110d) (w 0x2352269cb350fb9 0x82a27cc98518a6 0x454508420b87da 0x32e43dd450f8242)) (q (w 0x218c45f88d311b2 0x319c06045119422 0xf1c43d45198fa6 0x116c22887630a37) (w 0x97228ec87510fa 0xacc12e420f841e 0x148e22484388a3f 0x282a295c0750ebd))))) (q (q (q (q (w 0xb92296c215145a 0x1602172cc7503e6 0xa454345398ac6 0x14b46b789bc8a87) (w 0x85416c8a8904d2 0x123c3f5452d85f2 0x19e40ae87db0f4a 0x2a6a2a5c6bf0d82)) (q (w 0xeb60e681d1075a 0xc34188852d1731 0x11b4551452d85b2 0x1574032455199c2) (w 0x11cc73f872880cb 0xcac1ce45539846 0x5cc3b14557858a 0x6600c87b10fa6))) (q (q (w 0x155a0b9c11b0b4d 0xb1c06145578372 0x158e0078d4a8187 0x270a1e2c1b50789) (w 0x13bc6254573800e 0x15de1de85d08aeb 0x68a2bdc1810b49 0x7ac18341a382de)) (q (w 0x7160e2868683d7 0xb7214cc00f0531 0x6b409e42dd8236 0xc1e124828e827b) (w 0xb722bbc3c10aed 0x41c00042dd8116 0x15f625c8a928003 0x160619583290011)))) (q (q (q (w 0x24ea2d2c1131449 0xdac6b7435186a2 0x4844b445a786de 0x12941ea81d08b5f) (w 0x1eea2ddc473076e 0x3e455045bd81fa 0x3cc6ff45c99c5e 0x14e22e8c4cf098e)) (q (w 0x1dc3bb43e787ce 0x174e237849e8a73 0x21e443d839b0181 0xe6e27488568183) (w 0x4ac093804d02a9 0x177e70e814e824f 0x23e446681c710e1 0x6e401e46018fd6))) (q (q (w 0xf4a01ec0ed01d6 0x87c605460b86e2 0x41c407460d97ea 0x36e423b815c8c37) (w 0x188e1098afa88ef 0xe3a313c0530255 0x233443888f907f6 0x30bc466438f8fd6)) (q (w 0x18b64f1861a8c57 0x18c60b7815112ed 0x23543b68c531675 0x22fc46983fb0fba) (w 0x313c35085aa8c6b 0x57452a80468c6f 0x1a0c693807f019e 0x292c18c870906ba))))))) (q (q (q (q (q (q (w 0x21943c48e6b09d2 0x196e43087f510b6 0x1f4c3f382ad0ead 0x1f744ef87e68cc3) (w 0x273410d88328ccf 0x1fc3f3466d83e6 0x1b241c6883e8cfb 0x11a45b746878e12)) (q (w 0x1ebc1b088708d13 0x49c0a7469593e2 0x53e15d84c8824f 0x13260ff8b750521) (w 0x6dc006896d0bf5 0x53c26489531a1a 0x17e42fa82d50c8e 0x17bc3208a051be2))) (q (q (w 0x542264c63b0086 0x2d7a2fdc1ad00d2 0x1942cf46998336 0xa8412e40658b32) (w 0x21ec0c5876c8d3b 0x16c2086c10d0f76 0x110470b418b880e 0x712220c52f0a66)) (q (w 0x982001c6ad0006 0x9446c341c587c2 0xae46404251905a 0xf860fa82618566) (w 0x39822abcd9f0aad 0x16c63ee81a706ce 0x1a7e70781f30f9d 0xcf4355c3110f9d)))) (q (q (q (w 0xda4130869f051a 0x16c62d8864502e2 0x1b5a1f0c1e107c1 0x1f8c0e4869f89da) (w 0x1ac616b87e88d5b 0x1aaa361c6ad04c2 0x1ab436183450512 0x1ac41a245b18b62)) (q (w 0xe741948c7c8d57 0xd8c1b28c808d5b 0x155e15e85570d5a 0x2d3423485f90fd1) (w 0x12e43ec46ad89de 0xbe468846c38a7e 0x1f620fac1f505e6 0x1f8422c8a7d0aa2))) (q (q (w 0x1fa2368c4530fae 0x1b6621880f3027e 0xd8436887db09de 0x11743f3863d0fd6) (w 0x1f942ab87d30fc2 0x1b6236dc7d71aee 0x18f43f546d98fc2 0x1b6c1d9869e8dbb)) (q (w 0x155c4bb87a503ea 0x1b620fac16f0b62 0x19dc1c343b389de 0x1d3c3a586c9141a) (w 0x18a427186c28cef 0x1fac2ab87d30cee 0x19bc1d987db0da2 0x1fac1b087e70fca))))) (q (q (q (q (w 0x1aaa1d9c5570fa6 0xcc413e83b3128a 0x98415f82950c7a 0xa2436587ce8767) (w 0x1ca410182928513 0x1fa436b85f7010e 0x1fac35687db0242 0x1f9c144834b0fca)) (q (w 0xdac18082f3069a 0xecc68c82bf04c2 0x155c3d2897703ea 0x7d61f0816f0b62) (w 0xd1436b83b11b25 0x35dc50782bf04c2 0xcc43eb827d128a 0x1b5c64387ce8513))) (q (q (w 0xf8470787910d62 0x362424043b183ea 0x8ec033827b075e 0x1e441d882611902) (w 0x383c14487d702de 0x1fa2144c1f507c2 0x1f3a182c3050c0e 0x31435883050642)) (q (w 0xbc5ce43059c1e 0x98464086d7010e 0x383c1448791060a 0x5bc2d883e103ea) (w 0x12dc58d87e283eb 0x5c53e84fd09f6 0x9863ec87d70fc2 0x2142144ca7d002d)))) (q (q (q (w 0x214c3d6875f0f02 0xebe00b8854860b 0xbee07782fb01d1 0x3ee07d8dc70f5d) (w 0x14543de87b50a19 0x36dc07d88608763 0xece021884481f7 0x10621f0c0570865)) (q (w 0x5fc3af441982fe 0x5fc3b5450d907e 0x3664423451590f2 0x20cc111856c8aaf) (w 0x19642ec41fb83f6 0x1eb402187b08b63 0x361a18ec31d0bb3 0x14ba135c27504d6))) (q (q (w 0xe2c1c48531038a 0x19e433986bf0dfa 0x5a0e2c3530cf6 0xc743be427594be) (w 0x1dcc4d9875e863b 0x1be432e87cb059e 0x3f41188bc904ba 0x26ca303c4ef0aea)) (q (w 0x1bc06a462985aa 0x19661028d0a81ab 0x19be23784b5093d 0x19ce1e78d010945) (w 0x2fe403e8e210835 0x249450b894d0672 0x1e2a03ec231123e 0x106e3be8795031e)))))) (q (q (q (q (q (w 0x221234fc1870f75 0x326443f46ab8a5a 0x3832356c025004e 0xd8c5ff46b186c6) (w 0x1664540859e86c7 0x1ddc0bf87e68b33 0x14343e7459f9106 0x2fb468083c88a1b)) (q (w 0x304c21384d88d87 0x11861f5847308c2 0x25e423784c90621 0x21fc41f88850402) (w 0x179443a887d08b6 0x273c3e946cb90ee 0x25ac44085630a3a 0x18ec44385e10bd2))) (q (q (w 0x21e414c88848a3b 0x32cc43b85e90a3a 0x1fe228ec6410d96 0x179428e887f05ea) (w 0x5c442451d90ee 0x29e46394563829a 0x13a42b180f300b2 0x45c282456390f2)) (q (w 0x158e06380610ac6 0x12d42b184af0ff1 0x25dc0d38877018e 0x5bc43d843d18ce) (w 0x16345af87f8895f 0x21dc33788848ac7 0x158c3d881890f16 0x21d443e845b095e)))) (q (q (q (w 0x221c320887b0bc2 0x5bc28e825d0c76 0x9c2b6887e8313 0x2e043fc816b004a) (w 0x253c08681930f16 0x17940b781890ec6 0x3d20c4c64110f6 0x21e4440819389d2)) (q (w 0x21fc44284610822 0x1a344b384691826 0x21ec2f0843d1602 0x97431d88870c82) (w 0x118643b81890a3a 0x129443c8b7b1101 0x256c2dd84a717da 0x21fc44285d308de))) (q (q (w 0x11bc34644af90ee 0x12bc6338877110a 0x9740c4846108b6 0x21f4320887b0a3a) (w 0x5420c4c43d10ea 0x18406482ff85fe 0x12be08384ce88c3 0x244a28ac5150fb5)) (q (w 0x364228ecb831216 0x158e1c68389052a 0x5422ddc3211b4d 0x9ee035827b085a) (w 0xde40aa82790c71 0x10b616c84be84f3 0x21f43f081750f79 0x1786337802c897f))))) (q (q (q (q (w 0x274c22c84530792 0x12fc0b889770032 0x5c01644598086 0x14fc25f8a7d0bd3) (w 0x5c425c845913a6 0x12fe021897702de 0x121425f83e91691 0x2fa425c853f093e)) (q (w 0x5c44bb816f08b2 0x12163db83e98086 0x347225fc08b04b9 0x112337cc4508e6) (w 0x1eda365c2950542 0x5bc33146d19af2 0x397454681690eaa 0x173432386d10f72))) (q (q (w 0x268402b805b0702 0x2a9c2a085f7059e 0x1f142fe83f914ae 0x1f1c2d189b70c4a) (w 0x1ebc54487ac8da3 0x17402d87c50da2 0x1b661f482368da3 0x2a343d687b70f7e)) (q (w 0x1b043968ae90eaa 0x191c3e385a30da2 0x1b4602d83810b9a 0x1edc3df816d0db1) (w 0x121236cc6c10f5a 0x1eba36dc16f02d2 0x5b456987a50d9a 0xe2c35f86790f8a)))) (q (q (q (w 0x27bc12e82a10db6 0x1ee402b805d00b6 0x27bc3df46db880e 0x1b6c3df46e98f5a) (w 0x1b4636887c10f5a 0x1f0411b871908f9 0x1ee42a08547090a 0x1efc52f89cf1832)) (q (w 0x1f1c2e687b70f8a 0x371a242c6d10f5a 0x8a402a833902da 0x249403e87c1012a) (w 0x297c3dc87b30f4e 0xc4c4b0831c80fb 0x1afc6ee838702de 0x1edc3e287bf00fa))) (q (q (w 0x1eb41c085cd0c8e 0x121412e82a10da2 0x74c33b8b0c80fb 0x1efc04a87c10b46) (w 0x1b2c374825d0f8a 0x1e9c03e805900a6 0x1f636887c70f66 0x377407981210a95)) (q (w 0x1e9403f83e9083a 0x1edc3e2857305b2 0xa8403e87af0f5a 0x91c02986e8863b) (w 0xc7412e84850a97 0x29ba03ec07d0f5e 0x2e1416e431d83c2 0xb76123800702e6)))))))) (q (q (q (q (q (q (w 0xdac4e082d30f59 0x167402b815e85a7 0x153460c415f848e 0x57c3d683bb0a4a) (w 0xd241b786330b7e 0x91c16e82d30a96 0x1eec2e680070f7a 0x297c3e2415f8c7a)) (q (w 0x1d5420c87b71b6e 0x22c02b80830f4a 0x1eb429289ef00a6 0x1ebc31e87bb000e) (w 0x1eda0afc07d02be 0x15345fc87b914be 0x149452b8c190a82 0x92c3e087ad0db2))) (q (q (w 0x8a402a805900ba 0x18f43dd85cd000e 0xd220afc15f00fa 0x275c04a863300b6) (w 0x25dc0a9810c85a7 0xe0438782dd82de 0x57c12e84198f76 0x1f431e87bb088a)) (q (w 0x1a5441687c480fb 0xb72242c34d02bf 0x18f420c42dd8702 0x106603e87ad090a) (w 0x11143dd863d02bd 0x1eb403e834d0832 0xa540e085ce8833 0xb7429282011a1a)))) (q (q (q (w 0x1eac003863d0f76 0x1eb40af87ad0832 0x1f62ec807d069a 0x57e1a6882d0d29) (w 0x3114337805b0355 0xb740af831909c6 0x1eec3d687b70f8a 0x1ec431d87c70c82)) (q (w 0x1f603e87c30c86 0x310c14885e70ad1 0x3a3424f41c18406 0x106610287ac85bb) (w 0x10642b783d50f6d 0x10663df807d0e16 0x2cfa242c2ad16d9 0x35322a5cc430406))) (q (q (w 0x16122a6c5690446 0x1c721fac3f5044a 0x1edc3df8743040a 0x1eb403e870b0832) (w 0x7fc176816c80fb 0x1f43e242ed811a 0x10664cb859a80fb 0x15be3b586070ea9)) (q (w 0x166e0e8808d1479 0x4a22cec6f7098d 0x31422dfc5471486 0xdc46c345cd8dbe) (w 0x10646c98a028b9f 0xe0c05e44198492 0x17660a280f08707 0x2c3a09dc1ad0275))))) (q (q (q (q (w 0x138426d83f909c6 0x1bf45e584d88c0f 0x5744f3867907f2 0x38ba26cc60701e6) (w 0x26ca319c6a31346 0x804292466f85e2 0x84c2b646a383fe 0x315c54146d1843e)) (q (w 0x1b6625b811919ee 0x146236dc26f1b49 0x1aaa28cc04307d2 0xd12355c0431926) (w 0x8041468d970db6 0x337c1118d3c8db7 0x8040218c29051a 0x321413989d68447))) (q (q (w 0xb54111821f1c56 0x10c43e8c9b0a8e 0x1b7e44289b30402 0x12862b08cfb0941) (w 0x158602186df1045 0x322a2e6c5cd0a45 0x132443b46df8086 0xbc40a782230be6)) (q (w 0x208c0d9887d1366 0x18a400642238086 0x23c0db8d0d056a 0x21f411189ed004e) (w 0x208c10081b30dbe 0x10c4118c290086 0x17cc2508876836f 0x337c01389b313da)))) (q (q (q (w 0x208c1008d0d0ff2 0x21da111c0430366 0x277466288791202 0x31442e6872b0796) (w 0x220c224857119f6 0x18f443d44a18ec6 0x298444386150a42 0x148c4ee86fd0e56)) (q (w 0x12844f683cb0b9a 0x1f4c2b08881052a 0x112441181b30dbe 0x10c3b181b71106) (w 0x208c61481b70446 0x188c16641b78086 0x6dc14889ef04ce 0x88e02188230402))) (q (q (w 0xaec166c6291909 0xa444f782670446 0x208c0d98201036e 0x188c14841b78086) (w 0x99c166820100de 0x6dc03789ef0522 0x6cc02188230402 0x321431481b2836f)) (q (w 0x10c41182b30572 0x7243fc41b3836e 0x8040db81b31a1a 0x59a0d9c0431046) (w 0x3f43d8407180e2 0x2f4c24c8af6836f 0x12dc3cc86210f42 0x88e320879b0966)))))) (q (q (q (w 0x88c133c63d0f45 0xb362398b048447 0xab433b8b0d0b61 0x8da250c5a30892) (w 0x1d3c33b86c9070a 0x30a21c2c6130c4a 0xa8455a825d19de 0x183c66044c9852a)) (q (w 0x2574290c6250d8a 0x1e1c1c284c90cee 0x1e241aa879d0b46 0x12843a980690993) (w 0x1e241aa8b210efa 0x12863ce83fb0b46 0x17e46b7849903f5 0x20d41b68369158a))) (w 0x1e1c11582d903fa 0xfdc78f005a 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,7343009794144423306277822988017678),(1,262473513392682076546491834408),(2,14794586003383372562438),(4,1026919682631073927),(6,1026919682631073931),(8,79174099320848),(11,133605495619799),(12,864778000343892001),(21,458093129016449870434077507610),(22,242),(26,7969898751338826858631),(29,873801143792525446),(30,534850550383536977367725670534),(32,571983612962746249051568865306),(33,1581239),(34,96768432914478),(35,71946493676246668789299004826024402958),(37,16376553667),(47,102815008792729),(49,130872971774374953070362638),(50,1058470170803470504),(56,58034306099740708356972608),(57,37887480772766443279360019608707891336),(62,1277980),(68,96217938993297),(72,11806735945873540644896),(73,1491103),(74,1094503917571096746),(90,4746638510285410789952951438008334),(94,777456570030584210928213245992),(95,986395533261389980),(96,4746638510285632150885134487511054),(97,8892371075658583056529),(106,10670579727),(107,1058448728715944075),(108,37782510941170765541007377),(112,15100985468),(114,1008911879848984609),(122,3948017612972844777486),(123,3689749680743579713554),(125,8043618172539943247899),(127,117570471193471488694116358),(128,8633859946850014077069),(129,534850550051491076043279827078),(132,13356465095208189386843),(133,8377259161538005623649387961737307),(134,1008911880117420065),(147,544759510679549847462653173908),(151,309514329630138465305336471574),(152,1094477526070452358),(153,66496823744058005491163275),(156,1490974),(157,4462667441651053929332178511077516),(158,4462667441652123926058495919726737),(159,73450656103665879947215002),(160,123314123386405014953541657),(164,8855446047466539458593),(167,8892357563211104788655),(169,87971601719435),(172,9298140900131283918875),(175,76171292577585963893006397),(176,1504246260704862239),(177,720663361889640583),(184,864778000343957537),(185,842260551895662620),(196,132505178472512),(197,8966176086146227085451),(198,7969961764346053345294),(201,37782879903088132691197966),(206,114910240563337),(208,9298023790048297885727),(209,68008977151764571309482017),(210,7932514332894577639438),(211,1008911880251703329),(213,1094495670428688586),(217,127005874454574),(219,7084252335878412132379),(223,1008906382692851745),(224,1085494518957334663),(226,390660774542806199975480254115423709274138),(227,3948013091778682159135),(228,1040428282691068039),(229,131957033337013),(230,106664104640646),(231,214),(232,15234842758),(233,2170381255323172849328379369218082),(235,309512515282083774287235506190),(236,106663970422918),(237,9298240006265819447430),(238,106664775729286),(245,8412526041763293757582),(247,123615100291544634567647238),(248,161630893957126),(250,6899870500373311791134),(253,5111739214010529561432974431551512),(254,8965991421517195829382),(259,72544072590553387317395590),(260,968374535937319057),(261,1080992018707652811),(262,15033966688),(263,6419800242508404088858),(268,128104850071694),(272,1053962170175938590),(273,8670983143871088885784),(277,1094501715594895495),(278,11806479192865420779552),(279,1094477526070321287),(283,96722588789153246367678496),(284,10994736874783114616842),(286,11585037195888675905562),(287,48362899551845720439398433),(295,109412398870107955571154991),(296,73450877464594764998754476),(297,1053944578930204810),(298,4169401058205423108110),(299,986376289995858059),(301,68916852234211894783967389),(302,1425454),(303,8855477611152341549190),(304,1094498419341508638),(305,37783101309056862373797917),(306,14698569910),(307,123705259687960),(309,1094477526070567053),(310,123707608785053),(314,1094496219915960474),(316,76473561092620302077370516),(317,507612242114560930430376452250),(319,12765709902292852555850),(320,11142342363015744405542),(324,73450656270317760542212290),(325,833262149740863630),(332,8966104026350548803723),(334,1035928531555958927),(339,73450914538247790649860290),(341,1058442681200550027),(343,1441220604597805088),(344,873804443132747949),(347,1013428125940572305),(357,91282754682837882812882986),(358,777500098112323837168122822715),(360,168228769128466),(361,76473524266718036718076043),(365,102266796671155),(366,1135040711928504530),(367,1040438178900009098),(368,3579082722149448949774),(370,579424854020289055635369484460),(371,1040455772025577647),(372,100066229624975),(373,117269494144196338226946082),(374,842273747377578119),(375,128150416794022560659816468),(378,1044962121572802695),(379,321263112565330333312722423503567937839244),(381,972877036053012616),(383,66497598520821549844570252),(386,72544183072845150305345567),(387,1058448728581857422),(396,4612122918173140287520),(398,1080969475833340048),(399,8966153550553756844166),(401,1040455773166362759),(402,105565331324985),(409,8707854109071897878667),(415,1080966727188471920),(417,1769667),(424,34155733468816078933450784),(427,1135036313881665675),(428,1139544311488815319),(433,1094480824873951402),(441,9298253490675684294790),(442,7490076195850933231630),(446,87971601817739),(449,6368924223201703130444958292852776),(450,571983611118288040851409436729),(455,5111746641951926574232986437550094),(456,56825306493165181198278796),(458,12322934006826255736902),(461,1135007168165814363),(470,8965959893569951056006),(471,121510666363062),(472,1139534415615557660),(473,1753281),(474,1085496717980950733),(475,1094495120403980427),(477,5132051337498636936644635561001099),(482,8301958157414907936913),(483,4612167956919937654801),(486,72845344589573134576918664),(489,7158183480145334214790),(491,117661167575174),(492,126457260597382),(493,1022419930287661190),(495,1080969475833340078),(496,71334740861516985543000203),(499,131957033328807),(500,968374535803076641),(501,1094495120404390089),(503,435805674616520401644369838214),(504,37783101309053012002709530),(505,564567458592812495182918525076),(506,16108036233),(511,34154552733070276901994527),(516,121510397894811),(517,119860459298954),(518,128656552321162),(519,128657491845258),(520,1094504467595583690),(521,792347518684199853932508037176),(522,58035339135439730027274273),(523,1058470170803527819),(524,9298240006267967332527),(525,8265006121922442043416),(526,463043377573595008880301309966),(528,4868357704340248473414348109504538),(534,8966135553199758074039),(535,106115086688337),(536,37783101309053563839152154),(538,1085496717511073962),(544,1010265462141132823407404531744),(545,8855270421928506237040),(549,8855419042361449373723),(550,32342381650910976496066607),(552,8892357587952331268290),(554,9335133469124001595504),(555,3948040130967558660110),(556,7933041304633146048545),(557,8892357580805304238225),(560,4462655047742850250367179798225035),(562,131956429430928),(563,8855279414832968810608),(565,1080983763846643793),(570,119861130461395),(571,86446239720617418101612558),(572,93469629595694),(573,1085494515534741673),(574,13356005721448725102683),(575,16912449600),(576,76171182140358783877128334),(578,34155991687204313848086545),(579,21763284487978060213207046),(581,1012669107979486760398422941730),(582,133605831155925),(583,1032515441575152628214060523546),(587,1558361475654434842),(590,14497276099),(592,21377037465183880268257010912296367534742149013528),(597,7564079388915934544008),(599,12765556771658043711519),(606,8412728726838417309849),(607,87420772114478),(609,747675611052908593),(612,21377037465183049216741535588599750860075874918424),(614,9298239982621621100591),(617,9298167939323516395550),(619,1032515441575152628765896966170),(620,66196436693305051794628622),(623,8670960626972128403595),(630,842269899086766219),(636,131956428898385),(642,66196547657538609962229900),(646,864791194617643041),(647,9298167922280885215325),(648,623992510225402346361575964719),(650,8043645194136902647841),(651,129204093018158),(652,4746616216785569713830565897568303),(653,554655170651359818974784380945),(654,309512515282083774287235506198),(655,97318390079534),(656,114859796236097176205754416),(657,1504264402646474766),(658,126456119214177),(659,1589829498441433102),(660,1139531116342124698),(661,100065222057999),(662,133603213631642),(668,1080943082922696719),(673,1094484123408851079),(674,2900067),(676,68613440138143526198296711),(677,1080990919329964167),(678,1080990919330046118),(679,2535566137458255851763176300560398),(680,38884543823237938542435237913033195665),(681,8966171582546599887015),(682,34156102444244243623182365),(683,981886985562218523),(689,792352958149339777467081490464),(695,65892213201735360400810000),(697,1094477526070452363),(698,4612167953619255377949),(699,118210990121095),(701,436899743470403601),(702,1094498419207757977),(703,131957033582792),(704,8412584594056007590023),(705,128108541436072),(706,131957033337000),(708,1080990366688133217),(710,87421711687819),(715,11584825526706189361181),(716,581900130225930512271197724686),(717,70730536107031019956461706),(718,1932094823784398922),(719,8855301933380123099169),(722,120407194837145),(723,1139535512979595432),(724,1040455771018895529),(725,14508844018487257410519054),(726,8966176092743229816966),(727,986391134678147211),(728,34156139261156903793131568),(729,1008889889078911009),(733,6752323570481717518472),(734,8264843959346414444571),(735,73450914551754739026198683),(736,1139544311555875029),(738,19647258394225192691089440),(739,1135039063399415980),(740,18136064199188913963900942),(741,1135039063399170220),(743,9335146978823103660189),(744,856711332602670283501880361034),(745,133605160050901),(746,1884353),(748,547234786147519752868272906376),(751,5111711971772808855189187672096916),(752,14430150809),(753,12987070839973862924320),(756,14832845015),(760,16443400371),(765,66498484090637877469454481),(767,96218878451851),(768,623992510003897286893674815520),(769,1058442130840871051),(771,66196436950019579624816654),(772,131957033410728),(773,9334926302440825528454),(774,1040455770481967273),(781,12765628834200420835359),(782,124523528821360612035919904),(783,104580717454782197068726298),(787,981886983952621711),(789,1135035763588563019),(790,15385066492667177164831),(792,554663635604325655665584472097),(793,37781108803955435071840270),(794,4868357728522675850199276651282458),(795,4868253721609369236536256702439450),(804,14351864145614343323654),(805,37783101309053563100954672),(806,14499438098204019736582),(807,1053967119656738954),(808,14315123789751604543522),(809,14942159955973048975366),(810,15089733908562725388294),(811,15089887040847405711394),(812,1080990919330029703),(813,36225235789696791200907273476845600799),(814,3547451),(815,37782916774058281973399612),(816,8855301933380122583070),(817,37783101309038718284464145),(818,539769061058762446553242501160),(819,594278924532448435928868044814),(820,1765424249612419078),(822,8966176068551893704873),(823,1040433231030558895),(824,1094500068475199642),(825,1094503917571203273),(826,5111746641950376894593562957013039),(827,14056927950302561665072),(828,3383583),(830,1080950779504091151),(832,117659825176744),(833,3547423),(834,981871590654828571),(835,13024266107226715193376),(836,12766097227253968789533),(837,3187043),(838,7933045760948537917454),(839,8412728729037172129949),(840,3186983),(841,4543799525417410410631884586696721),(842,1135009371148263485),(843,3350823),(844,87421711687815),(846,95665095450673),(847,8264843959344669401113),(848,1080969473349263407),(849,100617059360865),(850,3481903),(852,3547439),(853,842273746303631424),(854,8966176071297988091968),(856,1094480824873951386),(857,7084261368920888057889),(858,7932924206095166333062),(861,534855084408654759800486330503),(862,9262121027),(865,73450914551760238665105602),(868,3547457),(869,765690009562390577),(870,10551947470166701637663),(871,1044962121573015718),(872,127006882013353),(873,14942313105852063088706),(874,15052993570294320398402),(875,86870680715294),(876,2698716878480532825869341840718907002991370397),(877,69823841746828046554751146),(878,123705662341150),(881,3481935),(882,3514703),(886,15436169350),(891,3514715),(896,9335079443522807062738),(899,131950657454192),(903,4169401053807041175584),(907,436899745752383513),(908,2974017),(909,32644945142686766466457614),(914,32340979549718945017839630),(915,851283146125410461),(916,15705358563),(919,8634085111984552419361),(920,32342381650910976496189482),(921,195),(923,129361814499863264477052954),(924,1094495120403849351),(925,69822439794277894671622301),(927,8264979067335235330075),(928,436897544447148049),(929,127008023134343),(931,240188176272882659873069162527),(932,123159664853081),(934,34155733468806181718056982),(940,14429134931),(941,69823509818040105039192202),(942,11585361481450796834863),(947,2842959),(951,12685074613),(961,83572145831960),(971,76171292807286590339997865),(980,4612122915974116999197),(998,711652310518538270),(1014,127008090284233),(1015,37783211944482009621430304),(1017,12214943878),(1020,105562378387520),(1021,4612122918173140279328),(1024,14315123807345938333762),(1027,123154564431968),(1029,1026919683100868776),(1030,87421510311982),(1037,8633918497494601515146),(1038,1135006073687965820),(1043,127008761258150),(1046,1094478076094898315),(1049,1094477526137757862),(1050,138554908508349),(1051,73450951463264434129682626),(1101,34156139261156903793066016),(1112,66497856824778177679360139),(1113,842268248410013742),(1115,968375087236645023),(1152,1094495120471548102),(1153,8264925050529462878257),(1154,864786795631353905),(1155,1504264404458881094),(1156,1026942225639678146),(1157,2629919),(1158,4612122917623384465440),(1159,105565532897453),(1160,27808651491859996669722653),(1161,10551947470165694996502),(1163,1292568830941724704),(1165,100617260425262),(1166,8412692696941886718105),(1167,3383599),(1168,29319698112917294823981078),(1169,8966203116538674888838),(1170,3383611),(1171,1720409),(1172,1085468127255675049),(1173,12282380345),(1175,1026940026280878283),(1177,1058448728514674830),(1178,1139544311555596466),(1179,133603213639863),(1180,8117553796211801309340),(1181,11806425149669892284448),(1182,8855419025868775497821),(1183,2482463),(1187,10551947470165694996494),(1188,131952738099312),(1189,1040440377856114857),(1190,11142315338119512449038),(1191,1008911880251637793),(1192,1044962120431952007),(1193,106664641511558),(1194,123706803478673),(1196,1058469622188753101),(1197,133605831139541),(1198,11806479192865622130736),(1199,1008925627301560472),(1201,1657386792527454249),(1202,109962371203209),(1203,14430118089),(1208,102266998014131),(1209,19647258443765338347929626),(1210,8670811983992216232071),(1211,1008911880251736097),(1212,1044962122311065775),(1213,16980426848),(1216,1139513522008596634),(1217,127008090284167),(1219,118211594338439),(1220,3514721),(1222,123705729720462),(1226,986394433816969373),(1228,707150362641645626),(1229,3383643),(1230,8080642278820653785222),(1231,1035951072483721249),(1232,3416379),(1235,138547727220860),(1236,34154552733070276633559054),(1237,878304192523108507),(1238,14765744323),(1239,94909679945346522674585626),(1240,100066161713167),(1241,127005875388591),(1242,9335079443522806939842),(1244,123709622239385),(1247,16309330098),(1251,1035947771532107803),(1252,106664909947014),(1255,96217939001483),(1256,102816082550923),(1257,1761475),(1259,1094504467595583658),(1260,19647258394225192422604814),(1262,3383631),(1264,8855477611151603654824),(1265,3416411),(1266,1094503917571162290),(1267,2951812335760220307470),(1268,1085494517078286505),(1269,1058448728716075162),(1270,1044962120432017583),(1271,1040432130981970062),(1273,1035913680564756539),(1276,29319845686869884500394006),(1277,19647110820264355939139598),(1279,118209782038662),(1280,116560246309013),(1284,1035930179481075739),(1285,1026919682631098536),(1286,3481969),(1287,1058449279075721355),(1288,1135030266030686301),(1289,1053963273782313099),(1290,7969952822572371615880),(1291,3383659),(1292,127005942538286),(1294,19647110820272602746191886),(1295,131955691233424),(1296,6494024117452704669832),(1297,34156139382775536758947882),(1298,87421711761561),(1300,65289669010057027776749704),(1301,122105197422654854925770786),(1303,564566551012904980684949651611),(1307,2170465435547780508135207559380998),(1308,11142315338119445266446),(1309,19647258394225192691040270),(1310,8633913992245169733770),(1311,14698438810),(1312,8892357563211104788625),(1313,129207784136843),(1314,1008893188419747873),(1315,129207784038539),(1316,1139543212648317098),(1317,12987070831177367224352),(1318,3481963),(1319,32644945066126123295170586),(1320,103915594293390),(1323,3416427),(1324,1080959577744744497),(1325,1085496714557874315),(1326,14020088508102268911676),(1328,13577366650333239574576),(1329,68917073748282960992985282),(1330,7084252354570109820987),(1331,1080990919330308294),(1332,118211594215559),(1334,1026942225505468625),(1336,8412728726839155589314),(1337,12282282035),(1338,819742553893200006),(1339,105565532823704),(1342,8412728729038447247554),(1343,1876178),(1347,133603213631654),(1348,1094477526070542490),(1350,1013397337668722827),(1351,119311374540934),(1353,133605361385687),(1354,8412683683694915035271),(1355,133605831188693),(1356,14430126281),(1358,702645114417717281),(1359,3948044635120968810538),(1360,1292566082363932698),(1362,11806479192865420607517),(1363,13356005721448725102666),(1364,1094503367077224661),(1365,7121285486749087408273),(1366,133605831123122),(1367,134702725243050),(1368,29319698112917294823981070),(1369,2730433392477196206094),(1370,515043509127709532471063355532),(1371,12765709902292852490266),(1375,1139539913509396685),(1378,1099011914909311159),(1381,109413756493959),(1383,3579064711052293357600),(1384,2398346971401226027025),(1385,8966176068551893532811),(1386,8966176093294126874824),(1387,1085494518957400233),(1388,193520556646432),(1390,100616656593031),(1391,6789122479188067098759),(1393,32341164021669329054728209),(1394,10671570977),(1395,837770697841729702),(1396,1657386792527601681),(1397,87421510336545),(1399,1080969470195408960),(1400,1135040711928479954),(1401,1139544311555612853),(1403,76171292811814382176207058),(1406,114852565058373786924490781),(1407,1508759207657734176),(1408,864770297587687439),(1409,5313283863648569401369),(1412,1135040711928275127),(1419,986403780672577675),(1421,601708682971479263127449272524),(1422,869297544366366874),(1423,123617277192009961460531234),(1425,1058452027854921882),(1426,1288047087694594065),(1428,1504321037226606606),(1429,8412710713539151020189),(1430,12765709907790813421594),(1431,12765709907790410276893),(1432,1053937981860438159),(1433,9298140877039728304144),(1434,9298140884736309698590),(1436,9298240006267967611082),(1438,8855279415932480438384),(1439,8855477611151066710158),(1442,37783101309053012942479389),(1443,4169450593403546238990),(1444,7969948290934929301640),(1445,123709488251033),(1446,37783101309053563839332412),(1449,19647258430245742634549270),(1450,8560329705972183711912),(1451,76171292834334579537576138),(1452,873795096478564507),(1453,11843791580102031720474),(1454,792357796324418850233786949664),(1455,87971601719431),(1456,123705729687694),(1458,13577366650333239771216),(1462,34155991687204313848217632),(1464,544757697290793403921059741836),(1465,14430126151),(1466,118211594018951),(1468,12323397936965664063568),(1473,11806479192865622130720),(1474,102816485294234),(1475,2744641),(1476,11806479192865622065184),(1478,127005875314841),(1479,7969817691493806317713),(1484,1094478076094898330),(1486,53199119357155448965939336),(1488,32342123342433154566053902),(1489,8670987639222433071242),(1490,8265123235304366096417),(1491,123314123386407213708361757),(1494,123616834470152191827386402),(1496,3689605547961170067474),(1497,1026942225639629000),(1498,8966176086144348250251),(1499,123159866687693),(1500,1049461873044013268),(1501,133605830336563),(1502,4169450606599229603872),(1507,8264762915442097659929),(1510,131957033476273),(1511,12765561280206010277917),(1512,1860105407788875790),(1513,73451099037217024275710150),(1514,127556637868198),(1515,100067639132328),(1516,4612122903329397538845),(1518,6973711533054597242971),(1520,8634085138376321482785),(1522,111232981829703800906448928),(1524,123709488152729),(1525,1085463728873414798),(1526,1094503917571219669),(1527,119861331804371),(1528,1085463728604979342),(1531,1585388571379564576),(1532,1630361895557619754),(1533,1589821252104241226),(1534,29319845736440270149992480),(1536,8670987648018593210506),(1537,62871485144761566481203340),(1538,869298644146520221),(1540,118761685377159),(1541,1040428282691272873),(1542,106115288629401),(1544,711654512695975969),(1546,8412701705241055789210),(1547,9298023808193931870364),(1548,1080990919330029743),(1549,1094498968359354550),(1550,37782879876034095910985742),(1551,126458267320463),(1552,126458267320454),(1553,1094498968963571890),(1554,1094498968963571893),(1555,8966135553749580988598),(1556,127005942538415),(1558,873794544507895942),(1561,11806208973588706598929),(1563,1040450824424702118),(1565,12281389095),(1566,15638126793),(1568,76171182131347188388020378),(1569,127008760782983),(1571,12281339943),(1572,8855301948225745174700),(1574,129207784546474),(1575,86871082655759),(1581,8855274911783164182555),(1582,12987070831177165439005),(1583,1085496717980573866),(1587,864777994169081871),(1591,96218006151303),(1593,3394610781114079592462),(1595,711653962940539014),(1600,810742502202261534),(1601,37783101309053013345042446),(1602,864790096045736000),(1603,100617260753031),(1604,1135040711928258738),(1606,824255500577456262),(1609,7084391984856363483200),(1610,105565532872871),(1611,132503030833198),(1612,1094503917571063974),(1613,1094503917638443174),(1614,102816753819818),(1615,101716571013289),(1616,87421443252359),(1617,121510666354899),(1618,1053962723422060682),(1619,6862977020473640075402),(1620,1139539913509134509),(1623,878307482668359705),(1624,1585329197751664672),(1626,1008925627704213656),(1629,101717107974310),(1631,37782879758955350080094225),(1633,1504261105521393734),(1634,1504261105521393678),(1635,96217938911248),(1637,96217939001479),(1641,3579082722150455705617),(1643,1139513522210095274),(1648,8412728724089973784721),(1649,8892141388779454971934),(1651,76472675437228434505547921),(1652,990912328102027403),(1653,1058466873409249419),(1654,129758144512139),(1655,1053944579802652841),(1656,8892141388778314014750),(1659,990912328639144093),(1660,131957033476264),(1661,131957033476281),(1663,981871590655615111),(1665,8523233530552564129959),(1667,1135040711928242354),(1668,72544072590563283458965672),(1670,96768768655499),(1671,1135040711928217778),(1675,129208119705630),(1676,15771877406),(1677,842273746303697030),(1680,131953609941073),(1681,129758144315435),(1682,869294795721678993),(1683,1288055334098952214),(1684,1062978719844090060),(1685,9298167906338033598497),(1686,837756402579759239),(1688,981886983818403975),(1690,53198971783200660266270860),(1695,119860794843274),(1698,1026919682631073959),(1699,13356005721448725102634),(1700,7084252339176946802713),(1702,1080990919329906854),(1704,788217906391654539),(1706,8707921672960638042284),(1708,8634098664021563957402),(1711,129206173646957),(1713,68915893012529460567990440),(1714,9298253512116429856951),(1716,279806791223248859705035194399),(1718,68917073748281861346967709),(1719,124806650757288),(1720,8412557571359201657000),(1722,65893947393870761792094364),(1724,1099011914909573335),(1725,37783101309056312685330464),(1726,1012654900665982928595003260938),(1727,990912328102273181),(1728,1058466323049701515),(1730,981886983952621703),(1731,1094478076094898346),(1733,1026942225505468620),(1735,101167351849095),(1744,1040437628540108969),(1745,127004197077022),(1746,8375664084311025746090),(1747,6789217058629136621704),(1748,1094495120404078731),(1754,11142315338119512449041),(1760,1053944579600277547),(1764,12323478983612450865166),(1765,225322920576877649162462814222),(1767,2951812344557387202574),(1768,1094502817254269129),(1770,1504242962169978911),(1771,1139544311555645621),(1772,8966176069101918019757),(1773,1008893184392421391),(1774,11806425149670160719904),(1776,1135036313881682090),(1782,4868293345967603203088656224075916),(1784,16913424579),(1786,1099011913835569335),(1787,9335147005211651268781),(1789,4612122917623384473632),(1790,166029410197518),(1795,133602945179801),(1797,8264983604474263158880),(1800,65289853400915678606860424),(1803,123315045737123898500644930),(1805,9298212975316300472413),(1809,972878136168677529),(1813,1026919682966642856),(1815,10551803340134145040398),(1817,34155733468821026131673119),(1822,8855491099955487432747),(1825,837756396002205711),(1828,9298212957725321977899),(1834,237499880914958),(1835,8855301930079440609313),(1837,711652310518341665),(1841,1080950778497736734),(1853,32342160285446053338234894),(1860,1035946125889568951)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2576238 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d14234810b0059 0x13bc1b08afd169a 0x42c0fd877c8217 0x1e3c53884b70942) (w 0x14f429d84b30f32 0x19043cf86450f16 0x88c3ce863d0f46 0x33dc23986d88217)) (q (w 0x128651e825c83f7 0x3cc5348739149e 0xfe42018c150f06 0x1e743cc81ab08e6) (w 0x1e241aa802d0f12 0x1e3c53884b703f6 0x19143c585350f32 0x1e8c320879f0b46))) (q (q (w 0x1e4c111879d0c7a 0x37d426441fb8216 0x18942fe87530f0e 0x285c395874515d2) (w 0x109457885410b16 0xb40d5847307f2 0x1e4c0fd807d06c2 0x1e8c3cf85a30216)) (q (w 0x190429a853d0f16 0x12dc322863d0a76 0x12cc3cc878f14e2 0x42e3cd82230f3a) (w 0x7ee3cd89830f05 0x1e6a111c10b13a2 0x42c0fd44c99306 0x15865af87828a6b)))) (q (q (q (w 0x14d42c5c11b02cd 0x18c3738b788b9b 0xa8403784490f0e 0x184e0b7811b0f16) (w 0x17343098d1b0f0d 0x1c08d8a8d0ea6 0x42c11187850a6a 0x99a111c6410f3e)) (q (w 0x1afc4cd8bcf09de 0x1e4c3be82ad1866 0x474087875308d2 0x1e1c0b682b7093e) (w 0x1e7c11187890f16 0x1b9a111c10b0c82 0x59c5bc816f00c6 0x1e1452c84490f0e))) (q (q (w 0x20404580530ea6 0x1e7c085822300de 0x42c0fd878b0c82 0x41c23789ae8103) (w 0xb3429f879319c2 0x297431284e30bfa 0x1e84320879f0b46 0xd543cc878f02de)) (q (w 0x5fc3a9863d0f46 0x1e24040810b0efe 0x2eec19b41fb8f16 0x1e4c2d081070c4a) (w 0x1e742a3818b19da 0x18f43d1835503f6 0x1e6c4c187830f12 0x2040b8878b0efe))))) (q (q (q (q (w 0xe1a0c5c7a10216 0x1e142d082a1070a 0x1e7c2a38c1919da 0x7ee3c3879b0f16) (w 0x183c29f843d16c9 0x168c52e862509c6 0x283435f81fb0f3a 0x1e7c0c586b7124a)) (q (w 0x18f43d183550c82 0x1e6c4c187830f12 0x1e84085816f0f16 0x9741008d0c8317) (w 0x168c33b82950542 0x1d3c36481fb0f3a 0x1e1c4c187830316 0x1e84320879f0f36))) (q (q (w 0x42c31e87a306aa 0x1e720c5c78b0f12 0x175c4f085a30a8e 0x34345068295043e) (w 0x8dc10087830d8a 0x1e7c3c583550f0e 0x260c13381fb8ae2 0x1e243d0818b0c82)) (q (w 0x6ac3c9421f8216 0x1e74553847d07f2 0x1afc64d8541142e 0x1e1c11b820112f2) (w 0x87c31e87a306aa 0x1e840c587890f16 0xa2210fc6410f3e 0x7ec3c389ed079e)))) (q (q (q (w 0x19044c1878f0f32 0x42c3c487a10316 0xd643d141fb843e 0x7ee3d0821f03f6) (w 0x19e43668a930f25 0x18f43d18b890d7e 0x1e2c0fd87850542 0x62c3c480810efe)) (q (w 0x42c320879f0f42 0x42c549418b8f36 0x130a0fdc7a1002e 0x9743c18c0903fe) (w 0x97427687870542 0x306210fc2950542 0x1e6c50b825d0212 0x2d1c395807f0f0e))) (q (q (w 0x1e4c1fd821f14c2 0x1e3c3cc84530aa2 0x62c040877f0f16 0x168c2c3810b03f6) (w 0x18f43d186410f3e 0x13b464387828213 0xb412e82d9043f 0x226c3c382950542)) (q (w 0x5bc0da877d06c2 0x1e2c2d181090a7e 0x1e8c320879f0316 0x42608581fb0c7a) (w 0x1064155808703a1 0xa54150825d060e 0x260c12683ac8447 0x1684016879b13ae)))))) (q (q (q (q (q (w 0xd843c382231136 0x1e2c0b781b50efa 0x1e8c320879f0316 0x4243ce810b0c7a) (w 0x8de2e9802c8213 0x1e64084853f19c2 0x4260fd810b0f1e 0x2a4c4f286890f25)) (q (w 0xb43cd899b05b2 0x1e7c111838b0d7e 0x1482111c7a306c2 0x972133c38b0cee) (w 0x99c14a82a1043e 0x1e742d1802d05b2 0x1df41b087870446 0x10f429f816f036a))) (q (q (w 0x2043bf878b0212 0x1e8c320879f0316 0x42608581fb0c7a 0x260c2a38ced0f05) (w 0x168c016879b0f3a 0x7f20fdc2670b42 0x1e1c3c787a10992 0xab40bf81fb069a)) (q (w 0x1e8c08487530f3e 0x2043bf818b0c7a 0x206320810b0f16 0x202084c0751651) (w 0x3264016418b8c8a 0x5bc2c6856083f7 0x1e541c0841b1cb6 0x1a4601421f8b66)))) (q (q (q (w 0xa26611802c8447 0x2ac2155c6c31525 0x240c34942cd894e 0x13e4469876d11aa) (w 0x374453e430784ba 0x20dc0164017802e 0x8d41fe859086b3 0x20fc1f481ce846b)) (q (w 0x12e422c853e870f 0x5bc3ec87cf04c2 0x9840ba807c84c3 0x9861c3897702e2) (w 0x2dc21c3c21f0f15 0x1d4a1d6c27104de 0x1dfa1f4c75702f6 0xfa61f4819102fe))) (q (q (w 0xff60838355066d 0xb220dc3550671 0x11cc016445993ae 0xb5616a802c88e7) (w 0xb216bc2d70059 0x17d401644c98bee 0x13be2fc802c89db 0xb2290c5470059)) (q (w 0x17cc01645358bde 0x15862f6802c8a8f 0xb22c8c6050059 0x11c4016446f88de) (w 0xb6616c802c88e3 0xb22d9c95b0059 0x2b4c01645cd95e2 0x17b6543802c8ba7))))) (q (q (q (q (w 0xb22f7caf70059 0x2a5c01645c18b82 0x17d6556802c8be7 0xb2208c4110059) (w 0x24dc01645f79202 0x18165e9802c8bf3 0xb2246c48d0059 0x309c016460f97da)) (q (w 0x188e612802c8c27 0xb2312cb570059 0x359401646299912 0x1a26687802c8cef) (w 0xb2349cad50059 0x35e401646b79526 0x1b66562802c8d8b 0xb236fcd870059))) (q (q (w 0x1e5c01646e99066 0x1bbe49a802c8dd7 0xb2378cdf10059 0x36a401646f39836) (w 0x1bfe6ec802c8df7 0xb21f5c3eb0059 0x375c01646718ce2 0x1c2e579802c8e0b)) (q (w 0xb226bc4d70059 0x341c0164095812a 0x1c4e703802c8e1b 0xb2153c2a70059) (w 0xc7c01643b7876e 0x1c56491802c863f 0xb238ecb090059 0xeec016437386e6)))) (q (q (q (w 0xa6614c802c8777 0xb22b9c5730059 0x2aa4016422b8456 0x6ae0d5802c8e47) (w 0xb2396c82d0059 0x4fc01641fd83fa 0x1cf66fb802c827f 0xb2098c1310059)) (q (w 0x2a2401647459636 0x12e025802c8e97 0xb23a7cc9b0059 0x123c01647519732) (w 0x14b6296802c891f 0xb22a9c5530059 0x26fc016422f845e 0x150e2a1802c8ea7))) (q (q (w 0xb213ac2750059 0x9ac016425184a2 0x19b6336802c84d7 0xb2169c2d30059) (w 0x173c016415f82be 0x19ce339802c8b9f 0xb2358c6b10059 0x1b0c016436386c6)) (q (w 0x16fe2df802c8d87 0xb2356c6ad0059 0x2ed4016457d8afa 0xb7616e802c8ee3) (w 0xb2216c42d0059 0x16b401647398e72 0xaae155802c8b5b 0xb200bc0170059))))))) (q (q (q (q (q (q (w 0x18bc264402d84c2 0x11a430f42618b4e 0xbb617680928eef 0x1fca3bcc4731949) (w 0xbb64e882ed13fe 0xace15c82b30019 0x22c23bec10f139d 0x15d43d8478180b2)) (q (w 0x11a430d45759102 0x1e2609581508f0b 0x2b3a10fc195043d 0xef44af4791888a) (w 0x1e5606e80a88f27 0x117a3cbc17d0271 0xf2435b84b30c76 0xfae0d583eb083e))) (q (q (w 0x4e222fc63f107d 0x117a3ccc8490302 0x29d222fc63d037e 0x24c22f479b9942) (w 0x21240bb87ce88bf 0x1e763d686450126 0x124e1e1849307e5 0x1e7441f81750271)) (q (w 0x176429f41758f5a 0x247442245d9897a 0x210c42680f181e2 0x6fc41f479d82de) (w 0x31409a8d2502ca 0x2bc03485d90f3a 0x5bc421884d0152 0x58c0df416582ea)))) (q (q (q (w 0x4d41ce87f3107e 0x5d4030816f0286 0x210c42680f10287 0x28e051842b02de) (w 0x28c25e8e1119c1 0x5bc421884d0856 0x14ec70840a382ea 0x5bc07340f199c2)) (q (w 0x6fc3cd8aea8f3b 0x1e740628d25107e 0x59405180a701e2 0x5d40b78843109a) (w 0x11a40c988508147 0x6ac2528605108e 0xfb41058bb90afe 0x94013822701de))) (q (q (w 0x1bc22f8857109a 0x5d46028849087a 0x5bc0df883f073a 0x214404a884e82cb) (w 0x211c27481070862 0x1fcc02a805709ba 0x51c09b883d02ca 0x20fc1ce8aab069a)) (q (w 0x214c17487cf037e 0x117c42b80c708b6 0x3c442480a3013a 0x2134421816f02ea) (w 0x50a04ec16f01ce 0x213405880690bb2 0x2740ba816f1086 0x26e40df409d8f3a))))) (q (q (q (q (w 0x5d40628d25107e 0x1e7417480ef013a 0x55204ec16f0146 0xcac6928c0500e6) (w 0x5bc421884d0652 0x3122039c0df02ea 0xba405380a908b6 0x20fc48781bf0112)) (q (w 0x12d448e806900e6 0x5bc421884d0972 0x1ce422809d02ea 0x3a409a81630fe5) (w 0x5d4030807302de 0x28e670853e8113 0x6fc07480c7028a 0x19c606883f0112))) (q (q (w 0x5d40b78843109a 0xdea044c073013a 0x5ac0df413584de 0x210c42680a919c2) (w 0x5bc07480c70112 0x2c20a1c17500e6 0x6fc670832d0436 0x21341c0814305d2)) (q (w 0xbec044809d1086 0x1cc0b780e9018e 0x3024422414382ea 0x20fc69280a7028f) (w 0x5bc04482fb0286 0x259c0e7416380e6 0x154029827b0792 0x2c405381630fe6)))) (q (q (q (w 0xcac6068d25180a 0xbec0638143107e 0x274039808901d2 0x5d40b78843109a) (w 0x20fc17481be80e7 0x2760ba8089980a 0xf243f9805504f5 0x210c426814b018e)) (q (w 0x5d4044817502de 0x31404e83908113 0x2260ba808917ae 0x22404ec0530fe5) (w 0x26401b802f0072 0x4ea044c073012e 0x224347853f013a 0x213404d8099012e))) (q (q (w 0xe40ba816f1086 0xcb2044c073005e 0x14ec075409785f2 0x2fba04cc16f015a) (w 0xbcc27787f3022e 0x14fc5eb84b90602 0x25c04c80a504de 0x22401b802f026e)) (q (w 0x1cc01c868f02de 0x21340ba88430c8a 0x31c06e80a28133 0x14fa04ec0390d1e) (w 0x1a3c03480a1097a 0x2640a640a18072 0x1a3c04e80a102aa 0x5d40b78843109a)))))) (q (q (q (q (q (w 0x5a204cc0730072 0x20fc0df809d94ea 0xbc0ba816f180a 0x2640448073006e) (w 0x5d40b7809c8143 0x2760448073005e 0x17cc27783db12e1 0x2b421383c90922)) (q (w 0x210c4268c0d0582 0x1302052c17502de 0x1024052803d0926 0x5d40a58843109a) (w 0xdc01785e902de 0x6fc41f80a10112 0x5d45958099013a 0x210c0398039109a))) (q (q (w 0x19c60683f2807b 0x210c426803d00d2 0x6fc41f817502de 0xe7201ec099013a) (w 0x5bc06280db1a4a 0x30341ce408982ea 0xf40aa8067013e 0x2740df883f0112)) (q (w 0x5bc03980990142 0x19143cc403d82ea 0x1432039c03d0ebe 0xf601e80730126) (w 0x1f3c0bd8645107d 0x1ce01e87870126 0x2122044c2cf09dd 0xf43c380730f2e)))) (q (q (q (w 0x20fc1928b82807b 0x1dc5d04073807a 0x37245c380908133 0x214c3028449055a) (w 0x211204ec03d109a 0x286280809f875e 0x17a2052c9dd0211 0x75411c40db8a02)) (q (w 0xff419c847d05a2 0x1cc35f8925142e 0x19ac2a280d101a6 0x14388869b0d5e) (w 0xd5442087f10ca6 0x28a002c107107e 0x3343c389b90bc2 0x214c04f8845000a))) (q (q (w 0x1e403d81b50c82 0x1b344a389130a56 0xf4421884d098a 0x1641e80930f9e) (w 0x129429d822314e1 0x1bc35b857d036a 0x3cc592815d0ebe 0x21340e7847309b6)) (q (w 0x24c3e7803d1086 0x1600288470a02 0x3c4114809b0d95 0xab4152875f0706) (w 0x12e4320853f10a6 0xc6c0d881cf01b6 0x2e0c5c480730626 0x19ec33c89a10d7e))))) (q (q (q (q (w 0x2134425883f000a 0x191441e803d1086 0x99467b400581c2 0x211c1e5809c80e7) (w 0x1cc4278523096e 0x1afc06d89dd014a 0x1401e8091108a 0x1d4322883f055a)) (q (w 0x214c22480930f9e 0x1adc69f40738c82 0x2144507884f0822 0x2ba4530834d0b42) (w 0x14fc35f872b0716 0x1f3c01e84b9014a 0x18f442b80050126 0x1124322883f055a))) (q (q (w 0x1cc0d8864110a6 0x1062039c0a1108a 0x6c0f840758a42 0x19444fd8a1d0d22) (w 0x258c1ae835f0c2e 0x11c39a82670bae 0xf4150884b1082 0xf5430240918fe2)) (q (w 0x148467686730fe6 0x21342d085a310a2 0x26c4048409b90a6 0x191441f80930f9e) (w 0x213c422809b10a6 0x246320863d10ae 0xc8c59f873b07a5 0x27632080051086)))) (q (q (q (w 0x1c9c13381f70985 0x20fc42b803d069a 0x18f432088530c8a 0x8a4511409f800a) (w 0x254414a82930ae2 0xf4c0e4820307aa 0x210c04e8541013e 0x26c039875f10a6)) (q (w 0x1d44288857108a 0x16002863d0c82 0x1404180870fe5 0x1cc3af8091103e) (w 0xec431c4005909e 0x2460db887880e7 0x224a04dc5bd117d 0x276005800f0d66))) (q (q (w 0x27e16180670161 0x1a7a050c3e5186d 0x352443d40a3832a 0x20fa051c3870146) (w 0x1aac41f40a5845e 0xc0c06540a5814a 0x290405540cb892a 0x111422388530ebe)) (q (w 0x18f42e640d1909a 0x36e246847301a7 0x1732070c4730949 0x11cc38085f308e6) (w 0x34456740f1909a 0x24bc1e48849084a 0x8c253848d01b6 0x1fcc39c86b707a2)))))))) (q (q (q (q (q (q (q (w 0x3841fc81210796 0x184c07881ab09b6 0x210c01e82890c46 0x261a068c473109a) (w 0x136c02d87f308e6 0x22206dc4730356 0xd6c3f783370bfa 0x22642b803d107a)) (q (w 0x14ac40f89750e51 0xf2c12a89b107aa 0x29a425287cf007a 0x224090811f03a2) (w 0x2ecc3d6827501e6 0x3442398b2b136a 0x32c4384865d09c6 0x213406d8a631092))) (q (q (w 0x38601e84a71086 0x214c07083bd1b15 0x38642680db08e6 0x142428380890f59) (w 0x197423980f31b16 0x298c424852f0e12 0x129c01e8843109a 0x213433880db09c6)) (q (w 0x213426a86708113 0x2fc440f40f181b6 0x1ce4534875f1362 0x3cc0e8857b02ba) (w 0x1f3c0788275162e 0x11cc07080890126 0x14bc384868301a2 0x210c4268a631092)))) (q (q (q (w 0x36c27184a7007a 0x65c3fc40898d6e 0x221a068c011100e 0x1b6206dc69514ca) (w 0x23aa070c5590abe 0xd341aa835300e6 0x1ce2ae855f0782 0x23842d1838503a5)) (q (w 0x97431e8d55103a 0x15742ad855912f2 0x219c03988951012 0x79c0f481e3190a) (w 0x1a7432088e501c2 0x190447288dd13c2 0x7a40f18c850ab2 0x2132039c84d03ce))) (q (q (w 0x3c62af85590db2 0x13a41fd859d0d71 0xb3c23488c3066a 0x1a043a98a7f0d8a) (w 0x9746aa88e10462 0x1cc467855d0abe 0x3214078886706aa 0x7a40f381e3103a)) (q (w 0xb6c3a940f18ab2 0x25e4426410983d2 0x156c2ac88dd01e2 0xe5446140f18c76) (w 0x1a9c34086e50d8a 0x159c0f683cb0502 0x156c2af85590ad2 0x78c6428073119e))))) (q (q (q (q (w 0x3c447281e703d2 0x3554470823111ba 0x974433855d0ab2 0x25e446e407383ce) (w 0x156c2ac810900e6 0x2132039c84d01c2 0x26b2039c0730086 0x201a070c9ab0a02)) (q (w 0x2fec29840f18d66 0x14402d814c8213 0x4ce0d68132826f 0x36e06d869510b1) (w 0x4de0b7813712ed 0x4ee31e864103b5 0x215a0a1c4d11945 0x2124423883d025e))) (q (q (w 0x17a2097c7cf007a 0x1cc1e441638a12 0x5d6039891c82cb 0x26d20c9c07314d9) (w 0x1cc54a419580e6 0x6de0398a708363 0x17ba0dfc07308a1 0x1cc00641d580e6)) (q (w 0x260398008801b 0x2caa0f1c0731211 0x1cc30241e780e6 0x82e039880a83d3) (w 0x35c2111c07319c1 0x1cc6b1422780e6 0x9960398d8a8473 0x28ba13dc0730ce1)))) (q (q (q (w 0x1cc50542c380e6 0xa9e03982a685a3 0x290209fc073027d 0x1cc3a242e980e6) (w 0xc6e0398d6c85e7 0x116a194c0730d1d 0x1cc0f5433580e6 0x96e039825a83d7)) (q (w 0x15421adc0731c55 0x1cc172435d80e6 0xd7e0398d4485cb 0x53a1c1c0730b01) (w 0x1cc361414f80e6 0x5e0398016870b 0xeea155c0730555 0x1cc159439180e6))) (q (q (w 0xe5603983ea8567 0x73a039c07314c5 0x2c7c1c4439d88e6 0xe941d184ae875f) (w 0x14841da82aa8763 0xe941d1827e8557 0xed61148c4c84ff 0x241c222818f15fd)) (q (w 0x13fc28588910f66 0xeee1d183a109c6 0x32a4306835f1a99 0x148403a82490e0a) (w 0xf0650986bc80eb 0xe7c0db807312b2 0x11cc3a186b708e6 0x101c52184dc8793)))))) (q (q (q (q (q (w 0xfae1a9897287cb 0xf2644c83c91111 0x2a9c45483bb0781 0x295c0218873113a) (w 0x241c44c87430dc2 0xe841d183c91122 0x11cc42083a71142 0x101c04a43bb9112)) (q (w 0x1d0c1dd86bd0df6 0xeee44484731132 0x2acc03f8beb1049 0x3cc029857b0eca) (w 0x60c1dd83a30742 0x210402188730faa 0x1bec13d83c91122 0x33ac26f89388783))) (q (q (w 0xedc1e084e31426 0xaac44c43c188e6 0x2aa1f6c3bb073e 0x107c212876505d2) (w 0xa2431187410046 0x1ca425384a5081a 0x224439c87430d6e 0xeec3ea83c10792)) (q (w 0x11cc26d80f30356 0xba61e086bd07da 0x17b413285090245 0x210435e8a6904f6) (w 0x48e17483c108e6 0x1ea4132c63b1151 0x129c56587b30626 0x1adc252899d0226)))) (q (q (q (w 0x21cc239812304f6 0xf2444888410086 0x422091c8890776 0x992084c3a50746) (w 0x1d940cb810909d2 0xe7c0df83351122 0x2234420804310e6 0x2242084c43d0246)) (q (w 0xaec14841bf8c82 0xd340c18dfa84cb 0x190439687d51122 0x260c45486bd0262) (w 0x223402188730c76 0x4c644488410246 0x1af40ea898308e9 0x317c69482450786))) (q (q (w 0x48c16a820b0b6e 0xaee420852115ae 0x197c174c4e9037d 0x30a40f28d550b42) (w 0xd5415d86290d12 0x21cc1d283a31152 0x48c44688410086 0x18ec290813110b6)) (q (w 0x27bc66387d48577 0x8a44128183032e 0x13a4398844d0632 0x22341d283a70746) (w 0x10c43983550246 0x18ec45481bf1082 0x4c442d82bb113a 0x65e16a870c8263))))) (q (q (q (q (w 0x1d6c35e820503f5 0xccc0ea81970d12 0x16d4626810906b2 0xe7c29083850c1e) (w 0x42609881231082 0xe9c1d182e90e61 0x48c44688a9074a 0x8a4098c109113a)) (q (w 0xaee6d28676832f 0x1afc4cd827f037d 0xad415d885b12ba 0x30a41468313052a) (w 0x210402188730402 0x6fe4548123111a 0x37540378d1b0fa9 0x1bd4371822b0876))) (q (q (w 0x216c3a580f3099e 0x6fc41281310462 0xe941d183a1032e 0x2274091888d1082) (w 0x42644c863b0212 0x2a9c44c85211139 0x3cc26786f5149a 0xe9c1d1852d0e1a)) (q (w 0xb6408488a1074a 0x48c44688a91082 0x169c396864e8263 0xb6418682150a42) (w 0xdbc39641978bda 0x65c38586bd06be 0xc3410a8131040a 0x226442085ed05b2)))) (q (q (q (w 0x22a4114841a8263 0x10c439863d13de 0x224437c865d020e 0x209408488a1120e) (w 0xec437a86e31baa 0x4c442d8123111a 0x226442083a30742 0xab43648c32832f)) (q (w 0x133c3d987650df2 0x5ac079819f0352 0x21cc1d283a302da 0x216c08488a10086) (w 0x2104091888d0262 0x5b20dfc1970faa 0x1b844f184cf01e6 0xe8c1d08891120e))) (q (q (w 0x2284091888d074a 0x6fc0cb87d50212 0x3cc0cf8166832f 0xe9426780fd0f66) (w 0x1b844f183b10faa 0xe840cb806f0876 0x216c091888d0746 0x12c43c841bf8262)) (q (w 0x2244512878d043e 0x3f43ea87b3037e 0x278c26783b101e6 0x65c037843b0dc2) (w 0x424450813110b6 0xe8c1d08123111a 0x21040218873074a 0x48e1a985968213))))))) (q (q (q (q (q (q (w 0x128c1df847503a9 0x14843208a6703d2 0x18f40ea41318c7a 0x31340b283cf08ea) (w 0x65e09883a90a42 0x172c0ef85850d25 0x102c00383d6837f 0x4c4626809508de)) (q (w 0x87e2908197077e 0x1164320849f037d 0x4c41d48c4d070a 0x87c2908197077e) (w 0xf540ee41978c7a 0x7543ad84750d12 0x18f409883a90a42 0x87e0cb841100ba))) (q (q (w 0x148410f83c31a51 0x9fe3208624843f 0x87c2ca863d0786 0xb545aa42ad832e) (w 0x19215ac52103c2 0x14843a782b51a06 0x15340f08ae6856b 0x148415a83e70b0a)) (q (w 0x1c340f08d088577 0xd5c12682bb0d12 0x75423a83d5039a 0xea429081650b6a) (w 0x87c2ca863d0262 0x9fa098c2ad032e 0x87c2ca863d077a 0x572098c131032e)))) (q (q (q (w 0x35f203cc079020a 0x992066c109019a 0x66c0b5410583ee 0x37520cbc06f1602) (w 0x87e1fd861b0ece 0x187c26380f300e1 0x65c21d86e113c6 0xfec262821f0fa6)) (q (w 0x1c62c382310aea 0x65e34c858d0ff1 0x155463980d50a31 0x220c43d84eb15de) (w 0x1ec41fd863b0c7a 0x15d444384c50122 0x20fc0e785870462 0xf7402484868123))) (q (q (w 0x95455880b7003a 0x111403f8e330e9a 0x9bc164401d8212 0x2f345ea4049956a) (w 0x7c013822f0162 0x37b408a81d9004a 0x1240f081df06f6 0x6d403483bd04fa)) (q (w 0x1261dc86410c7a 0x2dc40f083df1569 0x9f40da86410092 0x12603483c3077a) (w 0x35600481f90bd9 0xdb406a811506e5 0x35636f85cf06d2 0x14fa10fc91702b9))))) (q (q (q (q (w 0x88c29f42558a02 0x9fe042816c84cb 0x129449383cb0f21 0x66e0cd8208855b) (w 0x1f4a0adcaa102b5 0xfa43c5876302f2 0x1f5c657878e82f3 0x236432288868577)) (q (w 0x5f63f5817d02f6 0x274c0b283850fd9 0x211c1cd8bfc85d3 0x5ac4a743339092) (w 0x190c199816f0956 0x7a42da841107f2 0x11cc0f4863b0262 0x1294102802108d2))) (q (q (w 0x19cc253838503f6 0x274c4c183d51886 0x10140e640218a42 0xba462685b90822) (w 0x8429089d30b82 0xb6c0e582b483d3 0x1a240f082068397 0x3134211824b0396)) (q (w 0x1bcc23782e9077a 0x844e981db0a42 0xe1411b82e88397 0x105c0e5420793a6) (w 0x274c2da81db0846 0x72e01082070a42 0x18dc62785990895 0x18c405584f90d42)))) (q (q (q (w 0xdec15a85a9044a 0x291c0988689001a 0x345c021825d0a42 0xa1c49f84768157) (w 0xc0c318878100fe 0x353426481ed106a 0x345c05581e105aa 0x16d40e5804302da)) (q (w 0x291c027827504ba 0x91412684110852 0x73402c805d0496 0x8a41e1802113a6) (w 0x4c42908207189a 0x1bec0e6404f83d2 0x81c626804f13a6 0x1292027c5210042))) (q (q (w 0x260c1ea8a670a8e 0x241138cd68157 0x73661e86ce8397 0x31020f0c22b10a5) (w 0x93404a852100b6 0x7a6090870680b7 0x214a103c9b304b9 0x84405e42258086)) (q (w 0x1b2432e838b0712 0x916377832e817b 0x28da15ac63d11f9 0x42432a42db8212) (w 0xc0e08486d285d3 0x1b52199c1091001 0x42432443598212 0xe6e084864c86f7)))))) (q (q (q (q (q (w 0x74a0f7c10903dd 0x42470b41d38212 0x3fe08480fe873f 0x11a1d0c109174d) (w 0x4240a040478212 0xe8e08484408283 0x1d2a084c1090389 0x7a413d40d581aa)) (q (w 0x29a42f68852838b 0xcba0e2c1c508e6 0x1cb418689490ede 0x89442982d90622) (w 0x7a647781e10e0e 0x150c42943a58972 0x159422a8688874f 0x1c4c188872d1292))) (q (q (w 0xe94251885305b2 0xe9c477870703d2 0x1f9a0f4c3a50946 0x52472b818300be) (w 0x23ba0a4c8d51106 0x39ec3f341e183c2 0x2cf447a867d127a 0x13c12e80f308ce)) (q (w 0x214c477833f0a5a 0x23540e288c903c2 0x71611281e90292 0x3ea0c4c6430311) (w 0x17a465140fb82ae 0x65e021819683c3 0xeb20f4c24d05a5 0x11cc26d41e583ca)))) (q (q (q (w 0x14c5ba89a6844b 0x12aa126c47304f6 0x6ac4d382d3805e 0x34ac0c081e70ef6) (w 0x2a640ba84b911b2 0x22ac239824d0d6e 0x5f43d187eb02de 0x20741c18da6849b)) (q (w 0x1a405382c50582 0x60c3bd8887005e 0x5bc46c8d2b0302 0x88c3bd41818fd6) (w 0x784443853f02fe 0x60425c849f0c8a 0x22ac4d3857702ca 0x1e8c2f087eb02de))) (q (q (w 0x11fa0c0c24d02fa 0x302425c88d90306 0x5f43d18181134e 0x9943bd41818fd6) (w 0x221c0d0817f0652 0x5f43d184b90c8a 0xef43f5816f1156 0x151c3a1417d8786)) (q (w 0xc8c47941a18e52 0x93642b8c870342 0x936126802111e5 0x9962348473071d) (w 0xb0631581591565 0xb1620e80f3043d 0x22f422b85531199 0x14b410283db0f8e))))) (q (q (q (q (w 0x23cc29088f90bda 0x21c403f82d90cee 0x17e219fc8710bf2 0x190426682c50626) (w 0x221c16c833f11b2 0xb16438807f0086 0x9a4394822b03f9 0xc9c344881d0486)) (q (w 0x1e8c06a85f90642 0x55c455817b005a 0xcfe021888705b2 0xe3e33b852111e5) (w 0x17b4296811b0c9d 0xb1412e43a58cee 0xb1411d86da858b 0x1fac33b872905b2))) (q (q (w 0x26ca162c871074a 0x17b21d2c72905b2 0x94417c881d042a 0x21c433b82c5074a) (w 0xcc42fc8871071e 0x1e8c5b088d884a3 0x269c0c3818f045e 0x14b4088811b0f8e)) (q (w 0x221c128833f0fd6 0x27bc479418f8086 0x22e42b80590116 0x84610882591761) (w 0x22d2128c08717e1 0x1f212cc17917d2 0x11bc064853d0bbe 0x2fa425185e90c66)))) (q (q (q (w 0x21a43f1824d094a 0xb3c16a8259116a 0x361409883110c7a 0x1bc0ff8043045e) (w 0x9360468087004e 0x7fc39c81fb1169 0x7aa0fdc24d004e 0x32ec148830f0436)) (q (w 0xc3c0ff8007194e 0x7ee0ff81fb1266 0x93642c81830fa1 0x9663f58183110d) (w 0x2fa070c0e1147d 0x30a205fc9ad0a16 0x28ac50c42c58cde 0x21e408388588663))) (q (q (w 0x1ec1cd8668867f 0x1ee03c89471226 0x13ba1c7c02f05f5 0x2d52178c2fd05e2) (w 0x10c01e439b8a42 0x2d2450a849e874b 0xd625d8034874f 0x1a221d6c1750d6d)) (q (w 0x9e21d8c1d112a6 0xc3c06f80090be2 0xf456e85bb0622 0x434012801f02de) (w 0xee6392886884f3 0x1db459980f50ed5 0x62439783b9053e 0x9a42f58c5f087a))))))))) (q (q (q (q (q (q (q (q (w 0x5542c1834d04de 0x37c03585c31886 0xc4418780090a8e 0x1bc0b78add0b76) (w 0x4340d88025003e 0x2fa43238b7508d2 0x9e401e83a5004e 0x4340b185a500be)) (q (w 0x2fa425181b116ea 0x9741d2816701e6 0x9c042816f18de 0x29202fc16f02d6) (w 0x59c07281110346 0xe940b78b5f02d6 0x11245d0406b80be 0x1d8c44188791102))) (q (q (w 0x216350806f10b2 0x1c9431e83550ef5 0x2140c887610eea 0x62c320825d0d42) (w 0x5ac072806f011a 0x17c1d2816f16be 0x13c079806b80d6 0x59c1ea84a508e6)) (q (w 0x6143d8408582de 0x2d7a052ca9d0ec6 0x6443b940f582de 0x59c079806b0d5a) (w 0x3940c5808502d6 0x5bc1d2805f01ea 0x12cc39485cc80d7 0x1ac35b8473054e)))) (q (q (q (w 0x21407a80e50c7a 0x17e00583a500be 0xa9c0bc80490941 0x2c00384b9036e) (w 0x89453487390d6e 0x17c1d2802d19ee 0xb4c0ba406b88e6 0x6ac03581a7129e)) (q (w 0x17c00583a502de 0x69a035c7390d6e 0x1ac18d81e70976 0x2c1d2802d0d6e) (w 0xbfc1e2406b80be 0x9bc004408580d2 0x3d605881510436 0x59400483d11451))) (q (q (w 0x19e005806900ce 0x1aea0c2cc090151 0x15dc194418982de 0x5bc0c4894f0a7e) (w 0x62602f800b074a 0x14fc19480330309 0x5bc0c481a702f2 0x61602f800b074a)) (q (w 0xf44019801707ed 0x69c0bc853f0652 0x17c00583a502de 0xca40a28034802f) (w 0x19a019c00b0a7e 0xe3c07780e9018e 0x5c019894f005e 0x17c1d2816f030a))))) (q (q (q (q (w 0x6401783a6802f 0xe940b7801702e2 0x25c0aa401780be 0x2406285bb15be) (w 0xbc058809f058e 0x2c0ba806902de 0x5c25c894f12ee 0x363a00cc3a500be)) (q (w 0x1c117812b01ea 0x2a404380b107be 0x253c4bb806902de 0xd612688628067) (w 0x58c00c80330079 0x2c0ba802f00d6 0x12e41d2894f12ee 0xf1200cc05f002e))) (q (q (w 0xf7c02480338192 0x2a4058808704ba 0x5e4034831b0966 0x5c00581b70c82) (w 0x640b8816f034e 0x10ca024c05f074a 0x3614499840f0902 0x7941648009010a)) (q (w 0xc44b2801f156a 0xc6c03486410092 0x18f425984b7036e 0x640d3817102f2) (w 0xe940b7806b002e 0x5e02f800b000e 0xe940bc8be9129d 0x128a00cc02300be)))) (q (q (q (w 0xbc0d382230966 0x2c1d280230032 0x8da00cc01700be 0xe940bc82230966) (w 0x7e00b805f0016 0xa44149821b06b5 0xb2c69188ec8047 0x10e464186e70d52)) (q (w 0x8c12e8905189e 0x107c21486b70a2a 0x6041e5802902ca 0x18f45f485771812) (w 0xbec077843d000e 0x31c111859f1306 0x640b784b901d2 0x7c0058641002e))) (q (q (w 0x12e41d383a500be 0x7e00c816f003e 0x7c1d28983133d 0xe54095402980be) (w 0x37c0a6815506e2 0x78c4bb800702de 0xcd432381750856 0x5c005894f096a)) (q (w 0x7c02f81a70052 0x2b7401e4007874a 0x191c1bc8009034e 0x314005894f066a) (w 0x69c4bb816f01ce 0x1584533899e8063 0x126400380310c72 0x5d421481e30032)))))) (q (q (q (q (q (w 0x253c25a83350c8e 0x69c01480170016 0x1e1d2801f00be 0x1c25283d5133d) (w 0x1e1d2805f003e 0x25dc0038ce901e1 0x45c13a4017874a 0xe944bb800701e2)) (q (w 0x96446c4017802e 0x7e10d80ee8033 0x5940068039014e 0x3140638ce702ea) (w 0x4dc08b80570806 0x64078850b00c2 0x25dc0d3800702de 0x5c1d583a5129e))) (q (q (w 0x54406281348053 0x126a018c0610266 0x29c1f1803109a2 0x5d40b280390152) (w 0x18402b84030a0a 0x253c4bb81a702de 0x3c431083ab074a 0x3c2018c3a5000e)) (q (w 0x5c0148031022e 0x5e00383a512ee 0x117407081db06b9 0x12e431e853f08a6) (w 0x5fc0bd80110102 0xe940b787f90dae 0x118a014c501000e 0x11b420f822312ce)))) (q (q (q (w 0x12e429f8a1309ba 0x5bc0078641022e 0x5c014850119d6 0x11842448a128063) (w 0xc40bc8061029a 0x1404014811719d6 0x5e00b83a502de 0x5e00b83a50059)) (q (w 0x1c572899d0079 0xa60948017802e 0x59a018c0911101 0x4340a9816f0052) (w 0xfa014c16f074a 0xfe05480ad043a 0x126014819b0079 0x17e4e98a9902c9))) (q (q (w 0x342033c00713fd 0x5bc1be83a5000e 0x62a014c0290092 0x17a429f4049814a) (w 0x21e0b781b700d7 0x42c1be8b030ff1 0x5bc289853f0972 0x12204bc007074a)) (q (w 0x14c0944049874a 0x1260248b6102ce 0x25c043409f82de 0x3ba043c9d3013e) (w 0x12e45b0819d065a 0x7740ec81910102 0xe9403387f90022 0xdf40b789d3000e))))) (q (q (q (q (w 0x5bc024808702de 0x1aa008c029002e 0x82401e402982de 0x88a008c01102de) (w 0x114c00781b7046e 0x19e033803c8093 0x1c444040498092 0x1982038c8590366)) (q (w 0x330c2d886e10c5a 0x1dd2040c3550b46 0x1f42043cda302fe 0x21c040876102fe) (w 0x40c0be831300e2 0xf6423481310c7a 0x128c24f84630796 0x19042cf803d12ce))) (q (q (w 0x1240bc85150972 0x5c00383a502de 0x131a024c43d0022 0x1b844f1861b09a6) (w 0x2f82038ccc307f6 0x18840388081809e 0x5c5d28035087a 0xf8c00383d90796)) (q (w 0x11a41d280110092 0xde41bb800c80e3 0x1b844f185d1010f 0x13c5f08cc307f6) (w 0x1c400c80f100c2 0x5bc2348499171e 0x2e944a78977087a 0x1c1ec83cb002e)))) (q (q (q (w 0x4402481a707c6 0x8f412e4071874a 0x37c18689ef059e 0x49c079862700b2) (w 0x5bc5c680870c62 0x10ac01a8977002e 0x4407881a702ea 0x197432383a5000e)) (q (w 0x2e9421e8cc30dce 0xcd40c983cb002e 0x127c1d4894f096a 0xf8c00383d900e2) (w 0x441d28049034e 0x441d280490102 0xf41f1800707b2 0x1c61d2864680b3))) (q (q (w 0x15844a580870c71 0x267a040ca670a8e 0xf40408097874a 0x1c25280f100e2) (w 0x253c19a81e312ee 0x69c0ba8429096a 0x440248059074a 0x44024809d0946)) (q (w 0x322024c059074a 0xfc313814d010a 0x12cc25b81b700d2 0x5c00385e90a7e) (w 0x5e40b8816f0092 0xe9400881a70576 0x1c6230814c80b3 0x14fa040c011012d))))))) (q (q (q (q (q (q (w 0x1642f480810972 0x166024801702de 0xa2040c0170bd1 0x972014c049002e) (w 0x27e5278097857e 0x9bc00682f901d5 0x189c05480ad006e 0x1240b7814d024e)) (q (w 0x1c0788061002e 0x44014894f12ee 0x2c2052c081074a 0x2b200fc037003e) (w 0x3409a827707c2 0xf3c0b2801f010e 0xd0c024816f0946 0x1c078806100b2))) (q (q (w 0x31c0628081129e 0xe940148977014a 0x9cc17b401f8022 0xdc01c800d02ca) (w 0x18c431380a9015a 0x29406280c7003e 0x253c07880610102 0x5bc1a1802912ee)) (q (w 0x4400b8007074a 0x189c3ca401f8092 0x25dc0b7863102aa 0x5c02485e9129e) (w 0x25dc00380f100c2 0x4400f84b9129e 0xa5438d4039874a 0x10cc09e8be10b42)))) (q (q (q (w 0x189c12e85e9012a 0x1bc02b80550106 0x2e9401a80590092 0x12d425d8165002e) (w 0x1c0788061013a 0x7c25c894f12ee 0x171a040c3a50022 0x10cc1fd85a1013e)) (q (w 0x4cc09b8be101e6 0x1845d285e9009e 0x21c1d2894f12ee 0x2b401b80dd04de) (w 0xe41a680810152 0x274078816500c2 0x12ec4bb894f006a 0x5bc00f84b9096a))) (q (q (w 0x4400b8007074a 0x1c200fc0590092 0x9dc2e3403580a6 0x1e24098840f0866) (w 0x1a4320803f006a 0x6dc25984b70636 0x5c40bc863d0052 0x16400f81a70576)) (q (w 0x5bc00b80110092 0x9ea008c007074a 0x441d289770232 0xe9400380f0802f) (w 0x4542e9803c803f 0x441d28977003e 0x25dc06a803c8053 0x52a01ac3a50022))))) (q (q (q (q (w 0x6201cc0c506d2 0xd341b884d30c96 0xfec6e7863100fe 0xb1c21e81490bd2) (w 0xdc51080a9052a 0x91c02a825d001a 0x5c5d282290482 0x18401c802917c2)) (q (w 0x25dc00f8115129e 0x5bc00883a5034e 0x12740ee4017806a 0x6600b84b9000e) (w 0x1c1a1863d0761 0x6600c80170972 0x1c36b817b0ff1 0xe9400c80170316))) (q (q (w 0x12cc18d8070800f 0x88a00cc061001e 0x7e29f814d0912 0x127c00f850103c1) (w 0x660308019003f 0x5bc08a8061003d 0x12e4003800f0022 0xf8c251401f802e)) (q (w 0x5c1d281790972 0x34711803c8053 0x10ac01c815106da 0x14dc50f802902ca) (w 0x454320800f02de 0x5e425c80070022 0x1aa006c017074a 0x5e425c800d04aa)))) (q (q (q (w 0x3600b83a502de 0x454006801f0031 0x1c007801102de 0x1e1d2802d002e) (w 0x1c0b7858b0021 0x360e8825e800f 0xec2003c00700cd 0x10c428401183ba)) (q (w 0x66158825c802f 0x97200fc23b04b9 0x1d412e40298a96 0xde2418164806b) (w 0x30a201cc73f117d 0xfe10082c50046 0xfc020806f0169 0x9f407d81b3009e))) (q (q (w 0x20fc18c88568093 0x284406d80491092 0x18ec0ab8977039e 0x234c27581088093) (w 0x30400088df0f82 0x295c4d080fb016a 0x19fc3528dfd0cf6 0x13c0ab897708ee)) (q (w 0xcc41c5400184ba 0xc4c17184f70606 0x2b6427983530246 0x211c3dc84130212) (w 0x230445f886110f2 0x1afc37e8dfd0002 0x19fc33c89a10d4a 0x97403f84770cf6)))))) (q (q (q (q (q (w 0x55c4bb81cf0092 0x724646400181f6 0x21ac1e38761057e 0x56442f8201009e) (w 0x12601c81070aae 0x1d8473d806f17e1 0x13a4027857b10d6 0x217c41e88710402)) (q (w 0x7041eb405590c6 0x8041738827009e 0x37ec42440598a42 0x19e41f885706aa) (w 0x75c1328b730581 0xfa035c31302ae 0x73c035807180de 0x19c0d98c2900b2))) (q (q (w 0x9f431d804900aa 0x1d842fd81748093 0x21ac1fd83c7031a 0x196c2f4834d009e) (w 0x217442f84e90632 0xe419f810702b2 0x73a01cc07f01e6 0x2cb44354055809e)) (q (w 0x386c3fd406790c6 0x19c0e388d31102 0x19ec4f180550c02 0x1fc31d803902ba) (w 0x40ab804904ba 0xe600381ce8003 0x34344a940018002 0x4c4d982c5029e)))) (q (q (q (w 0x2e45a940138402 0x4c0f7837b066e 0xe7c3458545046a 0x285c4c48ad90666) (w 0xe2435f86c7124a 0x30a402c8313118e 0xd5444788c11006 0x233427a84f110c2)) (q (w 0x6c07f83388027 0x247c4928d271472 0x199415786bf0cf2 0x2f43848ad90666) (w 0x8c451d829b052e 0x97403f804f118e 0xc6427884f50026 0x211c31d88cd06aa))) (q (q (w 0x21844608803115a 0x445f8ba510f2 0x102000c64102ae 0x1082009c10706aa) (w 0x6e45c88d5009e 0x15340d0808303a1 0x80461489b3007e 0x13c47a81c704ba)) (q (w 0x21b442988b90036 0x6e000844b1192 0x71c12e80130569 0x6c09888f510a6) (w 0x6e000886d1192 0x15342a383fb0559 0x13c61489b310d6 0x1114387825d0402))))) (q (q (q (q (w 0x972024c86310be 0x71c4f3805980e2 0x972033c10707f6 0x9cc686406b807e) (w 0x82c0d089530c72 0xd342a68cef0a6a 0x30a416289b311f2 0x97410080130082)) (q (w 0x41c222870f00ce 0x19e0e7804f13a6 0x15340d0808312a5 0x80461489b3007e) (w 0x234c31a81c704ba 0x55c4e9804f00ce 0x1240e785e9020e 0x2d4c24583588093))) (q (q (w 0x139c30c84ad0c3a 0x27e4490867909ca 0x3da033c1071226 0x186c6588ad90176) (w 0x19ec33c89e30dfa 0xd3c37182ee80e3 0x2e40598bad120e 0x2db403d83590796)) (q (w 0x186425884ad0946 0x19c25386150c22 0x11143a384e709ca 0x266c3c284a480eb) (w 0x32c43c886fd0796 0x1d1c273807100ea 0x19c027885107f6 0x20f4222884b0fe2)))) (q (q (q (w 0x1260248849108a 0x1a32033c5211831 0x26cc037854d0a8e 0x974100803f1852) (w 0x22b4423846b0e1e 0x97201fc049117e 0x401f404980ce 0x214019403f8036)) (q (w 0x14fc25c84b3036e 0xce07980fb036a 0x33bc2a38b4b065d 0x30a416289b30a9a) (w 0xcc24b40718402 0x11241e58761094a 0x1be421b8dd5087a 0x390c15080470dce))) (q (q (w 0x17a41fd807104ba 0x21943fa885f10d6 0x400d815710ba 0x22f2019c03f0262) (w 0x4009863d00e2 0x4e019803f0262 0x2e246e5863d1c91 0x4c12e82a100fe)) (q (w 0x4c400d86790d7e 0x251a009c033007e 0xcc00986cd00b2 0xce038825c8027) (w 0x2332023c13100e1 0x8c451d83550c7a 0x11c12e82a100fe 0x4c43088c7115a)))))))) (q (q (q (q (q (w 0xfc09880010036 0x18f45a288568003 0x20f41fd80050f5a 0x4c40008851108e) (w 0x2202000c01b007e 0x6cc0e3801380aa 0x441f885910f2 0x13d429840018072)) (q (w 0x5041d1401b887e 0x6c18a8657007f 0x15660c825c808f 0x18ec37882ab039d) (w 0x170417940598002 0x2fc55f8385039e 0x191c000852102ae 0x184c422407180b2))) (q (q (w 0x2ce40a181d480eb 0x355203dc52109f6 0x209c6a681bf03be 0x2e8c0ed8401040a) (w 0x19e0338521009e 0x16431e807b07ca 0x403880e1009e 0x1d202cc52102ae)) (q (w 0x16600080590a42 0x1c60c18007115d 0x2b641ac84a90745 0x36c5ec40758036) (w 0x218c31d87af10e2 0x1d0c4cc827a80f7 0x1ec42f84c508e6 0x1bec51e407b8002)))) (q (q (q (w 0x390c12e820113de 0x55c23984d900de 0x1ec436844510be 0x1ee000805910c6) (w 0xfe437e8bf70355 0x1fc0ae8ab30cf2 0x18ec06d804104ba 0x9ec079892700f6)) (q (w 0x423984a50796 0x284c0e885cc8103 0x2a640f340838e46 0x18ec37880858106) (w 0x204043c4730e86 0x153a040c00100b2 0x3e4020825d1bb6 0x2141aa81570f76))) (q (q (w 0x234c449863b11b2 0x16423987430102 0x1060e7807b0002 0x65428180a105e5) (w 0x1d0c0e88a130a0e 0x30640e7808188e6 0x2160ab80bf0402 0x24e471784e30211)) (q (w 0x205447187c318b6 0x55c03f84d9088a 0x254c0e88288812b 0x254239850b1426) (w 0x55c05f84730e86 0x4042825d039e 0x10403d864700b2 0x306404088ae810b))))) (q (q (q (q (w 0x9ea04ac8930402 0x16ac457809d81e6 0x55c6ed82310542 0x97404a8646813f) (w 0x21446988d5013e 0x164000807b0082 0x224422804180e2 0x2112020c0410002)) (q (w 0x2fc37840718112 0x36c2e487b080f7 0x8c4000863b010e 0x319c02c888110b2) (w 0x73c02081b302ae 0x2bbc1ce84d8810b 0x319c43d8001010a 0xe402081b302ae))) (q (q (w 0x18f4020c041107e 0x13f403982f2810b 0x1d0c041807389f6 0x73c043c07b08e6) (w 0x40208059010a 0x18f4043400182ae 0x16627589108083 0x2312042c00110d1)) (q (w 0x40428087820e 0x23cc2948a08812b 0x25407988b508e6 0x121204ac00102ae) (w 0xb34604409f889e 0xb5401140a580de 0x8e0ff8c87061e 0x29401140a784ba)))) (q (q (q (w 0x18f44688525088a 0x2f94222897a814b 0x972054c8ef0542 0x23bc05480a5814a) (w 0x19fc33c8a0d0d7e 0x23bc03f80a48153 0x18ec00080a902ba 0x213c00088b5012a)) (q (w 0x25600088f30002 0xb8c15282a90005 0x1afc1fe8b891bba 0x56c33d86791342) (w 0x41c1aa851d1226 0x2e2405c82108007 0x1afc1fe83391706 0xd5433d86791342))) (q (q (w 0x21c43440a5820e 0xd546fd88d08153 0x2b64348641118a 0x23bc0ae890b1bb9) (w 0x357c13340b180fe 0x92c26786cb07f2 0x4ec37b846900de 0x29439b8c2102ba)) (q (w 0x161c47788db0006 0x7ec1aa86210de2 0x2c412e8647118a 0x18844348355015a) (w 0x213c00080950152 0xe00088b50002 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,127006479433759),(1,71032435547568988777349151),(2,15100985501),(3,1761313),(4,98967590600839),(6,1080990917182177414),(8,138551485350022),(9,127006478778432),(11,15705055338),(12,873804443132731438),(13,1585335794821341216),(14,279806186760325519050704945183),(15,102815948431406),(16,129208120172679),(17,100617059156103),(20,1080990919329636398),(21,458093129016449870434077507610),(22,105563720744993),(24,70729244699791685132443695),(25,4868357730638554545673482720960558),(26,1080993118688862254),(27,977397131307974850),(28,33),(29,873801143792525446),(30,1490977),(31,1010265462141132823406598946841),(32,70730683856648187644690590),(33,1581239),(34,96768432914478),(35,479138343840596636246881671159805177495577),(36,1080993118688829486),(37,1999043),(39,15772475607),(42,1080990919330029614),(44,29319808766378283138105373),(45,9298240006268302876811),(47,118211728785612),(49,130872971774374953070362638),(50,1058470170803470504),(51,5111761502371993213883160236318858),(53,127005875093550),(56,1794230),(57,8523409193480704680130),(58,15054128499942016950304),(60,1288079523354763275),(61,120409610993822),(62,1277980),(64,626468390562268074485856354470),(65,9298212976423396327558),(66,105565598990367),(67,1035947765022318619),(68,14698602678),(69,9297947230505981272188),(72,58034195207588389969158191),(73,1491103),(74,7084387462009241993247),(75,132503030603822),(76,32342123342433154566053905),(77,8265123215508995792923),(78,14698602523),(79,34155991763765507513384977),(80,127008157278374),(81,1008911880117485601),(83,100614844506158),(85,1080990918591799431),(97,8892371075658583056529),(101,16442949781),(102,15089589791725851959306),(105,124259915170002),(106,102816619511965),(107,1058448728715944075),(108,37782510941170765541007377),(109,1135012671697158205),(114,1008911879848984609),(128,8633859946850014077069),(130,1085494515534733454),(151,623989487689348263517159555094),(152,129208120254682),(156,1490974),(157,1058469620510441606),(159,846779546028277914),(163,118759470784647),(167,1085466478256726191),(175,9297983257652658446397),(176,1504246260704862239),(178,116561924391106),(185,842260551895662620),(186,977399330331181209),(188,864778000075456545),(199,138551015956604),(203,824246153520488512),(205,968374535870193809),(208,1053967121804320903),(210,7932514332894577639438),(211,1008911880251703329),(213,120960977658058),(216,968386083359498375),(219,1013429227600052418),(224,1085494518957334663),(226,131955825270896),(227,3948013091778682159135),(229,76471457997162163891142791),(230,127008023060646),(231,214),(232,15234842758),(233,264938815665515148565209800738),(237,9298240006265819447430),(238,106664775729286),(243,995415927595483293),(244,1139539913844678795),(245,810744151738220686),(248,161630893957126),(250,6899870500373311791134),(253,1058469619772547207),(254,873801694353744006),(259,127005875388462),(261,98968060395688),(262,15033966688),(263,6419800242508404088858),(268,128104850071694),(271,19647110820264355939172366),(272,1053962170175938590),(274,120960977658010),(275,842273747646120104),(277,127006143864967),(278,11806479192865420779552),(279,102816619290759),(284,7121294495597609738408),(287,48362899551845720439398433),(290,76472896883739457244954776),(295,109412398870107955571154991),(296,1085463728604979335),(297,1053944578930204810),(299,986376289995858059),(301,8080516178031825715357),(302,1425454),(304,1139514622124376232),(305,37783101309056862373797917),(307,37783101313542317979074592),(309,102816619536525),(310,123707608785053),(317,14698602650),(319,87421510361223),(320,11142342363015744405542),(324,124259512541362),(325,833262149740863630),(332,986406527706718347),(334,1035928531555958927),(339,1058469622188794050),(345,810745251450986635),(346,131956495843440),(347,1013428125940572305),(353,65893098771575330949005467),(354,127005875413167),(360,98967590625448),(362,12282405043),(363,12550840499),(364,12550856883),(365,264949393471234821048244518918),(366,138553633464530),(367,1040438178900009098),(368,3579082722149448949774),(370,70729023460508926341406892),(372,1841990940500246534),(373,117269494144196338226946082),(374,118210050777247),(376,14094377141),(378,1044962121572802695),(381,972877036053012616),(386,72544183072845150305345567),(387,594281949282553213166121910314),(396,4612122918173140287520),(398,1080969475833340048),(399,1035930730914758790),(401,1040455773166362759),(402,105565331324985),(424,34155733468816078933450784),(427,1135036313881665675),(431,98967590600871),(433,106115422920874),(441,1135009922716614790),(442,7490076195850933231630),(449,869296444452053127),(450,1058472920589369538),(451,1008911879848075288),(456,76471457997163812353179787),(461,8671014676762847461544),(464,15052993577442286829597),(466,1581089),(470,986406529585922201),(471,8296297847301297351307029624668192),(473,1753281),(474,129207784546347),(475,120410952949899),(483,4612167956919937654801),(486,72845344589573134576918664),(489,7158183480145334214790),(493,1022419930287661190),(501,19647221500734295821754394),(503,435805674616520401644369838214),(504,37783101309053012002709530),(506,16108036233),(511,34154552733070276901994527),(519,128657491845258),(522,58035339135439730027274273),(534,1017933376915988663),(535,106115086688337),(538,1085496717511073962),(545,8855270421928506237040),(555,3948040130967558660110),(556,129758144553130),(562,131956429430928),(567,14430150867),(568,14698586323),(569,14698602707),(572,93469629595694),(573,1085494515534741673),(574,13356005721448725102683),(583,126037084298715317290639386),(607,87420772114478),(609,747675611052908593),(612,16376414386),(617,9298167939323516395550),(619,126037084298715869127082010),(630,16376414418),(631,16376283314),(636,131956428898385),(647,9298167922280885215325),(648,623992510225402346361575964719),(651,129204093018158),(653,554655170651359818974784380945),(655,97318390079534),(656,15772475619),(658,126456119214177),(659,1589829498441433102),(662,12550856858),(666,16443531443),(668,1080943082922696719),(673,109413957820551),(675,15235440819),(676,68613440138143526198296711),(678,1080990919330046118),(681,1053962723757801639),(683,981886985562218523),(689,792352958149339777467081490464),(695,65892213201735360400810000),(697,102816619421835),(708,1080990366688133217),(710,87421711687819),(712,16980549845),(717,70730536107031019956461706),(723,1139535512979595432),(726,1058472920387731590),(727,986391134678147211),(729,15168364757),(733,6752323570481717518472),(735,8671010166016662798491),(738,19647258394225192691089440),(742,138553633439954),(746,1884353),(753,12987070839973862924320),(756,14832845015),(758,12550856870),(760,16443400371),(762,15168348338),(763,120411020517574),(764,12550865079),(767,96218878451851),(769,1058442130840871051),(771,66196436950019579624816654),(772,131957033410728),(773,9334926302440825528454),(774,1040455770481967273),(788,138553633218738),(789,1135035763588563019),(807,1053967119656738954),(811,15089887040847405711394),(812,1080990919330029703),(814,3547451),(817,37783101309038718284464145),(819,594278924532448435928868044814),(822,1058448729051619497),(826,5111746641950376894593562957013039),(827,1135031363462176951),(828,3383583),(833,3547423),(834,981871590654828571),(835,13024266107226715193376),(836,138553633177778),(840,3186983),(843,3350823),(844,87421711687815),(848,1080969473349263407),(849,100617059360865),(850,3481903),(852,3547439),(853,842273746303631424),(856,106115422920858),(858,7932924206095166333062),(859,14698610903),(868,3547457),(872,127006882013353),(876,134155586724023),(878,123705662341150),(879,103366643867818),(881,3481935),(884,102816686727334),(885,9298212958279105437865),(886,15436169350),(891,3514715),(893,120410953048203),(895,1058449279075934381),(902,138553633202354),(903,4169401053807041175584),(905,12282405017),(906,1085496715832803462),(907,436899745752383513),(908,2974017),(910,138553633235127),(916,15705358563),(918,103366643867787),(921,195),(923,129361814499863264477052954),(924,120410952818823),(926,1139539910891856045),(929,127008023134343),(932,123159664853081),(933,102816619511962),(935,129208187412646),(936,103366643867802),(940,14429134931),(942,11585361481450796834863),(952,1058466321506164875),(955,104580717454792649811165210),(956,1053962723757605002),(958,96217939026059),(961,83572145831960),(962,12766097217358364368927),(969,123159866613912),(980,4612122915974116999197),(998,711652310518538270),(1017,12214943878),(1027,123154564431968),(1030,87421510311982),(1037,8633918497494601515146),(1050,138554908508349),(1113,842268248410013742),(1115,968375087236645023),(1158,4612122917623384465440),(1165,100617260425262),(1167,3383599),(1170,3383611),(1172,1085468127255675049),(1173,12282380345),(1181,11806425149669892284448),(1190,11142315338119512449038),(1192,1044962120431952007),(1193,106664641511558),(1194,123706803478673),(1209,19647258443765338347929626),(1216,1139513522008596634),(1217,127008090284167),(1220,3514721),(1222,123705729720462),(1226,986394433816969373),(1229,3383643),(1230,8080642278820653785222),(1236,34154552733070276633559054),(1240,100066161713167),(1251,1035947771532107803),(1252,106664909947014),(1260,19647258394225192422604814),(1265,3416411),(1267,2951812335760220307470),(1268,1085494517078286505),(1269,1058448728716075162),(1273,1035913680564756539),(1279,118209782038662),(1280,116560246309013),(1286,3481969),(1288,1135030266030686301),(1289,1053963273782313099),(1291,3383659),(1292,127005942538286),(1297,34156139382775536758947882),(1309,19647258394225192691040270),(1313,129207784136843),(1314,1008893188419747873),(1315,129207784038539),(1316,1139543212648317098),(1317,12987070831177367224352),(1320,103915594293390),(1323,3416427),(1325,1085496714557874315),(1332,118211594215559),(1337,12282282035),(1339,105565532823704),(1351,119311374540934),(1356,14430126281),(1359,3948044635120968810538),(1362,11806479192865420607517),(1367,134702725243050),(1371,12765709902292852490266),(1384,2398346971401226027025),(1388,193520556646432),(1390,100616656593031),(1393,32341164021669329054728209),(1394,10671570977),(1399,1080969470195408960),(1408,864770297587687439),(1419,986403780672577675),(1422,869297544366366874),(1425,1058452027854921882),(1431,12765709907790410276893),(1432,1053937981860438159),(1433,9298140877039728304144),(1434,9298140884736309698590),(1436,9298240006267967611082),(1445,123709488251033),(1450,8560329705972183711912),(1452,873795096478564507),(1453,11843791580102031720474),(1454,792357796324418850233786949664),(1455,87971601719431),(1456,123705729687694),(1474,102816485294234),(1476,11806479192865622065184),(1486,53199119357155448965939336),(1488,32342123342433154566053902),(1499,123159866687693),(1502,4169450606599229603872),(1507,8264762915442097659929),(1510,131957033476273),(1512,1860105407788875790),(1518,6973711533054597242971),(1522,111232981829703800906448928),(1532,1630361895557619754),(1536,8670987648018593210506),(1540,118761685377159),(1541,1040428282691272873),(1544,711654512695975969),(1547,9298023808193931870364),(1550,37782879876034095910985742),(1551,126458267320463),(1552,126458267320454),(1558,873794544507895942),(1561,11806208973588706598929),(1565,12281389095),(1569,127008760782983),(1571,12281339943),(1575,86871082655759),(1582,12987070831177165439005),(1591,96218006151303),(1595,711653962940539014),(1600,810742502202261534),(1601,37783101309053013345042446),(1609,7084391984856363483200),(1610,105565532872871),(1611,132503030833198),(1614,102816753819818),(1615,101716571013289),(1617,121510666354899),(1618,1053962723422060682),(1624,1585329197751664672),(1626,1008925627704213656),(1631,37782879758955350080094225),(1634,1504261105521393678),(1637,96217939001479),(1641,3579082722150455705617),(1649,8892141388779454971934),(1656,8892141388778314014750),(1660,131957033476264),(1661,131957033476281),(1663,981871590655615111),(1670,96768768655499),(1675,129208119705630),(1676,15771877406),(1680,131953609941073),(1683,1288055334098952214),(1686,837756402579759239),(1688,981886983818403975),(1690,53198971783200660266270860),(1699,13356005721448725102634),(1704,788217906391654539),(1708,8634098664021563957402),(1716,279806791223248859705035194399),(1719,124806650757288),(1722,65893947393870761792094364),(1725,37783101309056312685330464),(1727,990912328102273181),(1728,1058466323049701515),(1744,1040437628540108969),(1745,127004197077022),(1746,8375664084311025746090),(1754,11142315338119512449041),(1760,1053944579600277547),(1774,11806425149670160719904),(1776,1135036313881682090),(1797,8264983604474263158880),(1805,9298212975316300472413),(1822,8855491099955487432747),(1828,9298212957725321977899),(1834,237499880914958),(1841,1080950778497736734),(1853,32342160285446053338234894),(1860,1035946125889568951)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2576238 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x16cc37b87850b99 0x23141aa86210e6e 0x214043872911da 0x22d400180950002) (w 0xe000884f0002 0xc000809d1169 0x8c1fc820e810b 0x34b40f383cb0356)) (q (w 0x308454c8c1f094a 0x11cc0ab807b04f6 0xc0008085116a 0x292a001c001109e) (w 0x278c37e84cb0eb2 0x8e274867b0cf2 0xc3c16a81f30415 0xc43f407b861a))) (q (q (w 0x445a40038002 0x22d2000c003000e 0x2f4437e4003800e 0xacc2ff82e4810b) (w 0x25659c84dc810f 0x10c424842f025d 0xcea04ec1570c7e 0x1d411482e90172)) (q (w 0xaf432e86fd051e 0x1be44cd806f002a 0x2adc73d80790ebe 0x215c2748023078e) (w 0x71c1fd825d0c7e 0x274422804f10a2 0x155c42386451092 0x10c3f8883d1096)))) (q (q (q (w 0xe1200ac04300e2 0xf400a4075976e 0x56021884f0086 0x4e203cc4350759) (w 0x97200ac0150086 0x92412e409d83e6 0x2a60ff825c814b 0x972056c20304b9)) (q (w 0x23412e40b192a2 0x2ce146825c811b 0x97205ac24704b9 0x7dc12e40b98402) (w 0x2f615c825c8177 0x97205fca5104b9 0x9f45aa40c18c06 0x31e4f4825c818b))) (q (q (w 0x972064c54904b9 0x302c12e40d1985a 0x37e671825c81bb 0x972070cb5904b9) (w 0x300412e40e7993e 0x3ae145825c81d3 0x972078cd0d04b9 0x8e412e40f58432)) (q (w 0x3e64aa825c81ef 0x2cc207dcda504b9 0x9f418f40ff84fa 0x41e494825c8207) (w 0x972084c27d0d69 0x296c12e410b8532 0x45e1ab825c821b 0x972091c3d304b9))))) (q (q (q (q (w 0x9f440d4127827e 0x4be191825c8257 0x972080c27d0201 0x9f414e413385ea) (w 0x4de0f5825c826b 0x97209cc9eb04b9 0x16bc12e413d88f6 0x5060fa825c827f)) (q (w 0x9720a1c14f04b9 0x19b412e41458c1a 0x52e2cd825c8293 0x9720a6cd5104b9) (w 0x332c12e414f8382 0x55613e830682a7 0x9720abc39104b9 0x1a8c12e41598c16))) (q (q (w 0xee01d825c82b7 0x9720b1c2ed04b9 0x41412e41718efa 0x22e045825c820b) (w 0x9720bdcda104b9 0x31bc12e417d84a2 0x606162825c82ff 0x9720c1c27d0735)) (q (w 0x1ec12e418583f6 0x21e043825c80f7 0x3120c4c0430125 0x14841fa874f042e) (w 0x62e10a835e818b 0x2520c6c0150001 0x36d204ac407023a 0x43f1411d8546)))) (q (q (q (w 0x1a646984191802a 0x254c264419384fe 0x3462025c04b03a2 0x1f3a0cac0150002) (w 0x1c3a0cec0150002 0x1f9c3ee81a3888a 0x7600e8bbc8357 0x1c4c00680870ead)) (q (w 0x18543e68983013e 0x543e984a70c32 0x1f9c0e787e30fae 0x28342618be4810f) (w 0x1c24381806f0d92 0x8840438cb10cce 0x543e980550102 0x73c3f1815b0fae))) (q (q (w 0x6743f387dd088a 0x54323818d032a 0x6340d587d280ab 0x24c02ac01500aa) (w 0xcbc12980ea8103 0x234053408794ee 0x52a053c589013f 0x2864035854d097e)) (q (w 0x29c02480eb8172 0x152053c0550102 0x126040804901d6 0x81c04684bf12a5) (w 0x5443f406b80d6 0x242040c0a70346 0x1e2c43c81090332 0x129c25886b71306)))))) (q (q (q (q (q (w 0x2672046c04f1102 0x3ae239827b0e86 0x1d8c0cb809110f2 0x32c438486a9023a) (w 0x20fc0278881011a 0x1c3a046c01510b2 0x68c046411d9a42 0x20604080a700aa)) (q (w 0x65c3508b011741 0x5441f88590122 0x20604081ce811b 0x14e45d0414b91de) (w 0x1f0c0cd84f90d42 0x23d471e83fb00b2 0x214c075804f1192 0x22e443680151106))) (q (q (w 0x29c02a80810296 0x124053c8d10103 0x1eec04d83ea8093 0x234c11881550336) (w 0x235415080eb009e 0x21ec0538049115e 0x2044248863002a 0x1c64127404980aa)) (q (w 0xc2a02ac2a11712 0xc4c0f689250eba 0x37740e985c50d7e 0x21a040c2310542) (w 0x307c15383b705e2 0x11cc3998b4b1d12 0x12445a80150112 0x5fc4e440878322)))) (q (q (q (w 0xcba04dc19f029a 0x274022830d063a 0x145c08b854716c2 0x18f461084bf0182) (w 0x1ccc00a81850276 0x4a40a9409d81f2 0x15ba053c7331392 0x18f404540c18cc6)) (q (w 0x23b4053880d0182 0x1ccc07c809b013a 0x22d443f88ef10d2 0x6440248015109e) (w 0x3c3764087810e 0x2d7c4e4400b8016 0x34a007c1a904ae 0x1adc15384b30e52))) (q (q (w 0xed4476408b88e6 0x247c0db894d0506 0xe344e486bf1812 0x307c189810f0a8e) (w 0x22dc0b3806f026a 0x21a4024819f131a 0xa840c8884f116a 0x5443f808711de)) (q (w 0xcdc62389d88137 0x24943b989c700ee 0x26c4f98ddd0d7e 0x21a404582a1056e) (w 0x5445a887f11de 0x213c0c880870092 0x4c4018400b8016 0x3e0cb800f10f2))))) (q (q (q (q (w 0x4c431e809500cd 0xc600580490a42 0x112403b80631ca9 0xca031c2a10ec2) (w 0x1243ec87cf1a32 0xce00580150002 0xcc005806b0125 0x1f6c02a86dc8067)) (q (w 0x1f4c68c80411b46 0x1243ec87e70fa2 0xcc00a80010016 0x370407e89728083) (w 0x2240278353108e 0x1442282a10f5a 0x15600a883f107a 0x21e4098808d1101))) (q (q (w 0x1d8c0e7844901d6 0x15400a8859001e 0x12400580330082 0xfec15b8062801f) (w 0x3ac430813110d6 0x152031c05510be 0x2c01980410062 0xadc0e740318092)) (q (w 0x2c019804100aa 0x29cc19b40678092 0x1afc4ec892503da 0xd4c61980fd00ee) (w 0x21e3e08775118e 0xa8404081c30b89 0x112404c40818462 0x2041a987550f72)))) (q (q (q (w 0x15aa040c2a1010e 0x1d0c67d83110a8e 0x22dc6048027004a 0x2040cf898d0212) (w 0x73c005804901d6 0x3c031803100ce 0xcc005804900aa 0xd5415a400f8082)) (q (w 0x1a8429c8e3d1476 0x22e407582b70262 0x3c429888310da 0x12400a80330082) (w 0x1f62005c7330016 0x16344e4400f800e 0x2e01c800a804b 0x138c26984730105))) (q (q (w 0x1fac1aa87d90632 0x43ee87d30fa2 0x18ec0054031802a 0xc668b80310067) (w 0x5400081910c82 0x6c40e740418016 0x32041e68b9d004e 0x10401785bb19e2)) (q (w 0x1f3c00581910186 0xda017c0150002 0x1d0c10287930142 0x1f6432080411306) (w 0x1f3c005802f0322 0x642017c0150002 0x401781b50062 0x73465a4031802a))))))) (q (q (q (q (q (q (w 0xc410289830e86 0x6b40da81910fb2 0x5400087cf005e 0x254c0d0812e805f) (w 0x81c06f8d1701e2 0x1f3c05c800b0302 0x64400a8001039e 0xd5431d87ea8063)) (q (w 0x2c6d1823115a2 0x1f4c01881910fa2 0x54000802f0eae 0x3cc13d8684805f) (w 0x14bc32b83a0806f 0x2b641c48619062e 0xa5c14d89890d7e 0xce44b986b9124a))) (q (q (w 0x8c432087dd006e 0x1f2400587d91b46 0x1f4c3d283530fbe 0x64400a80010fa2) (w 0x4007802f0062 0x6c01f4001802a 0x6e2928806801f 0xe1c5af858d178d)) (q (w 0x22d2017c16f01ca 0xc6000811304f6 0x308453480f30055 0x27cc239827b1d12) (w 0xc443f8869116a 0x92015c84f002a 0x2722012c0010326 0xc60008171013e)))) (q (q (q (w 0xcc479890d1189 0xac43f886911a2 0xae0058641002a 0x5b2019c0930001) (w 0xb7c29085bf148e 0x3ac0e740378002 0xfe00080330056 0x2202018c0310065)) (q (w 0xb840e783fb009e 0x221c3b18b0109d2 0x18ec00a887b10f2 0xfc012800b0056) (w 0x217a020c0310066 0x22b43b488af01b2 0x13a46694049917a 0x21ac438876107f6))) (q (q (w 0x2b8c599405590c2 0x19d41aa83191c36 0x32fc469405580aa 0x15443188d90eda) (w 0xc40208049009e 0x2c015863b004a 0x2012c03f0066 0x244009403180d6)) (q (w 0x4e00a885910f2 0x12464a81930b59 0x148401b804f0c52 0x4005863b002a) (w 0x21c2000c0310026 0x392402c40378632 0xc643e388cd0c56 0x4c0008511006e))))) (q (q (q (q (w 0x9406d8a110062 0x54019863b007e 0x2c320800b0056 0x21fa000c7330072) (w 0x191a005c84f0086 0x1b7c0a482d904c2 0x2940058381109e 0x5dc0a0400b8002)) (q (w 0x265400040139822 0x4e0098000802b 0x2012c2d70001 0xda4000402b86d6) (w 0xce12180008063 0x201bc0a50001 0x464000403f8242 0x12608f80008083))) (q (q (w 0x202ac11b0001 0x4440004059822a 0x19e1b3800080c7 0x2035c3450001) (w 0xd1c00040818692 0x21e1a580008107 0x2045c2d90001 0x2d4000401f803e)) (q (w 0x2461b28000811b 0x204ac33d0001 0xdb4000409986de 0x2761a080008137) (w 0x204fc5ed0001 0x17e400040a1955e 0x29e5918000814b 0x205ac0c90001)))) (q (q (q (w 0x2c5c00040c197ba 0x32664980008187 0x2069c0e90001 0x327400040d99166) (w 0x37e33b800081b7 0x2072c2270001 0x1b6400040e99b02 0x3c66ba800081d7)) (q (w 0x207cc6df0001 0x1bac00040fd8dd2 0x3de07b80008213 0x2087c6ff0001) (w 0x382c00040fb81f6 0x40e08180008223 0x2089c71d0001 0x1054000411586e6))) (q (q (w 0x4660b98000822f 0x208dc22b0001 0xf6c000411f8246 0x48e39680008243) (w 0x2094c1fd0001 0x4ac0004127824e 0x4be6bf80008257 0x209dc74b0001)) (q (w 0x4e400040d781ae 0x50612d80008273 0x20a5cb1d0001 0x64000414d8ea2) (w 0x4fe09f80008033 0x20a9c5a70001 0x143c00041558a5a 0x59e117800082b7)))))) (q (q (q (q (q (w 0x20b6c5430001 0x524000417184d6 0x5ce0f480008293 0x20bbc6b10001) (w 0x1dc4000417f86c6 0x63621680008303 0x20c8c5730001 0x2e1400041938d56)) (q (w 0x65e39e8000832b 0x20abc1570001 0xec000415982b2 0x58e0b180008077) (w 0x20ccc26d0001 0x3540004035806a 0x66e0e5800081ab 0x202dc05b0001))) (q (q (w 0x714000418f831e 0x64c08000833b 0x4a0cfc47305b9 0xa2445a412d825a) (w 0x2c42787290116 0x6860a98a488017 0xc220d1c0370275 0xdfc06d81dd0152)) (q (w 0x325c072806b0342 0x5040d1803f01c2 0x2a60218037020e 0x2a4394863b0225) (w 0x34a005c00b109e 0x43438a40a99486 0x33fc05481530c8e 0x4ec0a480f901aa)))) (q (q (q (w 0x213c021800b006e 0x3540ab88348017 0x246c00d803b0246 0x1ca404580eb0bea) (w 0x22d2005c84f0016 0x28a005c00b02c6 0x84c09b402f805e 0x65406c804508f2)) (q (w 0x34e41a84c8808b 0x21443d68b2f10ad 0x2ca06cc847000a 0x38206dc21d042e) (w 0x34c03540e5806e 0x246048808081a7 0x3ae01b813b109d 0x61401f863d03b5))) (q (q (w 0x41e075884f0016 0x39413780fb00f5 0x213c08380a901f2 0x2c32080eb006e) (w 0x44c31e800a80f7 0x2e03d8729109e 0x35ea03dc5f501a5 0x214c42b88470182)) (q (w 0x83400b812d00e2 0x18fc0a5864500fa 0x2a6041834d0272 0x1de442384eb153d) (w 0x1504422884910a2 0x1f427784c908d2 0x4e432380010c5e 0x8a40548083011a))))) (q (q (q (q (w 0x1c7c37b80d88003 0x168c42383fb0b1e 0x214c42b88510ef2 0x1f3c000863d108a) (w 0x61148139011a 0x2a604d803106bd 0x2112000c001010d 0x2c04689530156)) (q (w 0x307442340ab8002 0x2144069c0710183 0x26c03e87cf10ae 0x1bc04080350132) (w 0x26600580ab008a 0x5643e78305108d 0x12c02b8d59017a 0x37436880270a6a))) (q (q (w 0x82c0a28035008a 0x2c00080250132 0x1460b404b8156 0x82c0bd804b0c8e) (w 0x20400080250132 0x3da025c00b0156 0x3ba04cc17b0726 0x1b440bc8027151e)) (q (w 0x37407380db017a 0x264016809b0416 0x114025816f000e 0x405580250102) (w 0x146c43c40018016 0x12e44088870ec6 0x2ae0828027018d 0xdc04687791089)))) (q (q (q (w 0x1b42198164818f 0x5f42bc85dd0bca 0x11bc01d80ad0266 0x2c018830109de) (w 0xea018c08d003e 0x17a401882d10156 0x20c00f80010016 0x211401b808d081e)) (q (w 0x2ac093401f818e 0x234005809512a6 0x73a00fc001003e 0x115c42440318216) (w 0xc43e78851108e 0x116403e80ad12a6 0x1bc13b809b0166 0x21c022820b0286))) (q (q (w 0x7c09e8081032a 0x600580010c82 0x1ce409980f519f1 0x2c01d88450d6e) (w 0x1bc26185da803f 0xfec50b89e70e56 0x2144423844517f2 0x15c43e7883f1092)) (q (w 0x2b401481330a82 0x8a4079819d0076 0x18f431f80370002 0x7e422801f0016) (w 0xa540ae806f0169 0x168c3908a230d06 0x1f3c42b88511a8e 0xa409985410ae2)))))))) (q (q (q (q (q (q (q (w 0x211a014c0370452 0xc642b885104c6 0x3cc0ce80290075 0x211400f800b0002) (w 0x4cc2f380b4803f 0xec422814f0e72 0x572014c00b003e 0x215c42388490046)) (q (w 0x179c05a806f0f9e 0x3cc08f814f0266 0x18ec3208001013a 0x494014800b003e) (w 0x21140148001011a 0x1914009820c803f 0x7a009c02d00fa 0x164006401f807a))) (q (q (w 0x23c06840238016 0xde2f380b08053 0x1aa01dc1170221 0x5fc00c80990416) (w 0x3200cc00b02f6 0x382022c00b007e 0x214a036c001003e 0x132401585410062)) (q (w 0xb0c01280a100d6 0x8c03e80bd0a3e 0x11400f806d0f9e 0xae00580350002) (w 0x18e42f8859100bd 0x211423285e90866 0x1ac13982710c7a 0x2ec1af80bf01e2)))) (q (q (q (w 0x64036831d08f2 0x114011802b18ee 0xae00f80010016 0x211c41f836107e1) (w 0xac429885710a2 0x3cc011804500fa 0xd400f80190002 0x2f340a340238016)) (q (w 0x38423c80270ada 0x7c0008023015a 0x378407040238016 0xe2a015c00b0a42) (w 0x4fc0ad804b16b6 0x13bc1a684690052 0x9405087cf00d6 0x25c64b8c77026e))) (q (q (w 0x64079806d052a 0x18ec0158641027a 0x400f800b0046 0x11e40138036804b) (w 0x9e00580ad01c2 0x9c012803b0025 0x7c00c80230c82 0x2e404f40018002)) (q (w 0x1eb2000c00b0002 0x73a005c847183a 0xa1a000c00102c6 0x2142f1401385b6) (w 0xa6c02383ae8033 0x1afc37e800f052e 0x7c41198286803f 0x8e0678697019a))))) (q (q (q (q (w 0xbac34881f10025 0xc5411640138536 0x3c38486c90026 0x2dc067829b0046) (w 0x7c33c815d1a4e 0x3e00f891f00fe 0x3294270805d010d 0x10c292887a8027)) (q (w 0x3240c38782803f 0x213a011c0550232 0x32012c845009e 0x18ec29081730cb2) (w 0x1f743e68350801b 0x8a4079813a804f 0x9c03f83ff043e 0x292014c0010542))) (q (q (w 0x21fc47780290626 0x3cc0aa4029834e 0xae000807f02ba 0x18ec006863d0051) (w 0x13c4224029804a 0xd602082248063 0x21fc01bc5210225 0x27a01dc029004a)) (q (w 0x3e4114828703da 0x2941898389069a 0x19fc33c86a50d7e 0x116000807f0056) (w 0x114023c0370fc5 0xa401281a70076 0x24ec0ce88b4808b 0x19e435f80a50626)))) (q (q (q (w 0xec02380010056 0x1143208029006e 0x9401b8003004a 0x17dc43c40038052) (w 0x14cc66283cb094e 0x2122014c00102c2 0x18ec0ce8001023a 0xee41f81a7108a)) (q (w 0x211c25886871495 0x212c3c38089001e 0x212442888570fe2 0x69c0018001064a) (w 0x1f3c0e7803b107e 0x2a01dc63d001f 0x214442b8089000a 0xc01d800100fe))) (q (q (w 0x1f3c01e8845001e 0xa431d8aee8017 0x19fc371800100fe 0x73c01586790dfa) (w 0xc007c87b1102 0xa12014c1a70016 0x4150893b1876 0x11631d819c8077)) (q (w 0x116022863b1171 0x1a9435f80290076 0xac03f867f0cf2 0xa60d3800b0002) (w 0x24ac013863b0fcd 0x69c005808b0002 0xd2013c0290fa6 0x14bc3d8887909c6)))))) (q (q (q (q (q (w 0x1e2c2588c5d1496 0x1bf4013818f10f6 0x2c0d3802b0cf2 0x123c1f7876a8053) (w 0x3cc01f804d00a6 0x6f403e82290276 0x4240f680a9050e 0xc4c14a829f01fa)) (q (w 0x48c1a683890716 0x63c045811b022a 0x1a9433c86bf0cf6 0x403f802b0cfe) (w 0x1ca43864035834e 0x22c0018029006a 0x4aa014c00b004e 0x354020812f00ba))) (q (q (w 0x14bc03e88ad09c6 0x1d244578c5d1496 0xac33c86fd0052 0x69c04580010006) (w 0xa60058027031e 0x1bec1a684d30e2d 0x1e9408a80d50252 0x1f8c3e6811b0f52)) (q (w 0x1dfc0c7808b1256 0xa43e987d90fba 0x742013c00b004e 0x1cc23982891426) (w 0x1504114807a8053 0xfec2d1847d0b1e 0xd43208882806b 0x21fc08d802910f2)))) (q (q (q (w 0x22c440863d031e 0xac33d8a57004e 0x1f4c001800b000e 0x1a9435f803a8053) (w 0xac03f867f0cf2 0x46c09440358002 0x99c3f1803b869a 0x1f9431e818f0b46)) (q (w 0x67401482a1006a 0x2c00080070c82 0x21dc001c0270006 0xd432088b88053) (w 0x2c00180270072 0xe00187d90052 0x21fa005c04902a9 0x18a2013c877009e))) (q (q (w 0xc340fc864f048a 0x22c0c88193013e 0x9e41f8003004e 0x892014c0930005) (w 0x2c001404180e6 0x8a414040478052 0x7e435f819b123e 0x27fc04f893b03da)) (q (w 0x35c000892b033a 0x18e2024c1970116 0xbf417885931946 0x7e4197819b02a6) (w 0x23442c4809f061a 0x65c0068049031a 0xa404580270006 0x8541224047808e))))) (q (q (q (q (w 0x64404f830d0c9e 0x11c014808b0006 0x18c57240478c8e 0x11e00180470146) (w 0x1b043d484d7117d 0x128c5528361094e 0x18c0b68a1100fa 0x24ac0aa810301e6)) (q (w 0x2c0c7808b0002 0x18a2024c037116a 0x64404f830d0c9e 0xc024804b8116) (w 0xa4023863b004e 0xbe0138003005e 0x1dc3b940478c7a 0xadc0f683131352))) (q (q (w 0x40ce809f061a 0x1dc3b440498116 0x1afc350891f050a 0xc4c0b58b5d0352) (w 0x664186813503da 0x22c01b8049013e 0xc023804b0002 0x11e0178029004e)) (q (w 0x5aa017c641005d 0x2c0c681d102ce 0x3fa005c08b01ae 0x4ec0a6816904d2) (w 0x8fc01140498002 0x1c005804900c6 0xa4017804702de 0x18fc001c003004e)))) (q (q (q (w 0xc02180308017 0x8c2ea80028047 0x129c00c88468047 0x11140e7801d0112) (w 0x1eb200cc7f10002 0x64424800501a6 0x215c42888530b46 0x8c00580431362)) (q (w 0x1f3c00186430002 0xc0c480030086 0xe0018043007a 0xa2401080e912a5) (w 0x2114005c52108e6 0xc840044019909e 0x3400d80a515ba 0x260018647032e))) (q (q (w 0x35bc01980791169 0x29456e81130642 0x2431d8715006e 0x2600180190302) (w 0x21fa00dc02103b5 0x110c052401d806a 0x743f140218006 0x940cb800d0042)) (q (w 0x33fc00f400d8c8e 0x16dc2b1813b01aa 0x37c6b781710066 0x29418983270642) (w 0xc01586790d7e 0x3431d80370012 0x18ec01b87e3004a 0x213a004c00d004a))))))) (q (q (q (q (q (w 0x3600480190262 0x21fa004c63d0011 0xcc08782770ac6 0xc8406f8d6f02e2) (w 0x1afc0528313064e 0xdc001802b0cf2 0x3400480370fc6 0x62a006c03d0013)) (q (w 0xcc04f830d0e26 0x34001808b01aa 0x214a004c009005a 0x441f8849023a) (w 0x5d44c1400d8c76 0x54403080690fe6 0x39ec3af80f3035a 0xc00089b1078e))) (q (q (w 0x211442385e909d2 0xc641a683610f5a 0x214442b884709d2 0x34038883f1092) (w 0x363e7884f0012 0x3400780350089 0x154c04f400f8012 0x760e780198116)) (q (w 0x292c1fd84e90349 0x21ec440887910ee 0xe240af89fe803f 0xc4c39482050242) (w 0xc34344809f02aa 0x73c04580030e26 0x3c0c7801d003e 0x1fc33c86bf0dfa)))) (q (q (q (w 0x400680090056 0x7600c87d8801f 0x18ec3f38e630e1d 0xec18c401f8002) (w 0x7c0c78b350fc6 0x3c3e987dd003a 0x3601c8009001a 0xfc0e8400f8c7a)) (q (w 0x12e40cf89830082 0x3c00688450006 0x215c03f8c82803b 0x10f41508851108e) (w 0x6ec320853f033a 0x20fc00780090002 0x3400184b90bd2 0x143d6401f803a))) (q (q (w 0x21444238857183a 0x24000801f189e 0x211400e800f001a 0x1601e87cf109e) (w 0x1443b80351171 0xd40798776801f 0x640ce8155093e 0x19ec4f1800f0972)) (q (w 0x2400680030056 0x343208039000a 0x27c2b280de8013 0x12e4186863d0946) (w 0x143ec808b0006 0x243f18009001a 0x22d2004c093000b 0x8140b580e30946))))) (q (q (q (q (w 0x1544e4816702da 0x22c04f8155061a 0x1600180050012 0x182405740098c7e) (w 0x3bc19583970306 0x190c06280030372 0x3600280430002 0xe0c0328375014d)) (q (w 0xc07782fb0656 0x10c32180c51a2e 0x1484621800d189e 0x2802007c001000a) (w 0x32c26484ed08e2 0xc0d7839901da 0xcc00a4019800a 0x3bc0078383148a))) (q (q (w 0x310c00684f90032 0x2c0088075018a 0xc000852100b6 0x1432180090086) (w 0x82c1c98d348017 0x204048805700a2 0x1bec06181770026 0x67c3a181d1007e)) (q (w 0x140dc800908e6 0x2c02188450006 0x181c106400b800a 0x67c3a181d1007e) (w 0x313c004800708e6 0x190c00584f90002 0xecc0024007800a 0x10c00388448017)))) (q (q (q (w 0x14021884f000a 0x16c00d8844800f 0x213c00280430012 0x12006c0050086) (w 0x36006800f8c86 0x10c03f80c110ad 0x3400280170002 0x1f3c03e80070012)) (q (w 0x542009c0050086 0x6e400080810202 0xe00280670006 0x260c2538d69108d) (w 0x17a400180590022 0x40028043033a 0x343e78017108a 0x140218009000e))) (q (q (w 0x213c002820d0026 0x3c01e80050086 0x178a001c0050086 0x83442b88470a4e) (w 0x24021800b033a 0x140068017000e 0xc27c8001189e 0x141d280050c86)) (w 0x40c480048003 0x39980050c8a 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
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
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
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
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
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
  have Z917 := (m.sepC 18 (by decide))
  have Z923 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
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
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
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
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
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
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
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
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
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
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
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
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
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
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  intro h39 h59 h60 h73 h75 h95 h124 h128
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u103 := (R u39 Z1958 39)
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
  have u57 := (R u63 (R u60 (R u59 Z3019 59) 60) 63)
  have u51 := (R u63 (R u60 (R u59 Z3023 59) 60) 63)
  have u43 := (R u63 (R u60 (R u59 Z3024 59) 60) 63)
  have u27 := (R u63 (R u60 (R u59 Z3025 59) 60) 63)
  have good : Claims4 f s2576238 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z3996 u43 43),(R u1 Z9 1),(R u1 Z9 1)⟩,Z961,Z1886,(R u60 Z2978 60)⟩,⟨⟨Z328,Z4074,Z328,Z328⟩,(R (R Z1151 u31 31) u55 55),(R u34 Z2137 34),Z3465⟩,⟨Z631,(R u82 Z1332 82),Z2359,Z3760⟩,⟨Z786,Z1606,Z2696,Z3920⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4018,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u82 Z1010 82),(R u98 Z1936 98),Z3177⟩,⟨⟨Z392,Z4095,Z392,Z392⟩,Z1191,(R (R Z2220 u75 75) u123 123),Z3538⟩,⟨Z664,Z1423,Z2379,Z3809⟩,⟨Z808,(R u34 (R u1 Z1663 1) 34),Z2753,(R Z3937 u57 57)⟩⟩,⟨⟨⟨Z194,(R Z4036 u27 27),Z194,Z194⟩,Z1057,(R u39 Z2016 39),(R u128 (R u127 Z3298 127) 128)⟩,⟨⟨(R u1 Z426 1),Z4125,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1222,(R Z2270 u124 124),Z3615⟩,⟨Z713,Z1481,Z2488,Z3866⟩,⟨Z829,(R u98 Z1737 98),Z2794,Z3956⟩⟩,⟨⟨⟨Z275,Z4055,Z275,Z275⟩,(R u18 Z1088 18),(R Z2059 u103 103),Z3351⟩,⟨⟨Z609,Z4144,Z609,Z609⟩,Z1288,(R (R Z2328 u111 111) u125 125),Z3682⟩,⟨Z752,Z1516,Z2623,Z3902⟩,⟨(R u82 Z907 82),(R u34 Z1810 34),(R u128 Z2899 128),Z3974⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4002,(R u65 Z26 65),(R u65 Z26 65)⟩,Z966,(R Z1899 u103 103),Z3001⟩,⟨⟨Z334,(R Z4081 u43 43),Z334,Z334⟩,Z1156,(R u98 Z2152 98),Z3491⟩,⟨Z637,(R (R Z1388 u75 75) u95 95),Z2364,Z3764⟩,⟨Z790,(R (R Z1629 u31 31) u64 64),Z2719,Z3924⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4023 u43 43),(R u65 Z130 65),(R u65 Z130 65)⟩,Z1023,(R u98 Z1943 98),(R (R Z3201 u61 61) u64 64)⟩,⟨⟨Z401,Z4101,Z401,Z401⟩,Z1200,(R u60 Z2235 60),Z3543⟩,⟨(R Z669 u73 73),Z1432,Z2446,Z3823⟩,⟨Z812,(R u98 (R u65 Z1689 65) 98),Z2767,Z3942⟩⟩,⟨⟨⟨(R u1 Z212 1),(R Z4041 u27 27),(R u1 Z212 1),(R u1 Z212 1)⟩,Z1064,(R u39 Z2021 39),Z3317⟩,⟨⟨(R (R Z509 u66 66) u73 73),Z4129,(R (R Z509 u66 66) u73 73),(R (R Z509 u66 66) u73 73)⟩,Z1230,(R Z2298 u47 47),Z3619⟩,⟨Z717,(R (R Z1497 u95 95) u125 125),Z2537,Z3875⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 (R Z1745 u66 66) 98),Z2804,Z3961⟩⟩,⟨⟨⟨Z288,(R Z4059 u51 51),Z288,Z288⟩,(R u82 Z1107 82),Z2064,Z3424⟩,⟨⟨(R Z613 u75 75),(R Z4148 u57 57),(R Z613 u75 75),(R Z613 u75 75)⟩,(R u18 Z1302 18),Z2332,Z3697⟩,⟨(R (R Z774 u95 95) u111 111),Z1532,(R (R Z2642 u119 119) u123 123),(R Z3907 u43 43)⟩,⟨(R u82 Z914 82),(R u98 Z1829 98),(R u128 Z2905 128),(R Z3978 u57 57)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u73 73),Z4007,(R (R (R u65 Z34 65) u66 66) u73 73),(R (R (R u65 Z34 65) u66 66) u73 73)⟩,(R u18 Z981 18),Z1905,(R u60 (R u59 Z3074 59) 60)⟩,⟨⟨(R Z349 u103 103),Z4085,(R Z349 u103 103),(R Z349 u103 103)⟩,(R (R Z1180 u95 95) u119 119),(R u98 Z2160 98),Z3498⟩,⟨Z647,(R (R (R Z1393 u75 75) u95 95) u123 123),Z2369,Z3773⟩,⟨Z794,(R u128 Z1645 128),(R (R Z2726 u55 55) u61 61),(R Z3929 u43 43)⟩⟩,⟨⟨⟨Z173,Z4027,Z173,Z173⟩,Z1038,(R u98 Z1950 98),(R u128 Z3217 128)⟩,⟨⟨Z405,(R Z4116 u43 43),Z405,Z405⟩,Z1210,(R u60 Z2242 60),Z3568⟩,⟨Z695,Z1447,(R (R Z2459 u47 47) u64 64),Z3830⟩,⟨Z816,(R u34 Z1719 34),Z2779,Z3946⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z4045 u27 27),(R u65 Z227 65),(R u65 Z227 65)⟩,Z1072,Z2051,Z3323⟩,⟨⟨(R (R Z536 u27 27) u43 43),(R Z4135 u51 51),(R (R Z536 u27 27) u43 43),(R (R Z536 u27 27) u43 43)⟩,(R (R Z1259 u27 27) u57 57),Z2307,Z3635⟩,⟨Z721,Z1502,(R u34 (R u18 Z2551 18) 34),Z3881⟩,⟨(R u82 (R u65 Z866 65) 82),Z1781,Z2872,Z3965⟩⟩,⟨⟨⟨(R u39 Z307 39),Z4064,(R u39 Z307 39),(R u39 Z307 39)⟩,(R u82 Z1114 82),Z2096,Z3451⟩,⟨⟨Z617,(R (R Z4155 u51 51) u57 57),Z617,Z617⟩,(R u82 Z1316 82),Z2341,Z3733⟩,⟨Z778,Z1536,Z2647,Z3911⟩,⟨(R (R Z941 u27 27) u51 51),(R u98 Z1839 98),Z2948,(R Z3983 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),(R Z4011 u57 57),(R u1 Z101 1),(R u1 Z101 1)⟩,(R u82 Z1000 82),(R u34 Z1918 34),(R u60 (R u59 Z3081 59) 60)⟩,⟨⟨Z385,(R Z4091 u51 51),Z385,Z385⟩,Z1186,Z2198,Z3521⟩,⟨Z654,(R u60 Z1410 60),Z2375,Z3801⟩,⟨Z804,(R u128 Z1651 128),(R (R Z2747 u119 119) u125 125),Z3933⟩⟩,⟨⟨⟨Z185,(R Z4031 u57 57),Z185,Z185⟩,Z1046,(R (R (R u39 Z1983 39) u47 47) u55 55),(R Z3228 u125 125)⟩,⟨⟨(R u1 Z420 1),(R Z4120 u43 43),(R u1 Z420 1),(R u1 Z420 1)⟩,Z1214,Z2256,Z3595⟩,⟨Z704,(R (R Z1471 u31 31) u61 61),(R u128 Z2477 128),Z3854⟩,⟨Z820,(R u98 Z1731 98),Z2787,Z3951⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4050,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u18 Z1077 18),Z2055,Z3335⟩,⟨⟨Z604,Z4140,Z604,Z604⟩,Z1274,(R (R Z2323 u111 111) u125 125),Z3644⟩,⟨Z735,Z1509,(R u98 (R u82 Z2577 82) 98),Z3898⟩,⟨(R u82 Z901 82),(R Z1795 u103 103),(R (R Z2883 u55 55) u64 64),(R Z3970 u43 43)⟩⟩,⟨⟨⟨(R u39 Z315 39),Z4069,(R u39 Z315 39),(R u39 Z315 39)⟩,(R u82 Z1121 82),Z2117,Z3460⟩,⟨⟨Z621,Z4161,Z621,Z621⟩,(R u82 Z1325 82),Z2345,Z3741⟩,⟨Z782,Z1546,Z2679,(R Z3915 u57 57)⟩,⟨Z951,Z1852,(R (R Z2961 u123 123) u125 125),Z3988⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3997,(R u1 Z12 1),(R u1 Z12 1)⟩,Z962,Z1887,(R Z2990 u57 57)⟩,⟨⟨Z329,Z4075,Z329,Z329⟩,(R (R Z1153 u31 31) u55 55),(R u98 Z2145 98),Z3467⟩,⟨Z632,(R u82 Z1334 82),Z2361,Z3761⟩,⟨Z787,Z1617,(R Z2697 u124 124),Z3921⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4019,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u82 Z1011 82),(R u98 Z1937 98),(R (R Z3198 u61 61) u64 64)⟩,⟨⟨Z395,Z4096,Z395,Z395⟩,Z1192,(R (R (R Z2221 u75 75) u111 111) u123 123),Z3539⟩,⟨(R Z665 u73 73),Z1425,Z2380,Z3813⟩,⟨Z809,(R u34 (R u1 Z1666 1) 34),Z2755,Z3939⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z4037 u27 27),(R u1 Z195 1),(R u1 Z195 1)⟩,Z1058,(R u39 Z2017 39),(R u128 (R u127 Z3299 127) 128)⟩,⟨⟨(R Z483 u2 2),Z4126,(R Z483 u2 2),(R Z483 u2 2)⟩,Z1224,(R Z2275 u124 124),Z3616⟩,⟨Z714,Z1490,(R Z2511 u51 51),Z3868⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1739 98),Z2795,Z3957⟩⟩,⟨⟨⟨Z276,Z4056,Z276,Z276⟩,(R u18 Z1089 18),(R Z2060 u103 103),Z3399⟩,⟨⟨Z610,Z4145,Z610,Z610⟩,(R u18 Z1290 18),Z2329,Z3684⟩,⟨(R (R Z771 u75 75) u95 95),Z1527,Z2630,Z3903⟩,⟨(R u82 Z909 82),(R u98 Z1826 98),(R u128 Z2900 128),(R Z3975 u51 51)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4004,(R u65 Z27 65),(R u65 Z27 65)⟩,Z970,(R Z1900 u103 103),(R Z3015 u124 124)⟩,⟨⟨Z340,(R Z4082 u43 43),Z340,Z340⟩,(R Z1176 u95 95),(R u98 Z2154 98),Z3493⟩,⟨Z638,(R (R Z1389 u95 95) u123 123),Z2365,Z3765⟩,⟨Z791,(R (R Z1630 u31 31) u64 64),(R (R Z2721 u55 55) u61 61),Z3925⟩⟩,⟨⟨⟨(R Z139 u75 75),Z4024,(R Z139 u75 75),(R Z139 u75 75)⟩,Z1025,(R u98 Z1944 98),(R u128 Z3214 128)⟩,⟨⟨Z402,Z4102,Z402,Z402⟩,Z1201,Z2236,Z3546⟩,⟨(R Z670 u73 73),Z1437,Z2448,Z3826⟩,⟨Z813,(R u98 (R u65 Z1692 65) 98),Z2768,Z3943⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z4042 u27 27),(R u65 Z221 65),(R u65 Z221 65)⟩,Z1065,Z2025,Z3318⟩,⟨⟨(R (R Z510 u66 66) u73 73),(R Z4130 u57 57),(R (R Z510 u66 66) u73 73),(R (R Z510 u66 66) u73 73)⟩,Z1231,(R (R Z2299 u47 47) u61 61),Z3620⟩,⟨Z718,(R (R Z1499 u95 95) u125 125),Z2538,Z3877⟩,⟨(R u82 (R u65 Z859 65) 82),Z1746,Z2805,Z3962⟩⟩,⟨⟨⟨Z293,Z4060,Z293,Z293⟩,(R u82 Z1108 82),(R (R Z2088 u43 43) u57 57),Z3427⟩,⟨⟨(R Z614 u75 75),Z4152,(R Z614 u75 75),(R Z614 u75 75)⟩,(R u18 Z1303 18),Z2333,Z3703⟩,⟨(R (R (R Z775 u75 75) u95 95) u111 111),Z1533,(R Z2644 u123 123),Z3908⟩,⟨(R u82 (R Z916 u66 66) 82),(R u98 Z1836 98),(R Z2908 u119 119),Z3980⟩⟩⟩,⟨⟨⟨⟨Z88,Z4008,Z88,Z88⟩,(R u82 Z997 82),(R u34 Z1906 34),(R u60 (R u59 Z3075 59) 60)⟩,⟨⟨Z353,Z4086,Z353,Z353⟩,(R (R Z1181 u95 95) u119 119),(R u98 Z2161 98),Z3500⟩,⟨Z648,Z1394,Z2370,Z3774⟩,⟨Z795,(R u128 Z1647 128),Z2733,Z3930⟩⟩,⟨⟨⟨Z174,(R Z4028 u51 51),Z174,Z174⟩,Z1039,Z1955,(R u128 Z3218 128)⟩,⟨⟨(R u1 Z408 1),(R Z4117 u43 43),(R u1 Z408 1),(R u1 Z408 1)⟩,Z1211,Z2250,Z3589⟩,⟨Z701,Z1455,(R (R Z2460 u47 47) u64 64),Z3831⟩,⟨Z817,(R u34 Z1720 34),Z2781,Z3947⟩⟩,⟨⟨⟨(R u65 Z231 65),(R Z4046 u27 27),(R u65 Z231 65),(R u65 Z231 65)⟩,Z1074,Z2052,Z3325⟩,⟨⟨Z565,Z4136,Z565,Z565⟩,Z1262,Z2309,Z3639⟩,⟨Z722,Z1503,(R u34 (R u18 Z2557 18) 34),Z3895⟩,⟨(R u18 Z891 18),Z1782,Z2878,Z3966⟩⟩,⟨⟨⟨Z308,Z4065,Z308,Z308⟩,(R u82 Z1115 82),Z2102,Z3452⟩,⟨⟨Z618,(R Z4157 u51 51),Z618,Z618⟩,(R u82 Z1319 82),Z2342,Z3735⟩,⟨Z779,Z1538,(R u60 Z2664 60),(R Z3912 u51 51)⟩,⟨Z948,(R u98 Z1840 98),Z2958,(R Z3984 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),(R Z4012 u57 57),(R u1 Z102 1),(R u1 Z102 1)⟩,(R u82 Z1007 82),(R u34 Z1922 34),(R u60 Z3085 60)⟩,⟨⟨Z386,(R Z4092 u51 51),Z386,Z386⟩,Z1187,(R (R Z2217 u111 111) u123 123),Z3524⟩,⟨Z658,(R u60 Z1412 60),Z2376,Z3803⟩,⟨Z805,(R u128 Z1652 128),(R (R Z2748 u119 119) u125 125),(R Z3934 u51 51)⟩⟩,⟨⟨⟨Z186,Z4033,Z186,Z186⟩,Z1051,(R (R (R u39 Z1984 39) u47 47) u55 55),(R u128 (R u127 Z3292 127) 128)⟩,⟨⟨(R u1 Z421 1),(R (R Z4121 u43 43) u57 57),(R u1 Z421 1),(R u1 Z421 1)⟩,Z1215,Z2258,Z3596⟩,⟨Z706,(R (R Z1473 u31 31) u61 61),(R u128 Z2478 128),Z3858⟩,⟨Z821,(R u98 Z1732 98),Z2788,Z3952⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4051,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u18 Z1081 18),Z2056,Z3337⟩,⟨⟨Z605,(R Z4141 u51 51),Z605,Z605⟩,(R Z1282 u73 73),(R (R Z2325 u111 111) u125 125),Z3651⟩,⟨(R (R Z747 u31 31) u47 47),Z1510,(R u98 (R u82 Z2583 82) 98),Z3899⟩,⟨(R u82 Z902 82),Z1799,(R (R Z2884 u55 55) u64 64),Z3971⟩⟩,⟨⟨⟨(R u39 Z318 39),Z4070,(R u39 Z318 39),(R u39 Z318 39)⟩,Z1126,(R u34 Z2119 34),Z3462⟩,⟨⟨Z622,(R Z4162 u57 57),Z622,Z622⟩,(R u82 Z1328 82),Z2356,Z3756⟩,⟨Z783,Z1548,Z2680,Z3917⟩,⟨Z952,(R u39 Z1866 39),(R (R Z2964 u123 123) u125 125),Z3991⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3998,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z963,Z1888,Z2997⟩,⟨⟨Z331,(R Z4076 u57 57),Z331,Z331⟩,(R (R Z1154 u31 31) u55 55),(R u98 Z2148 98),Z3488⟩,⟨Z633,Z1337,Z2362,Z3762⟩,⟨Z788,Z1623,(R Z2699 u124 124),Z3922⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4020,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u82 Z1012 82),(R u98 Z1938 98),(R (R Z3199 u61 61) u64 64)⟩,⟨⟨Z398,(R Z4097 u57 57),Z398,Z398⟩,Z1197,(R (R (R Z2222 u75 75) u111 111) u123 123),Z3540⟩,⟨(R Z666 u73 73),Z1426,Z2381,Z3816⟩,⟨Z810,(R u34 (R u1 Z1668 1) 34),Z2757,Z3940⟩⟩,⟨⟨⟨(R u1 Z205 1),(R (R Z4039 u27 27) u43 43),(R u1 Z205 1),(R u1 Z205 1)⟩,Z1059,(R u39 Z2019 39),(R u128 (R u127 Z3300 127) 128)⟩,⟨⟨Z497,(R Z4127 u51 51),Z497,Z497⟩,Z1225,Z2276,Z3617⟩,⟨Z715,(R (R Z1495 u95 95) u125 125),(R (R Z2512 u51 51) u57 57),Z3873⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1740 98),Z2800,(R Z3958 u57 57)⟩⟩,⟨⟨⟨Z281,Z4057,Z281,Z281⟩,(R u18 Z1095 18),(R Z2061 u103 103),Z3417⟩,⟨⟨Z611,Z4146,Z611,Z611⟩,(R u18 Z1293 18),Z2330,Z3686⟩,⟨(R (R Z772 u75 75) u111 111),Z1528,Z2636,Z3904⟩,⟨(R u82 Z910 82),(R u98 Z1827 98),(R u128 Z2902 128),Z3976⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4005 u51 51),(R u65 Z29 65),(R u65 Z29 65)⟩,(R u18 Z971 18),(R Z1901 u103 103),(R Z3017 u124 124)⟩,⟨⟨Z343,Z4083,Z343,Z343⟩,(R (R Z1177 u95 95) u119 119),(R u98 Z2157 98),Z3495⟩,⟨Z639,(R (R (R Z1390 u75 75) u95 95) u123 123),Z2367,Z3767⟩,⟨Z792,(R (R Z1631 u31 31) u64 64),(R (R Z2722 u55 55) u61 61),Z3926⟩⟩,⟨⟨⟨(R Z164 u2 2),Z4025,(R Z164 u2 2),(R Z164 u2 2)⟩,Z1027,(R u98 Z1948 98),(R u128 Z3215 128)⟩,⟨⟨Z403,(R Z4114 u43 43),Z403,Z403⟩,Z1202,(R u60 Z2240 60),Z3553⟩,⟨Z671,(R Z1442 u124 124),(R (R Z2456 u47 47) u64 64),Z3827⟩,⟨Z814,(R u98 (R u65 Z1694 65) 98),Z2776,(R Z3944 u27 27)⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z4043 u27 27),(R u65 Z225 65),(R u65 Z225 65)⟩,Z1069,Z2028,Z3319⟩,⟨⟨Z513,Z4132,Z513,Z513⟩,Z1234,(R (R Z2300 u47 47) u61 61),Z3632⟩,⟨Z719,Z1500,Z2539,Z3878⟩,⟨(R u82 (R u65 Z862 65) 82),(R (R Z1770 u43 43) u51 51),Z2859,Z3963⟩⟩,⟨⟨⟨(R Z294 u66 66),Z4061,(R Z294 u66 66),(R Z294 u66 66)⟩,(R u82 Z1109 82),Z2091,Z3439⟩,⟨⟨(R Z615 u75 75),(R Z4153 u51 51),(R Z615 u75 75),(R Z615 u75 75)⟩,(R u18 Z1305 18),Z2335,Z3704⟩,⟨(R (R (R Z776 u75 75) u95 95) u111 111),Z1534,(R (R Z2645 u119 119) u123 123),Z3909⟩,⟨Z917,(R u98 Z1837 98),Z2946,Z3981⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4009,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u82 Z998 82),(R u34 Z1910 34),(R u60 (R u59 Z3079 59) 60)⟩,⟨⟨Z378,Z4088,Z378,Z378⟩,Z1182,(R u98 Z2163 98),Z3505⟩,⟨Z652,Z1406,Z2371,Z3799⟩,⟨Z796,(R u128 Z1648 128),Z2736,Z3931⟩⟩,⟨⟨⟨Z176,Z4029,Z176,Z176⟩,Z1043,(R (R (R u39 Z1979 39) u47 47) u55 55),(R u128 Z3219 128)⟩,⟨⟨(R u1 Z415 1),(R (R Z4118 u43 43) u51 51),(R u1 Z415 1),(R u1 Z415 1)⟩,Z1212,Z2253,Z3591⟩,⟨Z702,(R (R Z1469 u31 31) u61 61),(R u128 Z2473 128),Z3832⟩,⟨Z818,(R u34 (R Z1729 u2 2) 34),Z2782,Z3948⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R Z4047 u27 27) u57 57),(R u65 Z232 65),(R u65 Z232 65)⟩,Z1075,Z2053,Z3327⟩,⟨⟨Z581,Z4137,Z581,Z581⟩,Z1265,Z2311,Z3641⟩,⟨Z723,Z1504,(R u34 (R u18 Z2560 18) 34),Z3896⟩,⟨(R u18 Z894 18),Z1792,(R (R Z2880 u55 55) u64 64),Z3967⟩⟩,⟨⟨⟨(R u39 Z309 39),Z4066,(R u39 Z309 39),(R u39 Z309 39)⟩,(R u82 Z1119 82),(R Z2112 u73 73),Z3456⟩,⟨⟨Z619,Z4158,Z619,Z619⟩,(R u82 Z1322 82),Z2343,Z3738⟩,⟨Z780,Z1540,(R u60 Z2665 60),Z3913⟩,⟨Z949,(R u98 Z1841 98),(R (R Z2959 u123 123) u125 125),Z3985⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4016,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u82 Z1008 82),(R u34 Z1924 34),(R u60 Z3091 60)⟩,⟨⟨Z389,Z4093,Z389,Z389⟩,Z1189,(R (R Z2218 u75 75) u111 111),Z3525⟩,⟨Z659,(R u60 Z1413 60),Z2377,Z3806⟩,⟨Z806,(R Z1653 u95 95),(R (R Z2750 u119 119) u125 125),Z3935⟩⟩,⟨⟨⟨(R Z190 u66 66),(R Z4034 u27 27),(R Z190 u66 66),(R Z190 u66 66)⟩,Z1052,Z2011,(R u128 (R u127 Z3293 127) 128)⟩,⟨⟨(R u1 Z423 1),(R Z4123 u43 43),(R u1 Z423 1),(R u1 Z423 1)⟩,Z1216,Z2262,Z3613⟩,⟨Z707,Z1478,(R u128 Z2480 128),Z3860⟩,⟨Z826,(R u98 Z1735 98),Z2789,Z3954⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4052,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u18 Z1083 18),Z2057,Z3339⟩,⟨⟨Z606,(R Z4142 u51 51),Z606,Z606⟩,(R Z1285 u73 73),(R (R Z2326 u111 111) u125 125),Z3670⟩,⟨(R (R Z748 u31 31) u47 47),Z1513,(R u98 (R u82 Z2586 82) 98),Z3900⟩,⟨(R u82 Z903 82),(R u34 Z1802 34),(R u128 Z2896 128),Z3972⟩⟩,⟨⟨⟨(R u39 Z319 39),Z4072,(R u39 Z319 39),(R u39 Z319 39)⟩,Z1129,(R u34 Z2125 34),Z3463⟩,⟨⟨Z628,Z4164,Z628,Z628⟩,(R u82 Z1329 82),Z2357,Z3758⟩,⟨Z784,Z1551,Z2683,Z3918⟩,⟨Z953,(R u39 Z1868 39),Z2965,Z3992⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4000,(R u65 Z24 65),(R u65 Z24 65)⟩,Z964,Z1898,Z2998⟩,⟨⟨Z332,Z4078,Z332,Z332⟩,(R (R Z1155 u31 31) u55 55),(R u98 Z2151 98),Z3489⟩,⟨Z634,Z1369,Z2363,Z3763⟩,⟨Z789,(R (R Z1628 u31 31) u64 64),Z2700,(R Z3923 u27 27)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4021,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1021,(R u98 Z1942 98),(R (R Z3200 u61 61) u64 64)⟩,⟨⟨Z400,(R Z4098 u57 57),Z400,Z400⟩,Z1198,Z2223,Z3542⟩,⟨(R Z667 u73 73),Z1428,Z2435,Z3817⟩,⟨Z811,(R u34 (R u1 Z1669 1) 34),Z2762,Z3941⟩⟩,⟨⟨⟨(R u1 Z211 1),(R Z4040 u27 27),(R u1 Z211 1),(R u1 Z211 1)⟩,Z1063,(R u39 Z2020 39),(R u128 (R Z3316 u124 124) 128)⟩,⟨⟨Z498,Z4128,Z498,Z498⟩,Z1227,(R (R Z2297 u47 47) u61 61),Z3618⟩,⟨Z716,(R (R Z1496 u95 95) u125 125),Z2525,Z3874⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1742 98),Z2801,Z3960⟩⟩,⟨⟨⟨Z287,Z4058,Z287,Z287⟩,(R u82 Z1103 82),(R Z2062 u103 103),Z3422⟩,⟨⟨(R Z612 u75 75),(R Z4147 u57 57),(R Z612 u75 75),(R Z612 u75 75)⟩,(R u18 Z1299 18),Z2331,Z3688⟩,⟨(R (R (R Z773 u75 75) u95 95) u111 111),Z1529,(R (R Z2641 u119 119) u123 123),Z3905⟩,⟨(R u82 Z912 82),(R u98 Z1828 98),(R u128 Z2903 128),Z3977⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4006 u51 51),(R u65 Z30 65),(R u65 Z30 65)⟩,(R u18 Z972 18),(R Z1904 u103 103),(R u60 (R u59 Z3073 59) 60)⟩,⟨⟨(R Z348 u103 103),Z4084,(R Z348 u103 103),(R Z348 u103 103)⟩,(R (R Z1179 u95 95) u119 119),(R u98 Z2158 98),Z3496⟩,⟨Z646,(R (R (R Z1392 u75 75) u95 95) u123 123),Z2368,Z3769⟩,⟨Z793,(R Z1632 u64 64),(R (R Z2724 u55 55) u61 61),Z3927⟩⟩,⟨⟨⟨Z172,Z4026,Z172,Z172⟩,Z1032,(R u98 Z1949 98),(R u128 Z3216 128)⟩,⟨⟨Z404,(R Z4115 u43 43),Z404,Z404⟩,Z1205,Z2241,Z3560⟩,⟨Z694,(R Z1446 u124 124),(R (R Z2458 u47 47) u64 64),Z3829⟩,⟨Z815,(R u98 (R u65 Z1695 65) 98),Z2778,Z3945⟩⟩,⟨⟨⟨(R u65 Z226 65),(R (R Z4044 u27 27) u51 51),(R u65 Z226 65),(R u65 Z226 65)⟩,Z1070,Z2031,Z3321⟩,⟨⟨Z517,Z4134,Z517,Z517⟩,Z1235,(R (R Z2302 u47 47) u61 61),Z3633⟩,⟨Z720,Z1501,Z2541,Z3879⟩,⟨(R u82 (R u65 Z864 65) 82),Z1780,Z2871,(R Z3964 u27 27)⟩⟩,⟨⟨⟨Z300,(R Z4062 u57 57),Z300,Z300⟩,(R u82 Z1113 82),Z2093,Z3445⟩,⟨⟨(R Z616 u75 75),(R Z4154 u51 51),(R Z616 u75 75),(R Z616 u75 75)⟩,Z1311,Z2339,Z3706⟩,⟨Z777,Z1535,(R (R Z2646 u119 119) u123 123),Z3910⟩,⟨Z923,(R u98 Z1838 98),Z2947,Z3982⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4010,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u82 Z999 82),(R u34 Z1916 34),(R u60 (R u59 Z3080 59) 60)⟩,⟨⟨Z380,Z4090,Z380,Z380⟩,Z1184,Z2166,Z3506⟩,⟨Z653,(R u60 Z1407 60),Z2374,Z3800⟩,⟨Z797,(R u128 Z1650 128),Z2745,Z3932⟩⟩,⟨⟨⟨Z184,Z4030,Z184,Z184⟩,Z1044,(R (R (R u39 Z1982 39) u47 47) u55 55),Z3222⟩,⟨⟨(R u1 Z417 1),(R Z4119 u43 43),(R u1 Z417 1),(R u1 Z417 1)⟩,Z1213,Z2254,Z3594⟩,⟨Z703,(R (R Z1470 u31 31) u61 61),(R u128 Z2475 128),Z3842⟩,⟨Z819,(R u98 Z1730 98),Z2783,(R Z3950 u43 43)⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z4049 u27 27),(R u65 Z233 65),(R u65 Z233 65)⟩,Z1076,Z2054,Z3328⟩,⟨⟨Z591,(R Z4138 u57 57),Z591,Z591⟩,Z1268,Z2320,Z3642⟩,⟨Z724,Z1507,(R u34 (R u18 Z2561 18) 34),Z3897⟩,⟨(R u18 (R Z900 u2 2) 18),(R Z1794 u103 103),(R (R Z2881 u55 55) u64 64),Z3968⟩⟩,⟨⟨⟨(R u39 Z310 39),(R Z4068 u43 43),(R u39 Z310 39),(R u39 Z310 39)⟩,(R u82 Z1120 82),(R Z2115 u73 73),Z3458⟩,⟨⟨Z620,(R Z4159 u57 57),Z620,Z620⟩,(R u82 Z1323 82),Z2344,Z3739⟩,⟨Z781,Z1545,(R Z2670 u51 51),Z3914⟩,⟨Z950,Z1850,(R (R Z2960 u123 123) u125 125),Z3986⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),(R Z4017 u27 27),(R u65 Z115 65),(R u65 Z115 65)⟩,(R u82 Z1009 82),(R u98 Z1932 98),(R (R u60 Z3097 60) u64 64)⟩,⟨⟨Z391,Z4094,Z391,Z391⟩,Z1190,(R (R (R Z2219 u75 75) u111 111) u123 123),Z3536⟩,⟨Z660,Z1421,Z2378,Z3808⟩,⟨Z807,Z1659,(R (R Z2752 u119 119) u125 125),Z3936⟩⟩,⟨⟨⟨(R Z191 u66 66),(R Z4035 u27 27),(R Z191 u66 66),(R Z191 u66 66)⟩,Z1053,(R u39 Z2013 39),(R u128 (R u127 Z3294 127) 128)⟩,⟨⟨(R u1 Z424 1),Z4124,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1218,Z2267,Z3614⟩,⟨Z712,Z1479,(R Z2483 u111 111),Z3861⟩,⟨Z828,(R u98 Z1736 98),Z2793,(R Z3955 u51 51)⟩⟩,⟨⟨⟨Z244,(R Z4054 u43 43),Z244,Z244⟩,(R u18 Z1087 18),(R Z2058 u103 103),Z3341⟩,⟨⟨Z607,Z4143,Z607,Z607⟩,(R Z1286 u73 73),(R Z2327 u125 125),Z3680⟩,⟨(R (R Z749 u31 31) u47 47),Z1515,(R u98 (R u82 Z2587 82) 98),(R Z3901 u27 27)⟩,⟨(R u82 Z906 82),(R u34 Z1803 34),Z2897,Z3973⟩⟩,⟨⟨⟨(R u39 Z320 39),(R Z4073 u51 51),(R u39 Z320 39),(R u39 Z320 39)⟩,Z1132,(R u34 Z2132 34),Z3464⟩,⟨⟨Z630,(R Z4166 u57 57),Z630,Z630⟩,(R u82 Z1331 82),Z2358,Z3759⟩,⟨Z785,Z1552,(R Z2694 u124 124),Z3919⟩,⟨Z960,Z1877,(R u60 Z2977 60),(R Z3995 u43 43)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
