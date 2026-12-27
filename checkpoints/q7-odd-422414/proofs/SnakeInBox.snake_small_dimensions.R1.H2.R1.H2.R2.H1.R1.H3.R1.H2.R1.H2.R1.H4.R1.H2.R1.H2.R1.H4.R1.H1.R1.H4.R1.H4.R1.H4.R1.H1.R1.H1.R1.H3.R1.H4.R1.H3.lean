import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1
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
private def s2576238 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 1876035) (lf 155655) (lf 155655)) (lf 1035923583015338118) (lf 14832803989) (lf 3490079)) (node (lf 1171471) (lf 62126769446929) (lf 139103053766813) (lf 3490139)) (node (lf 10256777027746147745798) (lf 1728707) (lf 59930564976683) (lf 15369109520)) (node (lf 1288047087694594062) (lf 14027432139) (lf 16980549875) (lf 1597603))) (node (node (node (lf 2617368583) (lf 126458199326806) (lf 2617368583) (lf 2617368583)) (lf 129204227498123) (lf 118761685827734) (lf 3326251)) (node (lf 96217938911367) (lf 7852171315) (lf 1585320401323032608) (lf 3309929)) (node (lf 32437673631771) (lf 1026937276964864194) (lf 139104396091627) (lf 14630469656)) (node (lf 53328528793629) (lf 6510223437) (lf 2072763) (lf 16241680498))) (node (node (node (lf 13745036271623) (lf 128657893703776) (lf 13745036271623) (lf 13745036271623)) (lf 12685025453) (lf 1794139) (lf 3375425)) (node (lf 7674638256168252850316) (lf 12550824107) (lf 827491) (lf 3391859)) (node (lf 102814874558611) (lf 7047094345) (lf 1657386792527921200) (lf 119857237147676)) (node (lf 88521357631633) (lf 132505178546321) (lf 16980484317) (lf 138550143057966))) (node (node (node (lf 10403029131) (lf 138553901154406) (lf 10403029131) (lf 10403029131)) (lf 96768768688294) (lf 68725718605909) (lf 3424585)) (node (lf 10403111059) (lf 139100905906333) (lf 128108608413863) (lf 3473789)) (node (lf 1286173) (lf 7181393995) (lf 7718330419) (lf 123155906297886)) (node (lf 368675) (lf 133605092909203) (lf 3375377) (lf 14362001472)))) (node (node (node (node (lf 1204359) (lf 15704342595) (lf 1204359) (lf 1204359)) (lf 7046832169) (lf 5973401683) (lf 3227941)) (node (lf 2080514063) (lf 132503030833297) (lf 123709890863261) (lf 3375457)) (node (lf 10671546503) (lf 696387) (lf 1630361895557480490) (lf 133050571571216)) (node (lf 88521357615247) (lf 14832771277) (lf 942183) (lf 14631067738))) (node (node (node (lf 4765048839) (lf 138552827412566) (lf 4765048839) (lf 4765048839)) (lf 8633913990596238000266) (lf 53332287348761) (lf 3506479)) (node (lf 1187857) (lf 1466535) (lf 123709890896033) (lf 3457387)) (node (lf 32437673615379) (lf 6912794631) (lf 130307900154029) (lf 15704342552)) (node (lf 35736342749201) (lf 5436416017) (lf 1925339) (lf 11677466670))) (node (node (node (lf 40134926082057) (lf 15435874405) (lf 40134926082057) (lf 40134926082057)) (lf 15906349229) (lf 1558296054712647706) (lf 3522881)) (node (lf 1812111379) (lf 1548349) (lf 1876195) (lf 3342709)) (node (lf 120409073885339) (lf 14027399367) (lf 132506789224625) (lf 128653330300956)) (node (lf 88521290514576) (lf 1080978823225868432) (lf 3195139) (lf 117660227125306))) (node (node (node (lf 11476885643) (lf 133057014022256) (lf 11476885643) (lf 11476885643)) (lf 1450033) (lf 68725987057741) (lf 3408207)) (node (lf 14161240211) (lf 175926223011888) (lf 127558852591782) (lf 9663873040)) (node (lf 85837127663781805736230924) (lf 99740291233316286277107722) (lf 16443662547) (lf 128653464518686)) (node (lf 434221) (lf 1744981) (lf 3211543) (lf 1876032)))) (node (node (node (node (lf 1335435) (lf 16241279043) (lf 1335435) (lf 1335435)) (lf 58827026554891) (lf 5839151127) (lf 3162407)) (node (lf 3154239495) (lf 1466419) (lf 9298167940976811344076) (lf 3490145)) (node (lf 963857191810515078) (lf 1679555) (lf 68727060930667) (lf 286744)) (node (lf 87971601793174) (lf 14832738445) (lf 16443580633) (lf 1876131))) (node (node (node (lf 10134610055) (lf 126458467762266) (lf 10134610055) (lf 10134610055)) (lf 7315234859) (lf 123709622509781) (lf 3326259)) (node (lf 88520417992845) (lf 1531963) (lf 123709555343520) (lf 3309933)) (node (lf 50031738740763) (lf 127008023044231) (lf 139104127393965) (lf 86871887822876)) (node (lf 35736342732825) (lf 62128917192781) (lf 2072701) (lf 119858445107246))) (node (node (node (lf 1138699) (lf 16108003440) (lf 1138699) (lf 1138699)) (lf 26941189349391) (lf 121510733439131) (lf 3227973)) (node (lf 3422773267) (lf 68723570860085) (lf 1892455) (lf 3309943)) (node (lf 120407194820747) (lf 14564335817) (lf 132506722107568) (lf 10940039198)) (node (lf 319523) (lf 63228026216531) (lf 3326211) (lf 15369453626))) (node (node (lf 86321394720907) (lf 62125695688745) (lf 123709890978005) (lf 3162451)) (node (lf 29139004497941) (lf 1441187618913386528) (lf 62129453998121) (lf 95667175669776)) (node (lf 8117288054694580748428) (lf 1679437) (lf 16309182643) (lf 11677319203)) (node (lf 15302230178) (lf 7852433429) (lf 3522841) (lf 16241279040)))) (node (node (node (node (lf 873787397950750854) (lf 119861129461846) (lf 873787397950750854) (lf 873787397950750854)) (lf 102816082665643) (lf 118211661586583) (lf 3162411)) (node (lf 87420906365063) (lf 16308986035) (lf 1843297) (lf 3309923)) (node (lf 10330573015638421438472) (lf 1876169) (lf 68727060930605) (lf 524312)) (node (lf 1318945) (lf 183623811153934) (lf 16376463576) (lf 15704809578))) (node (node (node (lf 13355901063) (lf 138553095848026) (lf 13355901063) (lf 13355901063)) (lf 11879686315) (lf 14564384969) (lf 3522875)) (node (lf 114910844690577) (lf 1414163272303001626) (lf 133606435250403) (lf 3457393)) (node (lf 87421711769747) (lf 5973286983) (lf 9298226494919463764140) (lf 10469507100)) (node (lf 35736342700049) (lf 123709085556881) (lf 1711436585662906428) (lf 126455514972206))) (node (node (node (lf 2885902347) (lf 16913309820) (lf 2885902347) (lf 2885902347)) (lf 1360112928808026126) (lf 53332555817045) (lf 3162439)) (node (lf 10134659219) (lf 68723839311917) (lf 6913024071) (lf 3219847)) (node (lf 8043492070650799079562) (lf 15638012041) (lf 7852679251) (lf 10603749406)) (node (lf 1368227) (lf 133605092925651) (lf 3547567) (lf 133053390143546))) (node (node (lf 95118293082253) (lf 35737416605713) (lf 139103053766869) (lf 3277145)) (node (lf 17044108140563) (lf 680003) (lf 15638257865) (lf 13087408144)) (node (lf 8117414157133615890572) (lf 6241787981) (lf 68727329415253) (lf 524323)) (node (lf 11745419399) (lf 14295916693) (lf 3359007) (lf 14630469699))))) (node (node (node (node (node (lf 548871) (lf 1876163) (lf 548871) (lf 548871)) (lf 3288670247) (lf 16443416725) (lf 3522847)) (node (lf 1140973579) (lf 97318524526737) (lf 139103322218709) (lf 3539291)) (node (lf 10671546515) (lf 1859779) (lf 1630362445917470794) (lf 126453501706256)) (node (lf 1288047087694561294) (lf 14832738507) (lf 16443662549) (lf 14362001443))) (node (node (node (lf 4764852231) (lf 128657222615126) (lf 4764852231) (lf 4764852231)) (lf 102816082649227) (lf 118211594469526) (lf 3359023)) (node (lf 711647915559436422) (lf 4094074901) (lf 1585320401054597152) (lf 3342697)) (node (lf 50029859676187) (lf 1630279) (lf 132507057873101) (lf 15033171992)) (node (lf 18144022437905) (lf 7583965261) (lf 1990891) (lf 16912449571))) (node (node (node (lf 40133852209159) (lf 131956428636256) (lf 40133852209159) (lf 40133852209159)) (lf 11879686285) (lf 51133398212635) (lf 3408193)) (node (lf 7674638256168252850312) (lf 12550824091) (lf 860261) (lf 3228021)) (node (lf 120407060603027) (lf 7047159881) (lf 1657386792527724592) (lf 123155772080156)) (node (lf 123705863954589) (lf 132506252353681) (lf 1139544861982818492) (lf 12482773050))) (node (node (node (lf 10403045515) (lf 131957099724906) (lf 10403045515) (lf 10403045515)) (lf 96768768688270) (lf 68725718605901) (lf 3195211)) (node (lf 12013723795) (lf 103916332482716) (lf 127558852821190) (lf 3506557)) (node (lf 51131384569883) (lf 6107521035) (lf 7718199347) (lf 10604027934)) (node (lf 434211) (lf 8929206034056162730178) (lf 3457297) (lf 14630469696)))) (node (node (node (node (lf 1335431) (lf 15705071722) (lf 1335431) (lf 1335431)) (lf 1400875) (lf 5973401671) (lf 3260709)) (node (lf 3154255887) (lf 97318457409680) (lf 139103322218653) (lf 3408225)) (node (lf 118208171532423) (lf 696393) (lf 15772442795) (lf 138548129792016)) (node (lf 88521357582479) (lf 15906513101) (lf 942167) (lf 15033172003))) (node (node (node (lf 9597689991) (lf 123159932829786) (lf 9597689991) (lf 9597689991)) (lf 8633913991695749628042) (lf 53332287332377) (lf 3522863)) (node (lf 44531361898509) (lf 1466519) (lf 123709823844560) (lf 3506539)) (node (lf 50029859659795) (lf 98531217821732469624815622) (lf 139104396091597) (lf 16107044888)) (node (lf 53328528793617) (lf 7584096337) (lf 1925307) (lf 11677491246))) (node (node (node (lf 9740205152083120300038) (lf 15436914790) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 15906218125) (lf 1558296054712582170) (lf 3547567)) (node (lf 1812127763) (lf 35738222026805) (lf 1908965) (lf 3211639)) (node (lf 102815008776339) (lf 14564270279) (lf 132506990739664) (lf 131951865233436)) (node (lf 123156108132508) (lf 1728595) (lf 3227907) (lf 119859250413626))) (node (node (node (lf 13624500363) (lf 138554572243056) (lf 13624500363) (lf 13624500363)) (lf 35737416622125) (lf 53332555702301) (lf 3457359)) (node (lf 14161436819) (lf 175926223011872) (lf 127008761233574) (lf 85771570872336)) (node (lf 121506840682651) (lf 120410282221707) (lf 134706483716307) (lf 131951999451166)) (node (lf 10773348927599370633250) (lf 7852433491) (lf 3277079) (lf 15435874368)))) (node (node (node (node (lf 1597579) (lf 16241942642) (lf 1597579) (lf 1597579)) (lf 90067113590792198824411146) (lf 5839052823) (lf 3211559)) (node (lf 3154370575) (lf 63225878437907) (lf 9298167940976811344028) (lf 3514795)) (node (lf 48929945346057) (lf 1745091) (lf 62129722712141) (lf 1335320)) (node (lf 87971601793166) (lf 15906480269) (lf 2007273) (lf 15435874339))) (node (node (node (lf 11208351879) (lf 128657491050586) (lf 11208351879) (lf 11208351879)) (lf 4094042157) (lf 14564384981) (lf 3359035)) (node (lf 97317584773263) (lf 33539064422427) (lf 1013430876934635680) (lf 3285391)) (node (lf 50031738707987) (lf 963880284776317062) (lf 9298240007368016167116) (lf 10940022812)) (node (lf 53328528777241) (lf 62128917192777) (lf 68726792364093) (lf 123156980039726))) (node (node (node (lf 1812062219) (lf 16241279077) (lf 1812062219) (lf 1812062219)) (lf 1360113478899417126) (lf 14698569883) (lf 3260741)) (node (lf 5570256915) (lf 68723570860077) (lf 7047274595) (lf 3342711)) (node (lf 120409073901723) (lf 15638077641) (lf 1085497268139327664) (lf 95668115193886)) (node (lf 352291) (lf 63228026183699) (lf 3350935) (lf 126456320278586))) (node (node (lf 95117487743115) (lf 35737416622097) (lf 123709890977997) (lf 3277139)) (node (lf 10470203538) (lf 1597507) (lf 13282128667113555558440) (lf 102264245534736)) (node (lf 8117414157133615939732) (lf 5436448843) (lf 133605898215603) (lf 11678277678)) (node (lf 1368103) (lf 14564368595) (lf 3244315) (lf 16912449600)))) (node (node (node (node (lf 1105927) (lf 123159664394326) (lf 1105927) (lf 1105927)) (lf 96218878664843) (lf 118761685926086) (lf 3195179)) (node (lf 96216999387271) (lf 16308920467) (lf 53332555800657) (lf 3342691)) (node (lf 1269787) (lf 1745101) (lf 110016382146554406048989228) (lf 548888)) (node (lf 18144022470681) (lf 183623811121166) (lf 2072819) (lf 16107044899))) (node (node (node (lf 13356032135) (lf 15033213024) (lf 13356032135) (lf 13356032135)) (lf 12684992683) (lf 15101272277) (lf 3277117)) (node (lf 6493974569610265067656) (lf 1414163272302936090) (lf 8634112179769926238370) (lf 3482023)) (node (lf 87421711769739) (lf 7047028807) (lf 9298240007367613317292) (lf 10469531676)) (node (lf 53328528744465) (lf 132505178579089) (lf 1711436585126035516) (lf 128654538260526))) (node (node (node (lf 5033385995) (lf 128658296356966) (lf 5033385995) (lf 5033385995)) (lf 97318524477583) (lf 53332555817037) (lf 3211591)) (node (lf 10403094675) (lf 68723839311901) (lf 6912794663) (lf 3375485)) (node (lf 8043618172539944263826) (lf 8560262142083443769480) (lf 7852679219) (lf 13087522846)) (node (lf 1400995) (lf 118211795902611) (lf 3383707) (lf 138550948364346))) (node (node (lf 112710479126669) (lf 62126769446957) (lf 121510733455517) (lf 3359067)) (node (lf 17044108140551) (lf 811075) (lf 16175145161) (lf 117657408552976)) (node (lf 1302559) (lf 7315529805) (lf 68727329415221) (lf 1335360)) (node (lf 15503581351) (lf 14832836821) (lf 3408159) (lf 14631329882))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 15435874371) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 7046766631) (lf 9003002018649834406036) (lf 3178789)) (node (lf 1140973575) (lf 132503030849709) (lf 123709890928797) (lf 3244381)) (node (lf 118208171532435) (lf 598083) (lf 1630362445917470762) (lf 128652524994576)) (node (lf 1288046537603203086) (lf 15906480331) (lf 16980549845) (lf 14362632278))) (node (node (node (lf 2617434119) (lf 131955757547606) (lf 2617434119) (lf 2617434119)) (lf 129205167055019) (lf 1777753) (lf 3408175)) (node (lf 783705509597364358) (lf 7852236853) (lf 12986944727638820388896) (lf 3359083)) (node (lf 50029725442067) (lf 6912811079) (lf 132507057873069) (lf 1875992)) (node (lf 35736342749209) (lf 6510223433) (lf 1990875) (lf 16912769148))) (node (node (node (lf 22541666230281) (lf 133055940280416) (lf 22541666230281) (lf 22541666230281)) (lf 15906250925) (lf 50033349713947) (lf 3473729)) (node (lf 7674638256168252833928) (lf 12550758555) (lf 893029) (lf 3277173)) (node (lf 102814874558603) (lf 5973286921) (lf 1657386792259289136) (lf 15369207836)) (node (lf 123705863954577) (lf 1080987069898653896) (lf 3162371) (lf 12482797626))) (node (node (node (lf 11476787339) (lf 133056611369066) (lf 11476787339) (lf 11476787339)) (lf 96768768655502) (lf 68725718605853) (lf 3342667)) (node (lf 14161207443) (lf 138551150198956) (lf 127558852821158) (lf 3539325)) (node (lf 85837127663781805736280084) (lf 7181262859) (lf 13651113095330339110962) (lf 15369224222)) (node (lf 368681) (lf 8043744303020015894674) (lf 3490065) (lf 15033172032)))) (node (node (node (node (lf 1597575) (lf 16107044931) (lf 1597575) (lf 1597575)) (lf 58827026571307) (lf 5973401623) (lf 3309861)) (node (lf 2080497675) (lf 131953275027600) (lf 139103053717661) (lf 3440993)) (node (lf 14429708439) (lf 11953940565911115726914) (lf 1062978719843958954) (lf 10469212184)) (node (lf 87421577519247) (lf 14027432077) (lf 843863) (lf 15033720928))) (node (node (node (lf 11208302727) (lf 14630559834) (lf 11208302727) (lf 11208302727)) (lf 1417261) (lf 53332287234073) (lf 3162419)) (node (lf 44533509398541) (lf 1368215) (lf 123709823844512) (lf 3539307)) (node (lf 32437673615371) (lf 127008023060679) (lf 139104396091565) (lf 16241279000)) (node (lf 53330676293663) (lf 6510223377) (lf 1794235) (lf 13087653934))) (node (node (node (lf 13422895238) (lf 15705350250) (lf 13422895238) (lf 13422895238)) (lf 8707709976289488486540) (lf 1558295504352788506) (lf 3178821)) (node (lf 3422740499) (lf 35738222026781) (lf 1941733) (lf 3252619)) (node (lf 120407194820755) (lf 15638012103) (lf 132506990739632) (lf 133051376877596)) (node (lf 123156108132496) (lf 50033618231379) (lf 3260675) (lf 123157785346106))) (node (node (node (lf 7453250302387237781643) (lf 138554706460786) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 62125695688749) (lf 68725987057693) (lf 3490127)) (node (lf 15944596496403) (lf 1441187618913386528) (lf 1908841) (lf 86871082516496)) (node (lf 103914654638221) (lf 981896882577490058) (lf 134706483716275) (lf 133051511095326)) (node (lf 1417379) (lf 6241853525) (lf 3375385) (lf 15704342592)))) (node (node (node (node (lf 1335443) (lf 16912449603) (lf 1335443) (lf 1335443)) (lf 90068884478223274941366282) (lf 119311441748167) (lf 3309863)) (node (lf 87420906365067) (lf 11289920812058490978322) (lf 9298167940976811278492) (lf 3539297)) (node (lf 10330573015638421454868) (lf 1679561) (lf 62129722712109) (lf 11677319192)) (node (lf 87971601760398) (lf 8707854109071898132620) (lf 2007257) (lf 15436374118))) (node (node (node (lf 13355835527) (lf 131956025983066) (lf 13355835527) (lf 13355835527)) (lf 7315365933) (lf 123709622509769) (lf 3391803)) (node (lf 114909770817679) (lf 32439015923739) (lf 1859683) (lf 3375473)) (node (lf 50031738707979) (lf 1035937878814244998) (lf 9298240007368016167084) (lf 95667980976156)) (node (lf 35736342732817) (lf 62128917192721) (lf 1711436585663037532) (lf 11677769774))) (node (node (node (lf 2885804043) (lf 16242221170) (lf 2885804043) (lf 2885804043)) (lf 1360113478899417102) (lf 990912328639266970) (lf 3293509)) (node (lf 5570453523) (lf 68723570860061) (lf 7047274567) (lf 3449251)) (node (lf 120409073868947) (lf 15638143177) (lf 1990771) (lf 102265185058846)) (node (lf 417827) (lf 102158438002440724053245970) (lf 3482023) (lf 128655343566906))) (node (node (lf 95118293049483) (lf 62126769446959) (lf 139103322218715) (lf 3342675)) (node (lf 14228299922) (lf 581699) (lf 16175145191) (lf 9664200720)) (node (lf 8117414157133615939724) (lf 6241755211) (lf 1099011914909499570) (lf 12482723875)) (node (lf 56628003266567) (lf 14832804051) (lf 3375389) (lf 14362001475)))) (node (node (node (node (lf 1006706695) (lf 14362124374) (lf 1006706695) (lf 1006706695)) (lf 129204361732267) (lf 118761685926038) (lf 3244331)) (node (lf 96217938927759) (lf 1089973376418857106) (lf 1585320401323098192) (lf 3178857)) (node (lf 17044376608787) (lf 1876173) (lf 110016824868412175078228012) (lf 1597464)) (node (lf 18144022470673) (lf 183623408467982) (lf 2072811) (lf 16107462768))) (node (node (node (lf 7305658333200028598407) (lf 15369764960) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 11611234445) (lf 15101272265) (lf 3326269)) (node (lf 7674566190327676371080) (lf 1414162721943142426) (lf 8929260084949279064226) (lf 3506545)) (node (lf 102815008792731) (lf 4899528713) (lf 1974385) (lf 13087506460)) (node (lf 53330676293657) (lf 132506252353737) (lf 16980549853) (lf 131953073193006))) (node (node (node (lf 5033517067) (lf 131956831289446) (lf 5033517067) (lf 5033517067)) (lf 96218744414351) (lf 68725987057755) (lf 3260743)) (node (lf 12013707411) (lf 95509714816837451367415836) (lf 128108608643271) (lf 3391869)) (node (lf 8043618172539944263818) (lf 1663051) (lf 64329148424243) (lf 117658348077086)) (node (lf 1466531) (lf 133605361377491) (lf 3178761) (lf 548928))) (node (node (lf 112711552868493) (lf 35737416572945) (lf 139103053766861) (lf 3391835)) (node (lf 47830836387863) (lf 1630403) (lf 1080992019110461640) (lf 119856431841296)) (node (lf 18144022454287) (lf 7315628109) (lf 13724904574675183108148) (lf 1597475)) (node (lf 127005338427527) (lf 14564368533) (lf 3440927) (lf 15033172035))))) (node (node (node (node (node (lf 1138823) (lf 15436636262) (lf 1138823) (lf 1138823)) (lf 3288670217) (lf 1761367) (lf 3195173)) (node (lf 25840603766799) (lf 132503030849681) (lf 139103322218701) (lf 3318163)) (node (lf 14429642899) (lf 630851) (lf 1630362445917274154) (lf 131951059927056)) (node (lf 88521357615255) (lf 13758980237) (lf 1135041812513980628) (lf 14630469667))) (node (node (node (lf 4764917767) (lf 133055269191766) (lf 4764917767) (lf 4764917767)) (lf 129204361715851) (lf 53332287348809) (lf 3457327)) (node (lf 783713206178758790) (lf 7852171285) (lf 123709890961617) (lf 3391851)) (node (lf 50031738724379) (lf 4899528711) (lf 139104127639725) (lf 15435874328)) (node (lf 53328528793625) (lf 7583965257) (lf 1990843) (lf 102266258800686))) (node (node (node (lf 40133852274697) (lf 138553498501216) (lf 40133852274697) (lf 40133852274697)) (lf 12684992653) (lf 1558296054712647754) (lf 3506497)) (node (lf 1204243) (lf 846779546229620890) (lf 958565) (lf 3309941)) (node (lf 120407060603019) (lf 99135754527527676485877768) (lf 132507057856721) (lf 126454307012636)) (node (lf 123705863938193) (lf 1008921229187940496) (lf 3187075) (lf 13087752250))) (node (node (node (lf 13624270987) (lf 138554169589866) (lf 13624270987) (lf 13624270987)) (lf 96218677297294) (lf 68725987057749) (lf 3359055)) (node (lf 12013756563) (lf 35738221944865) (lf 1044962122311188646) (lf 3383707)) (node (lf 85837127663781805736280076) (lf 58829979607051) (lf 16443662563) (lf 126454441230366)) (node (lf 434217) (lf 8929206032956583854226) (lf 3424531) (lf 827456)))) (node (node (node (node (lf 1204363) (lf 16107724912) (lf 1204363) (lf 1204363)) (lf 58827831894059) (lf 5839151175) (lf 3326245)) (node (lf 2080497671) (lf 131953275011216) (lf 139103053652125) (lf 3473761)) (node (lf 14429642887) (lf 1646787) (lf 1941613) (lf 10603446296)) (node (lf 720663361889681550) (lf 15906611405) (lf 205616325640278) (lf 1876003))) (node (node (node (lf 13355786375) (lf 15369715802) (lf 13355786375) (lf 13355786375)) (lf 3288703019) (lf 12691760790363645214744) (lf 3309875)) (node (lf 82209907429036952849072136) (lf 11946737814) (lf 123709823778976) (lf 3244397)) (node (lf 50029859659787) (lf 118210990497927) (lf 132507057627309) (lf 16912449560)) (node (lf 18143888220177) (lf 7583965201) (lf 1135040162709586106) (lf 117659421818926))) (node (node (node (lf 13422952585) (lf 16107044965) (lf 13422952585) (lf 13422952585)) (lf 1433647) (lf 14832853203) (lf 3195205)) (node (lf 5570224147) (lf 68723839311931) (lf 2007269) (lf 3277175)) (node (lf 102815008776331) (lf 13490512009) (lf 132506990543024) (lf 138548935098396)) (node (lf 123156108116112) (lf 63228026200147) (lf 3293443) (lf 12483076154))) (node (node (lf 9887797121270329483274) (lf 35737416622121) (lf 105181121517887267174711324) (lf 3539279)) (node (lf 29138736029715) (lf 175926222913568) (lf 62129454243913) (lf 10939924496)) (node (lf 6936696433977169445004) (lf 1053962173196812426) (lf 16309313715) (lf 138549069316126)) (node (lf 1876141) (lf 7852466261) (lf 3424537) (lf 16107044928)))) (node (node (node (node (lf 1597587) (lf 16913031292) (lf 1597587) (lf 1597587)) (lf 90068884532266470469812234) (lf 119311441748119) (lf 3326247)) (node (lf 96216999387275) (lf 12550824083) (lf 9298154428528259072156) (lf 3195235)) (node (lf 10330573015638421454856) (lf 1745097) (lf 68727060930637) (lf 12482723864)) (node (lf 87421510402190) (lf 183623811153990) (lf 1908953) (lf 15704342563))) (node (node (node (lf 11208417415) (lf 133055537627226) (lf 11208417415) (lf 11208417415)) (lf 7315234829) (lf 15101272279) (lf 3506491)) (node (lf 114910844559501) (lf 1414163272303001642) (lf 106994141352965631956762658) (lf 3408241)) (node (lf 85231410240267290920763402) (lf 1646665) (lf 8855504637150434525356) (lf 102265050841116)) (node (lf 53330676293661) (lf 132506252353741) (lf 1711436585663037500) (lf 15369355310))) (node (node (node (lf 5033287691) (lf 16912449637) (lf 5033287691) (lf 5033287691)) (lf 1360113478899384334) (lf 1810525) (lf 3342661)) (node (lf 82814444134824463330082835) (lf 68723839311925) (lf 7047274535) (lf 3187075)) (node (lf 120409073868939) (lf 14564270217) (lf 7852679267) (lf 10603724830)) (node (lf 811043) (lf 120410953392339) (lf 3514795) (lf 131953878499386))) (node (node (lf 112710479093899) (lf 62125695688721) (lf 123709890977949) (lf 3211609)) (node (lf 1237015) (lf 614467) (lf 132506789404873) (lf 9664225296)) (node (lf 8117414155484147122316) (lf 7315497035) (lf 2007157) (lf 12483584058)) (node (lf 10847144904496058220550) (lf 16443416787) (lf 3391773) (lf 14362894422)))) (node (node (node (node (lf 1543626759) (lf 15369683030) (lf 1543626759) (lf 1543626759)) (lf 102815948431499) (lf 972895731106496662) (lf 3309867)) (node (lf 96217938911371) (lf 4094074931) (lf 1585320401323098144) (lf 3211625)) (node (lf 17044376608779) (lf 1876181) (lf 110016824881924623227781164) (lf 14362001432)) (node (lf 35736342749213) (lf 1712209) (lf 2072795) (lf 16241279011))) (node (node (node (lf 1122313) (lf 126458870415456) (lf 1122313) (lf 1122313)) (lf 15906218155) (lf 1008925627905638600) (lf 3350935)) (node (lf 7674638247921714299016) (lf 12685107379) (lf 8929278099347788546210) (lf 3539313)) (node (lf 120407194837147) (lf 5973352521) (lf 1657386792527921232) (lf 117658213859356)) (node (lf 53330676293649) (lf 123709085524113) (lf 16980549821) (lf 133052584837166))) (node (node (node (lf 9597722763) (lf 133056342933606) (lf 9597722763) (lf 9597722763)) (lf 792729753094504590) (lf 53332555816989) (lf 3342663)) (node (lf 14161191059) (lf 103916399599773) (lf 128108608643239) (lf 3416479)) (node (lf 8043618171440365453450) (lf 6107537483) (lf 7718330451) (lf 119857371365406)) (node (lf 1859747) (lf 120410953375891) (lf 3326221) (lf 1597504))) (node (node (lf 112711552966797) (lf 62126769446953) (lf 121510733389981) (lf 3473755)) (node (lf 47830836371463) (lf 1663171) (lf 1925227) (lf 123154966773776)) (node (lf 1288047087694594070) (lf 7315496973) (lf 13724936101521842143284) (lf 1335363)) (node (lf 15503515783) (lf 16443482325) (lf 3473695) (lf 15033983072))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1ea2437c3dd0835 0x1bd2438c2770502 0x21c643886f104ea 0xc82439c3ab072d) (w 0x1b9c2fc487586a2 0x190243cc64110ef 0x21e4176487b8dce 0x21fe098817e90fb)) (q (w 0xbbc324c5d90c91 0xbbc2eb86469103 0x4c43e648838c02 0x221e3738622910b) (w 0x1f4a444c1ad0945 0x1a22445c8310262 0x223e0c1888d90ee 0x188a319c6e70c65))) (q (q (w 0x1b9c35a462390f6 0x224e2ec86029123 0x147432886cd0d5d 0x1a4c2f2451d861a) (w 0x89413345e58d7a 0x225e44386b4912b 0x1d2a44cc27505dd 0x17fa44dc83508be)) (q (w 0x1d2a44ec6270d76 0x6ec251489f859a 0x4c40c048a1876a 0x952452c1ad1147) (w 0x6a437f48a7841e 0x7140ca48a9835a 0x181436b862c9157 0x65a316c1eb052a)))) (q (q (q (w 0xb3c17448ad821a 0x15441c5854c915f 0xb6016804c9163 0x22ce1a483510841) (w 0x60245ac3490669 0x18cc32048b7913a 0xb3c17582b71173 0x7ec27248bb835a)) (q (w 0x1ea43f584f5117b 0x21e40c148bf8fde 0x1b7c34548c185da 0x1e1400c48c38dba) (w 0x176c36d48c58fee 0x23263498690918f 0x233625088cb8c8e 0x12c2335c6bb0cd5))) (q (q (w 0x1a4c33648cf877a 0xe6c468c6290cdb 0x223425048d384ae 0x1b7436f864291ab) (w 0x2366373867a91af 0x175c31b48db8d12 0x237e36f863491bb 0x237434048e18bf6)) (q (w 0x1fec3c4801891bb 0x238e46c86da8f13 0x23963d288170031 0x1dee3ef877b0031) (w 0x1e363c687ff0031 0x1dde3e387770031 0x183c18685d30cad 0x121c241832091cf))))) (q (q (q (q (w 0x23ae46582ec91d3 0x95c313c5d50c4d 0x3c0ad48ed8c8a 0x1e4400c415b82ba) (w 0x22442fc415d8642 0x18ae2ec862a8bf3 0xc823c8c1fb055d 0x1b7c36e48ef88fa)) (q (w 0x18062eb860091e3 0x175e2eb86910941 0x1e1640f878503e1 0x7c2479c64d0619) (w 0x183a3d2c8590f4a 0x64a2e9c1eb0ba6 0xf7c20e460f813e 0x7640ee82ae91eb))) (q (q (w 0x53c0a5878891ef 0x14ac2a548f982a6 0x23f604f819691f7 0xc0421148ff829e) (w 0x162c3f8490185fa 0x231c33349038fc2 0x241647682ec918f 0x1a24483c6e70ccd)) (q (w 0x19f2485c39b1213 0x13d4435490d8dbe 0x16042cc490f90c2 0x244633585fe8b03) (w 0x13d441049138736 0x244c0c14915904a 0x11cc0ad806c922f 0x7ec274415b8706)))) (q (q (q (w 0x246e0fd82669233 0x247616782cd0e9d 0x247e3e982cd0e8d 0x24863a682cd0fb1) (w 0x248e39a82db0f81 0x249617e830309d5 0x62493c8830305 0x62494c7730f5a)) (q (w 0x98a47bc90111ee 0x22740c1492b8446 0xa14458492d84ae 0x123c1708176925f) (w 0x24ce1ed841c9263 0x209a100c1d90401 0x1d1a49ac58d0b12 0x24de3e987670242))) (q (q (w 0x24e61a883550aa1 0x151449dc5d50d71 0x211c232882a927b 0xe2c29d493f8e86) (w 0x1b9c352453b899a 0x250e11c828e9283 0x251616a820f0575 0xbba4a3c27305dd)) (q (w 0x2244352494991da 0x253643d86a49297 0x624a7c8d705d5 0x14e24a8c10b020a) (w 0x22e415c4953899a 0x1b5c2e2495585d6 0x7ac002860512af 0x836106821112b3)))))) (q (q (q (q (q (w 0x153a360c6df0d81 0x83c12c495b84d2 0x95431182ec92bb 0x171c2e2800492bf) (w 0x171e35285068b8b 0x171a352c8f10d6d 0x5343c645c78bb6 0x258645c82ec8d6f)) (q (w 0x18924b1c2390451 0x18d631a89658dbe 0x18e245cc8b90575 0x132425e45d98bb2) (w 0x18cc36d44bd83be 0x199e44886668c73 0x175635c85d50c89 0x1aa223cc47911dd))) (q (q (w 0x83c28346b98d76 0x23be36f86a69123 0x9524b3c5d9056d 0x25943534897912e) (w 0x193436b86708d4f 0x1ef413987068ce3 0x25a6127827512cb 0x16ea4b2c87112c9)) (q (w 0x14442a1496b8a22 0x25be239832092db 0x108a4b8c2d50e71 0xc824b9c0370076) (w 0xe24459841d07f6 0x10c421a832092eb 0x25e60e184ae92ef 0x256a4bdc43d0641)))) (q (q (q (w 0xa44157497d8a1e 0x260610787c292ff 0x25ba4c1c5870b31 0x15dc2cc496f88e2) (w 0x13f42cc498589da 0x26261138266930f 0x39c4c5c201055d 0x624c6c1030322)) (q (w 0x16ea389c71d0e26 0x19322edc5db0db6 0x1936186800512ae 0x255e20e83f50959) (w 0x260a4c7c3bd0641 0x64a4c8c599099e 0xa641574993812a 0x12c41c484ac932b))) (q (q (w 0x239e47381ea932f 0x266625783510959 0x266e40c81270e7d 0x267604a81c50325) (w 0xcca25dc4c90975 0x23ac24f499f8696 0x124c18d849491d7 0x12561da84a28927)) (q (w 0x10724d0c6930d79 0x2405249a387ba 0xe241c880be934b 0x26a607e817e934f) (w 0x6024d5c6df0bf5 0xd8c32649ad91c2 0x238415d464d86be 0x26c609089a9135f))))) (q (q (q (q (w 0xbaa4d9c4370839 0x71c1e449b585b6 0xc6c18b84ab095a 0x14e61c78538936f) (w 0x12722edc5db0cf5 0x26e61d583991212 0x1324ddc5110a05 0x15421a7c02f069e)) (q (w 0x26ac33e49bd89ea 0x4c4225887f0cfb 0x25ee21d897a9357 0x112a4c7c3b7131d) (w 0x14e24dfc3610246 0x14e62a8854b048a 0x111c35486bb0cfd 0x168c1f346a98a12))) (q (q (w 0x223425149c18b52 0xeb44e2c1811387 0x4840bf49c78112 0x1ba40ce870c9393) (w 0x304015804c833b 0x1174225402b818a 0x273646d849e9397 0x21c417749cf8892)) (q (w 0x1a464d0869093a3 0x268627783b30a7d 0x64a4e9c3ab0a85 0xeac25049d5827e) (w 0x128c484839693af 0x270e4e1817e93b3 0x1eba4edc3ab0a7d 0x69c38a49dd8b1a)))) (q (q (q (w 0x195e32b830c93bf 0x16ea4f0c03b09c9 0x6f417589e391ae 0xe7c25049e5859e) (w 0x151e2a3859893cf 0x5fa4f4c3350835 0x19244da488d911a 0x14fa4f6c69513d7)) (q (w 0xe420e49ef873e 0x27b424f49f18836 0x27ce16a82b893db 0x27d63d7858d0f71) (w 0x27de29f86910939 0xeac43986670a7d 0x27a64f889e893f3 0x12aa4fdc437130d))) (q (q (w 0x236c25049fd886e 0x28061ec89dc93ff 0x280e1c7838b0955 0xc32502c3ab0939) (w 0x1a2c50246518ca2 0x16d236ec6dd0dbe 0xcca502c53f0d4a 0x281e27184e50076)) (q (w 0x13d42cc4a0989da 0x283634484a09417 0x1dcc4a889df0ea5 0x10dc4f447738f5a) (w 0x283e09882bc92a3 0x1224508c9230f51 0x70c5084a138956 0x284e5098389095a))))))) (q (q (q (q (q (q (w 0x112a50ac1c70de1 0x28542594a178262 0xc3250ac39f075e 0x180c0c146558caa) (w 0x1282301c64b01ee 0x6ac04483991212 0x19c41864a19875a 0x242e48584a28ce3)) (q (w 0x19ea340c6930d01 0x10c44f4469390f6 0x18e631c85b890f7 0x16e250dc4f50a95) (w 0x19ec37386db1422 0x1f0439a81230892 0x1b9e04481808cf7 0x602508c3230735))) (q (q (w 0x1bc2489c0891226 0xc0c25e4a1d8112 0x12ee0ef84ba897b 0xf9214ec1dd0539) (w 0x133c2c343e58602 0x12fe0ef84be8b0f 0xf9a199c2fd0665 0x76c11443e78602)) (q (w 0xdb617f836c8453 0xcd21f1c30107c5 0x76c115433585fa 0x14de26685368457) (w 0x13f217fc2ff06dd 0x1334299436f8996 0x14ce266853489fb 0x267a29ac1db12c5)))) (q (q (q (w 0xc044e0496385fa 0x8560e98214933f 0xda2195c2f50655 0x74c10b436985ee) (w 0x13ce26184f2842f 0x15f22bfc4c70afd 0x75414a457d898e 0x147e262851e852b)) (q (w 0xf5228dc4c50a35 0x74c10943d585f2 0x7de0e881f68427 0x24c225bc1d7096d) (w 0x27c4c4493180fe 0x22d617e88b49313 0x25d2316c1d50c59 0x12144db49759202))) (q (q (w 0x56e244815a936f 0x1932106c1d30419 0x173c002464d85ee 0x17462e880048b9f) (w 0x122e4c5c90009 0x173400245cb8b96 0x35e2f380d6800b 0x7aa2e6c60503d5)) (q (w 0x18240f545e78c0e 0x181e30581ea8c0b 0xc320f5c60d03d5 0x194c18646098c9e) (w 0xd1e3308346861b 0x163a305c6cf0b1d 0x1b442c7460d8d96 0x163e369858e8c9f))))) (q (q (q (q (w 0x17ba2fbc6df0bed 0x1b5406b45ef8daa 0xd1e36a834681af 0x17c22f1c6bb0bc5) (w 0x1b5c32c45f18c96 0x184636b86108c97 0x1a5a30cc6d70c31 0x1b6430d46538db2)) (q (w 0x196636c86628c37 0x179a2e4c6d90b91 0x1b6430445e78db2 0x198636686c28c13) (w 0x18122e5c6cd0b95 0x1b3432846058d9a 0x1976359865c8ca3 0x181a002c6b30009))) (q (q (w 0x1acc18646078d66 0x173e34385ce861b 0x177a32ac6870ca9 0x18fc30b45df8c7e) (w 0x188631f86208c2f 0x18f2318c63f0c61 0x18fc2e8463d8c7e 0x7660ec80188ba3)) (q (w 0x620efc1df0031 0x77400c41db83b6 0x7b60f6801883bb 0x6231fc77f0031) (w 0x1e5400c46638ea2 0x1a5e3d080188d0f 0x62359c79d0031 0x1e6400c46bb8e66)))) (q (q (q (w 0x6637780188d87 0x7c2005c00b03e1 0x540f840118022 0x7c63c081f0802b) (w 0x12de26082fb096d 0x12fa365c3030975 0xc0c0ef44bf8992 0x18fe179863e83bf)) (q (w 0x198a0f8c80303e1 0x201c34346638eb6 0x1a5e40986968d0f 0x1aea359c80f0d65) (w 0x202c36146bb8e7a 0x6637c80188d87 0x26c20adc39102b5 0x6ac4e346cd8336))) (q (q (w 0x1b4648686688d9f 0x27d2369c12713e5 0x1eb43db832110f6 0x1edc19087b91402) (w 0xcc15746d58f5a 0x4400581dc8daf 0x1d4c09889a88db3 0x1b7e0cc81c30e2a)) (q (w 0xbaa377c3610899 0x25843d44733859a 0x1cd413486d305aa 0x12ac1c784890a9e) (w 0x265c4c38199076e 0x10dc4ee47518f6e 0x1f043d387510eff 0x15d42cd85a70522)))))) (q (q (q (q (q (w 0x1b543d684bb0f72 0x1ea225dc5a30f62 0x111c3418649136a 0x115c4cb819906c2) (w 0xedc25584890e6a 0x12ac47487c10796 0x1eb43db8987076e 0x1dfc2d187bb0daa)) (q (w 0x12ee3d887b90976 0x26aa36ac38f0a9d 0x27a44ee475186c2 0x1ee43bf87ad0f72) (w 0x24072898a8eff 0x1e5615985068f03 0x1e6617685d50a85 0x15a43bf479d859e))) (q (q (w 0x19f40c044bb8976 0x12ee2d284ba8eff 0x6023d0c13d02e5 0x26c61ce89619222) (w 0x2706040811b0325 0x9144a949c78896 0x11324f9c54b0aa2 0xb642e949f58cfa)) (q (w 0x16ec471844a9403 0x287e16a8465024e 0x287c39a897b136d 0xd843d387bd0a22) (w 0x166c3e085a50f62 0x1eb43db83210b4e 0x282a510c5a30f76 0x4343a94a238b06)))) (q (q (q (w 0x64c02f8170944b 0x25ec5114a278276 0x1edc19084bb1442 0x17541764a218f5a) (w 0x28741cc4a29859e 0x28ae23289be943b 0xebc516c93b0a85 0x16ec37888710dc2)) (q (w 0x265c2d88a13038a 0x16ec16d87a89427 0x1d4c4df88d90db6 0x1cd422b85111426) (w 0x176c4df4a138912 0x16c439a892308ca 0x278e4f182ec8bb7 0x282250aca150e69))) (q (q (w 0x1ad44dd853f096a 0x1444334890711de 0x28be07283e49413 0x6440b880d901e9) (w 0x12dc2e8869a9463 0xee40e384ae8d37 0x176c3d44a338912 0x46c0ba45db8ea6)) (q (w 0x26b64d682ba946b 0x4400a800b1251 0x28e61d78542946f 0x2244b0c9610731) (w 0x28f6004815e9477 0x28fe04483af12c1 0x28761cf83b91439 0x28fa520c3610f75))))) (q (q (q (q (w 0x29160988a438346 0x4ec07081091251 0x1d4c0408a31032a 0x10dc5048a1d0732) (w 0x12ec18d87ad132e 0x1cd41c68389073e 0x169c3d38361143e 0x28841db87bd0a22)) (q (w 0x168c3dd859b0f82 0x1d4c52287149413 0x287c39a8a090386 0x1bc43de851106c2) (w 0x168c3dd83b9076e 0x166c2d387a70f82 0x13d429c4a099442 0x14441b08a1e943b))) (q (q (w 0x1cd450e87bd148f 0x1eec3db84af0912 0x9a44f14a498f82 0x13d42a585510a1e) (w 0x1ef42888a1e93c7 0x1edc2448a1d0e6a 0x1ef2525c7c10f76 0x119450f89e30a22)) (q (w 0x19041754a4d859e 0x1cd436f8a4f90ee 0x1ebc3d482cf149a 0x6645208a4b13fa) (w 0x1f043d38a091492 0x168c3dd859b0b4e 0x1ec225dca210976 0x12ee25d86df8b4a)))) (q (q (q (w 0x288a504c3310845 0x23c42dc4a218876 0x214194839a9483 0x19361e9864c9493) (w 0xbaa525c323072d 0x238c2244a4d8c92 0x16d4463839694a3 0x1eba463c51106c2)) (q (w 0x19f42244a538b16 0x295e287854e94ab 0x282c52cc5890f71 0x49c52885b894b7) (w 0x19ac1ce4a5185aa 0x1b9432482f094bb 0x12ec52987be85e3 0x1b4c2ae844894bf))) (q (q (w 0x293c0bf4a618b72 0x1c543d481b114c7 0xb54093810d0ea6 0xe5a532c0f70f4e) (w 0x176a533c53f0cce 0x12c437885db838a 0xd84533839f075e 0x29942d587bb0a22)) (q (w 0x166427687350f7a 0x299620d8323083a 0x297c5328a0b12a1 0x121424187c107ea) (w 0xfec1ff84710f62 0x297e3d687b70642 0x1a82532c0f70841 0x195435846a18caa)))))))) (q (q (q (q (q (q (q (w 0xf242554a698a36 0x29b604c819494d7 0x24a2528c46514a1 0x16da537c151029a) (w 0x144429f4a7191e2 0x156431c86d294e7 0x1b4a31cc4650ac6 0x11242ad86830bb2)) (q (w 0x176a33dc6390cf6 0x1ef41e489b70a22 0xc8421d8a5f0956 0x10722edc7ad0f6e) (w 0x19ec3d34a758796 0x119409182db0b56 0x1cd43dd87530f52 0xf244db85db038a))) (q (q (w 0x12b425584bb0f7e 0x1eb43db83210876 0x1b9a2edc5b114be 0x1cd40e187530262) (w 0x21dc47885b908ca 0xb3c17586410c86 0x66450585770f52 0x1efc2d587a714b2)) (q (w 0xf0c37884ad0976 0x10ec52f84ab0bb6 0x19ee3d687b70642 0x139453bc2ad0839) (w 0x282c27a83f714f3 0x162c2c487af0f72 0x1efc2ed867b097e 0x1edc190843b0976)))) (q (q (q (w 0x158c22645db8f5a 0x190431988d90572 0x1ea409182cd05d6 0x26dc0e287350ea6) (w 0x66425d87bf0792 0x1e9c52f84ad0956 0x16743dd83610b42 0xc8421d85db0f82)) (q (w 0x161452d87ad0f6e 0x12ec3df85db0f82 0x1eb43db83210876 0x11940938a608bb7) (w 0x296e2ea85448cf7 0x156c2db4a6185de 0x17ec46f88f10572 0xf5c20e80f702fe))) (q (q (w 0x48416d858b0f5e 0x71439a87530f52 0x1ef41e489b70a22 0x66425584bb0f7e) (w 0x10ec25685ad0f4e 0x297c3d687b70642 0x16a43dd859f0f82 0x29e252fc5db0f62)) (q (w 0x1ee41eb8a7989ea 0x297c2c585890f5e 0x1edc190843b0f7e 0x176c3d885a9097e) (w 0x11222edc7ad0976 0x1e0252fc12308ca 0x36c07a478181d6 0x29ee0bc80db82ea))))) (q (q (q (q (w 0x147a53ec0350845 0x28da53fc5030462 0x6dc4754a378f6e 0x19c633883d49503) (w 0x21cc541c0230655 0x1392542c3ab0732 0x232424e4a8783e6 0x8c2e8865e9513)) (q (w 0xe6454283d300a6 0xeac223844b10e6 0x12342478320950b 0x123e324866e891b) (w 0xc8c545c36113b1 0x2a3e1448a36951b 0x16d2548c1bd05d5 0xf2c20d4a938a22))) (q (q (w 0xf9a54ac4470646 0x2a5e210841b01ca 0x2a6619684f709c5 0x2a6e08d83cb0891) (w 0x138a54ec1bd0e29 0xd242a54a9f865a 0xd4c2a64aa1869a 0x2a0c1cb4aa38a9e)) (q (w 0x34c34d4a838732 0x111c28180530046 0x25041cb83990896 0x1274344890711b2) (w 0xc2c541469b86c2 0x1724339865b07aa 0x14c01180d3000a 0xe5c1cc844b088e)))) (q (q (q (w 0x1274344890711b2 0x15c00f85d08617 0x1952552c39b072e 0x1a142374aa7874a) (w 0x51c494446f8ca2 0xe5c02b83688d0b 0x43c5044aa98736 0x2aae2e986a29413)) (q (w 0x2ab62dc88c3093d 0x1a52557c8cb093d 0x2ace1678ab1949a 0x2ad6275834d09c9) (w 0x1082540c2cd1501 0x23540bf4ab78662 0x2aee4c784ae9573 0x145e1d185170a7d))) (q (q (w 0x10c655d84310959 0x12ac1de83b70bb5 0xc5c1a48a96957b 0xc5c1968a96957f) (w 0xc5427b89f29583 0x2b0e07b8a7489ef 0x1122562c90d14bd 0x29540bf4ac39586)) (q (w 0x11fc23d832094ab 0x2b1e2c587be88ff 0x2b261cf8ab10941 0x42c55b49e393c6) (w 0x2b361a689829597 0x2b3e2288a0914dd 0x1c5404a81bb0de1 0x1d4c0c881930ee6)))))) (q (q (q (q (q (w 0x10823b9c1990f5e 0x16a43d8432f865e 0x1a8635084f295a3 0x2b4e1cc86670a85) (w 0x2b564c1841508a9 0x27cc503831b070a 0x13d427184f70a96 0xc6c56a4385897e)) (q (w 0x2d405283c700ce 0x281c0868191032e 0xec53783850692 0x1edc27a84e509c6) (w 0x1e72537c7ad097e 0x1e760e087a910e2 0x128456ac8c30b75 0x64256bc46d05aa))) (q (q (w 0x2b5c39a813f0f3a 0x14442c587af021a 0x1efc53787bd0756 0x1e9c3e087bb0f66) (w 0x1ec43df8a590b5a 0x1ea23cecad10ea6 0x1e763d9879d153a 0x7fc537c29d055d)) (q (w 0x10942514a9d8212 0x1e742cf87b095b3 0x2b6e50e87bc8f3b 0x2b763db839f0756) (w 0xcdc56b847f0e69 0x18741b284f30426 0x18144dd85050d46 0x8cc2bd85570ba6)))) (q (q (q (w 0x150c2da85bb0412 0x1edc3d685110a7e 0x1a244a087710f6a 0x1a2c478868f1276) (w 0x25d21b2c4570942 0x1dca4baca1d089e 0x25d43de8365159e 0x2b742c587af021a)) (q (w 0x1eec3a987b709a2 0x10824baca590f82 0x434567c32d0872 0x11e452c858b0f5e) (w 0x1eb4568879d12ea 0x1d4c3d987bf0f6e 0x204508479d8f62 0xf1a4bac1970842))) (q (q (w 0x2b7e2a6854b151e 0xc82570c4fb0641 0x2a7a571c4390866 0x43c55b4a9f89f2) (w 0x138c1a58a06956f 0x2b9e1ff898295cb 0x21d2574c4f51416 0x260a43ac3fb0712)) (q (w 0x152a575c31709f6 0x13e44c14aed8a46 0x1cd423d847f15df 0x11ee3db87ad0342) (w 0x2bc627283d714ed 0x13d45758983140e 0x2bd616782ea95e7 0x2bde35f86490f52))))) (q (q (q (q (w 0x150c1a182090d41 0x16b43d38af70a7e 0x1284251846708d2 0xeac26887ab0f6a) (w 0x2bc44c146a18f82 0x1a3c49d853f09da 0x162c3d789df0d42 0x1edc57987bd0756)) (q (w 0x1ef428887bf0f5a 0x1f043db87ad15e6 0x1a160a186848d43 0xe7c23683850e6a) (w 0x1edc3d684a3093e 0xb3c17643858f82 0x192457bc7a915e3 0x1e9c13483850d2a))) (q (q (w 0x1c540d385ad1162 0x2b942718ae30662 0x10943e087b709ea 0x1eec3d684bf0d42) (w 0xd743428454870b 0xc8c20a833113b2 0x2b5c276873509c6 0x24ec3d787a70a7e)) (q (w 0x128c347858b0b5a 0x1ef41d5851113be 0x1efc3508425070a 0x1f043dd87ad097e) (w 0x1ecc3d887bf14b2 0x139a1c2cad10f3a 0xe1220ac421055a 0x1ef21c2c7b10b3e)))) (q (q (q (w 0x2b74579847b06ca 0x12fc3df87b709a2 0x29643e087bb0f5a 0xd9456d447b8f7e) (w 0x134456e8715034e 0x1edc43a87c10f76 0x1efc23d8a590f5a 0x13e4196841486cb)) (q (w 0x16243d787b915c6 0xd9423c847d0b16 0x1eb456884bf070a 0x1ecc3d887bf0f6e) (w 0xd4c4c143658f3a 0x21c45784385862e 0x14fc35f86490f52 0xc6c1dc898309da))) (q (q (w 0x16b41c287a70bb6 0xe7c56887bb0a22 0x2af425581990f7a 0x1ec41b287b7095a) (w 0x16243df44798f82 0x11cc2ed8aef0f72 0xd943d8847908e2 0x186410944798f6e)) (q (w 0x167c23c447b8b9a 0x13b427144798f62 0x186621b8a5288fb 0xd963df836508f2) (w 0x43420e8a9b12e9 0x1a16561817e88f3 0x1a8620d832310e5 0xaba3cec3cb088a))))))) (q (q (q (q (q (q (w 0x2a6e0838a53852e 0x24ec2da89850a7d 0x261634588f10d1e 0x2b7c561c525146d) (w 0x1edc27a89830636 0x241c46c847895a3 0x3a4031892888f3 0x12840cc8773032a)) (q (w 0x43420e84790d12 0xd9422e8753156e 0x236434244798f5e 0x128434a86891126) (w 0xeac23c813113be 0x1ebc5608ad10f7a 0x1f0422e8441158e 0x16ac3d387b306ca))) (q (q (w 0x166223cc7bf14b2 0x167423c46858b0a 0xc5c18d85da88f3 0xcd4004899e95a3) (w 0x2b443d684f512a2 0x4c4489499f869a 0x1bc42d587530f4e 0x1cd41cf83b90386)) (q (w 0x66422b84650956 0xe0c4fe4adb932e 0x237422443838702 0x48c31c82bb15bb) (w 0x12240e287350ea6 0xe7c1d789fd0de2 0x1512579c7bf06ca 0x1940534a299452)))) (q (q (q (w 0x7144fe834f134e 0x28a413488710772 0x82c3d482cf15e6 0x2b6c2d5850d0f4e) (w 0x13b43e0833109ba 0x1ef44cb81990646 0x176c5018383133e 0xd942208a97069a)) (q (w 0x1ebc56887b71306 0x267c1b78479158e 0x1ebc4c18a97069a 0xd9422087b7158e) (w 0x1ea21c1c47915a2 0x16741c1447993a2 0x267e4a089ba8707 0x14fc50286b50aae))) (q (q (w 0x13d43de83ab0a22 0x1efc27685890f72 0xd9422e87bb06c2 0x175e1cf85d68aaf) (w 0x9142da85510dc6 0x128227ec50f09fa 0xeac2888985930a 0x6f427e8adf0f7a)) (q (w 0x15dc51b87150f52 0x260c2cc83170636 0xd9422e87bb0f6e 0xe0c3d987c10aae) (w 0x155e1708a3689fb 0x84e3a981310425 0x24a40bb80750a6d 0x2adc1fc83db0636))))) (q (q (q (q (w 0x113408d841b152e 0x23644a085030abe 0x27e429f83230d6a 0x1eec1b084410a1e) (w 0x16243dc858b0f5e 0x24a63de83ab0f7e 0x24a44d3c5930b85 0x115c22f87350aae)) (q (w 0x16243dc84f509da 0x236454249298f7e 0x27dc35a8339120e 0xeac1b089f90a7e) (w 0x277c512841c93a3 0x1a3c22384a10796 0x277e334866b121a 0x1e76225879d088d))) (q (q (w 0x196c30483e9152d 0x1a2c24e83391506 0x21cc191879d121a 0x24a44e8851313be) (w 0x1ee427a87bd0756 0x13b42c585890f5e 0x11043b887ab0f6a 0xe0c3dd83610f7e)) (q (w 0xfa627e87b306ca 0x152c271839f1495 0x3a406f89308cb7 0x1394156841d07ce) (w 0x161451b8ac10642 0x16242cc87af0f72 0x1edc22f87350b16 0x12fc1b284410f7e)))) (q (q (q (w 0x13f43d987ad0706 0xe7c4ef492987d2 0x28dc298854b0cb6 0x1edc2cc85850642) (w 0x23643ce49d18f5a 0x12844ef86890f3b 0x6f44e887bd0756 0x1ebc56087150f52)) (q (w 0x12fc3df84410b16 0xe0c3dd83610f5a 0xfa427e87b306ca 0xfa63df8a591252) (w 0x13f622b84651429 0x27f4191839f14cd 0x162c3d78a13152e 0x13b427a87bd0a22))) (q (q (w 0x1edc57789830bb6 0x1eec1b084410f7e 0xfa456883650706 0x24a63df8a590f82) (w 0x241c35a88710a89 0xe7c1dc8323072e 0x162c3d789fd152e 0x13e43de85db11d2)) (q (w 0x1edc3d684ed09ea 0x1eec1b084410f7e 0xfa456883650706 0x220433749d19252) (w 0x1ef41cb887113bf 0x2af40cc839f0772 0x1ea4191899713fa 0x2b0420a85db11d2)))))) (q (q (q (q (q (w 0x1edc4e8858b0f5e 0x1eb425f84410f7e 0xd941c187bb06c2 0x1efc52c892907d2) (w 0xfa61e7864c8707 0x4343a9817d022d 0x165c1c1417d81ee 0x23cc19e817c8bb7)) (q (w 0xf3c1e985c50846 0xc8c01180530796 0xe5c1cc89cb088e 0x1a242f8890711b2) (w 0x1eac3da849d0d2a 0x162c3d7845d0ee2 0x1bc4547855082fb 0xe7c1d583ad0f7a))) (q (q (w 0x10940be87be8c9b 0xc9c278834682fb 0x172c32886050086 0x146416882150c3a) (w 0x11142da85b9057a 0x15641e783d30ac6 0xd843b887ab0f6a 0xb3c475404386c6)) (q (w 0x7043d48871042b 0x1d4c08681910ee6 0x46c09381310e6a 0x2b8c1b880430892) (w 0x1ebc38a87ad0f6e 0x176434687bf0b16 0x23c434488d90d2a 0xd9422e849d0d16)))) (q (q (q (w 0x2bda021c383084a 0x9a41dd86f10376 0x1ef4291854d0a96 0x19242d587a70086) (w 0x1eec212849d0d2a 0x1174326817d06c2 0x2b8c1b887150bb6 0x1edc3df858b0f5e)) (q (w 0x10e1b283830f5a 0x142430f810d0425 0xf4c2af85cf0846 0xc8c01180530796) (w 0x25041cb844b088e 0x1454344890711b2 0x1eac4dc89f7093a 0xeac2c587af0ee2))) (q (q (w 0x1bc40cc80bc8047 0xe6445084a30102 0x13ac48388c9005a 0x14fc19186b50d7a) (w 0x143c1c9838b13f2 0x117c39a85570b86 0x1eec25f802308ae 0x13d43de83ab0b3a)) (q (w 0x10941b284ed0b22 0x2b8c3d980430f82 0x1c5421c87ad0f6e 0xe0c3df858b0f5e) (w 0x10c2ce87c0817b 0xe5c19d8a8482fb 0x8c344890711b2 0x162c3b887ab093a))))) (q (q (q (q (w 0x1d4c09c80f48047 0x6640d3817502f2 0x28dc2ab89d900fe 0x1cd438a84e30646) (w 0x2b8c212845708be 0x1fe21987ad0f6e 0x1ef4483852b0cb5 0x1fc24e80230d12)) (q (w 0x1ebc57184d1084a 0x8e3d687b70b16 0xe7c1d588fb0f79 0x5f43dd84bf0046) (w 0x10c3e08365017a 0x162c3d78ae30f66 0x1eb43db83830f7e 0x1fe46d844a8047))) (q (q (w 0x8c1b0859d0f75 0x1ecc02187c106ca 0x2bb2011c7bf14b2 0x18640114043931e) (w 0x168c011c7bf0706 0x153c14486f0817b 0x16e20bec39f075a 0x14444fb4213929e)) (q (w 0x193418543478756 0x8c2aa87710f56 0x134c4cf86888617 0xd1e1d58347093a) (w 0x9a43d481bd0429 0x8c2d388b10f4e 0x1c543d687b715c6 0xd1c3de842508ba)))) (q (q (q (w 0x109422e84070616 0xa242a9430b86c2 0x1eea1b2c52f068f 0x1a6a185c5970616) (w 0xe0e22e83ab0a22 0x6f41c9c2cf13c5 0x169c3d387a90e2a 0xd4427b43cf8046)) (q (w 0x1ef422e83ce888b 0x15543dd84250706 0x1ee401187ab0ee2 0x1f0418587af0b1a) (w 0x128a185c7b3017a 0x103c22343839196 0x1a2448388d910e6 0xc2a1e7c3ab093a))) (q (q (w 0x1e72185c0230b36 0x144429f86b5120e 0x13c622e83610756 0x1ea40be81bd0941) (w 0x2434297868b0e2a 0xf2c1ec84470642 0x28dc3db87ad13d2 0x13c43de84f509f6)) (q (w 0x11743dd83610046 0x1a44250417d89da 0xb3c2d387a689e3 0x1c543d481bd0426) (w 0x117401185990aee 0x5f63e0817d0a2b 0x14441e7840b14cd 0x13b427a87bd0756))))))))) (q (q (q (q (q (q (q (q (w 0x16343dc845d06c2 0x1f040be87af0a2a 0x8c185859b0f76 0x1aaa0bec0bd0f66) (w 0x6f4251430b9192 0x145646484a2879f 0x5f6011817d0dbd 0x152a28cc3ab14e5)) (q (w 0x291437845579586 0x70c0e387530e2a 0x1e9c3dd849706c2 0x169c2d184b10956) (w 0x156622084bb062a 0x176e3d8886f13b9 0x12ec21e83530ab1 0x176c011817d15a2))) (q (q (w 0x13e43dc834d087a 0x176e011817d0976 0x138c50284d50f71 0x1eec1a48511118e) (w 0x2b442d185670ab2 0x176c2cc85770f82 0x5f401184bb087a 0x181625c8a9e8ab3)) (q (w 0x1ec230cc66f0735 0x248c10945598ab2 0x1694011461d8f52 0x71c30e45598ab2) (w 0xebc37884b10332 0x15dc3e08559073e 0x12ec21e85db0b32 0x11e22acc02302fa)))) (q (q (q (w 0x155c4f944798332 0x15643de898f09f6 0xc5456887b70f5a 0x155e0be80230976) (w 0x12ac25683bf08f1 0x19144388a2c88f3 0x14442558479077e 0x10f427e80bd0f76)) (q (w 0x8c0be84bb08ae 0x2f62ab87c10f62 0x11e625d843d1579 0x11e43de85a50179) (w 0x5f4011855708ae 0x19ea011c0230b36 0x16144c340bd85aa 0x1614190417d862e))) (q (q (w 0x9ec13f85d288f3 0x1954363857c89fb 0xa9615283ef0aaf 0x15661f081070839) (w 0xa962dd82a50b69 0x1a522edc3e10839 0x1a44251461d9102 0x7fc274464d8a7e)) (q (w 0x19ee1f983e68cb7 0x642346c6910a89 0x237415d469b8206 0x1b7e1ff83208d8f) (w 0x12c4257843d11d1 0x1cd63bf8a2a8de3 0x1d4e190838f0a95 0x260a3b8c4f509c5))))) (q (q (q (q (w 0x1a3425147738b4a 0x1dfe1d585448d1b 0x49c224479d9276 0x1eb646489d68f4f) (w 0xde01b80e503b1 0x8523d8c10b032d 0x102c251421588ba 0x19bc34a87b38736)) (q (w 0x1ede23689ec8f6b 0x1ee616d846d11d5 0xe6a3ddc24f0149 0x1f0632087bd920e) (w 0xb3417648a18646 0x11744668af0918f 0x23ee105826291bb 0x1252491c3610895))) (q (q (w 0x25b224ac2810c3a 0x188c12a49298baa 0x4a409685d0933f 0x277616b82ea93a3) (w 0x1736135826f0b99 0x27b616788b915e1 0x173a4fbc0fb085d 0xc82502c12b025e)) (q (w 0x12ac509c489090a 0x289622f8a80942b 0x7aa516c2cb05d5 0x273a0f5c26b04de) (w 0x12d423e4a3788be 0x291604d826488fb 0x98a525c287078d 0x9cc46e4a59850e)))) (q (q (q (w 0x1fc24e4a67837e 0xa14131407f8262 0x99429a82669503 0x10ec021897a8a6b) (w 0x2a1614382648087 0x28ba547c1c30325 0xd842844a2f87e6 0x127c46d8446957b)) (q (w 0x2b1e48483989587 0xae06283590055 0x3160ca80350841 0x602568c1271289) (w 0x7cc12b4adb8246 0x2b9e573859895bf 0x150a576c36f1305 0xdc2104aef8a1e))) (q (q (w 0x83c44b40378836 0xe041e3489792da 0x2bde45c82ec95e7 0x77257cc67b0841) (w 0x1a429a4afb81c6 0xd2c19a4afd84ce 0x2bfe211841d0697 0x24a45784b0187be)) (q (w 0x7641334b038502 0x6f43904b0583b6 0x2c261078840960f 0x2c2e16681b505d9) (w 0x1f3235bc1510d6d 0x2c262d685a91612 0x642353c6a70a0d 0x4143894b0d820a)))))) (q (q (q (q (q (w 0xcb41904b0f8e3e 0x8061008a6e9623 0x1292589caf90845 0x1bca252c96d0d22) (w 0x188c1294b1584ee 0xd541a684208c47 0x107401a834a962f 0xcc537434b8846)) (q (w 0xd42754b198402 0x3ac20e4b1b8066 0xf6c1fd841c963b 0x2c861398af0963f) (w 0x2c8e08481031189 0x13d42724b25832e 0x2ca60f9897e964f 0x3b609280ed02c9))) (q (q (w 0x1faa092c4fb0a95 0x2172595c7e10b1a 0x1bb2596c8250b1a 0x1512597c08b0126) (w 0xeac3264b31875e 0x2cce1d786fe8c9b 0xeac563cac70945 0x1d5c0d586f4966b)) (q (w 0x16343b34b378fca 0x4843a54b398eba 0x127a59dc7d70ed6 0xeac1cc4b3d88da) (w 0x2d060498756967f 0x2154008800b0d2d 0x4400587769687 0x2840ca4b458fa2)))) (q (q (q (w 0x2d263688398968f 0x2c0ed81d904c1 0x2d125a5c1f10022 0x545a54b45802a) (w 0x11441fa83e69697 0x2c008866288a3 0x199c1cc4b4d8eca 0x2d461b08b4f92da)) (q (w 0x2d363b280151699 0x6d423282f112d5 0x543bd42f185b6 0x2d4e3f4800b0022) (w 0x254a5aac0a10ef5 0x254e2a685510716 0x76a5aac09f16a9 0x984132821b0142))) (q (q (w 0x53c3bd4b57850a 0x2ad41994b598296 0x2d7625c84ea96b7 0x14d25afc0e7055d) (w 0x65a5b0c267043a 0x117c3a74b63814a 0x52c3c64b6588ba 0x15125b3c7cd029e)) (q (w 0x7ec19a44f189e2 0x128a5b5c2af16d3 0xc6c1e34b6d8756 0xf421c804e96df) (w 0x117c39b403d8842 0x241c1cc404f8f9a 0x2dce1b0839696e3 0x2c325bac3610731))))) (q (q (q (q (w 0xe340bc4b778272 0x2bfa5bcc489095e 0x52c5864b7b87c2 0x25cc01d8af8961b) (w 0x42c050819696fb 0xc8c52e867e96ff 0x43447b4a5d888e 0x2e0e0fc82ae9703)) (q (w 0x23da5c2c4e10b31 0x2e1e08680950132 0x2be601a8af914f9 0x10845c4c035032d) (w 0x2e260858b889717 0x2d943a0846d1071 0x2c4e2d38b1296cb 0x2e362568997092d))) (q (q (w 0x2e3e0fb86110d39 0x125a162c2c504cd 0x24fa5c8c315062e 0x2e444cc493f96ca) (w 0x2e4e288876896cb 0x2e5658d81fd04c9 0x2e5e04d80970cc5 0x13925ccc09b04bd)) (q (w 0x2e6e2d585a7097e 0x2e761dc83bf0641 0x12f25cfc2851699 0x2dba5d0c50d0b46) (w 0xa245a64b6f862e 0xc3c4c784f69747 0x13d42a64ba5862e 0x2b760938adc974f)))) (q (q (q (w 0x12aa5d4c4dd0835 0x16243b34bab931e 0x2ebe1b0875e975b 0xcd25d8c3c10641) (w 0x2ece1f38a970012 0x18bc0fb81e70529 0x8406885cf0c2a 0x94c12a82b70576)) (q (w 0xba432088870c66 0x14c15d41e7841e 0x18be443863304aa 0x83c17481e70c82) (w 0x18be107862e83cf 0x1d7a5dac20f0a09 0xb842e14bb788ba 0xec01b448d891a))) (q (q (w 0x40c5af869a9773 0x12b41a986de96bf 0xf2236fc4b1132e 0x12ac5ddc3170636) (w 0x219a5decae71306 0x23dc4624bbf86c2 0x2f0e08386629783 0x2f1620d834d13d1)) (q (w 0x2f1e42084290e51 0x2f2639684291089 0x10825e5c06504c1 0xcd420f4bcd866a) (w 0x2f2e5e58264979f 0x1db25e8c3c3165d 0x52c5e04bd38b46 0x2f5608688ad029e))))))) (q (q (q (q (q (q (w 0x7da5ebc1b711b9 0x1a7c30886090006 0x130c10284f30d3a 0x1bb40df87608007) (w 0x25dc25848a99152 0x2f6e049818297b3 0x10fe18a831b087d 0x28ba25fc303097d)) (q (w 0x3a42284417882e 0x28be0868b2288a3 0xd92454c8a9166d 0x5436c43658776) (w 0x2c8e0878b828db3 0x2baa55fc351157d 0x22b45924aeb8632 0x19c617c8670964b))) (q (q (w 0x2a720bec31f02f9 0x131c2ab4a9d8012 0x155e26586de898f 0x123236fc1b70f71) (w 0xc453e448d83de 0x1b660f886d88f73 0x1dca53ec5ad1625 0xb5431c47738b3e)) (q (w 0xbc614082f08c73 0x29ba589c7d11689 0x16343e94b3783f2 0x84a5c1c7c9168b) (w 0x27841994bdd85b6 0x28f60038a3c93c3 0x8a25efc3ad0e15 0x2f861308bcb047e)))) (q (q (q (w 0x1dea5f1c0310145 0xdb25f2c013002e 0xf2c57f436d8702 0x132c266854c97cf) (w 0x1a2c478896a97d3 0x2fb609c869a97d7 0x2fbe081829b055d 0x86c0f64bf196aa)) (q (w 0x2f965f2829b16a6 0x2a2a5f9c5110a09 0x6cc39c4a8b8756 0x142e28584be97eb) (w 0x27c5fbc13b0325 0xc6c1fa8a6a97f3 0x2140574a6b862e 0x2aac27940418082))) (q (q (w 0x40c0848b049557 0x22ae04e88aa97f7 0x13aa582c0151609 0x28bc4804b5b96b6) (w 0x24625fec00d118a 0x11743f94bff8666 0x300e07081589803 0x2f8e1328bcb17c5)) (q (w 0x132602c21d04c1 0x2364515435986b2 0x12244bb4c078db6 0x302e1d7896c9813) (w 0x1d1a2f2c5e5015d 0x540ef4c0d88ca 0x303e264800b0022 0x161a608c01503b1))))) (q (q (q (q (w 0xebc384458787ee 0x18ee303863a9827 0x27c2576c3ff15d9 0x4742e84c1587ba) (w 0x2fac4eb411d823e 0x305e07d85d097d7 0x1a964b586a512d9 0x198a60cc141058d)) (q (w 0x2c8c5e14c1b80c6 0x30764648b6c9787 0x306a60fc1f904cd 0xe7c1cd4c1b8062) (w 0x308e2c5875c9843 0x1db4612c5a30ed1 0x2a740fd8b5a984f 0x42c5874c29897e))) (q (q (w 0x104c0c14c2b880e 0x4400586c28827 0x76a616c84d002a 0x20c2617c0150016) (w 0x4843a04c318b12 0x30d60c088a31867 0x229a61bc5890fa5 0x2082353c20f0d4e)) (q (w 0x30ee4138c398b12 0xe6a61ec3611055 0x162442d4c3f89b6 0x30ce0988c329883) (w 0x982621c8e90959 0xe241e34c458416 0x54005878c988f 0x345dc4c498022)))) (q (q (q (w 0x4c43984bb9800e 0x3f43e44c4b824e 0x228a626c7170eaa 0x62627c255113a) (w 0x20f46244c518022 0x5400586869893 0x2d0a629c84b0022 0x23441cc4b43802a)) (q (w 0x21c62748d184aa 0xd341aa886e989f 0xd241a8886e86ab 0x315e049888e98ab) (w 0x1d8262cc0930739 0x9d41764c5b8126 0x135c10284f298bb 0x9cc043892698bf))) (q (q (w 0x15f431886c898c3 0x206214ac2a1052a 0x132c2cc46318b3e 0x21c43f746c9899e) (w 0x22bc3f64c6392d2 0x14445da48af90ce 0x319e04e8a5898cb 0x602363c6c70895)) (q (w 0x313a634c131010e 0x1ac428d4c4f841e 0x31b6517819098d7 0x2802637c4670ca9) (w 0xa0c3c24a0185ae 0x31ce1d5896c98e3 0x31d623484670cad 0x281a637c46918dd)))))) (q (q (q (q (q (w 0x128a63bc4e30692 0xece1d9853f0686 0xbb4322893b18e5 0x31e607b817e98e7) (w 0x64a63dc4251111 0xdf428e4c7d813a 0x13ac58d83328a3b 0x25c4954c7f956a)) (q (w 0x320622e84a09257 0xcaa641c5d118e9 0x264a32fc5d10cbe 0x4b42e249938276) (w 0x16ec4be82ec990b 0x2e9c11f895292fb 0x32261e1854e990f 0x1c7a645c2850f09))) (q (q (w 0x16a440c4c8d834a 0x46c547899a991f 0x324e1408b309923 0x32562dd85010895) (w 0x23ea64bca21131d 0x23ee0c082bb0102 0x326615d88e10309 0x12c264dc3b51901)) (q (w 0x18cc47d4c9d973a 0x19f44df48fb90ee 0x190443b86e6993f 0x191a650c28105da) (w 0x117c3d347ad8f5a 0x14862908ba69947 0xae2652c52d0f09 0x10ec2564ca78242)))) (q (q (q (w 0x279c2a74abb9576 0x1a5444986e693cf 0x10945054ca98942 0xe7c2db88890aee) (w 0x24545d385510a1e 0xc82655c821104a 0x24e62a78939071e 0xe3c1c8802b0aa5)) (q (w 0xf0c25884af12f6 0x9cc41286fb038a 0x1fdc40f826904ea 0x4a60948c848057) (w 0x233a1c7c45d0b71 0x12244bd4c8592f6 0x95a656c4af0962 0xf0c2574caf84d2))) (q (q (w 0xfec49c4cb1838a 0x2de41c680da9273 0x32b4256897b0876 0xb3439f848b0386) (w 0x36e3fb881f0592 0x27425bcc89d04a9 0x32ce0bf8183011e 0x2d6a65ac3610d8d)) (q (w 0x325415d4cb78972 0x18cc46c88f1192b 0x285a65cc6410c86 0xa1c2a74cbb86c2) (w 0xe7c1d6850f0df6 0x275c25085bb104a 0x191c464864311e2 0x32fe186860a997b))))) (q (q (q (q (w 0x31d465980fb13a1 0x19dc2174cb3885a 0x9d4639442f8c12 0x35414a4677859e) (w 0x15442978ae081ab 0xeec5d84ae18a9e 0xbaa639cae11763 0x11743e482cf197a)) (q (w 0x20a440d85a51032 0x279e28789e6997b 0xa1432389e51192 0x206c3c282eb0e3e) (w 0x11743e48829059e 0x20a440d85a51032 0x330e10782b69983 0x131c0f482a114d2))) (q (q (w 0x16ec2dc837b07de 0x190c19f863311e2 0xbb446e82150c82 0x16ea150c45d059e) (w 0x191c47888c913ce 0xa8413482eb0c86 0x206422e8cc10f5e 0x206c40e87f50b4a)) (q (w 0x15543e48829059e 0x6f438f433f8a7a 0xcfe40d833f07df 0x279e13a83ab11b9) (w 0x169440c8cbd0f5e 0x2094414881b0f92 0xcfe40d83ef067e 0x23c446485891955)))) (q (q (q (w 0xb3c40d86430c8e 0x322c175853d1957 0x209c3e48829059e 0x30e265ec7af067e) (w 0x2bcc5d04cc183f6 0x319c5d3854f1546 0x322c3c2821d0a4a 0x209c6148c3895e7)) (q (w 0x1d74579833f1853 0x323a579c7af197a 0x206c14186fb1936 0x319c660826098cf) (w 0xbac10e86471192 0x1f2441482cf0f0a 0x20943d7833f104e 0x82c48d4c6795e6))) (q (q (w 0x13f42a04cbd8102 0x22f432b857b09da 0x11a423385b70766 0x23c449d88c91042) (w 0x1914323893513ca 0x1fd4175871f0c86 0x1f241678783103a 0x13b445e4cc1904e)) (q (w 0x1ebc660881a998b 0x208c288833f097e 0x2bcc412882918ce 0x1bec6348c8e95e7) (w 0x1d7457987850512 0x9a4176864110ee 0x1f843e48829059e 0x2e9c61c4c67904a)))))))) (q (q (q (q (q (q (q (w 0xcfc41387850a4a 0x30e63f0882518ce 0x128a633c45d13ad 0xeac4eb81811966) (w 0x20743fa871f0126 0x1e0c32388c910ee 0xb3c13a82ed0c82 0x206c57987c91052)) (q (w 0x30e63ae87e11872 0xa2445380870df5 0x1904655888704d2 0x20a4167878505d6) (w 0x209419f88270f92 0x208c33b8af31046 0x206c3e4875d1872 0x30e63f08af31052))) (q (q (w 0x20841c989e71049 0x16a440c845d126a 0x20a4579881b067e 0x2040cb49e78f92) (w 0x13940f982ad04b2 0xaec41089150236 0x190444386330b12 0x20a441382cf05d6)) (q (w 0x208c107833f097e 0x19dc57987c913ce 0x2bcc61c89e71046 0x1f84414881b0f92) (w 0xcfe40d87e107de 0x4c44518cbd0575 0x2f2c114826093cf 0x128422f863095e7)))) (q (q (q (w 0xb3417586471192 0x164c1cf848d0e7e 0x32942a6854f1546 0x1f243fb87851916) (w 0x30e62cd89348c63 0x18c44124c699042 0x18c619f87e11036 0x12fc49d8cc50a89)) (q (w 0x1bec2cd8645076a 0x31c61348c7105de 0x9942cd84bf18fd 0x167463481fb18e2) (w 0x1f8440d87af0c62 0x167419f4631867e 0x22c1b088d098e3 0x12fc2aa858e991f))) (q (q (w 0x8406884e50ba2 0x94c15d82b703e6 0x190444386330c5e 0x83c26882ed12be) (w 0x9a46528ba68043 0x1f243c187f50042 0x281a317c82309ea 0x138c3c2852d1542)) (q (w 0x13d42ce859b097e 0x2db2550c7f718d2 0x13b43ce4ca5884a 0x9d417680210c8a) (w 0x32ae32082ee8f3b 0x7cc1298cb3910e 0x2a84412827509ca 0x331e2c9848c9983))))) (q (q (q (q (w 0x33063fb8cc109f2 0x1504664c8810d7d 0x7cc27284ed1997 0x33042878cb304a6) (w 0xb3439f859b097e 0x83c63487850f3a 0x209413a8c711046 0x1e0c3fa86311542)) (q (w 0xcfc3f0881b0f92 0xcfe3f0881b07de 0x28bc139899d0df5 0x70c040819112be) (w 0x266c098875d1922 0xb3c19f85a51032 0x18c608d87e10f92 0x2fb454e89891189))) (q (q (w 0x279c39f875d0386 0x23c42d48819017a 0x190c43b863311b2 0x20840fd8af50c82) (w 0xcfc2d18827126a 0x1f843e48829059e 0x279e04988a28f3b 0x2ba550c5a31875)) (q (w 0x1bec534808b008e 0xe7c1e182690b6e 0x286c2a688f10bc6 0x118423186430c8a) (w 0xbac38f822d0a4a 0x16642bb87850426 0x16a427a88190086 0x20743fa853d1542)))) (q (q (q (w 0xb3c19f87f7103e 0x13fc3f087c91052 0x32b240ec79d0f5e 0x129c5184aa1838e) (w 0x267402f8bbb177a 0x28a409d84ed0326 0x32b45f6839f118a 0x279c3ae8a9d0386)) (q (w 0x16a440c80bd0e7e 0x236431987f7103e 0x2084413864311e2 0x190443b85a3126a) (w 0x209419f827515e2 0x20a43ce87af103a 0x20923cec7c90fc2 0xa542db8c8b0a22))) (q (q (w 0x118443f82b9019a 0x21dc31988fb11e2 0xb3c32086431972 0xb3c17587c90262) (w 0x208c3f087c91052 0x31b240ec5550f3a 0x266c64881c3013e 0x25b247dc7c90236)) (q (w 0xee441286fb0502 0x12b41cf897b076e 0x119439f81c3195a 0x191465c893b08ae) (w 0xbac16787f7103e 0x16bc40e875d11f6 0x1f2441482cf067e 0x20643ce88230fc2)))))) (q (q (q (q (q (w 0x18dc30089e6903b 0x23ee16781310576 0xac4f686310b5d 0x1ebc10788fb0eba) (w 0x1f843e48819103a 0x1e744118829067e 0x1bec1cf8aa08c63 0x14442a082810a7e)) (q (w 0x208445e84ed122a 0x207c322893b0b12 0x1f84414833f0fee 0x169425f88271046) (w 0x1cfc57a879d0c62 0x1f843e488290242 0x32f4410453f8f5e 0x18cc2c481810576))) (q (q (w 0x2bd240ec7c910ee 0x14fc40e88fb8c82 0x1f843e48829059e 0x18c43d785a5104e) (w 0x207654e8b5a8a7f 0x14fc3ae879d1851 0x14fe31887af0b4a 0x24545d382690041)) (q (w 0x16dc632850f104a 0xadc410855b0ac2 0x18cc4a0858911e2 0x1e0c3fa86410c86) (w 0x208c3e4820f059e 0x20a4167882705d6 0x16943ce87e10f92 0x279a010c6310a7e)))) (q (q (q (w 0x1674010453f90ee 0x14d40078a6e8ac3 0x228c43f808101ee 0x18c440e875c8c63) (w 0x12fc2c4882103f6 0x1f2443b859b104e 0x18c601088190b3a 0x229c15d80811921)) (q (w 0x14fc3ae802b01b6 0x83c40c8633110e 0x1f243f086310f5e 0xcfc010859d1046) (w 0x269a015c0210b3e 0x22f4177826917c2 0x122c49a882103f6 0xbac16482cd0e7e))) (q (q (w 0x12fc3e4833f0fc2 0x19042b080210b36 0x18bc41046318056 0xbb413a88251872) (w 0xaf42b186ee8c5f 0x4c42fd88df121a 0x18bc06d875d13ce 0x206419f87e1104e)) (q (w 0x18c43d7820f0042 0x19042b088230f92 0x167c010859b0056 0xd8444840218042) (w 0x36e4bd84ac8057 0x135c12b45618772 0x15862b084ae8c5f 0x32b2318c1b90e3d))))) (q (q (q (q (w 0x1bea3cec485131e 0x1fdc40f85610c62 0x1f8419f80210332 0x12145ce8cac8ac3) (w 0x6e40d886fb0e7e 0x6643fb881f0e3e 0x8419f87e10ac2 0x9cc04582548043)) (q (w 0x158644784a2867f 0x962318c32309d1 0x8a3d7c183113a 0x1044446481d84ca) (w 0x2952446c9cf093e 0x22364468409081a 0x224c48384130735 0x245a447c6950d12))) (q (q (w 0x223c251840d0816 0x18ee31d82dc8817 0x2e9a447c5771481 0x1c1a448c2490482) (w 0x98a48ac3ad0756 0x266e10c89178506 0x2f6a4d3c1f30c61 0x4461749cf81fa)) (q (w 0x17542a04a4183e2 0x4042e485e89543 0x30be14486d89853 0x1c225a1c8551685) (w 0x22c4af4c398116 0x115c5574c3b84e6 0x274e13a89d2955f 0x1bd2632c3ab0fdd)))) (q (q (q (w 0x162441f4c698116 0x274c34889d698db 0x275c34889da98e3 0x322e13a8b408d23) (w 0x2302278c3ab09e1 0x117437e4c9185b6 0x2edc3b74cb38e16 0x1d2c16d886a976f)) (q (w 0x1d2c09188349973 0x275c4658898997b 0x327e64f8ada9197 0x2232660c89315b5) (w 0xeb4533488d8262 0xbb412882ba94cf 0x138a128c6470c6e 0x32e2666c30305fa))) (q (q (w 0x3142667c2eb1132 0x2e9a628c00b002a 0x11744464cd1847e 0x3356003833499a7) (w 0x85a2f4c5e90201 0x17cc09b4cd786c2 0x172e06981378b96 0xfa622583e90891)) (q (w 0x217a2f9c2df1699 0x336649a88210b16 0x4400580150d65 0x1e1c3fc88e699b7) (w 0x9244a948e7905a 0x91c0b84cdd8a9a 0x166c66c424785ca 0x16e2670cba719bf))))))) (q (q (q (q (q (q (w 0x1b4450b4ce38dca 0x1fac2c487f099cb 0x283e1078a0e99cf 0x286a674c45f0e71) (w 0x117c4df452b8a56 0x4bc1b3844c99d7 0x33b611c8a4086cf 0x1a0a677c1210301)) (q (w 0x235456d4cc19982 0x83c4314cf188be 0x225c3834cf38fae 0x33d637987050e16) (w 0x33de3ed88a30edd 0x1d52660ccc11455 0x2c543eb4cf98126 0x33ee36d896a962b))) (q (q (w 0x33f639581bd0fdd 0x69e0d681a70e31 0x33fe0d681bd0e1d 0x54008800b0f11) (w 0x336e4288cda9a03 0x1faa680c82f1a01 0x1c046284d038b12 0x21ac236874a98a3)) (q (w 0x1cbc21488289a0b 0x342612580be9a0f 0x342e3a7809315b5 0x343640c858d1061) (w 0x343e414858d10c1 0x1bf2688c4290e4d 0x9dc12b4d138116 0x344e41a86fd1a26)))) (q (q (q (w 0x6ce39581b30e95 0x248a68ac5a30fd9 0x3d268bc1810cfa 0x10060b781750802) (w 0x20e267bccf71071 0x124268cc7db0262 0xd5c2104d1b8712 0x1c2268ec04d069e)) (q (w 0x228c41a4d1f875a 0x24c59a4d218fae 0x1f6c10788669a47 0x29bc0ff8bc09a4b) (w 0x29bc01d82009a4f 0xeac2b04d298f02 0x162442e45618126 0x2dc2696c8691a57))) (q (q (w 0x30425b8c689075a 0x304600881f10016 0x1f2a64cc0f71931 0x1694390404f809e) (w 0x1cdc09187ca9a5f 0x241c61f82569a63 0x34ce35f86b50c56 0x95269ac2771662)) (q (w 0xed44b64d37965e 0x32d66258cb49a73 0x34ee4e4887f0e81 0x208a69ec8b704a9) (w 0x209269fc85b0b1a 0x20d26a0c72b0852 0x163439f4d4392d6 0x10a43e44d458e8e))))) (q (q (q (q (w 0x144456b47c98e2e 0x2540a881929a8f 0x352e0848a6c9a93 0x2e1c6a6c10d0329) (w 0x354603180a49a9f 0x2a7469380e916c5 0x349e086841d080e 0x4340c88d510329)) (q (w 0xab449281ec9aa3 0x93c6314d538206 0x306e0c68c1a98c7 0x2e923b9c6c90ee5) (w 0x4c5fe4ba58632 0x2f562038bd497fb 0x2f0a4c9c1c11325 0xc641c24bc3821a))) (q (q (w 0x2aae2618aaa870b 0x11ea535c3f314d5 0x1314534447b83a6 0x1476262851c94d3) (w 0x354a630c1a918c1 0x7bc5704d538212 0x31ce0f78c7295c3 0x2ff260dc0e11835)) (q (w 0xd441c24bfd802e 0xe165f4893886a3 0x1eda49cc28918e5 0x68467847b7836e) (w 0x33c61d6839898e7 0x3556084810303b5 0x6240a98b7d17a9 0x8fc5204b7d821a)))) (q (q (q (w 0x28de0938a36847f 0x21021adc32306b5 0x16744204d578a22 0x13d44f087709ab3) (w 0x356e093874e93c3 0x35763e584650e6d 0x1c3a6afc1a30dd5 0x66c3a7419d833a)) (q (w 0x66c3a54d618ede 0x66c6af4d638ed6 0xebc44b4d5f833a 0x540ec8b5a9acb) (w 0x359e0f8800b0022 0x35a63a381271061 0x127a6b5c29703b9 0x358c3954d6d88ba))) (q (q (w 0x35866b0872e9ac7 0x29926b7ca6b07cd 0x2243854a658646 0x359613b8d649ae3) (w 0x255a653c2d5194d 0xee44808b9d12ee 0x10844cb8b1092af 0x18e45624b119202)) (q (w 0x29d2562c1810bf6 0x2e941904d73884a 0x11c62d4847108e6 0x18b4309800103ed) (w 0x2ed2000c1d50bce 0x80c00084c1098a 0xaec12c8233053e 0x189c10788a7141e)))))) (q (q (q (q (q (w 0x17ec2ff88df11de 0x6bc37641d58262 0x6766af819d0e62 0x117c4eb88db1245) (w 0x30cc3af4203824e 0x7544f3429f9896 0x1d82260c09303ab 0x86452045e793ce)) (q (w 0x18b608388f48c27 0x23d60d38cff0ead 0x30c05f80710395 0x6ee0dd86f4976b) (w 0x5b6061816d017d 0x322e1298c8b04b1 0x357e3e181bd0e2d 0x191a6bac1c10d35))) (q (q (w 0x3ac5374d77983a 0x264c3594d79855e 0x35f604e81ce9af7 0x35fe0a781450e61) (w 0x36060a5813d0d75 0x1c62311c62305d9 0x28bc47b4d838376 0x33a43f14d85829a)) (q (w 0x361e459833499d3 0x36263f686ef0fc5 0x362e3bd81ad0cc5 0x234e26a84d711a5) (w 0x27c4564d8d9a6a 0x1b463688b729b1f 0xf9c18b83f31799 0x82c287850687e7)))) (q (q (q (w 0x2f9e07b8be6979b 0x2bfa6c8c09714b1 0x1e0457f43f387e6 0x101c0a88d849b27) (w 0x36561fd89e89b0b 0x365e0df81bd0dd1 0x36663b281ad0fd1 0x14d26cdc64705d5)) (q (w 0x16b42d48a6f0062 0x367600480070b4a 0x2c2a6cfc1c30329 0x99a45cc20f1172) (w 0xb0c15746138c26 0x2be60048af89b43 0x5da6d1c58313f5 0x41c5804da581ea))) (q (q (w 0x361e6c384209603 0x106a6d3c4370d91 0x25926d4c30105fa 0xf226d5c26904c6) (w 0x13342a54dad86a2 0x9d44764daf8996 0x9d42a048ed9132 0x15c427082ae9b63)) (q (w 0x11526d9c41d0842 0x35426dac53500d2 0x7cc2734db79a9e 0x31161348c449b73) (w 0x261a2e3c20b0b8d 0xebc5814aed95da 0x35960458d649b77 0x29b26dec1b50dd1))))) (q (q (q (q (w 0x6e43754a6d8216 0x4142ed4dbf8362 0x36f66de870c8bb7 0x370638381b90e55) (w 0x28e2352c2810d49 0xb6c4b54a398502 0x16642bb82129b87 0x2b9627a8ae49b8b)) (q (w 0x1f543eb8dc30fb5 0xf644a84dc78e6e 0x15d26e4c4371446 0x1aca6e5c3f507fe) (w 0x12b26e6c14b029e 0x42c0624dcf9426 0x37461a4841a818b 0x1a926e9c2810de5))) (q (q (w 0x203c1904dd585b6 0x17541744dd790a2 0x376606f80f48bab 0x14e26edc14f1339) (w 0x37762d1859b1b66 0x221c46c84491a25 0x8c0f982ef0c82 0x37746d5891b055e)) (q (w 0xc742b883cb08ae 0x166c20e83f5092e 0x36ae48d80229a27 0xb541b086c7041e) (w 0x1f8c39c87ed0fe6 0x166c22b8d130f86 0x1a419a85a70b46 0x10841f0815f000e)))) (q (q (q (w 0x6240c38b91083a 0x12c40cc81c3038a 0x61e08d85a70b36 0x2e340af8105163d) (w 0x344e01a815c963f 0x36f26eec2cf0d8d 0x6c439b4dbd9b7e 0x18c6a64ddf8e2e)) (q (w 0x22cc68984209bc3 0x121409c8d4d1836 0xe24254817b163e 0x20e46928c8e963f) (w 0x248a647c8670e16 0x1f2c3ea86d18da2 0x219c49188389a27 0x166c6f08b1e9a9b))) (q (q (w 0x61e0c384a90b4e 0xd242cc85690835 0x2e2c47b4b1f86a6 0x372a5c5c10d0ab2) (w 0x2e2a6e5cafb03be 0x356c41c4b8b830e 0x1cdc17887d69ab7 0x1f2c3ea86f30fb6)) (q (w 0x1f8c3d387389bc3 0x243432082ef0f86 0x318c12b8625110e 0x36cc157853903e6) (w 0x20425d8497063a 0xf2c1fa8571066a 0x1074210819711fa 0x169c2d18457021a)))))))))) (q (q (q (q (w 0x166c5c8899d000e 0x20ca25dc4a90332 0x61c25d4d439a86 0x4340c844bb9716) (w 0x12ee0c384bb1717 0x36ce1b0820f11a1 0x35346f1c4491a85 0x2e2a6f2c8f1121a)) (q (w 0x61e0c384bb0386 0x108225dcbe10a9d 0x20ca6f3c0350062 0x83c43b8de993ce) (w 0x27b617689ed0c82 0x1f8c3f68a470fe5 0x1daa6f5c7ef0e72 0x1d7c3b48731148e))) (q (q (w 0x190448e82ea9bdb 0x37b461a8def90ee 0x82c0ad84969be3 0x1a0436d8de282b7) (w 0x56c15d86370c66 0x1e220adc3cb07ea 0x43c33186c30ea2 0x2ee4157449781ee)) (q (w 0x10745e085711bc7 0x15642d18407092e 0x23c448e897c892f 0x25f643b86410bf6) (w 0x372400889390391 0x20e26f9c4a91b5e 0x1d463b788670ea2 0x125c2cd8b911be5)))) (q (q (w 0x37d622b81870332 0x34ec07b815b0839 0x24746f880811bde 0x30cc2d3859b08ae) (w 0x166c6f585a31bda 0x115c0cc84970b46 0x8c2b88b6a82b7 0x3dc685841d0842)) (q (w 0xd8434189ab1126 0x219c41c8d5b1a9a 0x1c6fa815b0ede 0x61c2d18457092e) (w 0x56e0cc859b1722 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,282281160255049905683988545575),(1,3874275668825586860071),(2,14794586003383372562438),(5,15302230151),(8,15302230155),(10,15302230163),(12,657604719695413264),(16,14362820694),(17,1425454),(21,13355929156955450859567),(22,13423141001),(27,7969961822627082592394),(30,64987068462619518303322247),(32,82209907429036953385967623),(33,72846451646456524242100418),(39,8265123232005697019962),(63,240188176272918691969226989599),(94,940939013525403965817992208413),(98,972895727750733959),(106,526983834202955827),(107,127242468005662085500534803),(109,8412728728487684751520),(118,703177750965524787600633831443),(142,123615100178952994481725446),(146,132506990543049),(148,117570471193471488694116358),(155,1338782645162543749576811622776838),(173,40379864461363033056567426808833867835),(174,64080595611984007657504902),(182,62871116281940435107168392),(190,1139542662556877013),(195,601706869324490920552125972639),(206,86871888756769),(211,6509830175),(217,1080949679992872993),(221,648571676950536217),(234,2312459644815663473041492838440974),(236,873790146729820294),(237,873792345753075846),(238,873796743799586950),(239,124804368777350),(243,18943669410322359606202808424385077282),(245,122105197422654854925770786),(246,873793445264703622),(248,1597612),(251,1324114368224616454),(256,73148498426724169733521542),(257,34156102444244243623182365),(262,2170465435547780508135207559380998),(265,4612208486566060326944),(266,309514329630174497402702397472),(267,10994736881380184383498),(276,1053944578930204810),(277,1053944579064422538),(287,15906668715),(291,623988277693617480518136447124),(296,1059696320886729280101571313679),(330,526983834202693650),(334,133053390676114),(335,981871590654828571),(336,1393951762278700316422382197580195337890816032),(338,63140865383266934065693321275441217602),(354,842269348727054478),(376,37783101309053012338253841),(383,128657491845258),(389,2974049),(390,14794739153262386675778),(405,12027736550504451858438),(407,972895730502123655),(409,117661167575174),(410,126457260597382),(415,1360122824748253201),(419,8892393620597372199057),(421,1035946125889290383),(423,1630345),(424,138554707157193),(426,1094502817254269129),(428,15637487750),(429,8560262142083443261511),(434,1085495067303846033),(435,12765628834200420605963),(436,12175328519691929477130),(438,119860794843274),(439,131957033582792),(449,1445708812606111776),(450,8892326058356624605360),(455,14020088509750865256508),(457,596756919013758955509357436960),(473,111234162421339913628229664),(487,12986944725439260139545),(490,12470512451469814947858),(497,1089990970954121427),(498,981902380739747986),(499,1089990970819895442),(500,7017998479299053705291418459914246),(503,963823652343128097),(505,73148498570861897797746822),(512,6936696433977169428620),(517,3579060207449847095310),(521,10551929462364255281166),(522,8560329705974465749190),(523,119861331779735),(535,247614909629780805311978291224),(536,72846193360509896198996128),(543,123159866687693),(546,9298244509318174679241),(552,133055739748507),(567,2515266406971510306941989988876316),(568,623994626103886146435678953666),(572,9335156008563756302530),(573,247605539200129040543652315146),(574,127006881423459),(575,8412710713539151020189),(582,76473561164692741804105885),(583,2744641),(585,1135030266232520860),(586,4169401058205087563793),(587,4929165340834411409605322223345696),(594,2535581007247682056356713288040480),(603,194621209362531),(605,72846414644858892733243558),(606,16242229475),(607,16242262243),(608,282282671486287045049010356255),(611,35365286459720864111280180),(632,4169432588352093552672),(633,1621353597059530792),(635,9298244509318174605513),(638,123616834470152191827386402),(645,16242204843),(650,1932097572362125344),(651,1657393389933232205),(652,13577366650333239771233),(653,13429734148749316948012),(654,307042076882487431396084695084),(655,13429788193594314162220),(656,1139543212648358064),(661,1139543212379734221),(665,1135039063399415980),(666,8633913992245169733770),(667,1080994218401956012),(668,76171219020335037466517712),(669,1135039063399211180),(671,15237420464888927748127),(675,1099010816136118481),(683,9039954058540412846240),(684,133605160050835),(688,34155733468806181718056982),(702,1675403390463148084),(703,1675407238955171892),(704,139104530268376),(707,138554908754131),(711,224308023312470),(738,14351864145614343323654),(739,1860080661596823626),(740,14499438098204019736582),(741,1683603422718953213516427619811334),(742,117269494144196338226946082),(743,14942159955973048975366),(744,15089733908562725388294),(745,15089887040847405711394),(746,202864257892400),(747,1932159145617358880),(748,3547451),(749,1094493471136538771),(751,3350797),(753,3481873),(754,111526358554691710335696904),(755,708169408146739459364267352096),(756,14462634676551925514246),(759,3449113),(760,3547417),(761,851283144514707486),(763,3416349),(764,3023135),(768,3514655),(769,1950141653927059470),(770,1094503917571203273),(771,14794739135668052885538),(772,14499591248083033849922),(773,219909976801366),(774,215511930290262),(775,788217906391629963),(776,3186983),(777,1026923531123081358),(779,3350823),(780,237499880882190),(781,3219755),(782,194068164771872),(784,3350827),(785,19647258394225192691089440),(787,3481903),(789,3547439),(790,120411020517523),(791,11142306355109513519118),(792,127558852329543),(793,3383611),(794,2580783),(796,4612203982417885093917),(797,2515266397298923014271456770277404),(798,3350845),(799,80273610948675),(804,3547457),(805,3187015),(806,4169450606599229603872),(807,222109000056918),(808,14647165200672710262850),(809,3219811),(810,14942313105852063088706),(811,15052993570294320398402),(812,3219787),(813,127558852591751),(814,3285319),(815,2069018727022511956627962493747206),(816,3252597),(817,711649014735487006),(819,3023183),(821,3481935),(822,3514703),(824,282280555275775397087943393298),(827,309519165923789298674753200160),(829,1089990971155439762),(830,2842911),(832,3514715),(834,139103791939797),(835,1035908187906162790),(838,34155991763778153507848224),(840,4169450606599229636640),(841,2842945),(843,1089951383434608754),(845,87971601793171),(848,100953275899650754803933258),(850,309519165923766788923356315665),(851,32644945066125572801159182),(852,32342381650910976496189482),(857,1080944184179867760),(859,8265127720761850642528),(860,3481963),(861,702641815480746012),(864,3416435),(865,1053922586415644778),(867,27808651491857247890653210),(868,1876184),(869,15705358563),(870,26296350451642499535708185),(871,436897544447148049),(872,3948017612972710477850),(873,11585118278274758623261),(874,1085489020191482032),(875,97866602373255),(876,15302287532),(878,1715933586945441880),(879,4612122915974116933661),(883,1288047087694594065),(887,1558304301049856026),(888,9335079445721091948704),(905,80273610948632),(921,1441187618846146589),(922,309517351944471313702795296782),(936,5111746641950893403424877642514454),(937,596757225045801650684908077250),(952,132506655146182),(953,127558047432916),(955,837749804301860922),(957,80273610948672),(959,1657386792259428400),(960,126457998590099),(962,14362706006),(964,981864992377716826),(966,1008886590141939808),(968,127005539819670),(970,109411771653769707727052827),(972,34156139261156903793066016),(974,72846193360510444545245341),(976,66497856896837421320347796),(978,16912842876),(979,12765561280206010277917),(982,1445717609303212064),(983,14206428078128464511811598),(984,968361341394993287),(985,106397794988025603334340622),(986,15938423776683032313870),(987,563003285641371677),(988,118211594018951),(989,648596970684858415),(990,227054520418318),(992,176476985540622),(996,963872581348958266),(1038,96768164479022),(1079,1094495120471548102),(1080,95667176218673),(1081,1504264404458881094),(1082,1026942225639678146),(1083,3383583),(1084,2629919),(1085,69521536631065378811347138),(1086,1292568831210160160),(1087,10551947470165694996502),(1088,238048629882912),(1089,157784281055264),(1090,8264979067335235330075),(1091,3383599),(1092,12986944725439260139551),(1093,8486484160886587252763),(1094,29319845736439718850330655),(1095,1878135743177261116),(1096,132506654843053),(1097,3547423),(1098,1058448728514674830),(1099,309519165923712734181814820878),(1100,1441214007527989280),(1101,8855419025868775497821),(1102,2482463),(1103,8855139778499468304443),(1104,176484971577358),(1105,10551947470165694996494),(1106,86441775180659589822799886),(1107,11142315338119512449038),(1108,123155906691105),(1109,1013406134097330321),(1110,118208171557006),(1111,11807051242930184871984),(1112,132506722082992),(1113,118211527385238),(1114,126457864577158),(1115,1364608281359892494),(1116,2170378777931900061016850704842769),(1117,37782510824073876090470431),(1118,127558852821167),(1119,1017875095282516014),(1120,19647258394216945615552526),(1121,3121505),(1122,963850593868234838),(1123,11806208973588706623517),(1124,3514721),(1125,4169401060404110942240),(1126,1445708812874547232),(1127,1085491219751575712),(1128,2951812344557387202574),(1129,3874280170224311721998),(1130,1292586425543950368),(1131,3121473),(1132,3383643),(1133,2892123),(1134,309514329630138468605683433504),(1135,3416379),(1136,2580767),(1137,3121499),(1138,1134987379708313724),(1139,539769061058762446553242501160),(1140,9335079445721964413122),(1141,29319845722916825407553568),(1142,4169256920475211399182),(1143,3416427),(1144,3416445),(1145,14315123807345938333762),(1146,10603995169),(1147,968356393055764614),(1148,842260551895662682),(1149,1855551770315939872),(1150,788217356300238987),(1151,842269348257251467),(1152,14430003350),(1153,16242098240),(1154,19647258394225192422604814),(1155,3383631),(1156,2892111),(1157,3579064711052024610830),(1158,3416411),(1159,1135035207524417638),(1160,2744607),(1161,2951794321361710825489),(1162,131951059804241),(1163,788225053955334286),(1164,127558852591791),(1165,127005338452110),(1166,1134992872366907451),(1167,8486340029205837258813),(1168,8929061886975671803965),(1169,1558304301117038618),(1170,15503745190),(1171,2398292919958622093326),(1172,11843372707404541722672),(1173,842269899086766219),(1174,14508844000472858901004302),(1175,1085495067303862445),(1176,9334975834338937225364),(1177,972895731307430035),(1178,16242098279),(1179,8486340030308973068315),(1180,1085484071449370769),(1181,3481969),(1182,1914091971019407408),(1183,1135030266030686301),(1184,3383659),(1185,131953275003024),(1186,94905289007684416478355482),(1187,1441187618040840209),(1188,2398292928205429145614),(1189,3023211),(1190,2974017),(1191,209461327659040),(1192,8486515702034146590914),(1193,9298244509318241452204),(1194,2398346977998832664602),(1195,68917073721255861844885649),(1196,2028404384168011861222355525255174),(1197,132506990542897),(1198,11142315338119445266446),(1199,19647258394225192691040270),(1200,2951812335760220307470),(1201,119311374540934),(1202,1080959577744744497),(1203,1950091627960090666),(1204,1080943079768596527),(1205,14020088508102268911676),(1206,13577366650333239574576),(1207,8412728729038447247554),(1208,702630265642000443),(1209,118211594215559),(1210,100953275899622720009322576),(1211,8412728726839155589314),(1212,1013430876397363357),(1213,1026944424662892738),(1214,47691166112753945995491317746042888224),(1215,11141300275),(1216,837728358858350635),(1217,9298249011818089087188),(1218,534827880072597838668734529568),(1219,9003092098339969892552),(1220,1058442130840871051),(1221,1035925782508257414),(1222,8486285988213157945478),(1223,8892357587952331268290),(1224,1135040162575352020),(1225,87421711687819),(1226,133603213492374),(1227,123709555318944),(1228,123709823721632),(1229,842269349196734606),(1230,1013397337668722827),(1231,1445681871819456526),(1232,13577312604388663763017),(1233,1094495120471548054),(1234,783707158931955850),(1235,127558851551271),(1236,10551929440923711389721),(1237,27808651491856696322809878),(1238,18136064199188913963876366),(1239,1292566082363932698),(1240,2730433392477196206094),(1241,123709488251030),(1242,1441220604597633053),(1243,1080987620124303517),(1244,4169401060405654667278),(1245,13356005721448725102666),(1246,132506654998704),(1247,12765628834750780399645),(1248,87971600752655),(1249,29319698112917294823981078),(1250,29319698112917294823981070),(1251,104577987070891935062900751),(1252,10551803340134145040406),(1253,12765709902292852490266),(1254,1562802403186245664),(1255,10551929449170115747865),(1256,123615100291544634567647238),(1257,13577312604388260847663),(1258,986376289995956366),(1259,1585329197751697440),(1260,3579064711052293357600),(1261,1657386792527921249),(1262,1441220604597805088),(1263,184172560121888),(1264,1085494518957654216),(1265,596756919013758955509357445152),(1266,37782916796576828725092377),(1267,10551947470166701637663),(1268,8486475169637500256450),(1269,1950127362490499101),(1270,318540519436345691556885389946429114671130),(1271,1657439569421631592),(1272,118761685926023),(1273,9298244509318241714380),(1274,1292583126337929242),(1275,851729648801046377260975841287),(1276,4169450606599229489222),(1277,73753330469601033963888840),(1278,123709823836368),(1279,1562802403186180128),(1280,123617277192009961460531234),(1281,130307229155533),(1282,122407096840658888262115334),(1283,8560329705974331408578),(1284,127008023134343),(1285,134156593717464),(1286,1855536378965262368),(1287,94904624852840169098043423),(1288,183631797157902),(1289,8412728729037172129949),(1290,68917073725758914401157277),(1291,12765561280205473407007),(1292,436899746356125713),(1293,132506990731472),(1294,76171219020334487710703824),(1295,4612172457219889520669),(1296,1094507216106168533),(1297,1094507216106094805),(1298,29319808829428677921341469),(1299,8117288055794293702795),(1300,309519165813032273038830600224),(1301,12765709907790410276893),(1302,1441187618846318624),(1303,87421308977238),(1304,66498742218955219549765772),(1305,123708816728209),(1306,8117414157133615824923),(1307,29319808829438023770046493),(1308,1657386792527601681),(1309,2951812335760220307473),(1310,981886983818403975),(1311,4169297444625050714129),(1312,15302230187),(1313,4169297444074959347729),(1314,792729752825897095),(1315,4612194984015260246045),(1316,1504258905759424519),(1317,72846045714490915384860847),(1318,238048629981216),(1319,157784281153568),(1320,4612208486017445355549),(1321,102815478497427),(1322,27808651527870649867649046),(1323,132505111232621),(1324,1085463728873414798),(1325,1445717609772875824),(1326,7342218522535402225678),(1327,12765709898993713274909),(1328,4169432579004432777248),(1329,2398346963154150572054),(1330,118761684787223),(1331,37782510941170765541007377),(1332,277331515939597768003812868140),(1333,1080987619922960528),(1334,968361891486376071),(1335,1089973375546343570),(1336,1878069771875745852),(1337,13577366650333239771216),(1338,118761685434451),(1339,118761685926055),(1340,8892371099301237678290),(1341,8117522258918036971660),(1342,968382784086392978),(1343,7383693401798483610300883088785451),(1344,1085463729074946190),(1345,100957333674372041076719688),(1346,1085463728604979342),(1347,127558852821031),(1348,1932097572630626384),(1349,34156102444244245569650720),(1350,60148007565958772825915424),(1351,1013397337870123150),(1352,1441205211435073561),(1353,14020088509751939129436),(1354,104580053358429769665429575),(1355,8929206035155875692742),(1356,1085494518957662409),(1357,118210050703507),(1358,1089998115900219527),(1359,127008761372873),(1360,1445717610041507888),(1361,132506990485680),(1362,1012735900393173226457181380626),(1363,122407429021691294629068866),(1364,100957481266341228285886534),(1365,31738066224962816010682402),(1366,37783211944482009621430304),(1367,1445776982931079200),(1368,194068164870176),(1369,1589839392301080608),(1370,127008761258150),(1371,127008090284167),(1372,29319845686869884500394006),(1373,8892357587952868016288),(1374,1630361895557619754),(1375,1089990971021205705),(1376,8929264583050610270409),(1377,29319845736440270149992480),(1378,2535585954170733696622377113436174),(1379,3579064711052293046286),(1380,7711175922556344959008),(1381,1040450275608092807),(1382,76171255886792789954470087),(1383,127008023060630),(1384,94905289007702009469853725),(1385,4169450593403546238990),(1386,1589839395187032124),(1387,37782916796570231252451357),(1388,1585386372356243488),(1389,10551947455322220896270),(1390,11621863147636018077725),(1391,1360178899908419598),(1392,8892285521011236274349),(1393,1026940026482163906),(1394,8892371099301304778946),(1395,9298249011818089128152),(1396,76171255945347832521400536),(1397,1135040163179331785),(1398,623994928667391452268266717384),(1399,1657454962584191024),(1400,11806479192865622065184),(1401,8633913992795529773222),(1402,1441220604597854240),(1403,19647258443765338347929626),(1404,8929206034601757237383),(1405,873796744135131270),(1406,8633913992245169840270),(1407,1035946125889290374),(1408,1035948325248065670),(1409,309519165923712737481087778833),(1410,68915929842958964584693894),(1411,981838051121045537),(1412,1008926719497068587),(1413,11806208973588706598929),(1414,968376734960574611),(1415,5866744734858665967640),(1416,571997215223571449766892273814),(1417,12483657786),(1418,8855274904080005603375),(1419,128107534688406),(1420,73148498426724169733521551),(1421,127008760782983),(1422,972895729025728659),(1423,1094493471136948425),(1424,96718677547955175890878481),(1425,118209446797447),(1426,716157012677836886),(1427,132506655146150),(1428,10066747431),(1429,15436791872),(1430,131956832125040),(1431,86871082655759),(1432,1657386792259026961),(1433,1008885488952279121),(1434,4169401058205691543566),(1435,8929061897423448850567),(1436,126458199785502),(1437,8855274911783164182555),(1438,12987070831177165439005),(1439,1504264404458881038),(1440,86865713946639),(1441,16241754226),(1442,126456320155706),(1443,788217906391597191),(1444,190770636734478),(1445,125356138160300),(1446,11544018974),(1447,37783101309046965628436494),(1448,37783101309053013345042446),(1449,1409088),(1450,788217355763310656),(1451,72844938756707060769087634),(1452,842260551895662656),(1453,1040455773099180166),(1454,1094503917571063974),(1455,91270203826323),(1456,6862977020473640075402),(1457,52594139911488624389079174),(1458,9298172442926029996188),(1459,8264857502583775559738),(1460,900829338626482310),(1462,1585329197751664672),(1463,123159598211216),(1464,1589823999741927438),(1465,1504261105521393734),(1466,1504261105521393678),(1467,968361891486474387),(1468,1292559484488859662),(1469,8966153565944704819334),(1470,599227965676762812595817373842),(1471,968370137823658119),(1472,968361340858089606),(1473,126458200014906),(1474,1099005317168554151),(1475,968361340858146959),(1476,968383331963191431),(1477,118208238706842),(1478,76170628652458287555674268),(1479,1625855543258439686),(1480,1135028616763613340),(1481,8633787863964255625246),(1482,1040455770549117063),(1483,6457072074813548388382),(1484,6494042137350181625991),(1485,1044962120163614886),(1486,8412728724089973784721),(1487,1085464828720693278),(1488,1062978720112394410),(1489,1085464827579736094),(1490,9298244509318174744777),(1491,132506990731440),(1492,8597223194671640666322),(1493,72846193360509896266252482),(1494,126454441336862),(1495,981871587366625310),(1496,8892357580805304238225),(1497,599232500292505206097327055048),(1498,554660008236435886282902691976),(1499,9298140884736309698590),(1500,118761685573767),(1501,131955691233424),(1502,623994928667400459467789893776),(1503,1135035757280059467),(1504,675620217716523094),(1505,7932901688646181142558),(1506,8597218685024632193218),(1507,1053965465221275735),(1508,1089994262777110615),(1509,96768768655499),(1510,1630433368712503370),(1511,69521204589670402100478086),(1512,8892344068353730928655),(1513,129203220398110),(1514,968376734893326470),(1515,309514329630138468605683433501),(1516,68917073721255315042222240),(1517,1288055334098952214),(1518,4612208486566060097565),(1519,1134986279256858705),(1520,8744810635517526139046),(1521,6494042135150621548688),(1522,8965923860374885548096),(1523,1035946120788467735),(1524,16175112368),(1525,37783101309056312685330464),(1526,87971601817747),(1527,133601804148883),(1528,8965905841027768508480),(1529,13356005721448725102634),(1530,702614872478982169),(1531,720663362090942603),(1532,788217906391654539),(1533,7158124917955404873866),(1534,13087531094),(1535,8560329699376321912966),(1536,1134960438653182016),(1537,8043492070650799120522),(1538,1058442681200779430),(1539,14056981992950078890013),(1540,68917073748281861346967709),(1541,13577366650333239312401),(1542,8486204904174586142811),(1543,1859756),(1544,15302230183),(1545,1089950282312196177),(1546,1094495120471548039),(1547,1012654900665982928595003260938),(1548,6936818042713054355603),(1549,85222285762590),(1550,1932106369059192864),(1551,96218677100679),(1552,183632468164622),(1553,117658348314654),(1554,133601266843678),(1555,86869069873182),(1556,212945635287595744712930181126),(1557,968361341193633816),(1558,15704883306),(1559,1085492866535792785),(1560,126458467868762),(1561,981870484633411611),(1562,86446239585456102966550542),(1563,126456320385082),(1564,1089950282311655439),(1565,2398346971401226027025),(1566,1008926170479853643),(1567,1504258905759604750),(1568,128658296430698),(1569,76472970819351583693226144),(1570,96218407903275),(1571,1008927826593251472),(1572,15033794656),(1573,711654509138894875),(1574,963872585442344983),(1575,264946673646399610962649014289),(1576,11543904272),(1577,15436447846),(1578,1094495120404390089),(1579,1589796509132775446),(1580,1504242962169978911),(1581,1008893184392421391),(1582,11806425149670160719904),(1583,197919140020263),(1584,292759816382890001),(1585,131951059410991),(1586,131947905556544),(1587,12987070839973862924320),(1588,79169132552207),(1589,14905473674646081077292),(1590,126458870521952),(1591,122408351372412926619615298),(1592,34156139337732941200875552),(1593,3579078221848289452046),(1594,123315045737123898500644930),(1595,8560329705974331482306),(1596,1288112508703596570),(1597,12987485162342346924063),(1598,788217906391629969),(1599,1040455773099180175),(1600,12987070831177367158816),(1601,20771215915288153484462596383238602758),(1602,72846193360501099166449824),(1603,76171219020335037667475627),(1604,1085497267669303441),(1605,11142545051387255144486),(1606,963817603619627039),(1607,5111746641951926511182591520276527),(1608,309504656636945369757439410190),(1609,1657386792259166225),(1610,63145348290970494991996903881989120026),(1611,73451135912689123716636866),(1612,45639163565476566330982414),(1613,106390084321065885076029457),(1614,68917073725761113021481105),(1615,32342160285446053338259470),(1616,34154552751076428336021521),(1617,12765583798204147130397),(1618,1585386373430124576),(1619,11585118260681968443421),(1620,29319845686869884500394001),(1621,226503757791264),(1622,8412728721889943617693),(1623,1360184397399375886),(1624,1085491220019667089),(1625,9298140877039728304144),(1626,391236204469162750377305006122),(1627,8966176092743229816966),(1628,9298239962829606625341),(1629,12765628834750780629023),(1630,8855419025868774957083),(1631,282281160255203046215408746562),(1632,37782879876034095910985742),(1633,11585037196439035723823),(1634,127008761045097),(1635,76473266003276763569168541),(1636,202864257794080),(1637,4169450606597081792544),(1638,15571148995),(1639,96723363809133160428855328),(1640,1085494515601875115),(1641,37782510941182860168790047),(1642,126457260597387),(1643,90068331206513149497139210),(1644,16242229462),(1645,16107536496),(1646,9298244509318241558704),(1647,16980426966),(1648,1139543212715327664),(1649,1945623766286172220),(1650,12359732910583863271455),(1651,16242229312),(1652,981870487184056384),(1653,12765628837499559469085),(1654,15302271147),(1655,10551803340134145040398),(1656,1504255606821888014),(1657,8855491099955487432747),(1658,41875550224941885146564326238527291406),(1659,708177872841491411418101317646),(1660,837756396002205711),(1661,15200680128819680215100),(1662,131948912320545),(1663,86867928686625),(1664,14631141466),(1665,15435980864),(1666,9298239962829606887517),(1667,1135024762163830873),(1668,71636529450430093679771784),(1670,126458468679770),(1671,138553901891708),(1672,1035883995898519639),(1673,579421831705330136513646116890),(1674,16308322368),(1675,32342160285446053338234894),(1676,9298140900131283918875),(1677,9298167940976811344081),(1678,118207567437958),(1679,1089950282312065105),(1680,708174246064032542235635736590),(1681,34155733468821026131673119),(1682,9298212957725321977899),(1683,4908915117671781285189107621953674),(1684,73148498539327906729279638),(1685,131956831314032),(1686,133057014972528),(1687,16308191256),(1688,8043618171433854951451),(1689,13614161041142954975246),(1690,34155991790795351010713614),(1691,11142545068429752524842),(1692,111225787599529899735777297),(1693,86446239585456102966550550),(1694,14508844018487257410519054),(1695,128658297241706),(1696,1080981565830078553),(1697,940906974040123966614305194044),(1698,126458199769116),(1699,309519165923789306921090285597),(1700,986376289995858059),(1701,87971601719431),(1703,968361891486384273),(1704,7932883666001871372422),(1705,1040426632349933706),(1706,873792346625597578),(1707,8634085101539662078048),(1708,139103254167648),(1709,9298140883638609731611),(1710,8043618171438351753274),(1711,102261091418145),(1712,1134993977985957921),(1713,1080950782457413665),(1714,4612194984013112664081),(1715,1040456873416507564),(1716,8486484144393913065499),(1717,873801144060690566),(1718,12987070831177367224352),(1719,73148867537270222741454992),(1720,1134986279256317967),(1721,118207567044691),(1722,716158662750658705),(1723,1445717609303179296),(1724,1089987120783999126),(1725,72541415948638605697663088),(1726,8264929563478026584207),(1727,842258351797813276),(1728,6899798441129537486876),(1729,79171347284001),(1730,986406526565703814),(1731,8486475169637432737926),(1732,12766200861172085293082),(1733,5829828728713110102049),(1734,34155954793706819976044558),(1735,968370137823658123),(1736,1085463728873414795),(1737,8486470643493857550470),(1738,69521389057112789134934210),(1739,79171347292193),(1740,125904685375521),(1741,235299850911776),(1742,120408268652679),(1743,1013397337870090382),(1744,102815478538390),(1745,601711403128400909682379235528),(1746,66498742345054909403119756),(1747,15369773271),(1748,14497276099),(1749,127005002678318),(1750,9298249016214860431504),(1751,16175112400),(1752,13577312604388730609711),(1753,32342123342433154566053902),(1754,38884381549102805915778324874065657998),(1755,7932883666001871388806),(1756,1044962122311188519),(1757,37783101309038718284464145),(1758,85771571175457),(1759,702640711069343769),(1760,1080943082922844193),(1761,114852565058373786924490781),(1762,70125667094088869978013728),(1763,7707939643711617683618049972248634),(1764,73451135885660378321453250),(1765,601705660103415278613782675590),(1766,8855279415932480438384),(1767,68917073725754515951714461),(1768,972895731106586825),(1769,6862837375893064073265),(1770,309519165923766788923356061713),(1771,1080980472493310064),(1772,14228807829),(1773,1013412731167056011),(1774,309512818472836928721450778650),(1775,837755296960430113),(1776,5111761502069281994993905250607162),(1777,972895728958619783),(1778,8458388799046729633384101302468634),(1779,118761685377159),(1780,708172432674942803185632542751),(1781,76171182126839188632895547),(1782,594281949060922058407085039646),(1783,10589566091181649518624),(1785,330794508204614602383203704783657560670347)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2576238,get4 s2576238 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2576238 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1ddc2b8810f1bc5 0x166c50e8df313d2 0x1f442ac84a90b46 0x371c3e14b6b8b4e) (w 0x26fc46c86db16d6 0x1d543e587d50e6e 0x169c2d1845702b6 0x56e2cd8b91030e)) (q (w 0x37b469d8def1bd5 0x291c39047518ea2 0x37b40cd8d630e52 0x1cdc0918d12948f) (w 0x1d225b5c7550f96 0x30cc52387410da2 0x37243a88d611bda 0x107419180f716d6))) (q (q (w 0x2e341cf83f50836 0x115c5c8815b0962 0x61c2d385a30b36 0x1bb46dd875682b7) (w 0x11223a8c7690ed6 0x28fc3854b6b8262 0xe6251fc199038e 0x12c41cf8b9d1ae2)) (q (w 0x112c33f866b147e 0x20e443583610262 0x28fe42c876f10ce 0x19f643f867d16d5) (w 0x36bc29c84fb1425 0x2d244914b8d8952 0x1c0409883610112 0xf0c4178765109a)))) (q (q (q (w 0x12c25c8c39f131e 0x121422b8b91171a 0x1c046dd87e8971b 0x1c0650a8dd7109a) (w 0x1bf441a8dbb0fc5 0xa044574b919066 0x19043f688630e0a 0x21fc4d5887706c2)) (q (w 0x2c5a457c41d01ee 0x15a433e859901ee 0x168c2cd88af0796 0x71c3a887011722) (w 0x121422b81990952 0x61c0ad8b8d0912 0xf22254c59b0b46 0x1b245ce4701963e))) (q (q (w 0x121425484b10e02 0x61c0ad8b8d0912 0x2e3451f859b0b46 0x61c2d1859b08ae) (w 0x14e2254c15b090a 0x284c242898f09f6 0xebc5a747018fa2 0x1f0c37982810112)) (q (w 0x2c7c2584751838e 0xd8438087d70ea2 0x1f2c3ea87db1426 0x56c25487d10eaa) (w 0x169c2d1859b030e 0x1c141d688dc82b7 0xcd20c3c8410fda 0x43445684211bce))))) (q (q (q (q (w 0x14e450e84fb0953 0x124c0b585a31b5e 0x346a380c59b02b6 0x70438088af96de) (w 0x1c062cd815b0926 0x241c46c89c70739 0x4ec5dc81d8938f 0x15c408684a9055e)) (q (w 0x287427d8bc507c2 0x36bc29c815b0926 0x372a1f0c5a30b36 0xfd44c9841d020a) (w 0xf841c4849116de 0x56c2498701018a 0x2a545b943e18b36 0x1c061b0890711b2))) (q (q (w 0x264c06285db11c9 0x1d641508756947f 0xa8633e87610ec6 0xa843af89270fc5) (w 0x3dc1348023165e 0xfd42108ae1050a 0x2f1419a80110796 0x125c0038a1d09f6)) (q (w 0x14f42aa84571152 0x22bc6d7853907c2 0xa862d1859b02b6 0xd840448ce519e1) (w 0x1dbc43388390e16 0x166c22b82a1108e 0xa861f0815b0b46 0x19f642081ad0fd9)))) (q (q (q (w 0x1b42457c1ad0fc5 0xfd449c46d18262 0x28745e28b4d152b 0x168c2cd8daf0a72) (w 0x2f1454a8010963f 0x14e422b8497143a 0xa842d1859b1b5e 0x694391449787c2)) (q (w 0x2c7c24b88f50fca 0xf8615083e102b6 0xfd41ff8a0b13d1 0xf841c483c10922) (w 0xa86150815b0b36 0x210c37f8b331605 0x1c0450643e18fca 0xf861f0891507ff))) (q (q (w 0x218c3828281030d 0x2c0a0c3c3e10fda 0x1bf441a87e3122a 0x61e0c3882b1066) (w 0xeac4eb87010d11 0x1e24359878d0d86 0x61c0e08993018a 0xb3c59986a4830f)) (q (w 0x1f9442188410dfe 0x6fc4b5870687c3 0x183c4384497859e 0x1fbc3bd896d0276) (w 0x66435a86db092e 0x1bf40df87e2892f 0x31438084968c1f 0x6fc38244978332)))))) (q (q (q (q (q (w 0x245430784970fda 0x1c0467d449787c2 0x1b0c1d582cf0c1f 0x1e24359877b0f1a) (w 0x66406284971326 0x168c22b85db030e 0x56c2cd82a10926 0x285c471896a830f)) (q (w 0x210461e8761059e 0x125e3f288431056 0xb3c352c6811b35 0xeac3b587ef142e) (w 0x2b52506c36107fe 0x1f8c4eb8511059e 0x3792506ca0d106a 0x2ae434580f714ea))) (q (q (w 0x4c416783ab13ae 0x1da441987ed10c6 0x168c24b859b141a 0x1dac1d5860e941b) (w 0x2aaa307c2cf035a 0x82419d82d109aa 0x1464283896b045e 0x24ec35c86db12da)) (q (w 0x144433f88d90da2 0x1fbc3bc8a170756 0x8261b0860f0eae 0x1da2117c8af0ebd) (w 0x8bc104860f8cfa 0x115c0c38497141a 0x61e0ad82a10b46 0x6b43858a3f0edd)))) (q (q (q (w 0xeac1ff8199037e 0x219c41c886b0fe6 0x168c22b8187108e 0xa842cd815b0926) (w 0xeac6bd8914830f 0x264c06287768413 0x6fc1ff40c58382 0x176c062422f875a)) (q (w 0x24e458940c58b4e 0x14e450e8bc507ea 0x1d540d683ff073e 0x8bc37987d1018a) (w 0x1f343e585a30faa 0x124c0c385a708ae 0x169c3e1859b02b6 0xb9c3e140c5830e))) (q (q (w 0x1ad436d896d12d6 0x1f5c1d583ff0e02 0x1f2c3ea87db018a 0x115c0ad81870f9a) (w 0x3162d385a30b36 0x23641cc89c11245 0x248a0adc361120e 0x10dc062418791b2)) (q (w 0xea40e086fe845f 0x141938b73138e 0xfac1ea86710ce6 0x111c2dc81350266) (w 0x241c46c88f11246 0x9a457886410c86 0xdc41c482cf070a 0x20ec3fe878b0fca))))) (q (q (q (q (w 0x8bc2498491108e 0x155422b840706c2 0x4ce2cd80c507f6 0x31409984371055) (w 0x168c21b88408267 0x1bd2099c0c50266 0x2b443738023050e 0x9a457887390eae)) (q (w 0x231c3f941359896 0x224c2ec81350e9e 0x312c49186830c92 0xa1c37e413584d2) (w 0x25f44f686e70046 0x20e43f18c33059e 0x1c12150c2690ebe 0x27b43738023050e))) (q (q (w 0x219c3f682cf12fa 0xa8462581350ed2 0x36bc1c28a1304d2 0x4d622b84a7086a) (w 0x1a0c134864915e1 0x1d841c48a17070a 0x20ac42087e5187a 0x4cc09a8491108e)) (q (w 0x168c06283fb08ae 0x1a4c49141338b36 0x1b943248af4826b 0x210c16782a192d6) (w 0x8bc42388410fca 0x4cc2cd85a308ae 0xc9e24b88468267 0xdc639481b10e91)))) (q (q (q (w 0xe241d4c5970a71 0x166c1178491107a 0x8be06283fb0b46 0xfae6f587e91425) (w 0xac08d8c7d0045 0x1b6c46c89411246 0xf84167851112d6 0x20ac42087e51086)) (q (w 0x115c1178437108e 0x4cc0cc85a30b36 0x67c3a0422f818a 0xf8648e8cb50ebe) (w 0x1ce438c819b0ead 0xf8610783e08337 0xf843b4819f0e91 0x67414380230336))) (q (q (w 0x10d46d783851426 0x8a0cec457094e 0xe143638287041e 0x22a41c482cf0262) (w 0x21043f28c3d0ec2 0x67424888471056 0x1c320cec3fb08ae 0x291c6f683e1834a)) (q (w 0x69439243ff9ac2 0xfac1ff8a130eca 0x8bc0ce8327086a 0x168c2cd84570266) (w 0xb543634133818a 0x8be1b0819d824e 0x12441c4831d0751 0x1f8a193c3fb0932))))))) (q (q (q (q (q (q (w 0x187424f43a9960e 0x3142d1832687d7 0x1e52193c59b0266 0x2bd43f7896b0a22) (w 0x1a54324892306c2 0x23c4344894111b2 0x350a1ffc49f0d16 0xffa24bc7e3059e)) (q (w 0x70406044a7884a 0x9a40118705013a 0x218c10a82750502 0x23c424b84a70fda) (w 0x306212849f0d16 0xeac24e815b0d11 0x1b8a10ac19919fa 0x1b7424b44a79512))) (q (q (w 0x6f439445db906a 0x3042ed82150fda 0x5ac45640c1884a 0x1274040868902b6) (w 0x21ac1b083ab1372 0xc9c06088671072 0x124c21285a308ae 0x126424883910712)) (q (w 0x166c09980c507f6 0xffc57a87ec8183 0x5ae24f86950c92 0x1dac1d584a712d5) (w 0x127210ac2cf035a 0xeac03f439191b6 0x8543f7875700ff 0x176c0b5860f06c2)))) (q (q (q (w 0xd8403f416b8932 0x219c41c886b0ede 0x115c060832702d6 0x31421285a30b36) (w 0x414104407f8266 0x24540c881930132 0x2364491815b0236 0x20d465d876a8183)) (q (w 0x292404181368267 0x2bea041c3ad19e2 0x7044c981910216 0x1f4c2ba80830de6) (w 0x34c50e85910d96 0x241c46c844b0236 0x127c56186890796 0x1f143ba842508ae))) (q (q (w 0x10dc3e6817b06c2 0x166c29c81610faa 0x169c3e888750b46 0x12940e08dd28107) (w 0x1a243eb80c10756 0x1f346af849f0106 0x109422b84370926 0x168c3ea87cb018a)) (q (w 0x166c03f87db0f86 0xa1401140838b4e 0x1f340d683ea8183 0x115c1c28269086e) (w 0x3143e88875084a 0x20c03f87550f86 0x301c6e340d38b4e 0x4de3ed87d50e6e))))) (q (q (q (q (w 0x1a2413485c704c5 0x275c25280230102 0x6b41d58c711372 0x144409b8c090f9a) (w 0x20c3aa80d30fae 0x31421284570f86 0xd842cd87db0fa2 0x1fc2d187d50f96)) (q (w 0x6943ef407f8b4e 0x36a421b84908107 0x166c03f83130622 0x316107822e80ff) (w 0x34e10782cf1875 0x24c4a288e11869 0x379c05241379866 0x5ae5b884a082b7))) (q (q (w 0x1bfa104c3ad0116 0x8566cb87230372 0x2f7c3858273191d 0x14fc32043278562) (w 0xeb465443ff8046 0x12661c486d48927 0x2f3a24ec0930045 0x11f2071c00901c6)) (q (w 0x2dcc28185190646 0x1b8448389411276 0x25ac28883ab0db6 0xa04381447d86c2) (w 0x129e3648986894b 0x14664b588e31245 0x1ef229fcb930ed5 0x285a2c8c64109aa)))) (q (q (q (w 0x8a2e3c1ad13fe 0x67c1f045db9646 0x183e6ab884287c3 0x62338cbed1a9d) (w 0x144401546738116 0x1a2e1d588348cfb 0x26ea099c13310c5 0x179c41546d586c2)) (q (w 0x6b44e68a168bcf 0x57c66a84208dbb 0x1b1a371c4a9021a 0xcba380c127059a) (w 0x9d4174432f821e 0x1ef652789c88f2b 0x22a610a8d830fc9 0x23a2457c03b16d1))) (q (q (w 0x227c3f748c7886a 0x1c4c6ed86e8913f 0x36fa470c1b1036a 0x1c3435d8d7f133a) (w 0x1cc2470c17b11c2 0x36f2471c70f0362 0x238408581950132 0xf8447148e1961a)) (q (w 0xfd443d419b8336 0x21ee1d78dd487c3 0x3172447c88f0c85 0x32f439a48d791ae) (w 0x173239ac8630ed6 0x2142e548e393ba 0xe64223892300a6 0x1284344890711b2)))))) (q (q (q (q (q (w 0x2912029c361075a 0xa24589408583fa 0x10841e58a5c83fb 0x264c38945cb883a) (w 0x261e1d5886292fb 0x1ad44eb82e712d9 0xeac35589411192 0xe6c1b0898685cf)) (q (w 0x1b543b54987873a 0x211a4dcc76f0ed2 0x235c4b5460f8c1e 0x1ec609e87b091af) (w 0x12424e0c3f51b29 0x1b9a248c31d063e 0xebc6c649c78352 0x9d467c8254939b))) (q (q (w 0x28360e284b093db 0xa044934a1d877e 0x2ebc3b44a3f8112 0x6446be8196948b) (w 0xd845a48446948f 0x27a44e08bb29493 0x30245604a5d80fe 0x41c0ed4a759426)) (q (w 0x2552544c2af1646 0x25560fd82af0522 0x254254ac031183d 0x21141e589fd157e) (w 0x26fc675844d08ae 0x20dc1b081231026 0x16624dfc85f126a 0x297458b8ad18b7a)))) (q (q (q (w 0xc8c5b9839f0956 0x20dc40984370842 0xa1c5e6854e95ab 0x275c1cf886914b2) (w 0x29661b0845f0942 0x8c52c8ad51089 0x20404980f70e12 0x1a2456d817f0dce)) (q (w 0x2364449866b0d72 0x24d44df86830cfe 0x20dc091819f10be 0x26fe4b78a5c926b) (w 0x10dc4fe8aeb15d2 0x29664098855104e 0x204c2a3848d1685 0x2b560e1873894bb))) (q (q (w 0xd8410784650339 0x2c1e09386c6833b 0x1f2c3ea8c9f0e6d 0x2d260448182963f) (w 0x21b257cc03115f1 0x11b45a7c8370b3e 0xb6c2dc4b6988be 0x2e3610c824c96e3)) (q (w 0xe6a5c8c5a110d9 0xfd45884a6594ca 0x161c5054b11895a 0x2ebe22e88369727) (w 0x23a45dcc475157d 0x204c42a84ad0962 0x2f3e2ce84be979b 0x64407480630d2d))))) (q (q (q (q (w 0x296c1744c07832a 0x296e13a859909da 0x215453ac47714e9 0x10b432b4c099026) (w 0x16843ec4c1f8856 0x167c41b4c8f90da 0x7044ea4c9f88be 0x11b422e874d106e)) (q (w 0x32a6082819493ab 0x283265aca1109d1 0x304c1d58845086e 0x29dc5034a0d873e) (w 0x269c1cd4a7789ca 0x269e443890704ae 0x30e40dc82ef0c82 0xa241cf87bf0e12))) (q (q (w 0x2e9c50d8269050a 0x1cb453b84bf0a4a 0x2e4c57587f11686 0x2b9253bc4f51026) (w 0x29dc21b8043097e 0x10e27a881310aa 0x286a53bc3b70a55 0x16145a1898f0a5a)) (q (w 0x10c53b897b1416 0x23a2021c81310aa 0x14b442a89fd024a 0x10c66c88131686) (w 0x168437181c8824b 0x16142cf83db14ba 0xf0c1de898f12a2 0x204c42a8bcd024a)))) (q (q (q (w 0x4960218cd9086e 0x228c52ec87915e9 0x9f423d85069977 0x251c1b385b305ae) (w 0x243447782eb05de 0xe6433786690c92 0x22465d83611492 0x11ec2d5886488f7)) (q (w 0x214c0448cbb0fb2 0x1b8c5be8da088f7 0x1db408681c30952 0x1fc45a1822d08f6) (w 0xf6c21888370332 0x1c241f083cb07ae 0xe7c1e1898f12a2 0x2bac436881310aa))) (q (q (w 0x10c66c8437024a 0x217c2c6812514b2 0x11d44fe40438086 0x21544748aec824b) (w 0x190457843e19026 0x3f451f447b90ee 0x2482371c7090e5a 0x3f44934a499722)) (q (w 0x1cb452cc2750126 0x209c3b6804310d2 0x33560d2872c96fb 0x1d325bec76d16fa) (w 0x6640cf84ad1812 0x3dc648874c99cb 0x21b46d689571812 0x2f3425884ad132e)))))))) (q (q (q (q (q (q (q (w 0x21a413a809310aa 0x2df421b8ce50086 0x17469e49978eda 0x4742e883231362) (w 0x3dc07d80f90842 0x1cb402ec093124e 0x20446048bcd8e9a 0x10c43482750f3e)) (q (w 0x339426884070b1e 0x30263b68b7d086e 0x9d43cf88111799 0x101c2c7804310d2) (w 0x1db421b8ce509a2 0x9d45304bcd96fa 0x10841918aa49923 0x190407b80f9120e))) (q (q (w 0x1cb438482ef18c2 0x27f41cf8bcd038e 0x163c67289971812 0x9d45be8407086e) (w 0x10c434879f1022 0x2ef24cbc4d10eda 0x2a9621b88bd179e 0x2a945bec4ed14c1)) (q (w 0x10c43488551826 0x2c725e6c9970046 0x98434b8a89020e 0x2d0a5e7c8131796) (w 0x2f3c1348bcd0506 0x8c0fd8437156e 0x87425f4bcd932e 0xa0c042826116b6)))) (q (q (q (w 0x1b8c604c1fb1686 0x10c4348bcd104e 0x33544cb80230eda 0x2a5a371c7f10eda) (w 0x204c5e2834d089e 0x336421b83e1062e 0x2b9a1f0c0430dc6 0x21541f085990b7a)) (q (w 0xf863718cd9086e 0x22cc38480f7147d 0x16445304997877e 0x1c24044828105de) (w 0x25444fd83f7173a 0xf844fe839f132e 0x33643f8872d034a 0x21543b686e310be))) (q (q (w 0xf8602188691026 0xec1f3815314dd 0xfdc254833501d2 0x10c42a88b313f6) (w 0xf84086841d0842 0x25d22c8ccd9086e 0x304c14086e393be 0x6640e287f10e12)) (q (w 0x16444fe84b108a2 0x336421b810d083a 0x16461f0804310d2 0x1efc1778c390f81) (w 0x1c241408b7d154a 0x6640e28a0d0fe2 0x108420e8b110646 0x21a442a8437021a))))) (q (q (q (q (w 0x1f062c883e10086 0x22f41cd8c390f7d 0x167432084bf120e 0xebc1408bbd05de) (w 0x10c43488550152 0xcca4cbc7f10b22 0x28360e28a1d1a96 0x283438481b9132d)) (q (w 0x1fc43e083e10646 0x36e412b49978e5a 0x19042ce8887097e 0x6e44a3808b177a) (w 0x23a45734a0d8152 0x1c240e28a1d095a 0x24643df8275141a 0x21543f8872d132e))) (q (q (w 0xf8402188691026 0xb6c52d49978b22 0x284c436874d0fe2 0x155c3df839f11d2) (w 0x71445584b1095a 0x10c434881310aa 0x155e2c884f907c2 0xa0453081b90e59)) (q (w 0x155c3f88c130e12 0x10c434899709da 0x95a4cbc5970aaf 0x7cc0fd87bf1872) (w 0x283461c8cb4941b 0x258c5cd8a9c94b7 0x283452d80231232 0xbbc3208887120e)))) (q (q (q (w 0x304c4cb82810372 0x1f0402188690e12 0x16443f885570e5a 0x24124b1c81307c2) (w 0x1a5c16d8b5f03e6 0x25413a886d0362 0x1efc378874d0102 0x352c1dc8a33032a)) (q (w 0x1fc44b181c51156 0x21542ab897b0e5a 0xf8402188691026 0x3b41e682948aaf) (w 0x21b42328b710f4e 0xaec10788650b3a 0x23642fb88f10572 0x317432086430c66))) (q (q (w 0x1f64490891b0f7e 0x53c03488370362 0x2546a4874d0236 0x21a40e28993133a) (w 0x1f0441385910086 0x1cb408481030d2e 0x13b452d40ed87c2 0x221c483893b1926)) (q (w 0xa0460986410c8a 0x16443e0c2ef0e12 0x6e402188690502 0x155c39680ed0e12) (w 0x2f2c4a1891a92c7 0x258c01181fb013e 0x1a5c2c8804301da 0xf842ab81090206)))))) (q (q (q (q (q (w 0x7ec6a840438fe2 0x2922076c00916be 0xf863a682eb136a 0x241c2abca650305) (w 0xe14258459190ee 0xd3c6848b42870b 0x2ed434b49438842 0x434087810706b2)) (q (w 0x204c42a8ae31286 0xd662a8854f0086 0x153c1ac852f1685 0x250e0bb81ca86b3) (w 0x24ca4b1c5970aa1 0xfe44a14997820e 0x1a5c03189c1178a 0x2b841248997170e))) (q (q (w 0x2c44b18de71686 0x154427a84fb06b2 0xd6602188130a9e 0x5da1fcc2750fe1) (w 0x260c3a685bf0b7a 0x3a406f8c730b32 0xcd420e8837162e 0xeac083862d132e)) (q (w 0x1db434b81fb006e 0x379c04e8097179e 0x204c42a80810162 0x2fa058c043108a) (w 0xdc1a78b43047a 0x86c5a140379026 0x2c41318265006e 0x2d0a01bc35910d2)))) (q (q (q (w 0x99401680bf00fa 0x143c28688648163 0x12f44ed825d06c2 0x134426a82af106e) (w 0x108c2c780eb07be 0x16c07d83230ba2 0x24ec0c081830736 0x1a243478893120e)) (q (w 0x41c251835d0d2a 0x1a5c1d58b35018e 0x27404b809b0eda 0x10e439680b10102) (w 0x8c01b842515c6 0x21541ac886907f2 0x21143cf88111026 0x2c60cc84070086))) (q (q (w 0x72e05f80790395 0x1024413810d0839 0x12821acc4250796 0x112446c86891a3e) (w 0x2a4021884506b2 0x12f60218bc88813 0x22624a1c0930ed9 0x28363f889638c82)) (q (w 0x191462f83b11279 0x1714177869d11e6 0x95407c80fb00b2 0x250c0c182570302) (w 0x1cb45068877110e 0x6b43cf881110a6 0x10c422876d0fe2 0x111c1b984a0927b))))) (q (q (q (q (w 0xe842c8437388b6 0x6b417786410126 0x250e02188450fe2 0x241c524c0930735) (w 0x1db441384210646 0x347a52dc4bd084a 0x161c29685530512 0x1d32552c39f0b26)) (q (w 0x204c296848d00ba 0x1db40d6879f1022 0x13ec02188450fe2 0x95202ec8690b32) (w 0x146c049839d0a02 0x2a9402e886d054a 0x23c424d8b43045a 0x190c443890714b6))) (q (q (w 0x195c35882ef0c82 0x108419189430caa 0x1db43f881ad083a 0x21a43968425108a) (w 0x10c25e8827127a 0x249a02ec8531022 0x21143f881ad0126 0x1db402e80f70086)) (q (w 0xe8422d84a080bb 0x19e44fb85c48a37 0xd9c1b9830d11e6 0x16ac2d68865106e) (w 0x21143cf881110a6 0x10741e5876d0086 0x109407b84bd104e 0x7e45758334861b)))) (q (q (q (w 0x229441b859f03f6 0x108418687d91af2 0x12f44138425083a 0x6040c180cb01ee) (w 0x1db40218845035a 0x191c43b88d91192 0x21140d682ef0c82 0x174011876d0086)) (q (w 0xed4057430d8fe2 0xb7c03c8b8c86cf 0x4a408e87d90e9a 0x143c1be88f30cae) (w 0x204442984a10a86 0xa0c02188450f3e 0x6041b387090756 0x21dc49d85e31192))) (q (q (w 0x191432380fb0226 0x249c5a1872d0c82 0x10c42281ad05de 0x174011830d10d2) (w 0x41c34b41138eda 0xc361c083c4823b 0x13aa08ec10f0239 0x347c25143678a16)) (q (w 0x2154571841c86e7 0xaac1548d791026 0x1ac66048cd88cf3 0x2f2435884950e11) (w 0x1cb40de8679104e 0x12563f88043108a 0x3384551859701c5 0xa142968ba70a9a))))))) (q (q (q (q (q (q (w 0x484523876c81c7 0x2a4432086330572 0x1254498874d1242 0x39c06e80e310d2) (w 0xaac154829d1af2 0x1fc402188450522 0x38e3ec872d1686 0xa041308cd110d1)) (q (w 0x1ac4493870904d2 0x354c5b0876d0102 0xabc07b811d19b2 0x211439681bd1686) (w 0x361a24ac7f10086 0x14b42a7854d0b2e 0x2c5c1b74679850a 0xbbc1408708914b))) (q (q (w 0x19bc0b98649006e 0xeac1018b730e9a 0x16642de88af1166 0x107419180e901be) (w 0x211439681bd0842 0x21a43ec87f10086 0x167c41b859d10ca 0x2d0c0fc8679114a)) (q (w 0xde0fd82ad19b2 0x12342e18aaf07c1 0xdc21284390b2a 0x1cb40de8b431026) (w 0x33643f88043108a 0x2b8c01b43e183f6 0x7ec66c83e10a62 0xde42a88131686)))) (q (q (q (w 0x1d3407480df02ed 0x109422b8b69083a 0xed446484a30942 0x90c17787090c8e) (w 0x6f401b82690506 0x1fc402188450e5a 0xab466c867910d2 0x7645a181fb03f2)) (q (w 0x204c071849503f2 0x16642a788a4806f 0x12842df8425073e 0x9040de8b69093e) (w 0x2d0c170874d0492 0xb2454886471192 0x1fc402188450e5a 0xdc0fd82ad19b2))) (q (q (w 0xdc120823b04c2 0x1d3201bc5a11686 0x347c0e68c730802 0x2114040809700be) (w 0x37e3b6800f0086 0x109420e817d07cd 0x191c1da88c90946 0xab417788690e12)) (q (w 0x336413482850506 0x2d0c48d826304ce 0x10c422872d037a 0x37a071c59f0fe2) (w 0x20dc0718063013e 0xdc10d800f0b3e 0x24d43b640df9686 0x984432809f03f6))))) (q (q (q (q (w 0x1fc42ce859f01c6 0x1d345a1821b001e 0xdc06f824105c2 0x22b408940379686) (w 0x46c03780ad0156 0x177c078816502d2 0x12841bd8c1f098e 0x17dc47888c90b76)) (q (w 0x10ac10986430c8e 0x1edc23689b5085a 0x6f4408885305b6 0x1be3f88043108a) (w 0x1c22055c0a91a3d 0x10c42280ab122e 0x5da055cb430436 0xf5c12f80f50482))) (q (q (w 0x3c210841b055a 0x1d60a380750436 0x1d419a83171599 0x109422b845d106e) (w 0x6f442a84a30942 0x1c3f88043108a 0x246c66c806f0e9a 0xdc43680510436)) (q (w 0x2ac5a1872d045a 0xbbc134826280df 0x1bc34a864900eb 0x10c422872d037a) (w 0x1be5a1821b0fe2 0xbac3a682c90801 0x211439681bd136a 0x320a055c7f10086)))) (q (q (q (w 0x128407c80fb085a 0x21dc4648b490946 0x1db405586410c8e 0x27c38481cd1a3e) (w 0x1bc04b806300be 0x2044429800f00a2 0x211439681bd0f3e 0xdc43687f10086)) (q (w 0x2ae07c85d080df 0x60c02d842d18ea 0xe6425184a10302 0x28404d8d1f0eda) (w 0x1e7c40888530036 0x1fc40218845037a 0x190448388770102 0x209a04dc6471192))) (q (q (w 0x128c2128bc912ea 0x6f405181031a3e 0x1fc402188450e5a 0x191c4648641120e) (w 0x16c2e840ad8d2e 0x37e250839918ea 0xe844348a570549 0x37c1cf849b0756)) (q (w 0x1e7c4088853085a 0x10c422872d037a 0x37e01b886d0fe2 0x193c41b84d11601) (w 0x127c1d28c6f08ba 0x60c07d80df1112 0x1ac43b684070302 0x2044429809d0506)))))) (q (q (q (q (q (w 0x10c42281bd1686 0x241c43b80810fe2 0x232432188f10c82 0x26c34b80c70c8e) (w 0x1bc396803710da 0x347c49f84a0818f 0x28c0568139029a 0x232404d8697018e)) (q (w 0x211439681bd0c8e 0xdc43687f10086 0xa5c60c409b80de 0x1a5c0198260815b) (w 0x1f641648219015a 0x2bd417582690e9a 0x2d0c04d82ef136a 0x10c422872d037a))) (q (q (w 0x1bc01b886d0fe2 0x21a468f89288137 0x9a4142828305de 0x86444a826310ca) (w 0x211439681bd1686 0xdc43687f10086 0x1252063c1f90136 0x31c34b81f9053a)) (q (w 0x275a063c06f0d2e 0x10c4228b01175e 0x1cb40de8cd90012 0x21b43f88043108a) (w 0x26c48d80c7006e 0x21a403a86471192 0x1cb40de8b431502 0x26c3f88043108a)))) (q (q (q (w 0x4c4580883680eb 0x7ec66c88ad0eda 0xaec148811b092a 0x2bd43208633056e) (w 0x82c10c87d9059e 0x26c063800900ea 0x2d0c01b886d00de 0x10c422872d037a)) (q (w 0x23d449340378fe2 0x211407b810d0eda 0x60a037c7f10086 0x8e45a1407596f2) (w 0x215411f8ba68137 0x215411f40c78136 0x37c610854e81bf 0x21a4063885f09b6))) (q (q (w 0x189c335825507f2 0x1efc0c187af0bfe 0x26c10580f7006e 0xdc3df876d0126) (w 0x12fc1108c0e8137 0x204c6aa810916b6 0xab404d810d19b2 0x1c00781108137)) (q (w 0x37e0de872c818f 0x38e3f88043108a 0x2db4422409b8136 0x1b7c5c840f18086) (w 0x10c422874d1242 0x187407841118fe2 0xdc3df87f107f2 0x209c5e480e301e3))))) (q (q (q (q (w 0x44e3b68043021a 0x1c420088911685 0x5a666c813b0382 0x1b7c4758c9f10d9) (w 0x1fc4422874d0222 0x10c4138bc901c6 0x2112088c76d021a 0x128a110c0431a3e)) (q (w 0x88611082b78c3a 0x1fc4422811102d2 0x40c084869701c6 0x21a402188271792) (w 0x4463b6810d0226 0xf0419982ad09d1 0x9a413985510e12 0x44c43484f50222))) (q (q (w 0x1db4084810d19b2 0x44601b87bf0fe2 0x15441cf8c570945 0xdc3df8043108a) (w 0x44e08880e301ee 0x13d408982891685 0x44e41384bd19b2 0x38c08884bd0ac1)) (q (w 0x211401b87bf01ee 0x209c08988690086 0x10b4215805c8227 0xdc3df8043108a) (w 0xdc04987be80bb 0x10ac65f41698222 0x45415181ea85c3 0xf8622c8b4e86f7)))) (q (q (q (w 0x127c22c8467169d 0x5a40c188770d12 0x10c422811101ee 0xdec175449581c6) (w 0x1fc43cf885300de 0x44c39680370f7e 0x21dc32085fd0bde 0x38c07b81690306)) (q (w 0xde424a8aa70222 0x204442984a3093e 0x21dc3448043108a 0x38c07b81690306) (w 0xe84422406f8222 0xdd41cc43798086 0x10c42283790942 0x21dc34485ff0cd6))) (q (q (w 0x38c07b81690306 0x1cc12643798222 0x28044368b430a5a 0xbac1648379183e) (w 0x9a41fc826f10d2 0x21dc320806f00ba 0x47439681690306 0x1e7c40888530226)) (q (w 0x1efc3f88043108a 0x26c07180f7006e 0xdca037c11102f6 0x10c422872d00ba) (w 0x1a243f8827302f6 0x1c24043818310ee 0x3dc01b87bf00de 0x1fc2037c11101c6))))))))) (q (q (q (q (q (q (q (q (w 0x1a54324807385de 0x26e02188450946 0xa8c08c833d0095 0x17342f5810105d6) (w 0x16c2e280050bba 0x6040658413004e 0x24c5ed8a490732 0x241c04d827304de)) (q (w 0x1a2432488930be2 0x204442984a30d2a 0x1fc402188450f3e 0x323a002c0370f7e) (w 0x12e3f882cb05ae 0x136c24f89090739 0x96431d81f718ea 0x173c02c811f00b6))) (q (q (w 0x32c31580930252 0x18442e9889317b6 0x154427a83f28137 0x1f6416382970b5a) (w 0x209c12c820b0566 0x26c00d80ff004a 0xb2402581eb0b9a 0x1e7c408885305d6)) (q (w 0xe94049839f00de 0x9a40218845000a 0x46c3f8826b04de 0x1efc4498bdb0c56) (w 0xd405f401b806e 0x1e42108335005e 0x58c3a685971686 0x1bc3f884fb05d6)))) (q (q (q (w 0x154413489bd19b2 0x6c34a849f04d2 0x21140028d1f073e 0x9240ba401b8086) (w 0x33645a180b10496 0x1d344ad8269137a 0x211424f8457167a 0x14b45a1404b8086)) (q (w 0x12c436854f00f3 0x46c00d86471192 0x21140028d1f073e 0xbaa00dc2690086) (w 0x21b463a804b9402 0x1e7c408885300f2 0x153c3f88043108a 0x1fc401b87bf04de))) (q (q (w 0x9a40218845093e 0x60443b86410d12 0x1efc049839f0036 0x211400283a5006e) (w 0x1642e8401b8086 0x95c12a80cb004a 0x21dc4438bdb0302 0x31d41f0409b8126)) (q (w 0x1cc320809b0cae 0x1efc3cf881110a6 0x141d083a5006e 0xfac00d8043108a) (w 0x1fc402188450036 0x6e03c8a1a800b 0x30a002c0050ed9 0x13ec2a840738396))))) (q (q (q (q (w 0x1cc6f3833500f3 0x10c2108b43069e 0x9cc384826900de 0x209c3f880370f7e) (w 0x1ce0028425097a 0x14039805d0e59 0x107400d8b9280bb 0x12f4413842500de)) (q (w 0x32aa02ec00500ba 0x209c21287f10b22 0xdc3df8093097a 0x320441b40738eda) (w 0x10742c883d70d12 0x24c0378043108a 0x282a058c0370f7e 0x31cc3a640c38b0a))) (q (q (w 0x167c5a18837091a 0x211440985850a8e 0x21b2071c39f0086 0xf045d880e30162) (w 0xe7c03982730e12 0x12f4413809300ba 0x21543b68005084a 0xdc3df87f11026)) (q (w 0x112434989b4800b 0x65c0e0811b0e9a 0x1bc3f88b871a9e 0x176021884508ba) (w 0x1c24204811b0951 0xf5c41b845d00ba 0x211466c841d132e 0xd64212806f0086)))) (q (q (q (w 0x209a02ec317000a 0x38e02180b19792 0x3fe0718b930839 0x16c4212806f00ba) (w 0x109403780fe80bb 0x54c25440ff8b62 0x1074694878107ce 0x3fc66c8aeb0842)) (q (w 0x1bc01b85b100ba 0x34a202ec425000a 0x3364210841d0b42 0x349a07fc06f006e) (w 0x30c5d883e7001e 0xdc40988550036 0x16842cf806f083a 0x17443680e301fe))) (q (q (w 0x251a02ec005084a 0x40634a80e38c92 0xe7c5d884a30e12 0x215407f801b0186) (w 0x1fc402188451026 0x3fe02e80370f7e 0x44650d82451379 0x1c243ec81c10f41)) (q (w 0x1a54324894715ea 0x1d34088839f0946 0x100c5a187b71122 0x13d45058ae91306) (w 0x1fc4021884510aa 0x17400280370f7e 0x12a2089c0ff10da 0x34a43db874d027a)))))) (q (q (q (q (q (w 0x33645758421083a 0x211407f886d0226 0x1bc01b87f10086 0x364a07fc05d000a) (w 0x2cf43a641138012 0xf9c6cd813f1192 0x2c64537819712e6 0x21143ec82cf0402)) (q (w 0x10cc02e87f10086 0x1466c811301fe 0x251a08cc03700de 0x2e1c3848d1f0706) (w 0x1efc3f88043108a 0x47602e8005006e 0x4743d887b70e99 0x1743f88043108a))) (q (q (w 0xcd453e411d800a 0xdc0898119023a 0x336407f843900de 0xdc2d082008233) (w 0x4645c8411d80de 0x25cc2cf83e6823f 0x1bc08e811f14de 0x21b466c80ff0866)) (q (w 0xdc66c81130232 0x30e46d9411980de 0xe7c5d88865106e 0x215400d859d0b3e) (w 0x6e01b87bf1026 0x31bc32383a50a29 0x6c436839315e2 0x10cc32788b104d2)))) (q (q (q (w 0x204c42a84f515c6 0x10c422881110a6 0x134407f805d0fe2 0x6e3ec84070232) (w 0x47609e81c10321 0x47e16d846d13c5 0x4643f88043108a 0x20dc22e805282c7)) (q (w 0x1c242d585ad10ca 0x21b40b1874d023a 0x204400d82b10b42 0x1bc02188450f3e) (w 0x2112002c00502f6 0x9cc02e80430442 0x1fc401b87bf0e12 0x14e2928ba68037))) (q (q (w 0x2b9425f8b430512 0x464002801b1026 0xfe43e0400581fe 0xdc3df800510d2) (w 0x3c4434401b8fe2 0xddc541405d800a 0x2834235890718e2 0x1d34396842d05c2)) (q (w 0x107432e8c070382 0x214c2038acb0c16 0x134403787f11022 0xfe403984250036) (w 0xeac02e80370f7e 0x144348043108a 0x6e02e80430162 0x3e408a80c902fd))))) (q (q (q (q (w 0x10ac4ea851c80bb 0x20461c876d0a02 0x21cc52489d30946 0x24ec464894904a6) (w 0x135c1168887120e 0x1904322864709de 0x22644658a611686 0x1fc440884210646)) (q (w 0xeac42f87bf07f2 0x33643968869108a 0xdc03780050036 0x109415b401b8086) (w 0x21a41fc83ab0036 0x1fc40218845000a 0x1fc406f80370f7e 0x5e2002c043108a))) (q (q (w 0x27c540401b816e 0x10e1ab804c806f 0x3172037c3ab1215 0x1174223407385b6) (w 0x32636b898a8163 0xe6a06fc0971335 0xb7c05640f18cce 0x1f942328ad4815b)) (q (w 0x13b45de40ff88ba 0x58e1d6816a8233 0x65a0b4c1fb09d5 0xc2c36a416b858a) (w 0x5e6044870682eb 0x2c120e5c2570045 0x3332110c0110016 0x8c415d422d89ea)))) (q (q (q (w 0xc8c1ce4235846a 0x165c45e425589d6 0x2e7425742b390ba 0x6944e742b7838a) (w 0x71450e8c42858b 0xb8622b89228597 0x310a185cda90fed 0x2ecc1f1433d919e)) (q (w 0x286c267898e869f 0xd666668a0686af 0x14b424685851271 0x4c44fa88a286e7) (w 0x282c061835686f3 0x12ac1cf839886af 0x345c2ff84570cd6 0x65a1bdc3610302))) (q (q (w 0x424537438381ce 0x10440bf43e18012 0xfae646875c87c7 0x1c7a1f7c3ef1035) (w 0x4721fcc7e10362 0x1cfc010899d145e 0x4763f083eb07f2 0x8408e813d07d5)) (q (w 0xfbc1fc873f0fc2 0x6e43f0411d8fc2 0x47608e86fb0e3e 0x28621f5cbbb1461) (w 0x2c7a1f7c45d06c2 0x80c3b4404f809e 0x1d543b0876b0ebe 0x24c4cf43f98e62))))))) (q (q (q (q (q (q (w 0x112a204c2751132 0xa0469c441388be 0x11ae16f8b4a8893 0x11b61d383a30cad) (w 0x104a24ac4290945 0xa8c4ac4413824e 0x454103801d0466 0x60c08b82ef00ba)) (q (w 0x24541b08a3a803b 0x1cca02ec70710c6 0x169c6964115833e 0x514359420783f6) (w 0x90466d41458282 0x954696423384c2 0x20d43208361120e 0x16b41778863097e))) (q (q (w 0x1c1c3f781a90b56 0x984040809704d2 0x23fc3b5899504ce 0x246a12ac2070446) (w 0x12fc69682a39636 0x1acc66d8219132a 0x16ac1038255052e 0xbaa103c207055e)) (q (w 0x18c601401d803a 0x2a54163818d028a 0x21442d686130466 0x86410382ab055a) (w 0x43c359414599b6 0x11943a4418d820e 0x4c43eb420790ce 0x69c3f24233906a)))) (q (q (q (w 0x94e13a8252834f 0xbdc17d85031011 0x126e2c4800484ab 0x26621e2c9b70789) (w 0xe8c32a44bd8386 0x6e05c801a89df 0x1b62281cb3f108d 0x16461308515850a)) (q (w 0x34d22decc631a6d 0x1cd441a45bf875e 0x1d840d281a68bbb 0x25b20d3c8f50e46) (w 0x162c00245df84ea 0x17be2c587e08bd7 0x284c51981c701b5 0x1dbc29f854081b7))) (q (q (w 0x254466c460b8ed6 0x18ee6a088428c27 0x932327c2670045 0x32e4176421f843e) (w 0x24c460424d8fde 0x19565db876085db 0x19765ed891118b1 0x210a33ccd991079)) (q (w 0xc32349c9151666 0x232c412430d86a6 0x17ec4778abc8d63 0x1b7e1b089608daf) (w 0x3143a147099082 0x1f344158841108e 0x1b2464e40c5927e 0x1dac04985dc8e3f))))) (q (q (q (q (w 0x353a2eec86b0e96 0xf8c52f472d838a 0xf8e46c88770246 0x16ec1f185a30a7d) (w 0x17ac320864311e2 0x263c2a5473588ca 0x13d43b0850f0876 0x1cd44f185bb1416)) (q (w 0x1d9c5b882db0aee 0x23c43ab87650eb6 0x1634320864307c6 0x12408b473588ca) (w 0x282c212871901fa 0x168c3f685110fde 0x15f426386c50c0e 0xdfc1f882a70aee))) (q (q (w 0x5942dd85b9046e 0x1f743bc846502ce 0x1f0a024c1230fce 0x12416a81178b4e) (w 0xf8c2f685f50db6 0x1cd44da87570fd6 0x1262c6858b0bd6 0x263c37a83ef0fc9)) (q (w 0x5963ef87e91762 0x11742d3888d0f85 0x286c0b28a210fca 0x59628785110fde) (w 0x1a040bf84110899 0x17ac0b28d14854f 0x5962c687eb0eae 0xa9a1bfc5a30bd5)))) (q (q (q (w 0x141c35686ab1126 0x162c2c684c0854f 0x82c1b082a687c7 0x16343f587ed1236) (w 0xd84207839c854f 0x17fc486866b1b12 0xa9c04081810bf6 0x110409883e30f52)) (q (w 0x5941bf81170fda 0x31e208bc5eb0eae 0xa0c011416590ee 0x7bc64b8110854f) (w 0xfc61d7839a87c7 0x17aa208c6ad0da9 0x9d466545078b4e 0x7402a85048afb))) (q (q (w 0x224c2f889410306 0x127c34a86890c92 0x1f143ba845d0f92 0x27ba2f6c7170f9e) (w 0x1d444a084b30d6a 0x284c28883610daa 0x1f5c28885ed0f9a 0x13b427c84f50b2e)) (q (w 0xaba2fac7d10f8e 0x15bc3c8456d8ada 0x36c3798c610046 0x166421e87d10f8e) (w 0x14442f687cd0ada 0x12e43ea8c4d0bea 0x1cdc3aa84b50bd6 0x141c2c687d30092)))))) (q (q (q (q (q (w 0x722b6c407022e 0x4bc32488930be2 0x1f242508ab90d2a 0xf8c1cf87cd08ba) (w 0x1dd43e384070222 0x7638b87cf0f8a 0x60c011808116c1 0x104432488931132)) (q (w 0x743eb856d018e 0x12d43aa8117189a 0x1f4c60784b90faa 0x101c2f585070b1a) (w 0x1f5c67c88ec8823 0x1d5408b8c4d003a 0x7cc20385eb181e 0x1f4c20881fb0046))) (q (q (w 0x2c4a00ec58d0a0e 0x13d43e38c770222 0x1d5452c87168823 0x10443eb88bd0046) (w 0x15b6203858d0fa6 0x2d6c0038b1b16c1 0x168c3ea45ed83f6 0x17b4011857d0a22)) (q (w 0x1f5c2b684ed1626 0x141c3e9801d0822 0x45c2c685eb080e 0x4c452e89a8803b) (w 0x45e2c687eb0e4e 0x1d9a208c63311f5 0x203a08bc58d022e 0x45c430456d845a)))) (q (q (q (w 0xe3a08bc58d1a1a 0xae42aecb6b0aba 0x17ec46f890d11e2 0x15f622e88a30262) (w 0x26521b7c4e106dd 0x65a270c03b0072 0x17b60a980a10212 0xcbe1908ae3065d)) (q (w 0x33ca11fc4cd047d 0x53c6c045f184ea 0x181e09c8d748beb 0xda362c0091601) (w 0x8b41f140378436 0x8be232822e87c7 0xd5a342c43b0d09 0x36bc29c4357845a))) (q (q (w 0x1cd66d489e88a73 0x368a39fc6c915cd 0x11d4238474d862e 0x1d46004898c88e3) (w 0x124a3c0c1f91b39 0x66447044938356 0x1e8618b89c08f3f 0x8823d8cccd18ed)) (q (w 0x58409b422183e2 0xf1618b83c4826f 0x26fa3dbc6c915d9 0x22c2df47bf9b52) (w 0x153426f850c8b7f 0x149454080671742 0x137e142821d04c2 0x1d32112c22504c5))))) (q (q (q (q (w 0xc4c3d0474d863e 0x1e860d48a3e8627 0x44a3e0c22d15c9 0xc6c1e24113820e) (w 0x11f622e847c878b 0x21c139887d0301 0x1f666bb88988f93 0x1d0a2b5c56b0835)) (q (w 0x1a9c3aa47e1824e 0x20462cd88548d4f 0x2c1a413c0fd0e41 0x2434170483786c2) (w 0x229c1cf8625095e 0xd341b742e19b66 0x2116045870686df 0x1d7a429c5a50935))) (q (q (w 0x83c6ac48558b52 0x30f40988a3a90bf 0x214c3b348659056 0x10dc3df89fc90d3) (w 0x21f608b8b4490db 0x1bfa446c58d0d0d 0x10a44ec486590ca 0x43c08381ec8853)) (q (w 0x5ce1238172915f 0x219c41c84c10fb5 0x266c01142478ede 0x1c2c46e86fc91c3) (w 0x20d2475c6f30dea 0x4c4377405d80ba 0x30d469881808ddf 0x219c1b0837891eb)))) (q (q (q (w 0x23ee3b788390fb6 0x1d8442088650f99 0x2400780a290cb 0x8c10c82669213) (w 0x20e2485c081165e 0x24c4704911977e 0x140a470c0811216 0x20aa281c86b1222)) (q (w 0x442384c7610e12 0x83c55e490b873e 0x1bfc48a88ea922f 0x1d5448b8c2491d7) (w 0x24c3b549158ebe 0x1cdc16d87da922f 0x30043f1491d923a 0x24a60e08d4a9243))) (q (q (w 0x24d60a8814d0ef5 0x1d4e1fd88750ea5 0x31d243ac3ab0fad 0x24f624f84a3074a) (w 0x2d324a1c10d0e1d 0xefc06d49478506 0x169c24d43bf995a 0x2e741e183c492a3)) (q (w 0xf165198bd912ee 0x14e62a585c10a71 0x1d5a2e0c07f0b5d 0x2f642bb819917ba) (w 0x31541aa87310b32 0x11cc23b876f086a 0x1d9403f847512de 0x26d221ac4570eb6)))))))) (q (q (q (q (q (q (w 0x25663ab87310336 0xf3434c84ef16e5 0x1b5422384b7081e 0x256423b875f06c2) (w 0x192448388d91282 0x15dc54986e50db6 0x13e42c085990ede 0x15543b18759066e)) (q (w 0x103e612858d08ae 0x144450f85a70ea9 0x1d7c3b7873106c2 0x1d944b788e91426) (w 0x10f420744ef8eb6 0x1d7459c8c2509de 0x2d32207c76b086a 0x2ba2207c40f07c6))) (q (q (w 0x1da221ac4f50ea6 0x2f44b587550b56 0x190c31988d911e2 0x1dac0cd82eb0c82) (w 0x115c207876d086a 0x1d5c16d896f0ebe 0x23a43b78a130e62 0x1efa05ec7650eb6)) (q (w 0x1d9405e8b39086e 0x103e4b7807e817b 0x13be2ce8a030a6d 0x166c34b858b0615) (w 0x23a40068013002e 0x7c406d82e28a6f 0x164c2e185a1051e 0x13d426585370996)))) (q (q (q (w 0xd3c30940db89f2 0x7c42c988bc83e3 0xa3418d8315097e 0x170c256859f0172) (w 0x9142ce84ab0b36 0x36cc3af41f18482 0xd4c23c42e38ed2 0x2afc66c431583de)) (q (w 0x22f45dd81ef0642 0x170c0f88315051a 0x166c2ce84bf0b3e 0x91425584ad0172) (w 0x152434241f18482 0x12ac0f781f11756 0xc562f5830a83e3 0xc820f8c59b03e2))) (q (q (w 0x120c0f784f9062a 0xc562cd81f1090e 0x204c23cc589100d 0xd3454b8cde8a6f) (w 0x7bc18a853711d2 0x7c423a859b0906 0xd6a0f8c1f115a2 0x2bc1f884ed007e)) (q (w 0x24ec2f1866b1926 0x1cda01fc281075e 0x23a218ac1231896 0x1f2a1adc7df0fd2) (w 0x8218acc33062a 0x163401044838b16 0x178e0d48ca08a6f 0x318c38381a91101))))) (q (q (q (q (w 0x59432045eb8fde 0x1dac0cf874a82cb 0x17562ea8542833f 0x2b02309c2750a85) (w 0x318c605469792ee 0x293a34cc7ef0dea 0x169403f46db859a 0x1d760048b7a8ea7)) (q (w 0x123b1c55515d5 0x6c437447658b4e 0x248c34186f5149a 0x1bd416d8465024e) (w 0x2e9c1c589bc8edb 0xd142f285448717 0x3843c843458686 0x6a43e445e58536))) (q (q (w 0x1c8c0db87189027 0x6c43a149598e1a 0x25e6509897892b7 0x23bc223855f1579) (w 0x3fc3128361121a 0x1fb42d087f304b2 0x7cc12e80230b56 0x82c03281db1536)) (q (w 0x2be404081910fbe 0x18960cb84410aaa 0x22443f2847d0fdd 0x4344c580a5038a) (w 0x339a23ec2c9001e 0x1fcc3f1847d03f6 0xb1c2d085ad16a6 0x169c3f68191052e)))) (q (q (q (w 0x11f64568033021a 0x8242e584370fc9 0x6643f1836101fe 0x1fcc2d680ff8fda) (w 0x43404081910b42 0x2e1c37a8b550046 0x1fca23ec8ad08fa 0x20408680ff0b42)) (q (w 0x2e1c37a8b550046 0x22b423e8a530b5a 0x1f8a07fc10d0322 0x16ac07f86250b5a) (w 0x3fe08685a70fe2 0x1c0a23ec1b10e4d 0x24c0458767143a 0x6042d589368b4f))) (q (q (w 0xfc38181c50ece 0x1904322885b10ee 0x12c40cc807311ae 0x169c3a3886105b6) (w 0xfe425880712f6 0xd4c039888f0b31 0xb6c22b803f08fa 0x11dc3a3847510c2)) (q (w 0x201c4b7847312f6 0x6646e2403f9096 0xfc42e88cf09f6 0x21843a3897b05b6) (w 0x11d423b847312de 0xfe22b884b100e 0x1fbc38381a90ed5 0x16942cd892080e7)))))) (w 0x6a7 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,282281160255049905683988545575),(1,3874275668825586860071),(2,1982578),(5,15302230151),(8,15302230155),(10,15302230163),(12,657604719695413264),(13,66498631664601462463430801),(14,5829734127279257632800),(16,14362820694),(17,1425454),(21,13355929156955450859567),(22,13423141001),(27,1085463729074856075),(30,64987068462619518303322247),(31,69521536658090267861590063),(32,82209907429036953385967623),(33,14563745926),(36,5829734127279257419805),(37,1012731670813146649328397598752),(39,4746638510285410789952951438008334),(41,1085496718316142765),(46,4868357726706556795462998198312986),(55,4169401058205423108110),(57,1080950781652107297),(58,14508844018487257410486286),(60,132505111437488),(63,133605495619799),(65,107204598554649),(66,1040428282691068039),(77,1022662087549966119252370128927),(85,1012654900665982928595003195398),(86,842268249483878547),(88,12765709902292852555850),(94,1013431425616298014),(96,132503030833198),(97,1139543212379799765),(98,623992510225402346361575964719),(99,117658348609675),(100,1035925782508257423),(105,37782879758955350080094225),(106,526983834202955827),(107,127242468005662085500534803),(109,626468995098982875792393248940),(111,842269349196734603),(113,1950094375933706257),(118,8523364123945299239056),(120,202865264607246),(127,968376734893424704),(128,1589806405744066577),(136,132506654998701),(137,126458267025555),(138,1441187618846138397),(139,623991301078203773051583553568),(140,623994928667382443419408400489),(142,14362001441),(143,72846303590546745686491165),(146,1139534415481462992),(148,117570471193471488694116358),(153,856727051368718126064448798779),(154,1445714310432776218),(155,539779640008157727010257625117),(162,131953946124400),(173,7969961809429587419274),(174,64080595611984007657504902),(177,3579082722149448949774),(178,1445738495661563930),(180,127008761233583),(181,6899870504772298784910),(182,62871116281940435107168392),(185,76170444040871572367687828),(186,13023964328121953173595),(188,1080943082922565647),(190,1139542662556877013),(195,1860045476150861850),(198,1080982118203474032),(205,10604478497),(206,4612167953619255418909),(207,8855148809891133005857),(211,15033679905),(217,1080949679992872993),(221,648571676950536217),(229,1360182748199043086),(234,2312459644815663473041492838440974),(236,873790146729820294),(237,873792345753075846),(238,873796743799586950),(239,124804368777350),(243,18943669410322359606202808424385077282),(245,122105197422654854925770786),(246,873793445264703622),(248,1139534415279825069),(251,1324114368224616454),(254,1085469776657129530),(256,73148498426724169733521542),(257,34156102444244243623182365),(259,9298212941231439978587),(260,3579082722150455705617),(262,2170465435547780508135207559380998),(265,4612208486566060326944),(266,123154966519841),(267,10994736881380184383498),(271,71333560175304735051579531),(272,125356071026830),(274,1058448728581857422),(276,1053944578930204810),(277,1053944579064422538),(278,16175128771),(279,4612167953619255377949),(281,8855419042361449373723),(282,1414190210337841178),(287,1941675),(291,41875428490870182496116642493294305312),(294,96723363809133163582980128),(296,1059696320886729280101571313679),(297,11142342363015744405542),(298,199027308986435),(330,526983834202693650),(334,133053390676114),(335,981871590654828571),(336,309519165923766780676683554848),(337,1040455770481967239),(338,63140865383266934065693321275441217602),(339,97318390079534),(345,8855455088205127090278),(347,68917073743775511530954897),(354,10551929459066727030809),(357,76472970819351583290286225),(368,4563938333976320414927614269145102),(369,4746623636867140924571928196530190),(371,898782251622495135889449558077),(374,19647258394225192019943446),(376,37783101309053012338253841),(383,128657491845258),(389,14497112150),(390,1080992018707652811),(393,126458670014677),(394,8043618172539943247899),(403,5111746641950376894593562957013039),(405,12027736550504451858438),(407,8412683688093364535431),(409,117661167575174),(410,126457260597382),(414,76473450448213247899746464),(415,1360122824748253201),(418,279801350429790208583092281358),(419,8892393620597372199057),(421,1035946125889290383),(423,73148498570862451714842824),(424,138554707157193),(425,133597173096512),(426,1094502817254269129),(427,9335137998565105475800),(428,1044962122311319752),(429,1139534415615557696),(434,1085495067303846033),(435,1089998116705624230),(436,12175328519691929477130),(438,119860794843274),(439,131957033328807),(440,1053928081825734689),(441,76473450322095413017157777),(444,27506087995559712257204238),(445,557138303620693390614241427470),(447,1925207),(449,806231754541260942),(450,72846082662024456953004192),(453,132506654974128),(455,14020088509750865256508),(456,1562802403186245712),(457,596756919013758955509357436960),(468,119853277724705),(473,111234162421339913628229664),(479,8412728714191080497297),(482,68917073721247615507734673),(487,12986944725439260139545),(490,12470512451469814947858),(496,1089973375546417287),(497,1094507216106168493),(498,981902380739747986),(499,1089990970819895442),(500,7017998479299053705291418459914246),(501,4868323061665964218194920108851340),(503,4612167956919937654801),(504,1504264402646474766),(505,73148498570861897797746822),(508,4868357728522675976307766825582622),(511,11843593371688433352735),(512,6936696433977169428620),(516,4169256920475479834655),(517,3579060207449847095310),(519,73450656270317760542212290),(520,1418702606461001760),(521,12765583798203610259485),(522,8560329705974465749190),(523,119861331779735),(532,29319661219452239766355993),(535,247614909629780805311978291224),(536,72846193360509896198996128),(538,623994928704289444015313060034),(543,123159866687693),(546,9298244509318174679241),(548,111225787599529899735916561),(552,133055739748507),(565,8412566580757278351517),(566,15053052125886106181698),(567,2515266406971510306941989988876316),(568,72846304054487886520344770),(572,15436636275),(573,10588994084000791658528),(575,8412710713539151020189),(577,14362820723),(582,76473561164692741804105885),(583,2744641),(584,1135033015212941530),(585,436899743470403601),(586,12986944724889504055321),(587,940906974040123966614305194043),(588,132505983885488),(589,1982567),(590,11677196303),(594,8486150854381987700785),(595,1099010265910542536),(596,8486475169636828831898),(603,194621209362531),(605,72846414644858892733243558),(606,1013430875927601309),(607,16242262243),(608,282282671486287045049010356255),(611,35365286459720864111280180),(623,1085496714558021771),(624,133604018970759),(631,9335133495514831192236),(632,4169432588352093552672),(633,1621353597059530792),(635,9298244509318174605513),(638,123616834470152191827386402),(641,827020117424760866123944001550),(643,1531991),(645,16242204843),(650,1085492866535792815),(651,1657393389933232205),(652,37783101309053563839152154),(653,1585320401255899168),(654,307042076882487431396084695084),(655,13429788193594314162220),(656,1139543212648358064),(661,1139543212379734221),(665,1135039063399415980),(666,8633913992245169733770),(667,14362820711),(668,1085496168627806416),(669,1135039063399211180),(671,8855491084563197567006),(675,1099010816136118481),(683,827030392408698227363630276622),(684,133605160050835),(686,517286689366230118061172669833153459150879),(688,34155733468806181718056982),(693,9039999095636198351046),(694,15503745136),(702,2535585955985303143781221217329166),(703,1675407238955171892),(704,139104530268376),(707,138554908754131),(711,224308023312470),(712,8892357562661080481958),(734,11142914371302220750890),(735,508963939410108433),(736,9298212976973085073594),(738,14351864145614343323654),(739,240188176272882659873069162527),(740,14499438098204019736582),(741,65289927034732198289293326),(742,117269494144196338226946082),(743,14942159955973048975366),(744,15089733908562725388294),(745,15089887040847405711394),(746,4169450593402942357552),(747,1932159145617358880),(748,3547451),(749,118209446469678),(750,5111761502069281868893113536602144),(751,111225787599529898595065903),(753,4169256927621567168529),(754,1094501714789359763),(755,708169410360627974135089586208),(756,14462634676551925514246),(757,15975961310915394396191),(758,986391134476689543),(759,14362239040),(760,72544183090809514660061227),(761,851283144514707486),(762,842260551895662620),(763,3416349),(764,3023135),(768,3514655),(769,1950141653927059470),(770,1094503917571203273),(771,87421711704209),(772,14499591248083033849922),(773,911200040096166688525549699102),(774,215511930290262),(775,9298240005718076661856),(776,3186983),(777,13577312604387119996975),(779,3350823),(780,237499880882190),(781,3219755),(782,194068164771872),(784,3350827),(785,19647258394225192691089440),(787,3481903),(789,3547439),(790,120411020517523),(791,11142306355109513519118),(792,127558852329543),(793,3383611),(794,2580783),(796,4612203982417885093917),(797,1080987070233444441),(798,3350845),(799,80273610948675),(804,3547457),(805,3187015),(806,4169450606599229603872),(807,93469629595694),(808,14647165200672710262850),(809,3219811),(810,9298167939323516395550),(811,15052993570294320398402),(812,3219787),(813,127558852591751),(814,2730433400723600564246),(815,2069018727022511956627962493747206),(816,3252597),(817,711649014735487006),(819,3023183),(821,3481935),(822,3514703),(824,968361891486474385),(825,5387097863744825712655),(827,309519165923789298674753200160),(828,125909115060257),(829,1089990971155439762),(830,109412398870107955571154991),(832,3514715),(834,139103792013525),(835,1035908187906162790),(837,1080983763846643793),(838,34155991763778153507848224),(840,4169450606599229636640),(841,131956428898385),(843,4908915121298927823052200421695682),(844,111230030490288337657004079),(845,87971601793171),(848,100953275899650754803933258),(850,190769629986848),(851,3772919407976569945140582282412046),(852,32342381650910976496189482),(856,594275899967414643361159962656),(857,1080944184179867760),(859,8265127720761850642528),(860,3481963),(861,702641815480746012),(864,3416435),(865,1053922586415644778),(866,126458535796883),(867,27808651491857247890653210),(868,1876184),(869,15705358563),(870,26296350451642499535708185),(871,436897544447148049),(872,32342160285472444234817567),(873,11585118278274758623261),(874,13356005721448725102683),(875,1292591923504832554),(876,15302287532),(877,1292568831142920221),(878,240188176272918688670088126495),(879,32342123342418310018056206),(881,4381532836666137127530954070818848),(883,1288047087694594065),(887,12765628834200420835359),(888,9335079445721091948704),(896,27808651491859996669722653),(900,4746638510284377502080940688752654),(905,80273610948632),(911,8302007727250063229073),(918,1013428124329853073),(921,1441187618846146589),(922,1035946675981140168),(927,1135040162575392984),(934,8966198610192349454549),(936,1035923582545551507),(937,16309264599),(942,1094501167717859475),(945,1135039611745673331),(946,1532018),(950,43525941674080269544693776),(952,132506655146182),(953,127558047432916),(955,837749804301860922),(957,80273610948672),(959,1657386792259428400),(960,14698274951),(962,14362706006),(964,981864992377716826),(966,1008886590141939808),(968,127005539819670),(970,1441214007528095791),(972,34156139261156903793066016),(974,72846193360510444545245341),(975,68010010295535138146623521),(976,508942494101323793),(978,16912842876),(979,12765561280206010277917),(982,1445717609303212064),(983,14206428078128464511811598),(984,1044962122311319761),(985,106397794988025603334340622),(986,15938423776683032313870),(987,76171255940843682668413128),(988,118211594018951),(989,648596970684858415),(990,19647258443756541516685334),(991,69521647356570215791648968),(992,1085494518957678806),(996,19647258389713345988214801),(1004,4169401058205087686688),(1008,8264843959346414444571),(1032,16980418674),(1033,2398346971400487780369),(1038,96768164479022),(1043,981834202628743191),(1051,32342160285461448380203037),(1058,1080943082922696719),(1065,1794151),(1066,129203220201502),(1071,9335061360394082050091),(1074,4746638510285410799007433988112416),(1076,126458535329822),(1078,8486529218330922451144),(1079,1094495120471548102),(1080,95667176218673),(1081,1504264404458881094),(1082,1080966171660525626),(1083,3383583),(1084,2629919),(1085,37783101309053562094067729),(1086,623991301078203788449511301152),(1087,10551947470165694996502),(1088,238048629882912),(1089,157784281055264),(1090,8264979067335235330075),(1091,3383599),(1092,12986944725439260139551),(1093,8486484160886587252763),(1094,1035908187906162775),(1096,132506654843053),(1097,3547423),(1098,1058448728514674830),(1099,309519165923712734181814820878),(1100,1441214007527989280),(1101,8855419025868775497821),(1102,2482463),(1103,1080949679992578107),(1104,176484971577358),(1105,10551947470165694996494),(1106,1080992019110355094),(1107,11142315338119512449038),(1108,15033565217),(1109,1013406134097330321),(1110,118208171557006),(1111,968380584123621514),(1112,132506722082992),(1113,118211527385238),(1114,126457864577158),(1115,1364608281359892494),(1116,2170378777931900061016850704842769),(1117,37782510824073876090470431),(1118,127558852821167),(1119,1017875095282516014),(1120,19647258394216945615552526),(1121,3121505),(1122,963850593868234838),(1123,76472970819354333613318338),(1124,3514721),(1125,4169401060404110942240),(1126,1445708812874547232),(1128,2951812344557387202574),(1129,3874280170224311721998),(1130,1292586425543950368),(1131,309519165923766780676683456544),(1132,3383643),(1133,2892123),(1134,309514329630138468605683433504),(1135,3416379),(1136,6899861497572975960079),(1137,7870367245624612272400289526726688),(1138,1134987379708313724),(1139,539769061058762446553242501160),(1140,9335079445721964413122),(1141,5111761499046967445950728801353744),(1142,4169256920475211399182),(1143,3416427),(1144,3416445),(1145,14315123807345938333762),(1146,86446239720617418101612558),(1147,968356393055764614),(1148,842260551895662682),(1149,5111746641951926574232986437550094),(1150,788217356300238987),(1151,842269348257251467),(1152,14430003350),(1153,16242098240),(1154,19647258394225192422604814),(1155,3383631),(1156,86871284777103),(1157,132506654711889),(1158,3416411),(1159,1135035207524417638),(1160,1135035763588563019),(1161,2951794321361710825489),(1162,896342038729775080285380403230),(1163,1080950779504091151),(1164,127558852591791),(1165,127005338452110),(1166,1135009371148263485),(1167,8486340029205837258813),(1169,1558304301117038618),(1170,15503745190),(1171,2398292919958622093326),(1172,87421711687815),(1173,842269899086766219),(1174,14508844000472858901004302),(1175,1085495067303862445),(1176,9334975834338937225364),(1177,972895731307430035),(1178,986375739971518528),(1179,8486340030308973068315),(1180,1085484071449370769),(1181,3481969),(1182,1010265462141132823407404531744),(1183,1135030266030686301),(1184,3383659),(1185,118207633670168),(1186,94905289007684416478355482),(1187,797233351916396574),(1188,2398292928205429145614),(1189,3023211),(1190,2974017),(1191,209461327659040),(1192,1532007),(1193,9298244509318241452204),(1194,571981194188769816107741872154),(1195,68917073721255861844885649),(1196,123155771564056),(1197,8264843959344669401113),(1198,11142315338119445266446),(1199,19647258394225192691040270),(1200,2951812335760220307470),(1201,1855545173246074912),(1202,1080959577744744497),(1203,1950091627960090666),(1204,1080943079768596527),(1205,14020088508102268911676),(1206,13577366650333239574576),(1207,8412728729038447247554),(1208,702630265642000443),(1209,118211594215559),(1210,100953275899622720009322576),(1211,8412728726839155589314),(1212,68917073689725718932742301),(1213,1026944424662892738),(1214,5866771760855215292440),(1215,11141300275),(1216,837728358858350635),(1218,534827880072597838668734529568),(1219,100954161428872561898864654),(1220,1058442130840871051),(1221,1035925782508257414),(1223,8892357587952331268290),(1224,1135040162575352020),(1225,87421711687819),(1226,133603213492374),(1227,118761685950611),(1228,123709823721632),(1230,1013397337668722827),(1232,13577312604388663763017),(1233,1094495120471548054),(1234,783707158931955850),(1235,124830151204836161129668622),(1237,27808651491856696322809878),(1238,18136064199188913963876366),(1239,1292566082363932698),(1240,2730433392477196206094),(1241,123709488251030),(1242,1441220604597633053),(1243,1080987620124303517),(1244,896344759624742125226357907486),(1245,13356005721448725102666),(1246,132506654998704),(1249,29319698112917294823981078),(1250,29319698112917294823981070),(1251,1288065229636452369),(1252,10551803340134145040406),(1253,12765709902292852490266),(1254,4169428057811411148814),(1256,123615100291544634567647238),(1259,1585329197751697440),(1260,3579064711052293357600),(1261,1657386792527921249),(1262,1441220604597805088),(1263,184172560121888),(1264,1085494518957654216),(1265,596756919013758955509357445152),(1266,37782916796576828725092377),(1267,10551947470166701637663),(1269,1950127362490499101),(1270,747772004608661836083826647082),(1272,118761685926023),(1273,9298244509318241714380),(1274,1292583126337929242),(1276,4169450606599229489222),(1277,73753330469601033963888840),(1278,123709823836368),(1279,1562802403186180128),(1280,123617277192009961460531234),(1281,130307229155533),(1282,122407096840658888262115334),(1284,127008023134343),(1285,134156593717464),(1287,94904624852840169098043423),(1288,183631797157902),(1289,8412728729037172129949),(1290,68917073725758914401157277),(1291,12765561280205473407007),(1293,132506990731472),(1294,1013428676904345745),(1295,4612172457219889520669),(1296,1094507216106168533),(1297,1094507216106094805),(1298,29319808829428677921341469),(1299,8117288055794293702795),(1300,309519165813032273038830600224),(1301,12765709907790410276893),(1302,1441187618846318624),(1303,87421308977238),(1304,66498742218955219549765772),(1306,8117414157133615824923),(1307,29319808829438023770046493),(1308,1657386792527601681),(1309,2951812335760220307473),(1310,981886983818403975),(1312,15302230187),(1313,4169297444074959347729),(1314,1053962170175938590),(1315,8264929562378313613462),(1316,1504246260704862239),(1317,72846045714490915384860847),(1318,238048629981216),(1319,157784281153568),(1320,4612208486017445355549),(1321,102815478497427),(1322,27808651527870649867649046),(1326,1292601816894627872),(1327,12765709898993713274909),(1328,4169432579004432777248),(1329,2398346963154150572054),(1330,12323397936960361390094),(1331,37782510941170765541007377),(1332,277331515939597768003812868140),(1333,1080987619922960528),(1334,968361891486376071),(1335,1089973375546343570),(1336,1878069771875745852),(1337,13577366650333239771216),(1338,599232802892935526924194168989),(1339,1139543212379873485),(1340,8892371099301237678290),(1341,8117522258918036971660),(1342,968382784086392978),(1343,7383693401798483610300883088785451),(1344,1085463729074946190),(1346,1085463728604979342),(1347,127558852821031),(1348,64986920942723869862838410),(1349,34156102444244245569650720),(1350,60148007565958772825915424),(1351,1013397337870123150),(1355,8929206035155875692742),(1356,1085494518957662409),(1357,118210050703507),(1358,1089998115900219527),(1359,127008761372873),(1360,1445717610041507888),(1364,100957481266341228285886534),(1365,31738066224962816010682402),(1366,37783211944482009621430304),(1368,194068164870176),(1369,1589839392301080608),(1370,127008761258150),(1371,127008090284167),(1373,8892357587952868016288),(1374,1630361895557619754),(1375,1089990971021205705),(1376,8929264583050610270409),(1377,29319845736440270149992480),(1378,2535585954170733696622377113436174),(1379,3579064711052293046286),(1380,7711175922556344959008),(1381,1040450275608092807),(1383,127008023060630),(1385,4169450593403546238990),(1387,37782916796570231252451357),(1388,1585386372356243488),(1389,10551947455322220896270),(1390,11621863147636018077725),(1391,1360178899908419598),(1392,8892285521011236274349),(1393,1026940026482163906),(1396,76171255945347832521400536),(1397,1135040163179331785),(1399,1657454962584191024),(1400,11806479192865622065184),(1401,8633913992795529773222),(1402,1441220604597854240),(1403,19647258443765338347929626),(1404,1089990971020664967),(1405,873796744135131270),(1406,8633913992245169840270),(1407,1035946125889290374),(1409,309519165923712737481087778833),(1412,1008926719497068587),(1413,11806208973588706598929),(1414,968376734960574611),(1415,5866744734858665967640),(1418,8855274904080005603375),(1420,73148498426724169733521551),(1421,127008760782983),(1422,972895729025728659),(1424,96718677547955175890878481),(1425,118209446797447),(1426,716157012677836886),(1427,132506655146150),(1428,10066747431),(1429,15436791872),(1430,131956832125040),(1431,86871082655759),(1432,1657386792259026961),(1435,8929061897423448850567),(1436,126458199785502),(1437,8855274911783164182555),(1438,12987070831177165439005),(1439,1504264404458881038),(1440,86865713946639),(1442,126456320155706),(1443,788217906391597191),(1444,1288047087694561297),(1445,125356138160300),(1446,11544018974),(1448,37783101309053013345042446),(1449,1409088),(1450,788217355763310656),(1451,72844938756707060769087634),(1452,842260551895662656),(1453,1040455773099180166),(1454,1094503917571063974),(1455,91270203826323),(1457,52594139911488624389079174),(1458,9298172442926029996188),(1459,8264857502583775559738),(1461,12765561280206010277919),(1462,1585329197751664672),(1463,123159598211216),(1465,1504261105521393734),(1466,1504261105521393678),(1467,968361891486474387),(1470,8596691689091371499552),(1471,968370137823658119),(1472,968361340858089606),(1473,126458200014906),(1474,1099005317168554151),(1475,968361340858146959),(1476,968383331963191431),(1477,118208238706842),(1479,1625855543258439686),(1481,9298249016766092738771),(1482,1040455770549117063),(1483,6457072074813548388382),(1484,6494042137350181625991),(1485,1044962120163614886),(1486,8412728724089973784721),(1487,1085464828720693278),(1489,1085464827579736094),(1490,9298244509318174744777),(1491,132506990731440),(1492,8597223194671640666322),(1493,72846193360509896266252482),(1494,126454441336862),(1496,8892357580805304238225),(1499,9298140884736309698590),(1500,76473487328188397346496713),(1501,131955691233424),(1504,675620217716523094),(1505,7932901688646181142558),(1507,1053965465221275735),(1509,96768768655499),(1512,8892344068353730928655),(1513,129203220398110),(1514,968376734893326470),(1515,309514329630138468605683433501),(1516,68917073721255315042222240),(1517,1288055334098952214),(1519,1134986279256858705),(1520,8744810635517526139046),(1521,6494042135150621548688),(1522,8965923860374885548096),(1523,1035946120788467735),(1524,16175112368),(1525,37783101309056312685330464),(1526,87971601817747),(1527,133601804148883),(1528,8965905841027768508480),(1529,13356005721448725102634),(1530,702614872478982169),(1531,720663362090942603),(1532,788217906391654539),(1533,7158124917955404873866),(1534,13087531094),(1535,8560329699376321912966),(1538,1058442681200779430),(1542,8486204904174586142811),(1543,1859756),(1544,15302230183),(1546,1094495120471548039),(1547,1012654900665982928595003260938),(1549,85222285762590),(1550,1932106369059192864),(1551,123314123386405014953541657),(1553,117658348314654),(1555,86869069873182),(1556,212945635287595744712930181126),(1557,968361341193633816),(1558,15704883306),(1559,1085492866535792785),(1560,126458467868762),(1563,126456320385082),(1565,2398346971401226027025),(1566,1008926170479853643),(1567,1504258905759604750),(1568,128658296430698),(1570,96218407903275),(1571,1008927826593251472),(1572,15033794656),(1575,264946673646399610962649014289),(1576,11543904272),(1577,15436447846),(1580,1504242962169978911),(1581,1008893184392421391),(1582,11806425149670160719904),(1583,197919140020263),(1585,131951059410991),(1586,131947905556544),(1587,12987070839973862924320),(1588,79169132552207),(1589,14905473674646081077292),(1590,126458870521952),(1592,34156139337732941200875552),(1593,3579078221848289452046),(1594,123315045737123898500644930),(1596,1288112508703596570),(1597,12987485162342346924063),(1598,788217906391629969),(1599,1040455773099180175),(1602,72846193360501099166449824),(1603,76171219020335037667475627),(1604,1085497267669303441),(1605,11142545051387255144486),(1608,4169432579004432769056),(1610,63145348290970494991996903881989120026),(1612,45639163565476566330982414),(1613,106390084321065885076029457),(1617,12765583798204147130397),(1618,1585386373430124576),(1619,11585118260681968443421),(1620,968361891486392462),(1621,226503757791264),(1622,8412728721889943617693),(1623,1360184397399375886),(1624,1085491220019667089),(1625,9298140877039728304144),(1626,12323470003356264169486),(1627,8966176092743229816966),(1628,9298239962829606625341),(1629,37782289463144990367801358),(1630,8855419025868774957083),(1632,37782879876034095910985742),(1633,11585037196439035723823),(1634,127008761045097),(1635,76473266003276763569168541),(1636,202864257794080),(1639,96723363809133160428855328),(1641,37782510941182860168790047),(1643,90068331206513149497139210),(1644,16242229462),(1645,16107536496),(1646,9298244509318241558704),(1649,1945623766286172220),(1652,981870487184056384),(1654,15302271147),(1655,10551803340134145040398),(1657,8855491099955487432747),(1658,41875550224941885146564326238527291406),(1659,708177872841491411418101317646),(1660,837756396002205711),(1663,86867928686625),(1664,14631141466),(1665,15435980864),(1666,9298239962829606887517),(1667,1135024762163830873),(1670,126458468679770),(1671,138553901891708),(1672,1035883995898519639),(1675,32342160285446053338234894),(1676,9298140900131283918875),(1678,118207567437958),(1680,708174246064032542235635736590),(1681,34155733468821026131673119),(1682,9298212957725321977899),(1685,131956831314032),(1687,16308191256),(1689,13614161041142954975246),(1695,128658297241706),(1698,126458199769116),(1699,309519165923789306921090285597),(1701,87971601719431),(1703,968361891486384273),(1709,9298140883638609731611),(1710,8043618171438351753274),(1713,1080950782457413665),(1714,4612194984013112664081),(1715,1040456873416507564),(1716,8486484144393913065499),(1717,873801144060690566),(1718,12987070831177367224352),(1719,73148867537270222741454992),(1721,118207567044691),(1724,1089987120783999126),(1725,72541415948638605697663088),(1730,986406526565703814),(1731,8486475169637432737926),(1733,5829828728713110102049),(1735,968370137823658123),(1736,1085463728873414795),(1741,235299850911776),(1743,1013397337870090382),(1746,66498742345054909403119756),(1747,15369773271),(1748,14497276099),(1749,127005002678318),(1750,9298249016214860431504),(1752,13577312604388730609711),(1753,32342123342433154566053902),(1754,38884381549102805915778324874065657998),(1755,7932883666001871388806),(1757,37783101309038718284464145),(1758,85771571175457),(1760,1080943082922844193),(1761,114852565058373786924490781),(1762,70125667094088869978013728),(1766,8855279415932480438384),(1767,68917073725754515951714461),(1768,972895731106586825),(1771,1080980472493310064),(1772,14228807829),(1774,309512818472836928721450778650),(1775,837755296960430113),(1776,5111761502069281994993905250607162),(1779,118761685377159),(1780,708172432674942803185632542751),(1781,76171182126839188632895547)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2576238 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1daa23ec1310899 0xaba043c707010e 0x822d3c4cb0db2 0x21e443f462590fa) (w 0x2459b47f195ea 0x1a9e353876890f3 0x982346c2750d19 0x21f60fc8219050a)) (q (w 0x223e36489570961 0x1a42467c09f0045 0xa0453046918a22 0x255e2d280049243) (w 0x26d24c1c5a30009 0x166c0024135826a 0xe7c4fe8692931b 0x267e2cd88469337))) (q (q (w 0x26a638282810fd9 0xc841a4856b1531 0x1604190860513e6 0xe2c5718a231416) (w 0x15ae27a822d17d2 0x18166088c0f164d 0x15d24dfc4370961 0xf642c1841d0556)) (q (w 0x273e1ec87349383 0xef621b898f077a 0x273e18b8433139d 0x1c2a4e9cdd10e69) (w 0x2bd4177886b0502 0x27a658186e893ab 0x1acc36186770ef5 0x2c0c37f49ef91ca)))) (q (q (q (w 0x1db437549f38d26 0x2ea44e0476d8dfa 0xb0415749c187b2 0x2d6c004803914de) (w 0x20fa1b3c50b06ce 0x5ac54e450b9a22 0x5a45ad80350072 0x88c48d49f783f6)) (q (w 0x77c05085348447 0x28360e18bec940f 0x32d250cc1c518f9 0x2cc2519c08104b6) (w 0x2af43cb46678cce 0xf120ebc1d303ae 0x2ca412c43c5838e 0x17fc46f8627057a))) (q (q (w 0x25ba3cbc1810bf6 0x11ce55d8473190a 0x12821c2c385095d 0x1ec2080c45d0202) (w 0x307a51fc11109ea 0x13d464340ab8156 0x29660fd8a5294af 0x36a52dc0891975)) (q (w 0x36e21b81f109de 0x66453989eb0d7d 0x7c66e18457095a 0x15dc0f884ed0b31) (w 0x7c616d85110b6e 0x26d4277c1b10e39 0x16643648583173a 0x192449d8a7309da))))) (q (q (q (q (w 0x7c60f886e50dc2 0x115c0cc894f1b85 0xb6c0f884ab0962 0x1b860428bfe83e3) (w 0x28ca4a7cb5901fd 0x1fbc1d78b3109da 0x24ec3358b53050a 0x1f8c09881850bfe)) (q (w 0x1d5c04b86f50b52 0x16ac3e18b550ef6 0x984134808101ee 0x6163c8891b03f6) (w 0x2d4c00782830145 0x246c13081850206 0xd9a0c2c79103f6 0x1f7c0fd8a890b46))) (q (q (w 0x240a0c2c185044e 0x61401c8b2316ba 0x2f920c2c1fb0f22 0x89e0fd8261172a) (w 0xa7415585971639 0x16ac2d18185117a 0x6143f486d886cf 0x13742cb841e93d7)) (q (w 0x10dc03787e489bb 0xc8c20e8199084a 0x1374051891901da 0xaac004800f01d6) (w 0xa14141829d0fde 0x246c040836713d6 0x33b42d585a3030a 0x87436c40ed8fd2)))) (q (q (q (w 0x168c48180ed04c2 0x1ea40fd87e9030a 0x6162cb841c81db 0x7b457d80eb1206) (w 0x1f7c0328b1b0452 0x1ea407684bf117a 0x8a467682648453 0xb043d481fb0fd2)) (q (w 0x2f2c5448b5a8453 0x7ec3f487df19da 0x8a40b487910072 0xe63d480ed097e) (w 0x8a60fd810716b5 0x1bd4160c66707e1 0x8a43bd809706cf 0x22f427684d1117e))) (q (q (w 0x12fc15181690646 0x9a448d808101da 0x1ea40fd803904c2 0xa0c1b387ee8453) (w 0x8a43c88b530a2a 0x246c130808104d2 0x5a427683230072 0x7ec3f484bf117a)) (q (w 0x4201cc0ed0f52 0x1fa40518bcb050a 0x15bc11342298062 0x1fa411487910a2a) (w 0x1ea40fd803917e2 0x2fcc4a58a72844f 0xd9e2cd87f28453 0x12d448c84ed0452)))))) (q (q (q (q (q (w 0x82c3bd8b95006a 0x1ea40fd82611796 0x1fbc01c80ed0fda 0x2dd42d287e28453) (w 0x13b459886b5120e 0x137637a87ef075e 0x241c35a896d06cd 0x137448c832307e2)) (q (w 0xe407687ed04d2 0x89c3f783af0f52 0x2fc448482290dea 0xebc3d481fb0072) (w 0x89e37a82270fde 0x246c132823916a5 0x1ea40fd82270453 0x89c0408228844f))) (q (q (w 0x2d4a113c7a903f6 0x8a611387a90506 0x60c0cc816f0335 0x144428286ad1126) (w 0x2e9c2cd87ef0fe6 0x303c11f823b047a 0x1d5c040820b0fda 0x3dc07685e517e2)) (q (w 0x2d6c25a879101b2 0xe43bd829b1512 0x9943ef82611796 0x89c114808503f6) (w 0x41c3bd40398f52 0x22441724085821e 0x2eac1ec89d281b3 0x1c9424d816f8956)))) (q (q (q (w 0x89e39384370e3a 0x66432489b50e31 0x1efc3a98aea8453 0x89e21b8725044e) (w 0x2a5a11dc86f00fd 0x106c1fa823b08e2 0x1fc574423b8956 0x12ac11d832d12de)) (q (w 0x1c7421b82270e4a 0x8f62d587168477 0x11941148ce305aa 0x1c3c52d823c8453) (w 0x8a438681c30e32 0x1cbc11d83c30dd2 0x8a621b84ad0332 0x8a425f82ad164d))) (q (q (w 0x2ba45c985771366 0x10dc11387251416 0xf5c25f8a788453 0x8ec4c782290e42) (w 0x1c9421b82270e3a 0x89e11487210b52 0x6644498b491285 0x1fc5b984ad0cde)) (q (w 0x10dc39485a50e42 0x106c19185a301ee 0x1ba411383d9083a 0x8ec1cf83c3131e) (w 0x89e21b871d0e4a 0x126c39342298b36 0x89a11ec2290477 0x30c5d543678b3e))))) (q (q (q (q (w 0x1c743928ac111d2 0xd9c11e8437044e 0x2adc38942278452 0x13846b7422994b2) (w 0x108411387130bda 0x22ac47f8437083a 0x156424d423d821a 0x23fc1148727047a)) (q (w 0x1082114c437021a 0x2b2c393849b09c2 0x30ac21b814b0e26 0x8f44d28196847b) (w 0xd9e1148c2b0152 0x65c1b38de70e25 0x8f66158437047a 0x7145368b0d0e25))) (q (q (w 0x2e2a11ec23d0dd2 0xfd611e8367829e 0x9d40c583af0dc5 0x2f540cc814f0e32) (w 0x53c4ce86e907ea 0x8a438a823d000e 0x62e113872b086e 0x1e64280859d0e51)) (q (w 0x119439784ab073e 0x236422687a708ae 0x2c2c166864115ee 0xf2c390870d0502) (w 0x54409d86e90332 0x1cb40ca841d0236 0x1c5c38c810d115a 0x89c395800f0316)))) (q (q (q (w 0x6644ef4151886e 0x8a6086819112ea 0x18c3748965075e 0x10dc0a88095013e) (w 0x27e38c82270e56 0x379c0c881c50149 0x93c04f8c2b086e 0x1904483897482a3)) (q (w 0x70c1d7870d1616 0x8c50c81910dd2 0x89c395843702a2 0x30ac0c587170e32) (w 0xa040cb8151813e 0x30ac38c82270e56 0x9d40a8423d813e 0x22ac0e28715031e))) (q (q (w 0x89c395823d0dd2 0x54604f8c2b0e32 0x63e38980e90839 0x57c5658c150475) (w 0x70c20e80e90e26 0x62c04f8c2b032a 0x63a0c5c151086e 0x30ac0a8818b1bce)) (q (w 0x12b204fc437013e 0x1c940cc819b14ea 0x54604f84370e3a 0x7c02a82931851) (w 0x33bc65380558576 0x28a20c5c1211392 0x12ac140839f0232 0x1c341e28a750dd2))))))) (q (q (q (q (q (q (w 0x190443b86330316 0x1c4439782cf05d6 0x101c38e87250e36 0x1c64113872b086e) (w 0x1c9c0a8809f0e1e 0x1c8208cc0050b12 0x22f43b98715189e 0x10dc2a284ed0d0a)) (q (w 0x1cac140809f0e1e 0x12fc6648719044e 0x1674140839f0e52 0xf1424586e90956) (w 0x89c395871d0e4a 0x62e21b81510e32 0x272467780550571 0xbac32088770c66))) (q (q (w 0x62c38682cd0242 0x162439381510232 0x1c64203871b0e22 0x1c5c002809f0e1e) (w 0x1c9438e83c480ab 0x66c38781a90dd2 0x103a08cc719013e 0xb3c22b8dc509f2)) (q (w 0x1ba452d8d2e82a3 0x1c942cc8583173a 0x46404f870f0e3a 0x12ac38c871700aa) (w 0xa04374418b886e 0x13b44e08a29173a 0x544255839f0316 0x1c74392859b0e5e)))) (q (q (q (w 0x15408c87170e32 0x54621b82270e56 0x1cbc1cf8b9d13d1 0x1ca43a9859b0956) (w 0x1c74392874d0b46 0x1cac08c87170e32 0x1540a88437044e 0x4662d5872880ab)) (q (w 0x17ec0a8c8f112d6 0x11dc07b819b02fe 0x89c39584371346 0x115c02a809f0e1e) (w 0x4620c5c72f00fe 0x154113872b0a32 0x466397872108ae 0xcb421080f714c5))) (q (q (w 0x25bc0cd849b0e4e 0x1c940c5811908ee 0x1c3c38c84370e3a 0x5443214119813e) (w 0x1cbc22b872b05d6 0x1c6411384770336 0x26420a8c055013e 0x284c2428a97069a)) (q (w 0x54439081230e1a 0x1c3c21b871d0e4a 0x1fa0a8c119013e 0x48c697418b88ee) (w 0x62c04f870f0e1a 0x1c3208cc11902a2 0x1c6408c82db0316 0x29d411d41518e5e))))) (q (q (q (q (w 0x46416d870d02a2 0x1c6438e87250e5e 0x121c34b823a8233 0x11d4392871d11d2) (w 0x46423a807f0232 0x5462d080548233 0x1c320c5c5ab00a9 0x1c7439283c503e2)) (q (w 0x1cbc38c82270e56 0x464255839f02a2 0x63e0c58729086e 0x2b4c1b085ad0e41) (w 0x63c37482810112 0x1cac0c587290a22 0x27c3878719044e 0x12ac1cf872f00aa))) (q (q (w 0x27e21b811902a2 0x62e1408cc912d9 0x1e6413a82230045 0x1c344cb82db0e26) (w 0x1ba41e28b9d016a 0x16ac39485110316 0x27c24d8727156e 0x12ac256839f0332)) (q (w 0x15438c871d0e4a 0x54439782270e56 0x2d2202ac4370232 0xf2204fc08914ca) (w 0x4661c48dad1772 0x23ca0a8c45d1bb9 0x25f20c5c45908b6 0x33fc0cc8d4b17da)))) (q (q (q (w 0x63e10a872312b2 0x7c62ff866b1491 0x88e19e88c70861 0x1f42113c34b032d) (w 0x10dc39a423b8b42 0xcf6180830f047b 0xd5603f835512dd 0x18121fac75d0009)) (q (w 0x63c38c440f8222 0x121604b802288e3 0x1dba24dcdeb0f85 0x90453d44dd8a7e) (w 0x69437442418486 0x6a438744e18dda 0xae20d4c4e10372 0xaea270c131059e))) (q (q (w 0xa146024515859e 0xeb446a8b488b37 0x1696049875a8b47 0xa721eec3dd0009) (w 0x15d4002429d8aaa 0x12e625c80048aeb 0x1225fc555097d 0x15bc00245738ae6)) (q (w 0x159e2b380048adf 0x121f3c55507cd 0x15c400243d987b2 0x15a62b480048ae3) (w 0x122d7c5550b5d 0x160c00242998532 0xa6e14d80048b07 0x122f2c5551321)))))) (q (q (q (q (q (w 0x155454b45ed932a 0x1a1651180048ccf 0x2ba234bca210009 0x155456046e38aaa) (w 0x1c362aa8a9c8dd3 0x2afa1a8c55506a1 0x156400247118aaa 0x8062aa82008ab3)) (q (w 0x2c62389c55514dd 0x155439f47158aaa 0x11462aa84508e47 0x1239fc55519b1) (w 0x155457c474d8e9a 0x1d762aa8d788ea7 0x121f9c55507e5 0x15543db407f80fe))) (q (q (w 0x1ede2aa8b928f53 0xd3a1f0c55507c1 0x1604002434f8aaa 0x161e2aa85868b03) (w 0x19ea1f1c3e30009 0x2454002467b8aaa 0x10d62aa843490df 0x1245fc99f0009)) (q (w 0xef4002435386a6 0x21e62aa8878877b 0x12463c55513ed 0x15ac00248ff9346) (w 0x240e4e780048ad7 0x29d248acbef0009 0x32dc00249438aaa 0x5be0b780049297)))) (q (q (q (w 0x1208cc5550231 0x21c40e5400586aa 0xd5644f87d68397 0x20d4419820f04a5) (w 0x6f40dd45558f96 0x40c1c182ae8377 0x16241fa881a8707 0x20fc08188718b1a)) (q (w 0x20fa1c1c38303f6 0x2b4523487190e2 0x243e68b670432 0x123c1f840ad8206) (w 0x24c4497884313aa 0x291c2cb8ae30646 0x162c40d841d0846 0x245407380eb01ba))) (q (q (w 0x5c43881fb0f22 0x85437f80810206 0x20f400a80ad0fca 0x29f2056c383013a) (w 0x42c004816b0076 0x5ae53583e681bb 0x3721c1c58918a5 0x53c5c040dd8142)) (q (w 0x111a1f3c0dd0296 0x23641b0846b181a 0x1904418884b10c2 0xb2417585891882) (w 0x9741e582c70b42 0x16ac362822704b6 0x296414b8a530eca 0x2c340cb8199129e))))) (q (q (q (q (w 0xf9c06e8b81020a 0x3741f38d8e81bb 0x119416a8c9481bb 0xa0c0084227824e) (w 0xa5e56e86d284bb 0x76216ac13b11f9 0xf9e5bf890111fa 0x1ce2438c34f0e69)) (q (w 0x1d1a47ec7ed045e 0x1554011492f8b12 0x15560f981fb0fc6 0x20ac3a083bf0df9) (w 0x6641d481b10372 0x1c843f187fb105e 0x24c62c4898c8753 0x2a243c488af1639))) (q (q (w 0x25663fd82611796 0xa0c06d869314c1 0x165c276895904d2 0x13942c580210662) (w 0x20d43f18d010752 0x263425f84eb0b42 0x167c49888310b3a 0x4343ae841c81b7)) (q (w 0x8c10784090ebe 0x165c2c5802101b6 0x20d43e5883309ca 0x168449888310fc6) (w 0xea42ce898d097e 0x258c01140db8b3e 0x36c2aa81fb110e 0x20d42ce85a10752)))) (q (q (q (w 0x167c49888310fc6 0x26342d0848281b7 0x4343ae8afe8753 0xea44c685a107c2) (w 0x14c6298848c87c3 0x1d1a0c7c1bd031d 0xc8462985310406 0x1f4c403885d107e)) (q (w 0x69c498884b10b6 0x10cc21b843901b6 0x16841d485950b3a 0x63c62443a987c2) (w 0x165c27243e196a6 0x16744c684bf0752 0xc841c68a308753 0x24c61a88dce8aab))) (q (q (w 0x36ca03cc28700f1 0x241c04f49598116 0x29c4321496d90ee 0x264623b807e92fb) (w 0x26445d5869702dd 0x25b43204995886e 0xd1e1e08346933f 0x13be3ef84ef0e79)) (q (w 0xdcc1a3c4fb068d 0x1f8441543738a5a 0x4c6c587fe8e7b 0x162c08e47e1801a) (w 0x264c536877a9347 0x1f940dd89a596ee 0x122c0cc81a708e2 0x19c410a41bb9346)))))))) (q (q (q (q (q (q (q (w 0x122c4d181a70376 0x6f44ad41bb8332 0x256c5fa87e492b7 0x25ec50e495b88e2) (w 0x1c641ad81af0dea 0x13bc0cd87e90e72 0xd6e0dd895b090e 0x1fa639281b10e89)) (q (w 0x1fa416589771345 0x256c243835b1b7a 0x6ee0dd819b09de 0x17bc07f81530ea5) (w 0x3fe01880330bda 0x3fc4a785ef0ec9 0x317413a8aa081ff 0x121e324889886b7))) (q (q (w 0xd6618c84cb06b1 0xd62277c895097d 0xa1430243598992 0xd646078d668bdb) (w 0x1fa6191806e86b3 0x2d6c44ac5ab097d 0x1d8a4d1c1fb0142 0x231a3e0c9e10f82)) (q (w 0x13be4d181fb09de 0x25c43f948c78046 0x264c0ae4971923a 0x154c1e18c5082bb) (w 0x132c0f7826904e6 0x154e13a8851099a 0x1f4416781e71099 0x20443b287a51306)))) (q (q (q (w 0x154c6d387850b16 0x132426888bd0046 0x2d4c400878f0996 0x369c40f455383de) (w 0x7bc2a98c530b1a 0x132445e83828aa7 0x35b21c1c1ef0996 0x10940c782690c3a)) (q (w 0x162442585e5174e 0x2d4c26684cb063e 0x7bc3d28553107a 0x1e163b285ad105e) (w 0x1e3e2a58a4b17d1 0x1334265831d0632 0xf3c39248018aa6 0x109417486471192))) (q (q (w 0x20f4265831f0bca 0x1e945a982cf0aa6 0x28d43a243cf83de 0x2f5c1b0820f0d8e) (w 0x20bc248884d08ba 0x20f41e789571306 0x1e945a982cf0aa6 0xa2c05c80b703de)) (q (w 0x152c5f4839f04d2 0x1f4417284cd0996 0x200401181ef0f0a 0x7cc0de8622816f) (w 0x162442584e50e4a 0x21341078be904d2 0x132c26480230b3a 0x154c41e81ef16a6))))) (q (q (q (q (w 0xc7418c878f016e 0x2e62a984cd0996 0x138c21281bb1519 0x13242c4884b1416) (w 0x20bc1cf84cb099e 0x1d142408539109a 0xb2416685c30b3a 0x133426584cf0172)) (q (w 0x154c41e81ef16a6 0x8ec05b898d016e 0x43c43c40b7816e 0x154c0f783e08173) (w 0x63c1918a8a8377 0x212c36484e3084a 0x2d4c26584c90b12 0x21442a9883d03de))) (q (q (w 0x167406d884d016e 0x30721e7c0b7131a 0xba43928647037a 0x9d44c185e5084a) (w 0x20f4265831f0046 0xb3c05b88510aa6 0x7bc5a983cf0f4a 0xe0c4c144818fa2)) (q (w 0x6ec15044818902 0x20f44ab882f08ba 0xb3c05b88510aa6 0x7bc5a983cf0f4a) (w 0xe0c240884d0fa2 0x2fb46a5815c8543 0x6fc33c874518a2 0x8c33b8199036e)))) (q (q (q (w 0x1e94240884d0542 0xc7418c87d1079e 0x7bc5a98803063e 0x2dc4288553107a) (w 0x177c11d885882bb 0x10945b6868f1276 0x16ac42681bb0d92 0xac42a9883d0756)) (q (w 0x21440f78b5302ba 0x1d9205bc023016e 0x2de0ae80b70706 0x57643f813113e9) (w 0x6ee4b8891d0f85 0x6fe37f8cb30941 0x7be41c815d0fb5 0x1fbc3e18d470fe5))) (q (q (w 0x8ee39c87e50fda 0xf9418b83f7094d 0x15d2072c0e5082e 0x8a150c9830d96) (w 0x2dc50a425f84be 0xc7605b83c48633 0x23a218fc0b70641 0x2dc4bb4321816e)) (q (w 0xf1605b898e8707 0x25ea1e7c0b713f5 0x2dc00a43e5816e 0x4605b8010802b) (w 0x1b8a005c0b70015 0x2dc5714417816e 0x10c605b84308903 0x1bc223fc0b708fd)))))) (q (q (q (q (q (w 0x2dc36c4491816e 0x132605b8b9c894f 0x2d2a265c0b71755 0x2dc65644cd816e) (w 0x14e605b8a40899f 0x25ba2a9c0b7185d 0x2dc5094575816e 0x19e605b8bb08b87)) (q (w 0xb2a110c0b70441 0x2dc15b42cb816e 0x1b2605b87be856f 0x2f62235c0b708d5) (w 0x2dc67646cb816e 0x1b8e05b8c108db3 0x21b22c8c0b70b21 0x2dc19746f1816e))) (q (q (w 0xefe05b83be865f 0x181221ac0b70869 0x2dc1de4605816e 0x1c9605b8978877b) (w 0x2aea239c0b708e5 0x2dc1114745816e 0x5be05b816e8447 0x250a002c0b70009)) (q (w 0x2dc2074785816e 0x1e3e05b879c881f 0x155212ec0b704b9 0x2dc4984555816e) (w 0x1efe05b89948f3b 0x316205bc0b70bd9 0xbdc17a86290cda 0x229c2d087c48bdb)))) (q (q (q (w 0x135c00147d18bda 0x26ec4a086b50a82 0x95c3e888150a22 0xc1c17d82f70bda) (w 0x11f226bc309060a 0x2c223ec2f905ee 0x2052058c2f905ee 0x2a3c39d45ed931a)) (q (w 0x1d643e8c11b024e 0xbe417b847d089a 0x200e2c687f49003 0x204640489bb0bd9) (w 0x22a4058845d13fd 0xf8c49c839f0ffa 0x160440a8605081e 0x1fe417984f50d0a))) (q (q (w 0x11f43e2458192ae 0x2e9439287650eb2 0x1aac3fe873b0d02 0x1aa4284845d08ca) (w 0xbe417d82f305ee 0x20244ab87f9102a 0x20243d5820f1306 0x1aa63b287c51306)) (q (w 0x1ff439d87250eb1 0x23c4058822708fa 0x1904321863311b2 0x7ec25d826905d2) (w 0x13dc3e282cf0d52 0x20543ee82f30eca 0x260c40489570ff2 0x2c422e839085d3))))) (q (q (q (q (w 0x1ff434b83c48723 0x2054174839f0722 0x10944ab87f905e6 0x2012174c98d0b02) (w 0x2bd21c8c2e91006 0x19243b287c5031e 0x263440a80b10d06 0x1ff44ab87f90fba)) (q (w 0x13de03f816e8977 0xba44ab82f3086e 0x10a2174c4bb0722 0xbd43fe83ab031e) (w 0xba440687dd05ee 0xbdc408418f8e36 0xe46174880d05f6 0x246c40a820b0a29))) (q (q (w 0x176409887dd131a 0x19ac62c87ab0d06 0x255c3fc847d0cfe 0xbdc17a87650f8a) (w 0x1fd403f89fc8853 0xe7c21488050b1a 0x19ac43983970ffa 0xbdc17a847d0cfe)) (q (w 0x1d943e289570ff2 0x1fd2214c2e9101a 0x113408d88ad031e 0x1ff44398669121a) (w 0x1fe417c82f705ea 0x1d64174880d12ae 0x1f443fc418f8852 0x1d643b287c512ae)))) (q (q (q (w 0xe420c7c18f0852 0x113433f86b91306 0x1fe417c82f7031e 0xc598418f92ae) (w 0x16340e586f712ca 0x18fc3fa8bf9133a 0x6445f68109021a 0xc2418283070386)) (q (w 0x1ad4337862b0fba 0x49c39d811b120e 0x11f43ac82f9089a 0x2041ce8669121a) (w 0xbd4174880d031e 0x1f144ab87f905ee 0x2c42f641cb8eca 0x255c3fc81cb0ffa))) (q (q (w 0x2041ce8669121a 0x63e17b82f5031e 0x19243ee828105dd 0xbdc17a839d0cde) (w 0x19842bf85648397 0x1f143578a2d056a 0x142411885a10a3e 0xbdc3fc844d04aa)) (q (w 0xc2417c830705f6 0x20242d8818f0fba 0x19240e5859d0b3e 0x1b04477890d0cde) (w 0xbdc17a839d0cd2 0x1eac13982288397 0x1fe41ef863f1b1e 0x379c0e5881508ba))))))) (q (q (q (q (q (q (w 0x58c4ec8425083a 0x6640e086f7075a 0xbd445681910102 0x58e08687dd05ee) (w 0x25cc01d867b0841 0x4ec09c87130c7e 0x4340c7813f027a 0x162c3fa416382c6)) (q (w 0x1ff40c781630397 0x8a62c5818e82c7 0xbd4439827513bd 0x3743d587dd05ee) (w 0x13d41548b9a8463 0xad61798231101a 0x120405280b30715 0x10744568191148e))) (q (q (w 0xa7400780eb01ce 0x1c34086816305e6 0x123c17540b3831e 0xb34059880d10e6) (w 0xbdc17a82b50f8a 0x162440282290fea 0x1f740b1873b036e 0x63a059c18f0ffa)) (q (w 0x47c40a429d8b12 0x6dc118880d0b42 0x47e11487f50fba 0x21cc1cb890b1019) (w 0x1f143998641120e 0xa7440286e3023e 0x1fd408680b3055e 0x6dc17b82f50452)))) (q (q (q (w 0x1ff43ee81630e76 0x47e2c488048167 0x148440a4163831e 0x9a413a80b1101a) (w 0x19bc3348881121a 0x6b417b82f518b2 0x1ff43ee80b30eb2 0x2c62d487f902c6)) (q (w 0x2cc3ac827509ad 0x32bc5d341b78fba 0x954593850f03e6 0x6dc31588ef101a) (w 0x3164049866f0cd2 0xbd40588809097e 0x2cc3ac818f05ee 0x31142a240b182c6))) (q (q (w 0x241c47786b50a12 0x203443983ab0cd2 0xbec17b82f5164e 0x22f427681fb0ffa) (w 0x1eac0c784ff097e 0x1bda0dbc1630162 0x224040880d150a 0xbd4337839d10e6)) (q (w 0x2cc3ac87fd05ee 0x58c05887ab03f6 0x246c36c82648463 0x58c12ac1fb0102) (w 0x301214ec0b10f56 0x1e4417784a704d2 0x6b414e818301ee 0x1ff43ee80b30eb2))))) (q (q (q (q (w 0x58c05887ab03f6 0x224c32481b71012 0xf0c4de40b18462 0x9cc13a86f7101a) (w 0x2c43ee888104d2 0xbdc17a839d0cde 0x58e11487f48167 0x1bdc0e28195021a)) (q (w 0x204049808b0eb2 0x1bda059c0b10166 0x66c0da810d111e 0x10dc25687850e76) (w 0x6640c787dd05e6 0x72c05981b58162 0x63c08f87ab031e 0x63c06e84ee8167))) (q (q (w 0x2d437b41b78166 0x2984134828104ca 0x12ac256839f0332 0x13b4190880d0752) (w 0x12fc45e8ab5164e 0x63c3ee82f30b3a 0x2d605981fb0162 0xbac2c581b50fe9)) (q (w 0x20344dd86ad0c92 0xbdc40484bf164e 0x7ec0c787dd05f6 0x20440041cb8166) (w 0x190448388d9073a 0xbd40b181b505d6 0x1fe405887dd05ee 0x205416781cb0b52)))) (q (q (q (w 0x47c3e287dd016a 0x266c5a840b5831e 0x238406f82690f0a 0x445e5880d0e76) (w 0x18fc3fc84f505b6 0x20545cd88090396 0x10dc55b87590b5a 0x6dc2d085ab1536)) (q (w 0x162c40287f503f6 0x63c3ee82f30b12 0x2c605a80b30162 0x2ce046812f0301) (w 0x2d605880f9182d 0x2af206fc8950ec9 0x19ac35c8c5909b2 0x1f9207cc3610cfe))) (q (q (w 0x1f7c47e89cb0f7e 0x1fca08fc7570262 0x83c08f8163931a 0x13244fe411f89fe) (w 0x35943f286f5031f 0x263448187f31396 0x2cac03f811f0fde 0x1f7c3ab813101f2)) (q (w 0x83c68187eb0882 0x7044d2411f86c2 0x13fc47e8d650dea 0x16340108163041e) (w 0x47c68187eb0562 0x264c3bd41b58fde 0x340c4c641b79252 0x117445482088397)))))) (q (q (q (q (q (w 0x1efc0db87e50dea 0x1f7c2c680210226 0x6da114c7eb049e 0x8a447e41b78c0e) (w 0xac40da81cb0fe6 0xd841078d0309fe 0x19e42a7411f823e 0x83c47e8162836b)) (q (w 0x149c5a9416389fe 0x1ce40cd8ac48397 0x8a63e187570262 0x69c22e8c651309) (w 0xc7c11489b70fca 0x1fcc28784410dd2 0x260c29287ef0396 0x12040768b410b56))) (q (q (w 0x1f8a114c7df0a52 0x8a611482318b52 0x10843ae85871709 0x260c114810d083a) (w 0x1f7c5a985290902 0x197a0e5c5ab0396 0x32c013833b00b6 0x348c2b0806f138a)) (q (w 0x16e05883ab0126 0x602114c2831731 0x2640cb42839106 0xad626484aa853b) (w 0x5fa16dc1c10ce1 0x68c3ab42e9935e 0x68e0d487190dea 0x20e3ad80830e39)))) (q (q (q (w 0xba2179c0170fc1 0x181c5b142e98262 0x40c09c800f0012 0x24a44c988e485eb) (w 0x227447a42f78c0e 0xbee4c6886a85f3 0x2082182c28515c1 0x19bc3d943078a16)) (q (w 0x26f45b785e48613 0x1d2c4da886a8723 0x1dac0c088770c82 0x8dc2e78c6a872f) (w 0x33c00f837700ae 0x297c22581670b76 0x23642fb88f102fe 0x1194320864310ee))) (q (q (w 0x89424e401f8162 0x20400f824d04d2 0x1e6c4358cb9072e 0x20d43a5876b09fe) (w 0x59e3c8802280af 0x217208ac6490229 0x167c682422590a6 0x1fbc08a8695093e)) (q (w 0x1d2c0d081550fae 0x10940a6876b0286 0x45607480e1083a 0x3a408a89b31085) (w 0x180448b8cee822b 0x260c67982bb0c6e 0x1d2c3eb876b0236 0x1fbc0cf815506aa))))) (q (q (q (q (w 0x50e0118143029a 0x3842c581151049 0x93c4c541158286 0x3843c881148287) (w 0x1e5a073c22501ce 0xacc0118cf30126 0x18b40c685a9097e 0x3c4ab858b104a)) (q (w 0x257a08ac4d10fae 0x2fc679809304d2 0x10c01180a71336 0xe1c1c082b313b2) (w 0xb3c22a84bf06ba 0x11fc42185a90646 0x10dc240842310d6 0x1fbc2cf84250872))) (q (q (w 0x20941ef862d031a 0x45459d89570b16 0x3c00b80090fae 0x5ec11284d101ce) (w 0x1a542ad89668087 0x1d2c6828b3d155a 0x210c01182f519e6 0x26cc21282b3059e)) (q (w 0x18b425f886b0fde 0x16a406d810d07be 0x1dac4ab858b104a 0x89426884410086) (w 0x69a021c5ad0fae 0x209434d862d086e 0x10c0cc80e70b16 0x2dd4431404392ae)))) (q (q (q (w 0x39e0fd8914814f 0x45644d81b3093d 0x2bd20a6c1c118f9 0x4520d0c45d119a) (w 0xfd20d9c8430c76 0x21aa112c10301ce 0x336c24085950a62 0x7ec3ae841d0342)) (q (w 0xbd41128d2b159e 0xac40218835002e 0x210c0cc87ef0206 0x8960e081c30d26) (w 0x8de324896505dd 0x12542c5869501ce 0x1a4c1128825165a 0x6640e081c31086))) (q (q (w 0x8965f687ef0e56 0x6cc08a8d731945 0x6ce3a588351086 0x3a44aa80a51159) (w 0x242ac841d1a56 0x49c1588355001e 0x1cac3a587ef0362 0x10c1128103106a)) (q (w 0x1a0446481b3086e 0x6c415883551b36 0x40c395874b0fde 0x30ea052c043044a) (w 0x39c4c1802319e6 0x2944128b2d0b16 0x6c415883550e0e 0x894395874b0fde))))))))) (q (q (q (q (q (q (q (q (w 0x162c4d98824814b 0x221c4ae88631306 0x2040f982eb0c82 0x6545af802301d2) (w 0x2940e288ab0d36 0x366c34088c90366 0x40c3f783550362 0x8943a582b10e56)) (q (w 0x168465c40a58086 0x335a0d9c0a50fae 0x307c2e5862106c6 0x96408a851b084a) (w 0x190432388871192 0x181c44d81b305d6 0x7cc4a48c6304d6 0x6640408a9b129e))) (q (q (w 0x37458681970046 0x20d44278009020a 0x1f5c0a5872b0086 0x4560588843014a) (w 0x209405285070fad 0x56a08ac1150367 0x2c340cb81c5086e 0x3c0d9810501ba)) (q (w 0x45405287d70296 0x260c1cf80a6814b 0x17fc3358835099e 0xefc3838089138e) (w 0x10c00b87650466 0x4563f780a50ed6 0x1dac0218a5b1069 0x1d943eb82fb014a)))) (q (q (q (w 0x71c38387ef0332 0x1f240114115822a 0x63418e89550e0e 0x5c2c58d2b104a) (w 0x454052876b001e 0x1f5c11982cf0fde 0x1fbc02180a50ed6 0x6ce2c5811482b7)) (q (w 0x5c21b879d099d 0x25940438948844b 0x2a6c0f98225038e 0x51401181b3104a) (w 0x45405285b102b6 0x21c141415b8fde 0x21e3b5802312ca 0x21c3c880eb1365))) (q (q (w 0x2943b582330fde 0x34ac007818d0086 0x56c43585a1022a 0x5c2c58825063a) (w 0x6641df4087822a 0x21c039801701d7 0x17740114073814a 0x1dac65e814500ae)) (q (w 0x2943f7819f0086 0xe5c00f8af480af 0x67c3b58cbd0f36 0x21ac3f78cb9014a) (w 0x7e3a58043106a 0x4dc01189551a55 0x63402b87d7003e 0x1dac65e874b001e))))) (q (q (q (q (w 0x21ac052819f0086 0x7e3f780731972 0xf4452a80fd0e55 0x21ac232801f104a) (w 0x1dac65e874b106a 0x1cc3f7819f0086 0x10dc412401f814a 0x1ba469540578b16)) (q (w 0x209402180170642 0xad400fc01f0b16 0x209400b8057132e 0x7c25640878b16) (w 0x1cc05280570392 0x29fc55e401f810e 0x2cc05a405786c2 0x28ac17d408782fe))) (q (q (w 0x294039876b0e96 0x20d400f898310c6 0xa6c0b341158086 0x2b6c0bf809301ee) (w 0x20d408a86831126 0x10c3b58cbd0e96 0x2940398d63003e 0xfd208acb2d00e7)) (q (w 0x1cc08a8137820e 0x2c4106401f803e 0x45605885ce80e7 0x11ba0adc0b10ba1) (w 0x2c4328419f8162 0x83605888f28367 0x1822112c0b10cad 0x2c42e2424d8162)))) (q (q (q (w 0xace05885c88537 0x131a152c0b10549 0x2c450242b58162 0xd7605889d08577) (w 0x29a20f3c0b103cd 0x2c463a43638162 0x4a6058812886ef 0x307a1c0c0b10a39)) (q (w 0x2c404d43878162 0xe5e058842e8137 0x24f21cec0b108d9 0x2c40c543d18162) (w 0x2ae05880aa8317 0x82058c98310c5 0x5ec18a44298562 0x6ae0d585a2862b))) (q (q (w 0x10a2217c78f0e89 0x7fc3894117822e 0x1f6c46b87d48853 0x8a225c7c30fae) (w 0x1624430444d9026 0x45c2c4807e88db 0x1ee429a446f82f6 0x2c8c0fc8571000e)) (q (w 0xf7447d447d9306 0x34644d8448f8796 0xcc432d44ab9222 0x2b1a25dc861121e) (w 0x1c2c5ef89110116 0x123a263c2f71306 0x131c3b780931306 0x20e40de8a370e9e)))))) (q (q (q (q (q (w 0xf7401188470e5e 0x11f421284370796 0x1d9421084230fb6 0x196a1eec7f3021e) (w 0x20a42c68861121e 0x27621eec53d07ba 0x10944238215073e 0x91420e89b30a96)) (q (w 0x22c42b887a50512 0x1fcc4ab82af1222 0x1344481832f021e 0xc8c40b853d0976) (w 0x15c420e42158076 0xec10a82af0b2e 0x43e4c183dd021e 0x165c2c68d871051))) (q (q (w 0xab4430854f0a9a 0xa141308a810066 0x151c57042158f4a 0x120420e856907b2) (w 0x98410a82ad0a5e 0x21842c68829102e 0x165c2ac4215850a 0x8fc10d854d11ca)) (q (w 0x43c3d28285042a 0x43e430858d1052 0x85669988d30a89 0x6ea122c58d1051) (w 0xe42197c14f0276 0x27f21c8c4f5016e 0x21842378117077a 0x9121eec76f102e)))) (q (q (q (w 0xf7422b81990862 0x205c48880f9142e 0x219c43088390fb6 0x260c08780231a4a) (w 0x22e207cc7650ede 0x1f6c3a781bb1ab6 0x10ba122c7f304e6 0x205c12283dd8386)) (q (w 0x1d3c0dd8836848b 0x1c2c65882f708ae 0x8c69280f9048a 0x1f6c4c18867021e) (w 0xfd207cc8390eca 0xb1438b42458206 0x14fc35342f78eaa 0x8d42dd446f948a))) (q (q (w 0x26043f6423585a6 0x1f0c0d6875485a7 0x3dc04182e8835b 0xba65fe8bc10cc6) (w 0x1e2447282cf0b16 0x1dec11585a90b3a 0xbf40ef820b02d2 0x8aa247c77703b6)) (q (w 0x77c24781691306 0x2ff2115c1db05fa 0x1f643c6448f8b16 0x107c21b84250ada) (w 0xbf418087af01ee 0x169449281f30106 0x8c3bd858b118a 0x198c0ef82fd02d2))))) (q (q (q (q (w 0x131e2c588c48977 0x1d94105848f0975 0x1a1a115c1db0456 0x228a247c22b12a2) (w 0x231225dc45d11aa 0xc04187858d047a 0x214c343430f8d0e 0xb3c47244d78456)) (q (w 0x2bfc1748085131a 0xc042c68589118a 0x82c24787770d0e 0x76c26b87890456) (w 0xe2c2408a0a810b 0x246c040828283b7 0xb72115c2690db2 0xe1c055863d03c6))) (q (q (w 0x78e07d845d08b6 0xcac1af864b0419 0x1a24483839b0732 0xbac13d81e30942) (w 0x228c0c180fb05de 0x10ac32488930166 0x78e1d58c73085a 0x9ec279838113b5)) (q (w 0x60443b8cab04fe 0x93422e84430d3e 0xe645ba851b0942 0x78c33786950d7e) (w 0x78e1d5842d0856 0x1afc5b983810a85 0x5fa13dc8810cde 0x13cc09585450bf2)))) (q (q (q (w 0x7840f280b502b6 0x192c34f832b04f6 0x116c0c58387049a 0xeac216842b08ba) (w 0x7860f1808f011a 0x9ee25088db07d1 0x35e07780d70bf9 0x3be4c3868b0735)) (q (w 0xb763f181310f85 0xc2a159c2b30bd1 0x2642174c407086e 0xc7a180c5c30e22) (w 0x19ec211432d865a 0x1e7c07f435f8842 0x6540c888a9027a 0x3fe085819914da))) (q (q (w 0x1f8c3f683af1b65 0x2043e186f50fde 0xb84382438198c6 0xe040dc86f30dfa) (w 0x154218802318c6 0x22a403f80810142 0x340cc8a6d032a 0x3fe08d80ff0216)) (q (w 0x107c25684510321 0xd445484370216 0x1ce2170c1990132 0x6be6de86f5035e) (w 0x42c0cc82e10329 0x260c07f819085c3 0x255c170810b0332 0x6b43e640ff85c2))))))) (q (q (q (q (q (q (w 0x66c1df81a28217 0x6b607f800d0332 0x99613286d904cd 0x3fe07f81ad034d) (w 0x1dec33181a500a9 0xc740d141a581fe 0x69c0d28013035b 0x6b40cd41a58336)) (q (w 0x6960d381a5002e 0x3fc6c281991715 0x58c3f641ad834a 0x22a416d895a84cf) (w 0xe0c18084ac85c3 0x24040dc8b0e8603 0x101c00987df0df2 0x6bc02a438181fe))) (q (q (w 0x6641c08301083f 0x1bcc0dc87c28603 0x11460cc86ca8887 0x66424484370965) (w 0x11461c0841f08a2 0x1dec00c81b900a9 0x123e0cc8b7701fe 0xc021f5c43107d5)) (q (w 0x2fdc02f83eb0912 0x11440cc848f0276 0xb840d6841f0702 0x10dc0cc84b08603) (w 0x32a40cc8d4e8703 0x41449943eb8332 0x225c2868c2c883f 0x239435982750a76)))) (q (q (q (w 0x77c042877703da 0x274011841f0ef6 0x132416583eb0102 0x36a41e1839f01fe) (w 0xe0c00b8d4e810b 0xe041dc836d010a 0xc0417081ad0332 0x6640078d4e810b)) (q (w 0x66c042c301010a 0x6b404180ea835b 0x69c04281a3010a 0xa1c0114083810a) (w 0x6641b38082810b 0x2c345c040eb834a 0x69404180ff0332 0xc8c210408381d6))) (q (q (w 0x316c38440eb884a 0x2fc031817681ff 0x1c007804d01ea 0xf7c082841c834b) (w 0xb8615d81ea835b 0x8a10cc2190045 0x2acc6b6430190fa 0xdb61348af286cf)) (q (w 0x721c0c9ef0045 0x1a321c1c17b19a6 0x221441543df89da 0x107e02186b287d7) (w 0x2552005c00b16b5 0x1d0c16682eb02ca 0x10c64f387e282cb 0x114612c85f104ad))))) (q (q (q (q (w 0x2552244c1fb04c9 0x2424389448f81ee 0xb3c24787f08967 0x2324128448f8262) (w 0x135e247802284a3 0x13be18a81bb14c5 0x13044b082550045 0x141e09884d106c2)) (q (w 0x1502284c4890045 0x1fb2261c4c3098a 0x12cc24444c59306 0x11a425044b383f6) (w 0xe1c1e8450b8742 0x145605583d08a1b 0x2bd432388c90a16 0x1f2228dc0fb016a))) (q (q (w 0x5a4011451d859e 0x106620c875c8a3f 0x1ae48d806b0a69 0x255436d80f71391) (w 0x8a290c2cf0242 0x94c3cd4525890e 0x21e4011425383a2 0x14a622f87008a4f)) (q (w 0x2364478855d09c1 0xb3c32086430c66 0x14c64be82ea89c3 0x167c3f1453b8a1e) (w 0xed449045478fe6 0x8c0fc8264876b 0xf540ad86748a97 0xf5653885fa82b7)))) (q (q (q (w 0x6021cec4fd0739 0xe44145454d8db6 0x26f450d85230902 0x1b3a1c8c22d0222) (w 0x148e423870b1a32 0xfac24782cf0899 0x6fc44487cd1056 0x9a421285230c3a)) (q (w 0xf1c5b7838b0bca 0x16741c8839f06a2 0xe4627a858b0042 0x36400d80530c09) (w 0x282c07b840309de 0x10d421987b7083a 0x8420783510cf2 0xe44116859d0b16))) (q (q (w 0x1204061831e8037 0xbe412b4053845a 0x8c0e68b2f14f6 0x9a43718891050a) (w 0xe2c2958389071a 0x5ec54f80530636 0xa2a029cb2703e6 0x1ec451f89bd016e)) (q (w 0x14c2d740b789ea 0x14e00d84bf016e 0x19e43d884330185 0x30e11684f5081e) (w 0x2412142c0930955 0x30c2d742f9859e 0x6e00d84bf00a6 0x241c464809f037d)))))) (q (q (q (q (q (w 0xbbc320864710ee 0x1ec2029c56b04d2 0x13d450580530ace 0x6c207839f131a) (w 0x1f2c1f787d480a7 0x19241348af10de6 0x222418f86950716 0x14c21284450a46)) (q (w 0x103c1cf8b6f10ca 0x260c116817b131a 0xa241ac40538036 0x6ec4f180c4837f) (w 0xe0c4134389927e 0x5dc08d80ff1386 0x92c01182470712 0x2e9c4a98cdd0dc2))) (q (q (w 0x1094010898d037e 0x1a1421983fb07fa 0x103c1cf86790782 0x8b400d898300a6) (w 0x6e268817b09ea 0x1ad2029c90707e1 0x8cc02e41bf92da 0x4c412a896080bb)) (q (w 0x26a437986fd06c2 0x13b453083b512ca 0x106420e424b80ba 0x23b449381f301ee) (w 0x22f40118965165e 0x120c25f866702f6 0x17412585990b0a 0x1a4c0bd859d10ca)))) (q (q (q (w 0x92e2cb805d8036 0x22f444489650c39 0x92c2ce84bf10ca 0x1a4c0bd805d084a) (w 0x404435405d8036 0x6fc2a24101906a 0x8c4b288eb0202 0x178a0dfc01b0d26)) (q (w 0x1bfc4238843059e 0x249a125c7cd07d6 0x2f8c24482690102 0x5ec0fd84b301ee) (w 0xfb400189488707 0x2224250837d0686 0x40434a86bf0c26 0x6fc59788eb1102))) (q (q (w 0x13440bd802312ca 0x6c349824b0042 0x6fe25f88bc8203 0x1742c583830201) (w 0x1a541c182368203 0x92c08084251112 0x17600d869300ba 0x25c20e83ab0319)) (q (w 0x12fc0b484890832 0x283a080c59d03f6 0x17ec1bc88df0ac6 0x218c48b89e706c2) (w 0x16741d5817b0fae 0x1a2c0808023046f 0x92e02e801b0203 0x5941158be1198d))))) (q (q (q (q (w 0x1f3427c859d03f6 0x9d414141659892 0xde60118c5b0457 0xfac6d4817b02ca) (w 0x59600d824b1086 0x7ec25f8c7f04c9 0x594241424b8b3a 0xe0e0fd83a882cb)) (q (w 0xe0c01182370d15 0xfac1158842846f 0xe0c011823718b6 0x594115c01b02f6) (w 0x6fe2ce81be82cb 0x4041f5884306f2 0x59402e801b02f6 0x249a080c4830456))) (q (q (w 0x107407b88af06da 0x13ac20c8081012e 0x16740fd84bf04ca 0x78c3ec41659b52) (w 0x24c3e787d70e2e 0x32442ce80a68457 0x8ac4f385ff0cd6 0x29e049840709a2)) (q (w 0x29e0538c911069 0x192444988991a41 0xc8c0498a490cde 0x13b42cc85850cce) (w 0x167407f40a7814e 0x8c05380ff87d6 0x2712053c17b02ca 0x121c0bd8233122e)))) (q (q (q (w 0x3fc21288890d2a 0x5ec05383830046 0xa4c06b40a78906 0xa6c04384fd07a6) (w 0x116c0c582250156 0x234047827b03c2 0x35e21681e30856 0x29a07fc21d0a71)) (q (w 0x17600d805d0202 0xb3c247849d0af9 0x1a2c1d5886b0fae 0x123c1ff82ea814f) (w 0x1f344158847059e 0x13f41c387168203 0x1dd43e785450a2e 0x2aac13f82ee8317))) (q (q (w 0x1dd4268818b0686 0x9820c5c2eb05b2 0x29cc13487d501fe 0x3fe0fd84ed0a8a) (w 0xc8c244808100dd 0x14940c580ff1232 0x1a3c324893b13ba 0x1f5c22e84a10d2a)) (q (w 0x12720c5c7cb0fb6 0x21ac0f0c4bb091e 0x9544e241e3906a 0x8ac06b872e8457) (w 0x134424788570f46 0x279a115c131080e 0x8ac01182751106 0x2d404781828457)))))))) (q (q (q (q (q (q (w 0x255211bc12d06ba 0x1c841c3823718f2 0xdda12ac82d0f0e 0x26c5248a290676) (w 0x142c12a802304ea 0x241c46488890942 0xbac320864710ee 0x1e1c4168839059e)) (q (w 0x120c0c581e30456 0x6c02e8101014e 0x8c26080b080bb 0xeac268886b091e) (w 0x8a053c68b10ea 0x27b425c84f1198a 0xb6410b87d509fa 0xbac05986d513ba))) (q (q (w 0x192431588931282 0x186c34a8689096e 0x18342c784a10ca6 0x1f6c3eb845d003a) (w 0x13440bd87cf0eea 0x141c0f08866803b 0x2aa200ec01d1306 0x93419c834314e6)) (q (w 0x4a40bf40b18cb2 0x109c206808f041a 0x119c058860d0612 0x232444484a10a16) (w 0x192443b89071276 0xbac32086450c8e 0x20b441c8835059e 0x29c00e87cb0f0e)))) (q (q (q (w 0x1744c684d10202 0x230c24b401b8036 0x1abc02b401d8942 0x11642af88ef0366) (w 0x21fc4d5815d0bf6 0x2e419a405d86c2 0x1094011842100f2 0x4c468b86dd0126)) (q (w 0x157c02b407986c2 0x15e48688ef0dde 0x15c2fd80870e4d 0x11640d982250d5e) (w 0x1c0c02e80f700f2 0x1cfc62088490f26 0xeb4098853d0b12 0x15e1cf83a1074a))) (q (q (w 0xdcc01182870999 0x117c38180930e8e 0xd842e38a3b12c2 0x4c42c48c41100e) (w 0x16c42ce8c3700ae 0x11742708af480af 0x15e02b8c3708da 0x238a02ec9390999)) (q (w 0xca4320892d0536 0x2f6c32e887709b6 0x108c017816c80f3 0xf2c0bb8aff0696) (w 0x120456180f500f6 0x3dc1fa85cb084a 0x46c097812b00f2 0x8c67c804f1a2e))))) (q (q (q (q (w 0x1f540fe836100ba 0xe7c1d686f31306 0x1f4c3ba87cf0f8e 0x240c03f87db08ba) (w 0xbe0bd898d0c4a 0x22040c0832905c1 0x1f3c0bd8cf91492 0x172027c8930eea)) (q (w 0x1f541f786f3050e 0x277402780231306 0x1a543448649120e 0x1894481802f0942) (w 0x11743e987c702f6 0x1b5a017c98d0fb6 0x349414289e709b2 0x2184433810f0046))) (q (q (w 0xc12027c98d1306 0xc2a03ccc510df2 0xa1c02e85510b2e 0x24c65d405d80f2) (w 0x4c4249805d0046 0x844818ac908ba 0x13c1678cd308ba 0xbe00d8057005e)) (q (w 0x13e017801b1861 0x2204482866f187d 0xeb402e40578126 0x19e402e4079873e) (w 0x21e3fd86fd00f7 0x190434a8c7b12d9 0xc52053caf11102 0x239a058c11b02e6)))) (q (q (q (w 0x10ac1ba8641145a 0x25842498877064a 0x2c40c08913138a 0x29c13c827d01ea) (w 0x21c0548089039a 0x1f2c0bd872100f2 0x1452043c4071072 0x4b40fa82b306ba)) (q (w 0x2f6c0c0895d019a 0x22ec3208877110e 0x293434a850b15ea 0x21c0118093041e) (w 0x101c03f8903026e 0xb3c41687871062 0x20cc3e5898d1072 0xbc00d804f1306))) (q (q (w 0x5ec027898d0c4a 0xcdc19a402f8036 0x13e0558421072e 0x34aa043c59d08d9) (w 0x29e4f3887712c6 0x34ac058cab113ad 0x30dc04382cf08ba 0x21fc5f386ee810f)) (q (w 0x199a066c87711b2 0xe5c19b833502fa 0x1a245b6842501ae 0x171c22c845b019a) (w 0x21243c983ab06c2 0x101c2c48d2b1882 0x11742e340d78262 0x35c43083ab06c2)))))) (q (q (q (q (w 0x30dc2c48d2b1882 0x29c01140d78172 0x6c0438c3701ae 0x30c400d873f005e) (w 0x224c2ab40878036 0x29e34489070d2a 0x5ec67c82750429 0x334c68740d78fae)) (q (w 0x4ae04389828203 0x1a4425084d302e9 0x1f544c687db08ba 0x4be3e987d710ea) (w 0x17fc1e5866b0d41 0x13a0aec87f03de 0x2db4212815d01ee 0x215c20380cd0d12))) (q (q (w 0x234047847d0f46 0x171c4b0845908b6 0x219c488886b0756 0x1a94099404f8262) (w 0xb3c22e80b102f6 0x13e097898d009e 0x261c26d84c110b5 0x17fc313866b08a2)) (q (w 0x13c01189e70126 0x2634080404f825e 0x4ac097804f0042 0x13e043802f0036) (w 0x1afa066ca5d0305 0x4a410689a1149a 0x3ec1d983968203 0x241c06680a70d6a)))) (q (q (w 0xca4077806f084a 0x298a066c407011e 0x2ac390412b859e 0x604464808d16da) (w 0x4040958a4f1b36 0x14442348467019a 0x263441c82cf003a 0x20b434588350f96)) (w 0x260c41988310f0e 0xbc043804f1a1a 0x1d8036 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,282281160255049905683988545575),(1,3874275668825586860071),(2,8597196169775274279026),(5,1040455773099229350),(8,1409163),(10,1409171),(12,657604719695413264),(13,69823731205976834428895263),(14,67707889516558232515248159),(15,131956496031856),(16,14362820694),(17,1425454),(21,13355929156955450859567),(22,13423141001),(27,1085463729074856075),(28,15502671918),(30,64987068462619518303322247),(31,69521536658090267861590063),(32,82209907429036953385967623),(33,131956093378672),(36,5829734127279257419805),(37,1012731670813146649328397598752),(41,1860048773208743950),(42,15101255704),(43,255039829007527601164031098911),(45,18777475346039407842518312406393028639),(46,8892285521009960468496),(53,70730683757550851216162958),(55,4169401058205423108110),(57,264949393471234821048244518918),(58,14508844018487257410486286),(60,8892285502862784118865),(61,72845602925063205334728720),(63,121510666362994),(65,1761313),(66,132503030603822),(77,124836680528061379620634655),(79,827030392408698227363630276625),(82,131952066846832),(83,106695673542748769691623438),(86,1008902534469935200),(88,4169401060404111048736),(89,1288079523354763275),(90,15089589791725851959306),(91,1085494518957654160),(92,968376186211197043),(94,1013431425616298014),(96,132503030833198),(97,1139543212379881617),(98,623992510225402346361575964719),(99,117658348609675),(100,1035925782508257423),(105,37782879758955350080094225),(106,526983834202955827),(107,594267437707984215100581339167),(108,1135039612752208058),(109,16980508762),(110,118210050777247),(111,1859771),(113,1950094375933706257),(114,8855473103156010442903),(115,1040427731861528690),(117,118207567044679),(118,129208118935598),(119,100954161428939082754998286),(120,202865264607246),(124,76171219002316789994455154),(127,7464503684024450762959608108154938),(133,1008908581716049953),(135,9298244507115392565362),(136,132506654998701),(137,126458267025555),(138,1823976541990764550),(139,76170813119897921514856480),(140,72543851207124648956395635),(142,14362001441),(143,8485984209098596900911),(146,1139534415481462992),(148,14351832620417824284678),(154,309517351981630532920128282650),(155,126458266804338),(161,1035925780897513519),(162,131953946124400),(166,788217356501598353),(168,309514329630111447007919161370),(173,282276323961615239049438642182),(177,47152313304554535794466863),(178,344404141163900859297926350831855142699039),(179,127005539614766),(180,127008761233583),(181,72543851193611646823170163),(183,596756620472206877527929012338),(188,1080943082922565647),(194,128107534762134),(195,1860045476150861850),(198,1080982118203474032),(199,8302025743299048390801),(205,10604478497),(206,4612167953619255418909),(207,307039356319764441765379637276),(208,37782510941179012280967200),(209,10604380193),(210,36558070269964670229451988362356424843),(211,15033679905),(212,86871082803233),(213,436899743470370833),(214,986407080079646867),(215,85771570913305),(218,8892393609601316421777),(219,87421711687744),(221,138550948626493),(223,1139538264577138803),(229,1067482319806980160),(234,2312459644815663473041492838440974),(235,199027308847139),(236,873790146729820294),(237,9003096602488480481456),(238,873796743799586950),(239,124804368777350),(243,2312459644814704246859857712767010),(245,122105197422654854925770786),(246,873793445264703622),(248,1292577078218448927),(251,1324114368224616454),(254,1085469776657129530),(256,69520097600345405832347763),(257,34156102444244243623182365),(259,9298212941231439978587),(260,3579082722150455705617),(265,4612208486566060326944),(266,4169428075403664547854),(267,10994736881380184383498),(268,102815948431406),(271,71333560175304735051579531),(272,11745460366),(273,9335137992516717527200),(275,940939013525403961419945697309),(276,6457139642003507781767),(278,16175128771),(279,4612167953619255377949),(280,15771320384),(281,8855419042361449373723),(282,114859537981668596111482906),(283,1012721392508412451532799434777),(285,5111761502069503355922785470251040),(286,1035951623783465160),(287,1941675),(288,8117522252871595458717),(290,1035946122466713714),(291,41875428490870182496116642493294305312),(293,1139537713680474227),(296,874005314993922238866702680079),(297,11142914320168420458531),(302,97318524297355),(303,792727004046802990),(306,11745411214),(307,70727916345067193695166511),(321,2398292919958622126094),(330,526983834202693650),(331,37782326473739374294351901),(332,12550824050),(334,716157013214765191),(335,981871590654828571),(336,1099004767009914994),(337,1040455770481967239),(338,7707625168855826912316079257256008),(339,97318390079534),(346,4317051569790144544820),(347,8302025741648572702865),(349,14942272545964605792262),(352,4169432573505733533710),(354,10551929459066727030809),(357,9335065929973467701393),(361,1053944571681431595),(362,788217356501565579),(365,118208171581585),(366,981886977643372571),(369,4746623636867140924571928196530190),(371,898782251622495135889449558077),(372,15101255875),(374,19647258394225192019943446),(376,37783101309053012338253841),(377,123158389833761),(378,95668183212179),(379,86445059002857980187590703),(380,309504657042845805769784557582),(381,131949717766256),(383,128657491845258),(384,1085470326144426030),(387,1035951073959657561),(390,1080992018707652811),(391,8486515691034734837894),(393,126458670014677),(394,981886983817388059),(396,8302007725051442905245),(398,1013428126678753425),(399,116561924391106),(400,1139534415615557826),(403,5111746641950376894593562957013039),(405,12027736550504451858438),(406,8523364152535621886146),(407,1134994527674785853),(409,117661167575174),(410,126457260597382),(414,126458938450115),(415,1360122824748253201),(418,279801350429790208583092281358),(419,1085497266058666129),(423,69521278381151396816289907),(424,138552492499059),(425,62678673104960),(426,1080966175620202557),(427,9335137998565105475800),(428,15503900844),(429,34156139369243294849949728),(431,8043748798918967836787),(433,33853944816845430664527916),(434,1085495067303846033),(435,37782510941183410327478304),(436,12175328519691929477130),(439,131957033328807),(440,1053928081825734689),(445,557138303620693390614241427470),(447,1925207),(448,41875550224938258443153714706584657952),(450,8892344067806392090784),(451,15052993577442018426905),(452,2810221966101174968502542933690332233047859232),(453,132506654974128),(455,14020088509750865256508),(457,596756919013758955509357436960),(462,279804675123404139547209375778),(468,139104328818854),(473,111234162421339913628229664),(478,72846267147483441855479922),(479,1013416579524960401),(482,1085491219483205826),(487,9003092098339768557768),(488,123323420671525002857349152),(490,1292601820317581372),(492,118211795902578),(494,1085491218274836637),(495,576914214040456032428866527264),(496,15033794593),(497,1085494518890209394),(498,123709622419650),(499,64986219916900675764797586),(500,7017998479299053705291418459914246),(501,8265123232001669980187),(503,4612167956919937654801),(504,1504264402646474766),(505,69521278376613707965841523),(508,4868357728522675976307766825582622),(512,6936696433977169428620),(516,4169256920475479834655),(517,3579060207449847095310),(519,16175128784),(520,1418702606461001760),(521,12765583798203610259485),(522,8560329705974465749190),(523,9298244507668236140659),(524,7933050320630372941939),(527,1080984316354281584),(532,8523233514057674842227),(535,1085491218274844829),(536,86446239171124938255106079),(538,76171219006818189391183987),(543,123159866687693),(545,837748699420696601),(546,9298244509318174679241),(548,111225787599529899735916561),(549,5111761502068100979982040536834080),(565,851283145722814621),(567,39881586497192808686765399214926315534),(568,15032655896),(569,1085491219952844960),(572,15436636275),(573,10588994084000791658528),(574,968376186211197042),(575,995415927595483293),(576,119311441690818),(577,14362820723),(578,79724190720046),(579,1950120765420855328),(582,76473561164692741804105885),(584,1139534414743093408),(585,436899743470403601),(586,12986944724889504055321),(588,132505983885488),(589,76171182126839190646915136),(594,8486150854381987700785),(595,1466540),(596,8486475169636828831898),(601,69822329059757061068423283),(603,194621209362531),(605,309514329630138465305336471566),(606,1013430875927601309),(607,15705333875),(609,202317723639856),(610,7651278912),(611,963850593868234867),(612,1013426478418247825),(613,8892344074404938547394),(615,1013424278388080797),(619,571966080439308831994702725151),(622,9298240005713647476766),(623,1085496714558021771),(633,1621353597059530792),(635,596756620472197870328674271346),(641,827020117424760866123944001550),(644,15503310894),(645,1585335794821341216),(646,1010265462141132823406598946841),(652,37783101309053563839152154),(653,170157800777971224772328093907782631350282),(654,309504657042841293923350167569),(655,127008761233454),(656,571981193266432611870696529949),(659,837752003123634222),(660,29319808766378283138105373),(664,4612208495362153349152),(665,1135039063399415980),(666,8633913992245169733770),(667,14362820711),(668,1409195),(669,8744319704667785756704),(671,8855491084563197567006),(675,8322236480),(677,9530564654),(678,19647221428670654268522510),(681,132503165083793),(682,4462655062553778140785110022332570),(684,118761685409906),(691,16443531378),(693,1085494518219145330),(695,15235178610),(697,124808731189362),(698,1013431426891710658),(705,16443416690),(707,138554908500083),(711,224308023312470),(712,1085465928232419494),(717,1085496714558021798),(723,128104648720534),(734,11142914371302220750890),(735,508963939410108433),(736,9298212976973085073594),(737,1013431425616593053),(741,65289927034732198289293326),(742,117269494144196338226946082),(745,15089887040847405711394),(746,4169450593402942357552),(747,1932159145617358880),(749,118209446469678),(751,111225787599529898595065903),(753,4169256927621567168529),(754,1135034663943438451),(755,708169410360627974135089586208),(757,15975961310915394396191),(759,14362239040),(761,851283144514707486),(762,842260551895662620),(768,3514655),(769,1950141653927059470),(770,16175128748),(771,87421711704209),(773,911200040096166688525549699102),(774,215511930290262),(775,9298240005718076661856),(776,3186983),(777,13577312604387119996975),(779,3350823),(780,237499880882190),(785,19647258394225192691089440),(786,76170813119897923394715680),(787,3481903),(789,3547439),(790,120411020517523),(791,11142306355109513519118),(792,127558852329543),(793,3383611),(794,2580783),(796,4612203982417885093917),(804,3547457),(805,3187015),(806,4169450606599229603872),(807,93469629595694),(809,3219811),(810,9298167939323516395550),(817,711649014735487006),(819,8043753311868605218931),(822,3514703),(825,5387097863744825712655),(827,309519165923789298674753200160),(828,1085484072456175761),(830,109412398870107955571154991),(832,3514715),(835,1035908187906162790),(840,37783101309060161311834144),(841,131956428898385),(843,1085494518890537074),(844,111230030490288337657004079),(845,87971601793171),(850,190769629986848),(856,594275899967414643361159962656),(857,1080944184179867760),(859,8265127720761850642528),(861,702641815480746012),(865,1053922586415644778),(866,126458535796883),(867,27808651491857247890653210),(868,8486515705333084250312),(870,26296350451642499535708185),(872,32342160285472444234817567),(873,11585118278274758623261),(874,13356005721448725102683),(876,1450155),(879,32342123342418310018056206),(881,1409191),(883,1288047087694594065),(887,12765628834200420835359),(888,1035951623783448776),(902,1040433779175383155),(904,981902930294153331),(905,837760800223543411),(906,69520097600345405832421491),(911,8302007727250063229073),(913,1135034664279015539),(914,8301971691855974490269),(918,1013428124329853073),(922,1035946675981140168),(926,8265123215508995792923),(927,15436791923),(930,1085491220019953824),(934,8855473107004368265330),(936,1035923582545551507),(937,981902925864427635),(942,950361787097858163),(945,1135039611745673331),(946,1532018),(950,65892213201735360400810000),(952,132506655146182),(953,127558047432916),(955,837749804301860922),(959,1657386792259428400),(960,14698274951),(962,69823768112991732306780275),(966,1008886590141939808),(970,1441214007528095791),(972,34156139261156903793066016),(976,508942494101323793),(978,16912842876),(979,12765561280206010277917),(980,76171182108826443418501235),(982,1445717609303212064),(983,14206428078128464511811598),(986,15938423776683032313870),(987,9298244507667900555379),(989,648596970684858415),(990,19647258443756541516685334),(992,9298244507668571668595),(1004,4169401058205087686688),(1008,1008913529519095841),(1012,7342313101426514198542),(1016,37782289463144990367801366),(1038,96768164479022),(1043,981834202628743191),(1058,1080943082922696719),(1065,1794151),(1066,129203220201502),(1071,9335061360394082050091),(1076,126458535329822),(1079,896334481762684743156805001246),(1080,69521278381153046150840435),(1082,1080966171660525626),(1083,3383583),(1085,37783101309053562094067729),(1088,238048629882912),(1091,3383599),(1093,8486484160886587252763),(1094,1035908187906162775),(1095,8302007728897048887441),(1096,132506654843053),(1097,3547423),(1099,309519165923712734181814820878),(1100,1441214007527989280),(1101,8855419025868775497821),(1102,2482463),(1103,1080949679992578107),(1104,176484971577358),(1105,10551947470165694996494),(1106,1080992019110355094),(1107,11142315338119512449038),(1108,15033565217),(1109,1013406134097330321),(1110,118208171557006),(1112,132506722082992),(1113,118211527385238),(1114,126457864577158),(1115,1364608281359892494),(1118,127558852821167),(1119,123153624744032),(1120,19647258394216945615552526),(1123,8523359635189078581294),(1124,3514721),(1125,4169401060404110942240),(1127,87420772114478),(1128,2951812344557387202574),(1132,3383643),(1134,309514329630138468605683433504),(1135,3416379),(1138,1134987379708313724),(1141,5111761499046967445950728801353744),(1142,4169256920475211399182),(1144,3416445),(1146,86446239720617418101612558),(1147,968356393055764614),(1148,842260551895662682),(1151,986407080079573106),(1153,126458267345010),(1154,19647258394225192422604814),(1155,3383631),(1156,86871284777103),(1159,1135035207524417638),(1160,1135035763588563019),(1161,2951794321361710825489),(1163,1080950779504091151),(1165,127005338452110),(1167,8486340029205837258813),(1169,1558304301117038618),(1170,15503745190),(1171,2398292919958622093326),(1172,87421711687815),(1173,842269899086766219),(1175,126454307119132),(1178,986375739971518528),(1179,8486340030308973068315),(1180,1085484071449370769),(1181,3481969),(1183,1135030266030686301),(1184,3383659),(1186,94905289007684416478355482),(1187,797233351916396574),(1188,2398292928205429145614),(1189,8671010163816297185394),(1190,2974017),(1191,968376734893260864),(1195,1794162),(1196,32342123342433154566053905),(1197,15033663521),(1199,19647258394225192691040270),(1201,1855545173246074912),(1204,1080943079768596527),(1205,14020088508102268911676),(1206,124829560836968207312216081),(1209,118211594215559),(1210,100953275899622720009322576),(1215,11141300275),(1217,1925234),(1220,1058442130840871051),(1222,2072690),(1224,1013431426622922866),(1225,87421711687819),(1227,118761685950611),(1228,123709823721632),(1229,1080984871277559889),(1230,1013397337668722827),(1231,97024266985831736293974033),(1235,124830151204836161129668622),(1238,18136064199188913963876366),(1241,123709488251030),(1243,1080987620124303517),(1244,896344759624742125226357907486),(1246,132506654998704),(1247,123709488234656),(1254,4169428057811411148814),(1257,1035946675981140177),(1259,1585329197751697440),(1262,1441220604597805088),(1266,37782916796576828725092377),(1267,10551947470166701637663),(1271,41875550224929795667250472380984057888),(1272,118761685926023),(1273,39881383489863208576787750924763750432),(1276,4169450606599229489222),(1278,123709823836368),(1279,1562802403186180128),(1280,123617277192009961460531234),(1281,130307229155533),(1283,579424551788798115483334361226),(1284,127008023134343),(1285,134156593717464),(1286,123705729720467),(1288,183631797157902),(1292,1013406134097363089),(1293,132506990731472),(1294,1013428676904345745),(1295,4612172457219889520669),(1298,29319808829428677921341469),(1299,8117288055794293702795),(1302,1441187618846318624),(1303,87421308977238),(1308,1657386792527601681),(1309,2951812335760220307473),(1310,981886983818403975),(1313,4169297444074959347729),(1314,1053962170175938590),(1315,8264929562378313613462),(1316,1504246260704862239),(1320,4612208486017445355549),(1321,102815478497427),(1323,9298244509318174343339),(1324,1040434330005061779),(1326,1292601816894627872),(1328,4169432579004432777248),(1329,2398346963154150572054),(1331,37782510941170765541007377),(1337,13577366650333239771216),(1339,1139543212379873485),(1341,8117522258918036971660),(1342,968382784086392978),(1347,127558852821031),(1359,127008761372873),(1368,194068164870176),(1370,127008761258150),(1371,127008090284167),(1379,3579064711052293046286),(1381,1040450275608092807),(1383,127008023060630),(1387,37782916796570231252451357),(1388,1585386372356243488),(1391,1360178899908419598),(1392,8892285521011236274349),(1399,1657454962584191024),(1400,11806479192865622065184),(1402,1441220604597854240),(1403,19647258443765338347929626),(1405,873796744135131270),(1406,8633913992245169840270),(1407,1035946125889290374),(1409,309519165923712737481087778833),(1412,1008926719497068587),(1413,11806208973588706598929),(1414,968376734960574611),(1418,8855274904080005603375),(1424,96718677547955175890878481),(1426,716157012677836886),(1427,132506655146150),(1430,131956832125040),(1431,86871082655759),(1432,1657386792259026961),(1436,126458199785502),(1437,8855274911783164182555),(1439,1504264404458881038),(1440,86865713946639),(1442,126456320155706),(1443,788217906391597191),(1446,11544018974),(1448,37783101309053013345042446),(1450,788217355763310656),(1451,72844938756707060769087634),(1452,842260551895662656),(1453,1040455773099180166),(1458,9298172442926029996188),(1461,12765561280206010277919),(1462,1585329197751664672),(1463,123159598211216),(1465,1504261105521393734),(1466,1504261105521393678),(1470,8596691689091371499552),(1471,968370137823658119),(1472,968361340858089606),(1473,126458200014906),(1475,968361340858146959),(1476,968383331963191431),(1479,1625855543258439686),(1483,6457072074813548388382),(1487,1085464828720693278),(1489,1085464827579736094),(1494,126454441336862),(1499,9298140884736309698590),(1501,131955691233424),(1504,675620217716523094),(1505,7932901688646181142558),(1507,1053965465221275735),(1509,96768768655499),(1512,8892344068353730928655),(1513,129203220398110),(1517,1288055334098952214),(1521,6494042135150621548688),(1525,37783101309056312685330464),(1526,87971601817747),(1531,720663362090942603),(1532,788217906391654539),(1533,7158124917955404873866),(1543,1859756),(1549,85222285762590),(1553,117658348314654),(1555,86869069873182),(1563,126456320385082),(1565,2398346971401226027025),(1566,1008926170479853643),(1568,128658296430698),(1571,1008927826593251472),(1577,15436447846),(1581,1008893184392421391),(1582,11806425149670160719904),(1583,197919140020263),(1585,131951059410991),(1586,131947905556544),(1587,12987070839973862924320),(1588,79169132552207),(1590,126458870521952),(1592,34156139337732941200875552),(1599,1040455773099180175),(1604,1085497267669303441),(1605,11142545051387255144486),(1608,4169432579004432769056),(1612,45639163565476566330982414),(1613,106390084321065885076029457),(1617,12765583798204147130397),(1618,1585386373430124576),(1621,226503757791264),(1632,37782879876034095910985742),(1633,11585037196439035723823),(1636,202864257794080),(1639,96723363809133160428855328),(1652,981870487184056384),(1655,10551803340134145040398),(1657,8855491099955487432747),(1658,41875550224941885146564326238527291406),(1659,708177872841491411418101317646),(1660,837756396002205711),(1665,15435980864),(1667,1135024762163830873),(1670,126458468679770),(1671,138553901891708),(1676,9298140900131283918875),(1678,118207567437958),(1682,9298212957725321977899),(1685,131956831314032),(1695,128658297241706),(1698,126458199769116),(1701,87971601719431),(1703,968361891486384273),(1710,8043618171438351753274),(1714,4612194984013112664081),(1716,8486484144393913065499),(1717,873801144060690566),(1725,72541415948638605697663088),(1730,986406526565703814),(1731,8486475169637432737926),(1735,968370137823658123),(1736,1085463728873414795),(1741,235299850911776),(1743,1013397337870090382),(1746,66498742345054909403119756),(1749,127005002678318),(1752,13577312604388730609711),(1753,32342123342433154566053902),(1754,38884381549102805915778324874065657998),(1755,7932883666001871388806),(1757,37783101309038718284464145),(1758,85771571175457),(1760,1080943082922844193),(1766,8855279415932480438384),(1771,1080980472493310064),(1772,14228807829),(1775,837755296960430113),(1776,5111761502069281994993905250607162),(1779,118761685377159),(1780,708172432674942803185632542751)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2576238 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x7400d8c6d1305 0x1b9c03d86fe805f 0xfac3ff87cd14ba 0x29742f3404f880e) (w 0x2634423804f0046 0x14dc3e6817b1206 0x33c0ad404f907e 0x2cc340808f0dde)) (q (w 0x1fc452e8d9b1146 0x211c167851908c2 0x20ac203878b131a 0x31b402788430a6e) (w 0x20fc1f5802f1082 0x6e00d801d0f9a 0x7621a8439082d 0x76c24085870839))) (q (q (w 0x9a4440402f8716 0xe7c524866f005e 0x167c37182ad0222 0xc8c45e8023164e) (w 0x13e27a84bf09c6 0x13c3e080c3016d 0x255c2d487c7097e 0x21e2d4801a80f7)) (q (w 0x5a407f832301e1 0x33242ef408d917a 0x236046802304ea 0x1a4348845708a9) (w 0x1ac29a84ed0832 0x7ec45e81691236 0x2340408cf90046 0x1f5425f859f0fb6)))) (q (q (q (w 0x21d43eb817b010e 0x255c241801b00f6 0x16a4027407b8036 0x13e00d8483045a) (w 0x188c13482ad005d 0x2cec2a6874a811b 0x2ae2cf801a811f 0x11fc4eb81bb1561)) (q (w 0x20403540b388ae 0x51c23f88c108aa 0x2f2c07b874b04d2 0x1acc38982cf0a42) (w 0x13e42688043121e 0x180c20e40cd83f6 0x1bc1cd84250cde 0x1ac6da406f8756))) (q (q (w 0x2cc03780811236 0x5a41918419019a 0x13e425f81fb0172 0x5ec23f808e80df) (w 0x23e0bd808e8167 0x10c20f818d0851 0x14cc12481a48087 0x11541eb8dd7072a)) (q (w 0x1c40a380bf00ce 0x13aa026c007009a 0x146c3d740678832 0xc3422a806703e6) (w 0x1440a3872b009a 0x318c059808f0086 0x33cc167895f04d2 0x13443cd884f121e))))) (q (q (q (q (w 0x8c04984f9097e 0x13c055808700de 0x3242026c01b00f6 0x1bc011804d0756) (w 0x13c03d801b09da 0x2f6a026c0870156 0x1cac028851b14ba 0x1e6c427886b0086)) (q (w 0xc8c21284148087 0x19bc34a8a4916da 0x10c1d582751102 0x10e25f88bd0046) (w 0x4c00b81690701 0x10c026800d05fa 0x6c0558087097e 0x255c241804f00f6))) (q (q (w 0x24dc2a640438036 0x6d2026c17b0e8e 0x1a1c6c88287047e 0x6ac2c4804f8e06) (w 0xc4c2278aff01ee 0x10cc39a406f88ae 0x37640b8407187ae 0xdac0a3807708aa)) (q (w 0x13c18f80a9039a 0x1d8a03bc68700e2 0x224026407b8872 0x1c40bd8077009e) (w 0x30dc05c806f0b12 0x10c2cf807b0d8a 0x24e4629404d8036 0x83c1678c3b0e06)))) (q (q (q (w 0x16a42c48c4110c2 0x134011807b00e2 0x6c021859f186e 0x882026c0430e7e) (w 0x9a404b82630436 0x144458187990e06 0xeac2cf8861059e 0x1a1c2d48c411a56)) (q (w 0x30dc36285890172 0x13e02680430036 0x275c096837506d1 0x6044538b3f0cca) (w 0x221c483809b0d2a 0x9d4655888110ee 0x1e4c02780230126 0x30dc22085891a56))) (q (q (w 0x1cfc00d8043009a 0x255c02184790086 0x16a425f40438036 0xba026c4f5117a) (w 0x7cc13487af01ee 0x12fc1078b2712be 0x8c62d85a91082 0x167c42382cf009a)) (q (w 0x1ffc3e6801b02f6 0xe742a0404d8086 0x13b42bc857b14e6 0x12fc30788bd0b6e) (w 0x20ec3c585a91082 0x191449d864311e2 0x167c42382cf05d6 0x13442187cd0036)))))) (q (q (q (q (q (w 0x16a4420404f8086 0x8c62d8275114e 0xbac3208887009e 0x210c2cf8847059e) (w 0x1f3400d817b009a 0x10c63684830086 0x30a00dc01b12ae 0xa5a026c59d097e)) (q (w 0x13e52884650ab6 0x107421083d70659 0x7cc276863080df 0x1bcc12b8b3107e2) (w 0xf2203bc7d7162a 0xd8a043c4af1332 0x1f5a047c2b503d2 0x1f2c37987db1936))) (q (q (w 0x9dc045862e812f 0x248c42d40a98b7e 0x20ca055c8311ad2 0x2ce43387490da6) (w 0x1d142398b650179 0x87401140bd885e 0x3360fc80228187 0x8a050c0a10045)) (q (w 0x93c14540cf84c2 0x3fe0fd802281e3 0x8a04ec09d0045 0x93c146410184b6) (w 0x4b610d80228257 0x802097c9890045 0x93c38a4131849e 0x51e5cf80228267)))) (q (q (q (w 0x8a0adcb550045 0x2f2c011415d96ae 0x5b65fd802282d3 0x8a0b8c8ab0045) (w 0x2f0c0114173917a 0x5ee127875082eb 0x36da0bec7810045 0x363c011417f849e)) (q (w 0x63652380228317 0x44a064c24f0191 0xdc0114113849e 0x6962358022806f) (w 0x8a0a2c1450045 0x137c01141ab8546 0x6d62c880228367 0x8a0edc92b0045))) (q (q (w 0x251c01141e1972e 0x7a6503802283c7 0x8a0f7cbf90045 0x2dfc01141f59432) (w 0x7ee52c802283f3 0x8a100c59b0045 0x974011420d87ce 0x2b605680228437)) (q (w 0x8a06ec0dd0045 0x2bf4011421d85aa 0x89611480228443 0x8a114c24f05e9) (w 0x53401140e781ce 0x43e0878022829b 0x8a115c47d0045 0x2d1c011423f84ca))))) (q (q (q (q (w 0x6fe0df80228493 0x8a0b2c1650045 0x12cc011407980f2 0x17602e8022849b) (w 0x8a125c24b0045 0x2f8c011406b80d6 0x8e05c8022849f 0x2a05cc0830239)) (q (w 0x22c10a400b981e 0x9564ff8922823b 0x1c0a027c639009d 0x6c3aa425b8786) (w 0x71c1df425d8f86 0x12b41a887a8838f 0xa92130c437137e 0x1c418f426386c6))) (q (q (w 0x972038c4810ec6 0x11741c9410b8216 0x74e0e9825284cb 0xe62129c1c3099d) (w 0x28e404583af0a02 0x4fc0a64277867e 0x2fac4ab8654829b 0x1c2c4888a3a84f3)) (q (w 0x9ee3b78d190ede 0x1f8c16e8b4106f5 0x1c2a13ec7ed0eae 0x1cba13fc86704ee) (w 0x1d2a142c70b0372 0x1c5a0d8c72b0362 0x1d6c05e42878886 0xa2e0608ae0817b)))) (q (q (q (w 0xa361e180850709 0x1ca2149cb450171 0x2c9a0dcc7050372 0x1bf20ecc1df03b2) (w 0x209a0efc8330892 0xc7a14bc1831146 0xa6e03d8481132e 0x42414e89291479)) (q (w 0x1e344c98742853b 0x27bc3c642a39152 0xace1a08002854b 0x188a0ecc22d03b1) (w 0xd6c23184610566 0x14444b585df041e 0x9d43a787410e92 0x16e41e680d48567))) (q (q (w 0x20cc05982070f4e 0x3560768d028167 0x275c076c5a90ca9 0xb3c17586471192) (w 0x6c3b587610ede 0x260c06a859d04ba 0x81e25d823081ab 0x31945a0859d0fe6)) (q (w 0x35408587570fca 0x1dbc46e88548463 0x1d841d582750b3a 0x42c118801b0ed6) (w 0xe468140d581aa 0xb7436f87e28463 0x15ec16883d4856b 0xb4605a85d30306))))))) (q (q (q (q (q (q (w 0x10941c380a70a15 0x16e02d864c85ab 0x1c6402882d105a9 0x10943168ab7054a) (w 0x225c138826d00b6 0xad42cf87f30a22 0x102c2c485ef0fd6 0x1fb463282311682)) (q (w 0x1f9c3f787570fca 0x14606a825d0ef2 0x5d620e8afb02e9 0x164c4fc850f0919) (w 0xc8c5a6836107f2 0x2a7c27680db0b3e 0x16243b381bf0a3e 0x1d843b4876b0eb6))) (q (q (w 0x35425f80510036 0x6fe028801b1846 0x3fc011806702e9 0x5a42cb8c2302eb) (w 0x16243b380ff02e6 0x14fc167879904d2 0x97425f81bf0ede 0x1dac3b083ab0eb6)) (q (w 0x6fe06a80510036 0x10ac21680031921 0xc8c28984e707be 0x167c3af8b730056) (w 0x25043878c8b03e6 0x1d9c6558887120e 0x9d433b876f0b12 0x1da41d581bf041e)))) (q (q (q (w 0x14400d876b0ec2 0xae06a84bf04ba 0x117434884d50da1 0x26343f989570fc6) (w 0x1fb463280390fd6 0x6c3e187ef0fca 0x9e2028c02b01aa 0x1da44c6876f059e)) (q (w 0x1d543ab876b0ec2 0x14601580d500a2 0x31945a089570569 0x35400d87e50fda) (w 0x1dba0dfc0510056 0x1d843b48677131a 0x6fc3aa87570ed6 0xae06a802b00a2))) (q (q (w 0x1792028c4250fd1 0x4342108335062e 0x2ac45b640d58b3a 0x218416780d5084a) (w 0x8c445285890fa6 0xac08680230b3a 0x1074028842281ab 0x3fc284875d0102)) (q (w 0x120c015810d01aa 0xb6c2528caa80a3 0x80c5b9892f120e 0x3540758ac681ab) (w 0xd8407488ad0102 0x43457f883107e6 0x1b146c2820c81ab 0x3543e940eb821a))))) (q (q (q (q (w 0x27434985891882 0x3ac1f980e9115a 0x1441188aff0eba 0x356015810d0046) (w 0x3fc0b980670309 0x12fc015810d01aa 0xfca028c48300a2 0x43438980ff01d6)) (q (w 0x29424180d58046 0x352028c02b00a2 0xac0288483015a 0x318c63488d080a3) (w 0x80c1b08739036e 0x1fb4169859f0fc6 0x2b663287c30b3a 0x1c4c6318c6915bd))) (q (q (w 0x1a5411481b70c56 0x117402789d70e72 0x6dc37a40eb8f86 0x16a43f6823b1aca) (w 0x2b43f980eb0fc6 0x43402887c318ca 0x247c12840ad8056 0x109409f825716da)) (q (w 0x10841af811b110e 0xec4568cab03e6 0x4c409987d30e26 0x9d42c4810d0226) (w 0xdf42d9819e81d7 0x150c1a2816107da 0x73c48284a30942 0x2e1c0f9869319ea)))) (q (q (q (w 0x130c0c884410e26 0x220435f86950b52 0x3614456859f0102 0xac075870d021a) (w 0x61602880ad04ea 0x8a40dd8a871209 0x12fc3bf84ed030a 0x220435f859f0b52)) (q (w 0x9d46c288ad0102 0x14405680eb0e1a 0x117c3a441858056 0x4ec1d589d716e6) (w 0x20448388c9115a 0x226447686410c8e 0xd7c0f9832301b6 0x1c3408687131702))) (q (q (w 0x10943ec40db8b3a 0x67e08680e9083a 0x19bc34a8ca512e9 0x36c1d5819f1102) (w 0x186206dc275021a 0x1eb462e419f9102 0x67a0dfc93f0376 0x4ec19188ad0102)) (q (w 0xb6c5c0835f0d26 0x61406d81bf0452 0x2b413a80eb0e1a 0x120c0158051021a) (w 0x2e1c6318880815b 0x3ae0568d2a81b7 0x167c63182f910d5 0x36144568081170e)))))) (q (q (q (q (q (w 0x61605287d70fde 0x1846cd85d7017d 0xb6c456889f1136 0x1fbc1348969170e) (w 0x21140cf4203814a 0x10b41f4420d8d26 0x366c51280910d02 0x1d2c44d811b120a)) (q (w 0x2e1c16d88ad113e 0x1cac0168203041a 0x61441a835f0646 0x3ac3868acf0d66) (w 0x144086871303e6 0x1f5c3f7884f0f36 0x120c056802b014a 0xb3c584895e8123))) (q (q (w 0x22b4040859f108e 0x2b63f287cd0d6e 0x1a4c37f808b033d 0x211a075c84304ea) (w 0xb340278af710be 0x61641587430e7a 0xb6c1af832301d5 0x1c3405681850452)) (q (w 0x1f340868589107e 0x210c3f282750056 0x14624180510122 0x56c10e854b1701) (w 0x2460868039026e 0x56c456854b1269 0xac01c8051026e 0x1a2446c8ca2815b)))) (q (q (q (w 0x33a457f89d70796 0x1ce405687e3147a 0x4dc0ad88ad0122 0xe43e1802b021a) (w 0xe43f5853700a2 0xcbc49f80b08123 0x101c5e0818b043a 0x255c4c6822b021a)) (q (w 0xac0288091048a 0x2844678bc0815b 0x43405680e70a12 0x2b60158051080e) (w 0x14240b3856f18fd 0x1444c140b181fe 0x35140a6870281d7 0x14441d58ad71606))) (q (q (w 0x163469f8d0f0fa6 0x2b44c680210122 0x536075802b00a2 0x1f4c167845d17d5) (w 0x163469f8d0f1a1a 0x8404880eb029a 0x24602880ad131a 0x59c05088cf03b9)) (q (w 0x4b4607414d8a12 0x2d6c0f488cf1b56 0x260c0a6810902cf 0x24407f80e7124a) (w 0x246028802b015a 0x36ca056c9570fc5 0x58c0db8c6318d2 0x1fb44ab87e302c7))))) (q (q (q (q (w 0x6163e18c651306 0x140c04b88dd03bd 0x220433786950d7e 0x6fc16d88eb0116) (w 0x255c4c183ab131a 0x244015818504ea 0x58c3e1409780a2 0x24402884c502c7)) (q (w 0x144056802b18ca 0x232424a8716815b 0x260c3ea85df0d7a 0x6164c683ab0fb6) (w 0x26346838677178d 0x8405681851306 0x1f640288091012e 0x104a048c091015a))) (q (q (w 0x1a4c16d874b0d4a 0xd8443582cf0342 0x2cb44ab8835131a 0x14401587d70fde) (w 0x25e04880eb10c6 0x233c6d5812d06b1 0x534084810d0d66 0xac052880f012e)) (q (w 0x21146d940978122 0x1d2c16d869318c6 0x218c67983610a52 0x1fbc4ab8983106a) (w 0x22043da40ad8fae 0x1fbc3498c63108a 0x24404b80ad0042 0x255a056c02b00a2)))) (q (q (q (w 0x24a46bd40eb80a2 0x33cc1b085290e96 0x3ac41a898310c6 0x1f5c3f78051015a) (w 0x25c0158091014a 0x24429b883e8123 0x1d0c16d89f2812f 0x21043078c3d143e)) (q (w 0x20ac4c688471306 0x1f3404b89571086 0x144048802b0fca 0x2bc44a68504812f) (w 0x82c4c688470c1e 0x210425a8dab04d2 0x252c5ad88cf02d2 0x534084810d0f1a))) (q (q (w 0x1ffc3e680e701fe 0x144048802b0fca 0x253433e402b812e 0x210445f827515e2) (w 0x1444ab882b1306 0x1f94421802b0f9a 0x9d40f3402b8122 0x207405086b280a3)) (q (w 0x1792048c0a502d2 0xf5c19a8349024a 0x10dc4d988a50842 0x2b618e8702812f) (w 0xc7449b891f14c5 0xac3f58767067a 0x3ac3d0870281d7 0x3dc2c487670fd6)))))))) (q (q (q (q (q (q (q (w 0x25e0158023012e 0x122c5b5891f0d49 0xd242f289fd08ae 0x10841e583db069e) (w 0x10dc4d988a507e6 0x20c43e987eb0056 0x1d1c2f180ac824b 0x1c0a056c04f059e)) (q (w 0x216c1b080eb1486 0x15405688610b3a 0x20c4445812501ee 0x16243b387eb0fa6) (w 0xac011833d012e 0x155204bcd2b0e7e 0x12f4257831b0622 0x70c23b813f010e))) (q (q (w 0x2b60848526810f 0x366c1d7866d12e9 0x26cc48f870301d2 0x3540868a0d02e2) (w 0x16243f5873f086e 0x25e69580970056 0x1fc0c740eb92ae 0x22415a41258e9a)) (q (w 0x4b63ab86f50fda 0x1f54140808916a1 0x6163aa87cb0de6 0x1bf438286a50ddd) (w 0x1da20c5c2cf0dda 0xa045818af1133e 0xf2c09681850316 0x27f44cd827b13a6)))) (q (q (q (w 0x1fc19e8125131a 0x25c0158983086e 0x63e29b818b81d6 0x10dc092817906f5) (w 0x8cc5968835101e 0x260c0c7876b10c6 0x5e607580970056 0x62c08bc98d022d)) (q (w 0x3ac0bc885d0fa6 0x4241244179812e 0x63e6dd876c8317 0x2d9405d802d04bd) (w 0x7d40e2806100d2 0x14dc343402d919e 0x7bc0c580bb9702 0x126a0dfc1c3141a))) (q (q (w 0x7e45c041dd9bc2 0x35141138d0e83bf 0x7740ef8d0d1a7e 0x190c31988d911e2) (w 0x57c0fa82eb0c82 0x6fc4c6849b0376 0x25c4c1817901d6 0x49437941dd8056)) (q (w 0x35742c6887b0042 0x1f4c3ea87370fb6 0xb20f4c49b0fae 0x361c4fe402d8436) (w 0x7e621b807f021a 0x34fc687818f1659 0x126c003802d03f2 0x5e40df898d03d2))))) (q (q (q (q (w 0xac04b80eb1306 0x343c0b8818e805b 0x4dc081801f1a7e 0x126c0f4802d03ba) (w 0x3ac0bc81bf131a 0xb601580971306 0x340098017061d 0xb6015802d012f)) (q (w 0x1d5c5a08cef0e71 0x25b44b140eb8f86 0xe7c1eb84c90e06 0xfc21b89fd13a6) (w 0x34ac39f87670fd6 0x5e6016802b0b12 0x1f4c37983af01ad 0x35e01687d70eaa))) (q (q (w 0x255a0c7c9d313f9 0x10c43ab417982f2 0x2a437a41dd8f86 0x17fc0108627024a) (w 0x1fac0ee85890b1a 0x5e4016802b0fde 0x9d404982828153 0xb42c48d2b1116)) (q (w 0x1634092802083d3 0x5e401587d301ae 0x3f417640d78152 0x163413a8727059a) (w 0x71c0108b2d1a8a 0x35c016802b024a 0x80e0bc80a903d2 0x222c381851d10c1)))) (q (q (q (w 0x1fc4cd898d042a 0x5e405481e901ae 0xb41018b2f18c6 0x21ac16780568417) (w 0x266c105898d10ba 0x2a40f480d700fe 0xb41018c6302f2 0x5e40f480d7022e)) (q (w 0x2cbc10a40578152 0x9d403f81251336 0x1d9c3b58b390b12 0xac0bc80a900ae) (w 0x15e0158097005a 0xd7c1f9803b0e25 0x216a054c10d0226 0x1e4c48f80511306))) (q (q (w 0x2cb42c687eb0fa6 0x5ec6a780210e7e 0x15c01681c5038e 0x31a44e640d78056) (w 0x318c3f787eb0dea 0x1bcc1d7811c822f 0x70c51e411d8fa6 0x1fc0fc8b89095a)) (q (w 0x10dc08688ff0842 0x4962c4858d0042 0x260c054c0a90e7d 0x21c4188db310b6) (w 0xb4631811d0116 0x49406b8703075e 0x2e3a08ec02b00ae 0xcec0148c5f040a)))))) (q (q (q (q (q (w 0x241c49d83f11662 0x317448286410c8a 0x45c631811d123e 0x49406b87030116) (w 0x2174016802b00ae 0x25c02b802b024a 0x121411f40298056 0x12fc125816502ea)) (q (w 0x6ec2ce898d0752 0xac01c80ff038e 0x9dc3ea402d8052 0x25fc15c40578de6) (w 0x241431981f301af 0x2c2c093808b0c82 0x1d243828833059a 0x1440e88622822f))) (q (q (w 0x256208ec20f04ea 0xb343758741075e 0x45e13a8117023a 0x165c157857309cd) (w 0x379c01a80331412 0x8a40e18d9f02fe 0xac4ab810d022e 0x27f2019c02909a2)) (q (w 0x2b3c03785750772 0x2d3406180ce80df 0x190443b88f503c6 0xe40e3802d05d6) (w 0xa407f823f0102 0x1bb2061c02b0b52 0x249c191864100a6 0x5ac134841b05de)))) (q (q (q (w 0x93448480f7049e 0x20401c85a90186 0x162c0108437047e 0x14e01480ff0056) (w 0x7843bb87bd0d75 0xac0e3802d090a 0x1bb2061c0290072 0x93c13489270582)) (q (w 0x26cc07b81070186 0x147c03384ed0646 0x20402984bf02e6 0x162c0108023047e) (w 0xa401c80ff0056 0xf642c1840480a7 0x15644fe80f30992 0x19e0e3843700fe))) (q (q (w 0x33dc3af80490e61 0x142407b80810306 0x21dc03380210162 0x71c01682eb0c82) (w 0x14c4c689570072 0x1bf2016c02b0052 0x12601c809f09ae 0x250402489b90ebd)) (q (w 0xbac3208877120e 0x9ec25b8185059e 0x1fc306899b0ca6 0xe42688407086e) (w 0x14c4c689571306 0x126016802b0052 0x142401880c70145 0x14c01680490162))))) (q (q (q (q (w 0x16743f9402d8052 0x1f0c2d487e3009e 0x151a018c1c70e72 0xc43f6837b128a) (w 0x1ce42fd812111be 0x1f0c3ab8b4101d6 0x71c2c58021086e 0x1262ce81ba8063)) (q (w 0x23d443b864105d6 0x23d2029c75519f2 0x16743b740678126 0x19c3af8731009e) (w 0x12462e864110ee 0xc40e385a900a6 0x21dc5ed84dc8093 0x6ec62e87990c82))) (q (q (w 0x3dc4fe839f0b3e 0x10dc014806f0aea 0xb413a802b038e 0x1f5418a837a80a7) (w 0x19e3aa8cf90f96 0x83c43b8de90ed1 0x9d462e8af70c82 0x1d04049837a8147)) (q (w 0x28c16687310e92 0x2a7c0298067053e 0x71c0188049097e 0x8421b802d0052) (w 0x244a018c02b0b16 0x1a7432581290656 0x2cc4023804509e6 0x178435a80af0082)))) (q (q (q (w 0x1d5c37a83af12da 0x10601087c30ef2 0x1afc04f889d00ed 0x1bcc44083af0cde) (w 0x162c01080290eaa 0x12b2022cb2f18c6 0x11e21b89bf0232 0x162c0108a110ccd)) (q (w 0x25b43824049965e 0x12445385a90ed2 0x266c4b18887120e 0x11c0e48785136e) (w 0x318c5978041008a 0x8421b80550062 0xb401484d10b16 0x26c43740318056))) (q (q (w 0x258c443894103a6 0x194c13e84b704ea 0x255c306858f1306 0xa42688407086e) (w 0x106018802b005a 0x9da022c98d0375 0x17fc33786bf0c4e 0xbdc37987d51102)) (q (w 0x14e01889568093 0x2d043f181d50fd9 0x28a02ac7c30eae 0x190443b82f7053e) (w 0x840e3804518ba 0x260c02980550082 0xa426880310056 0x11ec14b4067805a))))))) (q (q (q (q (q (q (w 0x11bc59782750092 0x104010898d048e 0x260c029805504ea 0x2cbc01484d10062) (w 0x8fa016c02d00ce 0x9a446080318102 0x21ac07b8169059e 0x5f42cf87130d66)) (q (w 0x7c3eb87ef12ae 0xac01680ff0ed6 0xc41bd40418052 0x21ac2ce83a910c6) (w 0x10441a823309ae 0x1fbc015802901fe 0xc6016876b0fae 0x1bc59d83551931))) (q (q (w 0x1f5c014802b038e 0x162c01089170ed6 0xc401685a919e6 0x18a4300809e8083) (w 0x1c1c2f585bd0cde 0x15d44fe839f0082 0x16a467984bf153e 0xac014858b0042)) (q (w 0x10601680310ed6 0x26b438381c71675 0x33cc43582cf1876 0xac0208983131a) (w 0x245c3b587d70fde 0x330a020c02d0062 0x9bc0e3800106aa 0x1ebc2de8a2d04d6)))) (q (q (q (w 0x237c313864100ea 0x17fc43b8cf310c6 0x3f416289830bf6 0x10dc010872b0b16) (w 0x213c01484d10056 0x245c3b587d70fde 0xbaa000c02d0062 0x19043f781c706aa)) (q (w 0xc43eb89e710ee 0xac016876b106a 0x21aa024c0010082 0x1246318af10b3a) (w 0xdec43b88630c82 0x10441a823313ce 0x1dac01889170002 0xac01687ef0fae))) (q (q (w 0x3fc3ae89b28003 0x840008029021a 0x12b2016c02b0b16 0xc60e28a1d0aea) (w 0x1c4c1eb836f0ee5 0x6b408689b30842 0xac2c58021086e 0x43444740418002)) (q (w 0x8421b8001038a 0x2c92024c02b0b16 0x5ac00780e90f76 0x104024810d1366) (w 0x8421b8acb005a 0x401580290b16 0x57c0348daa805b 0x7d404e895701c2))))) (q (q (q (q (w 0x15d415b404182e2 0xc6018843b087a 0xe7c13a8b7d0b31 0x1c7c258849b0b06) (w 0x71c02081c5131a 0xb400080311306 0x219a024c0290056 0x74c15980510166)) (q (w 0x18cc46c88f11276 0x19043218645110e 0xc84225849b18ba 0x8415b804508ae) (w 0x12421b843b087a 0x71c02080311306 0x4015802909a2 0x35943f94041805a))) (q (q (w 0x1263e186f50fda 0x59a029c02d12ad 0x39c0a68109021a 0x16e2033c98301fe) (w 0x24ec02b827f059e 0x2264321864511e2 0x221c48385990aee 0x115c2e1896309f2)) (q (w 0x263402481c3095a 0x401680671306 0x1be020802b0052 0xcc15980b30041) (w 0x74c02b827f00a2 0x241c46c88f11276 0x190c32288870c66 0x1bc0dd8c5d0c82)))) (q (q (q (w 0x19c268898d0092 0xa401680531306 0x58a019c0010082 0x1bd43f187ed075e) (w 0x7fc06b80568093 0x18cc483893b0212 0x190432281ed110e 0x29ec44c82c905ca)) (q (w 0xe342aa811b0276 0x8a40e185c30e4a 0x14405982b280df 0x24ec0e9805704fe) (w 0x18cc48388d911e2 0x19043218645110e 0x263403781bb18ba 0x10f41f280210092))) (q (q (w 0x19c01984370876 0xb402080531306 0x401484d10056 0x83c11782fa805b) (w 0x260c03488631b56 0x1acc2c58095133a 0x352c3a588350042 0x7140e380310e5a)) (q (w 0xac00f87d70052 0x1b2019c001005a 0x1b64121806b0442 0x1acc00588cf025e) (w 0x5340488109021a 0xac00f802901fe 0x26ca005c001005a 0x162c0b58021021a)))))) (q (q (q (q (q (w 0xe7c12983548083 0x218c6798db31876 0x14c41a80411306 0x1c1c0058c63108a) (w 0x1fbc3eb801f0066 0x60158001005a 0x4744c682cf102d 0x841bf880b0b16)) (q (w 0x1f1c407851f05d2 0x418182fd0fbe 0x6015802909a2 0x4005c58b0171) (w 0x5b40978220803f 0x5c40fa80ff013a 0x260c04380488053 0xae0008719035e))) (q (q (w 0x2016c3bf0335 0x69c00040338346 0x40cc8033005a 0x6dc0de82a2805b) (w 0x11c44ad81610c0e 0xce45481991a96 0x1c7a020c1b10fdd 0xa82028c5830b2a)) (q (w 0x57a029c0e50556 0x6440ca806302f6 0x7c028805302e2 0xcc1df80310106) (w 0x1460008199005a 0xb2c248843b0991 0x74c0f3837080a7 0x9d43ca8641110e)))) (q (q (q (w 0x2c4c1849b1bbe 0x134401480530376 0xc41df804100a2 0x401680330332) (w 0xc66e087ee8053 0x6e416785110ba9 0x26340248293050a 0x6fc63184cf073e)) (q (w 0x21c0cc8031003e 0xa4000802d0066 0xd62020c01f1306 0x1260c581ef03da) (w 0x19cc4c688970f49 0x225c142405183da 0x2fdc51380810916 0x18d415e40538332))) (q (q (w 0x46c0408291114e 0x7fc0c88195055e 0x83c02980510212 0x124631802b0372) (w 0x3d4020801f1306 0x2834267839f1776 0xcc14380310106 0x40148199005a)) (q (w 0x36f40d78718803f 0x4014801f0057 0x6f404b87fe803f 0x202c16781e68053) (w 0x162c4c68983102e 0xa4268851f04ea 0x1c743be82fd0606 0x1f7c05c87c7101e))))) (q (q (q (q (w 0x13da000c01f0002 0x255c312401f92ae 0x4b433c805c8053 0xd4c03c82dd0926) (w 0x844c1890312ae 0x1f943f5858d0b12 0x1c8a016c01b0002 0x2644245803189f6)) (q (w 0x10dc00089fd0de2 0x2145018c888083 0x11cc2cf81c900e2 0x102024c4370002) (w 0x167c0248071076e 0x6cc00840498002 0x265c1bd868710b6 0x10438183c50112))) (q (q (w 0x1460008437038e 0x314c042852d1911 0x13c43082230392 0x20c444580510e8e) (w 0x162401187d30092 0x10dc00f8001005a 0xa2011c02d0002 0x8e011873f131a)) (q (w 0xa600d88530fd5 0xe841d2842b04c5 0x23c4344849f046a 0x47c22e84bb11be) (w 0xb743f185fb10ee 0x26343f9802903ba 0x1f0c000853d0b12 0x1c645a087e50fce)))) (q (q (q (w 0xa6011801b0fd6 0x132c37884750061 0x10dc00083d7078a 0xb401f818e805b) (w 0x96a016c7eb086e 0x1ec43086f11642 0x21dc42d86410b3a 0x20c444589e706f6)) (q (w 0x24c3f587d3005a 0x7c21b80010b12 0xa40118001086e 0x343a016c73f003f) (w 0x71c4c687031642 0x21dc32087d3005a 0x16343f58727058a 0x7c01080230052))) (q (q (w 0x83c2d4885a8053 0xa46a280450d9a 0x163439387d3005a 0x8e00f80210046) (w 0xb4011898d0c49 0x6843af401f803e 0x240c4ab810f00f2 0x1d5c3aa8589131a)) (q (w 0x7c00084070ece 0x26342e0816e8047 0x10dc000898312ae 0x8c3b085890053) (w 0x21a2011c01f0ece 0xe84047402d803e 0x2794109842d0856 0x13fc16783670342))))))))) (q (q (q (q (q (q (q (q (w 0x10ac14a40318a7a 0x34416783670426 0x29141078cc30d8e 0x2edc20880310ed2) (w 0x1dbc167802d0ebe 0x1d543b08589131a 0x8c38787670eae 0x14ea011c001003e)) (q (w 0x7242cc83470aee 0x1040028b4d059e 0x5bc05e876f0de2 0x10dc5d6898d077a) (w 0x1d5c3aa80010046 0x1600f8b39003e 0x3fc25f8201181d 0x7e00084f502e6))) (q (q (w 0xeb42ce859f0259 0x1f94000804d0dea 0xe7c1034023800a 0x17bc3f981cb1436) (w 0x142c286402d8002 0x23240c082370063 0x7cc12c86290c02 0xb425f82d3164e)) (q (w 0x2d0401187f30e32 0x43bc87e70fca 0x6c002801f0216 0xb600d80388047) (w 0x255c268898300a9 0x14011802d0036 0xd5c29686048037 0x60a011ca7707ca)))) (q (q (q (w 0x106c07b832303e2 0x1edc1cf8bd11366 0x7c00e843713fa 0x4002801b0046) (w 0xf14207402d8906 0x1400d802d0d2e 0x167c171401b8002 0x2cbc1cf82730b3a)) (q (w 0x2d3402681110dda 0xb63ab87550002 0x83c59381f30119 0x1dbc1678769097e) (w 0x1d840768392807f 0x228457a40418ede 0x1edc1cf8bd10836 0x74020843713fa))) (q (q (w 0xb43b78c23007e 0x1d540028001003e 0x33a00ec01b0eae 0x3fc0a3898d14ae) (w 0x9943af402d97a6 0x26f41e1876112ae 0xb3c61d86ed1746 0xb4107898d0ede)) (q (w 0x1d543ab801d184e 0x1600080050036 0x6640cd842f034d 0x1cfa002c001000a) (w 0x1400f8bed01aa 0x10842cb88b08037 0xa2c45a88b3078e 0x1d7400a8b250202))))) (q (q (q (q (w 0x87457f813907b6 0x7c203810d01aa 0x70400083dd015a 0x7c39f80050036) (w 0x2dbc6238da48037 0x17c30281111122 0x4c409d8acf032e 0x416d810d1702)) (q (w 0x41ee84830452 0x2a200ec01b000a 0x4240998197027e 0x6c114801d0e1a) (w 0x3a40c6401b800a 0x2b408680d515fe 0x76002801b0e7e 0x265c00a83c50515))) (q (q (w 0x1400080d5086e 0x7600f801d0e7e 0x4cc4b984531159 0x43408981310e26) (w 0x1400e873f0152 0xb6041873e803f 0x5fc0ca800f0f75 0x1eda01fc10d039e)) (q (w 0x8e01189b3086e 0x13401782890c09 0x42c58021021a 0xfa020c005003e) (w 0x8408680410046 0x4002870d0b16 0x6e00f801d0036 0x6c4c6401d92ae)))) (q (q (q (w 0xd8422e8208803f 0x1f2c3ea87db0de6 0x1bfc06988408047 0x3494294403f908e) (w 0x1063a788391222 0x1163e182670fc5 0x65c03c811b04a9 0x914086890302b6)) (q (w 0x1fac3f1858d0042 0x1fb401c895706a6 0x400d80051306 0x1bd41a982088093) (w 0x1f8c0228361036e 0x1f943f68049003a 0x14019801b1306 0x24a44c9888c808b))) (q (q (w 0x28406682208093 0x144c18b8103be 0x39c09b404d8036 0x6c086821d009a) (w 0x5741ac404f800a 0x8a028c0e701fe 0xcc4c1898d05b6 0x1f3400d8005003a)) (q (w 0x264c0ec40539706 0x1560028001053a 0x4002801b00a1 0x20fc183836680a3) (w 0x1443e98d0d1a1e 0x13c4c680210b1a 0x1400e80450066 0x154011404f8036)))))) (q (q (q (q (q (w 0x260c3e68053131a 0x8a400e80330036 0x22b2029c005009e 0x330c08d82910192) (w 0x1bf41b0841102a2 0xb3c0868c3b0e0a 0x20cc533870480af 0xc9c02bc057041e)) (q (w 0x114019801b1306 0xb6c00e801f00a6 0xb6c01f804f000a 0x114019801b1306) (w 0x14027801f00a6 0x30ec0248702807f 0x343c2c6820f059e 0x260c01f80211a7e))) (q (q (w 0x14c02280330036 0x140278229003e 0xcc40ff803c807f 0x5dc0c4813b11ee) (w 0x4445b780f50482 0x1fc2b580f10486 0x6c00f80d9021a 0x8a401f80550002)) (q (w 0xf600e8005009e 0xd6421f83c70221 0x2dc2b38a0b088a 0x7c01f8055007a) (w 0x144c1804f0452 0xf600e80010036 0x13201bc0370021 0xfe00d8005048a)))) (q (q (q (w 0x16343e986a50155 0x114019803f0042 0xf400f81bb127e 0x6c4c1801d006e) (w 0x14201fc001000a 0xdc01f80e7009a 0xde000801b000a 0x18401fcd1d017d)) (q (w 0x7f433c8bc1115a 0xcc011829d170e 0xf400e801f018a 0x91448184071306) (w 0xdc002810d0036 0x154c01f40238002 0x2f040a188ad00c2 0x15c14e8b870cf2))) (q (q (w 0x240c12280230082 0x1140198407021a 0x7400f8037018a 0x6c0028983007a) (w 0x6743e940238002 0x34fc6878d450b1a 0x260c01180211a1a 0x7401e801f0036)) (q (w 0x1043ed4021806e 0xdc06280210712 0x11400e803d003e 0x6c00289830066) (w 0x4943e940218002 0x1faa011c0050042 0xce0028021024a 0x19046b48465030d))))) (q (q (q (q (w 0x4946868d3f1a8a 0x260c1ee81bb05d6 0x844c680f90052 0x6c4ab80330046) (w 0x36f2014c0050002 0xcc0148199051a 0x14000802107ba 0xce1f186048053)) (q (w 0x84000801b0052 0x216c0ce87468053 0x3e401181251062 0x7c00d80291306) (w 0x1401083dd003a 0x6c01080330002 0x10c3ad40058002 0x143ff87df05e6))) (q (q (w 0x4c00b80ba8037 0x8b400d8005001a 0x1200dc0050002 0x14116801b012e) (w 0x1615880018002 0x200dc5a10001 0xb0c000401d8b56 0x860ab8000803f)) (q (w 0x2011c1550001 0x54c00040298292 0xde0a780008067 0x201ec13d0001) (w 0x504000403f8296 0x10e16380008083 0x2002c005042d 0x1d9400040458b5a)))) (q (q (q (w 0x13614c80008093 0x2027c2190001 0xb7c0004051857e 0x15647c800080a7) (w 0x202bcb590001 0x294c000405d94fa 0x19e586800080c3 0x2034c5f30001)) (q (w 0x3734000406b8bea 0x1be0d2800080db 0x2038c1450001 0x76c0004075843e) (w 0x1e6180800080ef 0x203fc94f0001 0x374000408383f6 0x2264638000810f))) (q (q (w 0x2046cd6b0001 0x129c2ed400181be 0x13c29c407980f2 0x23642af8446809f) (w 0x275c17386890daa 0x1fac1b0845d17d6 0x1624620883110c2 0x7402280710036)) (q (w 0x1f424c8394811f 0xa6c00a83bb0a5e 0x21403b82ff0d0e 0x20c443083ef0e06) (w 0x162462080790ece 0x114047801b0e7e 0x1240168c6d003a 0x21c39f8048802b))))))) (q (q (q (q (q (q (w 0x107200ac015005b 0xa340d1407d82d6 0xd3c4e940858332 0xfdc1e7408f8e22) (w 0x10dc38889d3011e 0x1c8c1a68666811f 0x23c37889fd062e 0x14c147408f886e)) (q (w 0xa9c253409180de 0x33c066808c812f 0x1cfa03bc09700ee 0x11400d8097811e) (w 0x27e00a8049013b 0x7242cc854900dd 0x21c43a283c307ee 0x1ec36486f1047a))) (q (q (w 0x11400d8049086e 0x27c0278043002a 0x6d2037c0490e7e 0x27c027806f0552) (w 0x8c010868680df 0x1cfc2c485db011e 0x12403780150036 0x724130873e8047)) (q (w 0xa4010808d044a 0x6c154806f009e 0x8c00a804d094e 0x8c026801b012e) (w 0xab402e4021802a 0x1ec11e833501d2 0xdec040864e8047 0x1e43b388310046)))) (q (q (q (w 0x1cfc2c48c41086e 0x124027801b008a 0x1bc08d8021010a 0x560168015003a) (w 0x732010c0530dc5 0x90c200833300fa 0xabc2d3807700a2 0x2ad428f81ab0106)) (q (w 0x12fc0b980450b2e 0x13c02480cf003a 0x2302011c01501fe 0x24403481c707c2) (w 0xaac02182c900a6 0x20401c802301ee 0x8fc02780cf04d2 0x1a4a011c01501fe))) (q (q (w 0x7241998a61008e 0x249c07b82af00ee 0xbbc322893b0c16 0x2ad427680230336) (w 0x12fc0d5851f02e6 0xe400d8049003a 0x13c06782690102 0x1c400a80ff047e)) (q (w 0x198c3a98c228047 0x6a2014c0810506 0x10401481a7038e 0x9a401c8049008a) (w 0x18c08d804f019e 0x5407f823f0046 0x20c02281588053 0xa40cd82831836))))) (q (q (q (q (w 0xe4011811b00c6 0x13c06782690102 0x8e00a80ff047e 0x33c01180c10c09) (w 0x8e00a80ff009e 0x5401180870111 0x13b44d340158092 0x9d444c8c910c82)) (q (w 0x7dc0f280048047 0x16408a86150c3e 0x9d420488ed0506 0xa60398258800b) (w 0xb60498275124d 0x252406580250009 0x1613a80930506 0x319c012c0450fc5))) (q (q (w 0x144402d8425014e 0x1de43f687e518ca 0x101c04984d10fe6 0x24c1d580228073) (w 0x1a8c50085308047 0xc62f82050af2 0x36c41d383a311da 0x211c44086bf0c26)) (q (w 0x8c3c5883b0c1e 0x24c268803904ea 0xeac5a888188073 0x208c40d8829008a) (w 0xe42f782750b16 0x119c2da40398126 0x23b41d880030af2 0x1b943bf86130766)))) (q (q (q (w 0x10644086950d7e 0x6c00e80390029 0x20fc28880408073 0x24c620858910c2) (w 0x5401c8d0304ea 0x1caa01cc01b003a 0x210c42783d1070e 0x20d2020c8430a16)) (q (w 0x174c022857b071e 0x1a5437280411402 0x210c435879b109e 0x543f7826f04d6) (w 0x3bc01382ba808f 0x1a244838045106a 0xb5c50081eb0082 0x224c17581830302))) (q (q (w 0x1e6c42780470c92 0x1fbc137884310d6 0x26c6554027802a 0x220434a8041008f) (w 0x21ac3cd8015004e 0x6c01c89170fde 0x92013c01d002a 0x24c0e387391982)) (q (w 0x25b2012c7ed002a 0x1a6437a86b5075e 0x6c3f98437004a 0x9c2f787ed002a) (w 0xc643a74025803a 0xe641bd839f0246 0x19bc02289111072 0x5404988671102)))))) (q (q (q (q (q (w 0x16002802c8073 0xe7c276872313f9 0x1444016c5df1b62 0xe444086bf000a) (w 0x1600a8275086e 0x11400281d70f0d 0x1ab426884bf153e 0x1600a82751102)) (q (w 0x1a8c2bc8a010b6d 0xe8c62f82050006 0x177c4768db1074e 0x208c41487830a22) (w 0x1afc37284c3000a 0x9413a858b1102 0x9c00d84d10126 0xb2001c015003a))) (q (q (w 0xc04e4005886e 0x19bc5ba4003804e 0x1e142f5899b004b 0x20d4660874b038e) (w 0x21ac2c58825008a 0x34ac43180150036 0x540138003122e 0x11432a4003803a)) (q (w 0x6c3b7851118e2 0x1d5c00e87690ec2 0x9e00a80030ed6 0x308c00284870d7d) (w 0x1da400d876f0a22 0xc3b58757003a 0x22da001c027002a 0x2cbc02182570236)))) (q (q (q (w 0xbc13482890472 0x181444882ad0552 0x6c59387c103e6 0x54001801d097e) (w 0xc4137804a800b 0x962013c6410d12 0x185c05a81f70422 0x7dc014402d81f6)) (q (w 0x277413785cd0c22 0xb401886950c92 0x2f6c06580fb04de 0x24c01388770302) (w 0xc2013c027110e 0x9c4408695008e 0x2124430883f0e4e 0x7462085890f26))) (q (q (w 0x38c01240279a06 0xf0c02287031062 0x162403d86f1073e 0x24c681873f1882) (w 0x6c0138015003a 0x160018015000a 0x9a41448b2f033d 0xab4088802f073e)) (q (w 0x13943e08323169a 0x1d5c27a80010ee2 0xc00d8015000a 0x10a001c005175a) (w 0x2c00140058552 0x96198835e8007 0x220406d82750149 0x1d4577820c804f))))) (q (q (q (q (w 0x4402e80530646 0x318c34986bf039e 0x25402f80270256 0x22b403f817f1702) (w 0x11440c4011821a 0x1444638845d004f 0x20a4412801d1046 0x162c00885ef1036)) (q (w 0x23b403f85ee8023 0x18459281f30102 0x4400780a50206 0x12fc63f40118b16) (w 0x13a42cb801d1596 0x1c0ff8b25006a 0x6c00180150022 0x2b644ba40078b16))) (q (q (w 0x22b406d866f0d2a 0x20fc1d58113021a 0x1c39f8d2b0fd6 0x1e00180150b12) (w 0x942f786b11035 0xc5178bc1002a 0x232c41f40118b16 0x16240088d2b0fd6)) (q (w 0xcc01e803f127e 0x5400d8007006e 0x12003c00b0006 0x2c9c03281cf0042) (w 0x22b41f98b81170e 0x1812002c10d0322 0xa6c3dd84f506ca 0x54002800f0226)))) (q (q (q (w 0x12fc00188ad000e 0x1600e80450036 0x12fc005c7c10e7d 0x1c00e801b0023) (w 0xd7c0084005800a 0x240848197006a 0x74022801b000a 0x2e02002c0070006)) (q (w 0xcc01b810d004a 0x1c00d87c1007e 0x7425f8003000a 0xec00f82ae800f) (w 0xdc5c0803306be 0x26001810d007e 0x20c43a3813510c1 0x12008c5891882))) (q (q (w 0x16003873f0012 0x65a003c0990325 0x414004c1c50f76 0x5aa00fc00f00ce) (w 0x1ec2544021808a 0x10dc4d980210f6e 0x6c4568b87021a 0x14263801f803e)) (q (w 0x9a010c0150006 0x1bec04583af16a2 0x162c41288231052 0x2e25f800b18c6) (w 0x844ce801b002a 0xc002801d003e 0x40c004401f802a 0x5400f800f0d36)))))))) (q (q (q (q (w 0x379a004c0050006 0x714003400f886e 0x6c00e800a800f 0x4240cb8007001e) (w 0x1400180150012 0x352c5c084c6800f 0xfc01b8005038a 0x27c2004c003000e)) (q (w 0x1b2005c5ef086e 0x1b0c00c88e505e2 0xdc02a806b00ae 0x24ec13b400f807e) (w 0x1bec4128887120e 0x162c32086451046 0x42400589b3199e 0xfc01e816b001e))) (q (q (w 0x5400180070066 0x1194008400b800a 0x1ac02b88e503b2 0xfc01b811b00aa) (w 0xac00d800b0066 0x240018007007a 0x7fc593400f803a 0x22c23285ca8023)) (q (w 0x1c0c430843706c2 0x1cfc62088310e8e 0x3c08480110b12 0x24015801b0016) (w 0x1c019803d000a 0x5400e84bf0006 0x1600680038092 0xa003c2fd0005)))) (q (q (w 0x5c00140098026 0x1f8401187de8017 0xc3ad86b30ffe 0x3600280090016) (w 0x162c00182e90fed 0x1c28f800d0092 0x162c02440018002 0xc0008b810fee)) (q (w 0x6004800b000a 0x1640385890091 0xa000c0030002 0xc0008005045a) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1.H3 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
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
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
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
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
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
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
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
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z886 := (m.upC 17 0 [16, 21] (by decide))
  have Z887 := (m.upC 17 0 [16, 25] (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35] (by decide))
  have Z1715 := (m.upC 33 0 [32, 37] (by decide))
  have Z1716 := (m.upC 33 0 [32, 41] (by decide))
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
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1753 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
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
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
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
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2178 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2184 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2186 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2190 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2308 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2321 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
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
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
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
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2602 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2603 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2614 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2915 := (m.upC 56 0 [57, 58, 40] (by decide))
  have Z2916 := (m.upC 56 0 [57, 58, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [58, 40, 24] (by decide))
  have Z2937 := (m.lowC 56 0 [57, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2944 := (m.upC 56 1 [57, 60, 40] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2957 := (m.upC 56 1 [60, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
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
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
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
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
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
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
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
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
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
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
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
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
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
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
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
  intro h39 h59 h91 h92 h95 h124 h125 h128
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u27 := (R u91 Z1341 91)
  have u28 := (R u92 Z1394 92)
  have u90 := (R u124 (R u92 (R u91 Z1424 91) 92) 124)
  have u96 := (R u124 (R u92 (R u91 Z1427 91) 92) 124)
  have u84 := (R u124 (R u92 (R u91 Z1429 91) 92) 124)
  have u76 := (R u124 (R u92 (R u91 Z1430 91) 92) 124)
  have u34 := Z1712
  have u98 := Z1713
  have u103 := (R u39 Z1958 39)
  have u123 := (R u59 Z3018 59)
  have u60 := (R u124 Z3071 124)
  have u61 := (R u125 Z3124 125)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u59 Z3233 59) 63)
  have u55 := (R u63 (R u59 Z3241 59) 63)
  have u47 := (R u63 (R u59 Z3242 59) 63)
  have u31 := (R u63 (R u59 Z3243 59) 63)
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2576238 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z4088,(R u1 Z9 1),(R u1 Z9 1)⟩,(R Z966 u84 84),(R u98 Z2161 98),Z3465⟩,⟨Z300,Z1202,Z2365,Z3739⟩,⟨(R Z536 u27 27),(R u98 (R u65 Z1694 65) 98),Z2710,Z3911⟩,⟨(R (R Z748 u31 31) u47 47),(R u98 Z1932 98),(R u124 Z2992 124),Z3992⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4118,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1059,(R (R Z2221 u111 111) u123 123),Z3525⟩,⟨Z343,(R u18 Z1297 18),(R (R Z2459 u47 47) u64 64),Z3799⟩,⟨Z621,(R u98 (R Z1745 u66 66) 98),Z2781,(R Z3930 u76 76)⟩,⟨Z781,(R u39 Z2013 39),(R u127 (R u125 Z3154 125) 127),Z4012⟩⟩,⟨⟨⟨Z146,Z4136,Z146,Z146⟩,(R u82 Z1113 82),Z2276,Z3614⟩,⟨Z403,(R u125 Z1491 125),(R u34 (R u18 Z2551 18) 34),Z3835⟩,⟨Z650,(R u34 Z1811 34),(R (R Z2881 u55 55) u64 64),Z3951⟩,⟨Z805,Z2056,(R u125 Z3211 125),Z4033⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4157,(R u65 Z225 65),(R u65 Z225 65)⟩,(R (R Z1177 u95 95) u119 119),Z2335,Z3654⟩,⟨(R u65 Z443 65),Z1546,Z2630,Z3877⟩,⟨Z671,(R u39 Z1866 39),(R u59 Z2927 59),Z3972⟩,⟨(R u18 Z886 18),Z2106,Z3392,(R Z4068 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4093,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u18 Z983 18),(R u59 Z2173 59),Z3491⟩,⟨(R u39 Z309 39),Z1224,Z2370,Z3758⟩,⟨(R u91 Z555 91),(R u34 Z1716 34),(R (R Z2726 u55 55) u61 61),Z3915⟩,⟨Z752,(R u98 Z1942 98),(R u63 (R u59 Z3029 59) 63),Z3998⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4123,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1074,Z2230,Z3542⟩,⟨Z353,(R u92 (R u91 Z1369 91) 92),Z2476,Z3806⟩,⟨Z630,(R u39 Z1765 39),Z2789,(R Z3935 u76 76)⟩,⟨Z785,(R u39 Z2018 39),(R u127 (R u125 Z3164 125) 127),(R Z4019 u96 96)⟩⟩,⟨⟨⟨Z161,Z4141,Z161,Z161⟩,(R u82 Z1120 82),(R (R Z2299 u47 47) u61 61),Z3619⟩,⟨(R u1 Z411 1),Z1500,(R u98 (R u82 Z2577 82) 98),Z3849⟩,⟨Z654,(R u98 Z1826 98),Z2904,Z3956⟩,⟨(R (R Z824 u76 76) u96 96),(R Z2060 u103 103),Z3319,Z4054⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4162,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1182,Z2343,Z3682⟩,⟨(R u65 Z450 65),(R (R (R Z1628 u28 28) u31 31) u64 64),(R (R Z2645 u119 119) u123 123),(R Z3895 u76 76)⟩,⟨Z697,Z1877,(R u125 Z2944 125),Z3976⟩,⟨(R u18 Z894 18),Z2117,Z3424,(R Z4072 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4097,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1039,(R u59 Z2186 59),Z3498⟩,⟨(R u39 Z319 39),Z1235,Z2376,Z3762⟩,⟨(R Z560 u76 76),(R u98 Z1731 98),Z2755,(R Z3920 u76 76)⟩,⟨(R (R Z773 u95 95) u111 111),(R u98 Z1949 98),(R u124 Z3111 124),Z4004⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4127,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u18 Z1083 18),Z2250,Z3561⟩,⟨Z381,Z1447,(R (R Z2486 u111 111) u128 128),Z3816⟩,⟨Z634,Z1792,Z2799,Z3940⟩,⟨Z789,Z2025,Z3177,Z4024⟩⟩,⟨⟨⟨Z194,Z4146,Z194,Z194⟩,Z1132,Z2309,Z3635⟩,⟨(R u1 Z423 1),Z1507,Z2594,Z3856⟩,⟨Z659,(R u98 Z1836 98),(R (R Z2910 u119 119) u128 128),Z3962⟩,⟨(R u18 (R u1 Z833 1) 18),Z2076,Z3327,Z4058⟩⟩,⟨⟨Z275,Z1189,Z2356,Z3697⟩,⟨Z471,(R (R Z1632 u28 28) u64 64),Z2666,Z3900⟩,⟨Z719,Z1905,(R u125 Z2957 125),Z3981⟩,⟨(R (R (R u82 (R Z916 u66 66) 82) u84 84) u90 90),(R u34 Z2137 34),Z3439,(R Z4076 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z4114,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,Z1051,Z2211,Z3517⟩,⟨Z331,(R u91 Z1274 91),Z2435,Z3773⟩,⟨(R Z591 u28 28),(R u98 Z1737 98),Z2768,(R (R Z3925 u76 76) u96 96)⟩,⟨Z777,(R (R (R u39 Z1982 39) u47 47) u55 55),(R (R u124 (R Z3118 u123 123) 124) u128 128),Z4008⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4132,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u82 Z1103 82),(R u124 Z2257 124),Z3596⟩,⟨Z399,(R (R Z1470 u31 31) u61 61),Z2525,Z3829⟩,⟨Z645,(R u34 Z1801 34),Z2804,(R Z3946 u96 96)⟩,⟨Z794,Z2052,(R (R Z3200 u61 61) u64 64),Z4028⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4152,(R u1 Z211 1),(R u1 Z211 1)⟩,(R (R Z1155 u31 31) u55 55),Z2330,Z3642⟩,⟨(R u65 Z434 65),Z1515,(R u59 Z2608 59),Z3868⟩,⟨Z666,(R u98 Z1841 98),(R u59 Z2915 59),Z3967⟩,⟨(R u82 (R u65 Z859 65) 82),Z2093,Z3339,Z4062⟩⟩,⟨⟨Z287,Z1196,Z2361,Z3729⟩,⟨Z513,(R u34 (R u1 Z1668 1) 34),(R u124 Z2681 124),Z3905⟩,⟨Z723,(R u34 Z1916 34),Z2971,(R Z3987 u96 96)⟩,⟨(R u91 Z960 91),(R u98 Z2152 98),Z3460,Z4083⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4090,(R u1 Z11 1),(R u1 Z11 1)⟩,(R u18 Z971 18),(R u98 Z2163 98),Z3467⟩,⟨(R u39 Z304 39),Z1211,Z2367,Z3741⟩,⟨(R u91 Z550 91),(R u98 (R u65 Z1695 65) 98),(R (R Z2721 u55 55) u61 61),Z3912⟩,⟨(R (R Z749 u31 31) u47 47),(R u98 Z1936 98),(R u124 Z2994 124),Z3995⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4119,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1063,(R (R Z2222 u111 111) u123 123),Z3536⟩,⟨(R Z348 u103 103),(R u18 Z1305 18),(R (R Z2460 u47 47) u64 64),Z3800⟩,⟨Z622,Z1746,Z2782,(R Z3931 u76 76)⟩,⟨Z782,(R u39 Z2014 39),(R u127 (R u125 Z3161 125) 127),Z4015⟩⟩,⟨⟨⟨Z150,Z4137,Z150,Z150⟩,(R u82 Z1114 82),Z2285,Z3615⟩,⟨Z404,(R u125 Z1492 125),(R u34 (R u18 Z2557 18) 34),Z3845⟩,⟨Z651,(R u34 Z1813 34),(R (R Z2883 u55 55) u64 64),Z3952⟩,⟨Z807,Z2057,(R Z3229 u128 128),(R Z4050 u96 96)⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4158,(R u65 Z231 65),(R u65 Z231 65)⟩,(R (R Z1179 u95 95) u119 119),Z2337,Z3663⟩,⟨(R u65 Z446 65),(R (R Z1547 u90 90) u96 96),(R (R Z2641 u119 119) u123 123),Z3878⟩,⟨Z681,(R u39 Z1867 39),(R u59 Z2928 59),Z3973⟩,⟨(R u18 Z887 18),Z2111,Z3395,(R Z4069 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4094,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1023,(R u59 Z2178 59),Z3493⟩,⟨(R u39 Z310 39),(R (R Z1229 u84 84) u96 96),Z2371,Z3759⟩,⟨Z556,(R u34 Z1720 34),(R u125 Z2744 125),Z3917⟩,⟨Z755,(R u98 Z1943 98),(R u63 (R u59 Z3030 59) 63),Z3999⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4124,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1075,Z2236,Z3543⟩,⟨Z357,(R u92 (R u91 Z1370 91) 92),(R (R Z2482 u111 111) u128 128),Z3808⟩,⟨Z631,Z1770,Z2793,(R Z3936 u76 76)⟩,⟨Z786,(R u39 Z2019 39),(R u127 (R u125 Z3165 125) 127),Z4020⟩⟩,⟨⟨⟨(R Z164 u2 2),Z4142,(R Z164 u2 2),(R Z164 u2 2)⟩,(R u82 Z1121 82),(R (R Z2300 u47 47) u61 61),Z3620⟩,⟨(R u1 Z417 1),Z1501,(R u98 (R u82 Z2583 82) 98),Z3852⟩,⟨Z656,(R u98 Z1827 98),(R (R Z2906 u119 119) u128 128),Z3957⟩,⟨(R (R Z826 u76 76) u96 96),Z2064,Z3321,Z4055⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4164,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1184,Z2344,Z3684⟩,⟨(R u65 Z452 65),(R (R (R Z1629 u28 28) u31 31) u64 64),(R (R Z2646 u119 119) u123 123),Z3896⟩,⟨Z701,Z1887,Z2946,Z3977⟩,⟨(R u18 (R Z900 u2 2) 18),(R u34 Z2125 34),Z3427,(R Z4073 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4098,(R u65 Z30 65),(R u65 Z30 65)⟩,Z1044,(R u59 Z2190 59),Z3500⟩,⟨(R u39 Z320 39),Z1254,Z2378,Z3763⟩,⟨Z574,(R u98 Z1732 98),Z2756,(R Z3921 u76 76)⟩,⟨(R (R Z774 u95 95) u111 111),(R u98 Z1950 98),(R u124 (R u92 Z3112 92) 124),Z4005⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4128,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u18 Z1087 18),(R u124 Z2252 124),Z3589⟩,⟨Z387,Z1455,(R Z2487 u128 128),Z3823⟩,⟨Z637,(R Z1794 u103 103),Z2800,Z3942⟩,⟨Z790,Z2028,Z3197,Z4025⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4147,(R u1 Z205 1),(R u1 Z205 1)⟩,(R (R Z1151 u31 31) u55 55),(R u125 Z2321 125),Z3637⟩,⟨(R u1 Z424 1),Z1509,(R u59 Z2596 59),Z3857⟩,⟨Z660,(R u98 Z1837 98),(R Z2911 u128 128),Z3963⟩,⟨(R u18 (R u1 Z836 1) 18),Z2083,Z3328,Z4059⟩⟩,⟨⟨Z276,Z1190,Z2357,Z3703⟩,⟨(R (R (R Z506 u66 66) u76 76) u90 90),Z1659,(R Z2671 u60 60),Z3902⟩,⟨Z720,(R u34 Z1906 34),Z2958,Z3982⟩,⟨Z917,(R u98 Z2145 98),Z3445,(R Z4078 u96 96)⟩⟩⟩,⟨⟨⟨⟨Z88,Z4115,Z88,Z88⟩,Z1052,(R (R Z2217 u111 111) u123 123),Z3519⟩,⟨Z332,(R u91 Z1277 91),Z2446,Z3774⟩,⟨Z618,(R u98 Z1739 98),Z2776,(R Z3926 u76 76)⟩,⟨Z778,(R (R (R u39 Z1983 39) u47 47) u55 55),(R u127 (R u125 Z3151 125) 127),Z4009⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4133,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u82 Z1107 82),(R u124 Z2261 124),Z3602⟩,⟨Z400,(R (R Z1471 u31 31) u61 61),Z2537,Z3830⟩,⟨Z646,(R u34 Z1802 34),Z2805,Z3947⟩,⟨Z795,Z2053,(R (R Z3201 u61 61) u64 64),Z4029⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4153,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1161,Z2331,Z3644⟩,⟨(R u65 Z437 65),Z1516,(R u59 Z2614 59),Z3873⟩,⟨Z667,Z1850,(R u59 Z2916 59),Z3968⟩,⟨(R u82 (R u65 Z862 65) 82),Z2094,Z3341,Z4064⟩⟩,⟨⟨Z288,Z1197,Z2362,Z3733⟩,⟨Z517,(R u34 (R u1 Z1669 1) 34),(R u124 Z2690 124),Z3907⟩,⟨Z724,(R u34 Z1917 34),Z2972,(R Z3988 u96 96)⟩,⟨(R u91 Z961 91),(R u98 Z2154 98),Z3462,Z4084⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4091,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u18 Z974 18),Z2166,Z3488⟩,⟨(R u39 Z307 39),Z1212,Z2368,Z3745⟩,⟨Z551,(R u34 Z1714 34),(R (R Z2722 u55 55) u61 61),Z3913⟩,⟨(R (R Z750 u31 31) u47 47),(R u98 Z1937 98),(R u124 Z3003 124),Z3996⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4120,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1064,Z2223,Z3538⟩,⟨(R Z349 u103 103),(R u18 Z1306 18),(R Z2461 u64 64),Z3801⟩,⟨Z625,(R u39 Z1752 39),Z2783,(R Z3933 u76 76)⟩,⟨Z783,(R u39 Z2016 39),(R u127 (R u125 Z3162 125) 127),Z4016⟩⟩,⟨⟨⟨Z158,Z4138,Z158,Z158⟩,(R u82 Z1115 82),Z2294,Z3617⟩,⟨Z405,(R u125 Z1493 125),(R u34 (R u18 Z2560 18) 34),Z3847⟩,⟨Z652,(R u34 Z1814 34),(R (R Z2884 u55 55) u64 64),Z3954⟩,⟨Z812,(R Z2058 u103 103),Z3317,Z4051⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4159,(R u65 Z232 65),(R u65 Z232 65)⟩,(R (R Z1180 u95 95) u119 119),Z2339,Z3670⟩,⟨(R u65 Z447 65),(R (R Z1548 u90 90) u96 96),(R (R Z2642 u119 119) u123 123),Z3879⟩,⟨Z694,(R u39 Z1868 39),(R Z2937 u61 61),Z3974⟩,⟨(R u18 Z890 18),Z2112,Z3397,(R Z4070 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4095,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1027,(R u59 Z2180 59),Z3495⟩,⟨(R u39 Z315 39),(R (R Z1233 u84 84) u96 96),Z2374,Z3760⟩,⟨(R u91 Z557 91),(R u34 (R Z1729 u2 2) 34),(R Z2749 u119 119),(R Z3918 u76 76)⟩,⟨Z761,(R u98 Z1944 98),(R u63 (R u59 Z3035 59) 63),Z4000⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4125,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1076,Z2241,Z3553⟩,⟨Z369,(R u92 (R u91 Z1375 91) 92),(R (R Z2484 u111 111) u128 128),Z3809⟩,⟨Z632,Z1780,Z2794,(R Z3937 u76 76)⟩,⟨Z787,(R u39 Z2020 39),(R u127 (R u125 Z3166 125) 127),Z4021⟩⟩,⟨⟨⟨(R (R (R Z191 u66 66) u76 76) u84 84),Z4144,(R (R (R Z191 u66 66) u76 76) u84 84),(R (R (R Z191 u66 66) u76 76) u84 84)⟩,Z1126,(R (R Z2302 u47 47) u61 61),Z3632⟩,⟨(R u1 Z420 1),Z1503,(R u98 (R u82 Z2586 82) 98),Z3854⟩,⟨Z657,(R u98 Z1828 98),(R (R Z2907 u119 119) u128 128),Z3958⟩,⟨(R (R Z828 u76 76) u96 96),Z2065,Z3323,Z4056⟩⟩,⟨⟨⟨Z244,Z4166,Z244,Z244⟩,Z1186,Z2345,Z3686⟩,⟨Z460,(R (R Z1630 u31 31) u64 64),Z2647,Z3897⟩,⟨Z711,(R Z1900 u103 103),Z2947,Z3978⟩,⟨(R u82 Z902 82),(R u34 Z2128 34),Z3432,(R Z4074 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4101,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1046,Z2198,Z3505⟩,⟨Z328,(R Z1259 u27 27),Z2379,Z3764⟩,⟨(R Z588 u28 28),(R u98 Z1735 98),Z2757,(R Z3922 u76 76)⟩,⟨(R (R Z775 u95 95) u111 111),Z1955,(R u124 (R u92 Z3113 92) 124),Z4006⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4129,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u18 Z1094 18),Z2254,Z3591⟩,⟨Z388,Z1464,Z2488,Z3826⟩,⟨Z638,(R Z1795 u103 103),Z2801,Z3943⟩,⟨Z791,Z2031,(R (R Z3198 u61 61) u64 64),Z4026⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4148,(R u1 Z206 1),(R u1 Z206 1)⟩,(R (R Z1153 u31 31) u55 55),(R Z2324 u111 111),Z3639⟩,⟨(R u1 Z426 1),Z1510,(R u59 Z2602 59),Z3861⟩,⟨Z663,(R u98 Z1839 98),Z2912,Z3965⟩,⟨(R u18 (R u1 Z838 1) 18),Z2088,Z3335,Z4060⟩⟩,⟨⟨Z281,Z1191,Z2358,Z3706⟩,⟨(R (R (R Z509 u66 66) u76 76) u90 90),(R u34 (R u1 Z1663 1) 34),(R u124 Z2678 124),(R Z3903 u96 96)⟩,⟨Z721,(R u34 Z1910 34),(R Z2962 u123 123),Z3985⟩,⟨Z936,(R u98 Z2148 98),Z3451,Z4081⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z4116,(R u1 Z89 1),(R u1 Z89 1)⟩,Z1053,(R (R Z2219 u111 111) u123 123),Z3521⟩,⟨Z334,(R Z1286 u90 90),(R (R Z2456 u47 47) u64 64),Z3793⟩,⟨Z619,(R u98 Z1740 98),Z2778,(R Z3927 u76 76)⟩,⟨Z779,(R (R (R u39 Z1984 39) u47 47) u55 55),(R u127 (R u125 Z3152 125) 127),Z4010⟩⟩,⟨⟨⟨Z139,Z4134,Z139,Z139⟩,(R u82 Z1108 82),(R u124 Z2266 124),Z3604⟩,⟨Z401,(R (R Z1473 u31 31) u61 61),Z2538,Z3831⟩,⟨Z647,(R u34 Z1803 34),Z2859,Z3948⟩,⟨Z796,Z2054,(R u125 Z3209 125),Z4030⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4154,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1167,Z2332,Z3647⟩,⟨(R u65 Z440 65),Z1525,Z2623,Z3874⟩,⟨Z668,Z1852,Z2922,Z3970⟩,⟨(R u82 (R u65 Z864 65) 82),Z2102,Z3351,(R Z4065 u96 96)⟩⟩,⟨⟨Z289,Z1199,Z2363,Z3735⟩,⟨Z519,(R u98 (R u65 Z1689 65) 98),(R Z2696 u84 84),Z3908⟩,⟨Z726,(R u34 Z1922 34),(R Z2989 u60 60),Z3990⟩,⟨Z962,(R u98 Z2158 98),Z3463,Z4085⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4092,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u18 Z982 18),Z2170,Z3489⟩,⟨Z308,Z1218,Z2369,Z3756⟩,⟨(R u91 Z554 91),(R u34 Z1715 34),(R (R Z2724 u55 55) u61 61),Z3914⟩,⟨Z751,(R u98 Z1938 98),(R Z3016 u90 90),Z3997⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4121,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1065,Z2228,Z3540⟩,⟨(R Z352 u103 103),(R u18 Z1308 18),Z2472,Z3803⟩,⟨Z628,(R u39 Z1753 39),Z2788,(R Z3934 u76 76)⟩,⟨Z784,(R u39 Z2017 39),(R u127 (R u125 Z3163 125) 127),Z4018⟩⟩,⟨⟨⟨Z159,Z4140,Z159,Z159⟩,(R u82 Z1119 82),(R (R Z2297 u47 47) u61 61),Z3618⟩,⟨Z406,(R Z1494 u95 95),(R u34 (R u18 Z2561 18) 34),Z3848⟩,⟨Z653,Z1824,Z2897,Z3955⟩,⟨Z818,(R Z2059 u103 103),Z3318,Z4052⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4161,(R u65 Z233 65),(R u65 Z233 65)⟩,(R (R Z1181 u95 95) u119 119),Z2341,Z3680⟩,⟨(R u65 Z449 65),Z1620,(R Z2644 u123 123),Z3881⟩,⟨Z695,Z1872,(R u125 Z2943 125),Z3975⟩,⟨(R u18 Z891 18),Z2115,Z3405,(R Z4071 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4096,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1038,(R u59 Z2184 59),Z3496⟩,⟨(R u39 Z318 39),(R (R Z1234 u84 84) u96 96),Z2375,Z3761⟩,⟨(R u91 Z558 91),(R u98 Z1730 98),Z2753,(R Z3919 u76 76)⟩,⟨(R Z772 u111 111),(R u98 Z1948 98),(R (R u59 (R Z3042 u27 27) 59) u60 60),Z4002⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4126,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u18 Z1077 18),(R Z2247 u60 60),Z3560⟩,⟨Z378,(R (R (R u91 Z1393 91) u95 95) u123 123),(R (R Z2485 u111 111) u128 128),Z3813⟩,⟨Z633,Z1781,Z2795,(R Z3939 u76 76)⟩,⟨Z788,(R u39 Z2021 39),(R u125 Z3175 125),Z4023⟩⟩,⟨⟨⟨(R (R (R Z193 u66 66) u76 76) u84 84),Z4145,(R (R (R Z193 u66 66) u76 76) u84 84),(R (R (R Z193 u66 66) u76 76) u84 84)⟩,Z1129,(R u125 Z2308 125),Z3633⟩,⟨(R u1 Z421 1),Z1504,(R u98 (R u82 Z2587 82) 98),Z3855⟩,⟨Z658,(R u98 Z1829 98),(R (R Z2909 u119 119) u128 128),Z3960⟩,⟨(R (R Z829 u76 76) u96 96),Z2070,Z3325,Z4057⟩⟩,⟨⟨(R Z270 u2 2),Z1187,Z2354,Z3688⟩,⟨Z462,(R (R (R Z1631 u28 28) u31 31) u64 64),Z2653,Z3899⟩,⟨Z718,(R Z1904 u103 103),(R u125 Z2956 125),Z3980⟩,⟨(R u82 Z912 82),(R u34 Z2131 34),Z3434,(R Z4075 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4102,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1048,Z2200,Z3506⟩,⟨Z329,(R u91 Z1273 91),Z2380,Z3767⟩,⟨(R Z590 u28 28),(R u98 Z1736 98),Z2767,(R Z3924 u76 76)⟩,⟨(R (R Z776 u95 95) u111 111),(R (R (R u39 Z1979 39) u47 47) u55 55),(R u124 (R u92 Z3117 92) 124),Z4007⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4130,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u18 Z1095 18),(R u124 Z2255 124),Z3595⟩,⟨Z395,(R (R Z1469 u31 31) u61 61),Z2512,Z3827⟩,⟨Z639,Z1799,Z2802,Z3945⟩,⟨Z793,Z2051,(R (R Z3199 u61 61) u64 64),Z4027⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4151,(R u1 Z207 1),(R u1 Z207 1)⟩,(R (R Z1154 u31 31) u55 55),Z2329,Z3641⟩,⟨Z429,Z1513,(R u59 Z2603 59),Z3866⟩,⟨Z664,(R u98 Z1840 98),(R u59 Z2914 59),(R Z3966 u96 96)⟩,⟨(R u18 (R u1 Z840 1) 18),Z2091,Z3337,Z4061⟩⟩,⟨⟨Z282,Z1192,Z2359,Z3726⟩,⟨Z512,(R u34 (R u1 Z1666 1) 34),Z2679,Z3904⟩,⟨Z722,(R u34 Z1911 34),Z2965,Z3986⟩,⟨(R Z941 u27 27),(R u98 Z2151 98),Z3452,Z4082⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4117,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1057,(R Z2220 u123 123),Z3524⟩,⟨Z340,(R u18 Z1293 18),(R (R Z2458 u47 47) u64 64),Z3794⟩,⟨Z620,(R u98 Z1742 98),Z2779,(R Z3929 u76 76)⟩,⟨Z780,Z2011,(R u127 (R u125 Z3153 125) 127),Z4011⟩⟩,⟨⟨⟨Z141,Z4135,Z141,Z141⟩,(R u82 Z1109 82),(R Z2271 u76 76),Z3613⟩,⟨Z402,(R u125 Z1480 125),Z2539,Z3832⟩,⟨Z648,(R u34 Z1810 34),(R (R Z2880 u55 55) u64 64),Z3950⟩,⟨Z797,Z2055,(R u125 Z3210 125),Z4031⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4155,(R u65 Z221 65),(R u65 Z221 65)⟩,(R Z1176 u95 95),Z2333,Z3651⟩,⟨(R u65 Z441 65),Z1534,Z2624,Z3875⟩,⟨Z669,(R u39 Z1854 39),(R u59 Z2926 59),Z3971⟩,⟨(R u82 (R u65 Z866 65) 82),Z2103,Z3380,(R Z4066 u96 96)⟩⟩,⟨⟨Z293,Z1200,Z2364,Z3738⟩,⟨Z530,(R u98 (R u65 Z1692 65) 98),Z2700,Z3909⟩,⟨(R (R Z747 u31 31) u47 47),(R u34 Z1924 34),(R Z2991 u60 60),Z3991⟩,⟨(R u91 Z963 91),(R u98 Z2160 98),Z3464,Z4086⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
