import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s978890 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 1630370142565974090) (lf 141838208024582) (lf 141838208024582)) (node (lf 106113677910169) (lf 1007735) (lf 106113677910169) (lf 106113677910169)) (node (lf 68723839311901) (lf 3408241) (lf 68723839311901) (lf 68723839311901)) (lf 53332287348761)) (node (node (lf 47830836371475) (lf 111830139851395168316571698) (lf 47830836371475) (lf 47830836371475)) (node (lf 15637749927) (lf 3514795) (lf 15637749927) (lf 15637749927)) (node (lf 1679561) (lf 3187075) (lf 1679561) (lf 1679561)) (lf 51133398212635)) (node (node (lf 102815008792731) (lf 974963) (lf 102815008792731) (lf 102815008792731)) (node (lf 11289920813158069854226) (lf 3408193) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 1843345) (lf 1277980) (lf 1843345) (lf 1843345)) (lf 68725987057741)) (node (node (lf 10738720918) (lf 1024123) (lf 10738720918) (lf 10738720918)) (node (lf 66524816023577) (lf 3359067) (lf 66524816023577) (lf 66524816023577)) (lf 16443416787) (lf 106390194929471084095537184))) (node (node (node (lf 4765048839) (lf 1024109) (lf 4765048839) (lf 4765048839)) (node (lf 123708011454623) (lf 8658067577) (lf 123708011454623) (lf 123708011454623)) (node (lf 139101174472877) (lf 3359091) (lf 139101174472877) (lf 139101174472877)) (lf 66526963769369)) (node (node (lf 118208171548823) (lf 68727597867123) (lf 118208171548823) (lf 118208171548823)) (node (lf 3959775243) (lf 3490079) (lf 3959775243) (lf 3959775243)) (node (lf 5839052807) (lf 3416479) (lf 5839052807) (lf 5839052807)) (lf 121510733439131)) (node (node (lf 120409073885339) (lf 974903) (lf 120409073885339) (lf 120409073885339)) (node (lf 133053390676114) (lf 3547567) (lf 133053390676114) (lf 133053390676114)) (node (lf 120410953392339) (lf 1572928) (lf 120410953392339) (lf 120410953392339)) (lf 139103053766869)) (node (node (lf 53328528793625) (lf 8255332443) (lf 53328528793625) (lf 53328528793625)) (node (lf 106115288604825) (lf 3408225) (lf 106115288604825) (lf 106115288604825)) (lf 1761367) (lf 15101304993))) (node (node (node (lf 5033517067) (lf 15906472108) (lf 5033517067) (lf 5033517067)) (node (lf 123708011454621) (lf 1056889) (lf 123708011454621) (lf 123708011454621)) (node (lf 1581121) (lf 3277173) (lf 1581121) (lf 1581121)) (lf 123709622493337)) (node (node (lf 118208171532423) (lf 136905641320661) (lf 118208171532423) (lf 118208171532423)) (node (lf 15906349229) (lf 3326259) (lf 15906349229) (lf 15906349229)) (node (lf 1777865) (lf 3408255) (lf 1777865) (lf 1777865)) (lf 14698561690)) (node (node (lf 120409073868939) (lf 113643749955258445950812216) (lf 120409073868939) (lf 120409073868939)) (node (lf 11437512781245968597014) (lf 3342661) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 133605092909203) (lf 1982578) (lf 133605092909203) (lf 133605092909203)) (lf 9298167940976408625308)) (node (node (lf 53330676293661) (lf 114852675792889672658419804) (lf 53330676293661) (lf 53330676293661)) (node (lf 11585104750433446215706) (lf 3514795) (lf 11585104750433446215706) (lf 11585104750433446215706)) (lf 14497276114) (lf 1612353544764801062))) (node (node (node (lf 14161436819) (lf 1990771) (lf 14161436819) (lf 14161436819)) (node (lf 1409192) (lf 3293443) (lf 1409192) (lf 1409192)) (node (lf 106115490054304) (lf 3424633) (lf 106115490054304) (lf 106115490054304)) (lf 8265118743802991411352)) (node (node (lf 50031738724379) (lf 138554908754132) (lf 50031738724379) (lf 50031738724379)) (node (lf 1466419) (lf 3440955) (lf 1466419) (lf 1466419)) (node (lf 1810637) (lf 3539327) (lf 1810637) (lf 1810637)) (lf 68725987057755)) (node (node (lf 88521357615255) (lf 136905574121656) (lf 88521357615255) (lf 88521357615255)) (node (lf 35737953558553) (lf 3162443) (lf 35737953558553) (lf 35737953558553)) (lf 1089990970819895442) (lf 6376087639)) (node (node (lf 53330676293649) (lf 139104597410012) (lf 53330676293649) (lf 53330676293649)) (node (lf 102816283967642) (lf 3391851) (lf 102816283967642) (lf 102816283967642)) (lf 1777753) (lf 860233)))) (node (node (node (node (lf 1204359) (lf 1630370142565974058) (lf 1204359) (lf 1204359)) (node (lf 123705863954585) (lf 1007711) (lf 123705863954585) (lf 123705863954585)) (node (lf 139101174472891) (lf 3457393) (lf 139101174472891) (lf 139101174472891)) (lf 66526426882073)) (node (node (lf 47832447049751) (lf 16376553682) (lf 47832447049751) (lf 47832447049751)) (node (lf 15637815465) (lf 3547567) (lf 15637815465) (lf 15637815465)) (node (lf 1745097) (lf 3219847) (lf 1745097) (lf 1745097)) (lf 104576584825608357357961290)) (node (node (lf 120407194837147) (lf 7986896983) (lf 120407194837147) (lf 120407194837147)) (node (lf 133603213631667) (lf 3440961) (lf 133603213631667) (lf 133603213631667)) (node (lf 1728595) (lf 1294366) (lf 1728595) (lf 1728595)) (lf 68725987057693)) (node (node (lf 10671571094) (lf 8389615707) (lf 10671571094) (lf 10671571094)) (node (lf 136902151184567) (lf 3490139) (lf 136902151184567) (lf 136902151184567)) (lf 14832836821) (lf 12987084341976450695200))) (node (node (node (lf 1138699) (lf 893005) (lf 1138699) (lf 1138699)) (node (lf 106113677893785) (lf 1056893) (lf 106113677893785) (lf 106113677893785)) (node (lf 139101174472861) (lf 3391859) (lf 139101174472861) (lf 139101174472861)) (lf 123709622509781)) (node (node (lf 118207768879239) (lf 13724918087124272185396) (lf 118207768879239) (lf 118207768879239)) (node (lf 4094042157) (lf 3260709) (lf 4094042157) (lf 4094042157)) (node (lf 1468220762355195910) (lf 3539325) (lf 1468220762355195910) (lf 1468220762355195910)) (lf 14765744338)) (node (node (lf 120407194820755) (lf 2039929) (lf 120407194820755) (lf 120407194820755)) (node (lf 7852171315) (lf 3178821) (lf 7852171315) (lf 7852171315)) (node (lf 133605092925651) (lf 1753174) (lf 133605092925651) (lf 133605092925651)) (lf 139103053766861)) (node (node (lf 53330676293663) (lf 1007707) (lf 53330676293663) (lf 53330676293663)) (node (lf 136902151184537) (lf 3440993) (lf 136902151184537) (lf 136902151184537)) (lf 48934106587207) (lf 123709823844512))) (node (node (node (lf 3422773267) (lf 202318730330216) (lf 3422773267) (lf 3422773267)) (node (lf 123705863905425) (lf 1056865) (lf 123705863905425) (lf 123705863905425)) (node (lf 11806492703664571351072) (lf 3309941) (lf 11806492703664571351072) (lf 11806492703664571351072)) (lf 136903762026649)) (node (node (lf 118209782210711) (lf 139104664576213) (lf 118209782210711) (lf 118209782210711)) (node (lf 1450033) (lf 3359031) (lf 1450033) (lf 1450033)) (node (lf 1908937) (lf 3441023) (lf 1908937) (lf 1908937)) (lf 1810525)) (node (node (lf 18144022454295) (lf 113643749955258445145505848) (lf 18144022454295) (lf 18144022454295)) (node (lf 101167352135830) (lf 3162439) (lf 101167352135830) (lf 101167352135830)) (node (lf 133605361344659) (lf 2031736) (lf 133605361344659) (lf 133605361344659)) (lf 6510338139)) (node (node (lf 35736342700049) (lf 114852675792889672658288700) (lf 35736342700049) (lf 35736342700049)) (node (lf 11585104749883086422042) (lf 3424615) (lf 11585104749883086422042) (lf 11585104749883086422042)) (lf 118761685926038) (lf 1612353544361918502))) (node (node (node (lf 1237015) (lf 111830139851395719213367378) (lf 1237015) (lf 1237015)) (node (lf 3691323431) (lf 3326211) (lf 3691323431) (lf 3691323431)) (node (lf 106115489988768) (lf 3449251) (lf 106115489988768) (lf 106115489988768)) (lf 1794139)) (node (node (lf 50031738740763) (lf 8121147507) (lf 50031738740763) (lf 50031738740763)) (node (lf 63225610018867) (lf 3522875) (lf 63225610018867) (lf 63225610018867)) (node (lf 1941709) (lf 1179664) (lf 1941709) (lf 1941709)) (lf 53332555816989)) (node (node (lf 87971601793174) (lf 136905573990584) (lf 87971601793174) (lf 87971601793174)) (node (lf 66524816023607) (lf 3359063) (lf 66524816023607) (lf 66524816023607)) (lf 7852466261) (lf 6376087583)) (node (node (lf 88521357631633) (lf 139104597278908) (lf 88521357631633) (lf 88521357631633)) (node (lf 1548349) (lf 3457387) (lf 1548349) (lf 1548349)) (lf 53332287348821) (lf 860201)))) (node (node (node (node (lf 9799024774) (lf 1630370141894688810) (lf 9799024774) (lf 9799024774)) (node (lf 106113677910161) (lf 974943) (lf 106113677910161) (lf 106113677910161)) (node (lf 139100906021037) (lf 3482023) (lf 139100906021037) (lf 139100906021037)) (lf 66526963769429)) (node (node (lf 118207768879251) (lf 16376553650) (lf 118207768879251) (lf 118207768879251)) (node (lf 15637881001) (lf 3383707) (lf 15637881001) (lf 15637881001)) (node (lf 1745101) (lf 3375485) (lf 1745101) (lf 1745101)) (lf 104576584825608357357961242)) (node (node (lf 120407060603027) (lf 7986896951) (lf 120407060603027) (lf 120407060603027)) (node (lf 102266796662930) (lf 3473729) (lf 102266796662930) (lf 102266796662930)) (node (lf 63228026216531) (lf 1490998) (lf 63228026216531) (lf 63228026216531)) (lf 123709890978005)) (node (node (lf 1318945) (lf 8389615675) (lf 1318945) (lf 1318945)) (node (lf 136901614297257) (lf 3318163) (lf 136901614297257) (lf 136901614297257)) (lf 16443449557) (lf 12987084341976450662432))) (node (node (node (lf 2885804043) (lf 892973) (lf 2885804043) (lf 2885804043)) (node (lf 123705863938201) (lf 8658067553) (lf 123705863938201) (lf 123705863938201)) (node (lf 139100905906333) (lf 3424627) (lf 139100905906333) (lf 139100905906333)) (lf 136903762043033)) (node (node (lf 118209782161559) (lf 13724936103172250435636) (lf 118209782161559) (lf 118209782161559)) (node (lf 12685025453) (lf 3309861) (lf 12685025453) (lf 12685025453)) (node (lf 5973286983) (lf 3359103) (lf 5973286983) (lf 5973286983)) (lf 120960977617050)) (node (node (lf 120407194820747) (lf 113643749955258445950943320) (lf 120407194820747) (lf 120407194820747)) (node (lf 7852236853) (lf 3195205) (lf 7852236853) (lf 7852236853)) (node (lf 133605361361107) (lf 1785946) (lf 133605361361107) (lf 133605361361107)) (lf 139103322218709)) (node (node (lf 53328528777241) (lf 1007675) (lf 53328528777241) (lf 53328528777241)) (node (lf 32439015923739) (lf 3473761) (lf 32439015923739) (lf 32439015923739)) (lf 103367511432038939215151126) (lf 942179))) (node (node (node (lf 14161207443) (lf 202318730330160) (lf 14161207443) (lf 14161207443)) (node (lf 123708011454617) (lf 3162371) (lf 123708011454617) (lf 123708011454617)) (node (lf 11806492703664571285536) (lf 3375481) (lf 11806492703664571285536) (lf 11806492703664571285536)) (lf 136904298930377)) (node (node (lf 1269787) (lf 139104933028053) (lf 1269787) (lf 1269787)) (node (lf 4362477585) (lf 3522871) (lf 4362477585) (lf 4362477585)) (node (lf 6107537483) (lf 3473791) (lf 6107537483) (lf 6107537483)) (lf 53332555817045)) (node (node (lf 10551960966121102983190) (lf 136905641107641) (lf 10551960966121102983190) (lf 10551960966121102983190)) (node (lf 101167352037526) (lf 3211591) (lf 101167352037526) (lf 101167352037526)) (node (lf 981902380739747986) (lf 2064508) (lf 981902380739747986) (lf 981902380739747986)) (lf 6510338135)) (node (node (lf 53328528744465) (lf 114852675792889672121417788) (lf 53328528744465) (lf 53328528744465)) (node (lf 103916399648923) (lf 3457383) (lf 103916399648923) (lf 103916399648923)) (lf 14497276054) (lf 1908841))) (node (node (node (lf 47830836387863) (lf 111830139851395719213367346) (lf 47830836387863) (lf 47830836387863)) (node (lf 3691307015) (lf 3350935) (lf 3691307015) (lf 3691307015)) (node (lf 106115221553312) (lf 3506553) (lf 106115221553312) (lf 106115221553312)) (lf 51133398278219)) (node (node (lf 87421711769747) (lf 991351) (lf 87421711769747) (lf 87421711769747)) (node (lf 63225878470707) (lf 3350935) (lf 63225878470707) (lf 63225878470707)) (node (lf 1843405) (lf 1245208) (lf 1843405) (lf 1843405)) (lf 68725718605853)) (node (node (lf 87971601793174) (lf 136904768684216) (lf 87971601793174) (lf 87971601793174)) (node (lf 66524279136281) (lf 3424599) (lf 66524279136281) (lf 66524279136281)) (lf 14564368595) (lf 6376054815)) (node (node (lf 106113677910173) (lf 139104060407996) (lf 106113677910173) (lf 106113677910173)) (node (lf 68723570860085) (lf 3285391) (lf 68723570860085) (lf 68723570860085)) (lf 53332287348809) (lf 15638003880)))) (node (node (node (node (lf 1105927) (lf 1941613) (lf 1105927) (lf 1105927)) (node (lf 123705863954577) (lf 1720445434587955294) (lf 123705863954577) (lf 123705863954577)) (node (lf 139100906021021) (lf 3506545) (lf 139100906021021) (lf 139100906021021)) (lf 66526963769417)) (node (node (lf 87421443301511) (lf 2007157) (lf 87421443301511) (lf 87421443301511)) (node (lf 1400875) (lf 3440927) (lf 1400875) (lf 1400875)) (node (lf 14228750536) (lf 3391869) (lf 14228750536) (lf 14228750536)) (lf 104576584825607806998102042)) (node (node (lf 120407060603019) (lf 974935) (lf 120407060603019) (lf 120407060603019)) (node (lf 133053122240658) (lf 3522881) (lf 133053122240658) (lf 133053122240658)) (node (lf 63228026183699) (lf 1523770) (lf 63228026183699) (lf 63228026183699)) (lf 139103322218715)) (node (node (lf 53328528793629) (lf 1007731) (lf 53328528793629) (lf 53328528793629)) (node (lf 136901614297241) (lf 3375457) (lf 136901614297241) (lf 136901614297241)) (lf 16443482325) (lf 12987084341976316444704))) (node (node (node (lf 5033385995) (lf 8389500973) (lf 5033385995) (lf 5033385995)) (node (lf 123705863938193) (lf 8658067521) (lf 123705863938193) (lf 123705863938193)) (node (lf 864795044787617948) (lf 3539315) (lf 864795044787617948) (lf 864795044787617948)) (lf 136904298930389)) (node (node (lf 118208171532435) (lf 139104933028083) (lf 118208171532435) (lf 118208171532435)) (node (lf 15906250925) (lf 3326245) (lf 15906250925) (lf 15906250925)) (node (lf 7047159881) (lf 3383707) (lf 7047159881) (lf 7047159881)) (lf 14765744282)) (node (node (lf 120409073901723) (lf 113643749955258445950943288) (lf 120409073901723) (lf 120409073901723)) (node (lf 11437512781245968695318) (lf 3293509) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 133605361377491) (lf 1835104) (lf 133605361377491) (lf 133605361377491)) (lf 139103322218701)) (node (node (lf 53328528777233) (lf 2072701) (lf 53328528777233) (lf 53328528777233)) (node (lf 11585104750433446281242) (lf 3490145) (lf 11585104750433446281242) (lf 11585104750433446281242)) (lf 119311441748119) (lf 1612353544764801094))) (node (node (node (lf 14161240211) (lf 202318730297392) (lf 14161240211) (lf 14161240211)) (node (lf 160532187676712) (lf 3187075) (lf 160532187676712) (lf 160532187676712)) (node (lf 11806492703664302850080) (lf 3408249) (lf 11806492703664302850080) (lf 11806492703664302850080)) (lf 136903761928345)) (node (node (lf 50029859676187) (lf 136355885498580) (lf 50029859676187) (lf 50029859676187)) (node (lf 106114751733905) (lf 3391803) (lf 106114751733905) (lf 106114751733905)) (node (lf 1486237360156401674) (lf 3506559) (lf 1486237360156401674) (lf 1486237360156401674)) (lf 53332555817037)) (node (node (lf 10551960966121102983182) (lf 136905574121688) (lf 10551960966121102983182) (lf 10551960966121102983182)) (node (lf 1515577) (lf 3342663) (lf 1515577) (lf 1515577)) (lf 1089988771796639890) (lf 6510338079)) (node (node (lf 53330676293657) (lf 139104664395965) (lf 53330676293657) (lf 53330676293657)) (node (lf 103366643826842) (lf 3359083) (lf 103366643826842) (lf 103366643826842)) (lf 14430126230) (lf 991337))) (node (node (node (lf 47832447000599) (lf 111830139851395719213236274) (lf 47832447000599) (lf 47832447000599)) (node (lf 1384489) (lf 3482023) (lf 1384489) (lf 1384489)) (node (lf 178126521466952) (lf 3539321) (lf 178126521466952) (lf 178126521466952)) (lf 51133398278171)) (node (node (lf 87421711769739) (lf 8121147447) (lf 87421711769739) (lf 87421711769739)) (node (lf 63225610002451) (lf 3375425) (lf 63225610002451) (lf 63225610002451)) (node (lf 1843401) (lf 136349643374616) (lf 1843401) (lf 1843401)) (lf 68725987057749)) (node (node (lf 10738720922) (lf 8389615731) (lf 10738720922) (lf 10738720922)) (node (lf 66524816023605) (lf 3490135) (lf 66524816023605) (lf 66524816023605)) (lf 14832804051) (lf 12987084341976450695256)) (node (node (lf 123705863954589) (lf 1056863) (lf 123705863954589) (lf 123705863954589)) (node (lf 68723570860061) (lf 3375473) (lf 68723570860061) (lf 68723570860061)) (lf 66526963769431) (lf 7315677259)))))
set_option maxRecDepth 65536 in
private def p978890 : Prog := (q (q (q (q (q (q (q (q (w 0xd221abc14f02e1 0xd6e19d8359816a 0x7ba1aec131024d 0xd6c10b435f847a) (w 0xd8619782be842f 0xc62163c2a3058d 0x2d408b43638636 0xc6418d82ea816b)) (q (w 0x7dc11e824c8633 0xa941968286849b 0xd9e197832c86cb 0xc521b4c28705ce) (w 0xd9e143831586ce 0xa1a1b5c14f0355 0x6c0694337866e 0x9e013806086db))) (q (q (w 0x18a10bc1f7042d 0x4c40ba436f8066 0xc9c19482e886e3 0xd2c014805c86e7) (w 0xa9419243758686 0xdde17882ee854b 0x45419383290581 0xb8619782e086f3)) (q (w 0xca415b437b85ce 0x73409f8126856f 0xa1a1bec1eb039e 0x73409343338666) (w 0x2bc08d41cf839e 0x6ba057c10904fa 0x4f409341098396 0x12c026800486ff)))) (q (q (q (w 0xafc19782b28703 0xb72068c0d10567 0xcbc16d42dd8636 0xe1618283348707) (w 0xc9a0e5c1cb024d 0xa8415443878652 0xaa61b082da8543 0xaba16dc2cb023d)) (q (w 0x18a14ec097053a 0xdcc0f342af809e 0x974051809886e7 0x7741a540a3815a) (w 0xd8419640ad8686 0xd521b0c287022a 0xc0a1c4c3410202 0x5fc1a9438b853e))) (q (q (w 0xcbc17b438d8696 0xc3618d830c85ef 0x4e40e842b98572 0xa96152830883a3) (w 0x2f407f821d04e6 0x12184c28304fe 0xc5a1c7c031005e 0xca41854317870e)) (q (w 0xa5c14a80008617 0xa5e0d981ae852b 0xcfe06c80db067d 0x36e1a280db0691) (w 0x94a151c2a30575 0x94a0f3c1e70632 0xa7c16242bb83ee 0x18214fc1170606))))) (q (q (q (q (w 0x7240e54303871e 0xd3c0eb83428393 0x75e18282fa8397 0xbe211bc23704f1) (w 0x7dc0f342f98652 0xb2c19082d883cf 0x2d209bc11f026e 0x9fc15d40b584fe)) (q (w 0x82413a42bb850a 0xb660a781b08597 0x49a179c31b05e5 0x8e412b4195832a) (w 0x7d411382568473 0x96c05281fc85f7 0x4fc1bf430584ae 0xc6e0e281aa8633))) (q (q (w 0x49c0b2821104f1 0x7660ec834c86ff 0x6aa1c8c0fb04f9 0x7641a5439382ba) (w 0x8240de827483b3 0xc1a1cac28304fe 0x71c13d430785e2 0x95c052825a838f)) (q (w 0x33c1598116814b 0xe5e13d83548567 0x7760ee801d00a9 0xc56143831504a1) (w 0x7821ccc23b0452 0x404089436986d2 0x3b4110428f851e 0x82410040ed840a)))) (q (q (q (w 0x22c08c439b84c2 0x6560c781948117 0xdee0d2837b03c1 0x84a177c30705dd) (w 0x10c02f41f983f2 0xd0c01f8340860f 0xcf21cec06900da 0xcc4143439f80d2)) (q (w 0xd5408383408743 0xe5c083c1b90376 0x6e41b443978372 0xe5e0d983968747) (w 0xc9e19383290661 0xbd2168c2d1023d 0x7dc1af8287070a 0xca613183a285eb))) (q (q (w 0xb7a198c18f0609 0xc9c13a42df85e2 0xa8c19c4327850e 0xad616482b48547) (w 0xb2610982ef03bd 0xc12177c3670499 0xce6093819502c2 0x9e216ec2dd02d9)) (q (w 0xe7c1a1435f845e 0x141c7802506cf 0x22c051811c804b 0xcf41a0834901d6) (w 0x194034806700d6 0xb9c0ef81e302f2 0x98c143832d065e 0x2840fe40678372)))))) (q (q (q (q (q (w 0xb3c08f408b81aa 0xd0401f83028143 0x1ac03883750686 0xb8a051c16900ca) (w 0x1440d840d585e2 0x7f6151828680a3 0xbba131c23d05e9 0xbfc10b42a3847a)) (q (w 0xcb419e832f012a 0x8f415182870306 0xb8e0d581d8859f 0xd520fec1fd01dd) (w 0x73c13c42ef84f2 0xbc60a08216839f 0x932088c11106b5 0x914184424d8522))) (q (q (w 0xbd60e98328848b 0xdea164c2930591 0xa4c0f3430383a6 0xa6400041e7847a) (w 0x614d80008533 0x25a14dc2ab012d 0xb3408f4097855a 0xa1e19a8286823f)) (q (w 0x47a155c32105a5 0xbf414d411f8646 0xa6617282988537 0xac2050c2e50141) (w 0xaf400042ad857a 0x85e14882168003 0xb3a146c28d05e9 0x764144c2890282)))) (q (q (q (w 0x5c41a6826b0696 0x59c0f5835506a6 0x89c0b282330462 0x73c1aa42318446) (w 0x7dc10982070412 0xa1c1c5833906a6 0xd2c123816104d6 0xd4a0e7c1270296)) (q (w 0x7640e782910672 0xd3409382310296 0x6f404883408297 0x52c0a6831a839f) (w 0xa3a0a5c13d024e 0xad4067414d81c2 0x7660b8834a819f 0xa1a118c0af06fd))) (q (q (w 0xd620ebc39b03ae 0xc9410a8271039e 0x2c410841cf85fe 0x852158c27b0467) (w 0x55215ac14106b6 0x37418a40198032 0xdc0ee4155847e 0x254048833d0682)) (q (w 0x82419341dd80ca 0xa9c0c182dc857b 0x4460888360854f 0x82410d82a504e1) (w 0x514114823b03da 0xa8402a42a584d2 0xa940ec42cd866e 0xd540af81630366))))) (q (q (q (q (w 0x49c0e2834d039a 0x57e1a9814b06a2 0xc120e2c05f0685 0x57c093816702c6) (w 0x7361b282be82bf 0x740b682a9022d 0xcf41a1818301c2 0x23403f835b0692)) (q (w 0x236032808f0122 0x6f4080837904e5 0xd0a047c2690452 0x53419e41d980aa) (w 0xd6c1958093058e 0x6f4080808f04e6 0x194114834904d2 0x24e0af81ea811f))) (q (q (w 0x53604481dd0685 0x444103839106a9 0x5341a482b5011e 0x51404683410282) (w 0xd9417f806502be 0x9a411d83370542 0x5d2088c14b06a2 0xd0c01b80550036)) (q (w 0x19404880890682 0x4441a58141042e 0xcdc150836505fe 0x9a41a9823b0126) (w 0xad201bc14b06a2 0xa9a02ac36505fe 0x8ec0a281dd003a 0x25419e80890686)))) (q (q (q (w 0x5b405c836c803b 0xb7c06b8345043e 0xcdc1cc81550616 0x246114823b0742) (w 0x5e4048823106a9 0xd6c03981168123 0xc7c16381410676 0x38411d822904a2)) (q (w 0x8ec02a40738692 0xd5413c820704d2 0x9a40af809100e6 0x64419e816502f2) (w 0x49c0c5834b028a 0xdc1a9814b06a2 0x3ec0e6811280ab 0xd241aa80e104f6))) (q (q (w 0x194134801d011e 0x8ec0a2808d0682 0x5941a5833d00aa 0x49c01b818b0322) (w 0x52c1a8835302be 0xde0a481aa803b 0x15612f82290511 0xd540e3823304f1)) (q (w 0x1560d5816100aa 0xde0af8037024d 0x7ac01b80550695 0x52c1a8815f024e) (w 0xe4c00e834d06a6 0x57c093801d069a 0xd6c070829e803b 0x21c19e834905e2))))))) (q (q (q (q (q (q (w 0x7ac03280830112 0xde1a681db0686 0x81c17740558356 0xe2c12882b50452) (w 0x2d416182c506c6 0xd2419d80e10306 0x20c0448087067a 0x5840a4834b015a)) (q (w 0x8ec0f5806500aa 0xb8a01bc351006e 0x7401b818b02ba 0xd4c0af81270296) (w 0x740c78092803b 0xce40d54037824e 0x89c1b281ce80ab 0xd4413483310482))) (q (q (w 0xd3410481410676 0x49c00e814b006e 0x8d41588278806f 0xdc041c35500e7) (w 0x154093801d02be 0xe5201bc01d02be 0x194041810106f2 0xd6c1a4807f0682)) (q (w 0xd340ed83430112 0x1540c7814103d6 0x49c0af801d006e 0x6cc083827c803b) (w 0x1560148172806f 0x9c203fc0ed034d 0x28c19e40838412 0x2260a18170810f)))) (q (q (q (w 0x5d40b8801502b1 0xd40a181a4802b 0x1561a1837500aa 0x262043c077010d) (w 0x21c1a4408d81d2 0x23e0168174810f 0x474048c0b70131 0x1bc1a4833b015e)) (q (w 0xcf2037c06500e2 0x1b40378349011a 0xac1b3406f80e2 0x20a012c0250062) (w 0x5c0ab402b8452 0x41404c4017835e 0x23602183408107 0x17a049c0650389))) (q (q (w 0x2f41a3409580f6 0x2b6075811c8147 0xd7205bc1670471 0x6aa070c1630272) (w 0x3ac12e4017802e 0x11602281ac81db 0xe2c13882fb0425 0x406174838705da)) (q (w 0x7609181250039 0x2082c10d0131 0xd1c03f80a9028e 0x6dc0da803705a2) (w 0x9a41008207040a 0x6c01981d8806f 0x1fe10482c88067 0x6ec13d81050681))))) (q (q (q (q (w 0x1dc0f240a98366 0x38c19e83490302 0x12402f40e381ce 0x1c403583410686) (w 0x6411240e780ca 0x2541a040198446 0xd401d80390686 0x10602083408073)) (q (w 0x14c01a805d0685 0x3540b681a50036 0xcdc029c06505be 0xd2c1218145051a) (w 0xd0c046809280bb 0xda2036c06900da 0x63419e806d0482 0x94030408d82f2))) (q (q (w 0x1a41a18093073a 0x904146806980ca 0x1740bc818d067a 0x4da02ec25f02f2) (w 0xb9c0ef40118022 0xd2c121809386ca 0x5e402e834d011a 0xd3c1aa835104be)) (q (w 0x236120835080bb 0xcf4046806906d1 0x9a40bc834f031a 0x14c1b4410786a2) (w 0x90c029c145066e 0xd3c13481070696 0xd92083c17906a2 0x1b40f082e704ce)))) (q (q (q (w 0x4460bc818d067a 0x65c0c981c9002d 0x3841c981988227 0x23408881130262) (w 0xd441a78107069a 0x9a4029405d80ba 0x48c11a830480a7 0x41e04e834481c3)) (q (w 0x21a00ac0e10029 0x19c02a408781da 0xcdc06a816906aa 0x78c034833d00ca) (w 0xd44134836505ce 0x19e1a7805d011a 0x19a043c1f5010d 0x5602e819b002a))) (q (q (w 0xa540fa812903dd 0x884113801304ae 0x8b2009c1ed0436 0x19e10d82210196) (w 0x3c09a801305b5 0xbcc18681a3034a 0xccc0be817b01aa 0x5141348053066e)) (q (w 0x1ac0e2400f86a2 0x89c12d80eb0692 0xd0a009c0650436 0x1ac03883470082) (w 0x3ac1a28349017a 0x4c113825b01c6 0xd2a009c21b0442 0x1740468015001e)))))) (q (q (q (q (q (w 0x1cc093400f869e 0x2c05f8000802b 0x9416b8221068a 0x5d40958143005a) (w 0x7c4096800902e2 0x21c012c34b03de 0x78c0ef806d067a 0xb9c179830d0696)) (q (w 0x99c0f683650666 0xb61a8834d0482 0x8741a280e70145 0x3b411380e30692) (w 0x7bc0fa825704ba 0x1b419e801302d6 0xbcc18681e303be 0x7b41b2833305ce))) (q (q (w 0xd34120802d04ce 0x1741a8834f001e 0xcf40fb8024801f 0x77c0f181790312) (w 0xd9417381ed02d2 0x8ec199830d05e6 0x4e1a8826706a6 0xb9c009838d03bd)) (q (w 0x99c1a9823b06ca 0x3e007834f06a2 0x35c06d81030231 0xec1b783428027) (w 0xd1c1818035004b 0x50c0a780c3069a 0x9241118225068a 0xba41c38271044e)))) (q (q (q (w 0xd2a016c2610412 0xb9c1b2802d048e 0x152016c35504c2 0xcf40d2818d0076) (w 0x30c034834d068e 0xd2c1a28143029e 0x91c1248223044a 0x9c4113802d00ca)) (q (w 0xba41708365070e 0x824130835305ce 0x634047402d86aa 0x77a01dc069067a) (w 0xb6007834f005a 0xd140618025068d 0xd940d28249006a 0x50c0a7834d04d6))) (q (q (w 0xb9c1708223044a 0x3c1a9802d045e 0xd0a012c34f03be 0x30c1a28023055e) (w 0x5b41a683470036 0xd940a1826b04da 0xe0c1238223044a 0xd2c0ef822f05ce)) (q (w 0xd3c1a9802d004a 0x7dc03f4025801e 0xb6012834f06aa 0x10611e826b0125) (w 0x93418e837703bd 0xd340a78223044e 0x2041a140418082 0x4c00f8023067a))))) (q (q (q (q (w 0x30c0b6834501b6 0x89c11182250286 0x9b41268253068e 0xbac1c1836506c6) (w 0x4e0fb823d05ce 0xb4020834b03be 0x7e007834f004a 0xd4c0bc82090201)) (q (w 0x9600f83550502 0xb9c012826106c9 0xec0f1402586aa 0x92412383450696) (w 0x2ac14d402d86a6 0x84c10a831103f6 0x9c40ad80cd0456 0xd9415e82ff064a))) (q (q (w 0x9401682610412 0x3c10c834f06aa 0x4cc1824025803e 0xd4c012822f04ae) (w 0x9600f8179001e 0xb611f808f0689 0x98c0f880090255 0x5c40a181a303fe)) (q (w 0x84c105811f05aa 0x3541b282ff03ee 0xb419982f3066e 0xcf40c3818502fe) (w 0x5e4125838d0312 0xe341ab834d04d6 0x7c0bc80250496 0x42007c00f069e)))) (q (q (q (w 0xbe41c5820303f2 0x7b41d0828703ae 0x6fc104825f0482 0xd3c00781b90382) (w 0xdaa008c35506a2 0xd34008801f8366 0xd3c00783550372 0xb60a98044804b)) (q (w 0x1061b282e703c9 0xd2c123835504c2 0x302022c34f004a 0x3407980f101fa) (w 0x8c01080570002 0xe8416682a1056e 0x1c13282ad066e 0x10c1a380050686))) (q (q (w 0x6bc01a8049008e 0x1140be82d1048e 0x864012834b005a 0x7041a683410022) (w 0xd540dc81c3037e 0x600781b3069e 0xd441a782690081 0x41a003c34d011a)) (q (w 0x67c0b980370066 0x89c10d8143033a 0xd4c0fa812f04ae 0xd3c13181ef03e6) (w 0x7b40bc8001001e 0xbe419b80d50542 0xccc17983a10616 0x224033400d84d2)))))))) (q (q (q (q (q (q (w 0x4ac00481f103ee 0xb6c05082ab0626 0x4137800d025a 0xd3c00781b5036e) (w 0xc2c0f681790696 0x9a419982f30742 0xd341a8808d000e 0x69c01c835a8013)) (q (w 0xcdc15f80d5022a 0x19a006c34906ca 0xc4c0f683a10616 0x1c0bf817d0142) (w 0x9a40048243028a 0xd3c1a681b7036a 0xd44000826f001e 0xd3c1338040800f))) (q (q (w 0x5a004c3510482 0x460bc838d01c2 0x9ec13c813b0465 0x5c40a1821b044e) (w 0x7b41d0830b0022 0x904004817904ce 0x6cc1a78351000e 0xd4a003c001001e)) (q (w 0x26113822f0546 0xd2412780df0539 0x4140858227013e 0x81c106827d04f2) (w 0xd941b182ff0426 0x6cc0fb826b0666 0xb440dd83410002 0xd3c0db81b5030e)))) (q (q (q (w 0x22c12c4011801e 0x5e05280e502de 0x3415b81a101dd 0x5c1a9823d0742) (w 0x2e406282110242 0x4341a3814302a2 0x88c11280fb0216 0x9e413d80a9072e)) (q (w 0xd0400080070366 0x9ac1a7800f0376 0xd4c11e8010801b 0x1c000822f0012) (w 0x6409282108013 0x9e413d800d021a 0x1c0d9826b0012 0xd340dd83410002))) (q (q (w 0x3a004c34f001e 0x360048007003e 0x3ac04180b1021d 0x96c19e827b020a) (w 0x604117835f014a 0x461a58179071a 0x3d41a3826d03f9 0x2e41088109006a)) (q (w 0x9ec11280fb0162 0x4c0f2401784f2 0x4400b822f06a6 0x24006834b048e) (w 0x6cc1a78001000e 0xec1a94001801e 0x92411e834b068a 0x2b41a94007848e))))) (q (q (q (q (w 0x84c10a81f70166 0xd24003836505fe 0xc1c1a1820900d6 0xd04036833d04c2) (w 0xd540dc81c3069a 0xd3c007800100ca 0x1bc0578348800f 0x46a004c06500e2)) (q (w 0x3608580af0122 0xf401f80270009 0x1ac19e8343012a 0x194006834900ee) (w 0x462006c0090682 0x42c057809901d2 0x1d403c833d0692 0x241a0800d0676))) (q (q (w 0x6cc0008065000e 0xc62000c34f001e 0xa4c000c001003a 0x41458354800f) (w 0xd3c09e81948013 0xa441a9400d800e 0xd4a006c001001a 0x4fc0f48291002a)) (q (w 0x24006837d027a 0x60008007069e 0xd1c18780bd019d 0x50c06380f70436) (w 0x5c400d802f00b2 0x1e1a2835106e2 0xdcc004c2610595 0x3e05b8256801b)))) (q (q (q (w 0x45a008c0d90565 0x9fc008401381a2 0x6240f34011850a 0x4e06c8012802b) (w 0x5e0bb815d02e9 0x661a681d3069d 0x72a00fc0c701f1 0x7541a5402180c2)) (q (w 0x13402f4023869e 0x840118031000a 0xd2a010c0190396 0x84025805b005e) (w 0xd3c0ea80190396 0x960e9834c8043 0x9e1a781cb0702 0x2f410d82b901dd))) (q (q (w 0xd141a8834703da 0x89c12a80c901a6 0x9f413c823701f6 0xa0c14281270276) (w 0x3fc0e1800c805b 0xb41a08355068e 0xc01a806504fe 0x5d40bc8143002e)) (q (w 0x6a40a78043009e 0x9c0bb802506e2 0xd3c01081cb00b2 0x5606e80148007) (w 0x29c07f801f068d 0xbdc1c3820304ea 0x95a00bc2ff0602 0x914006822702f2)))))) (q (q (q (q (w 0x3a006c27f01fe 0xd1c02881af02de 0x5c10981f5001a 0x82416c835103da) (w 0x194141827f000a 0x72c018802f0042 0x25c1078214801b 0x26c16282990716)) (q (w 0xd4405d80bf013a 0x4406c8013016a 0x2c1a4835905b2 0x9fc1a0800500fa) (w 0x840068065050a 0x72c018802f0036 0xb041c38008800b 0xd041c480d9051e))) (q (q (w 0xcec042807b0692 0x84032827f000a 0x72c014833d0396 0x18c1a7836f052e) (w 0x1600c81cb0006 0x260d8814903a1 0x2e1aa800506a5 0x8403e8009035d)) (q (w 0x2600c81cb0006 0x62401583170575 0x6bc0d9833d06a2 0x241a4833f05b2) (w 0x641aa80050016 0xa0c13f80630052 0xd141a780030396 0x160e5800306de)))) (q (q (w 0x72c001836f0689 0x9dc06b80068013 0xd4c12b825d044e 0x7240f68133002a) (w 0xa0c142833d06a2 0x72c010802900ca 0x6c40b7834f0366 0xc1b782d9035e)) (w 0x640e58009000a 0x8c00181cb00c6 0xc6413f801c8007 0x10006)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok978890 : (runProg 5 (evenMask 217) (s978890,get4 s978890 0) p978890).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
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
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  intro h23 h31 h71 h90 h95 h99 h101 h103 h119 h123 h125 h128
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u71 := negOk (f:=f) (i:=71) (fun eq => h71 ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u101 := negOk (f:=f) (i:=101) (fun eq => h101 ((cell (p:=z) (x:=36) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u39 := (R u103 Z1958 103)
  have u55 := (R u119 Z2806 119)
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R u127 (R u119 Z3260 119) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u104 := (R (R u103 (R (R (R Z2006 u71 71) u99 99) u101 101) 103) u111 111)
  have u40 := (R u104 Z2011 104)
  have u120 := (R u127 (R u119 (R u103 Z2840 103) 119) 127)
  have u117 := (R u127 (R u119 (R u103 Z2846 103) 119) 127)
  have u115 := (R u127 (R u119 (R u103 Z2849 103) 119) 127)
  have u87 := (R u127 (R u119 (R u103 Z2852 103) 119) 127)
  have u17 := (R (R Z3981 u23 23) u87 87)
  have u81 := (R (R Z3982 u23 23) u87 87)
  have u33 := (R (R Z4020 u23 23) u87 87)
  have u97 := (R (R Z4021 u23 23) u87 87)
  have u50 := (R (R Z4026 u23 23) u87 87)
  have u114 := (R (R Z4027 u23 23) u87 87)
  have u51 := (R (R (R Z4028 u23 23) u87 87) u115 115)
  have u53 := (R (R (R Z4029 u23 23) u87 87) u117 117)
  have u56 := (R (R (R Z4030 u23 23) u87 87) u120 120)
  have u113 := (R (R (R (R (R Z2537 u81 81) u97 97) u114 114) u115 115) u117 117)
  have good : Claims4 f s978890 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R u53 Z2721 53) u55 55),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,⟨Z809,(R u63 Z3237 63),Z809,Z809⟩,⟨Z1516,Z3827,Z1516,Z1516⟩,Z2230⟩,⟨⟨Z525,Z2938,Z525,Z525⟩,⟨(R u82 Z1000 82),Z3337,(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨(R u98 Z1735 98),Z3866,(R u98 Z1735 98),(R u98 Z1735 98)⟩,Z2285⟩,⟨⟨Z647,(R u63 (R u51 Z3029 51) 63),Z647,Z647⟩,⟨(R Z1259 u17 17),Z3615,(R Z1259 u17 17),(R Z1259 u17 17)⟩,⟨(R u104 (R u103 Z2046 103) 104),(R (R Z3943 u23 23) u87 87),(R u104 (R u103 Z2046 103) 104),(R u104 (R u103 Z2046 103) 104)⟩,Z2343⟩,⟨⟨(R (R (R Z775 u71 71) u95 95) u111 111),(R u63 (R u53 Z3126 53) 63),(R (R (R Z775 u71 71) u95 95) u111 111),(R (R (R Z775 u71 71) u95 95) u111 111)⟩,⟨Z1413,Z3733,Z1413,Z1413⟩,(R u98 Z2151 98),Z2458⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u56 (R u53 Z2755 53) 56),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z813,(R u63 Z3265 63),Z813,Z813⟩,⟨Z1541,Z3833,Z1541,Z1541⟩,Z2242⟩,⟨⟨Z545,Z2966,Z545,Z545⟩,⟨(R u53 Z1043 53),Z3465,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u51 Z1766 51),Z3875,(R u51 Z1766 51),(R u51 Z1766 51)⟩,Z2309⟩,⟨⟨Z654,(R u63 (R u51 Z3036 51) 63),Z654,Z654⟩,⟨(R (R Z1286 u81 81) u90 90),Z3620,(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,⟨Z2091,(R (R Z4019 u23 23) u87 87),Z2091,Z2091⟩,Z2361⟩,⟨⟨Z784,(R u63 Z3136 63),Z784,Z784⟩,⟨Z1437,Z3759,Z1437,Z1437⟩,Z2170,(R u104 Z2476 104)⟩⟩,⟨⟨⟨(R u1 Z213 1),(R (R (R Z2802 u114 114) u117 117) u120 120),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z819,(R u63 (R u56 Z3269 56) 63),Z819,Z819⟩,⟨Z1606,Z3847,Z1606,Z1606⟩,Z2262⟩,⟨⟨Z556,Z2994,Z556,Z556⟩,⟨(R u82 Z1120 82),Z3561,(R u82 Z1120 82),(R u82 Z1120 82)⟩,⟨(R u104 (R u98 Z1836 98) 104),Z3882,(R u104 (R u98 Z1836 98) 104),(R u104 (R u98 Z1836 98) 104)⟩,(R (R (R Z2328 u101 101) u111 111) u125 125)⟩,⟨⟨Z664,Z3094,Z664,Z664⟩,⟨(R Z1366 u31 31),Z3641,(R Z1366 u31 31),(R Z1366 u31 31)⟩,⟨Z2106,(R (R Z4031 u23 23) u87 87),Z2106,Z2106⟩,Z2381⟩,⟨⟨Z793,Z3198,Z793,Z793⟩,⟨(R Z1471 u31 31),Z3763,(R Z1471 u31 31),(R Z1471 u31 31)⟩,(R (R (R Z2217 u99 99) u111 111) u123 123),(R (R u51 Z2616 51) u55 55)⟩⟩,⟨⟨⟨(R u65 Z452 65),Z2912,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R (R (R u82 (R (R Z916 u66 66) u81 81) 82) u90 90) u114 114),Z3325,(R (R (R u82 (R (R Z916 u66 66) u81 81) 82) u90 90) u114 114),(R (R (R u82 (R (R Z916 u66 66) u81 81) 82) u90 90) u114 114)⟩,⟨(R (R Z1655 u95 95) u128 128),Z3860,(R (R Z1655 u95 95) u128 128),(R (R Z1655 u95 95) u128 128)⟩,Z2271⟩,⟨⟨Z628,(R (R Z3016 u90 90) u114 114),Z628,Z628⟩,⟨Z1235,Z3593,Z1235,Z1235⟩,⟨(R u104 (R u98 Z1942 98) 104),Z3886,(R u104 (R u98 Z1942 98) 104),(R u104 (R u98 Z1942 98) 104)⟩,Z2332⟩,⟨⟨Z751,(R (R Z3119 u123 123) u128 128),Z751,Z751⟩,⟨Z1400,Z3661,Z1400,Z1400⟩,(R Z2115 u97 97),(R u63 Z2394 63)⟩,⟨⟨Z797,(R (R Z3224 u125 125) u128 128),Z797,Z797⟩,⟨(R (R Z1499 u95 95) u125 125),Z3803,(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩,Z2223,(R u56 (R u51 Z2653 51) 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R u53 Z2722 53) u55 55),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z810,(R u63 Z3239 63),Z810,Z810⟩,⟨Z1530,Z3829,Z1530,Z1530⟩,Z2233⟩,⟨⟨Z531,(R (R (R Z2959 u113 113) u123 123) u125 125),Z531,Z531⟩,⟨(R u82 Z1009 82),Z3339,(R u82 Z1009 82),(R u82 Z1009 82)⟩,⟨(R u98 Z1736 98),Z3868,(R u98 Z1736 98),(R u98 Z1736 98)⟩,Z2297⟩,⟨⟨Z648,(R u63 Z3030 63),Z648,Z648⟩,⟨Z1274,Z3616,Z1274,Z1274⟩,⟨Z2064,(R (R Z3963 u23 23) u87 87),Z2064,Z2064⟩,Z2345⟩,⟨⟨(R (R (R Z776 u71 71) u95 95) u111 111),(R u63 Z3127 63),(R (R (R Z776 u71 71) u95 95) u111 111),(R (R (R Z776 u71 71) u95 95) u111 111)⟩,⟨Z1427,Z3739,Z1427,Z1427⟩,(R u98 Z2154 98),(R Z2459 u40 40)⟩⟩,⟨⟨⟨Z194,(R u56 (R u53 Z2756 53) 56),Z194,Z194⟩,⟨Z815,(R u63 (R u56 Z3266 56) 63),Z815,Z815⟩,⟨Z1542,Z3835,Z1542,Z1542⟩,Z2250⟩,⟨⟨Z547,(R Z2989 u50 50),Z547,Z547⟩,⟨(R u18 Z1087 18),Z3493,(R u18 Z1087 18),(R u18 Z1087 18)⟩,⟨(R (R Z1768 u33 33) u39 39),Z3879,(R (R Z1768 u33 33) u39 39),(R (R Z1768 u33 33) u39 39)⟩,(R (R (R Z2323 u101 101) u111 111) u125 125)⟩,⟨⟨Z657,Z3071,Z657,Z657⟩,⟨(R u18 Z1297 18),Z3632,(R u18 Z1297 18),(R u18 Z1297 18)⟩,⟨Z2093,(R (R Z4023 u23 23) u87 87),Z2093,Z2093⟩,Z2363⟩,⟨⟨Z787,(R u63 (R u53 Z3138 53) 63),Z787,Z787⟩,⟨Z1439,Z3760,Z1439,Z1439⟩,Z2172,(R (R Z2484 u111 111) u128 128)⟩⟩,⟨⟨⟨(R u1 Z423 1),(R u56 (R (R Z2880 u40 40) u55 55) 56),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z821,(R u63 (R u56 Z3272 56) 63),Z821,Z821⟩,⟨(R Z1629 u31 31),Z3848,(R Z1629 u31 31),(R Z1629 u31 31)⟩,Z2265⟩,⟨⟨Z557,Z2997,Z557,Z557⟩,⟨Z1182,Z3572,Z1182,Z1182⟩,⟨(R u104 (R u98 Z1837 98) 104),Z3883,(R u104 (R u98 Z1837 98) 104),(R u104 (R u98 Z1837 98) 104)⟩,Z2329⟩,⟨⟨Z725,Z3096,Z725,Z725⟩,⟨(R (R Z1390 u95 95) u123 123),Z3642,(R (R Z1390 u95 95) u123 123),(R (R Z1390 u95 95) u123 123)⟩,⟨Z2109,(R (R Z4032 u23 23) u87 87),Z2109,Z2109⟩,(R u63 Z2385 63)⟩,⟨⟨Z794,Z3200,Z794,Z794⟩,⟨(R Z1473 u31 31),Z3787,(R Z1473 u31 31),(R Z1473 u31 31)⟩,(R (R Z2219 u111 111) u123 123),(R (R u51 Z2620 51) u55 55)⟩⟩,⟨⟨⟨Z512,Z2933,Z512,Z512⟩,⟨(R u51 Z926 51),Z3327,(R u51 Z926 51),(R u51 Z926 51)⟩,⟨(R (R Z1656 u95 95) u128 128),Z3861,(R (R Z1656 u95 95) u128 128),(R (R Z1656 u95 95) u128 128)⟩,Z2276⟩,⟨⟨Z634,(R u63 Z3019 63),Z634,Z634⟩,⟨Z1239,Z3596,Z1239,Z1239⟩,⟨(R u104 (R u98 Z1943 98) 104),(R (R Z3900 u23 23) u87 87),(R u104 (R u98 Z1943 98) 104),(R u104 (R u98 Z1943 98) 104)⟩,Z2333⟩,⟨⟨(R (R Z772 u71 71) u111 111),(R (R Z3120 u123 123) u128 128),(R (R Z772 u71 71) u111 111),(R (R Z772 u71 71) u111 111)⟩,⟨Z1401,Z3716,Z1401,Z1401⟩,(R u34 Z2131 34),(R u63 Z2398 63)⟩,⟨⟨Z805,(R (R Z3226 u125 125) u128 128),Z805,Z805⟩,⟨Z1500,Z3806,Z1500,Z1500⟩,Z2224,(R u56 (R u51 Z2654 51) 56)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R u53 Z2726 53) u55 55),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨Z811,(R u63 Z3242 63),Z811,Z811⟩,⟨Z1535,Z3830,Z1535,Z1535⟩,Z2235⟩,⟨⟨Z542,(R (R (R Z2960 u113 113) u123 123) u125 125),Z542,Z542⟩,⟨(R u82 Z1011 82),Z3341,(R u82 Z1011 82),(R u82 Z1011 82)⟩,⟨(R u98 Z1739 98),Z3873,(R u98 Z1739 98),(R u98 Z1739 98)⟩,Z2299⟩,⟨⟨Z651,(R u63 Z3031 63),Z651,Z651⟩,⟨(R (R Z1282 u81 81) u90 90),Z3617,(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,⟨Z2076,(R (R Z4017 u23 23) u87 87),Z2076,Z2076⟩,Z2356⟩,⟨⟨Z777,(R u63 Z3128 63),Z777,Z777⟩,⟨Z1429,Z3756,Z1429,Z1429⟩,(R u98 Z2157 98),(R Z2460 u40 40)⟩⟩,⟨⟨⟨(R u1 Z206 1),(R u56 (R u53 Z2757 53) 56),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z816,(R u63 Z3267 63),Z816,Z816⟩,⟨Z1546,Z3837,Z1546,Z1546⟩,Z2259⟩,⟨⟨Z548,(R Z2991 u50 50),Z548,Z548⟩,⟨(R u82 Z1113 82),Z3495,(R u82 Z1113 82),(R u82 Z1113 82)⟩,⟨(R u34 Z1801 34),Z3880,(R u34 Z1801 34),(R u34 Z1801 34)⟩,(R (R Z2325 u111 111) u125 125)⟩,⟨⟨Z659,Z3092,Z659,Z659⟩,⟨(R u18 Z1306 18),Z3633,(R u18 Z1306 18),(R u18 Z1306 18)⟩,⟨Z2096,(R (R Z4024 u23 23) u87 87),Z2096,Z2096⟩,Z2367⟩,⟨⟨Z790,(R u63 (R u53 Z3139 53) 63),Z790,Z790⟩,⟨Z1464,Z3761,Z1464,Z1464⟩,Z2193,(R u53 (R u51 Z2499 51) 53)⟩⟩,⟨⟨⟨(R u65 Z447 65),(R u56 (R (R Z2883 u40 40) u55 55) 56),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z822,Z3317,Z822,Z822⟩,⟨(R Z1630 u31 31),Z3858,(R Z1630 u31 31),(R Z1630 u31 31)⟩,Z2266⟩,⟨⟨Z618,Z3003,Z618,Z618⟩,⟨(R u56 Z1202 56),Z3579,(R u56 Z1202 56),(R u56 Z1202 56)⟩,⟨(R u53 Z1860 53),Z3884,(R u53 Z1860 53),(R u53 Z1860 53)⟩,Z2330⟩,⟨⟨(R Z747 u31 31),Z3113,(R Z747 u31 31),(R Z747 u31 31)⟩,⟨(R (R Z1392 u95 95) u123 123),Z3644,(R (R Z1392 u95 95) u123 123),(R (R Z1392 u95 95) u123 123)⟩,⟨(R Z2112 u97 97),(R (R Z4033 u23 23) u87 87),(R Z2112 u97 97),(R Z2112 u97 97)⟩,(R u63 Z2388 63)⟩,⟨⟨Z795,Z3201,Z795,Z795⟩,⟨Z1479,Z3789,Z1479,Z1479⟩,(R (R (R Z2221 u99 99) u111 111) u123 123),Z2647⟩⟩,⟨⟨⟨Z519,Z2934,Z519,Z519⟩,⟨(R u51 Z937 51),Z3328,(R u51 Z937 51),(R u51 Z937 51)⟩,⟨(R (R Z1657 u95 95) u128 128),Z3863,(R (R Z1657 u95 95) u128 128),(R (R Z1657 u95 95) u128 128)⟩,Z2281⟩,⟨⟨Z645,(R u63 (R u51 Z3023 51) 63),Z645,Z645⟩,⟨Z1248,Z3613,Z1248,Z1248⟩,⟨(R u104 (R u103 Z2039 103) 104),(R (R Z3922 u23 23) u87 87),(R u104 (R u103 Z2039 103) 104),(R u104 (R u103 Z2039 103) 104)⟩,Z2339⟩,⟨⟨(R (R Z773 u95 95) u111 111),(R (R Z3122 u123 123) u128 128),(R (R Z773 u95 95) u111 111),(R (R Z773 u95 95) u111 111)⟩,⟨Z1404,Z3719,Z1404,Z1404⟩,(R u98 Z2145 98),(R u63 Z2401 63)⟩,⟨⟨Z806,(R (R Z3227 u125 125) u128 128),Z806,Z806⟩,⟨Z1507,Z3823,Z1507,Z1507⟩,Z2228,(R (R (R Z2696 u114 114) u115 115) u120 120)⟩⟩⟩,⟨⟨⟨⟨Z88,Z2753,Z88,Z88⟩,⟨Z812,(R u63 (R (R Z3247 u31 31) u55 55) 63),Z812,Z812⟩,⟨Z1536,Z3831,Z1536,Z1536⟩,Z2240⟩,⟨⟨Z543,Z2965,Z543,Z543⟩,⟨Z1023,Z3463,Z1023,Z1023⟩,⟨(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z3874,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114)⟩,Z2302⟩,⟨⟨Z653,(R u63 (R u51 Z3035 51) 63),Z653,Z653⟩,⟨(R (R Z1285 u81 81) u90 90),Z3619,(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,⟨Z2083,(R (R Z4018 u23 23) u87 87),Z2083,Z2083⟩,Z2358⟩,⟨⟨Z781,(R u63 (R u53 Z3135 53) 63),Z781,Z781⟩,⟨Z1430,Z3758,Z1430,Z1430⟩,(R u98 Z2160 98),(R Z2461 u40 40)⟩⟩,⟨⟨⟨(R u1 Z212 1),(R u56 Z2768 56),(R u1 Z212 1),(R u1 Z212 1)⟩,⟨Z818,(R u63 Z3268 63),Z818,Z818⟩,⟨(R Z1547 u90 90),Z3841,(R Z1547 u90 90),(R Z1547 u90 90)⟩,Z2261⟩,⟨⟨Z551,Z2992,Z551,Z551⟩,⟨(R u82 Z1115 82),Z3496,(R u82 Z1115 82),(R u82 Z1115 82)⟩,⟨(R u34 Z1813 34),Z3881,(R u34 Z1813 34),(R u34 Z1813 34)⟩,(R (R (R Z2326 u101 101) u111 111) u125 125)⟩,⟨⟨Z660,Z3093,Z660,Z660⟩,⟨(R Z1364 u31 31),Z3639,(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨Z2102,(R (R Z4025 u23 23) u87 87),Z2102,Z2102⟩,Z2369⟩,⟨⟨Z792,Z3177,Z792,Z792⟩,⟨(R Z1470 u31 31),Z3762,(R Z1470 u31 31),(R Z1470 u31 31)⟩,Z2200,(R (R u51 Z2615 51) u55 55)⟩⟩,⟨⟨⟨(R u65 Z450 65),(R u56 (R (R Z2884 u40 40) u55 55) 56),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z3318,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨(R Z1631 u31 31),Z3859,(R Z1631 u31 31),(R Z1631 u31 31)⟩,Z2269⟩,⟨⟨Z622,(R (R Z3015 u90 90) u114 114),Z622,Z622⟩,⟨Z1225,Z3591,Z1225,Z1225⟩,⟨(R (R Z1874 u33 33) u39 39),Z3885,(R (R Z1874 u33 33) u39 39),(R (R Z1874 u33 33) u39 39)⟩,Z2331⟩,⟨⟨(R Z748 u31 31),(R (R Z3118 u123 123) u128 128),(R Z748 u31 31),(R Z748 u31 31)⟩,⟨Z1394,Z3651,Z1394,Z1394⟩,(R Z2114 u97 97),(R u63 Z2392 63)⟩,⟨⟨Z796,Z3222,Z796,Z796⟩,⟨(R (R Z1496 u95 95) u125 125),Z3801,(R (R Z1496 u95 95) u125 125),(R (R Z1496 u95 95) u125 125)⟩,(R (R (R Z2222 u99 99) u111 111) u123 123),(R u56 (R u51 Z2652 51) 56)⟩⟩,⟨⟨⟨Z522,Z2935,Z522,Z522⟩,⟨Z970,Z3335,Z970,Z970⟩,⟨(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z3864,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50)⟩,Z2283⟩,⟨⟨Z646,(R u63 Z3025 63),Z646,Z646⟩,⟨Z1251,Z3614,Z1251,Z1251⟩,⟨(R u104 (R u103 Z2042 103) 104),Z3938,(R u104 (R u103 Z2042 103) 104),(R u104 (R u103 Z2042 103) 104)⟩,Z2341⟩,⟨⟨(R (R (R Z774 u71 71) u95 95) u111 111),(R u63 Z3125 63),(R (R (R Z774 u71 71) u95 95) u111 111),(R (R (R Z774 u71 71) u95 95) u111 111)⟩,⟨Z1407,Z3722,Z1407,Z1407⟩,(R u98 Z2148 98),(R Z2456 u40 40)⟩,⟨⟨Z807,(R u63 Z3235 63),Z807,Z807⟩,⟨Z1510,Z3826,Z1510,Z1510⟩,Z2229,(R u53 Z2706 53)⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p978890 ok978890)
