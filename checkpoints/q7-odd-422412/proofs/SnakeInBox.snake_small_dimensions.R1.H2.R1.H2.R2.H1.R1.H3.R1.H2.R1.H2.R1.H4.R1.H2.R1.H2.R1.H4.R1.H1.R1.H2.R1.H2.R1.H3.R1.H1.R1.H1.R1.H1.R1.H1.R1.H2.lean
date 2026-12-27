import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s2571127 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 105181121517887267174711324) (lf 14362001443) (lf 9518817198302440800262)) (node (lf 12550627467) (lf 68727060930667) (lf 136353804124246) (lf 12550627467)) (node (lf 4228341807) (lf 3187075) (lf 4228341807) (lf 4228341807)) (node (lf 102158438020455122562727954) (lf 3359079) (lf 102158438020455122562727954) (lf 102158438020455122562727954))) (node (node (lf 13624369291) (lf 70925010280529) (lf 16643981358) (lf 13624369291)) (node (lf 417827) (lf 1666395090623021106) (lf 917605) (lf 417827)) (node (lf 56630687883271) (lf 3440943) (lf 56630687883271) (lf 56630687883271)) (node (lf 16443482325) (lf 3309941) (lf 16443482325) (lf 16443482325))) (node (node (lf 12013723795) (lf 860261) (lf 117660227125306) (lf 12013723795)) (node (lf 1360121175480778766) (lf 139104664576213) (lf 138554706460786) (lf 1360121175480778766)) (node (lf 129207314768011) (lf 3260741) (lf 129207314768011) (lf 129207314768011)) (node (lf 66526963769431) (lf 3473791) (lf 66526963769431) (lf 66526963769431))) (node (node (lf 12282159239) (lf 13282196222757368004680) (lf 14630469710) (lf 12282159239)) (node (lf 11437260579116744491030) (lf 1711438235534524508) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 53331750412365) (lf 3490135) (lf 53331750412365) (lf 53331750412365)) (node (lf 120410684874907) (lf 16912449552) (lf 120410684874907) (lf 120410684874907)))) (node (node (node (lf 9799024774) (lf 1826911) (lf 12214255662) (lf 9799024774)) (node (lf 981886983751221386) (lf 139104127639757) (lf 128657491050586) (lf 981886983751221386)) (node (lf 680003) (lf 3449251) (lf 680003) (lf 680003)) (node (lf 133605092909203) (lf 3506535) (lf 133605092909203) (lf 133605092909203))) (node (node (lf 43433863536651) (lf 106390194929471084095471648) (lf 12214452278) (lf 43433863536651)) (node (lf 56628540203047) (lf 134156727894226) (lf 15435956326) (lf 56628540203047)) (node (lf 126457260597382) (lf 3424567) (lf 126457260597382) (lf 126457260597382)) (node (lf 12617996333166656897094) (lf 3424633) (lf 12617996333166656897094) (lf 12617996333166656897094))) (node (node (lf 14228299922) (lf 1612345848116297798) (lf 128655343566906) (lf 14228299922)) (node (lf 32439284424723) (lf 66528306077753) (lf 32439284424723) (lf 32439284424723)) (node (lf 6241755211) (lf 3375433) (lf 6241755211) (lf 6241755211)) (node (lf 14564384981) (lf 376848) (lf 14564384981) (lf 14564384981))) (node (node (lf 1228948) (lf 1630361895557480490) (lf 15704342606) (lf 1228948)) (node (lf 66524279136309) (lf 1056831) (lf 66524279136309) (lf 66524279136309)) (node (lf 62127843434513) (lf 3490139) (lf 62127843434513) (lf 62127843434513)) (node (lf 999919527894007962) (lf 639004) (lf 999919527894007962) (lf 999919527894007962)))) (node (node (node (lf 13355835527) (lf 6376087639) (lf 14362001454) (lf 13355835527)) (node (lf 122056126677134) (lf 13577380161132188991568) (lf 138553095848026) (lf 122056126677134)) (node (lf 1745097) (lf 3383707) (lf 1745097) (lf 1745097)) (node (lf 7852499029) (lf 3375473) (lf 7852499029) (lf 7852499029))) (node (node (lf 10035389081661512728588) (lf 106993846205060452603936802) (lf 126456051843126) (lf 10035389081661512728588)) (node (lf 58827026571307) (lf 2007157) (lf 15704391786) (lf 58827026571307)) (node (lf 14564270279) (lf 3473723) (lf 14564270279) (lf 14564270279)) (node (lf 999917878962176198) (lf 3375485) (lf 999917878962176198) (lf 999917878962176198))) (node (node (lf 1252030384766599174) (lf 130857387704518) (lf 138550948364346) (lf 1252030384766599174)) (node (lf 102266796662930) (lf 16712106200) (lf 102266796662930) (lf 102266796662930)) (node (lf 15906480331) (lf 3457359) (lf 15906480331) (lf 15906480331)) (node (lf 16711885001) (lf 14362001424) (lf 16711885001) (lf 16711885001))) (node (node (lf 1269787) (lf 130307900334251) (lf 16912449614) (lf 1269787)) (node (lf 1414164371814563866) (lf 1949918) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 1728595) (lf 3375457) (lf 1728595) (lf 1728595)) (node (lf 68725987057755) (lf 15435874332) (lf 68725987057755) (lf 68725987057755)))) (node (node (node (lf 10403045515) (lf 1827035) (lf 15435874350) (lf 10403045515)) (node (lf 122056126677134) (lf 64329148424243) (lf 16241279072) (lf 122056126677134)) (node (lf 47834058006599) (lf 3309861) (lf 47834058006599) (lf 47834058006599)) (node (lf 14295916693) (lf 3482023) (lf 14295916693) (lf 14295916693))) (node (node (lf 3422773267) (lf 15705358563) (lf 136351656640566) (lf 3422773267)) (node (lf 129205167022219) (lf 68727597867061) (lf 16241279088) (lf 129205167022219)) (node (lf 50033081278475) (lf 3547567) (lf 50033081278475) (lf 50033081278475)) (node (lf 999917328870719638) (lf 3359103) (lf 999917328870719638) (lf 999917328870719638))) (node (node (lf 1761431) (lf 66528037642343) (lf 15704342595) (lf 1761431)) (node (lf 1499191) (lf 16712106200) (lf 1499191) (lf 1499191)) (node (lf 12322848423588720623686) (lf 3342675) (lf 12322848423588720623686) (lf 12322848423588720623686)) (node (lf 12765570287955625001034) (lf 15704342544) (lf 12765570287955625001034) (lf 12765570287955625001034))) (node (node (lf 50031738707987) (lf 1071986469458493610) (lf 126458199326806) (lf 50031738707987)) (node (lf 102816283967642) (lf 8658034801) (lf 102816283967642) (lf 102816283967642)) (node (lf 50033618214931) (lf 3514795) (lf 50033618214931) (lf 50033618214931)) (node (lf 53332555767837) (lf 16643981340) (lf 53332555767837) (lf 53332555767837))))) (node (node (node (node (lf 1138823) (lf 139103053766869) (lf 15435874339) (lf 1138823)) (node (lf 14698111115) (lf 62129722712109) (lf 138552827412566) (lf 14698111115)) (node (lf 4228309039) (lf 3293443) (lf 4228309039) (lf 4228309039)) (node (lf 133605092925651) (lf 3408231) (lf 133605092925651) (lf 133605092925651))) (node (node (lf 13624500363) (lf 106390194929471084095537232) (lf 16912449582) (lf 13624500363)) (node (lf 811043) (lf 134706483716275) (lf 16241279077) (lf 811043)) (node (lf 98531217821732469624815622) (lf 3457327) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 14832803989) (lf 3252619) (lf 14832803989) (lf 14832803989))) (node (node (lf 14161207443) (lf 893029) (lf 119859250413626) (lf 14161207443)) (node (lf 11142112669538808283150) (lf 138554908754132) (lf 138555109113976) (lf 11142112669538808283150)) (node (lf 119860459298954) (lf 3293509) (lf 119860459298954) (lf 119860459298954)) (node (lf 66526963769429) (lf 3506559) (lf 66526963769429) (lf 66526963769429))) (node (node (lf 14429642887) (lf 1925227) (lf 786510) (lf 14429642887)) (node (lf 12282380438) (lf 1711438235534458972) (lf 12282380438) (lf 12282380438)) (node (lf 53331750412361) (lf 3359067) (lf 53331750412361) (lf 53331750412361)) (node (lf 999920078253867210) (lf 376860) (lf 999920078253867210) (lf 999920078253867210)))) (node (node (node (lf 1543626759) (lf 6510338139) (lf 12482723886) (lf 1543626759)) (node (lf 51129237069837) (lf 16913375436) (lf 14630649946) (lf 51129237069837)) (node (lf 811075) (lf 3482023) (lf 811075) (lf 811075)) (node (lf 1089990970819895442) (lf 3309929) (lf 1089990970819895442) (lf 1089990970819895442))) (node (node (lf 43433863536647) (lf 106390194929471083827036192) (lf 117659958689846) (lf 43433863536647)) (node (lf 56628540137479) (lf 134156727894194) (lf 133056342933606) (lf 56628540137479)) (node (lf 1646665) (lf 3522871) (lf 1646665) (lf 1646665)) (node (lf 12617996333166656897046) (lf 3449251) (lf 12617996333166656897046) (lf 12617996333166656897046))) (node (node (lf 1237015) (lf 1612345848116297766) (lf 12483166266) (lf 1237015)) (node (lf 63225878470707) (lf 13872528070710125199448) (lf 63225878470707) (lf 63225878470707)) (node (lf 6241787981) (lf 3162443) (lf 6241787981) (lf 6241787981)) (node (lf 136903762043081) (lf 12214255632) (lf 136903762043081) (lf 136903762043081))) (node (node (lf 14496743572) (lf 131407546245347) (lf 917582) (lf 14496743572)) (node (lf 32439015923739) (lf 778303) (lf 32439015923739) (lf 32439015923739)) (node (lf 62128917192781) (lf 3244381) (lf 62128917192781) (lf 62128917192781)) (node (lf 1810525) (lf 14362001436) (lf 1810525) (lf 1810525)))) (node (node (node (lf 13355901063) (lf 6376087631) (lf 14630469678) (lf 13355901063)) (node (lf 14899429526) (lf 1657395039200706640) (lf 15435874400) (lf 14899429526)) (node (lf 1745101) (lf 3490065) (lf 1745101) (lf 1745101)) (node (lf 14564368595) (lf 3408241) (lf 14564368595) (lf 14564368595))) (node (node (lf 1204243) (lf 106994141352965631956762658) (lf 128655075131446) (lf 1204243)) (node (lf 32438747488267) (lf 68727597867123) (lf 133056611369066) (lf 32438747488267)) (node (lf 1663051) (lf 3506491) (lf 1663051) (lf 1663051)) (node (lf 999917878962176150) (lf 3391869) (lf 999917878962176150) (lf 999917878962176150))) (node (node (lf 1237139) (lf 15973802210) (lf 639043) (lf 1237139)) (node (lf 133053122240658) (lf 2040052) (lf 133053122240658) (lf 133053122240658)) (node (lf 15906611405) (lf 3490127) (lf 15906611405) (lf 15906611405)) (node (lf 1794139) (lf 14630469648) (lf 1794139) (lf 1794139))) (node (node (lf 32437539397651) (lf 131407411962059) (lf 119861129461846) (lf 32437539397651)) (node (lf 11584834533905444192282) (lf 8658067577) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 50033618231379) (lf 3408225) (lf 50033618231379) (lf 50033618231379)) (node (lf 53332555816989) (lf 15704342556) (lf 53332555816989) (lf 53332555816989)))) (node (node (node (lf 11476787339) (lf 1827031) (lf 15704342574) (lf 11476787339)) (node (lf 53328528777233) (lf 63228563054643) (lf 16643981408) (lf 53328528777233)) (node (lf 56630687948871) (lf 3326245) (lf 56630687948871) (lf 56630687948871)) (node (lf 14832836821) (lf 3506545) (lf 14832836821) (lf 14832836821))) (node (node (lf 10134659219) (lf 16242229475) (lf 138550679928886) (lf 10134659219)) (node (lf 12483649674) (lf 112434676543674628493180980) (lf 16643981424) (lf 12483649674)) (node (lf 99740291233316286277107722) (lf 3178821) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 1777753) (lf 3383707) (lf 1777753) (lf 1777753))) (node (node (lf 12282159251) (lf 62129454243913) (lf 917571) (lf 12282159251)) (node (lf 34638307581975) (lf 68727329366109) (lf 34638307581975) (lf 34638307581975)) (node (lf 12322848423588720623630) (lf 3359063) (lf 12322848423588720623630) (lf 12322848423588720623630)) (node (lf 12765570287955625000986) (lf 917520) (lf 12765570287955625000986) (lf 12765570287955625000986))) (node (node (lf 50031738707979) (lf 1062978719843958954) (lf 128657222615126) (lf 50031738707979)) (node (lf 2072763) (lf 8658034785) (lf 2072763) (lf 2072763)) (node (lf 63227757748243) (lf 3162467) (lf 63227757748243) (lf 63227757748243)) (node (lf 68725987057741) (lf 16912449564) (lf 68725987057741) (lf 68725987057741))))) (node (node (node (node (lf 1204359) (lf 139103053766861) (lf 15704342563) (lf 1204359)) (node (lf 14698373275) (lf 68727060930637) (lf 14630518874) (lf 14698373275)) (node (lf 581699) (lf 3326211) (lf 581699) (lf 581699)) (node (lf 133605361361107) (lf 3424615) (lf 133605361361107) (lf 133605361361107))) (node (node (lf 1171471) (lf 106389051217826615441096736) (lf 102266795671606) (lf 1171471)) (node (lf 1315106070263595042) (lf 134706483585203) (lf 16643981413) (lf 1315106070263595042)) (node (lf 127008023044231) (lf 3506479) (lf 127008023044231) (lf 127008023044231)) (node (lf 16443416725) (lf 3375481) (lf 16443416725) (lf 16443416725))) (node (node (lf 12013756563) (lf 958565) (lf 12483035194) (lf 12013756563)) (node (lf 1466419) (lf 138555110105300) (lf 1466419) (lf 1466419)) (node (lf 128656552321162) (lf 3342661) (lf 128656552321162) (lf 128656552321162)) (node (lf 66526963769417) (lf 3539327) (lf 66526963769417) (lf 66526963769417))) (node (node (lf 14429905047) (lf 59930564976683) (lf 827470) (lf 14429905047)) (node (lf 1499286) (lf 14020102025498824900700) (lf 1499286) (lf 1499286)) (node (lf 62128917192783) (lf 3391835) (lf 62128917192783) (lf 62128917192783)) (node (lf 999920078253867162) (lf 12214255644) (lf 999920078253867162) (lf 999920078253867162)))) (node (node (node (lf 4764852231) (lf 6510338135) (lf 548910) (lf 4764852231)) (node (lf 10403111055) (lf 16040943847) (lf 133055537627226) (lf 10403111055)) (node (lf 11953940565911115726914) (lf 3514795) (lf 11953940565911115726914) (lf 11953940565911115726914)) (node (lf 1744981) (lf 3391851) (lf 1744981) (lf 1744981))) (node (node (lf 9597698182) (lf 1859683) (lf 119858981978166) (lf 9597698182)) (node (lf 1400875) (lf 134156727763122) (lf 136354877866086) (lf 1400875)) (node (lf 7047028807) (lf 3391803) (lf 7047028807) (lf 7047028807)) (node (lf 12617996333166656798742) (lf 3187075) (lf 12617996333166656798742) (lf 12617996333166656798742))) (node (node (lf 47832446984211) (lf 1612345848116068390) (lf 133053390143546) (lf 47832446984211)) (node (lf 133602945163411) (lf 13872528070710125068344) (lf 133602945163411) (lf 133602945163411)) (node (lf 7315628109) (lf 3359055) (lf 7315628109) (lf 7315628109)) (node (lf 16711885015) (lf 12482723856) (lf 16711885015) (lf 16711885015))) (node (node (lf 1769622) (lf 131407546245323) (lf 16241279054) (lf 1769622)) (node (lf 1414164371814629418) (lf 210015311609918) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 62128917192777) (lf 3342685) (lf 62128917192777) (lf 62128917192777)) (node (lf 53332555817045) (lf 14630469660) (lf 53332555817045) (lf 53332555817045)))) (node (node (node (lf 1138699) (lf 6376054863) (lf 786478) (lf 1138699)) (node (lf 14899429518) (lf 1657395039200673872) (lf 15704342624) (lf 14899429518)) (node (lf 14228750536) (lf 3162391) (lf 14228750536) (lf 14228750536)) (node (lf 14832804051) (lf 3441009) (lf 14832804051) (lf 14832804051))) (node (node (lf 1812127763) (lf 106994141370980030466244642) (lf 12214730806) (lf 1812127763)) (node (lf 58827831894059) (lf 66528306159669) (lf 136355146301546) (lf 58827831894059)) (node (lf 50033081294923) (lf 3522875) (lf 50033081294923) (lf 50033081294923)) (node (lf 972895731106496662) (lf 3416479) (lf 972895731106496662) (lf 972895731106496662))) (node (node (lf 1237127) (lf 15503999174) (lf 14362001475) (lf 1237127)) (node (lf 3825639475) (lf 16712106200) (lf 3825639475) (lf 3825639475)) (node (lf 44535523139655) (lf 3162451) (lf 44535523139655) (lf 44535523139655)) (node (lf 51133398278219) (lf 786448) (lf 51133398278219) (lf 51133398278219))) (node (node (lf 32437539397643) (lf 1071986469458690250) (lf 14362083414) (lf 32437539397643)) (node (lf 12550824107) (lf 8658067569) (lf 12550824107) (lf 12550824107)) (node (lf 63228026200147) (lf 3473761) (lf 63228026200147) (lf 63228026200147)) (node (lf 68725718605853) (lf 917532) (lf 68725718605853) (lf 68725718605853)))) (node (node (node (lf 13624270987) (lf 53332555800657) (lf 917550) (lf 13624270987)) (node (lf 319523) (lf 1666395641519816754) (lf 16912449632) (lf 319523)) (node (lf 47834057990151) (lf 3359023) (lf 47834057990151) (lf 47834057990151)) (node (lf 16443449557) (lf 3391859) (lf 16443449557) (lf 16443449557))) (node (node (lf 10403094675) (lf 16242262243) (lf 12482797626) (lf 10403094675)) (node (lf 1360121175480811558) (lf 139104933028083) (lf 16912449648) (lf 1360121175480811558)) (node (lf 129207314784459) (lf 3195205) (lf 129207314784459) (lf 129207314784459)) (node (lf 53332287348821) (lf 3408255) (lf 53332287348821) (lf 53332287348821))) (node (node (lf 14429642899) (lf 66527500755017) (lf 16241279043) (lf 14429642899)) (node (lf 11437260579666835947558) (lf 14020102025498824900700) (lf 11437260579666835947558) (lf 11437260579666835947558)) (node (lf 12322848423588720590862) (lf 3408215) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 12765570287955624935450) (lf 16241278992) (lf 12765570287955624935450) (lf 12765570287955624935450))) (node (node (lf 12550627475) (lf 1071985919098699946) (lf 14362214486) (lf 12550627475)) (node (lf 2064570) (lf 8657969249) (lf 2064570) (lf 2064570)) (node (lf 63228026183699) (lf 3309923) (lf 63228026183699) (lf 63228026183699)) (node (lf 53332555702301) (lf 376867) (lf 53332555702301) (lf 53332555702301))))) (node (node (node (node (lf 1204363) (lf 138553297895628) (lf 917539) (lf 1204363)) (node (lf 120409073868939) (lf 68727060930605) (lf 126458467762266) (lf 120409073868939)) (node (lf 614467) (lf 3350935) (lf 614467) (lf 614467)) (node (lf 133605361377491) (lf 3457383) (lf 133605361377491) (lf 133605361377491))) (node (node (lf 43433863553039) (lf 106390194929471084095537184) (lf 12214362166) (lf 43433863553039)) (node (lf 30239724199943) (lf 133605898215603) (lf 128658296356966) (lf 30239724199943)) (node (lf 117661167575174) (lf 3522863) (lf 117661167575174) (lf 117661167575174)) (node (lf 1761367) (lf 3408249) (lf 1761367) (lf 1761367))) (node (node (lf 14161240211) (lf 57731273252903) (lf 126456320278586) (lf 14161240211)) (node (lf 32439284441139) (lf 2039929) (lf 32439284441139) (lf 32439284441139)) (node (lf 1679437) (lf 3211591) (lf 1679437) (lf 1679437)) (node (lf 136903762043093) (lf 229392) (lf 136903762043093) (lf 136903762043093))) (node (node (lf 118209782145159) (lf 1630362445917470762) (lf 15435874382) (lf 118209782145159)) (node (lf 12282380438) (lf 139104597410012) (lf 12282380438) (lf 12282380438)) (node (lf 53331750412305) (lf 3473755) (lf 53331750412305) (lf 53331750412305)) (node (lf 999920078253801626) (lf 12482723868) (lf 999920078253801626) (lf 999920078253801626)))) (node (node (node (lf 10134610055) (lf 6510338127) (lf 639022) (lf 10134610055)) (node (lf 10335993998) (lf 16040935654) (lf 136354072559706) (lf 10335993998)) (node (lf 1679561) (lf 3547567) (lf 1679561) (lf 1679561)) (node (lf 6241820755) (lf 3285391) (lf 6241820755) (lf 6241820755))) (node (node (lf 18143082831881) (lf 63229100089443) (lf 12214599734) (lf 18143082831881)) (node (lf 32438747504683) (lf 133605831098546) (lf 138553901154406) (lf 32438747504683)) (node (lf 99135754527527676485877768) (lf 3440955) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 12617996332616565440534) (lf 3219847) (lf 12617996332616565440534) (lf 12617996332616565440534))) (node (node (lf 47832446984199) (lf 1612345298024710182) (lf 136351925076026) (lf 47832446984199)) (node (lf 133603213598867) (lf 13872528070709319761976) (lf 133603213598867) (lf 133603213598867)) (node (lf 14832738507) (lf 3440975) (lf 14832738507) (lf 14832738507)) (node (lf 16711885013) (lf 638992) (lf 16711885013) (lf 16711885013))) (node (node (lf 1769620) (lf 130307900334283) (lf 16643981390) (lf 1769620)) (node (lf 1414164371814629402) (lf 1958111) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 62128917192721) (lf 3318163) (lf 62128917192721) (lf 62128917192721)) (node (lf 53332555817037) (lf 786460) (lf 53332555817037) (lf 53332555817037)))) (node (node (node (lf 5033287691) (lf 14967070935) (lf 827438) (lf 5033287691)) (node (lf 14899396750) (lf 1990771) (lf 917600) (lf 14899396750)) (node (lf 1630279) (lf 3178789) (lf 1630279) (lf 1630279)) (node (lf 16443416787) (lf 3457393) (lf 16443416787) (lf 16443416787))) (node (node (lf 5570224147) (lf 133606435250403) (lf 133053121708086) (lf 5570224147)) (node (lf 58827026554891) (lf 68727597867093) (lf 138554169589866) (lf 58827026554891)) (node (lf 58829979639883) (lf 3350935) (lf 58829979639883) (lf 58829979639883)) (node (lf 999917878962077846) (lf 3473789) (lf 999917878962077846) (lf 999917878962077846))) (node (node (lf 1499287) (lf 15973802182) (lf 786499) (lf 1499287)) (node (lf 7852204085) (lf 2040024) (lf 7852204085) (lf 7852204085)) (node (lf 44535523139599) (lf 3277139) (lf 44535523139599) (lf 44535523139599)) (node (lf 50033349713947) (lf 15435874320) (lf 50033349713947) (lf 50033349713947))) (node (node (lf 50031738724379) (lf 1071986469458690218) (lf 14362124374) (lf 50031738724379)) (node (lf 12550758555) (lf 8658067553) (lf 12550758555) (lf 12550758555)) (node (lf 63228026216531) (lf 3490145) (lf 63228026216531) (lf 63228026216531)) (node (lf 68725987057749) (lf 16241279004) (lf 68725987057749) (lf 68725987057749)))) (node (node (node (lf 11476885643) (lf 53332555735073) (lf 16241279022) (lf 11476885643)) (node (lf 352291) (lf 1666395641519685682) (lf 15704342629) (lf 352291)) (node (lf 56630151012359) (lf 3408175) (lf 56630151012359) (lf 56630151012359)) (node (lf 14564368533) (lf 3424627) (lf 14564368533) (lf 14564368533))) (node (node (lf 10403111059) (lf 827491) (lf 12482887738) (lf 10403111059)) (node (lf 1360121175480811534) (lf 136905641320661) (lf 136355683172466) (lf 1360121175480811534)) (node (lf 129206375243915) (lf 3227973) (lf 129206375243915) (lf 129206375243915)) (node (lf 53332287348809) (lf 3441023) (lf 53332287348809) (lf 53332287348809))) (node (node (lf 118209782145171) (lf 66528037642313) (lf 14362001486) (lf 118209782145171)) (node (lf 11437260579666835849238) (lf 1711438235534524524) (lf 11437260579666835849238) (lf 11437260579666835849238)) (node (lf 12322848423038629232654) (lf 3424599) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 12765570287405265141786) (lf 16643981328) (lf 12765570287405265141786) (lf 12765570287405265141786))) (node (node (lf 14698111123) (lf 1941613) (lf 133055269191766) (lf 14698111123)) (node (lf 4228341815) (lf 3162371) (lf 4228341815) (lf 4228341815)) (node (lf 102158438002440724053245970) (lf 3342691) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 68725987057693) (lf 12482723875) (lf 68725987057693) (lf 68725987057693))))))
set_option maxRecDepth 65536 in
private def p2571127 : Prog := (q (q (q (q (q (q (q (q (q (w 0x13160b2820f02b1 0xc82263c3bb0701 0x96424d43218756 0xeac1d444c98926) (w 0x94611b82508997 0xb2a18ec3bb0639 0xee417644cd84b2 0xeec1d243118622)) (q (w 0x13461dd8370899f 0xdc4269c3bb0771 0x135e11584d585da 0x133412484c70749) (w 0xc2c1c344c784b2 0xe9226cc24f070f 0x136e17684d389a6 0xee426ec3bb0721))) (q (q (w 0xc4e1bc831289bf 0xe42270c0a90179 0x7cc1fa431d863a 0xf0c17644e38916) (w 0x139e05a80be89cb 0xe02067c0cf0011 0x73416b44e989ba 0xecc1da837289d7)) (q (w 0x13be02c809689db 0x1044278c0590125 0x15c02c842a89e7 0x86c27844f58126) (w 0x13e61bc837689ef 0xd4a27dc39906a1 0xc96192835386f2 0xd8a184c3090651)))) (q (q (q (w 0xcca1b1c3710776 0xed41964333861a 0xcce199836889fb 0xc6c08683070689) (w 0x13fe1df82ec868b 0x304280c30b0645 0x118c106845e8a07 0x83c10a84748a0b)) (q (w 0x141e02c85058a0a 0x22284c2090126 0x143603f850b8106 0xd6a287c3ab06bd) (w 0xe641e045118776 0x304191c2ed0646 0xc9e18783268a27 0x5740d6850f069d))) (q (q (w 0x145e10281148a2b 0x10bc21581c10871 0x146e28883708a33 0x8a228ec3b50765) (w 0x432186c30d06ee 0x40c211451f8676 0xc1c18d45218876 0x14c0494307814a)) (q (w 0xb52291c07d0637 0x1f40044525857a 0x11400445278102 0x14ae11b82768a53) (w 0xd32296c20d0451 0x14c61b8852f8776 0xed41b2453382ba 0xbdc179849a86cb))))) (q (q (q (q (w 0xbe417e849a8a6b 0x30419083288a6f 0xec0d180488643 0xca612c824c8347) (w 0x12ea1e1c3790785 0x14de29b849705f6 0x1082185c30b072d 0x121229cc4110382)) (q (w 0xfbe1f7849d03ea 0xe7a29dc0b501e1 0x53c0a2439f8756 0x121a29ec1e503d2) (w 0x2229fc42d0152 0x84c242454180ba 0xeb417f454388c6 0x29400083170a8b))) (q (q (w 0x2c605880b70a8f 0x2de24a820f08d1 0xe0a2a4c3b50739 0xa84127839d076a) (w 0x1b40cf80488707 0x174049419f80d2 0xc0417f8000873b 0x18402d800885ff)) (q (w 0xcb41da831e80c3 0x6560ca82068603 0x81e24c820f08d9 0xcb6217820f0851) (w 0x150c105820f08c1 0xbac06580f28a87 0x153605480c28a97 0x24a187c30f0669)))) (q (q (q (w 0x2a412743358096 0x7c010827c8a9f 0x6c00e827c8aa3 0x137626e834c8aa7) (w 0x78c28bc2030a2d 0x155e28681e88aab 0x3ba2acc0430125 0xed41c6455b8196)) (q (w 0x157618780ec871b 0x119a18ec31d017d 0x3e22afc493041e 0xeb41aa4561810a) (w 0xd2e1d6834a86ab 0xe422b1c28105c5 0x61c0f445118a22 0x159e14082928acb))) (q (q (w 0x4522b4c3ab0709 0x133c1a6456b8336 0xd761da835c899f 0xa522b6c0c501f1) (w 0x151419d4395872a 0x151a19dc10d0002 0x29c063c0c70192 0xc06180854a8a8b)) (q (w 0x10421a2c3450149 0xfaa2b7c40f042a 0x104a2b8c47300ee 0x10522b9c4110422) (w 0x49a2bac40f041e 0xde41cd45778262 0x81409e81e68af3 0x14ae146852a840b)))))) (q (q (q (q (q (w 0x17e02f80670011 0x19e0f4814f03c9 0xacc17684d30599 0xb3626a8226829f) (w 0x764269c3650779 0xbdc0f884d585da 0x4e419d457b8416 0x840a2457d826a)) (q (w 0x8aa010c1e503c6 0xcea0a2c1ad0a36 0x9d219dc17902e6 0x15e41bb457f8512) (w 0x160617782528af3 0x14c40ac4583846e 0x7cc1f145858456 0x162604d83e28b0f))) (q (q (w 0x8241e481670b0a 0x105408d8539082a 0x160c20c821b0822 0x5722c2c2c7081e) (w 0xd3c097822b005e 0xeec1d5834906e2 0x8d41248381070a 0xc0c12e836f06fa)) (q (w 0x13402780010afa 0x512017c1670236 0xf240b3802f0b12 0x104408d84150a72) (w 0x103416385850436 0x98c14b841707fa 0x102400a8209031a 0x104c2c1840f0832)))) (q (q (q (w 0xbe0e782d4802b 0xbe420e412f857e 0x51410c8014828b 0x107200ac12f0842) (w 0x594148434985fa 0x160e04d83c8869f 0xb04145458587c6 0x162e08982370552)) (q (w 0x104a2c6c1630455 0x15c072458f8432 0xdf411a82488b23 0x562c880148b27) (w 0xd822cac3490829 0x3e21e1c2ed0786 0x9c606782af04e2 0x5740af81630af9))) (q (q (w 0x12c027808f004a 0xe641af8351035a 0xbb41df83c10756 0x14e42c780ff0412) (w 0x63420b83fd081a 0x46c20a840f0822 0xcc138840b081e 0xce20884190012)) (q (w 0x3fc0c6c3bd05d9 0x149c1d9840b076a 0x9c610481f105ba 0x1054138850d0825) (w 0xab415882c10846 0x9fc10d8033008a 0xce09780150012 0xabc13e80cf0175))))) (q (q (q (q (w 0x4a40da40cf85de 0x133420e405f80be 0xb741d983b5074e 0x14e42c7841903e2) (w 0x108c02f84150842 0xac40ce82bf0582 0xcc20480cd055a 0x9fc06782370b2a)) (q (w 0x50a019c0150012 0x5408980330432 0x6740d2806a802b 0xc03080e48067) (w 0x6b2030c40900bf 0xb7402583b306ba 0xb0421181f10066 0x59420e40338562))) (q (q (w 0xddc067c223019b 0x50e10484e506f2 0xd6c12780db0359 0xdc41bc83bb0712) (w 0x161c0a180cf06ee 0xaa411682090236 0x82413f84130066 0x86420784110236)) (q (w 0x86c20a853900c2 0x165420c8015025e 0x7240d840158b16 0xee4268822280c3) (w 0x36e13582f0819f 0x13a412441438552 0x6d612c81650522 0x50a138c37906c1)))) (q (q (q (w 0x9fc109811b0066 0xd86208853906bb 0x3cc1d3c30f0789 0xd8420a43bd85da) (w 0x103c0948061025e 0x155c20c80150826 0x4a40d84061802a 0x10541ae840e86c3)) (q (w 0x1346209841906bb 0xafc26885390829 0x1346208826f0552 0x13440a0852903c9) (w 0xabc0ce81a106c2 0x18413780150552 0x3fc07d840a80c3 0xcaa137c40905da))) (q (q (w 0x4c0d9432b8672 0x6c60e480138362 0x104420c801506b9 0x104c00a80610362) (w 0x14e415f82d48393 0x6ec00a80610362 0x50a030c1c9082a 0x18400a81e30342)) (q (w 0x18413682f080c3 0x15e41114015802a 0x59420740618522 0x6c602c81b28287) (w 0x520e4c32b01c1 0xbf420a40158b16 0x562ca801484db 0x88c19cc1bb05ad))))))) (q (q (q (q (q (q (w 0xd821aec40f02ca 0xdcc1ae43618026 0xb141aec3b3076a 0xbd415482b105ba) (w 0x9fc06d82c58846 0x108c0f8820b083a 0x36e00a81150512 0x964030821b0a71)) (q (w 0x103c0b282d30842 0xd7416e44d18546 0x9fc26882c486bb 0x82c20c841d05ea) (w 0x454144842303e2 0x108206dc0db002a 0xa440dd825905ae 0xe4c20781650446))) (q (q (w 0xb741d983b506e6 0x7c406d82ad0562 0x107417a827f0416 0x45414484230832) (w 0x136c26640db802a 0x36e06d8414858b 0x36c209821903c5 0x5408a815302a2)) (q (w 0x14e40b28060802b 0x94a030c2f503e2 0x5406dc237051a 0xa9615282d2802b) (w 0xb7617e82b106b9 0xbc413582a50555 0x107400a827f05ba 0xa960dd822284d7)))) (q (q (q (w 0xa2421181f104d5 0x65c16842dd8416 0x5416e81150326 0x76c03884f2832f) (w 0x69c1cb839906ce 0x103c0b280610522 0x82c00a817104fe 0x1064210825905fa)) (q (w 0x65c144842303e2 0x6a2030c41d082a 0x59408d82910a22 0x14e416ec40f05fa) (w 0x18408a81830822 0x10740cb842104b2 0x106400a817104fe 0xb72030c4150416))) (q (q (w 0x60e210853904b2 0xd6c1dd83910525 0x65e0b2820d0352 0x8341f181ff04d5) (w 0x61408a82890846 0x18420981870822 0x102a135c415002a 0x9ac0c142dd810a)) (q (w 0x61c208820d083a 0x9fc20a80610826 0x18620c801502e2 0x1820c1c4df05d9) (w 0xb5c29c40618436 0x103c08d81970376 0x106400a817104fe 0x184208841d05fa))))) (q (q (q (q (w 0xa341784015882a 0x65e19f810c80c3 0x88a00ac0db0029 0x7fc1f1426b8286) (w 0xed41b9826a867f 0x7341b0426b8766 0xd9e15e82e686bb 0xd7216ec0ff05b9)) (q (w 0x12c04b435d8436 0xd6c0ae81ad004a 0x88c1b883bb069a 0x6ec207811b02ca) (w 0x10441068419083a 0x15f402681ae8727 0x8d412780ab0676 0x4341a1836f06fa))) (q (q (w 0x13140df81bd0272 0xd7c1c283510446 0xeec1d5839906e2 0x8341dc83bf0782) (w 0xb5a055c1650236 0x14b21a8c1f10726 0xee41dd83710b06 0xf8c207816505da)) (q (w 0x4f416e81e303d6 0x8341a8841300ce 0x1024208841d022a 0x1074136835d082a) (w 0x103c055826e85bb 0x145c2098573082a 0xb74211836703d6 0x105c1fe840d0812)))) (q (q (q (w 0x4540a38263052e 0x1074136835d0822 0x164a055c419002a 0xcec181825b06de) (w 0x4e40bc800b0002 0x13140ae81a9035a 0xeec1c4834d06b6 0x88c1bb837106f2)) (q (w 0x96e0b2811b041a 0x103a055c5910155 0x6ec209841504b6 0xd9c16881eb0a2e) (w 0x96a137c423057a 0x103420a81f10672 0x107420c841707fa 0x98c14b840f0822))) (q (q (w 0x9b41ae8115028e 0x146c11142d1883a 0xb442c742dd835a 0xd74208826f0156) (w 0x105c1fe840d04da 0x106400a8263052e 0x2ae20e8115028e 0xa520a3c3430219)) (q (w 0x88c1bb83790736 0x9b60b2825905f2 0x7c4209813d03c5 0xd840dd826d03d6) (w 0x106420a840f0aea 0x2ac210841d022a 0x7c4136840e84df 0x1064210853905a3)))))) (q (q (q (q (q (w 0x107420a84110422 0x9b21a1c26f0156 0x1054207856f0a72 0x104c09e81e303d6) (w 0x45420c826f0686 0x9be0558421083a 0xb2c1d483ab0729 0xbe411682a90562)) (q (w 0x10740b2841904b2 0x88c0f582e68687 0xe0415883bb06e2 0x96417c8249098e) (w 0x10740b2820b0832 0x45c02c81b8869b 0xd840dd8343069a 0x108400a8415081e))) (q (q (w 0xd4613784230156 0xd321adc13d0aa9 0xd0e207811b0686 0x108420c80150a72) (w 0x108c1ad84110826 0xd6c2098351082a 0x2ac08a826f0846 0x1084168841884df)) (q (w 0xd0c21142d18412 0x107420c853905a2 0x105410d84110842 0x163c00a80ab04de) (w 0x33c17640ab84de 0x9be10c82f0819f 0x7a2168c37906d1 0xe9c1764087810e)))) (q (q (q (w 0x4be09780aa8687 0x96e0f8828504b5 0x46c0198351883a 0xd842088539081e) (w 0xa5c20b83fd081a 0x67420c812f04c6 0xd6e05582c10846 0x107426284cf0999)) (q (w 0xd8420885390236 0x104c0f18133081e 0x1064097842106b6 0x2ac0d0819d0562) (w 0xd842b741a1882a 0x686055819d0342 0x78c20981f104d9 0x103c20a8273083a))) (q (q (w 0x66c0dd82a90832 0x66c173842305e2 0x4bc21080ab002a 0x96c0da419b8342) (w 0x105c1fe840d0a72 0x1054208811b0842 0x96e20c841d052e 0x108c20a85390699)) (q (w 0x8b4210826304b6 0x103c208811b0552 0x594111425b8832 0x78c0f584150a72) (w 0xeec1b8825b0826 0x96408d82490702 0x103c1b0841d0822 0x108420c801504e6))))) (q (q (q (q (w 0x684154822d025e 0x66e2ba82f10336 0xff42068351081d 0x3ba0d0c263082e) (w 0xb6c263425b8686 0x6d608d826d036a 0xb9c1a682030825 0x51420e81b50846)) (q (w 0x106408d82a9045a 0x108420784150a72 0x5140cd84110412 0x54055812f0842) (w 0xa5c0d08032836b 0x46c1608423028a 0x82420c858f081e 0x10440da84150a72))) (q (q (w 0x2ac21081450336 0x5140cd821b025e 0x76a019c12f0842 0x562055c2ed09a6) (w 0x46c262412f8236 0xf8c0ff8222828b 0x3d607a80ba8337 0x3d20d0c5870445)) (q (w 0x9d429582af0046 0xcc1468015046e 0x24c00c8096802b 0x1592019c2ef0047) (w 0x91415d40f5842e 0x48e0828122836b 0x98209dc1070275 0x4240c042038482)))) (q (q (q (w 0x5fe084817e8303 0x8c2119c0a30465 0x28c11a42318146 0x2c604f80b0846b) (w 0xcea130c1070af9 0x83416e41098212 0x9ce181800084db 0x292000c3050001)) (q (w 0xc640524275862e 0xaee19e810c814b 0xbb2086c3410219 0xf0417642c1878a) (w 0xb9e1d6837a85bb 0xaea176c3ad0629 0xe8c0cb42bb875e 0x4361c7810c832f))) (q (q (w 0x51a139c36f04e5 0xcdc000414786de 0x8ce08582328003 0x8d2118c10b0461) (w 0x8fc119410b8216 0x8c611f82308467 0x4ba085c23f0215 0x1dc077412f826e)) (q (w 0x60e0c18292846b 0x60a156c1710559 0x5f413041838502 0x8d414c81da82fb) (w 0x51c1c5423585c2 0xfe01f80088533 0xc0e14382850689 0xe9416782c90529)))))))) (q (q (q (q (q (q (q (w 0xc161d282cb0722 0x8d218ac0710669 0x6e211ac1f500ee 0x13e40d043178022) (w 0x103c20e816509ca 0x161c20a41a18826 0xcd609b84d48633 0x6a40ec81550445)) (q (w 0x1394287836509f2 0x5dc18c84ff031a 0x3409143198822 0xcde10d82f08247) (w 0x105219dc165019d 0x86c0d841a18342 0x1c401280908363 0x5c408b81db02ba))) (q (q (w 0x86c02c81b1036e 0xd4c0c6836502ca 0x246207841d09ca 0x24219ec2590529) (w 0x68429c84130b0e 0x6ec19d4091882a 0x10542c3841d082a 0x2462098091081e)) (q (w 0x56c0ac83470245 0x48e0e2821d0576 0x5dc0ef83150355 0x63428e82e08343) (w 0x74c04842bb8566 0xc5610d81b68123 0x57a128c28d04a1 0x47608e81ad0016)))) (q (q (q (w 0xb2c16780d70369 0x5c005800081af 0x6020dac15d02b2 0xd060d481ad006e) (w 0x6a40d6817b0369 0xdac1b681970232 0x6d41ac417b8402 0x6a40d680370302)) (q (w 0xf8a01bc1630232 0x7e41f1418183fa 0x54095810c836b 0x6a41a0817106ae) (w 0x43620f840d082e 0x35405282870525 0x51c1be8231053a 0xacc0a782cb04be))) (q (q (w 0xc2c27f84cb073e 0xb6c16540d585ba 0x45c128412b8522 0x98c06a841f021a) (w 0x143c1fe840d082e 0x106a06ac41909fe 0xb7418580d50ace 0x7dc0958259083a)) (q (w 0xc2c27f84cb03f6 0x35620e816505ba 0x103420b858302f5 0x13fc287818107fa) (w 0x139427c822b06a6 0xdac100410d82ca 0x103420b8583032e 0x103408680370302))))) (q (q (q (q (w 0xd4c27f850f07fa 0x59427284f90456 0x104429c80d5083a 0xde0da80910842) (w 0x5740ac80170275 0x5942c2822a802f 0x35620e84e509f2 0x1640db81250a19)) (q (w 0x105c091813303ce 0x85c0d381eb081a 0x13941a981c30376 0x534149410d8832) (w 0xc2c10e841d021a 0xdc21080d505ba 0x107201bc0910826 0xc2c01b8421067a))) (q (q (w 0xde06a821d05ba 0x24617084ed044d 0x139427c85850451 0xdc06ac41d02ca) (w 0x4360a081e6806f 0x6da091c2b10555 0x34c07c412b824a 0x38e02280e28277)) (q (w 0x1ba0a6c11b0351 0xa420a7c06d0346 0x8b4091417b850a 0x1bc01d80488247) (w 0xdc20a403b80da 0x25c02a850c806f 0x18c0954181812a 0x5c1a5851e8257)))) (q (q (q (w 0x65e18684e4802f 0x80a06ac1eb01a9 0x9404a41a38532 0x8640f3813302b6) (w 0x156c20441b58826 0x214286840b00be 0x13f427d81b500e2 0x104c20f818d05ba)) (q (w 0xb5202fc415019a 0x35402f40cd8376 0x71c08a405f882a 0x7c05d40d58396) (w 0x7440e78114803f 0x6d609e857e822b 0x81414480f704f5 0x3de0da82ef027a))) (q (q (w 0x5f20dac2d7006d 0x734208417582ea 0x71e0e6803682fb 0x6d40dd81a10821) (w 0x17c27282d104e2 0xdc0da81cd083e 0x4dc030841a8343 0xc620d0c05f0342)) (q (w 0x6ec20f805f0436 0x23a0d0c1a1036a 0x72e012804b00e2 0x5320d0c1a10829) (w 0x9c40be814d82ee 0x6ec0d0841909ca 0x6d401b841f00be 0x5f61e1814c80bf)))))) (q (q (q (q (q (w 0x6a40b881d10029 0x8640f340158376 0x46c1e180148343 0x17c01b80db0832) (w 0x159a00ac1c70822 0x1074188839102ca 0x105421180150836 0x71e15e82d2802b)) (q (w 0x6d401b805f002a 0xde0c481b2802b 0x62a02fc1470741 0x5dc0d5418b8326) (w 0x6ae0bb81a88327 0x3c20dac05b0125 0x5420741cd8666 0x73e18780f0802b))) (q (q (w 0x5620a83490029 0x2420cec19d0585 0xf241f181ff0136 0x5417482d30562) (w 0x2460dd84150846 0xf8c0ff826b05c1 0x54174841f0566 0xe6c27c819a83a3)) (q (w 0x10640b28259052a 0xba40e880db081e 0xa4a0cdc0150376 0xb8c1db830b0286) (w 0x106c14083e303fe 0x105400a82e90336 0x108c048841d0842 0xae415b83028123)))) (q (q (q (w 0x5b412f82948287 0xb54210814305d2 0x147417082e30562 0x105c1ba83730616) (w 0xcfc17483fd081a 0x5bc2c482288287 0x66e00a82e90792 0x66a036c05900d9)) (q (w 0x107400a833f0286 0x66e03b81da8287 0x24420a81430845 0x50e02c85188123) (w 0x3e20e8c09b085d 0x2140f441f98172 0x80610c842c83fb 0x35a101c53102b5))) (q (q (w 0x594214405f80be 0xe601c80b081af 0xc72058c327017d 0x262128c567016a) (w 0x25a04cc05d00fe 0x62c0db425f80c6 0x34606882ae84d7 0x25c04a80630a15)) (q (w 0x14142a182090132 0x6cc09881288133 0x61c15741298372 0xa1e0c380d0850b) (w 0x1252148c50d0a85 0xcb214cc445016a 0x3cc2a580c501ce 0x2d405f831f09fa))))) (q (q (q (q (w 0x1c4012841505d6 0x61c1038085088a 0x82414880110372 0x150c04c8509011a) (w 0xc0405f40e78a0a 0x2a406040f385d6 0x1054175828d0abe 0xaac05d827c8557)) (q (w 0x14041cf82a1045a 0x32c0778331065e 0x39c24a80e5065a 0x5c40f08187040e) (w 0x23422280110372 0x1c404280830522 0x141404c80250a12 0x2662a182eb0412))) (q (q (w 0x2fc18f84fd01d9 0x83c20782eb016a 0xc8407040bb8132 0x2dc146855f0152) (w 0x4ec21f80cb0176 0x103c00482070036 0x141407a8065065a 0x83c17581e90086)) (q (w 0x12c2a180250132 0x10e1048093001e 0x10c00e854108bd 0x8341048093001e) (w 0xcc2021c099041e 0x157c07780a90a06 0x83c20782eb051a 0x2d407940658132)))) (q (q (q (w 0xcb40658065016e 0x6e40c380e5040e 0x103c148843f0022 0x83c106820908be) (w 0x21403880250132 0x10e021808d0a86 0x10e021820905e1 0x141c0218209012d)) (q (w 0x196065829e8087 0x332046c0ad0ad9 0x152414f40998562 0x2ee19380bc816f) (w 0x302066c0cb01b9 0x54c13d40e7804e 0x118a077c13d03ce 0x2a424940f382d2))) (q (q (w 0x9dc0a8827c82a7 0x54e0a9842e82a3 0xd3a0f0c16502b5 0xa2c13b420785fa) (w 0x1574160415182a2 0x9f603f831a84ef 0x4dc2b384dd02b5 0xa4617582e902d2)) (q (w 0xaae0b3816f08d5 0xaf60f881f307f5 0xb0e22281f307cd 0xe720c4c1890251) (w 0x95a16ac21b00fa 0x95414742db851a 0x104c081842c8603 0x1054081842e8607))))))) (q (q (q (q (q (q (w 0xfb40ff8490861b 0x40c20e4319857a 0x40c208431d886a 0x9c28a431f8856) (w 0xc86175811b02d2 0x4ea196c11b0861 0x9ea197c0090036 0x7400d80ef0516)) (q (w 0xcbc00e80f481df 0x25400782d50012 0xbc207ac2190126 0xa9c2bb80ef0602) (w 0x3e40f38087029e 0x1c00d801d065e 0x3ec07a8095001e 0x3c01682190126))) (q (q (w 0x21e10c8093012a 0x240168053011d 0x26c299852c81eb 0xf2c21480d70236) (w 0x95c081843107ca 0x3ec15e831d0122 0xbbc10d830d063e 0x23c04980250022)) (q (w 0x21c18182eb05d2 0xcb40ae414f80aa 0x54429780d3046e 0x14b405c837101f2) (w 0xa4404d816f0866 0xf941e58429004e 0x24418f82bd0206 0xba4177821b061a)))) (q (q (q (w 0xc7407d800705d6 0x69416c851881a7 0xc840dd803b00de 0x18421884f5034e) (w 0xf2c21482910866 0x9418e804b0812 0x3ec29080d3012a 0x53c07a80870606)) (q (w 0x3e4081809081f3 0x1482048c0fb05d6 0x24404980fb01a6 0x21c181814f01ea) (w 0x24602a819e810f 0x20403e80d38012 0x4d40844087810e 0xac415640f58272))) (q (q (w 0x8642ac853c81f3 0xc641f74109800e 0x4e60b28228826b 0x99a0a7c13703b9) (w 0xc940604151816a 0x127417d84c2833f 0x136416e41a78a6a 0x4dc25b4267845e)) (q (w 0x87610e81d88517 0x90408281190345 0x35e06b84348347 0x158a148c2f50acd) (w 0x8440c942ad85ea 0xb5610c827c8327 0x532097c213025d 0xbf409c414d8426))))) (q (q (q (q (w 0x5f6109817c8273 0x68a084c07f0211 0xbe416241a38236 0x47610a811c858b) (w 0x3ba16cc2fd0675 0xbe418240ef8032 0x6ae10881aa8603 0x4e20f0c20f03c1)) (q (w 0x140484139841e 0x84610782d88123 0x94216cc2130669 0xbe419e425185ea) (w 0x59c013815c85f3 0xc5a106c20d0236 0x9641804303801e 0x3fc08084088603))) (q (q (w 0x4060b9826081ff 0xf820b9c22f0495 0x932182c47102ce 0x5dc22f424d8236) (w 0x11c408d84ae861b 0x16c07181b4862f 0x38e2c880fe80b7 0x12fa079c0f307a9)) (q (w 0x120a07fc4ab04b2 0x15aa0dac47f0566 0x4c60d981b90262 0xaea072c00f01c9) (w 0x3e417042bb85e6 0xb441d881db01f3 0xb5a179c4e50622 0x10a20cec2d3033a)))) (q (q (q (w 0x89218cc4670152 0x80e01381370406 0x89600a80e30815 0xf3421f81f30405) (w 0x11241f384450886 0x4dc24242038086 0x40c212431d88c6 0x2d405e432181c6)) (q (w 0xcb6013846c864b 0x332197c2fb09ad 0xb02066c0a901c6 0x2a425640bb8176) (w 0x59c10143338872 0xf9c1e6809b087e 0x19c09881e48407 0x96a033c217030e))) (q (q (w 0x324070413181c6 0xcd6071803504b7 0x7a032c17700c9 0x57200fc27b01ee) (w 0x5a40c140f78236 0x7340ee418385ea 0x7de0fb8146839b 0x16320bdc16b02f5)) (q (w 0x7ec0fb433b838a 0x7ee074830683ef 0xb02183c1f10451 0xec407c41cf839e) (w 0x3e60f883110af6 0x11d40b781ff032d 0x5bc183433d8086 0xbd419e430785ea)))))) (q (q (q (q (q (w 0x26c23a433d87d6 0x66a19fc3d107d6 0x12c047419b83e6 0xd0e071855a8683) (w 0x38c1a2c1f3032d 0x32419a8130868f 0xcd607182c10656 0x48e0a8812305bd)) (q (w 0xb7e05780b30a89 0x88a1a4c0e3017d 0x3e40ab8261038a 0x3b417080c5056e) (w 0x147427e84e509f2 0x7c407182f7031a 0x117c239802b00f2 0x11dc03880950432))) (q (q (w 0x9423a80430802 0x63427e834901e2 0xbdc02182c1064e 0x38207cc0e308ea) (w 0x24c23c804b0152 0x5fc0ec415780c2 0x9e413a813306aa 0xb8413f82b70572)) (q (w 0x11cc0f8807905c6 0x3ac0ab82ef0432 0xa5c200847700e2 0x63428e84e505a2) (w 0xbdc02182c10656 0x2bc05680e308ea 0xbca0bfc0b508f6 0x3020ecc2f703e2)))) (q (q (q (w 0x11dc22a813105be 0x10c16083270802 0x10ac071847505ee 0x9d620884410906) (w 0x7620c0c2190301 0xbdc0718131018a 0x9d4012818108e6 0x10ac07c817f03b3)) (q (w 0x11d402184410822 0x79207cc4810906 0x7ac0f884730432 0x11d402180710576) (w 0xa7c1a1817101c6 0x32c0c684fd0a92 0x120407c847f036a 0x10c220842b01c6))) (q (q (w 0x3e6241847505ee 0xb840bfc2b105a5 0xbdc0c6851d03e2 0x153423c41b581c6) (w 0x86404a8061004a 0xc9c21581b508e6 0x1c407182f70582 0x48c140847c836b)) (q (w 0x3b406281b508f6 0x63428e838d09fa 0x15c2091c0e305ee 0x3ac23d81570432) (w 0x10ac0388123016a 0xbdc02182c10656 0x73a091c0e308ea 0x48c0ec815781c6))))) (q (q (q (q (w 0x11d417b80430882 0x3e620880f90906 0x48e07180b504ed 0x30407080250681) (w 0x2a40e482c0836b 0x24c030804b08f2 0x38c03885710432 0x11fc065812308f6)) (q (w 0x4c4021847505ee 0x32c23a82f70086 0x10ac22080f908fe 0x2f207cc4830822) (w 0x30205ec0a901c6 0x96423e400b8016 0x7ec1bf810b0496 0x2bc063800b01be))) (q (q (w 0x11dc22a80bd0166 0x2f605480e30802 0x151a06fc0e30649 0x2cc05780e90016) (w 0x115407680dd01c2 0x2a4071840108ee 0x2c06580bc8017 0xc9c195856901be)) (q (w 0xb0427f833509fa 0x2e07180a9031a 0x37c05ec0db08f5 0x11e407182c1064e) (w 0x30206ec2fb0016 0x54206fc0e10396 0xdf4119847d0506 0xfac03a8273018e)))) (q (q (q (w 0xa5c200847708aa 0x36c078847b0192 0x100423b845505be 0x1d6053847901c6) (w 0x37403a81230179 0xe3427e800b08f2 0x1d617d80e3031a 0x2f607180cb01bd)) (q (w 0x29411882b50539 0x1cc1f540a586fa 0x2f405380a504e6 0x48c07680b3015e) (w 0x1d423f80cb0686 0x13f42a483270656 0x1154005818d0582 0x1104071840108ee))) (q (q (w 0xbec02184110856 0xd0a005c4750902 0x71c23f80cb01be 0xb0427e83270656) (w 0x10ac07180a9031a 0x3e2039c47d05fa 0xa7203ac00b038e 0xa34129822d02fe)) (q (w 0x634091854908f6 0x11e403a847f0196 0x10ac22080e300e6 0x11f417e84110086) (w 0x2e23a80f90016 0x56a039c0b501d9 0x99c25a4075804e 0x46c2a740a58236))))))))) (q (q (q (q (q (q (q (q (w 0x2f60e083de815f 0xaac1e7816507b5 0x32617a8496818f 0x99a06dc0a90a25) (w 0x12b206ec0a90236 0xf4a052c4bf014a 0x3da06fc3e103e2 0x4c2078c0a9033e)) (q (w 0x1dc1f44151818a 0x904165417f88c2 0x7cc1fb419f848a 0x72e06581308393) (w 0x7220e7c21908c1 0x5d40ed41c982ee 0x2a4126417583ba 0x7ee08d824e83b3))) (q (q (w 0xc9c05d808d0369 0x842046c2c10656 0x5dc15041b58672 0x7540d442338196) (w 0x7b40f781a302b2 0x5940da82950672 0x13941388353058e 0x9ca0d1c3110722)) (q (w 0x8bc1c1407b80f6 0x7560bb80cb0236 0x9c409782210299 0x8bc057838906a6) (w 0x48e0658122825f 0x19203cc07900f5 0x562032c17d0132 0x13c0268261043a)))) (q (q (q (w 0x5f40d781bf037a 0xb44138835302ee 0xa4139407b89ca 0x974080837d02be) (w 0x7640bc804f0216 0xe1c0d481ad015e 0x139416e835304e2 0xbb428f410182fa)) (q (w 0x47408c803500a2 0x7bc0c981ab03be 0x143c1b284fb03da 0x13fc0c682dd05b2) (w 0xfa201ac177026e 0x74c0f984e30346 0xdc406382d7054a 0x3ec00540518622))) (q (q (w 0x14408ec21b0233 0x374275847480a3 0x125421784990926 0xfe2028c05108c6) (w 0x66c27183f10602 0xdc40e982030446 0x2942374179818e 0x7240bc40a58666)) (q (w 0x31c05281c10446 0xc441b8811901f6 0x86c028818d06ca 0x5e607d844480a3) (w 0xc741178269016a 0x14424a84990926 0x540e9818d071a 0x1234091848880a3))))) (q (q (q (q (w 0x5f610c82010886 0x146028801501f6 0x10d4235812f0239 0x864245412f85fa) (w 0x12a425882fd025e 0x14400a82fd0972 0x4be10c848480a3 0x2a423181d50239)) (q (w 0x124c0bc812f085e 0x5402884950932 0x11a40a684a680a3 0xd40918446823b) (w 0xc441d2819f029a 0x143c0e081ab020a 0x334233403589fe 0x47401a843f0852))) (q (q (w 0x70427f850f0612 0xd407f84b8806b 0x2c05281c1059e 0xd618883a50436) (w 0x123424480dd090d 0x8640e782010016 0x33201ac0350436 0x126424984450612)) (q (w 0xd601a84ff085e 0x196224806508d1 0x19406e80b5087d 0xe7c10d80f90176) (w 0x1960be80a909fe 0x8bc13481370401 0x10942148433016a 0x6341c68065014b)))) (q (q (q (w 0x2d405480ba80cb 0x33622684370966 0x48c255406580ca 0x3e62238431094e) (w 0xc441d8823507e5 0x5f40c6836509fa 0xa8207fc449096e 0x32c1de826903ae)) (q (w 0xe3427f839f016a 0xe414e411d831a 0xb240f8817504d2 0x114408f813701d2) (w 0x47421f83ff089e 0x6341c68365073e 0x904133812d020a 0x13fc2b4822f0496))) (q (q (w 0x29407f817d0152 0xd4066818d071a 0x1ea01ac0f900ca 0x86c23d40398236) (w 0xe6202849f0072 0x11a401c82190911 0x15a405481730073 0x86c215406589fe)) (q (w 0x10cc11782490236 0x13fc2b480650852 0x5dc10d847880cb 0x864243407b85b2) (w 0x12bc1f881ff00f6 0x1960328467094e 0xe62198039094d 0x1c40ed81750619)))))) (q (q (q (q (q (w 0x2ec046800d013e 0x6341b2821b01b6 0x2a413382bd0152 0x73c06e8472801b) (w 0x4b4006821b0432 0x3612080a904ce 0x1ee15981ff05c1 0x3421c843b07ca)) (q (w 0xc441d88065033a 0x5402880350072 0x12bc03d83f0801b 0xc441d8800d095a) (w 0x232006c051033a 0xd9409b81dd00e2 0x8642464039831a 0xfdc05481ff0072))) (q (q (w 0x12ac23684b30982 0x5401a800d086e 0x86c23a400d80a2 0x10bc24c849301ba) (w 0x540068463092a 0x340ce81a6801b 0x3611e858100a2 0x112c03b80b50399)) (q (w 0xd60e983f509c6 0xbf425e4039802a 0x32424e405185ee 0x46c0e0810080cb) (w 0x127c20284b50912 0x10cc23484a708b2 0xabc022808e80f7 0x6b40b8804b01a2)))) (q (q (q (w 0x46c0e7408d8352 0x2d40618025011a 0x110c10080a90382 0x23610c8487091e) (w 0x5140f0802707ad 0x14ea01ac137006a 0x23401a843f02fe 0x13f419384fb00f6)) (q (w 0x63416082dd0a1e 0x86c10c800b09fe 0x3411c81c7002a 0x123c09b8038806b) (w 0xbec25a846f0432 0x340e3803505fa 0x15dc088803a806b 0xbbc0488257024e))) (q (q (w 0x3ec01a80398436 0x1ee12b8238806b 0x23621f84e708d1 0x23e22580b50961) (w 0x9941238257094d 0x45c0478293052a 0x23405f815b02ba 0xe4419384fb0182)) (q (w 0xbbc18882c105ba 0xb5c0dd80ce811b 0x8640288135018e 0x49c03d82a8813f) (w 0xec0d281110332 0x31c11181bb00de 0x86c17781350122 0x864028831106e2))))) (q (q (q (q (w 0x23201ac035001a 0x3cc0e380270a6e 0x1be24b846307aa 0xf54079802704a1) (w 0x125c037849d08c6 0x12540068015088a 0x60c1ea400d806a 0x125c07d849d08c6)) (q (w 0x16440068035092a 0x21c1908224801b 0x360068591006b 0x68c0f980bd0421) (w 0xf6c1e383d305fa 0xf9407883f080df 0x10b4078848680f7 0x10940788446811b))) (q (q (w 0x10d407884a8814b 0x234052834705fa 0x1bc013807b0136 0xbf404d834480df) (w 0x11ac1f483cf039e 0x2c063803900de 0xd400a821b0432 0x2c078849280df)) (q (w 0x9c217821b0072 0x125c079846307aa 0x2e01a801500de 0x37c10881b50179) (w 0xa4c254403987b6 0x2b413c82db04fe 0x57405f8133022e 0xc9c185820d02b6)))) (q (q (q (w 0x139416082dd06a6 0x14401c802705de 0x10d406d84a88073 0xb6c13c827f0526) (w 0x2fc0998117015a 0xc9c185815b02ba 0x139416082dd06a6 0x1ee013806f85de)) (q (w 0xf42046c0fb013d 0x14401c806f004e 0x70404d832e8073 0x11bc1f483cf08be) (w 0x86c063808d0072 0x1ea01cc0fb0432 0x12741ea80f305ea 0x3ec01c8463092e))) (q (q (w 0x2c01a8015001a 0x64402f400b8b22 0xe60b284d6801b 0xe940b5816d0019) (w 0xc4419782cd058a 0x394004400d84b2 0x24c04b801900b6 0x20c033405780ae)) (q (w 0x17e19683dc80b7 0x3b2005c2090015 0x38c273406f81c6 0x23610a80f680f7) (w 0xcea04fc2f502f5 0x82c18340a5841e 0x2f605082de815b 0x13ba064c10301b5))))))) (q (q (q (q (q (q (w 0xbac01a40cd8436 0x29617d80a4806b 0x1ca067c213029d 0xa2400f407381c6) (w 0x34608180f0803f 0x36e181801104d5 0x3761e6809b07cd 0x111206fc02708c5)) (q (w 0x222072c4410382 0x78a044c0930066 0xc9c03d40e9830e 0x396072844e81db) (w 0x33a078c1f3091d 0x1dc0f9813906c6 0x2360b2808c819f 0x28605080a30541))) (q (q (w 0x1160228047055d 0x8206dc00501b5 0xda010c113030a 0x20c086403780ba) (w 0x3e62a9809481ef 0x6da07fc0430621 0xbca008c011001e 0x40602180e302a2)) (q (w 0x11c4182807507c1 0xc8c06140758086 0x402061c0430152 0x86c095407780ee) (w 0x11840b2848a8203 0x44601280cc821b 0x44e1eb80a90795 0x57409b81650961)))) (q (q (q (w 0x10d208ec04302be 0x19208fc4a90152 0x10c055405180a2 0x2ae02181a880cb) (w 0x89a091c0430455 0x10c0ee412b8086 0x4be0218228825b 0x6b2099c0430445)) (q (w 0x10c0d741458086 0x53e021815a829b 0xb320a8c04302b1 0x10c16041598086) (w 0x57602184fe82b7 0x13920afc0430319 0x10c16e41738086 0x5e021801682eb))) (q (q (w 0x135a00ac0430029 0x10c0cb41798086 0x5f6021822482f7 0xd1a098c0430261) (w 0x10c05d417f8086 0x32602180c88177 0x55a068c04301a1 0x10c0e541578086)) (q (w 0x36021800c8307 0x12e201cc0430071 0x3c06d404385fa 0x5cc27c813281b7) (w 0x220c2c2fb0382 0xf720c6c05500a6 0x11320c8c3f70136 0x3020cbc0e3010e))))) (q (q (q (q (w 0x4c40ab8327017a 0x128c02f80bd82b6 0x2040fc413188ba 0x6460c884988333) (w 0x5320cdc17700c9 0xc2c0ba419d82ee 0x1de0fa80768347 0x57a0a6c2710299)) (q (w 0x2c03040b7816e 0x120c19e83d0834b 0x46618f833f0232 0x48a097c16f025d) (w 0x46423e412382ca 0x38c04384248233 0xbdc0ff817a834f 0x79c0ca81e88353))) (q (q (w 0x67608d819c832b 0x31e06380f3092d 0xd600580570069 0x3a202bc1c10255) (w 0x86c01b40e9842e 0x3ce08184e0806f 0x7f2095c2fd025d 0xbf4091412f8432)) (q (w 0x7e09e801e8247 0x4c2044c2ef0111 0x40c061413181c6 0xe617e80388187) (w 0x6e403f81250011 0x61c10b805b00ce 0x1fe07383d480b7 0x12ea073c28b0921)))) (q (q (q (w 0x46c05541038072 0x45608a82d68157 0x112a09ec5910231 0xfc0f241ab82ca) (w 0x61c00981410366 0x5a009c21b01d2 0x5e0a88149020e 0xfe23580d10951)) (q (w 0xf2c1eb80d1079d 0x50601380d081d3 0x55a09bc137029d 0x13f41a14149816a) (w 0x11bc081849a829f 0x1410d81888207 0x2cc01480c282a3 0x55e026825a8053))) (q (q (w 0x13e4095808b0061 0x112018c16f0626 0x7040bc408b846e 0x3ce05a80f282df) (w 0x61e10b81870605 0x97a0c4c1a30529 0x1c09d41a38436 0x16440cb40078b22)) (q (w 0x63400d8006832f 0x34a003c093012a 0x2c29180070102 0x17c0188130800f) (w 0x10dc1fb84b907ba 0x107c0c880430b22 0x10c0b98007089a 0x512003c499032e)))))) (q (q (q (q (q (w 0x6a2018c11b0382 0xa14003404382ca 0x10d417e842e80bf 0xf540a084628103) (w 0x31c20a8493085e 0x23c17e82988263 0x9c01f408f82fa 0x14201fc43507b6)) (q (w 0x1a047c08f01f6 0xbf4222417d855e 0xa6c0be418d8896 0x2fa0b8c171045a) (w 0x23c17483310a02 0x5f60e38006817f 0x63405f806f0196 0x23c2c885370102))) (q (q (w 0xf52028c05101f6 0x1be02882fd01be 0x2061ed802708d5 0x812028c05100de) (w 0x35416b401f803e 0xbf401f846a80df 0x164408c80c70262 0x14dc02881a509d6)) (q (w 0x50201fc2e9002a 0x544003405182d2 0x2fe01f8188811f 0x35608980270631) (w 0x1a06fc2a3000d 0xfc1724141854e 0x4ce01f813282a3 0x8ea0b4c2bf000d)))) (q (q (q (w 0xfc0ac4189852e 0x63601f826c82b3 0x56a07fc03f01fd 0xfc0ae415b807e) (w 0x57e01f815e82bb 0x5d20b9c03f02e5 0xa1c0034175807e 0x5e601f81788323)) (q (w 0x5ea09dc2970275 0x19c003417b807e 0x5fe01f817e80cf 0x67a05dc03f0175) (w 0xfc0644197807e 0x60e01f81828193 0x36a006c03f0019 0x11400340db852e))) (q (q (w 0x30e01f80c2808b 0x192010c021000d 0xdc0034065807e 0x1c01f8076806f) (w 0x66e01f819a80ef 0x62a02bc03f00ad 0x16c003418b852e 0x2de01f80b680b7)) (q (w 0xa2009c013000d 0xfc0a44029807e 0x22e04580068293 0x2f20cfc525000d) (w 0x61c00340bd807e 0xfe01f816e800f 0x10fa078c0f10935 0x5be22584450072))))) (q (q (q (q (w 0x6ec21a80390851 0x26c1e54187834e 0x61e21783e5030e 0x5720d3c0390869) (w 0xf2a0c9c1930a1e 0xdc409941a983a2 0x6a60d483e4835b 0x60a0d7c0270191)) (q (w 0x3cc24941b380e2 0xfc07883f881e7 0x10403341b582f6 0x1060c8805f008a) (w 0x6a421481a7085d 0x7cc0a783e4808b 0x17e0af819b0586 0x57a00ac0350029))) (q (q (w 0x5ca033c2ad0a3a 0x7cc095414d829a 0x10d41e5842d07ca 0x354058412b885e) (w 0x512058c0bb02b6 0x4b407a8155009e 0x9c410f816300ca 0x67a032c17305a2)) (q (w 0xe1c0ba40d58376 0xd4c262845681eb 0x114c22d8107020a 0x10f406c8086820b) (w 0x21e082817301c6 0x109a06cc21901ed 0x1272043c0870b22 0x2640c940e381f6)))) (q (q (q (w 0x7cc0864099816e 0x100a05bc15902f2 0x27604e80a303f6 0x3d601a80f50495) (w 0x3de23581370961 0x41616a84e3092d 0x66a035c1bb00d5 0x1940d64107806a)) (q (w 0x101c03580b701fe 0xfd4038848b0942 0x19601a846b092e 0x5cc08b83530239) (w 0x122c04781b90116 0xd423582d5008e 0x94032847d0306 0xf40388053012e))) (q (q (w 0xb5400285270896 0x4142c884350636 0x302002c00b092e 0xd4070403d806a) (w 0x19601a815880a7 0x842035c03501fd 0xd40ad408b806a 0x2de01a815c811f)) (q (w 0x5d2060c03502e5 0x21c00040e1806a 0x3fe04381468003 0xbfa082c0870a3d) (w 0xd40bc4117810e 0x4b601a817a823b 0x2ea0a2c08703ed 0x21c03c40bb806a)))))))) (q (q (q (q (q (q (q (w 0x21c01a800c80f3 0xe601a8038801b 0x1fa0a3c0350309 0xd4081407f806a) (w 0x53e01a81568207 0x2f205fc035017d 0x10a043c087006a 0xd401f4043806a)) (q (w 0x2f601a81b4807f 0x17a058c0350161 0xd40a6405f806a 0x55601a816e829b) (w 0x112033c03500cd 0xd404c4045806a 0x26608b8104806b 0x45e1f4809b079d))) (q (q (w 0x23a032c1c300c9 0x3b624a844501da 0x33400c80910059 0x6e20abc21b09e2) (w 0x56610d83150316 0xf6206dc21b01b5 0x11a20adc3f30136 0xf640ad811d02ce)) (q (w 0x64023800882b7 0x3340d884f10022 0x704036847a8023 0x56c0dd82d7096a) (w 0xd606580348033 0x2bc02980c502e1 0x143c05b406d8152 0x119c01c84a8818b)))) (q (q (q (w 0x56e0b6811c819b 0x5520aec5190089 0x15c23740e581ca 0x41bf415f8272) (w 0x65c25240018216 0x15c0af84ba82c7 0x904121820680af 0x3ae075805282bf)) (q (w 0x4a0b3c39105f1 0x48c09c81bb03d6 0xc409184a88027 0x1ac0b340318382) (w 0x52e0a582f88247 0xba0b3c1ab087d 0x6424a402f82d2 0x5ac0a5812c8033))) (q (q (w 0x605180008297 0xc62051c1c502b5 0x30a0adc3330062 0x52a061c0a901d6) (w 0x10fa075c06b0722 0x52e2238443033a 0x7ac09640c5818a 0x3ce079844482d3)) (q (w 0x12ba039c0cb00e5 0x2a4089811f015a 0x12c0d98092815b 0x14e00580cb00a6) (w 0x32e00a80f30031 0x113a05ac0b50175 0x59c09181bb05ae 0x2ee223844b02aa))))) (q (q (q (q (w 0x4e408d815f002d 0x5e0df81bd02ca 0x364069c2d501a5 0xc6408f813903d6) (w 0xcac05d8053002a 0x1644060808f09f2 0x14c0a980148177 0x1114047832b01e7)) (q (w 0x5a205dc5910176 0x3ca06cc0d9018e 0x1114047832b0b22 0x36e06d81a281e7) (w 0x17404980470251 0x11e00580db0012 0x176005855101f1 0x11c02e80590065))) (q (q (w 0x8a019c0bb0312 0x17c08640238016 0x11e2c88071017a 0x12c0a5815b00a5) (w 0x9c42c880470126 0x23c19580c109f2 0x14fc02940478016 0x23c19585910886)) (q (w 0x1644038805e80bb 0xd40a5405f80ba 0x5dc02f80930096 0x9c400a804700ba) (w 0xcc005813d0182 0xce0d280f30176 0xbc201ac0730029 0x11e0058033051e)))) (q (q (q (w 0x10fc0b38111026d 0x404286405f8886 0x39402f81bb09e2 0xd202fc00b02aa) (w 0x11c02f808f061e 0xcc00c80c106a6 0x17e19c8154808f 0x23c18780350031)) (q (w 0x11e019804700be 0xc3c02380350889 0xce0198019011e 0x4e00980170279) (w 0x340e180eb0209 0x19407f400d8146 0xb9c006809f028a 0x2a4125810b06fa))) (q (q (w 0x11bc0518259002a 0xcc233846508d6 0x15a4035839104c6 0x1c12f400d816e) (w 0x2c06c827d0012 0xd602c8088800f 0x6ec0084005800a 0xcdc00380050072)) (q (w 0xa404c40078016 0x584026804f031e 0x3340b180ab02ce 0xfc02b8031013a) (w 0x1ac1d282710382 0x13e405280b70ad2 0x1c09e40118182 0x3401980150022)))))) (q (q (q (q (q (w 0x5fc00980f0800f 0x1ac1c8835304c6 0x13e409c8165089e 0x12b425d83f90182) (w 0xcc00680070206 0x125c06380be800f 0x1e00384970992 0x3f2006c07707d1)) (q (w 0x1e019800702fa 0x4027806d0299 0x46c0578029029e 0x23c19582630152) (w 0x1a008c0b70ad2 0x16a003c00b00c2 0x4e020823900b2 0x31c08e81bb0075))) (q (q (w 0x4f402b81eb0042 0x164406084f90026 0xcc003817d0016 0xfa4063817e8027) (w 0xd2010c43f08c2 0x8401c81bb006e 0x2f2002c337000a 0x15c01084e302ca)) (q (w 0x30427c8005027a 0x16019817d0026 0x541ea802701d9 0x3f4003800508c6) (w 0x1e05480b4800b 0x164421f83190169 0x8606a80388027 0x48c00f806f0871)))) (q (q (q (w 0x10d403084310312 0x10c200fc00b0b22 0x7c09e801700c2 0x1ac1a984f90722) (w 0x98c21480450182 0x1421780d7086a 0x5e00581d30b22 0x5c216817f07c9)) (q (w 0x1421780d7084a 0x10c1f240178b22 0x164421a8429085e 0x164400b801f8876) (w 0x48c21c4017800a 0x10d421780210063 0x18400f85910862 0x10a421780d7002e))) (q (q (w 0x5e0058591000a 0x10bc06b80310869 0x16440c3843105ae 0x4040118008803f) (w 0x1644022815d0286 0x61c084801f05ae 0x33c1f2401f8b22 0x10a4212801f085a)) (q (w 0x164421784350032 0xf2002c005002e 0xf1c1f880270152 0x2c178401787d2) (w 0x860058096803f 0x252011c00b0125 0x2c29140278016 0xce00580ee8063))))) (q (q (q (q (w 0x41a005c00b0329 0x2cc058403580e2 0xca407a81210002 0x53c05b856904b2) (w 0xde047832b0152 0xf7a01cc0810191 0xe401b846f00a2 0x10fc0d783cc806f)) (q (w 0xee05480530073 0xf60388025004d 0xda01fc157067d 0x23c01c832b00a6) (w 0xfa201bc0a90b22 0x9406840398136 0x45c00480550042 0x3a2010c2d5007e))) (q (q (w 0x9c01280d10072 0xfc2c880210106 0xfc2c880c70262 0xfc2010c015000a) (w 0x124c01cc3d70136 0x8600280210083 0xde0028037007d 0x70404581f307e1)) (q (w 0x12b4254848708ce 0x5401080370926 0x861318005007e 0x13c01580c3010d) (w 0xa4057823f0002 0x2a40a780b70ad2 0x118c000c08f0656 0xa6002803f088a)))) (q (q (q (w 0xae047832b0075 0xac1eb809b002d 0x164400a813102fa 0x1401f808f064e) (w 0x940c040178042 0x1114225843f011a 0xac0008116804b 0x98c2c880250262)) (q (w 0xfc00a80c106a6 0x60028041000a 0x8c41be80790305 0x14c11980a9014e) (w 0x7c401a8022804b 0x9406284510096 0xcac02e81770142 0x9605b839f011e))) (q (q (w 0x59c0f883390265 0x1ac1b8844308a2 0x118400684708057 0x121c03b83f0801b) (w 0xac0068011095e 0xa2006c263004a 0x1114249815300a6 0x23c19582630b22)) (q (w 0x400a800d002a 0x1401f8021002e 0x83400383cc8003 0x4c01c80c106a6) (w 0xfc04783270196 0x400c8015000a 0x3742224001834a 0xf40a44007800a))))))) (q (q (q (q (q (w 0x1c047832700f6 0x600a80010032 0x164400081a90009 0x122c04080f68003) (w 0x1e05c8000800b 0x2006c0850001 0x3ec000401180fa 0x5e01880008027)) (q (w 0x2010c5270001 0x4bc00040258332 0xae09d80008053 0x2018c5610001) (w 0x2b40a9400181c6 0x3c01640358a7e 0x562007c0270046 0x18c008800d024a))) (q (q (w 0xd403f84628023 0x13e409a812b025a 0x31c04783270182 0x125c1488000805b) (w 0xac00d80268003 0xae00b85910012 0x3e0158003001d 0x4c01640218042)) (q (w 0x3c008800d002a 0x1212008c0210b22 0x4d40638107025a 0x3400880130232) (w 0x462c8800f00e2 0x41c1f6809b07a5 0x41c2424021807e 0x4d4038803f0042)))) (q (q (q (w 0x440078013001a 0x11c40738074801f 0x12ec028846e8023 0xc2c0004021895a) (w 0x4c2c8802c8057 0x4b4098402d802a 0x5040f5812704aa 0x2c01481a1021e)) (q (w 0x6c00e80c70062 0x9c02a811901a6 0x1644006802309ee 0xaa011c00f0026) (w 0x4d400c80e1025a 0xae06380130046 0x8c01581a50059 0x954147826e8047))) (q (q (w 0x5040878033024e 0x74018800b0052 0x34c01380030036 0x55c0078013001a) (w 0x403380108007 0x3841a9830b000a 0x540d280190182 0x4c00180c7026a)) (q (w 0x9fc28e81508003 0x4cc13d831706e6 0xac406f804b031a 0x1c01281bb027e) (w 0xb5c08a82d300d2 0xa3c02480910012 0x5c007801f005e 0x51c01083de800b))))) (w 0x31c0008131000a 0xfc0d48003026a 0x4c2c880150046 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2571127 : (runProg 5 (evenMask 217) (s2571127,get4 s2571127 0) p2571127).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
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
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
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
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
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
  intro h55 h59 h61 h76 h78 h79 h84 h86 h95 h96 h97 h103 h112 h123 h125 h128
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := (R u79 Z724 79)
  have u80 := (R u96 (R u79 (R u76 Z809 76) 79) 96)
  have u18 := Z883
  have u82 := Z884
  have u81 := (R u84 (R u82 Z901 82) 84)
  have u90 := (R u84 (R u82 Z907 82) 84)
  have u114 := (R u84 (R u82 Z909 82) 84)
  have u20 := (R u84 Z970 84)
  have u92 := (R u96 (R u84 (R u76 Z1437 76) 84) 96)
  have u94 := (R (R u96 (R (R (R Z1655 u80 80) u92 92) u95 95) 96) u128 128)
  have u88 := (R (R u96 (R (R (R Z1657 u80 80) u92 92) u95 95) 96) u128 128)
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have u83 := (R u88 (R u84 (R u82 Z997 82) 84) 88)
  have u68 := (R u88 (R u84 (R u82 Z1008 82) 84) 88)
  have u116 := (R u88 (R u84 (R u82 Z1009 82) 84) 88)
  have u24 := (R u88 Z1182 88)
  have u87 := (R u96 (R u88 (R u84 Z1213 84) 88) 96)
  have u72 := (R u96 (R u88 (R u84 Z1225 84) 88) 96)
  have u120 := (R u96 (R u88 (R u84 Z1226 84) 88) 96)
  have u30 := (R u94 Z1500 94)
  have good : Claims4 f s2571127 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z2354,Z3995,(R (R u1 Z18 1) u2 2)⟩,⟨(R u79 Z658 79),Z2755,Z4122,(R u79 Z658 79)⟩,⟨(R u63 Z1568 63),Z3318,(R u63 Z1568 63),(R u63 Z1568 63)⟩,⟨Z2089,Z3784,Z2089,Z2089⟩⟩,⟨⟨(R u65 Z238 65),Z2452,(R Z4032 u87 87),(R u65 Z238 65)⟩,⟨(R u18 (R u1 Z838 1) 18),(R (R Z2938 u59 59) u61 61),(R Z4145 u120 120),(R u18 (R u1 Z838 1) 18)⟩,⟨Z1766,Z3539,Z1766,Z1766⟩,⟨(R u98 Z2160 98),Z3848,(R u98 Z2160 98),(R u98 Z2160 98)⟩⟩,⟨⟨(R u65 Z446 65),(R u34 (R u18 Z2557 18) 34),Z4054,(R u65 Z446 65)⟩,⟨(R (R Z1154 u24 24) u55 55),Z2997,Z4166,(R (R Z1154 u24 24) u55 55)⟩,⟨Z1898,Z3637,Z1898,Z1898⟩,⟨Z2229,Z3884,Z2229,Z2229⟩⟩,⟨⟨(R u79 Z555 79),(R Z2671 u20 20),(R Z4104 u103 103),(R u79 Z555 79)⟩,⟨(R Z1367 u59 59),(R (R Z3200 u30 30) u61 61),(R Z1367 u59 59),(R Z1367 u59 59)⟩,⟨Z2013,Z3722,Z2013,Z2013⟩,⟨Z2320,(R Z3917 u72 72),Z2320,Z2320⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z2382,(R Z4017 u87 87),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨(R Z669 u78 78),Z2787,Z4128,(R Z669 u78 78)⟩,⟨(R u34 (R u1 Z1668 1) 34),Z3333,(R u34 (R u1 Z1668 1) 34),(R u34 (R u1 Z1668 1) 34)⟩,⟨Z2106,Z3791,Z2106,Z2106⟩⟩,⟨⟨Z316,Z2459,(R Z4038 u103 103),Z316⟩,⟨Z935,(R (R Z2959 u123 123) u125 125),(R Z4154 u120 120),Z935⟩,⟨(R (R Z1795 u97 97) u103 103),Z3575,(R (R Z1795 u97 97) u103 103),(R (R Z1795 u97 97) u103 103)⟩,⟨(R Z2191 u59 59),Z3860,(R Z2191 u59 59),(R Z2191 u59 59)⟩⟩,⟨⟨(R (R (R Z510 u66 66) u78 78) u90 90),(R (R Z2615 u55 55) u59 59),Z4060,(R (R (R Z510 u66 66) u78 78) u90 90)⟩,⟨Z1247,Z3086,Z1247,Z1247⟩,⟨(R u34 Z1910 34),Z3652,(R u34 Z1910 34),(R u34 Z1910 34)⟩,⟨(R u76 Z2253 76),(R (R Z3900 u72 72) u87 87),(R u76 Z2253 76),(R u76 Z2253 76)⟩⟩,⟨⟨(R (R (R u76 (R Z612 u68 68) 76) u80 80) u92 92),(R (R Z2726 u55 55) u61 61),(R Z4109 u103 103),(R (R (R u76 (R Z612 u68 68) 76) u80 80) u92 92)⟩,⟨Z1398,(R u63 Z3236 63),Z1398,Z1398⟩,⟨Z2021,Z3739,Z2021,Z2021⟩,⟨(R Z2328 u125 125),(R (R Z3949 u78 78) u103 103),(R Z2328 u125 125),(R Z2328 u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u63 Z2394 63),(R Z4023 u87 87),(R u65 Z127 65)⟩,⟨(R (R u79 Z772 79) u80 80),(R Z2880 u55 55),Z4132,(R (R u79 Z772 79) u80 80)⟩,⟨(R u98 Z1736 98),Z3341,(R u98 Z1736 98),(R u98 Z1736 98)⟩,⟨(R u34 Z2134 34),Z3826,(R u34 Z2134 34),(R u34 Z2134 34)⟩⟩,⟨⟨(R Z377 u24 24),Z2511,Z4044,(R Z377 u24 24)⟩,⟨Z1027,Z2965,(R Z4158 u120 120),Z1027⟩,⟨(R u98 Z1827 98),Z3594,(R u98 Z1827 98),(R u98 Z1827 98)⟩,⟨(R Z2217 u123 123),Z3873,(R Z2217 u123 123),(R Z2217 u123 123)⟩⟩,⟨⟨(R (R Z533 u12 12) u15 15),(R (R Z2641 u116 116) u123 123),Z4064,(R (R Z533 u12 12) u15 15)⟩,⟨(R (R Z1282 u81 81) u90 90),(R (R (R Z3118 u116 116) u123 123) u128 128),(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,⟨(R u98 Z1937 98),Z3684,(R u98 Z1937 98),(R u98 Z1937 98)⟩,⟨(R u76 Z2269 76),(R Z3907 u72 72),(R u76 Z2269 76),(R u76 Z2269 76)⟩⟩,⟨⟨Z618,Z2733,(R Z4113 u103 103),Z618⟩,⟨(R (R Z1471 u30 30) u61 61),(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2064,Z3758,Z2064,Z2064⟩,⟨Z2332,(R Z3955 u78 78),Z2332,Z2332⟩⟩⟩,⟨⟨⟨(R u65 Z231 65),(R u127 (R u79 Z2424 79) 127),(R Z4028 u87 87),(R u65 Z231 65)⟩,⟨(R (R u79 Z776 79) u95 95),Z2922,(R Z4138 u112 112),(R (R u79 Z776 79) u95 95)⟩,⟨Z1751,Z3495,Z1751,Z1751⟩,⟨(R u98 Z2152 98),Z3830,(R u98 Z2152 98),(R u98 Z2152 98)⟩⟩,⟨⟨(R u1 Z423 1),(R (R (R Z2537 u81 81) u97 97) u114 114),Z4048,(R u1 Z423 1)⟩,⟨Z1069,Z2978,(R Z4162 u120 120),Z1069⟩,⟨Z1867,Z3620,Z1867,Z1867⟩,⟨(R Z2222 u123 123),Z3880,(R Z2222 u123 123),(R Z2222 u123 123)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z2652,Z4093,(R u79 (R u76 Z545 76) 79)⟩,⟨Z1341,(R (R (R Z3123 u92 92) u116 116) u128 128),Z1341,Z1341⟩,⟨(R Z1979 u55 55),Z3706,(R Z1979 u55 55),(R Z1979 u55 55)⟩,⟨(R Z2297 u61 61),(R Z3913 u72 72),(R Z2297 u61 61),(R Z2297 u61 61)⟩⟩,⟨⟨Z637,(R Z2750 u125 125),Z4118,Z637⟩,⟨(R (R Z1499 u95 95) u125 125),(R u63 Z3269 63),(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩,⟨Z2077,Z3763,Z2077,Z2077⟩,⟨Z2342,(R Z3959 u78 78),Z2342,Z2342⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z2361,Z4005,(R u65 Z24 65)⟩,⟨(R u79 Z659 79),Z2757,Z4123,(R u79 Z659 79)⟩,⟨(R u63 Z1571 63),Z3325,(R u63 Z1571 63),(R u63 Z1571 63)⟩,⟨Z2093,Z3786,Z2093,Z2093⟩⟩,⟨⟨(R u65 Z239 65),Z2456,(R Z4033 u87 87),(R u65 Z239 65)⟩,⟨(R u18 (R u1 Z840 1) 18),Z2947,Z4147,(R u18 (R u1 Z840 1) 18)⟩,⟨Z1770,Z3540,Z1770,Z1770⟩,⟨(R u98 Z2161 98),Z3854,(R u98 Z2161 98),(R u98 Z2161 98)⟩⟩,⟨⟨(R u65 Z447 65),(R u34 (R u18 Z2560 18) 34),Z4055,(R u65 Z447 65)⟩,⟨(R Z1155 u55 55),(R (R Z3016 u90 90) u114 114),Z4167,(R Z1155 u55 55)⟩,⟨(R (R Z1900 u97 97) u103 103),Z3639,(R (R Z1900 u97 97) u103 103),(R (R Z1900 u97 97) u103 103)⟩,⟨Z2235,Z3885,Z2235,Z2235⟩⟩,⟨⟨(R u79 Z556 79),Z2700,(R (R Z4105 u103 103) u112 112),(R u79 Z556 79)⟩,⟨(R (R (R Z1390 u92 92) u95 95) u123 123),(R (R Z3201 u30 30) u61 61),(R (R (R Z1390 u92 92) u95 95) u123 123),(R (R (R Z1390 u92 92) u95 95) u123 123)⟩,⟨Z2016,Z3733,Z2016,Z2016⟩,⟨(R Z2323 u125 125),(R (R Z3943 u78 78) u87 87),(R Z2323 u125 125),(R Z2323 u125 125)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u63 Z2385 63),(R Z4018 u87 87),(R u1 Z99 1)⟩,⟨Z680,(R (R (R Z2805 u86 86) u114 114) u120 120),(R Z4129 u120 120),Z680⟩,⟨(R u34 (R u1 Z1669 1) 34),Z3335,(R u34 (R u1 Z1669 1) 34),(R u34 (R u1 Z1669 1) 34)⟩,⟨(R Z2115 u97 97),Z3799,(R Z2115 u97 97),(R Z2115 u97 97)⟩⟩,⟨⟨Z319,Z2460,Z4039,Z319⟩,⟨Z937,(R (R Z2960 u123 123) u125 125),Z4155,Z937⟩,⟨Z1799,Z3579,Z1799,Z1799⟩,⟨(R Z2193 u59 59),Z3861,(R Z2193 u59 59),(R Z2193 u59 59)⟩⟩,⟨⟨Z512,(R (R Z2616 u55 55) u59 59),(R Z4061 u120 120),Z512⟩,⟨Z1248,(R Z3092 u59 59),Z1248,Z1248⟩,⟨(R u34 Z1916 34),Z3661,(R u34 Z1916 34),(R u34 Z1916 34)⟩,⟨Z2257,(R Z3901 u72 72),Z2257,Z2257⟩⟩,⟨⟨(R (R (R u76 Z614 76) u80 80) u92 92),Z2727,(R (R Z4110 u103 103) u120 120),(R (R (R u76 Z614 76) u80 80) u92 92)⟩,⟨Z1464,(R u63 Z3246 63),Z1464,Z1464⟩,⟨Z2025,Z3745,Z2025,Z2025⟩,⟨Z2329,(R Z3950 u78 78),Z2329,Z2329⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R u63 Z2396 63),(R Z4024 u87 87),(R u65 Z129 65)⟩,⟨(R (R (R u79 Z773 79) u80 80) u95 95),(R (R Z2883 u24 24) u55 55),(R Z4135 u112 112),(R (R (R u79 Z773 79) u80 80) u95 95)⟩,⟨(R u98 Z1739 98),Z3397,(R u98 Z1739 98),(R u98 Z1739 98)⟩,⟨(R u98 Z2145 98),Z3827,(R u98 Z2145 98),(R u98 Z2145 98)⟩⟩,⟨⟨Z406,Z2512,Z4045,Z406⟩,⟨Z1037,Z2966,Z4159,Z1037⟩,⟨Z1852,Z3595,Z1852,Z1852⟩,⟨(R Z2219 u123 123),Z3874,(R Z2219 u123 123),(R Z2219 u123 123)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R (R (R Z2642 u83 83) u116 116) u123 123),(R Z4079 u103 103),(R u79 (R u76 Z539 76) 79)⟩,⟨(R (R Z1285 u81 81) u90 90),(R (R (R (R Z3119 u92 92) u116 116) u123 123) u128 128),(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,⟨(R u98 Z1948 98),Z3686,(R u98 Z1948 98),(R u98 Z1948 98)⟩,⟨Z2276,(R Z3908 u72 72),Z2276,Z2276⟩⟩,⟨⟨Z624,Z2738,Z4114,Z624⟩,⟨(R Z1473 u61 61),(R u63 Z3265 63),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨Z2065,Z3759,Z2065,Z2065⟩,⟨Z2333,(R Z3956 u78 78),Z2333,Z2333⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),(R u127 (R u79 Z2427 79) 127),(R Z4029 u87 87),(R u65 Z232 65)⟩,⟨Z792,Z2932,(R Z4139 u112 112),Z792⟩,⟨Z1763,Z3496,Z1763,Z1763⟩,⟨(R u98 Z2154 98),Z3831,(R u98 Z2154 98),(R u98 Z2154 98)⟩⟩,⟨⟨(R u65 Z434 65),(R (R (R Z2538 u81 81) u97 97) u114 114),Z4049,(R u65 Z434 65)⟩,⟨(R (R (R Z1070 u81 81) u86 86) u87 87),Z2990,(R Z4163 u120 120),(R (R (R Z1070 u81 81) u86 86) u87 87)⟩,⟨Z1877,Z3632,Z1877,Z1877⟩,⟨Z2223,Z3881,Z2223,Z2223⟩⟩,⟨⟨(R u79 Z550 79),Z2653,(R Z4095 u120 120),(R u79 Z550 79)⟩,⟨Z1358,Z3194,Z1358,Z1358⟩,⟨(R Z1982 u55 55),Z3716,(R Z1982 u55 55),(R Z1982 u55 55)⟩,⟨(R Z2299 u61 61),(R (R Z3914 u72 72) u120 120),(R Z2299 u61 61),(R Z2299 u61 61)⟩⟩,⟨⟨Z638,(R Z2751 u125 125),Z4119,Z638⟩,⟨(R u96 (R u94 Z1530 94) 96),(R u63 Z3270 63),(R u96 (R u94 Z1530 94) 96),(R u96 (R u94 Z1530 94) 96)⟩,⟨Z2080,Z3765,Z2080,Z2080⟩,⟨Z2343,(R Z3960 u78 78),Z2343,Z2343⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2363,Z4007,(R u65 Z25 65)⟩,⟨(R u79 Z660 79),Z2767,(R Z4124 u112 112),(R u79 Z660 79)⟩,⟨(R u34 (R u1 Z1663 1) 34),Z3327,(R u34 (R u1 Z1663 1) 34),(R u34 (R u1 Z1663 1) 34)⟩,⟨Z2096,Z3787,Z2096,Z2096⟩⟩,⟨⟨Z300,Z2457,Z4034,Z300⟩,⟨(R (R u18 (R Z900 u2 2) 18) u20 20),Z2948,Z4149,(R (R u18 (R Z900 u2 2) 18) u20 20)⟩,⟨Z1792,Z3542,Z1792,Z1792⟩,⟨(R u98 Z2163 98),Z3858,(R u98 Z2163 98),(R u98 Z2163 98)⟩⟩,⟨⟨(R u65 Z449 65),(R u34 (R u18 Z2561 18) 34),(R Z4056 u112 112),(R u65 Z449 65)⟩,⟨Z1235,(R (R Z3017 u90 90) u114 114),Z1235,Z1235⟩,⟨(R (R Z1901 u97 97) u103 103),Z3641,(R (R Z1901 u97 97) u103 103),(R (R Z1901 u97 97) u103 103)⟩,⟨Z2240,Z3886,Z2240,Z2240⟩⟩,⟨⟨(R u79 Z557 79),Z2710,(R Z4106 u103 103),(R u79 Z557 79)⟩,⟨(R (R (R (R Z1392 u83 83) u92 92) u95 95) u123 123),(R Z3203 u30 30),(R (R (R (R Z1392 u83 83) u92 92) u95 95) u123 123),(R (R (R (R Z1392 u83 83) u92 92) u95 95) u123 123)⟩,⟨Z2019,Z3735,Z2019,Z2019⟩,⟨(R Z2325 u125 125),(R Z3944 u78 78),(R Z2325 u125 125),(R Z2325 u125 125)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u63 Z2388 63),(R Z4020 u87 87),(R u1 Z101 1)⟩,⟨(R u79 Z761 79),(R u127 Z2843 127),Z4130,(R u79 Z761 79)⟩,⟨(R u34 (R Z1729 u2 2) 34),Z3337,(R u34 (R Z1729 u2 2) 34),(R u34 (R Z1729 u2 2) 34)⟩,⟨Z2117,Z3803,Z2117,Z2117⟩⟩,⟨⟨(R (R (R Z349 u72 72) u87 87) u103 103),Z2488,Z4040,(R (R (R Z349 u72 72) u87 87) u103 103)⟩,⟨Z1023,(R (R Z2961 u123 123) u125 125),Z4156,Z1023⟩,⟨(R u34 Z1802 34),Z3591,(R u34 Z1802 34),(R u34 Z1802 34)⟩,⟨(R Z2195 u59 59),Z3866,(R Z2195 u59 59),(R Z2195 u59 59)⟩⟩,⟨⟨Z528,(R (R Z2619 u55 55) u59 59),Z4062,Z528⟩,⟨Z1277,(R Z3094 u59 59),Z1277,Z1277⟩,⟨(R u34 Z1922 34),Z3680,(R u34 Z1922 34),(R u34 Z1922 34)⟩,⟨(R u76 Z2259 76),(R Z3902 u72 72),(R u76 Z2259 76),(R u76 Z2259 76)⟩⟩,⟨⟨(R (R (R u76 (R Z616 u68 68) 76) u80 80) u92 92),Z2729,(R Z4111 u103 103),(R (R (R u76 (R Z616 u68 68) 76) u80 80) u92 92)⟩,⟨(R (R Z1469 u30 30) u61 61),(R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2028,Z3749,Z2028,Z2028⟩,⟨Z2330,(R Z3951 u78 78),Z2330,Z2330⟩⟩⟩,⟨⟨⟨Z194,(R u63 Z2399 63),(R (R Z4025 u87 87) u112 112),Z194⟩,⟨(R (R (R u79 Z774 79) u80 80) u95 95),(R (R Z2884 u24 24) u55 55),(R Z4136 u112 112),(R (R (R u79 Z774 79) u80 80) u95 95)⟩,⟨(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z3422,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114)⟩,⟨(R u98 Z2148 98),Z3828,(R u98 Z2148 98),(R u98 Z2148 98)⟩⟩,⟨⟨(R u1 Z417 1),Z2513,(R Z4046 u120 120),(R u1 Z417 1)⟩,⟨Z1038,Z2969,Z4160,Z1038⟩,⟨Z1854,Z3596,Z1854,Z1854⟩,⟨(R Z2220 u123 123),Z3875,(R Z2220 u123 123),(R Z2220 u123 123)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R (R (R Z2644 u83 83) u116 116) u123 123),Z4081,(R u79 (R u76 Z543 76) 79)⟩,⟨(R u18 Z1290 18),(R (R (R Z3120 u92 92) u123 123) u128 128),(R u18 Z1290 18),(R u18 Z1290 18)⟩,⟨Z1959,Z3697,Z1959,Z1959⟩,⟨Z2281,(R (R Z3909 u72 72) u112 112),Z2281,Z2281⟩⟩,⟨⟨Z626,(R Z2747 u125 125),(R Z4115 u112 112),Z626⟩,⟨(R u94 Z1478 94),(R u63 Z3266 63),(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨Z2070,Z3761,Z2070,Z2070⟩,⟨Z2339,(R (R Z3957 u78 78) u120 120),Z2339,Z2339⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z2446,(R (R Z4030 u87 87) u120 120),(R u65 Z233 65)⟩,⟨(R u18 (R u1 Z833 1) 18),(R (R Z2934 u59 59) u61 61),(R Z4140 u112 112),(R u18 (R u1 Z833 1) 18)⟩,⟨Z1764,Z3536,Z1764,Z1764⟩,⟨(R u98 Z2157 98),Z3835,(R u98 Z2157 98),(R u98 Z2157 98)⟩⟩,⟨⟨(R u65 Z437 65),(R (R (R Z2539 u81 81) u97 97) u114 114),Z4051,(R u65 Z437 65)⟩,⟨(R (R Z1151 u24 24) u55 55),Z2992,(R Z4164 u120 120),(R (R Z1151 u24 24) u55 55)⟩,⟨Z1886,Z3633,Z1886,Z1886⟩,⟨Z2224,Z3882,Z2224,Z2224⟩⟩,⟨⟨(R u79 Z551 79),Z2655,Z4097,(R u79 Z551 79)⟩,⟨(R Z1363 u59 59),(R Z3198 u61 61),(R Z1363 u59 59),(R Z1363 u59 59)⟩,⟨(R Z1983 u55 55),Z3718,(R Z1983 u55 55),(R Z1983 u55 55)⟩,⟨(R Z2300 u61 61),(R Z3915 u72 72),(R Z2300 u61 61),(R Z2300 u61 61)⟩⟩,⟨⟨(R u79 Z656 79),(R Z2752 u125 125),(R Z4120 u120 120),(R u79 Z656 79)⟩,⟨(R u94 (R (R (R Z1551 u78 78) u86 86) u90 90) 94),(R u63 Z3272 63),(R u94 (R (R (R Z1551 u78 78) u86 86) u90 90) 94),(R u94 (R (R (R Z1551 u78 78) u86 86) u90 90) 94)⟩,⟨Z2083,Z3773,Z2083,Z2083⟩,⟨Z2344,(R Z3981 u87 87),Z2344,Z2344⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z2381 u78 78) u112 112),(R Z4009 u120 120),(R u65 Z28 65)⟩,⟨Z664,Z2768,Z4127,Z664⟩,⟨(R u34 (R u1 Z1666 1) 34),Z3328,(R u34 (R u1 Z1666 1) 34),(R u34 (R u1 Z1666 1) 34)⟩,⟨Z2102,Z3789,Z2102,Z2102⟩⟩,⟨⟨Z310,Z2458,Z4036,Z310⟩,⟨Z934,Z2958,Z4153,Z934⟩,⟨(R (R Z1794 u97 97) u103 103),Z3543,(R (R Z1794 u97 97) u103 103),(R (R Z1794 u97 97) u103 103)⟩,⟨Z2170,Z3859,Z2170,Z2170⟩⟩,⟨⟨(R u65 Z450 65),Z2604,Z4059,(R u65 Z450 65)⟩,⟨Z1236,Z3071,Z1236,Z1236⟩,⟨Z1905,Z3644,Z1905,Z1905⟩,⟨Z2252,(R (R Z3896 u72 72) u78 78),Z2252,Z2252⟩⟩,⟨⟨Z558,(R (R Z2722 u55 55) u61 61),(R Z4108 u103 103),Z558⟩,⟨(R (R (R Z1393 u83 83) u95 95) u123 123),(R (R Z3224 u125 125) u128 128),(R (R (R Z1393 u83 83) u95 95) u123 123),(R (R (R Z1393 u83 83) u95 95) u123 123)⟩,⟨Z2020,Z3738,Z2020,Z2020⟩,⟨(R Z2326 u125 125),(R Z3945 u78 78),(R Z2326 u125 125),(R Z2326 u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u63 Z2390 63),(R (R Z4022 u87 87) u103 103),(R u65 Z125 65)⟩,⟨(R (R (R u79 Z771 79) u80 80) u95 95),(R (R (R Z2855 u87 87) u103 103) u120 120),Z4131,(R (R (R u79 Z771 79) u80 80) u95 95)⟩,⟨(R u98 Z1735 98),Z3339,(R u98 Z1735 98),(R u98 Z1735 98)⟩,⟨(R u34 Z2122 34),Z3823,(R u34 Z2122 34),(R u34 Z2122 34)⟩⟩,⟨⟨Z358,Z2499,(R Z4041 u112 112),Z358⟩,⟨Z1025,(R (R Z2964 u123 123) u125 125),Z4157,Z1025⟩,⟨Z1824,Z3593,Z1824,Z1824⟩,⟨(R Z2196 u59 59),Z3868,(R Z2196 u59 59),(R Z2196 u59 59)⟩⟩,⟨⟨Z532,(R (R Z2620 u55 55) u59 59),Z4063,Z532⟩,⟨Z1280,(R Z3096 u59 59),Z1280,Z1280⟩,⟨(R u98 Z1936 98),Z3683,(R u98 Z1936 98),(R u98 Z1936 98)⟩,⟨(R u76 Z2265 76),(R (R Z3906 u72 72) u103 103),(R u76 Z2265 76),(R u76 Z2265 76)⟩⟩,⟨⟨(R (R (R u76 (R Z617 u68 68) 76) u80 80) u92 92),Z2732,(R Z4112 u103 103),(R (R (R u76 (R Z617 u68 68) 76) u80 80) u92 92)⟩,⟨(R (R Z1470 u30 30) u61 61),(R u127 Z3260 127),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2031,Z3756,Z2031,Z2031⟩,⟨Z2331,(R (R Z3952 u78 78) u112 112),Z2331,Z2331⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),(R u127 Z2420 127),(R Z4026 u87 87),(R u1 Z207 1)⟩,⟨(R (R (R u79 Z775 79) u80 80) u95 95),Z2912,(R (R Z4137 u112 112) u120 120),(R (R (R u79 Z775 79) u80 80) u95 95)⟩,⟨Z1746,Z3488,Z1746,Z1746⟩,⟨(R u98 Z2151 98),Z3829,(R u98 Z2151 98),(R u98 Z2151 98)⟩⟩,⟨⟨(R u1 Z421 1),Z2525,Z4047,(R u1 Z421 1)⟩,⟨Z1039,Z2977,Z4161,Z1039⟩,⟨Z1866,Z3613,Z1866,Z1866⟩,⟨(R Z2221 u123 123),Z3877,(R Z2221 u123 123),(R Z2221 u123 123)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R (R (R Z2645 u83 83) u116 116) u123 123),(R Z4085 u112 112),(R u79 (R u76 Z544 76) 79)⟩,⟨(R u18 Z1303 18),(R (R (R (R Z3122 u92 92) u116 116) u123 123) u128 128),(R u18 Z1303 18),(R u18 Z1303 18)⟩,⟨Z1962,Z3703,Z1962,Z1962⟩,⟨Z2294,(R Z3912 u72 72),Z2294,Z2294⟩⟩,⟨⟨Z628,(R Z2748 u125 125),Z4116,Z628⟩,⟨(R u94 Z1481 94),(R u63 Z3267 63),(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨Z2076,Z3762,Z2076,Z2076⟩,⟨Z2341,(R Z3958 u78 78),Z2341,Z2341⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),Z2450,(R Z4031 u87 87),(R u65 Z237 65)⟩,⟨(R u18 (R u1 Z836 1) 18),(R (R Z2935 u59 59) u61 61),Z4143,(R u18 (R u1 Z836 1) 18)⟩,⟨Z1765,Z3538,Z1765,Z1765⟩,⟨(R u98 Z2158 98),Z3837,(R u98 Z2158 98),(R u98 Z2158 98)⟩⟩,⟨⟨(R u65 Z443 65),(R u34 (R u18 Z2551 18) 34),(R Z4053 u103 103),(R u65 Z443 65)⟩,⟨(R (R Z1153 u24 24) u55 55),Z2994,Z4165,(R (R Z1153 u24 24) u55 55)⟩,⟨Z1888,Z3635,Z1888,Z1888⟩,⟨Z2228,Z3883,Z2228,Z2228⟩⟩,⟨⟨Z554,Z2664,(R Z4103 u103 103),Z554⟩,⟨(R Z1366 u59 59),(R (R Z3199 u30 30) u61 61),(R Z1366 u59 59),(R Z1366 u59 59)⟩,⟨(R Z1984 u55 55),Z3719,(R Z1984 u55 55),(R Z1984 u55 55)⟩,⟨(R Z2302 u61 61),(R Z3916 u72 72),(R Z2302 u61 61),(R Z2302 u61 61)⟩⟩,⟨⟨(R u79 Z657 79),Z2753,Z4121,(R u79 Z657 79)⟩,⟨(R u63 Z1566 63),Z3317,(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨Z2088,Z3774,Z2088,Z2088⟩,⟨Z2345,Z3985,Z2345,Z2345⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2571127 ok2571127)
