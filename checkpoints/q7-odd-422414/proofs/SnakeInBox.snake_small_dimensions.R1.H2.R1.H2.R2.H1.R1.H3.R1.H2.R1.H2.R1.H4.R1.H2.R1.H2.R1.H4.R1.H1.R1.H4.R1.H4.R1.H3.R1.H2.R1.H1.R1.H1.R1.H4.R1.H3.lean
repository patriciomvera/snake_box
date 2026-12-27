import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1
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
private def s2577931 : Store4 := (node (node (node (node (node (lf 155655) (lf 106115288719541) (lf 64329148424243) (lf 155655)) (node (lf 50031738740763) (lf 106115288670369) (lf 8657969249) (lf 50031738740763)) (node (lf 30239724199943) (lf 6241820693) (lf 105563317338136) (lf 30239724199943)) (node (lf 35737416622097) (lf 123709622460577) (lf 117660227125306) (lf 35737416622097))) (node (node (lf 1171471) (lf 67623924949035) (lf 2040023) (lf 1171471)) (node (lf 87971601793174) (lf 5436416009) (lf 3309863) (lf 87971601793174)) (node (lf 15637749927) (lf 66526963769369) (lf 113260167282716) (lf 15637749927)) (node (lf 106114751733905) (lf 13282160193960348811304) (lf 133053792796736) (lf 106114751733905))) (node (node (lf 114910844690577) (lf 35738221977629) (lf 16712114361) (lf 114910844690577)) (node (lf 35736342732825) (lf 13960339598) (lf 3309923) (lf 35736342732825)) (node (lf 102266259734699) (lf 14765744282) (lf 119857371365406) (lf 102266259734699)) (node (lf 133053122248883) (lf 16175177963) (lf 133054732320846) (lf 133053122248883))) (node (node (lf 118209782210711) (lf 4362592315) (lf 15839494332) (lf 118209782210711)) (node (lf 123708011454623) (lf 132505178595473) (lf 105562780467216) (lf 123708011454623)) (node (lf 61026049810471) (lf 6510338127) (lf 131953073193006) (lf 61026049810471)) (node (lf 279253966913945622) (lf 1974385) (lf 128657893703776) (lf 279253966913945622)))) (node (node (node (lf 4765048839) (lf 136902151184567) (lf 549502933931802674) (lf 4765048839)) (node (lf 120409073901723) (lf 106115489988768) (lf 3162371) (lf 120409073901723)) (node (lf 100617059377319) (lf 423386749323493398) (lf 119856968712216) (lf 100617059377319)) (node (lf 62126769446953) (lf 123709555343520) (lf 128655343566906) (lf 62126769446953))) (node (node (lf 43433863667727) (lf 4501284809600976371738) (lf 1990839) (lf 43433863667727)) (node (lf 1318945) (lf 50033081278475) (lf 3277117) (lf 1318945)) (node (lf 15637881001) (lf 136354476007638) (lf 126454307012636) (lf 15637881001)) (node (lf 1466419) (lf 131957033582760) (lf 1785946) (lf 1466419))) (node (node (lf 1812111379) (lf 106115557187757) (lf 8255332443) (lf 1812111379)) (node (lf 53330676293661) (lf 1712209) (lf 3285391) (lf 53330676293661)) (node (lf 4094009387) (lf 53332555817037) (lf 131951999451166) (lf 4094009387)) (node (lf 4094107701) (lf 131957302050988) (lf 126458199326806) (lf 4094107701))) (node (node (lf 1253401) (lf 4228341815) (lf 1056863) (lf 1253401)) (node (lf 123708011454621) (lf 131956429430928) (lf 119856431841296) (lf 123708011454621)) (node (lf 4058562945234340462606) (lf 6376087583) (lf 1490998) (lf 4058562945234340462606)) (node (lf 12416639155) (lf 4722875450107926020144) (lf 128658296356966) (lf 12416639155)))) (node (node (node (lf 11275468937) (lf 136902151184565) (lf 2007157) (lf 11275468937)) (node (lf 1286173) (lf 56630687948871) (lf 3350935) (lf 1286173)) (node (lf 126456052383911) (lf 1777753) (lf 131951596797976) (lf 126456052383911)) (node (lf 132503030849709) (lf 57731273252903) (lf 1572928) (lf 132503030849709))) (node (node (lf 113811198828687) (lf 102816351084699) (lf 1117025763931635894) (lf 113811198828687)) (node (lf 53328528793629) (lf 1695823) (lf 3293509) (lf 53328528793629)) (node (lf 58827831877675) (lf 67626206978131) (lf 136349911810076) (lf 58827831877675)) (node (lf 63225878470707) (lf 61030076604459) (lf 1966192) (lf 63225878470707))) (node (node (lf 12080873621) (lf 12685107373) (lf 8255135803) (lf 12080873621)) (node (lf 53330676293649) (lf 62128917192781) (lf 3219847) (lf 53330676293649)) (node (lf 11611234445) (lf 53332555702301) (lf 102266258800686) (lf 11611234445)) (node (lf 12685090997) (lf 7584210991) (lf 136353804124246) (lf 12685090997))) (node (node (lf 7969822190145161576584) (lf 4228309023) (lf 1007679) (lf 7969822190145161576584)) (node (lf 8264866511433774596240) (lf 50033618214931) (lf 131951059927056) (lf 8264866511433774596240)) (node (lf 792729753094504590) (lf 1843297) (lf 123157516910646) (lf 792729753094504590)) (node (lf 1515577) (lf 132506990739664) (lf 131957099724906) (lf 1515577)))) (node (node (node (lf 15944059559947) (lf 9150449853405433594008) (lf 16712114357) (lf 15944059559947)) (node (lf 1302559) (lf 5436416071) (lf 3260709) (lf 1302559)) (node (lf 7046832169) (lf 66526963769431) (lf 100066027552796) (lf 7046832169)) (node (lf 132503030849681) (lf 15638257831) (lf 123158187999296) (lf 132503030849681))) (node (node (lf 1187857) (lf 102816283967642) (lf 576527280542384184) (lf 1187857)) (node (lf 35736342749201) (lf 4058707078566841499662) (lf 3162451) (lf 35736342749201)) (node (lf 102816082665643) (lf 4501428942933745811482) (lf 105563719991326) (lf 102816082665643)) (node (lf 133603213615283) (lf 1933547) (lf 123159127523406) (lf 133603213615283))) (node (node (lf 47832447000599) (lf 106115557073053) (lf 15906611389) (lf 47832447000599)) (node (lf 88521357598865) (lf 53331750363153) (lf 86871082516496) (lf 88521357598865)) (node (lf 12684992653) (lf 15101304989) (lf 117659421818926) (lf 12684992653)) (node (lf 16443154581) (lf 7449927759) (lf 131956025983066) (lf 16443154581))) (node (node (lf 50029859676187) (lf 4722659250934311682080) (lf 576527829895462974) (lf 50029859676187)) (node (lf 1482925) (lf 5704933397) (lf 86871619387416) (lf 1482925)) (node (lf 96218677297294) (lf 4722803383716452892704) (lf 136351656640566) (lf 96218677297294)) (node (lf 66524279136281) (lf 1085497268139327664) (lf 136355548954736) (lf 66524279136281))))) (node (node (node (node (lf 141838208024582) (lf 101717107974297) (lf 67627683307571) (lf 141838208024582)) (node (lf 102815008792731) (lf 869298094524989600) (lf 8657969217) (lf 102815008792731)) (node (lf 56628540203047) (lf 1761367) (lf 1245208) (lf 56628540203047)) (node (lf 62126769446959) (lf 123709823844560) (lf 119859250413626) (lf 62126769446959))) (node (node (lf 25840603766799) (lf 4501284810151336230954) (lf 2039991) (lf 25840603766799)) (node (lf 87971601793166) (lf 7047159881) (lf 3326247) (lf 87971601793166)) (node (lf 12416589993) (lf 136904298930391) (lf 117658213859356) (lf 12416589993)) (node (lf 132504104607913) (lf 136905372803303) (lf 136352327729216) (lf 132504104607913))) (node (node (lf 6493974569610265067656) (lf 35738221912093) (lf 16712016057) (lf 6493974569610265067656)) (node (lf 53328528777241) (lf 13960339598) (lf 3211625) (lf 53328528777241)) (node (lf 128654538801323) (lf 1794202) (lf 123155906297886) (lf 128654538801323)) (node (lf 4094074931) (lf 132507057873069) (lf 136353267253326) (lf 4094074931))) (node (node (lf 100066162573463) (lf 4362592311) (lf 134156258083004) (lf 100066162573463)) (node (lf 106113677893785) (lf 132506252353681) (lf 1179664) (lf 106113677893785)) (node (lf 4058562945784431853606) (lf 6510338079) (lf 136351119769646) (lf 4058562945784431853606)) (node (lf 279253966913847318) (lf 62129856716849) (lf 131956428636256) (lf 279253966913847318)))) (node (node (node (lf 2582715319200744800263) (lf 101717107875993) (lf 549502383035138098) (lf 2582715319200744800263)) (node (lf 102265185861787) (lf 106115221553312) (lf 3195139) (lf 102265185861787)) (node (lf 127005338443943) (lf 423386199232135190) (lf 123155503644696) (lf 127005338443943)) (node (lf 62126769446929) (lf 63229100089443) (lf 131953878499386) (lf 62126769446929))) (node (node (lf 96217938927759) (lf 103916399648939) (lf 1892567) (lf 96217938927759)) (node (lf 18144022470681) (lf 58829174300683) (lf 3350935) (lf 18144022470681)) (node (lf 15637749897) (lf 123159866687640) (lf 128653330300956) (lf 15637749897)) (node (lf 32439284441139) (lf 136355080093864) (lf 1835104) (lf 32439284441139))) (node (node (lf 5570453523) (lf 106115557187741) (lf 8255332411) (lf 5570453523)) (node (lf 35736342700049) (lf 62128917192783) (lf 3309941) (lf 35736342700049)) (node (lf 4094042157) (lf 53332555816989) (lf 133051511095326) (lf 4094042157)) (node (lf 12416622771) (lf 7584211051) (lf 128657222615126) (lf 12416622771))) (node (node (lf 3246879176145877778452) (lf 4228341807) (lf 1056831) (lf 3246879176145877778452)) (node (lf 106113677861009) (lf 50033618231379) (lf 123154966773776) (lf 106113677861009)) (node (lf 97318524510375) (lf 6376054863) (lf 113261912113206) (lf 97318524510375)) (node (lf 101717107859607) (lf 4722875450107657584688) (lf 131956831289446) (lf 101717107859607)))) (node (node (node (lf 11275534473) (lf 106115288604825) (lf 1675403390463148084) (lf 11275534473)) (node (lf 121506840682651) (lf 47834057990151) (lf 3178773) (lf 121506840682651)) (node (lf 1384489) (lf 53332287348821) (lf 133051108442136) (lf 1384489)) (node (lf 106114751783081) (lf 495453140528414790) (lf 113262583201856) (lf 106114751783081))) (node (node (lf 95668115996815) (lf 103366643826858) (lf 2039929) (lf 95668115996815)) (node (lf 18144022437905) (lf 61028331806791) (lf 3342661) (lf 18144022437905)) (node (lf 58827831894059) (lf 4501428942933745877066) (lf 95668115193886) (lf 58827831894059)) (node (lf 63225610002451) (lf 4501501009324950700106) (lf 1982578) (lf 63225610002451))) (node (node (lf 1237015) (lf 12685107357) (lf 16443613405) (lf 1237015)) (node (lf 88521357631641) (lf 53331750395921) (lf 3277185) (lf 88521357631641)) (node (lf 15906218155) (lf 15101305051) (lf 105564793733166) (lf 15906218155)) (node (lf 16443187381) (lf 7449960551) (lf 123159932829786) (lf 16443187381))) (node (node (lf 7969822190145161560200) (lf 4228243487) (lf 909407) (lf 7969822190145161560200)) (node (lf 160532187676712) (lf 63227757748243) (lf 133050571571216) (lf 160532187676712)) (node (lf 96768768688294) (lf 3579091739248066953248) (lf 126456051843126) (lf 96768768688294)) (node (lf 31339772813337) (lf 132506990739632) (lf 133056611369066) (lf 31339772813337)))) (node (node (node (lf 24740957921293) (lf 9150418326558640242840) (lf 136355885498548) (lf 24740957921293)) (node (lf 88521357615255) (lf 5973286983) (lf 3309861) (lf 88521357615255)) (node (lf 7046897705) (lf 53332287348761) (lf 102265050841116) (lf 7046897705)) (node (lf 106114751766673) (lf 15571148966) (lf 126456722931776) (lf 106114751766673))) (node (node (lf 114908697059465) (lf 1548349) (lf 576527280542253112) (lf 114908697059465)) (node (lf 53328528793617) (lf 4058707078566841466894) (lf 3277139) (lf 53328528793617)) (node (lf 129204361732267) (lf 4501428942383386017818) (lf 1294366) (lf 129204361732267)) (node (lf 133603213631667) (lf 15839617194) (lf 126457662455886) (lf 133603213631667))) (node (node (lf 47832447049751) (lf 12953559213) (lf 16376496348) (lf 47832447049751)) (node (lf 106113677910169) (lf 62128917192721) (lf 95667175669776) (lf 106113677910169)) (node (lf 15906349229) (lf 123160135155868) (lf 123156980039726) (lf 15906349229)) (node (lf 9002857885867424759956) (lf 7449927727) (lf 133055537627226) (lf 9002857885867424759956))) (node (node (lf 50031738724379) (lf 4722659250934043246624) (lf 8658034801) (lf 50031738724379)) (node (lf 12081004712) (lf 6241853525) (lf 95667712540696) (lf 12081004712)) (node (lf 1450033) (lf 123709890961617) (lf 105565599039546) (lf 1450033)) (node (lf 66524816023605) (lf 1990771) (lf 136355683172466) (lf 66524816023605))))) (node (node (node (node (lf 2617319431) (lf 106115288719529) (lf 549502933931933778) (lf 2617319431)) (node (lf 120407194837147) (lf 106115490054320) (lf 8657838145) (lf 120407194837147)) (node (lf 10847144907794660253702) (lf 423386749323591750) (lf 113259898847256) (lf 10847144907794660253702)) (node (lf 62125695688721) (lf 123709823844512) (lf 123157785346106) (lf 62125695688721))) (node (node (lf 43432789811215) (lf 4501284810151336230938) (lf 1990887) (lf 43432789811215)) (node (lf 87971601760398) (lf 50033081294923) (lf 3162419) (lf 87971601760398)) (node (lf 11879653513) (lf 123709622509721) (lf 119857237147676) (lf 11879653513)) (node (lf 132504104607889) (lf 132506789404841) (lf 1687630) (lf 132504104607889))) (node (node (lf 7674638256168252850316) (lf 11658617006051033448476) (lf 1121530463204868280) (lf 7674638256168252850316)) (node (lf 35736342732817) (lf 13960339598) (lf 3309929) (lf 35736342732817)) (node (lf 128655344107691) (lf 1810525) (lf 126454441230366) (lf 128655344107691)) (node (lf 3557187605) (lf 15906726061) (lf 119861129461846) (lf 3557187605))) (node (node (lf 117659959230615) (lf 4362592303) (lf 1056891) (lf 117659959230615)) (node (lf 123705863938201) (lf 123159329751184) (lf 113259361976336) (lf 123705863938201)) (node (lf 4058562945784431853582) (lf 6376087639) (lf 102266795671606) (lf 4058562945784431853582)) (node (lf 279253416822489110) (lf 4722875450107926216784) (lf 133055940280416) (lf 279253416822489110)))) (node (node (node (lf 13745036271623) (lf 136901614297241) (lf 16443662515) (lf 13745036271623)) (node (lf 119857371906203) (lf 178126521466952) (lf 3285391) (lf 119857371906203)) (node (lf 127005875364007) (lf 14564384919) (lf 126454038577176) (lf 127005875364007)) (node (lf 106114751783085) (lf 194620672491619) (lf 133053390143546) (lf 106114751783085))) (node (node (lf 113810124972175) (lf 103916399648923) (lf 1892535) (lf 113810124972175)) (node (lf 18144022470673) (lf 6241755211) (lf 3178821) (lf 18144022470673)) (node (lf 1400875) (lf 136354476007576) (lf 131951865233436) (lf 1400875)) (node (lf 63225610018867) (lf 136355549880488) (lf 1884262) (lf 63225610018867))) (node (node (lf 10182981059645553156114) (lf 12953559227) (lf 8255266907) (lf 10182981059645553156114)) (node (lf 53328528744465) (lf 53331750412305) (lf 3342709) (lf 53328528744465)) (node (lf 11879686315) (lf 51133398229021) (lf 136350046027806) (lf 11879686315)) (node (lf 12685058227) (lf 7584211047) (lf 131955757547606) (lf 12685058227))) (node (node (lf 3246879176145877778440) (lf 4228341791) (lf 1007727) (lf 3246879176145877778440)) (node (lf 123708011454617) (lf 63227757764691) (lf 126453501706256) (lf 123708011454617)) (node (lf 97318524510351) (lf 6376054815) (lf 117659958689846) (lf 97318524510351)) (node (lf 12416639143) (lf 132507057856689) (lf 133056342933606) (lf 12416639143)))) (node (node (node (lf 2885902347) (lf 136902151184553) (lf 16712114419) (lf 2885902347)) (node (lf 121508719730843) (lf 56630687883271) (lf 3178789) (lf 121508719730843)) (node (lf 3288670247) (lf 66526426882133) (lf 136349643374616) (lf 3288670247)) (node (lf 106114751783057) (lf 495453140528185382) (lf 117660629778496) (lf 106114751783057))) (node (node (lf 113260302041231) (lf 103366643826842) (lf 66528305946681) (lf 113260302041231)) (node (lf 35736342749209) (lf 61028197556295) (lf 3162439) (lf 35736342749209)) (node (lf 58827026554891) (lf 3468402267056396386330) (lf 100066161770526) (lf 58827026554891)) (node (lf 11289920815357093109778) (lf 4501501009324950503466) (lf 2031736) (lf 11289920815357093109778))) (node (node (lf 30238650343447) (lf 106115557138589) (lf 16443613373) (lf 30238650343447)) (node (lf 106113677910173) (lf 62127843418129) (lf 83572547584016) (lf 106113677910173)) (node (lf 12685025453) (lf 123709890977949) (lf 1425454) (lf 12685025453)) (node (lf 12685058197) (lf 7449960527) (lf 126458467762266) (lf 12685058197))) (node (node (lf 1269787) (lf 1581121) (lf 909375) (lf 1269787)) (node (lf 1417385) (lf 12470512453668838203410) (lf 136349106503696) (lf 1417385)) (node (lf 96768768688270) (lf 4722803383716721393696) (lf 128655075131446) (lf 96768768688270)) (node (lf 66524816023607) (lf 132506990543024) (lf 136355146301546) (lf 66524816023607)))) (node (node (node (lf 95118293082253) (lf 9150449853405433495704) (lf 2040051) (lf 95118293082253)) (node (lf 88521357615247) (lf 7047028807) (lf 3326245) (lf 88521357615247)) (node (lf 11879653543) (lf 66526426882121) (lf 105563585773596) (lf 11879653543)) (node (lf 132504104607917) (lf 1908841) (lf 128655746220096) (lf 132504104607917))) (node (node (lf 97317584773263) (lf 35738222026805) (lf 544999333566283832) (lf 97317584773263)) (node (lf 53330676293663) (lf 4058707078016750108686) (lf 3318163) (lf 53330676293663)) (node (lf 129205167038635) (lf 1802459) (lf 113260301500446) (lf 129205167038635)) (node (lf 102266796671155) (lf 1925290) (lf 128656685744206) (lf 102266796671155))) (node (node (lf 100615985504407) (lf 12953559197) (lf 16376496316) (lf 100615985504407)) (node (lf 123705863954585) (lf 132506252353743) (lf 100065222246416) (lf 123705863954585)) (node (lf 8707709976289488486540) (lf 6510338139) (lf 126455514972206) (lf 8707709976289488486540)) (node (lf 1499191) (lf 7449731119) (lf 136354072559706) (lf 1499191))) (node (node (lf 32437673615379) (lf 106115557171377) (lf 8658034785) (lf 32437673615379)) (node (lf 1368103) (lf 7852466261) (lf 100065759117336) (lf 1368103)) (node (lf 35737416622125) (lf 123709890961569) (lf 1523770) (lf 35737416622125)) (node (lf 66524816023593) (lf 67627817787475) (lf 66524816023593) (lf 66524816023593))))) (node (node (node (node (lf 4764803079) (lf 106115288719513) (lf 549502933931933746) (lf 4764803079)) (node (lf 120409073885339) (lf 106115490054304) (lf 14167680478939081080896) (lf 120409073885339)) (node (lf 10847144912192706764806) (lf 423386749323591702) (lf 117657945423896) (lf 10847144912192706764806)) (node (lf 62126769446957) (lf 123709823778976) (lf 126456320278586) (lf 62126769446957))) (node (node (lf 43433863553039) (lf 4501284810151336165402) (lf 1990871) (lf 43433863553039)) (node (lf 87421510402190) (lf 58829979639883) (lf 3277107) (lf 87421510402190)) (node (lf 15637815465) (lf 136904298930329) (lf 123155772080156) (lf 15637815465)) (node (lf 8855234388183685070992) (lf 136905372803241) (lf 1753174) (lf 8855234388183685070992))) (node (node (lf 7674638256168252833928) (lf 106115557187765) (lf 8255332459) (lf 7674638256168252833928)) (node (lf 53328528777233) (lf 1695886) (lf 3162479) (lf 53328528777233)) (node (lf 128655344124075) (lf 53332555817045) (lf 128653464518686) (lf 128655344124075)) (node (lf 7852171315) (lf 16175177901) (lf 123159664394326) (lf 7852171315))) (node (node (lf 117659959279767) (lf 4362592287) (lf 1056879) (lf 117659959279767)) (node (lf 106113677893777) (lf 131955422773392) (lf 117657408552976) (lf 106113677893777)) (node (lf 4058562945784431820814) (lf 6376087631) (lf 105565330604086) (lf 4058562945784431820814)) (node (lf 101717107957927) (lf 4722875450107926216752) (lf 136354475212896) (lf 101717107957927)))) (node (node (node (lf 40133852274697) (lf 106115288703129) (lf 16376553650) (lf 40133852274697)) (node (lf 119859250954395) (lf 47834058006599) (lf 3326211) (lf 119859250954395)) (node (lf 100067236446375) (lf 14497276054) (lf 128653061865496) (lf 100067236446375)) (node (lf 97318524526737) (lf 1892455) (lf 136351925076026) (lf 97318524526737))) (node (node (lf 113811198713999) (lf 103916399583387) (lf 1761463) (lf 113811198713999)) (node (lf 35736342749213) (lf 6241787981) (lf 3260741) (lf 35736342749213)) (node (lf 58827026571307) (lf 1794139) (lf 133051376877596) (lf 58827026571307)) (node (lf 32439284424723) (lf 1925227) (lf 1917034) (lf 32439284424723))) (node (node (lf 10470228117) (lf 12685107381) (lf 8255266875) (lf 10470228117)) (node (lf 53330676293657) (lf 62127843434513) (lf 3187075) (lf 53330676293657)) (node (lf 12684992683) (lf 53332555767837) (lf 100067235512366) (lf 12684992683)) (node (lf 16443154611) (lf 7584211023) (lf 133055269191766) (lf 16443154611))) (node (node (lf 7969822186296669536392) (lf 4228309039) (lf 1007711) (lf 7969822186296669536392)) (node (lf 123708011454609) (lf 63228026216531) (lf 128652524994576) (lf 123708011454609)) (node (lf 96218744414351) (lf 6375989279) (lf 119858981978166) (lf 96218744414351)) (node (lf 828762948696850582) (lf 132507057660081) (lf 136354877866086) (lf 828762948696850582)))) (node (node (node (lf 2730307288387953983499) (lf 136902151184537) (lf 16443662517) (lf 2730307288387953983499)) (node (lf 121508719730837) (lf 12027736546106405347334) (lf 3195173) (lf 121508719730837)) (node (lf 3825541159) (lf 53332287348809) (lf 86871887822876) (lf 3825541159)) (node (lf 132504104607919) (lf 495452590436827174) (lf 119859653066816) (lf 132504104607919))) (node (node (lf 113261375783055) (lf 103366643761306) (lf 576527280542384216) (lf 113261375783055)) (node (lf 53328528793625) (lf 4058707078566841499718) (lf 3293511) (lf 53328528793625)) (node (lf 58827831861259) (lf 4501428942933745877018) (lf 102265185058846) (lf 58827831861259)) (node (lf 102816619602099) (lf 4501501008774590709802) (lf 119860592590926) (lf 102816619602099))) (node (node (lf 47830836387863) (lf 12953559221) (lf 16443482301) (lf 47830836387863)) (node (lf 123705863954589) (lf 62128917192777) (lf 85771570872336) (lf 123705863954589)) (node (lf 15906250925) (lf 14832853149) (lf 113261375242286) (lf 15906250925)) (node (lf 16443220149) (lf 7449960495) (lf 128657491050586) (lf 16443220149))) (node (node (lf 32437673631771) (lf 4722659250934311747616) (lf 778303) (lf 32437673631771)) (node (lf 1482921) (lf 6241820755) (lf 85772107743256) (lf 1482921)) (node (lf 96768768655502) (lf 4722803383716721328160) (lf 131953610063926) (lf 96768768655502)) (node (lf 31339772715033) (lf 132506722107568) (lf 133057014022256) (lf 31339772715033)))) (node (node (node (lf 11544002701) (lf 1531963) (lf 2040039) (lf 11544002701)) (node (lf 87421577519247) (lf 7047094345) (lf 3211559) (lf 87421577519247)) (node (lf 12416524455) (lf 66526426882073) (lf 1277980) (lf 12416524455)) (node (lf 132503030833297) (lf 66528037642343) (lf 131954281152576) (lf 132503030833297))) (node (node (lf 114909770817679) (lf 35738222026781) (lf 576527279736946744) (lf 114909770817679)) (node (lf 18143888220177) (lf 1704143) (lf 3162467) (lf 18143888220177)) (node (lf 129205167055019) (lf 14765744282) (lf 117658348077086) (lf 129205167055019)) (node (lf 1089973376620331187) (lf 1941613) (lf 131955220676686) (lf 1089973376620331187))) (node (node (lf 118208171548823) (lf 12684992669) (lf 16376365244) (lf 118208171548823)) (node (lf 106113677910161) (lf 123709085573265) (lf 102264245534736) (lf 106113677910161)) (node (lf 1433647) (lf 6510338135) (lf 128654538260526) (lf 1433647)) (node (lf 279253966913945638) (lf 110620845065368920025317422) (lf 126458870415456) (lf 279253966913945638))) (node (node (lf 32437673615371) (lf 106115557105825) (lf 8658034753) (lf 32437673615371)) (node (lf 30239724216359) (lf 7852499029) (lf 102264782405656) (lf 30239724216359)) (node (lf 26941189365777) (lf 123709890896033) (lf 113262180548666) (lf 26941189365777)) (node (lf 66524816023577) (lf 67627817787443) (lf 66524816023577) (lf 66524816023577))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x17f61e683cf0b75 0x15762f583d10ab9 0x15741e683db0ac1 0x17fe01181648abb) (w 0x18062ef839f0bcd 0x153a301c0810b09 0xde2302c26504c6 0x114423c460786c6)) (q (w 0x152416d84d88c13 0x98c0fa81de8c17 0x183e08181628c1b 0x9ea0ddc1bb0465) (w 0xd2c29646118306 0x3341bc46138bb2 0x9c429c461585b6 0x113c2c146178ace))) (q (q (w 0x98c2b24619889a 0xf4c2f5461b84c2 0x4cc0b2461d8796 0x2f405c84ea8c3f) (w 0x188e18c83788c43 0x58a252c4cf0949 0xe7c21f41638306 0x189e0e581bc8c4b)) (q (w 0x18a60a7815308b9 0xfc2315c0e10149 0xf041dc43f18782 0x18be10780fa8c5b) (w 0x28a318c05f0149 0x68c14546338062 0x150c24285388c6b 0x18e61b183768c6f)))) (q (q (q (w 0x165a31dc2690a6d 0x16a231ec5d3090a 0xa2231fc57d010e 0x190612d846102ae) (w 0x5ca317c2130c5d 0xc42ad4643821a 0x9b429c46458b72 0x634144464784c2)) (q (w 0x15e2325c25b0c93 0x19362b8856d0632 0x15c42cc81f50bcd 0x19460c680fa8c9f) (w 0x18bc137818d0aa1 0x123425346538aca 0xa32246c499036a 0x96c1444655895a))) (q (q (w 0x83c109865301f6 0x3cc248849c8ca7 0x127613185348923 0x8ca32bc1930ca1) (w 0x19661248285029a 0x16a232dc24d0469 0x4fc0b9465d8112 0x154e13785528cbf)) (q (w 0x1644330c2630ad1 0x19960cb82848cc7 0xcda333c35f06ed 0xb742d2466985de) (w 0x150c23e854c8cd7 0x11ec24085e68cdb 0x15c423e85788cdf 0x96c0ce82888ce3))))) (q (q (q (q (w 0x75404b80508ce7 0x162422885d680a3 0xf342d840978c32 0x9b42a841d58b5a) (w 0x9ac29b46758a66 0x168233ac67504e6 0x9ea33bc59705de 0x11f42f7467984ce)) (q (w 0x9cc0b3467b8bbe 0x19fe1d583f28cfb 0x1a061e983cd0be1 0x1a0e084819302ed) (w 0x161c2a280770a51 0x178c23e85f88d0b 0x6dc119466f8cde 0xf5c2b04687848e))) (q (q (w 0xf2c2af46898be2 0x158a2afc68907a2 0x17822acc5590632 0xa22344c55b07ae) (w 0x110410c821b0246 0x1640f1468b83a6 0x87407b82188d1b 0x3d407c821a8433)) (q (w 0x1a3e18f843a843b 0x282348c1b10449 0x8ca069c05f01a6 0x8d2349c12d0352) (w 0x5a234ac1cb03a2 0x1a5e23b84730266 0x8d411c814f0285 0x122626784888d33)))) (q (q (q (w 0x1a6e0798003092a 0x174209ac12f026a 0x172234ec5ef0856 0x1a7634e841f0842) (w 0x78a34fc1a903c9 0x5340a246a183f2 0x9ea351c17902ee 0x4cc2b146a582f6)) (q (w 0x7e421d46a78b1e 0x1aae08181688d53 0x9ea172c2e507e9 0x40c0ef46ad83ea) (w 0x1ac611f82768d5f 0x1ace1df860107cd 0x1ad61cf82db07d5 0x14ea35bc3c108b5))) (q (q (w 0x14e21b1c5ab06c6 0x10842da46b983ea 0x15b235ec5a70d77 0x169a35fc4230842) (w 0x7d42da46c1885e 0xefc1f446c38b22 0x16ac1ae85a88d8b 0x1b260c281648d8f)) (q (w 0x1b2e2d583610b49 0xf140a046cd858e 0x2240a0c3bd0772 0x1b1c36580310686) (w 0x18a2365c3630d9a 0x1b4607c86cf8836 0x782369c10302cd 0x1b5e0fc86d580aa)))))) (q (q (q (q (q (w 0x1a5a36cc1b103c1 0x1b440a146978206 0x8dc12781c08da3 0x5d236ec6990db7) (w 0x44236fc14f02aa 0x1b860ba8179023a 0xa12350c6a10a15 0xfbc1e446e3840a)) (q (w 0x1b9611d827887df 0x224213842f0db9 0xd8c36586c70afa 0x1a6407c81c08dbb) (w 0x10bc0a381430112 0x1a5c2d64699884e 0x10bc2b4842b0042 0x57c36386990dba))) (q (q (w 0x1b2c1b186cd0b5e 0x133c25c46978b4e 0x1a6601885548973 0x1a5c2d583610b4a) (w 0x16aa1b1c6cd06c6 0x7821b1c36306be 0x164285469780b2 0x1b2e126845e8d8f)) (q (w 0xb0a366c353067d 0x35c1c346dd8062 0x10260d884088dcf 0xb1a374c39f07cd) (w 0xb0204fc343013e 0xb1a160c2df005a 0xb7415f46eb8062 0x15a408185ac8ddb)))) (q (q (q (w 0x840b3842f0856 0x1bb42d88185058e 0xb0427186eb0aaa 0x11cc2d483650b4e) (w 0x74414442c188ee 0x3e40d384738516 0x122425646ef81ee 0x1a6a244c28d0006)) (q (w 0x1692256c1ab035e 0x86a378c5a906ce 0x1bce14482870246 0x8da1f5c39f07d5) (w 0x27c16046f58492 0xb0616d8378813f 0x137237bc35308bd 0x3ca37cc54f0046))) (q (q (w 0xffe0e383ff091a 0xdd2237c46f060d 0x1144334448d868a 0x1bee23f82768cd3) (w 0x11e237ec0890469 0x104421b46ff8906 0x68c1f94701873a 0xe8e1d183f68e07)) (q (w 0x1222382c0e3050d 0xce2175c2f105d6 0x1c1e22682a700f2 0x8ca1dbc2a7076d) (w 0xde2384c1cf03ae 0xc8421f470b859a 0x4c023470d873e 0x1c461ee84788e1f))))) (q (q (q (q (w 0x292389c55d08f1 0xb2c1f2471581b2 0x1c5e02d830887cb 0xa1a38cc32106e9) (w 0x12cc146471b84ba 0x153e138854e8967 0x10fa36ac2710da9 0xa4415b471d83f2)) (q (w 0x1c8616482be8e3f 0xa22354c31f0d51 0x3b414347238346 0x1c9e0d182848e4b) (w 0xcda394c0570611 0x12041f2472b8102 0xc16148830487cb 0x104c25884bd0995))) (q (q (w 0x12c414644cb851a 0xe7c23d84368963 0x1cbe01282ba8e5b 0x15421c9c2910725) (w 0x153c299455184d2 0x153e11d82848a67 0xb0230ac4810c29 0x81c32942c18902)) (q (w 0x1cc613481e48ca7 0x782399c2710dad 0xd7c184473584e2 0x1ce61ae83368e6f) (w 0x1c32397c36f0e5d 0x123c001470d88fa 0xe2458002891f 0x3ca245c49501e5)))) (q (q (q (w 0x12640794495892e 0x3ce24d80f2892f 0xf7a146c4af0519 0x134c24343df898e) (w 0x126626784be890f 0xf7a24dc4cf0969 0x134400143df899e 0x125626884948007)) (q (w 0xa3224bc4c9092d 0x12f425b428d8992 0x12c625e84b0895f 0x123a251c4ab0945) (w 0xdb438b448f8956 0x12d61b286688957 0x12de18e83150961 0x12f61e982a70e3d))) (q (q (w 0x8d225fc44d08f1 0xa9c19d44c7811a 0x133e02d87348993 0x11e2268c3d5097d) (w 0x56c1e444d387aa 0x964144466988be 0x1a9635283f48e2f 0x153a38fc24d08c1)) (q (w 0x11bc23c454f83e2 0xe2c202473b80ae 0x5ec11d8288880b 0x1cfe03d83368e7b) (w 0xc1a1c9c3d30725 0xa1a3a0c31f00ae 0x112423c47438c5e 0x125426183a08e8b))))))) (q (q (q (q (q (q (w 0xc1617783048987 0xb1a3a3c44708f1 0x112c23c47498042 0xa1c0aa81a68e97) (w 0x924144474d8516 0x19a422d474f833a 0x1d460eb84608cd3 0x8d20ebc1d70835)) (q (w 0xcca3a9c0750352 0x75c23047558892 0x69414441d788b6 0x15662ac83788eaf) (w 0x1c123acc3fd0e59 0x106a382c24d0c5e 0x1284082475b839e 0x1d7616583788943))) (q (q (w 0x8d23afc24d046d 0x7340e04761810e 0x1b6e36d82388ec7 0x1ce143805100e5) (w 0xa123b2c2cb06ed 0x6941fa47678412 0x1064127845e8ed3 0x1db60e082328ed7)) (q (w 0x11723b7c2c907ed 0x9241424771878e 0x1dd61e2845c8ee7 0x61e0c381890921) (w 0x8ca0c4c24d0e85 0x8241434743849a 0x1de60e681bc8eef 0x1c0a3bdc0d50511)))) (q (q (q (w 0xd1419e4703874a 0x1dfe08e810e8efb 0x15c3c0c2ef060d 0x1e161a583388f07) (w 0x1cc225ac07b0969 0xd4c1c147878362 0x1e2e0ab845c8f13 0x15d23c6c02d0149)) (q (w 0xf542b5478f889a 0x4b40b247918aea 0x1e560c182788f27 0x1f603e807f091d) (w 0x5ca247c0890685 0x94c23047978732 0x1e6e0cc81748f33 0x5ca3cec1cd08bd))) (q (q (w 0x6e4119479f828a 0x1e8e09f83bc8f43 0x6843d2c2130515 0x1ea610782868f4f) (w 0x66c38b47ab84aa 0x95612a82868e2f 0x15e23d6c48508f1 0x1afe190831b0d7e)) (q (w 0x1c3a3d7c02f02ed 0x1182023c0470256 0x442387c15502ae 0x5541fa47b18242) (w 0x1ed615383388f67 0xb0a3dbc0c70a2d 0x73c0e047b98066 0x3d40c8867e8f77))))) (q (q (q (q (w 0xe5e1c583968f7b 0x1efe2c281330bc1 0x137a3e0c35b08bd 0x6743b947c3830a) (w 0x2141ab83408f8b 0x1f1e08185de8683 0x1a6a3e4c3650b51 0x136200cc0190036)) (q (w 0x139200dc0270052 0x6e00d853d0046 0x159a34dc2cb09c9 0x14d22a9c6050aa6) (w 0x15c2302c27304de 0x12043ae47c78f8e 0x1f3602d83068f97 0x166429c80bb09c1))) (q (q (w 0xf0e1e183ba8f9f 0x1e1623b84710f09 0x1f461df83450e3d 0x1f4e0b9814f0289) (w 0x1f562b482690af9 0x154231dc63b0a69 0x11c419c455184de 0x1f5e153833988ee)) (q (w 0x15a2329c2690ca5 0xbbc39c47d984e2 0x1f6e3ec853a8e73 0x3ec124828901b6) (w 0x1f76109820f040e 0x15a43efc26f0aa9 0x9c413685648fc3 0x1f9610385688fc7)))) (q (q (q (w 0x1f8c31d80db0ca6 0x15a2329c2070fba 0xa9c3c247dd84d2 0x84c10786508f0b) (w 0x181429946518ca6 0x81c32887e08a67 0x19463f1863a8c0b 0x127630b82670939)) (q (w 0x8ca30bc41b08b9 0x99c2c8465383d2 0x1fa630287e78a76 0xdda1f2c39f07c9) (w 0xc642ca47eb859a 0xeec0ad82328b2b 0x16423f6c13d03d2 0x74411946058c0a))) (q (q (w 0x48c08f81728fdf 0x9441e286168fe3 0x188e16686228fe7 0x7023fac2510ed9) (w 0x1ef23fbc2350396 0xf141dd47f9878e 0x16aa3fec13b0ff7 0x2a406e85a70c46)) (q (w 0x16d427180a1085e 0x29c01586990b4a 0x9943f4847708d6 0x1562311c20d0c0a) (w 0x2a4217847708d6 0x155c06e855b059a 0x28406c84db0d32 0x181413287e9041a)))))) (q (q (q (q (q (w 0xd2c3f540d98c46 0x1fa406c80a68aaf 0x36630282630ad2 0x1fa406c805d0ad1) (w 0x1fba06cc60504c6 0x198430245598396 0xb3416d85be8c47 0x1a6606e80a48cc3)) (q (w 0x162c2c386b509bd 0x98423a846b0b1e 0x43434c85ab0466 0x5ec0c8818f03ce) (w 0x18140ba81790dbe 0x1fa4311805d041a 0x16bc1a287d682f3 0x106c12887f308be))) (q (q (w 0x15f42d2865d0852 0x181413081790062 0x83410180d900ea 0x155206cc7e90c46) (w 0x364302817984ca 0x188c105820301f6 0x3ec21486ce81b3 0x188c101820d0416)) (q (w 0x1a6c1bc40d981b2 0x80e23b846b0582 0xaea105c4770581 0x11ac385420d859e) (w 0x9a42b3460588ee 0x185230dc61b0af6 0x10bc3ea46158642 0x1a6e1e083f28d33)))) (q (q (q (w 0x1ad60b9811f0221 0x5d4117c22f0511 0x138c1318591032a 0x1c2e34c80a30ad2) (w 0x1c2a3ebc02b09c5 0x1c2e3eb80a500c2 0x138c13180df0b21 0x1fa638580610ad2)) (q (w 0x36410cc4210431 0x108438c84f48fd7 0x135c1a5847708d6 0x13ac04484e90106) (w 0x1fac06f80e109aa 0x29c38580a901b2 0x10bc34c87d70fd2 0x86621782188e17))) (q (q (w 0x1c662ce82630ae9 0x11ac07085570b55 0x169428f80a908ee 0x15a22abc5a90dd6) (w 0x164413187e9885e 0x123c38585570fd7 0x35410c45578d32 0xa2210cc0d90aae)) (q (w 0x10bc331816d049a 0x16ac18683888aaf 0x1bac2d2878505ce 0x8bc2d7851f032e) (w 0x28c2d480750106 0x10bc3318557014a 0x1a6409f848f0432 0x1ad210cc70b0072))))) (q (q (q (q (w 0x1084215821b0326 0x10bc06c82190ab2 0x164210cc7eb0d32 0x22411b417982f2) (w 0x156c1378570845f 0x86421787e085cf 0x15dc1378560861b 0x158620a845c8aaf)) (q (w 0x137234cc41d0381 0xa1a35ac4db04de 0xa94175470b848e 0x4fc1e442a98552) (w 0x74c2ac82eb88ba 0x1ffe12380fa8fdf 0xa2c1438193031a 0x200e3f085911003))) (q (q (w 0x15a413185030c46 0x2016138853a8c47 0x28c144816d046d 0x1f8404186630496) (w 0x19410c8800900f 0x188c03487e10142 0x98c2c848018cc6 0x202e3d185ae9013)) (q (w 0x864401480d8fc2 0x188c03487e100ca 0x1692032c66304ea 0x18ac2d586eb0f0a) (w 0x117c34582868433 0xa9c19c8345049a 0x1f8410c80310b4a 0x198c03a862300d2)))) (q (q (q (w 0x16a4403851f101a 0x19603288010112 0x8662a182710ae1 0xce62bb82710a91) (w 0x1172311c2150515 0x198e0e9862b8792 0xa1a032c0650fb5 0xf0a345c2470fde)) (q (w 0x5143f847858276 0x60c37447e181ea 0x93414247ef87b6 0xf043a886b69003) (w 0x200e1b387448ea3 0x200239fc4510e7d 0xf0422e4807842a 0x191c12b8664901b))) (q (q (w 0x6c0b246478cea 0x18ec1008646901f 0x21c19f463b8a6e 0x191e09483ac867f) (w 0xb7c408c02f0585 0x163c18f84fe9027 0x205e36087d4902b 0x20662bc831f09f9)) (q (w 0x205c40dc31f0b69 0xa1a40bc503043e 0x108c2b4481d84ae 0x140a40bc269102e) (w 0xc7c285481b9036 0xc6c2f3481f8632 0x141a40fc81f0a2a 0xe52410c5c70642)))))))) (q (q (q (q (q (q (q (w 0x20842e843958522 0xd2c39f4821903e 0x63412d82848e7f 0x10bc2ca85a29047) (w 0x165630d85990846 0x15a402e801100e1 0x36c1458193032a 0x87c18885550b2a)) (q (w 0x364134826b04c2 0x6540084071902e 0xe1414580730326 0x155406e80d90b22) (w 0x9ac130831100e2 0x9b429d4071902e 0x6a038c07104d3 0x5da2cac2dd05c6))) (q (q (w 0x151a30dc1270242 0x77438c827101c2 0x1cde14887368e33 0x13221cbc291072d) (w 0xbbc405847708e2 0x16942b484290b66 0x1fac2d382630dd6 0x1fae03a865d0b22)) (q (w 0x150a40bc6eb0b49 0x188631084d901a2 0x11e2412c13f0e11 0xf5c30f482787ae) (w 0xfbe0ab83ee8c3f 0xd8a3f1c0650fc5 0xbc2aa409f813e 0x18603085a69053)))) (q (q (q (w 0x1eaa310c6210f9d 0x3ac3d347ab81c6 0x1f361b687cc8f4f 0x1c1a3e7c3650f01) (w 0xd9c25e470786ce 0xc161b38304897b 0x1fca3b2c4810ec9 0x11ec3f747f381f2)) (q (w 0x1a2e07c868a8fdf 0xcea3a0c36d0e81 0xd94199482b86ca 0x1e0e1b487828667) (w 0x200a394c36d0e51 0x11f41bc480387aa 0x20be1328610905b 0x1a921b6c36d0e75))) (q (q (w 0xd741ba46a588fe 0x1d961b087648e77 0xeda1b0c3610f95 0xd9c26843b787aa) (w 0x1f2e241882e89a3 0x1dca417c1530791 0x10343ad4773843a 0x20c610e82848eb7)) (q (w 0x1e7a419c26b0aa9 0x95c14248358212 0x3ec41cc201106f 0x20ee1e383c1106a) (w 0xeaa41ec1530289 0x20f40b9483f8846 0x21061008284907b 0x80407d484381f6))))) (q (q (q (q (w 0x43441f4845840a 0x211e1e083f4907f 0x1642424c3050b25 0x1d9c33f484b84c2) (w 0x1a0c0ba81530dbe 0x3ea3b3c177021a 0x212c3ee81ed106e 0x1f740bb86830ece)) (q (w 0x1d9e13585551096 0x20de42588390fb9 0x56c0b9883f07e5 0x20dc07d87dd029e) (w 0x20ec21687bc907f 0x3ec41f82850412 0x212c3ee821f106e 0x38441d82e4906f))) (q (q (w 0xac41b82050516 0x1d9c3ee821f0062 0xb9613585551096 0x7b43c2883d0cfd) (w 0x19d41028845085a 0x87c3ee884b05ca 0x53c32187bc8ecf 0x42433f464382b6)) (q (w 0xee40a247bd821a 0x1ef632187bd02e6 0xa143de83c11079 0x212c17286750ece) (w 0x3ea3dec21f0fba 0x190c3de81090c76 0x212c3ee8767050a 0x87c172867504da)))) (q (q (q (w 0x832172c7dd0846 0x108c3ee420d8522 0x80c33084f08c77 0x80e23b846b06f2) (w 0x1f72321c0c30a39 0x18942a24675885a 0x9b423585490a9a 0x189631d82e500e2)) (q (w 0x13ac322820d0b8d 0x84135847708ea 0x80e17280710406 0x80c2dd83610bbd) (w 0x18142f1420380e2 0x38410184f10b7e 0x1c401580310407 0x10bc0bb867505ca))) (q (q (w 0x212c14580a90fba 0x2112106c26d0a76 0x80a322c289029e 0xac01886450152) (w 0x10bc10681f10c4a 0x1f74038817702e6 0x80e33a884b05ca 0xb3c2a180ef09b1)) (q (w 0xa2c425420d8596 0x19163eb86de8c4b 0x1f7410181ed0c49 0xb3c36e85b883db) (w 0x212c06f80e109d6 0x1392312c2c903da 0x189416582db0dba 0xb240f6884b01be)))))) (q (q (q (q (q (w 0x19d621485f68c4b 0x178c27886dd0cc1 0x38417282c90c4a 0x18960f6884b01be) (w 0x212c07083790bc5 0x2a4235807105ca 0xb96312847703da 0x177c2dc83950b8d)) (q (w 0x10bc1bc84750c02 0x18ec038847708d6 0x1f74101810d01fa 0x7b442580e10152) (w 0x9a437582e50c4a 0x7b602e80a080e3 0x1c613580710aa9 0x1172101c0d50e35))) (q (q (w 0xb3c2dc426984fa 0xb3c40b426b89d6 0x1c4419819509c6 0xb96177882a84fb) (w 0x14ec130827d0b21 0xfac2da426184da 0x5ec23a846b0b5a 0x108c216826100e2)) (q (w 0x65c2d842618fba 0x98403888331096 0x98615383b480e3 0x15f206cc0d91001) (w 0x21140f581730272 0x15f20f5c19700e2 0x7ac400826d80e2 0x36403141eb832e)))) (q (q (q (w 0x18e0cb81eb0ca2 0x8ca06cc09301e1 0x5cc33281e783ce 0x1ffa0f5c1970fb6) (w 0x4240f5827d8492 0x7ae3ed819702e6 0x8ac13e810903dd 0x7ac09c88450cca)) (q (w 0x18e13687db00c6 0x7ae29d82730aa9 0x1a1a115c2730a75 0x7aa13ec0f90286) (w 0xd4c38f406380c6 0xe560d186e283d7 0x1dc21f5c2051001 0x3bc14344758836))) (q (q (w 0x5c60f3817088ef 0x102a0dbc1b701f5 0x5ac14241e78716 0x15d20b5c2470d0e) (w 0x125c25446018e32 0x1504138856e8953 0x8540c982848c4b 0xb3c13884dc8c77)) (q (w 0xce43288065041a 0x8ca106c49d00c6 0x3bc10c46dd8d32 0x194403282cb041a) (w 0x83624e80630672 0x1fca24ec0f90cc5 0x6ee124813d0376 0x185a328c41b0c55))))) (q (q (q (q (w 0x1362331c65102ae 0x10b42a246df830a 0xe1409280728dc7 0xa2a092c0ed0516) (w 0x1c6e109871981da 0x115e22b837d0889 0x8d2346c1f90d19 0xd4c1b14767849e)) (q (w 0x89e03882268f7b 0x169c08183970b49 0x10842d682bf0b66 0x107c1eb8569083a) (w 0xf041f785af0846 0x17a21cbc45d0aaa 0x14923eec3db07ae 0xe2c1c947ff80ee))) (q (q (w 0x187e038861e8727 0xe5e1428665072d 0x1c9c1cb841901f5 0x3ea1cbc285033a) (w 0xe5c393c25704b6 0x160c18285809057 0x1e02419c58d0b0e 0x15a42d985a900b6)) (q (w 0x108c188833d0b4e 0x115422c84450842 0x68c1cb853b07e6 0xd8c41583a7083a) (w 0x4cc1eb83b4906f 0x1084195483b889e 0x36c1f98455088a 0xe5c1d38623106e)))) (q (q (q (w 0x1592195c82b0346 0x1a4241bc07104de 0x2043ff46918896 0x11541c084448fff) (w 0x188c19583f307ee 0xe5c41581a3074e 0x8441e380fa8657 0xfca1cbc32b042a)) (q (w 0x110c220839704d2 0x93422e42698656 0x3f409681728657 0x16418d87ce872f) (w 0x112c2238588874f 0x16c02a85068887 0x159409985749057 0x211623e8478907f))) (q (q (w 0x147c2d5834b0b51 0x147c06384e29097 0x1ec0408516909b 0x13f402b856c909f) (w 0x154286456d9056 0x2dc275482b8206 0x1c40b248518166 0x8c081867c90a7)) (q (w 0x215626f85870a6e 0x214a42bc31f0f05 0x40c2f748538046 0xd8c23c48598af2) (w 0xf5c099885290b7 0x217602d81e290a7 0x89242fc0df0511 0x40c346422580e2))))))) (q (q (q (q (q (q (w 0x1026177840890c3 0x42431c2670a75 0xa9c2f4403b8076 0x219615d82b90522) (w 0x219e1ee83d70b79 0x1e6a434c1950511 0xf6415d479b8056 0xf043b4486b8522)) (q (w 0x1e003806c8ed3 0x1332436c0e10145 0x28a0c3c413030e 0xb8c1fa486f8056) (w 0x21ce038847890e3 0xeca42dc07110b5 0x65c14443b3854e 0x96410980fa90eb))) (q (q (w 0x38c3d582890516 0x21dc3d5865690ef 0x7340e5866490ef 0x21e62288872839b) (w 0x216a43dc44b10e5 0x1c4348485b8896 0x21f620a845e8d23 0x117a107c20f0e49)) (q (w 0x21fe142872583a6 0x3ea3d2c0db0f49 0xa9c41d48818422 0x11e02383f89077) (w 0x6c4111c0710445 0x220e108828687f3 0xe32413c071104d 0x15b429f44998932)))) (q (q (q (w 0x221e16e83f6910b 0x1172364c0230d91 0x104a444c1d303a2 0x222e21c843f05fa) (w 0x1d12446c4190c55 0x1d142e7488f80e2 0x187434085e89123 0x1a060fa82768c3b)) (q (w 0x912449c86308f1 0xcc423742458952 0xc443e644a986ea 0xf2c2ec489585de) (w 0xf541e585be912f 0x139416584f09133 0xf6c2dd46618cc2 0xc642fc489b87ba))) (q (q (w 0x22761bb837505b6 0xc0c2b6805909f1 0x4f609e83c2913f 0xf0e224844d0be5) (w 0x11e2450c05b0f9d 0x11242d948a38fba 0x1b4e1ed86d2914b 0x7f40fd824301e5)) (q (w 0x7ee0c1861104f2 0x7f62fc83c10be9 0x9e627883c109dd 0xb0239dc34b0e75) (w 0x7d430848a78632 0x22a622685e08c23 0x1a241e883c10bc5 0x1e4e3c982329157))))) (q (q (q (q (w 0x151a456c1430465 0xf442df48af8e8e 0x7d426e48b187ba 0xd5c19f48b389ea) (w 0x17ec22381fc867f 0x22d6132859083fb 0x8921ffc04b07fd 0x111c2ed48b780f6)) (q (w 0x17121e1c3c30bae 0x1d142d948919122 0x1a9c2fa48b98b52 0x184623f86108d4f) (w 0x135a45dc1030c19 0x11e245ec0c901a2 0xc6421f48bf8786 0x170a460c48503ea))) (q (q (w 0x1182461c56b03ea 0x32429048c586ae 0x1a7e34f8232918f 0x1472464c0b10a39) (w 0x112c2bd48cb8696 0x233e0a680fa919b 0x16ba468c0b10a35 0x23562be88d3889e)) (q (w 0x110c2c6844f0be5 0x235e0d180fa8be7 0x11d246cc24d0ca2 0x1d1c2f248db84b6) (w 0x113c2fa48dd8bc2 0x113c29b48df8b1e 0x2ec26b48e18a8e 0x95c31548e38162)))) (q (q (q (w 0x11342ee48e581f2 0x1b7c2a448e78bea 0x16bc413857c8dbf 0x1594227857491d3) (w 0x162c09985f091d7 0x1ea612b87a891db 0x6425682ab002d 0x3dc07c81a6802f)) (q (w 0x238c3db84d88033 0x1ede3e1858a8557 0x1f0e03288370aa9 0x152a41bc53301b6) (w 0x11442a048e38896 0x2b429348ef8a6e 0x23ce0d4874291e3 0x23d62ec82c109d1))) (q (q (w 0x163247bc19d0509 0x14022c6c44908a2 0x176a47cc0bd016e 0x16362c685830896) (w 0x23ee05e80cf09f1 0x23f628484490a25 0x23fe2b784510ac9 0x15c23c831b0951)) (q (w 0x2dc05884f68953 0x13e406185169203 0x69407849019202 0x17aa481c287050a) (w 0x24163ae87290522 0x163a3dac44d0f69 0x217a483c5dd0102 0x30c28f49098336)))))) (q (q (q (q (q (w 0x243600082f49217 0x243e05d80cd09f1 0x243c26c80b709a9 0x18d61028634921f) (w 0x13a2488c31b0a19 0x1482489c5b7004e 0x14b248ac5050186 0x8da48bc5110186)) (q (w 0x8ac23c49198106 0x1b8e1ed86e29237 0x1d5a48ec42d0ab9 0x1d742fb491f81ce) (w 0x1d7618d80b70b82 0x2412490c4110d1d 0x3c2482c31b016e 0xa140cd8157118a))) (q (q (w 0x3e446d48c5850e 0x248e225857c91b7 0x10b431685f31145 0x24960a085f29147) (w 0x57c451891d08f2 0x249e21687dc9147 0x228e214822b1145 0x3ec04382011205)) (q (w 0x9a446d81b7046a 0x1d641b64929849a 0x16ec2df84230b86 0x1d7418d842d120a) (w 0x22c423c88b10852 0x228c11584291252 0xb0a1b6c37100d2 0xa1c0d3803d0082)))) (q (q (q (w 0x1fcc07d82011082 0x19423aec24d0846 0x8ca3f9c24d04fa 0x231430b81e9105e) (w 0x1d7421187f301f2 0xdc40af892906da 0x228c214824d00d2 0xa1c049890283d3)) (q (w 0x3ec100827d0ea2 0x9a446d81b7046a 0x12a42d4436d849a 0x7a41b6842d0aba) (w 0xdc40af88a30852 0x7a605b80690456 0xdb62c3844f0bd1 0x1574254833f11e9))) (q (q (w 0x6840d180f1085a 0x228c1268801050e 0x57c18d81e9040a 0x2dc034822b06e2) (w 0x39e073871683d3 0x18aa38bc25b11ed 0x96c3ba47518f16 0x1236246845e8ebb)) (q (w 0x1b023aec41b0eb9 0x138a0f4c53b03d2 0x55c0d347758176 0x2c6058851e8f17) (w 0x9f23f9c15f0281 0x23163e280fb0c5a 0x643c584230c2d 0x20040af8429118a))))) (q (q (q (q (w 0x203a47ac8a3049a 0x17fc27848f78456 0xfa416487b89207 0xef409688f71206) (w 0x108c30b8663077e 0x68c214842d0aba 0x8ac0af88f501ee 0x228c126880102f6)) (q (w 0x1ee407585028f73 0x228c12681e9050e 0x1ee410385028f73 0x68c46241e983d2) (w 0x7a429d47b99002 0x228e439857c83d3 0x2316288831b0b99 0x148e27b831b0a45))) (q (q (w 0x14ea009c0130085 0x17c28140438062 0x227e0ee889e91eb 0x8a22a9c8370aa5) (w 0xdac435422980e2 0x12760e8849c86d7 0x156a39fc35d0e7d 0x9a446d48379156)) (q (w 0x1d7607c875c90d7 0x4921dbc44d076d 0x11ec37441258426 0x11d607c84748dd3) (w 0x209a204c4490811 0x9bc3694827889e 0x184613786108da7 0x2192455c47d0875)))) (q (q (q (w 0x98c356436586ca 0xdbe1b7871084c7 0x1e021afc35f1139 0x9bc0f246ad86ba) (w 0x79e22381e68e23 0x1d120fdc48303f5 0x9c442e435d86ba 0x1b6603886d88f03)) (q (w 0x1ed2374c3cd0dd1 0x8040b5436786ce 0x98e23f826282d7 0x7ea1b7c27306dd) (w 0x1a1c07d41fb84ca 0x1ed63f680fa8d0f 0x16c2124c2491211 0x140c27185b50c2a))) (q (q (w 0x8d40a681b70346 0x36c06f824d0ebe 0x55c46c461583d2 0x1fb6126827d0c2e) (w 0x2176274834b09ad 0x21961ba86130582 0x1fb431683711042 0x2a40af86150112)) (q (w 0x7a406d80df01aa 0x3ea30ac4231002 0x1ce42d9489d82a6 0xdc432e884b0b4e) (w 0xf1c432473980ea 0x2274119822f036e 0x80410486171042 0x37c06d8615040a))))))))) (q (q (q (q (q (q (q (q (w 0x7a41b880a901aa 0x6ec07d41e9849a 0x1ddc3f682050402 0x9340f482870512) (w 0x106c22f41bb82be 0x8262f988a283d3 0x18560af855f0376 0x1dde26f80cd09fd)) (q (w 0x18560dd87f30c29 0x15f42d983d110f5 0x17cc47447ed8b62 0x6ee0dd86150c5a) (w 0x17ce12b80191081 0x207230ac14d0285 0x10a40dd481d8402 0x3842d541bb885e))) (q (q (w 0x8ac457484b8376 0x1ed2432c84b0a96 0x1ed63dc82050402 0x151437483bf0771) (w 0x18b436f8549085a 0x6ec2a180ef10ca 0x1b8c214884b0a9a 0x6ec46e46e39096)) (q (w 0x54c46c83ea8dd3 0x93430b875f113a 0x21961a9833c87d7 0x212c11586e9117e) (w 0x1e0c19f85d28dd3 0x171c410850b01e2 0x1acc30b48af8bca 0x1ee40bd80190bc6)))) (q (q (q (w 0x57c45782071002 0x81e126884b0376 0x16e415f803f058d 0x208428587290522) (w 0x10b42ef820701d6 0xfe0dd85c70dc6 0x179401f874b0b09 0xfe425822b0376)) (q (w 0x13d4276875909e1 0x5ec400420789e6 0x4b444e8165040a 0x17dc1fe84368d67) (w 0x12ca1fec3e70bf2 0xbb41f484a305aa 0xe442f685eb020e 0x81c00483fd053a))) (q (q (w 0x41e02b8729060e 0xfa42ee82c90f11 0xc7c2fd81fd0892 0x5ec0b381070622) (w 0x6dc08982051002 0xefc0ee86b30e86 0x9340af85f30c2e 0x7f620d86f6820f)) (q (w 0x8c279844909d1 0x8ac48d88fd020e 0x1ed42f981fd1122 0x8ac0af824d085a) (w 0x1ba43ae86e31096 0x41e01f80ed01de 0x16341a9833d0b19 0x212c01f81071236))))) (q (q (q (q (w 0x10b4316855c807f 0xfe0af803f124e 0x41e287844f09fd 0x7f626f845109d1) (w 0xdaa01fc429007d 0x108c01f4207804e 0xb56100870a807f 0x17521fec8150b01)) (q (w 0xc243e784a38522 0x17ce045834289e7 0xfc143824d0fd9 0xf1444e86868bef) (w 0x216a1e2c6170cc6 0x17942f1858507a2 0x15f444785a88bf7 0x17ec0f483530b66))) (q (q (w 0x81414483c50376 0x6ee01f881d0bee 0x7a62d9887b0af9 0x57c48e81bb049a) (w 0x18d433980fa8377 0x108c01f881d0376 0x6ee167836a807f 0xf16294807b0ba9)) (q (w 0xfa2fbc353070d 0x42432f403f8852 0x17ee09f86868213 0x197e2c083190b09) (w 0x16e2343c3190f9d 0x150a359c5df07b2 0xaae15584eb11e2 0x1922371c3190e59)))) (q (q (q (w 0xf4c2c3425984b2 0xf4c29546498b12 0xf4c2eb46e98a52 0x2ac293470b8baa) (w 0x17ac0c284ec8e97 0x16ee1ea85ba8eb3 0xfe217803f0aa9 0xfac44e809d02e1)) (q (w 0x200442082050c2e 0x26c0f74171849a 0x198c0db876702d6 0x5c4140818d0326) (w 0x229c271416b849a 0x169c2d585b10b6a 0x5c601f81950152 0x5c40748865098d))) (q (q (w 0x9340c68193036e 0x194a0b5c03f02d6 0x21041028617113a 0x5ae126816b1002) (w 0x1d742fd81930211 0xa2416a86628213 0x424126842f02d6 0x1fe44214109807e)) (q (w 0x4220b5c395032e 0x93401f816b0852 0x5ae01982c68213 0x5c62c384510ba9) (w 0x6de2c583cd0b0d 0x8162f183cd0bbd 0xb1a140c12d0445 0x64c41a42d5805e)))))) (q (q (q (q (q (w 0x17ee471853687d7 0x194e2be844b0b65 0x17e42e683190bc5 0x197e32f858e8cc7) (w 0x7a23c4c1930515 0x16c42d68429079a 0xd2c2ee41e98212 0x1ee622785e08f6b)) (q (w 0x1ec1b347ed8b0a 0x3ec31683ea80f7 0xfc0cb87f91072 0x187a01fc10903d2) (w 0xfbc2304109804e 0xd6412e83870512 0xfe216803e83d3 0xe1e2fc83cd0bdd))) (q (q (w 0x4e0ba81510025 0x16c428181ff0f95 0x7fc28141518b22 0x23ec29c41ff8b22) (w 0x33427047cb91f2 0x20d616084e2902b 0x1f5a39cc0830e71 0x140a420c59101a2)) (q (w 0x212e2c88843819e 0x2a402e88410149 0x1c56015871490b7 0x5e243dc3190d81) (w 0xfc2c8488f807e 0x7fc38685ac9123 0x1c5441a41ff8a06 0x99c29d81ff00ba)))) (q (q (q (w 0x1c3618c85a683ff 0x21ec0ff885b1095 0x223c44882670a76 0x165a0ffc5b1007e) (w 0x1440374835889a 0x1fbc1df846280a3 0x155401f815088c7 0x17541ae85ec82a3)) (q (w 0x224442181508fdf 0xd0c21488b882a3 0x118a42dc1ff0aba 0x1cb41ba8411068a) (w 0x10a43f786e50aaa 0x12c2231c5550306 0x1cb40fd837505fe 0x147c30382d105ae))) (q (q (w 0x22404385ad0a76 0x22442ae885b08c6 0x7ee43d81ff0aaa 0x5440f6c1ed0a75) (w 0x22440fd80bd0152 0xb4602e853a82a3 0x14ec16bc0830a3d 0x7ec06480bd02a2)) (q (w 0x14020a8c5b11122 0x11442d441fb902a 0x10a449242ff8afa 0x22440a8855d0dfe) (w 0x7b4281446383fe 0x232429c41ed819e 0x1bfe1ab833c8dcb 0x19d2168c2d10a05))))) (q (q (q (q (w 0x162c0ff87130896 0x11e20a8c15108c6 0xf8c13d41ff83fe 0x7540ff43e386f2) (w 0x118e21485b283ff 0xd0c2d486758892 0x15f422584628e27 0x15ec22885968e5b)) (q (w 0x205646585968fdf 0x202a1f1c3e308f1 0x1cb421485b3088e 0x145a0a8c15103fe) (w 0x7fe37280c9017a 0x1b962c980bd0a79 0x1cb62cd80bd0a89 0x16742cb84c90b25))) (q (q (w 0x164405e853a8993 0x224605e87ee90b7 0x229e2c584510bb1 0x17020a8c1510b69) (w 0xf4c2ce45c18522 0x223c23c48af8b36 0x22e61ed85ac911f 0x16b2447c555111e)) (q (w 0x1bac2d985a5060a 0x1644133853b0b4e 0x10bc43d888f007e 0x16b41e985ae84cf) (w 0x14bc3748744917f 0x1e8c13383750696 0x1d6c2464267911e 0x1c341338253046a)))) (q (q (q (w 0x99e2d48429085e 0x1f3c18485c10bd9 0x1adc38083f0891b 0xdd441683450592) (w 0x22fc13388a287e3 0x5442d3831907e2 0xd0c2d48675085e 0xfc6202858884cf)) (q (w 0x17a2202c1cf0f39 0x1ce4449452f8b76 0xfc2178591117e 0x54431683c304ce) (w 0x22fc43187468b77 0x18b42d985910b5e 0x99c01f85bb0112 0xf642de426782a2))) (q (q (w 0x1682297c52f07a6 0x151a2ddc59b1092 0x8222e0c54507a6 0xfbc22d420984ce) (w 0x18b445f820884cf 0x1352104c42902a2 0x165a1f7c0d1019e 0x14f22ddc0bd0b76)) (q (w 0x15042a2854b060a 0x7b42c845bb8b76 0xb5a0f6c0a90132 0x169216bc5910192) (w 0xc1427182d10f1a 0x16a42d980d1019e 0x2a443d85910b5a 0x1b0401f82090132))))))) (q (q (q (q (q (q (w 0x17b617082be85a3 0x18842d383190b76 0xfc168842f06e2 0x23ba0a8c20902a2) (w 0x10a40a842d19122 0x16ee064851e82a3 0x216c0f68591010a 0x54601f820902a2)) (q (w 0x7b601782e10589 0x22f428e80c709c1 0x7a607481e8818f 0x82629d83690b51) (w 0x169a1b4c86506c5 0xda621783690f92 0x82233ac1f10db1 0x227c44246b7867a))) (q (q (w 0x1ade3de86b68d83 0x822380c19d01f5 0xcf437842098d6e 0x1adc3de86f08d6f) (w 0xe12378c2bf0d6f 0x3741c2470d864a 0x1ce61048363064a 0x27e104809f061d)) (q (w 0x826378836306f6 0x5021bdc0590db1 0x82435b47478dd6 0xe7c188871c8413) (w 0x140c2d685b10ad2 0x108421585b5013e 0x1adc16e836908d2 0xd8c10487390de2)))) (q (q (q (w 0xd8c43287c90b4e 0x17c2104c479013f 0xfd21b1c899079e 0x1c1c28d4369907a) (w 0x11a62c1857f0b12 0x1ade05c80af09ad 0x150a378c09f0e55 0x1c1e487850b10a2)) (q (w 0x16e238ec7750b55 0x27c1bb46e58dca 0x1504057852486ef 0xdd604f83748a4b) (w 0x13aa395c0b50b21 0xfbe1f7850b0196 0x16f239cc09f10e5 0x138a1b1c89906c6))) (q (q (w 0xb2c2ec45bd804e 0x84c3c4475b8b6e 0x1e3604f83368f13 0xcde04f884f066d) (w 0x166429380af0a85 0x27c43c41ff83fe 0x1bc622886f08f3b 0x7ee1f781fb0b31)) (q (w 0xfbe2fa847b0be1 0x17c62ee847b0bb1 0x1ef62d5847d0b69 0x1f262a6847b0a91) (w 0x1782424c0ad09c5 0x155409986a708fa 0x11ec2f54873843e 0xb3c27a48798bde))))) (q (q (q (q (w 0x21a438342cf88f6 0x231c2c9487b8152 0x223e3ab8706910b 0x224628f80c10a05) (w 0x13723cac2650f29 0x34a449c4ed0206 0xc941c440d38106 0x227e30d83ac9133)) (q (w 0x203a451c0e30435 0x62c33c480f82f6 0x211604f8844917b 0x11e604f88e708f1) (w 0x136225fc09f097d 0x16e2463c517018a 0x1d443b94885910a 0x14223b9c24d0c56))) (q (q (w 0x15ba464c50f089a 0x1bbc379478f8f1e 0x131e12684c68ddf 0x231a380c1a30e01) (w 0x27c1bc46b78d6e 0xcd604f833486f3 0xc221b9c09f06e5 0x27c1854309813e)) (q (w 0xc1e04f83068617 0xae219dc09f0675 0x27c15d42b9813e 0xade04f82b68577) (w 0xb0215ec09f0579 0x27c3aa42c1813e 0x1d1604f87448eab 0x209a416c09f1059)))) (q (q (q (w 0x27c3044827813e 0x134e04f84d28c13 0x12a23d6c09f0f59 0x27c27944a9813e) (w 0xfe04f803e89e7 0x13220a8c09f02a1 0x27c24644c9813e 0x27e04f83e2891b)) (q (w 0xa4423382a70579 0x15b43608534857b 0x1b06081871087c7 0x13f2388c41d0b65) (w 0x141e28384f9099e 0x2202463c4cf0a75 0x1ec40b94881842a 0xa9c1b285ca8f63))) (q (q (w 0x232e355854486cb 0xcce17782a70665 0x2366235846702c9 0x200412682110ed9) (w 0x4e4440880091bb 0xd141bb48dd91ba 0x1e5611d879491c7 0x12618080490911)) (q (w 0x822180c3c70f65 0x1204104448987a2 0xa0e12e82828f67 0xfa474c3dd0411) (w 0xd641c248ef8846 0x23de1e7820891e3 0x12a247dc0db0141 0x23f624083d10456)))))) (q (q (q (q (q (w 0x26411583d10d91 0x1b260d884ce8457 0x8a2481c1d108bd 0x119c397490580ea) (w 0x164424285aa8e5f 0x164424185b09213 0x243c16e8908921f 0x177c242859a9237)) (q (w 0x246e48d82be923b 0x24962f084850b39 0x5ca493c5590ed9 0x107c1d449298222) (w 0x6c42c5492b888a 0x179424285a0925b 0x16d423f85908b43 0x119c23283b2925f))) (q (q (w 0x246c2d243b38716 0x24ce20f85ac9263 0x22da49ac5a9060a 0x8fc34848b78362) (w 0x24c449a85a6926f 0x24bc19185b30622 0x24c648488651212 0xfec49ac711125d)) (q (w 0xaa415c49319262 0x1cbc149828f060e 0xada147c02508ce 0x1d52149c4670522) (w 0x35c1c242a9854e 0x108449740d786b2 0x169a15bc2ef0b4e 0xadc49a472f8842)))) (q (q (q (w 0xadc43285a8856f 0x108c3b142b79212 0xf142c38239046e 0x107c06b833b00ea) (w 0xa9c1d983b5025a 0x242438883fb077e 0x11942338931056e 0x243c1e085af0b52)) (q (w 0x16ba06bc90910ca 0xee42d385a9097a 0x16ba11cc421067a 0x8e42d643b38772) (w 0x16ba11cc3830592 0xadc31685a90552 0x8e41a983450e22 0x2424498890f01ae))) (q (q (w 0x8e609180fa81af 0x35e497841f01ad 0x24bc38884650665 0x13b2154c5a9068a) (w 0x9427484bd083e 0xe0c16482e30a76 0x24bc06b89310552 0x9e41dc42a9921e)) (q (w 0x14ec012827989de 0xade1f0838305c6 0x16ba13cc3e104f1 0x155413c8199108e) (w 0x14ec1bf8029004a 0x35c49882a9056e 0x942714279921e 0x9e41c482e30a76))))) (q (q (q (q (w 0x9e606b890f1262 0xaa6275848509c1 0x18b449282a70525 0x24bc164841f123a) (w 0x1682149c90f0c7a 0xe74492841d0726 0xe8c1fb8847123a 0x243c0cc892f0526)) (q (w 0xa401285550552 0x1cbc06b82790c6e 0x219448440d7925e 0x16ba06bc0d704f3) (w 0xcea149c3b30782 0x24cc49742a98102 0xadc15e872e856f 0x24bc06b890f0526))) (q (q (w 0x246c2d282790b52 0x138c0c086d281af 0x6062d685910ad2 0x199a13cc4470411) (w 0x12fc2d4833d068a 0xb241d983d30e5e 0x16ca15bc2dd0b56 0x16bc45f841d04f2)) (q (w 0x16b443182b70782 0xb7431080d70b22 0x1ac4293427985c2 0xade06b85990b0a) (w 0x9e215ec0d70411 0x178213cc2bf083e 0x1d240c0433387a6 0x1bac21182e10aaa)))) (q (q (q (w 0x60620f82bf04f2 0x169213cc62d0a5d 0x230c2c941818302 0xe8e1a2878c8677) (w 0xfd21b2c3650571 0xd141ba43b585c2 0x52c08a8244897b 0x91616d83768297)) (q (w 0xfa2276c4111155 0xfa616d83770fa2 0x249a2d0c6cf124d 0x17860a681570ac2) (w 0xcaa31bc3cd0411 0x18ec07d463d877e 0x18ac0e786510ccf 0x3e444646b18272))) (q (q (w 0x93c384845c8d9f 0x46608c84c28eab 0x130e1d2810b0735 0x50a37dc1f50df5) (w 0x1d8e44485590782 0x9861ea844d04c1 0xf8a307c3db0c1d 0x19dc26447d181c2)) (q (w 0xf041d943c38786 0xa1c09188ce8783 0x9d415e44c98512 0x19de1ec8208857b) (w 0xae615383d50571 0xb4e16982d90ca9 0x1732005c00d0015 0x1274328400d885e)))))))) (q (q (q (q (q (q (q (w 0x1496292859685b3 0x17362c781f50af5 0x1172431c8f90b31 0x230e119888d881a) (w 0x19fa47cc4cf0a85 0x13d2484c0f5078e 0xdd2487c4d503f2 0x16c185491b8632)) (q (w 0x1b1636283b8923b 0x13222c6c6ff0b19 0x8dc06a82030d2a 0x16a206ac08304a6) (w 0x11242d448a5914a 0x246612989188893 0x1e4a34dc69b0bb1 0x11943ca846d08e2))) (q (q (w 0xe7c34d47938306 0xf4c1e0469b873a 0x1e562d681d5117e 0x150a492c48f1149) (w 0x1432497c5490902 0x24c62a285df016e 0x142c2a180b510c5 0x12a428647cb8f96)) (q (w 0x17542a285c90bbe 0x24ce452820890c7 0x24d606b88b50411 0x178a462c8c50bc5) (w 0xdd2135c66104d6 0x1ab42ec466188fa 0x174c3c185e49273 0x171e28585c70a86)))) (q (q (q (w 0x79a2f2c4510ba5 0x11f42c241e785de 0x1692439c6a710e6 0xafc2d2493b85be) (w 0x47c34a80fa927b 0x3bc0ca828a927f 0x26440282089283 0x2516375853a9287)) (q (w 0x23ba3efc7df0b4a 0x15542b488b508d6 0x1f7e2d289450fbe 0x2643f388ef0fb2) (w 0x8243ecc46b0fbe 0x22d620a87508fbf 0x25162d8847b0b69 0x2392477c8ef0846))) (q (q (w 0x9a43de49478832 0x23bc134803f1293 0x139c42985ca9297 0xbbc19b44e78a7e) (w 0xff43c1433789ce 0xcdc27f85370b02 0xb7449e43378aaa 0xff62d288ef1296)) (q (w 0x3ea2c0c42911b5 0xc641bc481d903a 0x68438480fa91b7 0x6943a8819b0c2a) (w 0x3e43fa48ef849a 0x252e22385ae8feb 0x1194340494d8b66 0x149413b468188e2))))) (q (q (q (q (w 0x149623884650b2e 0x16724a7c3191155 0x197a4a8c57b089e 0x10cc2d383190f72) (w 0x137c22784ee8f73 0x2556214894c92a7 0x25324abc865012d 0x113c2954959883a)) (q (w 0x94c3b0495b8a36 0x93424781fe84a7 0x21a447782888ec3 0x8d404482ab03fe) (w 0x2b427048ef8152 0x2b635b851d0a72 0x147612988650ec1 0x94c28e886511dd))) (q (q (w 0x22a42e9425391aa 0x16bc22685a88a3b 0x1f9a129c2530d6f 0xce619c806380c6) (w 0x602106c20d0fb1 0x9a406b418184d2 0x1b9e1ac86e68ec3 0x912307c26f0c1d)) (q (w 0x252406b42458902 0x181630287d89153 0xfaa0a8c47d02a1 0x9940b143eb81ea) (w 0x99621186dc82c7 0x1eb236ec7eb0fcd 0x9cc0b247ad80e2 0x23be13981688fd7)))) (q (q (q (w 0x78a355c3db0d55 0x120c45e427184e2 0x22f613985fe8907 0x17823b1c0f90ec5) (w 0x2dc25445e182aa 0x23f604c88fc8953 0x4a04fc485013d 0x9442d0401381ea)) (q (w 0x16864988862890b 0x1ac2139c27306b9 0x11fc104435d827e 0x546219815088ff) (w 0x1aaa0b1c3d102c5 0x2e424146ab84de 0x1ac605b88fc8907 0x1212009c18f0025))) (q (q (w 0x11f4139418f81f2 0x121621385a684e7 0xe441d08361052d 0x126c17a804b03ca) (w 0xa3432a84c50976 0xdd41a882f70962 0xffc21d428d853a 0x167214ec465060e)) (q (w 0x1a3c47342f5906a 0x11342d742f79192 0xe8611a83518cba 0x8ec126868105e9) (w 0x253420e88e70742 0x2554247878f04a6 0x103c0fc84ec8743 0x2554475894d11be)))))) (q (q (q (q (q (w 0xffe4a6841d0636 0x23921d0c3a111a9 0x13244568417032e 0x9343a18289029a) (w 0xbda25dc94d11aa 0x7c43178465067a 0x227445681931002 0x9343a1871f02a6)) (q (w 0x103c20a84170822 0xdfc15f42f7929a 0x16aa262c7af01e2 0x3bc40f85b51156) (w 0x47c0bb84c5006a 0x64c40081f10c5e 0x10441d088ad01f6 0x25342078415082e))) (q (q (w 0x8d417b84bb0126 0x21643c04035849a 0x16ac4a7854d0af2 0x86c0f8855501da) (w 0xd407a86590272 0x104420b8415084a 0x25544a68743081e 0xa3201ac4bb0742)) (q (w 0x12e421d811b121a 0xdd41bc834f05a6 0x256c21b87cd0612 0x119407580e312a6) (w 0xcbc4a683fb08e2 0x46e18c805b012e 0x46a146c03507fd 0xa34083840f0822)))) (q (q (q (w 0x23ac25d8253129a 0x237c1d088e112aa 0x103a08dc03512b2 0x7e44a684651242) (w 0x46c3f680ed020e 0x23ac4ac88df0976 0x1ee201ac955006a 0x104421d830312ae)) (q (w 0x253423281f5081e 0x2554475803512a2 0x41c20e88de820f 0x10742da4107929a) (w 0x253c2d5411b929a 0x15a43618353051b 0xd44aa8433067a 0x253408d840f0822))) (q (q (w 0xd3e35c853485ef 0x9dc15181c30231 0x5f40c184390876 0xa5a08cc679099e) (w 0x12c185417d8722 0x222c0da800102fa 0x122c25784cd094a 0x70c12180f30922)) (q (w 0x133c13b827b022a 0x5f60fa805b0f02 0x60e2a3844d0a81 0x90c151c1150539) (w 0x5f413b827b063a 0x11c423284cf04e2 0x52a1ffc05b03ea 0x9c413b827b0386))))) (q (q (q (q (w 0xffc0a5c05b099e 0x25341fd847108ca 0x7d4083821f04a6 0xd417a89550f1e) (w 0xe8417b81830236 0x11c4232814a8387 0x7d4083821f04a6 0x60c08d803505ea)) (q (w 0x255417b878f0742 0xa94178833487ff 0x129c25b81b5069a 0x45424b80f3053a) (w 0x9dc13d82410486 0xffc03c84cf04e2 0xfec23884650386 0x41c10f8253129a))) (q (q (w 0x46c01a82f503ea 0x1e3c1d0818300b6 0x412079c95505ee 0x12c18582910232) (w 0xc5420981b50002 0xa7426684a7093e 0x4542488497092a 0x9c4120824304f6)) (q (w 0x24402d8525099e 0xfec232847103ea 0x41c10f8253129a 0xd417a89550f1e) (w 0x3cc1d081830236 0x11c4232814b05ee 0x7d4083821f04a6 0x60c08d803505ea)))) (q (q (q (w 0xbdc4aa878f0742 0xc74151827a8003 0x133c138824302fa 0x41ff80910a4a) (w 0x7d40c1805b01e6 0x46c17b878f05ea 0xe8401a8107043e 0xfec4aa847108ca)) (q (w 0x25342428253129a 0xd63de803e8003 0xd2079c1530cfd 0xb3c2d8410786a6) (w 0x13d423d84f0822b 0x41e083833c8233 0x10bc29f831f0609 0x15341fe84290a96))) (q (q (w 0x10b408385410a8a 0xd407080ed09f2 0x52e17786f08237 0xc7c02b842d0919) (w 0xac421485cf0a26 0x10a42ed417d87fa 0x46c08380ed02fa 0x15c147417d806a)) (q (w 0x11ec08c8511063e 0x3bc07683fd0c5a 0x45202bc11b006a 0xd407783fd0c5a) (w 0x10bc0be405780ae 0x17c402b800c822b 0x36316847b020e 0xd9415d84a30b89))))))) (q (q (q (q (q (q (w 0x143c42b85d680af 0x1ffc11381330b96 0xfec1c183111066 0x5f422c83f482fb) (w 0x41c1fe80570592 0x46c01a80e901da 0x68c216846708ca 0x9341f585550476)) (q (w 0x10bc0068115072a 0xcdc30f85d682fb 0x60e2aa846508d2 0x14c41984f309cd) (w 0x10141c181ef0622 0x3f41648183068a 0x155413e816700ae 0x95c41c866502f6))) (q (q (w 0x5f421780fb0402 0xff4158886b085a 0x3a407080ed020e 0x119c08d803501de) (w 0x3408a83fb08d6 0xfc2da847b0b62 0x5dc0868908801b 0x65c341883901f6)) (q (w 0x9426d803f0232 0x46c00680210052 0x3601a83fd01de 0xd60ac815b008d) (w 0x342c086351039 0x14c423d852c801b 0x162c23d858e808f 0xfc0068944820f)))) (q (q (q (w 0x209c2d7400d8846 0xdac2d2403f8afa 0x25419e410d8b5a 0x142a04ac5f30686) (w 0x3ea08ac9010e96 0x1e24498411b880a 0x5662ef80a90e5a 0x56e28480550add)) (q (w 0x24a20b3c1851179 0xa4477413b8276 0x16b42d2853b0206 0xd3c2a6417d8ad2) (w 0x6d62e685648307 0x15dc2cf81f50bf1 0x7be36a85108387 0x2292100c64f056d))) (q (q (w 0xf5c39c4241884e 0x167c1e6859a8487 0x15cc02d854484a7 0x166406284ea84ef) (w 0x1882063c0c70a4e 0x194a13ec0a90f12 0x9ac1bc428f883a 0x163c22885dc853b)) (q (w 0x9f438342a3851e 0xa9609683b684fb 0x9e215dc94d0411 0xb3e0ea82798dda) (w 0xbc629d88490a3d 0x1622107c257041d 0x60217bc58b0796 0x1cbc2d683a90726))))) (q (q (q (q (w 0x107c1ce85b30b5e 0x3d40aa81570ac2 0x15fc204856a8617 0xeec18543158b6e) (w 0x16ca185c157029a 0x5540ab831d8ac2 0x244c0dd84e8866b 0xac425a85d90baa)) (q (w 0x55c220845c8377 0xafc18a433782aa 0x145a0ddc21f0376 0x6ec26b852b10a6) (w 0xeec3a6837f01c2 0xcdc2228411083e 0x9a40cd818d0aaa 0x53407a817b001a))) (q (q (w 0xcd41858359068a 0x6ee387835302ae 0x1c420f82cf0411 0x55c2b088a501ae) (w 0x6ec387835302aa 0x15840a687f48377 0x161a185c15502ae 0xc2c20f83bb07e2)) (q (w 0x10441a988a505de 0x55c2b0842308ba 0xc2e0aa814d0e1e 0x108c18587f50b05) (w 0x15840a683350376 0x1c3c1a9815502ae 0x185a0ddc4210b4e 0x55c07c830b884e)))) (q (q (q (w 0x146a0ddc1bb02aa 0x147a03cc079109e 0x1e42c1431586b2 0x8fc2c940798ffe) (w 0x2bc2c8423f8a42 0x153c34843358a3e 0x97437943378db2 0xf240eb434d801a)) (q (w 0x20140708064869f 0x126c2494365801a 0x714007804d052e 0x12c035806d05f2) (w 0x1b54003831f0e82 0x1e0fc831f00aa 0x1322007c1d31205 0x12e11a82370372))) (q (q (w 0x15c2026c0c10a4d 0xa8402441c591f2 0x8de09686aa8093 0x138a123c2470f41) (w 0xb0214bc5910172 0x10b412942a18636 0xdae18c882c85f3 0x15221c1c6c50a91)) (q (w 0x177a1c9c4f10046 0xe562e485ef11b6 0x15321d0c5e50b09 0x179c28a85dd0952) (w 0x16c21d4c46d0ba2 0x2bc31680210f26 0x164429d851f058e 0x1c4c32e863f0462)))))) (q (q (q (q (q (w 0xcbc1de813f0aaa 0x87c214894d114a 0xcbe2148653001a 0x15f422783bd0b5d) (w 0xfae02f88fa876f 0x23d41f8c0cd09c5 0xffe48885de87fb 0x15c4285868d0bcd)) (q (w 0x3ce07987b08827 0x492214c8830991 0x238c19e4125864e 0x3d4090879e889b) (w 0x20bc07a89288243 0xfb41cd44598792 0x11c60f8878088d3 0x16ca17cc3e105f1))) (q (q (w 0x3a427b4485884e 0x123621386da8917 0x1952248c4250b65 0x1442249c3470692) (w 0x11f4240851504d2 0x86c26186508937 0x91426a418f831e 0x105c20744a38152)) (q (w 0x47c11880fb094b 0x942b544a7927e 0xe4421e402589ba 0x104429d84ab04e2) (w 0x1094207809d0b5a 0x7c4253823102ee 0x107440d85b50512 0xa14317850300b2)))) (q (q (q (w 0x342b485a7049a 0x1fc412380fa8723 0x169439b85aa887b 0x1b5429d804301c2) (w 0x109432d85ad0352 0x10f4253839102ee 0x18bc281881b00b2 0x934144828503e2)) (q (w 0x107400685a70ad2 0x36c0d488c68723 0x7c409c821d0466 0x10741c8800d0ad2) (w 0x9342d382850512 0x91c20b82ea8723 0x65c0c9818d01f6 0x18aa123c24d0722))) (q (q (w 0xbae0cb824d0f46 0x1f6419c87650431 0x866054800d0412 0x86419cc08906b5) (w 0x19bc1a783450126 0x420c868b048e 0xd8c12681cf046a 0x3ec1758825032e)) (q (w 0xd9c2ee42198326 0x169c18f85f50b86 0x1f243c185f0863f 0xd3e1b185b31266) (w 0x83431280250571 0x1f6440286010a76 0x7ac1a2831f069e 0x3b41e485030e3e))))) (q (q (q (q (w 0x169c123821901c2 0x65c3458195001a 0x8d403a8419104a 0x64c07d82eb039e) (w 0x1c240b682c7049a 0x960c980fb05d6 0xa2407086f7098d 0x19842d54193849a)) (q (w 0x64c41081eb8b6a 0x74c36583450126 0x2a40c781cd0d2a 0x4fc16c862f0512) (w 0xa1400688dd124e 0x10c41268247004a 0x91c006802511ba 0x9409c87f4804b))) (q (q (w 0x142a012c00d048e 0xe9c2ec418f8936 0x185c22086288327 0x53414280f902a6) (w 0x54e126800d0fea 0x15042ec816709d1 0x53420a883082cf 0x536126800d0c52)) (q (w 0x53437a81e90119 0x178437941cd82a6 0x93400682870512 0x1e2c41841e981f2) (w 0x934006871f10fa 0x1fec0e6420d81ea 0x7a4077820d06a6 0x7360a98025029a)))) (q (q (q (w 0x19041ac83530119 0x54c12680ed0096 0x9a410e87c4841b 0x736006820d039a) (w 0xa2426481571185 0x3e412681cd01c2 0xce402541cd82a6 0x93406d80d50c82)) (q (w 0x1532025c1cd02a6 0x7144a78579099e 0x8cc22e81a90822 0x13240f8821702ae) (w 0x9342d382870512 0x12c00681cd01f2 0x73414685a6841b 0x246c0e2421983e2))) (q (q (w 0x103c1a2866f0352 0x86420886cb0ee2 0x7340a9824d0b4e 0x834054804b001a) (w 0x21620e6c21703e2 0x15e42a68781084a 0x169c0f88217039a 0x94006855502a6)) (q (w 0x55c446404b8096 0x12c32c81579002 0x8ca025c153049a 0x54c025814d02ae) (w 0x107410d414d849a 0x3d40a9804b029a 0xee2025c00d01f2 0x10643b6814308a6)))))))))) (q (q (q (q (q (w 0x12c012824d001a 0x3434c414d883a 0x4b4161817c82a7 0xf420f855d077a) (w 0x2004143878b0082 0x15540a980f70396 0x18ac1958025001a 0x9a4126804b029a)) (q (w 0x55e10881da82a7 0x684222837d01e1 0x3ec4038123024e 0x10a4049804f02ae) (w 0x5340a982350466 0x1f02027c04b049a 0x8cc37e842901c2 0x1f02049c24d01aa))) (q (q (w 0x1db426480e1091e 0x53612680d5001a 0x200414380df0f15 0x24c0a680f70396) (w 0x24e134824d0656 0x3843dd86fd06b5 0x24c20c876d0992 0x934006804f01aa)) (q (w 0x13f2027c41d004a 0x1ad4137820b0d7e 0x128a049c2e70aae 0xc6c29185090696) (w 0xb04288414d918a 0x64c2bb415389aa 0x16cc0a681530f66 0x16ac45280a90b4e)))) (q (q (q (w 0x107c2ae85550126 0x9a406a80e10dfa 0x201c0d084c90152 0x1db4012804b01f6) (w 0x1074006804f0ed6 0x22f42a1414d849a 0x15220a9c83709d6 0x55e45e84f90542)) (q (w 0x135427886b109b1 0x2320abc16702ae 0x1c7c0ab815301d2 0x1db426480a9025a) (w 0x342aa824d0ed6 0x107c19e82690aba 0x942d38235029a 0x6840bd824d083a))) (q (q (w 0x13c3b580fb100e 0x81c2dc414d8096 0x9ac2ad85df09d6 0x1b2c3dd814c82a7) (w 0x13e006841d009e 0x1cd20a6c00d0ddd 0x1a320abc7eb0d26 0x8c26a84f51126)) (q (w 0x40c0fc850c82fb 0x5f433e815710b2 0x1534430854482af 0x11c20bec4f90a6a) (w 0x5ec3ac82850206 0x55e006817d02ae 0x10dc1f384110c79 0x15cc1cf847b030a))))) (q (q (q (w 0x20642bc84dd0aee 0x155429983e302ae 0x169c2ae814d01c2 0x340278025049a) (w 0xa44376856a82af 0x206427e85730e52 0x340ab804f0b4e 0x23bc096869e82fb)) (q (w 0x78a0c9c10307b6 0x40c0c98023121e 0x13c126817d0b5a 0xf8c01285330aaa) (w 0x38429d800d01c2 0xa1c3b186f282fb 0x934006815702fa 0x10c20abc04f004a))) (q (q (w 0x1bcc0e981cb081e 0x55c077817d850e 0x55e027824d001a 0x13c126800d02f9) (w 0x105c0dc840e82fb 0x76e3e38412839b 0x1b2c103c40d0861 0xea437185d88417)) (q (w 0x1b2c208833d0b42 0x11bc1ba83450662 0x2a441083e30412 0x76c2ae866f02fa) (w 0x13c0ab80250aaa 0x106c00d0b4e 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,15704932475),(1,216055242899462),(3,164713615011443249617939263883297801052177),(5,21157603908407698936414215),(6,1581239),(7,14765465781),(9,6457139636505010118798),(11,655967211698727820676479173835276945071565971018362241030),(12,1080963428250927248),(13,927828394320977935),(18,117660697714863),(26,596749970051835241733584781457),(29,114910240563337),(31,128655343747119),(33,113811198697502),(35,1117024659453255708),(36,230281330858954635311359008774),(37,117660697714861),(38,8264843959344669401113),(39,1121513967912968344),(40,66801121378429599340478600),(43,579425459663930056766466416654),(48,100615985487958),(49,16174530623),(50,102816552321087),(56,516155),(57,66801121396443998319747208),(60,8043618172539943247899),(61,3948017612972643278877),(62,1842004685268148230),(73,4868332957026545696140085915148320),(74,120409208340638),(75,128657491705979),(79,302091525319101603154722488352),(86,864778000343892001),(88,85768416796703),(99,1008911880117420065),(105,968376734893449369),(106,106115422740637),(107,1572993),(108,67708000084466225233723536),(115,106114483200145),(121,5030634339232965133009376467329192),(131,1117024661466521658),(132,3947959048583220944913),(134,1035941169832001550),(138,8264852999535111446559),(140,1117024658647949328),(141,120958292951208),(144,8634125667475641458857),(146,1121520015226773657),(154,32340684347767820887670790),(157,71032878224385271357874344),(158,132506923262125),(160,15772106926),(165,4243165518152532975647),(166,614090802156015478950530842768),(168,126456119107681),(169,594280740356679555341418758231),(171,8486515701483249819800),(172,69521499557409053551149089),(173,8043600154838469697559),(177,508942495175229478),(179,594277111143971235359340486698),(181,113811131711632),(184,1035947773545898086),(188,12886327359),(190,8486466150342073778328),(192,16712081486),(193,9150449851754554531870),(195,35365286590329650881658929),(196,869297543963738265),(199,1008912429604675608),(201,3813556026193334270990556856500238),(218,9150449853955188408377),(219,1080990366889271354),(221,1013428677844017325),(225,9150666030035837517881),(226,67706561224883587581935666),(230,16308986037),(234,16108011631),(235,136355684122844),(237,5030607101830246737927361733836847),(243,4243233078744281964594),(244,869297544030847128),(245,1117015859064930336),(246,132505044115601),(247,72541157491510106468532255),(253,1008911879848984609),(254,981886983012835344),(255,1008911880251736097),(256,5030592236878516465540593997037600),(257,106115221414045),(258,1080990369439408224),(259,9150688568926843355315),(260,70376932360254),(261,614087780837707726395394146483),(262,594280739987686134219837472830),(263,123708011618457),(270,1116994424628682904),(273,549472143847866410),(274,549472143847866394),(275,549472143847800858),(276,549471593488007194),(277,508932599234945041),(279,986391685037899935),(283,770172164820557838),(284,101716906614956),(287,7600923335263932358715),(288,14631493755),(289,576527829693849647),(290,508960090381090833),(292,869297544030838929),(297,1080990367291924544),(298,869295895300276381),(300,869290946961080477),(304,486447589735653418),(305,544971292731113504),(306,1121499673859096746),(307,1099006966704513201),(308,16712081601),(309,1080987069696835665),(310,1523775),(312,252231818252902422),(313,36574249289928777163726879),(315,8486322015906839584791),(316,132506588029039),(318,8264929567876005888033),(320,770182610516664370),(321,869295894964732061),(327,16711630971),(329,1974378),(331,105562780213279),(334,594278926303588098275294248992),(337,119859250684024),(338,770174366729855055),(340,4501415426636164587551),(341,1008893188419747873),(347,554655172902083275097735888928),(349,1089999761274945598),(350,67077591801918),(352,508960090112655377),(359,15436882031),(360,65893541556477994853998625),(361,1747449987371507729),(362,13892968593),(363,7084391984856363180065),(370,4501523517975896342554),(371,1008906383766847551),(376,86871888756769),(378,1053962172458033216),(379,1080992565912526906),(380,864791741353287744),(383,14631256187),(384,132505111339181),(386,4243215057748501389391),(387,48384350765078),(388,48384350666774),(389,1117022464389906612),(390,118209916428351),(394,15101304860),(398,136905036890226),(405,134156257861819),(407,13893034107),(409,1053965465556934752),(410,105563585519647),(411,58337164568266199873568790),(413,9150512907648506642489),(415,14698373277),(416,14698143901),(422,9150454354254805311640),(424,1053945127813472379),(430,599235521684590922799842189483),(431,614090799757528876717321748497),(432,508960090113040416),(434,1013416031580315703),(436,72846414644858892733243558),(437,544988887064903712),(438,1053968769125146726),(439,576527827814703135),(441,436899747296051232),(442,576514084792107040),(443,576514084792041504),(444,576514084523606048),(445,4243142982560129671193),(449,594282249078632539938623979550),(451,1117024664419237999),(457,8855148803294063091727),(458,614087780985281643245237567520),(459,96768767647783),(464,1008926175781675104),(465,995362593965752346),(473,1933418),(474,1085497266461343889),(475,12483641467),(480,16175161450),(481,599233709218279772077454524442),(482,8486484144393913065499),(495,117572168528153037779877934),(497,963870386419859479),(498,36574175502958530445189199),(500,3914968081769260811322712266113041),(501,968380033428308121),(503,1117024664687747178),(504,79171347030041),(508,4501523500931586908202),(510,7932816107058651471905),(511,8486511163792654278743),(514,14765433011),(516,4280162589091381600311),(545,128655343706227),(548,14630740083),(550,986358693648531488),(555,75264192573692292235722913),(556,72544293987537457666982063),(561,1499250),(564,1085497817827778726),(567,553991138517336086),(569,106115020226720),(570,1117025764669620397),(571,1013416031648415889),(572,74962034874188600466849854),(575,549505682375188542),(577,508942495779119121),(578,1761394),(579,14757976289297786732608),(580,576527830096527407),(581,8301904116418267545624),(582,968376736437059738),(583,14698373279),(584,1892466),(585,1747449987975569480),(586,216057524879400),(587,220455571390504),(588,213862125977699),(589,869278299624054808),(590,131957100322997),(592,14905428604010761609222),(594,16308936882),(598,17833685210871661313736710),(600,222656742391880),(601,224306009833544),(602,4243165518152532975645),(606,995365892903338016),(607,576521232624345150),(612,869298094256513184),(613,4317051569790144544820),(615,391843957598208031),(616,576519582283063358),(617,576527829694013502),(633,69521277926219656408457238),(643,64684246675877798890323992),(654,1053965472737747040),(663,128658297176175),(665,100067236364351),(680,102266258841655),(681,100067236323391),(683,1080963977804906559),(684,102816753819818),(686,131956831797359),(687,131957100232815),(694,963870386016215063),(710,133053390495867),(714,8892344068353730928655),(733,85768417058849),(734,79170139185167),(736,1053968767246000158),(739,599230686903766745614201389144),(758,16174932113),(761,120409006784668),(763,123709756670112),(765,1089973375009251358),(766,126457662546031),(767,33247747651866065744683025),(769,8264979067335235330075),(770,436897546594680849),(771,4722803380417380745247),(772,576521231550365755),(773,8855148803293056737310),(774,544971292731129894),(775,463901001410535466),(776,4464621008333423632416),(777,8855419025868775497821),(778,128654740144299),(779,1117025764334076084),(780,119859250684011),(781,128104850071694),(782,131957100691567),(784,1008911880251637793),(785,1121502421899878560),(787,102266998014131),(788,16375980203),(789,1099010266178748588),(790,1974507),(791,106115288629401),(792,968361891486441614),(793,932341340871843994),(795,576527830096863294),(796,4722803382616404000799),(797,1121502422705234089),(799,86322065391674),(801,7084252339176946802713),(802,851276548451590160),(803,136355549880505),(804,1053968769125048378),(805,106114617548960),(806,9150593984536427307062),(807,9150593972441799458873),(808,74962330121231250302075052),(811,106114953126063),(813,106115422896282),(814,102815008776282),(815,9150593984536695742522),(817,9150666047630171045977),(818,1085473625686343855),(819,9187347846801613250732),(820,134156526633180),(821,132506252353614),(822,1117015863494451230),(823,136355549806721),(824,1117015865105063990),(825,132504104575136),(826,833229156942012438),(827,576527829425578046),(829,1117019166458519654),(834,8486340030308973068315),(835,4464630033127280664598),(836,1053965469784858720),(837,8855306452925152616608),(840,517946946456313882),(843,3210012722792375926809),(845,71032435475475663296454746),(846,8053899350),(848,554643081245540164553937305622),(849,1053944579131490446),(850,596758433233301061579059953696),(851,9150639005139001606187),(852,4722911482202070376473),(853,463901001343385614),(854,4243188036150737166358),(855,3800308533151081578543),(857,1035951073422860384),(858,819750799357239312),(859,15705260155),(861,1761400),(862,983126),(863,819708464468508697),(864,463901001544753174),(865,136352327213111),(867,8264825944947636494359),(868,4243142982560129671199),(869,134155184119995),(870,15101288602),(871,1121528264315601077),(872,1117025764199743659),(873,463901001410535438),(874,252231819058208793),(875,4464391319254533922841),(876,517946396499173398),(878,864793944537653311),(879,8855148803289835233310),(880,1035927981598785678),(882,8265069192108837552161),(883,123709018071197),(884,1053968767111782428),(885,13892968607),(886,16175079631),(888,414381199000559647),(889,74960522106096258303393944),(892,6715398548333900587023),(893,4464404833902378016800),(895,1794205),(896,132504104632497),(897,1085497268072095913),(898,869297543963713689),(899,1008893188151312417),(901,1053968771272532058),(902,1013430876867133593),(904,2039922),(906,788217356233130129),(907,132504104665261),(908,1013416031379914905),(909,1013416030842986649),(910,123154966257695),(912,1695825),(913,1085473625686220960),(914,120958897037493),(915,12953559208),(916,396364600662286361),(917,105555331112985),(918,8486367051903113371681),(920,265742617940377622),(921,544965794837291033),(922,252231819058208790),(924,70376932360251),(925,4722803382067185057821),(926,106113609998385),(927,436899197137412125),(929,106115422896298),(930,576523981604741182),(931,129206509322399),(932,1695759),(935,1085473625619144864),(936,1099010266178748593),(937,103366642786331),(938,129754922918058),(939,1085473625686147217),(941,8855419053355559501905),(942,1117025764267008173),(943,106115422830746),(944,16712081537),(945,1085470326950109358),(947,102816485359770),(948,1085496716772778129),(950,8929070911221921120426),(951,132506721845329),(952,134156593365165),(953,614092012816036212538435092632),(954,79171347030047),(955,6862873421734660751393),(956,103916332564659),(957,869298093987979421),(958,1794141),(959,100067437822119),(961,4243161012903637934105),(962,132506923163821),(963,517946396431925270),(964,869290946692645017),(966,549489738181656602),(968,1053955574717079606),(970,1884271),(971,1049465718582927530),(972,129757137559709),(973,1085463728873529489),(974,70376126898235),(977,15772115119),(978,869291496448450713),(979,106114214731921),(980,106115020095641),(981,106115020071065),(982,549499634188820539),(984,8597218666330316988586),(986,9150566911255912357917),(987,8855274904080005603375),(989,134706416238771),(990,16644833409),(991,8634085135073625366571),(992,1099001469011984540),(993,100067236380735),(994,1085473625619234989),(995,8486511180284925698087),(996,1117024659587473438),(997,1008911880251703329),(999,517963990832963606),(1000,68009973429081233211719703),(1001,8633927509092037157030),(1002,12483739711),(1003,96217938911248),(1004,639039),(1005,12215107647),(1006,128658296397871),(1007,70376932360270),(1008,1053944579802652841),(1009,100066296061983),(1010,106115288473654),(1011,12886196287),(1012,1761334),(1013,4058499894839557218318),(1015,981890284366291008),(1016,101716571013289),(1017,15772106799),(1019,8929070911222122463386),(1020,1117025214175502509),(1022,15772016813),(1024,106115422945456),(1025,4722884455656772460606),(1028,12885418039),(1029,12550791274),(1030,134156593750204),(1031,510084796982914326715280252970),(1032,114363102257297),(1033,123708951093393),(1034,8043645193034236928064),(1035,11745353806),(1037,136349643120727),(1039,1117015863091470423),(1040,1117015867252736089),(1041,106115221545133),(1043,70375925309487),(1044,113809185431598),(1045,69518842685763405895426071),(1046,544988887132012576),(1053,3984978655114472939567),(1054,8744810635517526139046),(1055,8633913996085943459883),(1056,7084337941660029427745),(1057,83569393803297),(1058,549505682375450686),(1059,132506923434160),(1061,105563317608481),(1062,85771571437601),(1064,1008885483583037465),(1066,4665414770292381391469059561095215),(1069,105563720261665),(1070,8043483056850581823504),(1071,869298093987979409),(1074,1843419),(1075,128656685785135),(1076,869298093920878737),(1077,133057081778349),(1078,1013416029702013070),(1079,788217906391629969),(1080,1085497267669303441),(1081,74962034901242087692312619),(1082,1085473625686270112),(1083,106114617417881),(1084,1117024664419311718),(1085,67706967188404633487999009),(1087,990898033511538864),(1088,136902151184556),(1090,8265069192108703334433),(1091,1085495068646301872),(1092,15839207605),(1095,596754805902741688888528666657),(1096,85772108046369),(1097,8486322008206566809616),(1098,8006404891980710993951),(1099,1080983764786307162),(1100,1013428127618302105),(1101,126457662529583),(1103,1117024664621015182),(1104,4243161012903638130719),(1105,614076596982460083579682824349),(1106,16242131067),(1107,1080983769819603056),(1108,16175071361),(1110,8633923006042299809964),(1111,1053968769527701568),(1112,131955220668463),(1113,9150404794861318774800),(1114,9187573055373908082865),(1115,36876480659243698424832029),(1116,15435948079),(1117,4464575972337149952047),(1118,4058499894839557218321),(1119,15705358447),(1120,4464580493531110973495),(1122,8855446079355061403737),(1125,4665345431140046061065999055306766),(1126,864793391291850816),(1127,98967926169768),(1128,6862891410292029530143),(1129,15704481851),(1130,15704998011),(1131,1085473625149415596),(1132,580990743364321294),(1135,1117021362931589240),(1136,1053944577990287390),(1140,576527827814826031),(1142,8855491099955487432747),(1144,123709554950301),(1145,106115422830643),(1146,118208171532312),(1147,576527830096666686),(1151,981886985562972214),(1152,711654513232846881),(1154,698125016411553834),(1155,9150566947541339070491),(1156,1117025214175510701),(1157,85768416796697),(1159,9150269686871960772624),(1162,7600761203479598972961),(1163,8855139800492855271457),(1164,102815747006621),(1165,4722911471757045719072),(1166,391858252256043039),(1167,1085473625686122641),(1169,12483256435),(1170,133053457621115),(1171,8929070911222122463402),(1172,8486322025807343861928),(1173,9187577558972327461032),(1174,8855274888140710928435),(1175,1080987066475487262),(1177,1089990965181923390),(1178,105561304449071),(1179,4243043903368260198426),(1180,594277109557407122685283721238),(1181,123709085065294),(1182,1704014),(1184,1013416031379906705),(1185,576527829895143455),(1186,16644964481),(1187,1121528264315642037),(1189,15704481907),(1191,544999333096513592),(1194,15704973435)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577931,get4 s2577931 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577931 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x93411a809d058d 0x12f4006820a813b 0x19bc0548821013a 0x55c012855503b6) (w 0x5f400685a7009e 0x1642bb409d841a 0x27414e420b8a22 0x15540ed820d01be)) (q (w 0x2a4410800d0b4e 0x55c027866f02fa 0xd842ab409d804a 0x3404e87d905ce) (w 0x13c0ab8821004a 0x1ad204ec17d0152 0x18c17380df0c0a 0x14220edc0a9001a))) (q (q (w 0x13dc24d848f0e76 0x55c02788210152 0x5f400683e301aa 0x123c39d856e841b) (w 0x19c400680d50a32 0x2084054820d00b2 0xf8c2d38157009e 0x15c2106c17d001a)) (q (w 0x342d3820d0d8e 0x1a842b8420d82ae 0x76c2aa85e70f8e 0x13c410817d013a) (w 0x834012800d02ae 0x1e0038728841b 0xb24365834506e5 0x4a445683f7081a)))) (q (q (q (w 0x3ec0d182850c5a 0x9340068431039a 0x274054804b004a 0x55c027882102fa) (w 0x342b4409d841a 0x47c094839a82af 0x5f612681a1050a 0x78c07e83ad0735)) (q (w 0x5f41d6420d83e2 0xe6a10cc09d009e 0x11bc20181e501fa 0x169c16188b10412) (w 0x16cc2aa882102ae 0x13c07d81cd0cde 0x86404e80250096 0x8344008041007a))) (q (q (w 0x55c1f1817d0a66 0x34012804f013a 0xa1201ec0ef01be 0x3ec01e81a50ec6) (w 0x12c012824d02fa 0x1c274403d813a 0x1e0c2ee40078f06 0x1422003c0070083)) (q (w 0xdbc003417d8f9e 0x1c23e8040800f 0xe6a003c5c702fa 0xcac1f68041821e) (w 0x3dc3b18801039e 0x18b4456809d001a 0x70412680250096 0x34212862d115a))))) (q (q (q (q (w 0x2740258025049a 0x474093839a821f 0x1b5c27a411d834e 0x3f4323839a82fb) (w 0x47414281f103c6 0xd94087803d009e 0x9402580e107c6 0x55c006824d013a)) (q (w 0x150c305882c823b 0x21741ba420d8a9a 0x82c49c42198582 0xf410c420b8bc6) (w 0x208433785b30416 0x2a4087811d009e 0x122210cc00d0b4e 0x82c10c855b05ce))) (q (q (w 0x169c452820d01aa 0xf4054800d004a 0x13c08e866f1042 0x3c2087c5b3021e) (w 0xf4087833f091e 0x43e04e8425023a 0x10942d988a5000d 0x2a404e838f0b4e)) (q (w 0x342b6804f1042 0x24401281570aaa 0x474087809901e2 0x264078833f007a) (w 0x1e01e811d021e 0x1d8c01ec3ad0081 0xa1c14486f30246 0x34027809d000e)))) (q (q (q (w 0x1dfa003c025049a 0x12c3178801001a 0x1d52020c007004a 0x18b4456823108d2) (w 0x68c07d81cd0862 0x104400800d04d2 0x94126804b0c5e 0xe6c218404f800e)) (q (w 0x4b43f583828123 0x9ac00d83bd013b 0x155401982e9058a 0x22b4103862a81e3) (w 0x244212855d01e2 0x12042a440918cde 0x6c0a9809d0fd6 0xcc30a82c704d6))) (q (q (w 0x107c132855d025a 0x5ec2aa85a70122 0x340d381270032 0x36c07580ed1002) (w 0x12c31782870082 0x13c0038025049a 0x10620687ba8067 0xfa2027c89303c9)) (q (w 0x15242a183d10902 0x9cc0b3409189b2 0x107c2d984f50686 0x137402d804f084a) (w 0x155400683d10456 0x196c0d4875f025a 0xd7c1a18612809f 0x1fac2f58467083e)))))) (q (q (q (q (q (w 0x13c41c9805b0d82 0x1554006804f0aee 0x196c0d4875f025a 0x13ac1e888bc809f) (w 0x1554048804f0bc6 0x13e3af812d02f6 0x1c040e7880d0c29 0xcc3af865b009e)) (q (w 0x2a407680eb01b6 0x1c143178801050e 0x9402580070aa6 0x1e00685a7049a) (w 0x9a447684810f7d 0x6f2019c55510e6 0x25c0008353080a 0x13e21080068097))) (q (q (w 0xce0af803301ad 0x15f2048c03710d9 0x6ea04ec5af0266 0x3ec0f480f1864a) (w 0xa2449381b90246 0x9340038743050e 0x4b406b800d013a 0x6cc0d68134813b)) (q (w 0x78c0f080ff0202 0x156411c40ff88d6 0x1d3c12682870512 0x22d43b6410f81ae) (w 0x19bc12686cf0512 0x3404e8033021e 0x19ba04ec12d01ae 0x35a087c0d7009e)))) (q (q (q (w 0x11ec2bc411d809e 0x48e06b800d0aee 0x4743b980410e85 0x35c006810f01da) (w 0x2152020c09d025a 0x3bc07087b7083e 0x10441f8033020e 0x4cc06b800d08ce)) (q (w 0x161a020c09d0b5e 0x3fc08185b3084a 0x13fc35381f903c6 0x11ac01980ed0ec2) (w 0x16bc099815f01ae 0x1b5207fc041013a 0x35c07f812d11e6 0xdc406c811a820f))) (q (q (w 0x1d7c40084870346 0x27409682750e86 0x1a401c809907c2 0x3fc0f887c503f2) (w 0x7cc24b80d70082 0x41c0fb85af025e 0x35c13480408073 0x41e076850281b3)) (q (w 0x64c083842b0cf5 0xe406c824d000e 0x3fc04e846b0046 0x11f4275403981ae) (w 0x69448784f501da 0x6a40f081f11002 0x35c235874304d2 0x27409680ff0072))))) (q (q (q (q (w 0x55c06b40398082 0xc3c18881ea81b3 0x20040d1811b068a 0x9a43a180a90f8a) (w 0x1abc33d40ff81ae 0x3fc0f88927084a 0x9343a182690352 0x154029846b020e)) (q (w 0x36401c805b0b4e 0x34096809d0082 0x3b427f40ff81ae 0xe402a80ff0066) (w 0x4cc04e80d901ae 0x109c49340398b5e 0x35c070853a81ff 0x1f0204ec039013a))) (q (q (w 0x68c0ce80fb039e 0x8bc3a189190082 0x35c019812d049a 0xe604e80390cda) (w 0x1c01c80ff1001 0xcc096800d049a 0x35a019c0d7013a 0x9a40194039831e)) (q (w 0x2362019c0d70082 0x5f426a404182f6 0x11ac02086f90046 0x9a40d2815f001a) (w 0x6a429d80d701da 0x3ea011c0d701c2 0x8c14380418396 0x68c0ce88a90066)))) (q (q (q (w 0x183c2d6402381ae 0x154281409d883e 0x11ac23385fe81ff 0x43e0068626820f) (w 0x6fc10884770031 0x251406b800d116a 0x18ba00cc02302be 0x3414386f301e2)) (q (w 0x462078c0d7000e 0x1f2407880ef117a 0x10840bd80d708ce 0x640038751039e) (w 0x66011803301ae 0x72c087804f01e1 0x35c00c80e1050e 0x343dd87508033))) (q (q (w 0x6433788b501ae 0x340e040198046 0xe2011c1cb01ae 0x19c423580db0d2e) (w 0x35c00685a703e2 0x3c4267866c81e3 0x19c401184270b4e 0xa240d4800d04d2)) (q (w 0x6406b828503e2 0x43e20e866e81e3 0x19bc087804f037d 0xa140e5800d01e2) (w 0x7ba078c01901ae 0x48c08c8107030a 0x7c4019841d0f92 0x35c07780e101da))))))) (q (q (q (q (q (q (w 0x43e2138506820f 0x11ac23386d51195 0x49e03b82288237 0x6c087811b0ad1) (w 0x109410d8129110e 0x8c1fd81070e22 0x3c407680e101de 0xa2414281f10396)) (q (w 0x6a401980d7001a 0x119c0b440198032 0x9343bc401b88d6 0x6600c80d7001a) (w 0xb0a011c46507f1 0x1bb42d240f185ba 0x1c5c4518672820f 0x9a400680f901ea))) (q (q (w 0x46e08388a8821f 0x4be06b8427000d 0x86a099c3fb0c2d 0x34144828501da) (w 0x35c134813581ae 0x138c084857c82a7 0x69409781098b5e 0x59e08d80d702f6)) (q (w 0x59c09a80190949 0x59e45480d704d2 0x35a0a9c1531151 0x1ec2be417d90fe) (w 0x16a428f81430e86 0x640af80d70b5e 0x384144407b8236 0xd6403d418f81ae)))) (q (q (q (w 0xf1c0be834506a6 0x4220a9c1531152 0x5ec0af8019115a 0x46c0a981a5078e) (w 0x3bc3ab410981ae 0x384407415381ae 0x106c4448287050a 0xcc235846708ba)) (q (w 0x54c08d82b104d2 0x59c08480d71152 0x1ea084c0d70e4e 0x3d4454834506a6) (w 0x1ee06b825d0212 0x16bc2d4883b0af9 0x93408d845b077e 0x4320a9c07b01ae))) (q (q (w 0x169c04882c90b2a 0x23c21383f510e2 0x68c134815f03ae 0x54c22a80d70e06) (w 0x424454811b0562 0x1ec06b825d049a 0x35a03dc07b067a 0x6bc00b40918e46)) (q (w 0x1a140bf81e10356 0x20ac2f485870a52 0x40c089800d1126 0x5940f8801b0202) (w 0x6407a8285115a 0x3b40d1818f02be 0x24406b80e901de 0x22a4084807b01b2))))) (q (q (q (q (w 0xcc235811b0052 0xa14094839b08ce 0xcc014801b01fa 0x35c08481a30236) (w 0x68c0c7853b00f6 0x42403d88a901ae 0x162c2408584802f 0x16c424085aa8033)) (q (w 0xcc0bd809c8037 0x151436f860e80f7 0x49a048c0170066 0x614307409d88ca) (w 0x274296852909ae 0xcc0d8841f0122 0x3a4077818f002e 0x24606b807b0512))) (q (q (w 0x137c29b87b71179 0x24400b803308ce 0x1ec14480ef031e 0x13c20e85b301ae) (w 0xdec388409181ae 0x47400c84210b4e 0x7c410b80910072 0x5c06b807b050a)) (q (w 0x6606b800d0ad2 0xcc011c0230af9 0x16cc06c824d0476 0x251406b8019083a) (w 0x13c3f98017802e 0xd14378401981ae 0x13e23d85108067 0x16d423d83c10b61)))) (q (q (q (w 0x10ac003407b875e 0x13e02785148123 0x1ea04ec6750515 0xcda00bc0170032) (w 0x44441e401980ee 0x35c00b8555001a 0x74c097841a81b3 0x3be06b82850d96)) (q (w 0xa1409a807b0fc1 0x1ef406b80170aaa 0x35c142872501de 0x9421583aa81df) (w 0x35c00b85550252 0xda41cc80d88213 0xfdc1fa81290212 0xa241bf82850c5a))) (q (q (w 0x3bc06b80170aaa 0x1ec0a240d98f7a 0x3f4006821d02e6 0x15414281f104e2) (w 0x155414480ed009e 0x63c3e480d7002e 0x3be06c81230f7a 0x4fc24e83c90615)) (q (w 0x6a407780250e86 0x13c3e4805503c2 0x3b410e80d90246 0xa14144818f03e2) (w 0x11ac00b8555001a 0x2512012c7bd01ae 0x5c2aa8025032e 0x1d4422c402581ae)))))) (q (q (q (q (q (w 0x3420f844108ba 0x9413480170aaa 0x1e419b40d981ae 0x342b7815b0b06) (w 0x3ea076c09901ae 0x18ec4a380d91046 0x5c2aa802504d2 0x9a400d40d981ae)) (q (w 0x42606b802501df 0x43606b88810049 0x9400b86670aa9 0xdf4495411181ae) (w 0x5c2aa82870c76 0x117c06b802504d2 0x9408884190212 0x155406c87fd021a))) (q (q (w 0xa040b94025802e 0x5c2aa823b08ca 0x10742d981b1004a 0x5bc1de40d980f6) (w 0x15f400b855501b2 0x15a406b8025049a 0xe206cc0d7001a 0xe606b892f0f4a)) (q (w 0x16401c81250fa1 0x10842d3862300b6 0x8a01cc0d7001a 0x8ec06c8175025a) (w 0x155420e85b3049a 0x35c03d8025002e 0x195c06b800d0ad2 0x9412b80170aaa)))) (q (q (q (w 0xd4c133402381ae 0x101c2d484110bee 0x169c2d6838b03ce 0x9fc2328421083e) (w 0x10742d980230b5e 0x15540cb801b128a 0x6c406b8025002e 0x65c4a2841d0b66)) (q (w 0x6e06b80170aaa 0x1ee06b87270049 0x116c41e80fd0e61 0x9412680170aaa) (w 0x6c400d802301ae 0x3b42a040d98b66 0x94126825d0812 0x104404a801b01ae))) (q (q (w 0x108401c85a701b2 0x107409085b308ae 0x9a40118025049a 0x188c0708215024a) (w 0x5c2aa801b00f6 0x9343f0403981ae 0x35c00b8555004a 0xa5400540958046)) (q (w 0x169c07e8021095a 0x4c4213817302ea 0x89c112812d026e 0x4643e480ff00ee) (w 0x11c1f78879009e 0x9412e823b08ca 0x250401184250226 0x1c6c04a828b01c2))))) (q (q (q (q (w 0x5c2aa803900f6 0x1cc2005c0d70036 0x20f420780fd0352 0x109c1f983e308aa) (w 0xa2c070800b0242 0x94126800d012a 0x155403d871b0046 0x2e00d80d7002e)) (q (w 0x1cc42188053061d 0xe0441e80fd0216 0x3409083f707e6 0x9412680170aaa) (w 0x6c01c807b0046 0x35c00585b30362 0x1f2407f8018809f 0x974070804f008e))) (q (q (w 0xe403d871b004a 0x2c2d9801b01ae 0x2c3f0828a8017 0x1ec0118025049a) (w 0x6c06b80170aaa 0x5e03b85308017 0x2c077800b0f79 0x35c006856901ae)) (q (w 0x35c012824d0afa 0x229200cc2090017 0x2c23c401b884a 0x9600584d28047) (w 0x12fa01cc3350a75 0x2c47440478016 0x1ee2dd8590809f 0x23da04ac7750a75)))) (q (q (q (w 0x2d426a40d78016 0x2e427c40b589b2 0x250a05ac0b50196 0x2c39c40d98016) (w 0x3be2de85a481db 0x3fe29d80290b49 0x16ca084c1b90b65 0xfec20d410d881e)) (q (w 0x44e005827a8223 0xde208cc3fb0381 0x2c1ba411b8016 0x48e005843a823b) (w 0x10e2093c00b087d 0x2c1bb412f8016 0x4d600586388263 0x181a09bc3fb0da1))) (q (q (w 0xfec0eb41538016 0x59600584d082b7 0x1d120b3c00b0d51 0x2c401416f8016) (w 0x5f61fd87f682eb 0x19420bfc3fb08e9 0x2c413418587f6 0x64e005879c831f)) (q (w 0x1d720d1c3fb0ed9 0xfec43541a787f6 0x6b61fd85fa8357 0x19da0d7c00b0fbd) (w 0xfec1ae41b38016 0x6ee005891a8373 0xfa0dec3fb1249 0xfec1e1403f8016)))))))) (q (q (q (q (q (q (q (w 0x7060058242837f 0x16320e5c00b0c11 0xfec49941cd87f6 0x2c1ca41cf8016) (w 0x79e005863683af 0xaea0f4c00b0899 0x1382005c3fb0016 0x7d415141eb9166)) (q (w 0x1ed42f341ef91fe 0x7de404801883e7 0x1f02103c32d061d 0x5f440042098222) (w 0x340cb8485049a 0x196c0dc848482fb 0x5f60be875f049a 0x3ec070863b0411))) (q (q (w 0x340d181390992 0x26c10341a3849a 0x1a2a04dc0e101b6 0x26a06dc24d10ea) (w 0x20c0d180db0842 0x26e242817d0112 0xd4404d81f70ad1 0x1e8c2d785a507aa)) (q (w 0x9206dc42f0dd6 0x1bac2d2809b1012 0x14bc00c417d9016 0x5f60be87e88347) (w 0x36c0be83430481 0x174c18c85dc81b7 0x6e6040822882fb 0x175a103c3d70aa9)))) (q (q (q (w 0x157c00c4209912e 0x83606d87da8417 0xc9c10b801100e5 0xf4400c4011824a) (w 0x49615881ae80e7 0x1de2072c0e50e19 0x4363b8810d04a2 0x124422787951089)) (q (w 0x16d41d9857d0faa 0x1c361894e835f 0x169c0868411035e 0xd4c2da85ab090a) (w 0x2422086c3c703ba 0x8560aa82118922 0x1c441e3810d08c2 0x1e542238018821b))) (q (q (w 0x20241e3841f0766 0x24220d5c10d0356 0x4340d5817f02aa 0xfcc0a78796842f) (w 0x5fc10b8155078e 0x155210bc10d0356 0x5fc1288217007e 0x53c1dd810d0356)) (q (w 0xf1c08681ab02fe 0x43612f817e807f 0x4ca0d5c39d024d 0x14ea099c0f904a2) (w 0xcd42aa80c50c8a 0xecc12f818f0a3e 0x15f40bf8591078e 0xf1c09980a90ce6))))) (q (q (q (q (w 0xf1c0d785aa831f 0x233c48c81dd031e 0x63c10880f501f2 0x2a433980c70c42) (w 0x6bc0cf8210835f 0x31427141af831e 0x8662c88315042f 0x67c10c421d85c6)) (q (w 0x19cc0d7821d07ea 0x85405483c708c2 0xbfc076418f831e 0x15541ee81af8afa) (w 0x7fc1da879b110a 0x97c12883c7018e 0x31e12d814f02aa 0x164428f82e3042d))) (q (q (w 0x96c0aa80c707ea 0x31e01f83c704be 0x15ec28d80c90b09 0xe2410e83848193) (w 0x85e13480a9064e 0x85c10cc8910b21 0x1ec2d5421784d2 0x57203dc18f04d2)) (q (w 0xed400e85a5054a 0x3441c584e3033e 0xecc2d585910b5a 0xc7413485a9083e) (w 0x63c063807b078e 0xc142d3401d807e 0xc8c20f81070b5a 0x85c1ac83850622)))) (q (q (q (w 0x31c18e801d0b52 0xfc1e380a9031e 0x112431681a2803b 0xac412f83c7063a) (w 0x202401f841f0302 0x31e086807b84d2 0xbd42d381f5129d 0x104400c82410a3a)) (q (w 0xf1c230835908ba 0x1f74404803f04be 0x8c03d87f90aaa 0xfc3fc85550fba) (w 0x31c248880900f6 0xd6a011c10f0c5a 0xf1c23083f506fe 0xfc12d8673033a))) (q (q (w 0x11240fb807b8046 0x4e449440c7807e 0x6443c2864901ea 0x31c2d683db0aaa) (w 0xf4c1d9410d83ba 0x24dc2cd410f878e 0x8c08783c50a52 0x436086803f00f6)) (q (w 0x1ec0868809039d 0x4c415b410d807e 0x4c4327410f9012 0xeca087c1dd021e) (w 0xd14087866b07aa 0x5fc18082c9018e 0x434011841f0266 0x31e1e3801d00f6)))))) (q (q (q (q (q (w 0x43420f83c702b5 0x7d409740c7818e 0x14c40f98130821b 0x2054098410f8592) (w 0x7401f810f021a 0xfcc1ce807b0046 0x43e1e383f50592 0x43c2f3810d0b31)) (q (w 0x1ec1e383f3073a 0xd6a086c0c70e22 0x4340aa8461007e 0x1dc2011c023078e) (w 0x31c0118411042a 0x842011c0c70e22 0x62086c0c70e22 0x1ec0118809059e))) (q (q (w 0x1fbc0f786a4821f 0x774248810f0546 0x1ec404801d007e 0x761e3821f018e) (w 0x138c248802700ad 0x19ac3168867090a 0x155400e82c905ba 0xfc086819f0322)) (q (w 0x11a00ec0c70046 0x15f4248813d117e 0xf1c00e85a90766 0x31c03d8809007e) (w 0x8e04d8006803b 0x15942b783d30395 0x216c2d540278ae6 0x11e05885aa807f)))) (q (q (q (w 0x7042d740578a76 0x18b42aa80970afa 0xd5c054871d10d2 0x63c02b870504ba) (w 0x26e006856904d2 0x2a402b825d111d 0x26e29d803f0136 0x140a058c3d101b1)) (q (w 0x26408a83150156 0x2ae055851e818f 0x26c05b80730bc5 0x21ec2aa83570892) (w 0x1f2c00687e304ba 0x2a404c80c706b2 0x4340398510821b 0x15541ab84490136))) (q (q (w 0x343f1825d10f6 0x26406383590f96 0x33427740c78152 0x20340e782070d12) (w 0x1d5c0cb81d30aa2 0x9a4101877b0de6 0x1c12e80a90136 0xd5c281800d0ad2)) (q (w 0x23143e7409b86b2 0x1ddc2c2410d8bb2 0xa1c0f886d9021f 0x4341e8855510d2) (w 0x164003825d0152 0x1662d3800d0ad2 0x1c43e18869021d 0x16400c800d0152))))) (q (q (q (q (w 0x112412e80070136 0x1661ac83570a06 0x16441ac88430b55 0x1cc2d8405980b2) (w 0x112443487570aaa 0x80c186835704ba 0x1b4c31685e880e3 0x26e2aa814d0382)) (q (w 0x65c0b683bd0939 0x5ec22480210136 0x16aa04dc00d0de6 0x29605480a507fa) (w 0x974210842b0135 0xd6406a810f014a 0x80c1ab825d0ef6 0x164006856900e2))) (q (q (w 0x166063853b0152 0x140c2c880cf0b55 0x1661ac805900e3 0x1662026c0cf0099) (w 0x136281804d0c86 0x6204dc0590431 0x23a052c4490f86 0x296052886f01b6)) (q (w 0x169c00384b50af9 0x3405240d5868a 0x10ac16740a586a6 0x2a428f80d5014a) (w 0xd4c2d4809b00b2 0x29605f84e28137 0x26c05280590a3d 0x26e063853b0a06)))) (q (q (q (w 0x242a052c9010a85 0x140c04d85ab00b2 0x26e42685aa80b3 0x192c0d385530415) (w 0x73a03dc00d00f6 0x15a4137809b06a6 0x235c2d840c7801a 0x83c03d80c707a2)) (q (w 0x1124008800d0ad2 0x2a402c809b06a6 0x16940478632818f 0x1f542d88019079e) (w 0x340638555032e 0x2a404d83530892 0x147c45b857c811f 0x23c144823b0b52))) (q (q (w 0xd4c224800d0ad2 0x1ec0c480a90136 0x2a400680110ad2 0x26c1a9844900b2) (w 0x138c062851e8023 0x4617880110b22 0xb8c49d80d70b61 0x15f203dc3530892)) (q (w 0xc942d380070296 0x1f8c2d4807b0712 0x14ec0578591001a 0xd140548353062a) (w 0x16aa008c01100b2 0xf3c2bb407b9082 0x26e0688590811f 0xca2062c4e30b56))))))) (q (q (q (q (q (q (w 0x1d4c17240c7883e 0x93c2d482a703be 0x16bc36180fb091e 0x252c07e8809102e) (w 0x15a420f810b0f46 0xa9c2d240d1885a 0x1d432e82e50b5e 0x5942d440d59296)) (q (w 0x169206bc5af0b4a 0xc42d485af02ea 0x3541a180071012 0x35a018c5a70062) (w 0x98c0df40d78686 0x202406b80750112 0xc40bb817b000e 0x169c06885690f46))) (q (q (w 0x28a044c007085a 0x16d2068c0a901aa 0x1e8c01880d10112 0x10b42d3841f0ad2) (w 0x15a43d18031058e 0x27a018c555085a 0xa22044c1f50632 0xd5419e40d18496)) (q (w 0xccc2ef408b8116 0x35e05e859e81ab 0x4362ec83cd0ba9 0x13fa087c71d0a75) (w 0x492099c537016e 0x73400c4125865e 0x4f636c85828273 0xabc035804900d9)))) (q (q (q (w 0xa416385a48093 0x1ae07a813a8053 0x140427080b30a71 0x1cac28140b5816a) (w 0xd1c26540f58a76 0x343ea413b8692 0x8e03180230297 0x154c27d826f09f9)) (q (w 0x169c18d81da82ab 0x5543e180e105ce 0x56e031800d0046 0x1ad416680a90235) (w 0x1f0c07082e701be 0x18c00680230fb2 0x1afc137856282bb 0x56c0ae83210842))) (q (q (w 0x18c3e180e105ce 0x8e006802302aa 0x1552031c00d0419 0x154c06f80e10126) (w 0x19405480230a66 0x52c031800d0296 0x8c00387d48047 0x123c3f34023801a)) (q (w 0x5e2031c26d0046 0xc142d440658046 0x1f6406e881b00c6 0x16b421785a708c6) (w 0x108c2da81510b56 0x18e01187e7085a 0x1f9c03186dd0141 0x18e13680650046))))) (q (q (q (q (w 0x18440d834309e5 0x174029842d0fb2 0x108c23180230fce 0x206c182406580c6) (w 0x19432e80610b5a 0x18c02e84630846 0x8c3f387d9085a 0x8c404856904da)) (q (w 0x6202ec1b30047 0x18614780198046 0x782031c023039d 0x6542cf40658046) (w 0x3761ed80188127 0x6206fc3450375 0xacc18440e18c3a 0x1bea0a5c05b0236))) (q (q (w 0xbbc01941558046 0x36645880d88067 0x4ea035c18d00d5 0x49c08e81c7053e) (w 0x4ee0a980650246 0x44a0adc02302d1 0x8c0f141138046 0x59601181de82bb)) (q (w 0x5ba0b4c02303c9 0x8c422416d8046 0x96011802482df 0x11fa04fc023013d) (w 0x8c15e41758046 0x5fe01181e682f3 0x2a027c023009d 0x8c039400b8046)))) (q (q (q (w 0x226011808880e7 0x4e2013c023004d 0x8c10041398046 0x62600682f88047) (w 0x1e208ac0990229 0x45405240798132 0x45616b885a814b 0x62018c0db0061)) (q (w 0x16c3c3418d840e 0xb240d583f6831f 0xf3c00c41918236 0x48c2008064833b) (w 0x54112412383ea 0xec411440158446 0x10ac2d3419f8552 0x6c40d3c4cf0347))) (q (q (w 0x6ce37584e48357 0x86a049c1990125 0xa2c239811f1102 0xac00681950026) (w 0x1a405483f10b22 0x1bac2c94013819e 0x5dc0ca8093079e 0x3340d9402b8056)) (q (w 0x24e06780130056 0x13c40cb87d702ed 0xac0fd8093079e 0x33403483710026) (w 0x97448f4013819e 0x2dc009853a8057 0x24e17087688027 0x1c1c2a3853d0a92)))))) (q (q (q (q (q (w 0xf7410380690f96 0x16c208fc55507a2 0xae2aa83d10056 0x1d5c0228035003d) (w 0x245c01682e1034a 0x1a4054802b122a 0x47c2aa83d107ba 0x16441b880b70026)) (q (w 0x4e06684e3019e 0x15541e8862d0b61 0x7e37582070b5e 0x1554015c3dd0b49) (w 0x16c2016c50310ee 0xb201ac5a5079e 0x213404a8013003e 0x4c04d84e28027))) (q (q (w 0xb606b8548803f 0x1161cd841f113d 0x1a62bd80bd0a6d 0x14c02d80a70a75) (w 0x4b407e8169120a 0xfb41dc40538362 0x1141cd86a302ee 0x15a4248892300a6)) (q (w 0xd400c40458afa 0x21940dc85a880a7 0xbc15f804305d2 0x15f40d8892300a6) (w 0x18b400e814480a7 0x774096804500a6 0x14e0a08146808b 0x11602980450345)))) (q (q (q (w 0x1244022842d0ad1 0x25608385b0808b 0x16c204dc0ff02b5 0x13c2d240a780e6) (w 0x4fc316803c809f 0x16c41e5816c807b 0xec03740cd8b5e 0x41c28182c7018e)) (q (w 0x9840b385a5127a 0x3c1df841103b2 0xbbc1d1879908be 0x3dc21585a700ce) (w 0x252c2b485af049e 0xf42da812d019a 0x11421680f7083e 0x1d9c03a821f0c7e))) (q (q (w 0x50c248815f0062 0x10b407b841f007a 0x169a01dc0f9008a 0x10ac037c33d01be) (w 0x23443285ab00ae 0x1d9c24880310076 0x3e40a1815f0b6a 0x10b407b841f007a)) (q (w 0x1b0c267403b808a 0x10ac04885a7011b 0x6a408480310a76 0xf40a1815f0076) (w 0x15a407b80f9083e 0x206a01dc045085a 0x614334831100a2 0x4a4095805b060e))))) (q (q (q (q (w 0xe6c29d8067074a 0x57c3d1810b0062 0x3ec08885a70ad2 0x4dc31680a68063) (w 0xbbc31480310aaa 0x124400d85a70222 0x10b42d480450856 0x7a200dc41f0076)) (q (w 0x216c06f40318596 0xcf404885a70b6a 0x21942d5842b083e 0x6e022801b091e) (w 0xee1e583d50129 0x217a01ec05b0d0d 0x62022c591049a 0x15541ed80ff037a))) (q (q (w 0x1aaa028c5550d56 0x15a402880678e92 0x155400d85ad025a 0x2194031405180a6) (w 0x108c2da409187b6 0x14404885ab02a2 0x14600d85ad0aaa 0x14423182370ad1)) (q (w 0x2462aa801b0b5a 0x3fc24786b70031 0x14c2aa83db0122 0x246158801b0b5a) (w 0x15a408183db0135 0x11204dc2b10aaa 0x5ec31685b102c6 0x26c35580ef0c1e)))) (q (q (q (w 0x40c09682b10122 0x14402984630ad2 0x1162aa801b0b5a 0x118c2b4812d00cd) (w 0x155400d85ad00a2 0x17ca022c0450b4a 0x16a4028c33d06ae 0x15f402286eb0326)) (q (w 0x19e118834280a7 0x1e8c00c80010d6e 0x14e02285a500a6 0x169c048c36b0b69) (w 0x24f416484850e22 0x7542d286ed0b56 0xbc00f801b00a6 0x1bb42d58045058e))) (q (q (w 0x169400d805303aa 0x14e00d8794803f 0x26e0298063003d 0x24f4174862d0015) (w 0x1694017809b10ca 0xb1c029801f008a 0x16b402e801f8b4a 0x1e8c35b40538036)) (q (w 0x114029809b85fe 0x22e0458342814f 0x16d41df83e50b61 0x235414783b90c5a) (w 0x21942d5801907b2 0x16b400f83d9091e 0x200dc0510036 0x6c3d1805300ce))))))))) (q (q (q (q (q (q (q (q (w 0x15da00dc0a7008a 0xf3c2ec401f925a 0x6c439940538b6e 0x18341cb822880cf) (w 0x7c407e8164814f 0x8ec096828502e6 0x31e0d886910452 0x14ea066c8d10a6d)) (q (w 0x3c1a640cf816e 0x33c05480590406 0x1084061851f090a 0x16610f8138801f) (w 0x177a007c00f0a05 0x3c2d540c38856 0x7040a085ae819f 0x57c2be84850896))) (q (q (w 0x37e225801881af 0x57c022800d0919 0x57c022874281df 0xa1c0d08040808b) (w 0x3bc022822d10be 0x10605480d70492 0x1161ee83d10129 0x25627180bf0a3d)) (q (w 0x121205fc0410a06 0x11405f80d78272 0x9340a640bf819e 0x2fc0af84330152) (w 0xdc05140ef8082 0xdc0418094806f 0x57c28180ef0dda 0x2a406780bf0082)))) (q (q (q (w 0x6201bc3030d7a 0xef422580418a5e 0x15f400d842b090a 0xdc2aa86eb01b6) (w 0x10cc3f8821a806f 0x21a40e886bb0036 0x20e00680a91282 0x25629d80b309c5)) (q (w 0x16ac01b80830a06 0x2a41414083801e 0x2ce1ed80c28147 0x16424887c702b9) (w 0x1612059c0b3001a 0x28c0f880b301a2 0x15a4054854300aa 0xdc0078503001a))) (q (q (w 0x162007c0830aaa 0x3442be8485008a 0x20c2aa80a9001e 0x9542ac857c801f) (w 0x121400d83d100b2 0x15540d285b101f6 0x2a4007819b0342 0x2ac29d400f8106)) (q (w 0x25401b8503001e 0x23c2007c503006e 0x441c24037864a 0x2a40078037064a) (w 0x1e9c07d4011890a 0x15c00787ab01ce 0x46008810f0022 0x1a4201bc3cd01d9))))) (q (q (q (q (w 0x16b42be86d30e7a 0x6c08c842b0e86 0x18c40108555001a 0x342b483eb00ea) (w 0x2a400780110f52 0x1e2407d4011890a 0x1ea4008864b008b 0x177a007c0a9001e)) (q (w 0x1a42c240118e5a 0x16616883a080af 0xfa034c42b0021 0x24dc2424083801e) (w 0x16442be851f0ad2 0x1b3403a8085085e 0x13c2aa4075801e 0x3c02f884a809f))) (q (q (w 0x25600d83bc810b 0x3b2051c0dd0aa9 0x16b42be855507b6 0x13a055c42b0dd6) (w 0x3c2c888430e2a 0x13e2d580850156 0x13e027800f0189 0x23d4042c325061d)) (q (w 0x164427180cb0a06 0x212055c04f001e 0x2a41c4408580be 0xd43cd85548167) (w 0x2fe2d2801b07ba 0x164406086e70a3d 0x3060428503001e 0x3c10c80bf01ad)))) (q (q (q (w 0x13c04280c105be 0x2bc29b404f8156 0x10ac2fe40ab8a36 0x2be17185b10032) (w 0x23c205fc2970a75 0x2b4060c3250152 0x3c02780af016a 0x2be1e7816c815b)) (q (w 0x2b437283d900d1 0x7fa034c00f009e 0x2b4007806901ae 0x5fc0164069809e) (w 0xb6007842b0022 0x4401680370bc5 0x188402b82e10856 0xb6034804f001e))) (q (q (w 0x1a401682df017d 0x1882016c04f001e 0x3c05480b51132 0x1a601680b2806f) (w 0xbc1fb861b0755 0xf6c2d885550332 0xb401b8019079a 0x3c02780690022)) (q (w 0xbc192803e805f 0x3c07a804f001e 0x3c07a402f809e 0x2a444c4037809e) (w 0x42016c037005a 0x13c01786e500ba 0x10ac210800f005a 0xbe03a8240805b)))))) (q (q (q (q (q (w 0x12140e6844b0191 0xb4017802d001e 0x112c05588cc805f 0xb40178485039a) (w 0x304041402d801e 0x3c07a800f0072 0x7ac05c8182805f 0xe6042802e806f)) (q (w 0x6c01c89191121 0xb4017800f0b22 0x16ac08a80a08073 0x3c054804d00be) (w 0x13601c802d005e 0xe402680d300e1 0x3e007802d005e 0x1ec409080f30289))) (q (q (w 0xbe4a58484805b 0x20b408e80050091 0xc840fc806d02ba 0xaa415a891c800b) (w 0x11242ee85c305de 0x12625884c08073 0x136356813d0add 0xc1a027c8df0031)) (q (w 0x1ab42c1405f8246 0x16e2036c58500d3 0x34035407180ba 0x1d630185d280d7) (w 0x17d2036c05b00d9 0x20e33183190796 0xbbc04084930f19 0x2162d3817d062e)))) (q (q (q (w 0x62050c1ad0031 0xf4c2fa40ab81aa 0xf4c2ba40ad8bde 0x170413b805b0167) (w 0xe601c858e816b 0x2e62bb83cd0ae5 0x6205fc14f01f5 0x18c24840c185ee)) (q (w 0x30c1ea82928187 0x316390811a8187 0x15fc2b5833b0355 0x197c02f40c98186) (w 0x1bb42d3805b0b1e 0x3242bd85650856 0x6c40cf405f885a 0xbbc04085790bea))) (q (q (w 0x6c40fa81c48197 0x15c2067c64d0632 0x26406788a1018a 0x159c01e8598819f) (w 0x169c37680cb019e 0x324316805f0856 0x17e0318449085a 0x32615f82e102d5)) (q (w 0x17e2d4805f0921 0x30c2d285ed052d 0x2bc2c5405f80be 0x6742c540c38afe) (w 0x7c0d340cb8afe 0x17c00fc5770386 0x62c08940cf815e 0x22604481a281a3))))) (q (q (q (q (w 0x33c2df85c30ad6 0x33e02f8449085a 0x16e42f183cf0325 0x112402f80cb019e) (w 0x33e02980188197 0x32e224805f0196 0x7e02f842d003d 0xd6407240af815e)) (q (w 0x133c11f85050b4e 0xcec0d8869100ce 0x20405785c30ad6 0x32c02f842d0186) (w 0x19e224805f019e 0x1612057c42b0cbd 0x27e05781b5013e 0x228420584990109))) (q (q (w 0x179c22485a705de 0x10ac042c5790362 0x27c03183cb071e 0x27e224842d003e) (w 0xb6c215836b0b4d 0x13aa061c64f03d6 0x30c06884dd0112 0xf442aa809f05aa)) (q (w 0x19c224801f00c6 0x2242b7409f885a 0x27c2ee85d90ba6 0x226216844900be) (w 0x1554241881309bd 0x16d42b281b50c22 0x19c2168089003e 0x16d40fa8568803f)))) (q (q (q (w 0x169c364856880cf 0x10b400f80670856 0x19e02f85b0803f 0x19c00c83cf0b49) (w 0x193c36440678892 0x26402b842d0ad2 0x7c00780bd0b4e 0x15a401b86d880af)) (q (w 0x15f405885551026 0x10b42b4805b0b62 0x169c224805f0132 0x15c033801f001e) (w 0xde0c48192803f 0x15ea02bc03d0345 0x10d42044037806e 0x169c033c8a1099e))) (q (q (w 0x159c044c1b10856 0x167c2bd8597006e 0x124402f801f0b46 0xde04c8050803f) (w 0x23c2b5401f803e 0x23e04c808a80bf 0x27e2c7816f0b09 0x2c62c781bb0b09)) (q (w 0x30e2fa83cb0bf1 0x2c619e83450161 0x2a065c04b0031 0x33e316801f0c92) (w 0x7c2ee80ad0325 0x18b400f8151015b 0x3540b640d1819e 0x9c2ba40d38ba6))))))) (q (q (q (q (q (q (w 0x18b400f80d301a2 0x3464a58178804f 0x7d4089817b014d 0x6c44a580a78102) (w 0x34438587dd0aaa 0x9c316801f015a 0x2cc2b94027819e 0x9e01b8026815b)) (q (w 0x9c00f81b7013d 0x6c4053409f8892 0x2e4086855d0892 0x18c1c3820502a2) (w 0x144013801f013e 0x1bb429740278132 0x18b4013801f0032 0x18e0ea8018804f))) (q (q (w 0x1644491801f004e 0x27e1298018804f 0x229a053c0270909 0x4bc17e823d030e) (w 0x1a6c09381550c5a 0xa8c04b811302f6 0x118c47f81ef08a2 0x15f400c801f02e2)) (q (w 0x14604c8051004e 0x4ea059c77d0375 0x2b405a831903ea 0x169c31680d50e16) (w 0x1442318099014e 0x7c13c801f004e 0x1442da81d500a2 0x27a013c037003e)))) (q (q (q (w 0x7c01387ef0c5a 0x144457819280a3 0x7c013857b0b2e 0x7b42aa4027806e) (w 0x1461ed82050d66 0x9c04c80590031 0x264008862100a2 0x4601380bd003e)) (q (w 0xbfc028c2cf0031 0xfa008c01f0022 0x26404580270132 0x12ca008c5910022) (w 0x1ea407d401f80fa 0x9e07587890c96 0x5a201fc0df0af9 0x124202cc15b0442))) (q (q (w 0x1bc2bc407d807e 0x12c4250406f801a 0xbb414c8009055e 0xc1c184811b023a) (w 0x65c3e98664813f 0xf5c103809f0106 0x3f41b885a70b5e 0x29e3be811c8107)) (q (w 0x4c412283df05a5 0x2d401384f4816b 0x5040af833d068a 0x2cc053881f0626) (w 0x63c08b8083075e 0x1f41c784cf03e2 0x169c02d83710562 0x16aa037c06f0362))))) (q (q (q (q (w 0x15f4248806f011e 0x1c64245406f8856 0x20e0f881f90516 0xa64157801f0451) (w 0x20b40dd81610202 0xc1c176818f0612 0xc640d8805b08da 0x341ee856b0b86)) (q (w 0x63c08b809e803f 0x27e0d8805b0e6a 0x1f4037801f071e 0x21dc00b8336814f) (w 0x170c1e785f9032e 0x16c053881f0632 0x1f400f855502ae 0x5e1b885a700de))) (q (q (w 0x15fc2b2865f0295 0x1f40068371002e 0x178a00bc5a700de 0x125200fc5b9079e) (w 0x5411481c90292 0x41424f800300fe 0x63c1848009022e 0x16c183873505e6)) (q (w 0xe015846d0362 0x149a004c865003d 0x14c200ac81f10ee 0x7c4041828b01d2) (w 0xcdc03b8015099e 0x15540018009032e 0x55c02d81b10056 0xe3c00b857d0b4e)))) (q (q (q (w 0x1244215806f00fa 0x38c3f282868007 0x1cfc1f1851904ba 0x19342b782ef0f9e) (w 0x261b88099001a 0x562ec803d0bf1 0x27c0be83190109 0x2400a83cb07a2)) (q (w 0x10ac1b8800d0b4e 0x26001807d071e 0x15941b8806d0b4d 0x24057842b001a) (w 0x1244004c3710006 0x3432680c4802b 0x7e4026401786e2 0x20418c88770a12))) (q (q (w 0x65c19b890700f2 0xa4a00fc05b001a 0x5400b801f040e 0x562d3807d0006) (w 0x16c00a80af00d1 0xdc400185a7002e 0x16da00ac4910856 0xf742b585c300ae)) (q (w 0xc03e800d0aaa 0x18b402f4017802a 0xae03e800d0f22 0x54015801f0345) (w 0x15f400b80090006 0xf442d840098922 0x264064807d0aaa 0xbdc04480c2802b)))))) (q (q (q (q (q (w 0xbec02440178412 0x1bc414d838d055a 0x228448e840b0552 0x68c0d885a905de) (w 0x5c1d7846d071e 0x15f403e800302ae 0xcdc0838074802f 0x55c0d182b100b6)) (q (w 0x5c0cb80030012 0x26248857d002a 0x16a40d880670071 0x55c004800300fa) (w 0x107c248857d0346 0x5042af800a8007 0xa2c0ca810e8013 0xb54009400b8152))) (q (q (w 0x24001803f0b56 0x16c41e585ae8013 0x22c0044015807e 0x1eac02240178132) (w 0x169a00fc0a904b2 0xae2b4800f112a 0xae01580330709 0x3400785a70152)) (q (w 0x242be80170b52 0x112c06c40098006 0x5e004800d0ad2 0x161406681cd01b1) (w 0x342b48099002e 0x137a00bc0090006 0x161405d8133004e 0xd4001809901be)))) (q (q (q (w 0x5e00b85550012 0xac0294027811e 0x3c2d380a9004e 0x2400b80df001a) (w 0x16ba004c57d0006 0x37c0a08017840e 0x9c33a800a804f 0x342b4805b0132)) (q (w 0x9e001800f0b4e 0x9c2c281390199 0x211a015c0030132 0x5c1ee857f05c2) (w 0x137c2aa81a50056 0x33409980bb003e 0xc04c80270b0a 0x65c04e40278012))) (q (q (w 0x37c08383dd0aaa 0x342b4805b0152 0x24001800f0b4e 0xe248857d004e) (w 0x16b2004c8d301c2 0xc03140278006 0xb6c40881fc8057 0x5f40a982c90eb6)) (q (w 0xdc45384850b4e 0x112c22885ab051e 0x50400440338056 0x84c05240338066) (w 0x2c239825d01f6 0xde0ca80a910d2 0xdc383801f0555 0x7e001809900d6))))) (q (q (q (q (w 0x40c02c80210051 0x3c2d3805b004e 0x1554236800d0ad2 0x24019802b003e) (w 0x154002869c8013 0x1ba443b850d00fe 0x27a002c00300ee 0x1ba443b800507fe)) (q (w 0x16bc03b801907a6 0x65c063800302be 0x2b400c40058012 0x16001800d000a) (w 0x1c44016876f03ad 0x3400c83d3090a 0x240cb85af0006 0x162d7818d000a))) (q (q (w 0x16ac002862d0011 0x1f8405f8928800b 0x65c005828908e6 0x2a40018099001a) (w 0x3400b8018801b 0x1412006c0050012 0x9f410981ed00ba 0x1ac23980fb02b2)) (q (w 0x2a404c81970016 0x4c049889a8017 0x3400585550032 0x140048003016e) (w 0x21440f68070801b 0x2ac05185df0016 0xc002800d0bbe 0x18b446940058012)))) (q (q (q (w 0x162be8009000a 0x142004c0b90031 0xbfa001c0050006 0x1404c80030116) (w 0x1637585548007 0x2e00c86eb002d 0x2c00187470a75 0xc29d801b076e)) (q (w 0x16bc46980248007 0x6c00185a5077a 0xf3405040038afa 0x1552005c5490a8a) (w 0x205c2aa400d8dc2 0x4e0218554801f 0x155200fc07b0aa9 0x57c00b40218136))) (q (q (w 0x960af80c8802f 0xec013c0950b5d 0x121446085a68053 0xb600189348057) (w 0xce00180110a75 0x5201bc0030b21 0x2540604015812a 0xdb41cf802a8073)) (q (w 0x237c2c5857b002a 0x1244001828f012a 0xae00a85850072 0x25417b81dd0195) (w 0x234c031402b8056 0x54248802b012a 0x16bc1ea800e802b 0x3e04a8033007e)))))))) (q (q (q (q (q (w 0x1702015c1750a99 0x254470802b0922 0x3c01b80030022 0x360a2800c8057) (w 0x163c0ba80b10c31 0x169c01b80950b12 0x25a01cc00f090a 0xac00c80950682)) (q (w 0x8c18c81908077 0x774001826302f6 0x8e2d381f5002a 0x8c46f87ad0bcd) (w 0xdc04a80390076 0x14297800f090a 0x3c04a802b0922 0x124400f800c8047))) (q (q (w 0x2540ee80230a76 0x540018011003a 0x14020400d801e 0x12c00780330922) (w 0x360ee8095001a 0x22ec1b6400f805a 0x40d4800d006e 0x110c248401d812a)) (q (w 0x13c007801d012a 0x3404a8017012a 0x602007c061001b 0x3400a85ad07b2) (w 0x107c006400f801e 0x44005400d801e 0x22005c0050006 0x5442a14009801a)))) (q (q (q (w 0x4400685350a9a 0x118c2b4400f8006 0x15a2005c00b001a 0x5e2168015801a) (w 0xa3c004400b8016 0x107c00584230016 0x49400a40098016 0x3c00980f08017)) (q (w 0x108c00180110012 0xe00b8005002a 0x5c00188b90015 0xf6403085b48007) (w 0x15a421685ad02a2 0x16ac00185a5001a 0x16941ec81af10ca 0x15a421685ad0006))) (q (q (w 0x260438003801a 0xa005c48f0005 0x1c001400d86a2 0x16ac02380308007) (w 0x1ada003c3430012 0x3e00d8009877a 0x16c42d280070032 0x21940074007806a)) (q (w 0xd400c853b000e 0xd140238134800f 0x16ac010833d0dfe 0x1c00580088023) (w 0x1e01a80190036 0x169c003862d005d 0x19400186c2800f 0x1c44003830300b6))))) (q (q (q (w 0x6a44aa85691296 0x3429d80950002 0x6404a86b70686 0x169404a85af07aa) (w 0x169c1de802e800f 0x9400340098036 0x16c40048072801b 0x6a40464009801a)) (q (w 0x252c00080030e22 0xc0c19780950ad2 0xf4429d8019000e 0x6004800d0b62) (w 0x9a001c8650d6d 0x2c007801907ae 0x1400340018002 0xb1c00340058002))) (q (q (w 0x2e15f80068013 0x20a2006c0050a75 0x1e00480070002 0x42004c2c90015) (w 0x3400080090006 0x22fa000c019012a 0xe04a80010856 0x445f841f0121)) (q (w 0x16ac08780030b4e 0x1400380950012 0x10052 0x0) (w 0x0 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1.H3 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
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
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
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
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1964 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2282 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2918 := (m.upC 56 0 [57, 60, 40] (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2931 := (m.upC 56 0 [60, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2942 := (m.upC 56 1 [57, 58, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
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
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h95 h97 h123 h125 h126 h128 h143
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := posOk (f:=f) (i:=97) ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mpr h97)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u143 := posOk (f:=f) (i:=143) ((endpointIff z 14 (by decide)).mpr h143)
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u97 (R u65 Z27 65) 97)
  have u69 := (R u97 (R u65 Z30 65) 97)
  have u73 := (R u97 (R u65 Z32 65) 97)
  have u18 := Z883
  have u82 := Z884
  have u33 := (R u97 Z1659 97)
  have u34 := Z1712
  have u98 := Z1713
  have u100 := (R u98 (R u97 Z1730 97) 98)
  have u102 := (R u98 (R u97 Z1731 97) 98)
  have u106 := (R u98 (R u97 Z1732 97) 98)
  have u59 := (R u123 Z3018 123)
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u205 := (R u143 Z3460 143)
  have u208 := (R u143 Z3462 143)
  have u210 := (R u143 Z3463 143)
  have u212 := (R u143 Z3464 143)
  have u213 := (R u143 Z3465 143)
  have u215 := (R u143 Z3467 143)
  have u216 := (R u215 Z3620 215)
  have u167 := (R Z3688 u216 216)
  have u171 := (R Z3724 u216 216)
  have u173 := (R Z3741 u216 216)
  have u214 := (R u213 Z3763 213)
  have u176 := (R Z3764 u216 216)
  have u179 := (R Z3791 u214 214)
  have u181 := (R Z3808 u214 214)
  have u211 := (R u212 Z3830 212)
  have u184 := (R Z3831 u214 214)
  have u185 := (R Z3840 u214 214)
  have u209 := (R u210 Z3861 210)
  have u188 := (R Z3863 u214 214)
  have u207 := (R u208 Z3875 208)
  have u206 := (R u205 Z3881 205)
  have u191 := (R Z3885 u214 214)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R u97 Z3990 97)
  have u81 := (R u97 Z3992 97)
  have u50 := (R u97 Z4089 97)
  have u114 := (R u97 Z4090 97)
  have u99 := (R u98 (R u97 (R u65 Z1689 65) 97) 98)
  have u101 := (R u98 (R u97 (R u65 Z1692 65) 97) 98)
  have u105 := (R u98 (R u97 (R u65 Z1694 65) 97) 98)
  have u113 := (R u98 (R u97 (R u65 Z1695 65) 97) 98)
  have u131 := (R Z3343 u209 209)
  have u133 := (R Z3363 u207 207)
  have u140 := (R Z3432 u206 206)
  have u151 := (R Z3540 u211 211)
  have u155 := (R Z3575 u209 209)
  have u157 := (R Z3591 u207 207)
  have u160 := (R Z3614 u206 206)
  have good : Claims4 f s2577931 := ⟨⟨⟨⟨⟨(R u1 Z9 1),Z1421,Z2922,(R u1 Z9 1)⟩,⟨Z634,Z1649,(R u63 Z3272 63),Z634⟩,⟨Z934,(R u34 Z2135 34),Z3925,Z934⟩,⟨Z1190,Z2479,Z4054,Z1190⟩⟩,⟨⟨Z300,Z1465,(R u127 (R u123 Z3050 123) 127),Z300⟩,⟨(R (R Z773 u95 95) u111 111),(R u34 Z1812 34),Z3505,(R (R Z773 u95 95) u111 111)⟩,⟨(R u82 Z1000 82),Z2242,Z3949,(R u82 Z1000 82)⟩,⟨Z1225,(R Z2670 u50 50),Z4076,Z1225⟩⟩,⟨⟨Z399,Z1512,(R u123 Z3101 123),Z399⟩,⟨Z789,(R (R (R Z2006 u99 99) u101 101) u111 111),Z3773,Z789⟩,⟨(R (R Z1070 u69 69) u81 81),(R (R (R Z2326 u101 101) u111 111) u125 125),Z3971,(R (R Z1070 u69 69) u81 81)⟩,⟨(R (R Z1285 u73 73) u81 81),(R u126 Z2781 126),Z4111,(R (R Z1285 u73 73) u81 81)⟩⟩,⟨⟨Z557,(R u63 Z1557 63),(R (R u126 (R Z3227 u125 125) 126) u128 128),Z557⟩,⟨Z813,Z2047,Z3903,Z813⟩,⟨Z1142,(R u63 Z2390 63),Z4030,Z1142⟩,⟨(R (R Z1364 u59 59) u155 155),Z2859,Z4136,(R (R Z1364 u59 59) u155 155)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z1427,(R (R Z2935 u59 59) u185 185),(R u1 Z104 1)⟩,⟨Z660,(R (R Z1656 u95 95) u128 128),Z3317,Z660⟩,⟨Z948,(R (R Z2195 u59 59) u171 171),Z3930,Z948⟩,⟨Z1200,(R (R Z2486 u111 111) u128 128),Z4060,Z1200⟩⟩,⟨⟨Z320,(R Z1473 u157 157),(R u127 (R u123 Z3057 123) 127),Z320⟩,⟨Z777,Z1867,Z3602,Z777⟩,⟨(R u82 Z1011 82),(R (R Z2270 u100 100) u106 106),Z3955,(R u82 Z1011 82)⟩,⟨Z1235,(R (R Z2696 u100 100) u114 114),(R u97 Z4084 97),Z1235⟩⟩,⟨⟨(R u1 Z411 1),Z1528,(R u63 Z3136 63),(R u1 Z411 1)⟩,⟨Z793,Z2011,Z3823,Z793⟩,⟨(R u18 Z1081 18),Z2331,Z3977,(R u18 Z1081 18)⟩,⟨(R u18 Z1299 18),(R (R Z2802 u102 102) u114 114),Z4118,(R u18 Z1299 18)⟩⟩,⟨⟨Z565,(R u63 Z1566 63),(R u63 Z3235 63),Z565⟩,⟨Z819,(R (R Z2063 u100 100) u102 102),Z3908,Z819⟩,⟨(R Z1155 u151 151),(R u63 Z2398 63),(R u97 Z4037 97),(R Z1155 u151 151)⟩,⟨(R u123 Z1371 123),(R Z2883 u184 184),Z4153,(R u123 Z1371 123)⟩⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u100 100),Z1433,Z2965,(R (R (R Z190 u66 66) u67 67) u100 100)⟩,⟨Z671,Z1763,Z3328,Z671⟩,⟨(R (R Z967 u67 67) u81 81),Z2223,Z3936,(R (R Z967 u67 67) u81 81)⟩,⟨Z1212,Z2604,(R u97 Z4066 97),Z1212⟩⟩,⟨⟨Z346,Z1490,(R u123 Z3068 123),Z346⟩,⟨Z781,Z1958,Z3639,Z781⟩,⟨Z1032,Z2282,Z3959,Z1032⟩,⟨Z1248,Z2716,(R u97 Z4096 97),Z1248⟩⟩,⟨⟨(R (R (R Z510 u66 66) u73 73) u106 106),(R u126 Z1535 126),(R u63 Z3140 63),(R (R (R Z510 u66 66) u73 73) u106 106)⟩,⟨Z797,Z2025,Z3868,Z797⟩,⟨(R u82 Z1108 82),Z2344,Z4018,(R u82 Z1108 82)⟩,⟨(R u82 Z1325 82),(R u63 Z2815 63),Z4122,(R u82 Z1325 82)⟩⟩,⟨⟨Z616,(R u63 Z1572 63),(R u63 Z3240 63),Z616⟩,⟨Z825,Z2077,Z3914,Z825⟩,⟨(R Z1176 u95 95),Z2435,Z4041,(R Z1176 u95 95)⟩,⟨Z1394,(R (R Z2906 u119 119) u128 128),Z4158,Z1394⟩⟩⟩,⟨⟨⟨Z249,Z1443,(R u126 Z3004 126),Z249⟩,⟨Z724,(R u34 Z1800 34),Z3493,Z724⟩,⟨(R u18 Z983 18),Z2229,Z3944,(R u18 Z983 18)⟩,⟨Z1218,(R u123 Z2629 123),Z4070,Z1218⟩⟩,⟨⟨Z353,(R (R Z1499 u95 95) u125 125),(R (R Z3093 u59 59) u188 188),Z353⟩,⟨Z785,(R Z1982 u167 167),Z3697,Z785⟩,⟨Z1051,(R Z2300 u173 173),Z3966,Z1051⟩,⟨Z1268,(R (R (R (R Z2747 u101 101) u113 113) u119 119) u125 125),Z4105,Z1268⟩⟩,⟨⟨Z522,Z1540,(R u126 Z3223 126),Z522⟩,⟨Z808,Z2029,Z3897,Z808⟩,⟨(R u82 Z1119 82),(R u126 Z2371 126),Z4023,(R u82 Z1119 82)⟩,⟨(R u82 Z1334 82),(R u63 Z2823 63),Z4129,(R u82 Z1334 82)⟩⟩,⟨⟨Z622,(R Z1630 u160 160),(R (R u63 (R Z3247 u59 59) 63) u191 191),Z622⟩,⟨(R u82 Z910 82),(R u34 Z2126 34),Z3919,(R u82 Z910 82)⟩,⟨(R (R Z1181 u95 95) u119 119),(R Z2460 u176 176),Z4048,(R (R Z1181 u95 95) u119 119)⟩,⟨Z1404,(R Z2911 u128 128),Z4163,Z1404⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z1423,Z2931,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,⟨Z647,(R Z1653 u95 95),(R u63 Z3273 63),Z647⟩,⟨Z935,Z2170,(R u97 Z3927 97),Z935⟩,⟨Z1191,(R (R Z2482 u111 111) u128 128),Z4055,Z1191⟩⟩,⟨⟨Z308,(R Z1469 u157 157),(R u127 (R u123 Z3051 123) 127),Z308⟩,⟨(R (R Z774 u95 95) u111 111),(R u34 Z1813 34),Z3506,(R (R Z774 u95 95) u111 111)⟩,⟨(R u82 Z1007 82),Z2255,Z3950,(R u82 Z1007 82)⟩,⟨Z1226,Z2678,Z4077,Z1226⟩⟩,⟨⟨Z400,Z1514,(R u123 Z3106 123),Z400⟩,⟨Z790,(R (R (R Z2008 u101 101) u111 111) u119 119),Z3794,Z790⟩,⟨(R (R Z1072 u69 69) u81 81),(R (R (R (R Z2328 u101 101) u105 105) u111 111) u125 125),Z3972,(R (R Z1072 u69 69) u81 81)⟩,⟨(R u18 Z1293 18),Z2783,Z4112,(R u18 Z1293 18)⟩⟩,⟨⟨(R (R Z559 u67 67) u73 73),(R u63 Z1560 63),(R u126 (R Z3228 u125 125) 126),(R (R Z559 u67 67) u73 73)⟩,⟨Z815,Z2057,(R u97 Z3905 97),Z815⟩,⟨(R Z1151 u151 151),(R u63 Z2392 63),Z4032,(R Z1151 u151 151)⟩,⟨(R (R Z1366 u59 59) u155 155),Z2869,Z4137,(R (R Z1366 u59 59) u155 155)⟩⟩⟩,⟨⟨⟨(R Z113 u131 131),Z1428,(R (R Z2938 u59 59) u185 185),(R Z113 u131 131)⟩,⟨(R (R Z665 u69 69) u73 73),(R (R Z1657 u95 95) u128 128),Z3319,(R (R Z665 u69 69) u73 73)⟩,⟨Z950,(R (R Z2196 u59 59) u171 171),Z3931,Z950⟩,⟨Z1202,Z2499,Z4061,Z1202⟩⟩,⟨⟨Z334,Z1478,(R u127 (R u123 Z3061 123) 127),Z334⟩,⟨Z778,Z1868,Z3613,Z778⟩,⟨(R u82 Z1012 82),(R (R Z2271 u100 100) u106 106),Z3956,(R u82 Z1012 82)⟩,⟨Z1236,(R (R Z2697 u100 100) u114 114),(R u97 Z4086 97),Z1236⟩⟩,⟨⟨(R u1 Z426 1),Z1529,(R u63 Z3137 63),(R u1 Z426 1)⟩,⟨Z794,Z2019,Z3848,Z794⟩,⟨(R u18 Z1087 18),Z2333,Z3978,(R u18 Z1087 18)⟩,⟨(R u82 Z1316 82),(R u63 Z2808 63),Z4119,(R u82 Z1316 82)⟩⟩,⟨⟨(R Z588 u140 140),(R u63 Z1568 63),(R u63 Z3236 63),(R Z588 u140 140)⟩,⟨Z820,Z2065,Z3909,Z820⟩,⟨Z1156,(R u63 Z2399 63),Z4038,Z1156⟩,⟨Z1375,(R Z2884 u184 184),Z4154,Z1375⟩⟩⟩,⟨⟨⟨(R (R (R Z191 u66 66) u67 67) u100 100),Z1437,(R (R Z2990 u50 50) u62 62),(R (R (R Z191 u66 66) u67 67) u100 100)⟩,⟨Z701,Z1764,Z3412,Z701⟩,⟨Z970,Z2224,Z3937,Z970⟩,⟨Z1213,(R (R Z2615 u59 59) u179 179),Z4067,Z1213⟩⟩,⟨⟨(R (R Z347 u67 67) u69 69),(R (R Z1495 u95 95) u125 125),Z3071,(R (R Z347 u67 67) u69 69)⟩,⟨Z782,Z1964,Z3641,Z782⟩,⟨Z1038,(R Z2297 u173 173),Z3963,Z1038⟩,⟨Z1251,(R Z2721 u181 181),(R u97 Z4098 97),Z1251⟩⟩,⟨⟨Z512,(R u126 Z1536 126),(R u126 Z3220 126),Z512⟩,⟨Z804,Z2026,Z3890,Z804⟩,⟨(R u82 Z1109 82),(R u126 Z2358 126),Z4019,(R u82 Z1109 82)⟩,⟨(R u82 Z1329 82),(R u63 Z2817 63),Z4124,(R u82 Z1329 82)⟩⟩,⟨⟨Z617,(R u63 Z1573 63),(R u63 Z3244 63),Z617⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z2080,Z3915,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨(R (R Z1177 u95 95) u119 119),(R Z2457 u176 176),Z4044,(R (R Z1177 u95 95) u119 119)⟩,⟨Z1397,(R (R Z2907 u119 119) u128 128),Z4159,Z1397⟩⟩⟩,⟨⟨⟨Z261,Z1444,(R (R Z3015 u106 106) u114 114),Z261⟩,⟨Z751,(R u34 Z1801 34),Z3495,Z751⟩,⟨(R u18 Z985 18),Z2230,Z3945,(R u18 Z985 18)⟩,⟨Z1222,(R (R (R Z2643 u99 99) u113 113) u119 119),Z4073,Z1222⟩⟩,⟨⟨Z386,Z1500,(R (R Z3094 u59 59) u188 188),Z386⟩,⟨Z786,(R Z1983 u167 167),Z3703,Z786⟩,⟨Z1053,(R Z2302 u173 173),(R u97 Z3968 97),Z1053⟩,⟨Z1274,(R (R (R Z2748 u113 113) u119 119) u125 125),Z4108,Z1274⟩⟩,⟨⟨Z531,(R u126 Z1541 126),(R (R u126 (R Z3224 u125 125) 126) u128 128),Z531⟩,⟨Z809,Z2031,Z3900,Z809⟩,⟨(R u82 Z1120 82),(R (R Z2377 u102 102) u106 106),Z4025,(R u82 Z1120 82)⟩,⟨Z1337,(R u63 Z2824 63),Z4130,Z1337⟩⟩,⟨⟨Z628,(R Z1631 u160 160),(R u63 Z3269 63),Z628⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u34 Z2128 34),Z3922,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨Z1182,Z2472,Z4050,Z1182⟩,⟨Z1407,Z2912,Z4165,Z1407⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z1425,(R (R Z2933 u59 59) u185 185),(R u1 Z91 1)⟩,⟨Z648,(R (R Z1654 u95 95) u128 128),(R u63 Z3274 63),Z648⟩,⟨(R Z940 u17 17),(R (R Z2191 u59 59) u171 171),Z3928,(R Z940 u17 17)⟩,⟨Z1192,(R (R Z2484 u111 111) u128 128),Z4056,Z1192⟩⟩,⟨⟨Z309,(R Z1470 u157 157),(R u127 (R u123 Z3055 123) 127),Z309⟩,⟨(R (R Z775 u95 95) u111 111),Z1854,Z3553,(R (R Z775 u95 95) u111 111)⟩,⟨(R u82 Z1008 82),Z2256,Z3951,(R u82 Z1008 82)⟩,⟨Z1228,Z2680,(R u97 Z4080 97),Z1228⟩⟩,⟨⟨Z403,(R Z1525 u62 62),(R Z3123 u128 128),Z403⟩,⟨Z791,(R (R (R Z2009 u99 99) u111 111) u119 119),Z3799,Z791⟩,⟨(R (R Z1074 u69 69) u81 81),Z2329,Z3975,(R (R Z1074 u69 69) u81 81)⟩,⟨(R u18 Z1296 18),(R u126 Z2788 126),Z4114,(R u18 Z1296 18)⟩⟩,⟨⟨(R (R Z562 u67 67) u73 73),(R u63 Z1562 63),(R u63 Z3232 63),(R (R Z562 u67 67) u73 73)⟩,⟨Z816,(R (R Z2059 u100 100) u102 102),Z3906,Z816⟩,⟨(R Z1153 u151 151),(R u63 Z2394 63),Z4034,(R Z1153 u151 151)⟩,⟨(R (R Z1367 u59 59) u155 155),(R Z2880 u184 184),Z4138,(R (R Z1367 u59 59) u155 155)⟩⟩⟩,⟨⟨⟨Z146,Z1430,(R u123 Z2942 123),Z146⟩,⟨(R (R Z666 u69 69) u73 73),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z3324,(R (R Z666 u69 69) u73 73)⟩,⟨Z961,(R u123 Z2206 123),Z3934,Z961⟩,⟨Z1210,(R (R (R Z2511 u17 17) u33 33) u50 50),Z4062,Z1210⟩⟩,⟨⟨Z335,Z1479,(R u127 (R u123 Z3062 123) 127),Z335⟩,⟨Z779,(R u34 Z1910 34),Z3632,Z779⟩,⟨Z1023,(R (R Z2275 u100 100) u106 106),Z3957,Z1023⟩,⟨Z1239,(R (R Z2699 u100 100) u114 114),(R u97 Z4092 97),Z1239⟩⟩,⟨⟨(R Z484 u2 2),(R u126 Z1530 126),(R u63 Z3138 63),(R Z484 u2 2)⟩,⟨Z795,Z2020,Z3849,Z795⟩,⟨(R u82 Z1103 82),Z2338,Z3979,(R u82 Z1103 82)⟩,⟨(R u82 Z1319 82),(R u63 Z2811 63),Z4120,(R u82 Z1319 82)⟩⟩,⟨⟨(R Z590 u140 140),(R u63 Z1569 63),(R u63 Z3238 63),(R Z590 u140 140)⟩,⟨Z822,Z2067,Z3912,Z822⟩,⟨Z1158,(R u63 Z2401 63),Z4039,Z1158⟩,⟨(R u123 Z1376 123),Z2898,Z4155,(R u123 Z1376 123)⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),Z1438,(R u126 Z2992 126),(R u1 Z211 1)⟩,⟨Z707,Z1766,Z3488,Z707⟩,⟨(R u18 Z971 18),Z2226,Z3938,(R u18 Z971 18)⟩,⟨Z1216,(R (R Z2619 u59 59) u179 179),Z4068,Z1216⟩⟩,⟨⟨(R (R Z348 u67 67) u69 69),(R (R Z1496 u95 95) u125 125),Z3087,(R (R Z348 u67 67) u69 69)⟩,⟨Z783,Z1970,Z3642,Z783⟩,⟨Z1039,(R Z2298 u173 173),Z3964,Z1039⟩,⟨(R Z1260 u17 17),(R Z2724 u181 181),(R u97 Z4100 97),(R Z1260 u17 17)⟩⟩,⟨⟨Z518,Z1538,(R u126 Z3221 126),Z518⟩,⟨Z806,Z2027,Z3895,Z806⟩,⟨(R u82 Z1113 82),Z2359,(R u97 Z4021 97),(R u82 Z1113 82)⟩,⟨(R u82 Z1331 82),(R u63 Z2820 63),Z4127,(R u82 Z1331 82)⟩⟩,⟨⟨Z618,Z1606,(R u63 Z3245 63),Z618⟩,⟨(R u82 Z906 82),(R Z2089 u33 33),Z3916,(R u82 Z906 82)⟩,⟨(R (R Z1179 u95 95) u119 119),(R Z2458 u176 176),Z4045,(R (R Z1179 u95 95) u119 119)⟩,⟨Z1401,(R (R Z2909 u119 119) u128 128),Z4160,Z1401⟩⟩⟩,⟨⟨⟨Z287,Z1445,(R u127 (R u123 Z3045 123) 127),Z287⟩,⟨Z752,(R u34 Z1802 34),Z3496,Z752⟩,⟨(R u82 Z997 82),Z2231,Z3946,(R u82 Z997 82)⟩,⟨Z1223,Z2647,Z4074,Z1223⟩⟩,⟨⟨Z387,Z1501,(R (R Z3095 u59 59) u188 188),Z387⟩,⟨Z787,(R Z1984 u167 167),Z3756,Z787⟩,⟨Z1058,(R (R (R (R Z2323 u101 101) u105 105) u111 111) u125 125),Z3969,Z1058⟩,⟨(R (R Z1282 u73 73) u81 81),(R (R (R (R Z2752 u101 101) u113 113) u119 119) u125 125),Z4109,(R (R Z1282 u73 73) u81 81)⟩⟩,⟨⟨Z544,(R u126 Z1542 126),(R (R u126 (R Z3225 u125 125) 126) u128 128),Z544⟩,⟨Z810,Z2045,Z3901,Z810⟩,⟨Z1126,(R u63 Z2385 63),Z4028,Z1126⟩,⟨Z1341,(R u63 Z2826 63),Z4131,Z1341⟩⟩,⟨⟨Z630,Z1643,(R u63 Z3270 63),Z630⟩,⟨Z917,(R u34 Z2131 34),Z3923,Z917⟩,⟨Z1184,Z2474,(R u97 Z4052 97),Z1184⟩,⟨Z1412,Z2918,Z1412,Z1412⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z1426,(R (R Z2934 u59 59) u185 185),(R u1 Z92 1)⟩,⟨Z654,(R (R Z1655 u95 95) u128 128),(R Z3290 u62 62),Z654⟩,⟨(R Z941 u17 17),(R (R Z2193 u59 59) u171 171),Z3929,(R Z941 u17 17)⟩,⟨Z1197,(R (R Z2485 u111 111) u128 128),Z4059,Z1197⟩⟩,⟨⟨Z310,(R Z1471 u157 157),(R u127 (R u123 Z3056 123) 127),Z310⟩,⟨(R (R Z776 u95 95) u111 111),Z1866,Z3559,(R (R Z776 u95 95) u111 111)⟩,⟨(R u82 Z1009 82),Z2268,Z3952,(R u82 Z1009 82)⟩,⟨Z1231,Z2691,(R u97 Z4082 97),Z1231⟩⟩,⟨⟨Z405,Z1527,(R u63 Z3135 63),Z405⟩,⟨Z792,(R (R (R (R Z2010 u99 99) u101 101) u111 111) u119 119),Z3818,Z792⟩,⟨(R (R Z1075 u69 69) u81 81),Z2330,Z3976,(R (R Z1075 u69 69) u81 81)⟩,⟨(R u18 Z1297 18),(R u126 Z2794 126),Z4115,(R u18 Z1297 18)⟩⟩,⟨⟨(R (R Z564 u67 67) u73 73),(R u63 Z1563 63),(R u63 Z3234 63),(R (R Z564 u67 67) u73 73)⟩,⟨Z817,(R (R Z2060 u100 100) u102 102),Z3907,Z817⟩,⟨(R Z1154 u151 151),(R u63 Z2396 63),Z4035,(R Z1154 u151 151)⟩,⟨Z1369,(R Z2881 u184 184),Z4139,Z1369⟩⟩⟩,⟨⟨⟨Z159,Z1432,(R (R (R Z2963 u105 105) u113 113) u125 125),Z159⟩,⟨(R (R Z669 u69 69) u73 73),Z1751,Z3327,(R (R Z669 u69 69) u73 73)⟩,⟨(R (R Z964 u67 67) u81 81),(R (R (R Z2218 u99 99) u105 105) u111 111),Z3935,(R (R Z964 u67 67) u81 81)⟩,⟨Z1211,Z2594,Z4063,Z1211⟩⟩,⟨⟨Z336,Z1481,(R u127 (R u123 Z3063 123) 127),Z336⟩,⟨Z780,(R u34 Z1916 34),Z3637,Z780⟩,⟨Z1027,Z2276,Z3958,Z1027⟩,⟨Z1247,Z2700,(R u97 Z4094 97),Z1247⟩⟩,⟨⟨(R (R (R Z507 u66 66) u73 73) u106 106),(R u126 Z1533 126),(R u63 Z3139 63),(R (R (R Z507 u66 66) u73 73) u106 106)⟩,⟨Z796,Z2021,Z3866,Z796⟩,⟨(R u82 Z1107 82),Z2342,Z4017,(R u82 Z1107 82)⟩,⟨(R u82 Z1323 82),(R u63 Z2814 63),Z4121,(R u82 Z1323 82)⟩⟩,⟨⟨Z615,(R u63 Z1571 63),(R u63 Z3239 63),Z615⟩,⟨Z823,Z2076,Z3913,Z823⟩,⟨Z1167,(R u63 Z2402 63),Z4040,Z1167⟩,⟨(R Z1388 u95 95),Z2901,Z4156,(R Z1388 u95 95)⟩⟩⟩,⟨⟨⟨(R Z218 u133 133),Z1439,(R u126 Z2998 126),(R Z218 u133 133)⟩,⟨Z716,(R Z1769 u33 33),Z3489,Z716⟩,⟨(R u18 Z972 18),Z2228,Z3940,(R u18 Z972 18)⟩,⟨Z1217,(R (R Z2620 u59 59) u179 179),Z4069,Z1217⟩⟩,⟨⟨(R (R Z349 u67 67) u69 69),(R (R Z1497 u95 95) u125 125),(R (R Z3092 u59 59) u188 188),(R (R Z349 u67 67) u69 69)⟩,⟨Z784,(R Z1979 u167 167),Z3649,Z784⟩,⟨Z1043,(R Z2299 u173 173),Z3965,Z1043⟩,⟨Z1262,(R Z2726 u181 181),Z4104,Z1262⟩⟩,⟨⟨Z519,(R u126 Z1539 126),(R u126 Z3222 126),Z519⟩,⟨Z807,Z2028,Z3896,Z807⟩,⟨(R u82 Z1115 82),(R u126 Z2365 126),Z4022,(R u82 Z1115 82)⟩,⟨(R u82 Z1332 82),(R u63 Z2821 63),Z4128,(R u82 Z1332 82)⟩⟩,⟨⟨Z621,(R Z1629 u160 160),(R u63 Z3246 63),Z621⟩,⟨(R u82 Z907 82),(R u34 Z2122 34),Z3918,(R u82 Z907 82)⟩,⟨(R (R Z1180 u95 95) u119 119),(R Z2459 u176 176),Z4046,(R (R Z1180 u95 95) u119 119)⟩,⟨Z1402,(R (R Z2910 u119 119) u128 128),Z4162,Z1402⟩⟩⟩,⟨⟨⟨(R (R (R Z298 u66 66) u69 69) u102 102),Z1447,(R u127 (R u123 Z3049 123) 127),(R (R (R Z298 u66 66) u69 69) u102 102)⟩,⟨Z761,(R u34 Z1811 34),Z3500,Z761⟩,⟨(R u82 Z998 82),Z2233,(R u97 Z3948 97),(R u82 Z998 82)⟩,⟨Z1224,Z2652,Z4075,Z1224⟩⟩,⟨⟨Z388,Z1503,(R (R Z3096 u59 59) u188 188),Z388⟩,⟨Z788,(R (R (R (R Z2005 u99 99) u101 101) u111 111) u119 119),Z3765,Z788⟩,⟨Z1064,(R (R (R Z2325 u105 105) u111 111) u125 125),Z3970,Z1064⟩,⟨(R Z1283 u81 81),Z2753,Z4110,(R Z1283 u81 81)⟩⟩,⟨⟨Z545,(R u126 Z1546 126),(R (R u126 (R Z3226 u125 125) 126) u128 128),Z545⟩,⟨Z811,Z2046,Z3902,Z811⟩,⟨Z1129,(R u63 Z2388 63),Z4029,Z1129⟩,⟨(R (R Z1363 u59 59) u155 155),Z2829,Z4135,(R (R Z1363 u59 59) u155 155)⟩⟩,⟨⟨Z632,Z1646,(R u63 Z3271 63),Z632⟩,⟨Z922,(R u34 Z2134 34),Z3924,Z922⟩,⟨Z1185,Z2476,Z4053,Z1185⟩,⟨Z1413,Z2919,Z1413,Z1413⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
