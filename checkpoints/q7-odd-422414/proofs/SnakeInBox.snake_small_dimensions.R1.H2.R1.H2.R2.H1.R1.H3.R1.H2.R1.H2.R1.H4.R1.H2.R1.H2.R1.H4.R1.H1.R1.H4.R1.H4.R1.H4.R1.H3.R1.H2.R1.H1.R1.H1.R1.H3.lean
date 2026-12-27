import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1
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
private def s2576109 : Store4 := (node (node (node (node (node (lf 155655) (lf 12684992653) (lf 14698569875) (lf 3506491)) (node (lf 113810124972175) (lf 12416622771) (lf 14832803997) (lf 119856431841296)) (node (lf 50029725442067) (lf 35738221977629) (lf 139104127393965) (lf 12886237248)) (node (lf 434211) (lf 15638077641) (lf 136905574121656) (lf 131954281152576))) (node (node (lf 4764852231) (lf 792729753094504590) (lf 14564352151) (lf 3539279)) (node (lf 3422724115) (lf 100617327796375) (lf 827491) (lf 10201096216)) (node (lf 120409073868947) (lf 139100905906333) (lf 1657386792259289136) (lf 102266258800686)) (node (lf 100617059377319) (lf 129207314768011) (lf 3162371) (lf 16241942642))) (node (node (lf 9597722763) (lf 106114751783081) (lf 16711884953) (lf 3457387)) (node (lf 954862087519248530) (lf 136901614297269) (lf 62129454243881) (lf 105563585773596)) (node (lf 12684861589) (lf 581699) (lf 134156727763122) (lf 12214362166)) (node (lf 15637881001) (lf 1504246261309063238) (lf 3375389) (lf 128657491050586))) (node (node (lf 918820095555379338) (lf 100617462112403) (lf 990912328639266970) (lf 3391869)) (node (lf 12282159251) (lf 1414162721943142426) (lf 130307900334251) (lf 10603749406)) (node (lf 1581215) (lf 1876181) (lf 9298262528114529304756) (lf 119859250413626)) (node (lf 129205167022219) (lf 114912858284177) (lf 3211559) (lf 16912449638)))) (node (node (node (lf 1204359) (lf 1433647) (lf 1744981) (lf 3408193)) (node (lf 113811198697611) (lf 16443187381) (lf 139103053717661) (lf 131951059927056)) (node (lf 50031738740763) (lf 68723839311901) (lf 9298240007367613317292) (lf 13825761358)) (node (lf 1417379) (lf 8560262142083443769480) (lf 1711436585663037532) (lf 13825065027))) (node (node (lf 10134610055) (lf 35737416622121) (lf 14497235094) (lf 3359067)) (node (lf 3422773267) (lf 100617260679318) (lf 1876195) (lf 10201374744)) (node (lf 8043618172539944263826) (lf 1581121) (lf 1085497268139327664) (lf 113261375242286)) (node (lf 819747502366670982) (lf 1679437) (lf 3326211) (lf 16913031292))) (node (node (lf 10403045515) (lf 132503030833297) (lf 1794139) (lf 3285391)) (node (lf 17044108140551) (lf 136901614297257) (lf 136904835670185) (lf 10469818396)) (node (lf 1302559) (lf 1630403) (lf 68727597867093) (lf 12214640694)) (node (lf 58827026571307) (lf 14027448523) (lf 3359007) (lf 138553095848026))) (node (node (lf 43432789811215) (lf 133603213631667) (lf 51133398229021) (lf 3383707)) (node (lf 12282159239) (lf 102816351084699) (lf 1941613) (lf 15369224222)) (node (lf 1253521) (lf 13490512007) (lf 991287) (lf 128655343566906)) (node (lf 1417261) (lf 14027432081) (lf 3359023) (lf 138554169589866)))) (node (node (node (lf 1335435) (lf 1360113478899384334) (lf 14564368595) (lf 3547567)) (node (lf 113811198828687) (lf 3825655859) (lf 1810649) (lf 85772107743256)) (node (lf 102814874558603) (lf 139100906021045) (lf 1925327) (lf 15704809578)) (node (lf 1876137) (lf 120410416455883) (lf 139104664527069) (lf 1876163))) (node (node (lf 13355901063) (lf 62125695688721) (lf 1777877) (lf 3539291)) (node (lf 12013723795) (lf 35737953542169) (lf 7047274595) (lf 131951596797976)) (node (lf 33537050976269) (lf 175926223011888) (lf 7718330419) (lf 11677777966)) (node (lf 7046766631) (lf 14027432139) (lf 3547567) (lf 13825261646))) (node (node (lf 13624369291) (lf 8855301943827497320616) (lf 1558296054712582170) (lf 3482023)) (node (lf 10268893331) (lf 136902151184553) (lf 59930564976683) (lf 136349911810076)) (node (lf 157232243326990) (lf 11953940565911115726914) (lf 136905641320661) (lf 131953610063926)) (node (lf 90068884478223274941366282) (lf 936862535504150670) (lf 3490079) (lf 16108003440))) (node (node (lf 43432789794823) (lf 8929043885775664726162) (lf 16980353243) (lf 10939924496)) (node (lf 10330573028832560988180) (lf 846779546229620890) (lf 68727060930605) (lf 133051511095326)) (node (lf 319523) (lf 5436416071) (lf 2039929) (lf 138550948364346)) (node (lf 4094042157) (lf 8855378520966094717072) (lf 3522863) (lf 136355683172466)))) (node (node (node (lf 873787397950750854) (lf 11879702671) (lf 16443449557) (lf 3359055)) (node (lf 1187857) (lf 11437233557518980268054) (lf 1859683) (lf 95667712540696)) (node (lf 120407194820755) (lf 139101174472885) (lf 1974385) (lf 16643981347)) (node (lf 1026919682631073954) (lf 129206375243915) (lf 139104597410012) (lf 15705071722))) (node (node (lf 1138699) (lf 62126769446953) (lf 2040025) (lf 3178857)) (node (lf 14161436819) (lf 66524816023577) (lf 6912794663) (lf 86871887822876)) (node (lf 10478164998020038606860) (lf 12953559217) (lf 134706483585203) (lf 136351119769646)) (node (lf 15637749927) (lf 15906513101) (lf 3457297) (lf 136353267253326))) (node (node (lf 42333143965709) (lf 1466419) (lf 121510733373595) (lf 3449251)) (node (lf 10268893319) (lf 1531963) (lf 1630361895557480490) (lf 95668115193886)) (node (lf 12953313437) (lf 1679561) (lf 139104933028053) (lf 105565599039546)) (node (lf 129205167038635) (lf 12396576851988690042896) (lf 3227941) (lf 15704342630))) (node (node (lf 113809185431691) (lf 3557187605) (lf 139103053766861) (lf 105562780467216)) (node (lf 7969822186296669536392) (lf 35738222026781) (lf 139104127639757) (lf 11678277678)) (node (lf 1368227) (lf 14564270279) (lf 8121032761) (lf 119859653066816)) (node (lf 11611234445) (lf 16309199059) (lf 3359031) (lf 11611234445))))) (node (node (node (node (lf 155659) (lf 15906349229) (lf 16309182611) (lf 3522875)) (node (lf 113811198713999) (lf 12685058227) (lf 16980353229) (lf 9664503824)) (node (lf 50031738724379) (lf 68723839311925) (lf 9298240007368016167116) (lf 1335363)) (node (lf 434217) (lf 15638143177) (lf 136905573990584) (lf 133053792796736))) (node (node (lf 2617434119) (lf 1450033) (lf 14564253847) (lf 3342673)) (node (lf 5570207763) (lf 101167352135846) (lf 860261) (lf 13087473688)) (node (lf 120409073868939) (lf 7084401006900703232156) (lf 16175145169) (lf 105564793733166)) (node (lf 100616656707719) (lf 8043708269824413548682) (lf 3227907) (lf 16643981379))) (node (node (lf 10403029131) (lf 132504104607919) (lf 16711885013) (lf 3506539)) (node (lf 954862087519273109) (lf 106115288719529) (lf 108807751456828358694338600) (lf 10469531676)) (node (lf 14832345229) (lf 614467) (lf 133605831098546) (lf 13087719478)) (node (lf 15637749897) (lf 1504246261309063182) (lf 3391773) (lf 131956025983066))) (node (node (lf 918828892453732493) (lf 133602945179827) (lf 120410617757850) (lf 3416479)) (node (lf 100615985488007) (lf 103916399648939) (lf 15772442827) (lf 13087522846)) (node (lf 1286297) (lf 1026937276964864194) (lf 9298276040562678857908) (lf 12483076154)) (node (lf 8633859947400709554314) (lf 16174948559) (lf 3309863) (lf 131957099724906)))) (node (node (node (lf 1335431) (lf 26941189349391) (lf 6241820755) (lf 3473729)) (node (lf 96217938911367) (lf 12685058197) (lf 139103053652125) (lf 133050571571216)) (node (lf 87421711769739) (lf 106115557187765) (lf 1974507) (lf 14631067738)) (node (lf 1482915) (lf 1663051) (lf 1711436585663037500) (lf 13826023502))) (node (node (lf 11208351879) (lf 26941189333009) (lf 14497136790) (lf 3391835)) (node (lf 5570256915) (lf 1515577) (lf 1908965) (lf 15369175064)) (node (lf 8043618172539944263818) (lf 35738222010417) (lf 1990771) (lf 119858445107246)) (node (lf 1384489) (lf 5436448843) (lf 3350935) (lf 119860592590926))) (node (node (lf 11476787339) (lf 106114751733905) (lf 51133398212635) (lf 3375473)) (node (lf 30238650343447) (lf 136901614297241) (lf 1080992018976014504) (lf 128653330300956)) (node (lf 1288046537603203086) (lf 1663171) (lf 68727597867061) (lf 15369420854)) (node (lf 58827831877675) (lf 14027448519) (lf 3408159) (lf 835685))) (node (node (lf 43433863553039) (lf 133602945163411) (lf 68725718605853) (lf 83572547584016)) (node (lf 6715326495144419672198) (lf 103366643826858) (lf 68727060930667) (lf 10604036126)) (node (lf 1581209) (lf 13893165191) (lf 942183) (lf 131953878499386)) (node (lf 3288703019) (lf 16174948553) (lf 3408175) (lf 133057014022256)))) (node (node (node (lf 1597579) (lf 1360112928808026126) (lf 14832804051) (lf 3178821)) (node (lf 6420178585566483398790) (lf 3825655847) (lf 1810641) (lf 86871619387416)) (node (lf 120407060603019) (lf 103916399599773) (lf 1925295) (lf 16107462768)) (node (lf 1482925) (lf 113813212455051) (lf 139104664527037) (lf 835651))) (node (node (lf 13356032135) (lf 35737416605713) (lf 16711885013) (lf 3318163)) (node (lf 14161207443) (lf 66524816023605) (lf 7047274567) (lf 133051108442136)) (node (lf 10478020865789331144716) (lf 175926222979120) (lf 7718199347) (lf 128654538260526)) (node (lf 3825606697) (lf 14832738507) (lf 3383707) (lf 128656685744206))) (node (node (lf 13624500363) (lf 8855234388183685070992) (lf 1558295504352788506) (lf 3539313)) (node (lf 100615985504407) (lf 136902151184537) (lf 1630362445917470794) (lf 138548935098396)) (node (lf 10671579287) (lf 1646787) (lf 136905641320629) (lf 133053121708086)) (node (lf 90068884532266470469812234) (lf 1712209) (lf 3522847) (lf 16242221170))) (node (node (lf 43433863667727) (lf 8929061900174174208146) (lf 14832853149) (lf 95667175669776)) (node (lf 12416393367) (lf 102816283967642) (lf 110016824868412175078228012) (lf 136350046027806)) (node (lf 352291) (lf 7047028807) (lf 8121131113) (lf 12885450816)) (node (lf 7315365933) (lf 1728595) (lf 3162419) (lf 138554706460786)))) (node (node (node (lf 1105927) (lf 96218744414351) (lf 14564368533) (lf 3408207)) (node (lf 10035389090457605750796) (lf 101717107957927) (lf 106994141352965631956762658) (lf 100065759117336)) (node (lf 102815008776331) (lf 106115557073053) (lf 1657386792527921232) (lf 16644333688)) (node (lf 1368103) (lf 129207314800843) (lf 139104597409980) (lf 16107044931))) (node (node (lf 1812062219) (lf 62126769446929) (lf 1777817) (lf 3309929)) (node (lf 7748434236364146507923) (lf 94300641405253634983526424) (lf 1908841) (lf 95667980976156)) (node (lf 12684861595) (lf 12953526449) (lf 133605898215603) (lf 138550143057966)) (node (lf 12416589993) (lf 15906611405) (lf 3522833) (lf 138552290541646))) (node (node (lf 9887797121270329483274) (lf 92487031301390908245950482) (lf 120960977617098) (lf 3187075)) (node (lf 12282175639) (lf 1414163272303001642) (lf 15906726115) (lf 100066161770526)) (node (lf 1302685) (lf 1745097) (lf 139104933028021) (lf 12482797626)) (node (lf 129204227498123) (lf 14027448525) (lf 3309861) (lf 16107044966))) (node (node (lf 96216999387271) (lf 7852171315) (lf 121510733389981) (lf 9664225296)) (node (lf 1269787) (lf 68723839311931) (lf 139104127639725) (lf 12214255651)) (node (lf 1400995) (lf 15638012103) (lf 136905641238713) (lf 15369502784)) (node (lf 15906218155) (lf 14295916691) (lf 3211577) (lf 15906218155))))) (node (node (node (node (lf 9518817198302440800262) (lf 15906218125) (lf 133605361344659) (lf 3350935)) (node (lf 96217938911371) (lf 16443154611) (lf 14832738461) (lf 9664512016)) (node (lf 50029859659795) (lf 35738221912093) (lf 8855504637150434525356) (lf 1597603)) (node (lf 10773348927599370633250) (lf 14564270217) (lf 136904768684216) (lf 136352327729216))) (node (node (lf 4765048839) (lf 35737416622125) (lf 14161600663) (lf 3162451)) (node (lf 1812127763) (lf 101167352135830) (lf 893029) (lf 113259898847256)) (node (lf 6862900449933387776138) (lf 9298010295745849426076) (lf 16175145137) (lf 11677491246)) (node (lf 100617059360903) (lf 8634004080183119200394) (lf 3260675) (lf 16644595832))) (node (node (lf 11476770955) (lf 106114751766673) (lf 16711885001) (lf 3244397)) (node (lf 1237015) (lf 136902151184567) (lf 136905372803273) (lf 113260167282716)) (node (lf 14832607389) (lf 680003) (lf 2007157) (lf 113261912113206)) (node (lf 8560118009301034123400) (lf 1504246261309030414) (lf 3490077) (lf 133055537627226))) (node (node (lf 1171471) (lf 133603213615283) (lf 1810525) (lf 3473789)) (node (lf 10671546503) (lf 103916399648923) (lf 15772442795) (lf 113260301500446)) (node (lf 1286289) (lf 1630279) (lf 991347) (lf 15369453626)) (node (lf 8633913990596238000266) (lf 14027448465) (lf 3162411) (lf 133056611369066)))) (node (node (node (lf 1597575) (lf 1360113478899417126) (lf 5704933397) (lf 3506497)) (node (lf 113810124955783) (lf 16443220149) (lf 9298154428528259072156) (lf 136349106503696)) (node (lf 102814874558611) (lf 106115557187757) (lf 1974479) (lf 835619)) (node (lf 1417385) (lf 50033081294923) (lf 1711436585662906428) (lf 14630469699))) (node (node (lf 13355835527) (lf 35737416622097) (lf 14094483606) (lf 3473755)) (node (lf 5570453523) (lf 35737953558553) (lf 1941733) (lf 10201382936)) (node (lf 8043618171440365453450) (lf 1441187618913452080) (lf 7852679251) (lf 11677769774)) (node (lf 3288670247) (lf 7315529805) (lf 3482023) (lf 13825253454))) (node (node (lf 13624270987) (lf 132504104607913) (lf 1558296054712647754) (lf 3408241)) (node (lf 10256632912558071889926) (lf 136902151184565) (lf 1117020815994978472) (lf 131951865233436)) (node (lf 157232243359766) (lf 1728707) (lf 112434528969722038816768052) (lf 12214648886)) (node (lf 58827831894059) (lf 14027448463) (lf 3440927) (lf 1876070))) (node (node (lf 43432789794827) (lf 133603213598867) (lf 14832853205) (lf 85771570872336)) (node (lf 1253401) (lf 103366643826842) (lf 62129722712141) (lf 128653464518686)) (node (lf 1581201) (lf 927851487757353094) (lf 942135) (lf 133053390143546)) (node (lf 4094009387) (lf 14027399313) (lf 3457327) (lf 136355548954736)))) (node (node (node (lf 1335443) (lf 97318524510375) (lf 16443416787) (lf 3293509)) (node (lf 7600842271574581174410) (lf 3825655831) (lf 1777873) (lf 10200834072)) (node (lf 120409073885339) (lf 139100906021037) (lf 1695919) (lf 16241279011)) (node (lf 1876141) (lf 129207314784459) (lf 139104664395965) (lf 1597542))) (node (node (lf 1122313) (lf 62126769446957) (lf 14564368537) (lf 3514795)) (node (lf 12013756563) (lf 35737953443865) (lf 7047274535) (lf 136349643374616)) (node (lf 10478164980977407000588) (lf 1441187618913452080) (lf 134706483716307) (lf 131953073193006)) (node (lf 11879653543) (lf 15906480331) (lf 3244301) (lf 131955220676686))) (node (node (lf 7453250302387237781643) (lf 8855301943827497320592) (lf 121510733439179) (lf 3342709)) (node (lf 10671562903) (lf 7084382990303170461848) (lf 1630362445917470762) (lf 10603487262)) (node (lf 10671546511) (lf 1679555) (lf 139104664576213) (lf 136351656640566)) (node (lf 102816082665643) (lf 62127843434573) (lf 3178789) (lf 16643981413))) (node (node (lf 87420906365067) (lf 3825639475) (lf 139103053766869) (lf 100065222246416)) (node (lf 14563877013) (lf 1548349) (lf 110016824881924623227781164) (lf 138549069316126)) (node (lf 417827) (lf 7047094345) (lf 8121131065) (lf 13087801408)) (node (lf 11879686315) (lf 12470512450370236071954) (lf 3277107) (lf 138555109113976)))) (node (node (node (lf 1543626759) (lf 11745452199) (lf 16443482325) (lf 3457359)) (node (lf 10035389090457605750792) (lf 101717107957911) (lf 1053967672365564066) (lf 102264782405656)) (node (lf 120407194820747) (lf 139101174472877) (lf 1657386792527921200) (lf 16912769148)) (node (lf 56628540203047) (lf 120410416439435) (lf 139104597278908) (lf 16107724912))) (node (node (lf 2885804043) (lf 106114751783085) (lf 16711885001) (lf 3359083)) (node (lf 15944596496403) (lf 106115288719541) (lf 66528037642343) (lf 100066027552796)) (node (lf 14832345243) (lf 106115490054320) (lf 134156727894226) (lf 102266795671606)) (node (lf 15637815465) (lf 14832738445) (lf 3277079) (lf 15369715802))) (node (node (lf 86321394720907) (lf 92487031319405306755432466) (lf 120960977617050) (lf 3219847)) (node (lf 100615985488019) (lf 1414163272303001626) (lf 15906726091) (lf 102265185058846)) (node (lf 1302681) (lf 1876169) (lf 9298276040563618513076) (lf 13087752250)) (node (lf 102816082649227) (lf 114912858316945) (lf 3326245) (lf 16241279078))) (node (node (lf 113809185431687) (lf 4094107701) (lf 139103053766813) (lf 13087408144)) (node (lf 32437673631771) (lf 33539064504349) (lf 139104396091597) (lf 12215148598)) (node (lf 1466531) (lf 13490512009) (lf 136905641107641) (lf 12885737536)) (node (lf 12685025453) (lf 133605361361107) (lf 3359035) (lf 12685025453))))) (node (node (node (node (lf 1138823) (lf 8707709976289488486540) (lf 8929206032956583854226) (lf 3375425)) (node (lf 113810124955787) (lf 12685090997) (lf 16980353181) (lf 128652524994576)) (node (lf 50029859659787) (lf 68723839311917) (lf 9298226494919463764140) (lf 13825064995)) (node (lf 1384611) (lf 15638012041) (lf 2072701) (lf 138551351017536))) (node (node (lf 13355786375) (lf 26941189365777) (lf 14497235142) (lf 3342675)) (node (lf 3422740499) (lf 101167352037526) (lf 958565) (lf 119856968712216)) (node (lf 8043492070650799079562) (lf 9298023808193998979228) (lf 132507057856689) (lf 13087653934)) (node (lf 783718705347707014) (lf 8634058123378647646346) (lf 3293443) (lf 16912449603))) (node (node (lf 13624254603) (lf 132504104607917) (lf 16711884953) (lf 3342701)) (node (lf 17044108140563) (lf 101717107875993) (lf 136905372803241) (lf 119857237147676)) (node (lf 8117414155484147122316) (lf 811075) (lf 68727597867123) (lf 119858981978166)) (node (lf 1400875) (lf 1504245711217672206) (lf 3522845) (lf 136354072559706))) (node (node (lf 25840603766799) (lf 102816619585683) (lf 51133398294557) (lf 3539325)) (node (lf 12282224791) (lf 103916399583387) (lf 1062978719843958954) (lf 119857371365406)) (node (lf 1581213) (lf 13893181639) (lf 991335) (lf 12483084346)) (node (lf 8633913991695749628042) (lf 16174948557) (lf 3244331) (lf 136355146301546)))) (node (node (node (lf 1204363) (lf 1360113478899417102) (lf 7852433429) (lf 3522881)) (node (lf 113811198697607) (lf 1499191) (lf 14832836817) (lf 138548129792016)) (node (lf 120407060603027) (lf 139101174472891) (lf 1974447) (lf 1335398)) (node (lf 1482921) (lf 58829979639883) (lf 1711436585126035516) (lf 14631329882))) (node (node (lf 11208417415) (lf 62126769446959) (lf 1777753) (lf 3490139)) (node (lf 10403111059) (lf 66524816023607) (lf 2007269) (lf 128653061865496)) (node (lf 1286173) (lf 175926223011896) (lf 7852679219) (lf 15369355310)) (node (lf 3825541159) (lf 7315628109) (lf 3514795) (lf 15369617486))) (node (node (lf 11476885643) (lf 132503030800529) (lf 1558296054712647706) (lf 3457393)) (node (lf 100615582834835) (lf 136901614280857) (lf 1925227) (lf 133051376877596)) (node (lf 157232243359758) (lf 1859779) (lf 139104933028083) (lf 128655075131446)) (node (lf 58827026554891) (lf 13893165199) (lf 3473695) (lf 16107044965))) (node (node (lf 25840603750407) (lf 6863008549520194945170) (lf 14832853197) (lf 86871082516496)) (node (lf 31337759301653) (lf 103366643761306) (lf 68727060930637) (lf 131951999451166)) (node (lf 864778000343957648) (lf 1646665) (lf 843831) (lf 136351925076026)) (node (lf 3020251149) (lf 132505178546321) (lf 3506479) (lf 138554572243056)))) (node (node (node (lf 1597587) (lf 11879702695) (lf 14832836821) (lf 3342661)) (node (lf 7600842271574581174406) (lf 3691307031) (lf 14765719760) (lf 10939990040)) (node (lf 102815008776339) (lf 139100906021021) (lf 131957100495022) (lf 16241680498)) (node (lf 1876149) (lf 120410282221707) (lf 139104127525053) (lf 15704342595))) (node (node (lf 900812294652502150) (lf 35737416572945) (lf 1777865) (lf 3342691)) (node (lf 14161240211) (lf 66524816023593) (lf 6913024039) (lf 138548666662936)) (node (lf 10478164998020038606868) (lf 12953559225) (lf 134706483716275) (lf 133052584837166)) (node (lf 12416524455) (lf 14832771277) (lf 3293453) (lf 133054732320846))) (node (node (lf 1155085) (lf 8855301943827497287824) (lf 121510733439131) (lf 3252619)) (node (lf 100615582834823) (lf 9150449853405299277976) (lf 1630362445917274154) (lf 10940039198)) (node (lf 87421510402190) (lf 1745091) (lf 139104664576181) (lf 138550679928886)) (node (lf 102815948431499) (lf 62127843434513) (lf 3195173) (lf 16644874360))) (node (node (lf 96216999387275) (lf 4094074931) (lf 121510733455517) (lf 102264245534736)) (node (lf 14564139161) (lf 35738222026805) (lf 132507057873069) (lf 11677319203)) (node (lf 811043) (lf 14027399367) (lf 8121032793) (lf 113262583201856)) (node (lf 12684992683) (lf 14698586323) (lf 3309875) (lf 12684992683)))) (node (node (node (lf 2617368583) (lf 11745419407) (lf 16443416725) (lf 3490127)) (node (lf 7674638247921714299016) (lf 101717107859607) (lf 1089996469384528034) (lf 105563317338136)) (node (lf 120409073901723) (lf 139101174472861) (lf 1657386792527724592) (lf 100067235512366)) (node (lf 88859811120682653817520134) (lf 129206509461643) (lf 139104060407996) (lf 16241279043))) (node (node (lf 2885902347) (lf 97318524526737) (lf 14564270233) (lf 3391851)) (node (lf 46731190542357) (lf 101717107974297) (lf 62129454243913) (lf 102265050841116)) (node (lf 121508719730843) (lf 1597507) (lf 134156727894194) (lf 105565330604086)) (node (lf 12416524425) (lf 1695823) (lf 3424537) (lf 14630568026))) (node (node (lf 95118293049483) (lf 102816619602099) (lf 120960977551514) (lf 3375485)) (node (lf 10671546515) (lf 1414163272302936090) (lf 15906726059) (lf 105563719991326)) (node (lf 1302673) (lf 1745101) (lf 9150688575524852891828) (lf 113262180548666)) (node (lf 129205167055019) (lf 14027448521) (lf 3162407) (lf 16643981414))) (node (node (lf 96217938927759) (lf 7852204085) (lf 16980353237) (lf 113259361976336)) (node (lf 50029859676187) (lf 68723570860061) (lf 139104396091565) (lf 12483584058)) (node (lf 1859747) (lf 14564335817) (lf 136905574121688) (lf 128655746220096)) (node (lf 15906250925) (lf 16309248211) (lf 3391803) (lf 15906250925))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1c8a3fbc3ff084d 0x19e23fcc2310476 0x1fe63fc8673045e 0x1fb43fdc5670fb5) (w 0x1ffe1bf83628ffb 0x1722400c56f0ea9 0x200e30385c98cd2 0x19a43034805829a)) (q (w 0x20264018330900f 0x1ab2405c1090299 0x2bc176480d8ace 0x20462d8860e901f) (w 0x16bc30648138666 0xd8a40ac5d10666 0x19a42f4443f887e 0x1efc0848766902f))) (q (q (w 0x20062b388009033 0x1d3240dc5670de5 0x200640087df0ad2 0x176a2fec6690bf9) (w 0xd440c286150c66 0x207e0db82a4903b 0xa922f4c8070bd1 0x159c3ec48218556)) (q (w 0xffc22d48238fce 0x209e334864a904b 0xf761ee83e106c5 0x19122e9c5b10ba5) (w 0x61427985d90cae 0x19160e382ee89e7 0x173a414c22f0665 0x1b32415c5ed0ca2)))) (q (q (q (w 0x159c3b7482d85f2 0x314152482f8ece 0x1e142b3877c9063 0x36606c842a9067) (w 0x81a41ac109029d 0x22403c804104ae 0x10600881990096 0x6241bc1cd041d)) (q (w 0x1efa41cc17d04da 0x196c2f9483b8ace 0x17ce0c2825b0baa 0x158a41ec0e702ad) (w 0xdfc215483f8512 0xcc0d3484186ee 0x2116415814e9087 0x181a423c28104dd))) (q (q (w 0x11c43c348498bfa 0x17b4108484b8ef2 0x5442e7884d8b5a 0x21462208584909f) (w 0x214e198880302a1 0x187242ac5b30cbd 0x18d430f461d8ca2 0x8441e285ef0c3f)) (q (w 0x198433186088bdf 0x18a242cc33110af 0x16bc300485b8cd2 0x217e33185fe90bb) (w 0x217431748618b96 0x1e3c385801890bb 0x1e3e42d865e8e17 0x1c7638e87a90031))))) (q (q (q (q (w 0x1c063ba87010031 0x1bfe3ae86ff0031 0x218e241847f06c5 0x219623c839108bd) (w 0x17b221ac435087d 0x2134305443f8b5a 0x12bc191859a8bdb 0x21360ca8197095a)) (q (w 0x4a6095800f0251 0x4ae3bb85150e45 0x492433c3db06c5 0x116a434c013002e) (w 0x17e2435c34b069a 0x96416e45f98cd2 0x14842d8865290db 0x1d12307c60f10df))) (q (q (w 0x62438c7b90ad2 0x17c237ec7430dfa 0x11e41b148738b62 0x1986331866090eb) (w 0x160a2d7c5af0ba1 0x6e40cc45d18882 0x17ec32e85d690ef 0xb2c15245fb830a)) (q (w 0x12b4257859a90f3 0x6142d585dc90f7 0x17762a785828b57 0xc3419e81f505d5) (w 0x12bc2a9887690fb 0x21de0bc85830b0a 0xbca43fc4af0a7d 0x100421448818096)))) (q (q (q (w 0x221604387009107 0x221e0bc817d0551 0x46c444c08502ad 0x221644287769117) (w 0x22361a4834d0859 0x223e2d986190789 0x1a4a448c09102ad 0x153c29f489382c2)) (q (w 0x215642a8618912b 0x186244bc5ed0661 0x198c31548998cd2 0xd8c1f384969137) (w 0x16142ac84c510c6 0x153c2bf489d8b06 0x228630e85ce913f 0xe7422d48a3878a))) (q (q (w 0xbec17c86d2914b 0x1d9c17c86c8914f 0x1b3c17c876c9153 0x1aec184873a9157) (w 0x22be40a8150915b 0xaee3ea85fb0575 0x17ee37c87270031 0x221e44688870031)) (q (w 0x1c263c587090031 0x22c625484af0a79 0x1b22459c179034d 0x22d63b386eb01fa) (w 0x22de185825f05d5 0x22e625584af0b01 0x18f245dc5ad0c9d 0x73416f46698cd2)))))) (q (q (q (q (q (w 0x8b419948bd85fe 0x23062f68332917f 0x135428e88270c79 0x230e42b832e8c7b) (w 0x2316140828705d9 0x1682463c607065d 0x61400285d50cb6 0x23260e481cf0b43)) (q (w 0x232e10785e90661 0xcc2466c6610c99 0x198c2f548cf9092 0xbd419745ff8bfe) (w 0xab415786b491a3 0x212642482de855f 0x934469c3250679 0x1dbc0e6873891ab))) (q (q (w 0x236608f845c91af 0x127a2d8c5b10c05 0x197a24fc17f0952 0x209c30c46038bfa) (w 0x193c2d6860a8c33 0x193e23a88748b5b 0x10642af482788b6 0x1906328864090eb)) (q (w 0x18fa46dc1cd09ad 0xb0c19e463f8cc6 0x237e20e859e91bb 0x23861a5834d08c5) (w 0x184e309865b0c49 0x1a22312c3e3092d 0x8bc471c735045a 0x1fe447148e58412)))) (q (q (q (w 0x239e275858e91c7 0x10a41b3843106c5 0xd9c21548e9885a 0x118a476c43711d7) (w 0x13ac28f48ef87fe 0x207e40f88b291e3 0x1b02479c46f06c5 0x105c1b148f585fe)) (q (w 0x1ddc046888491ef 0x10c421b8362910b 0x23ee0fe832291f3 0xd8a47ec36b0859) (w 0x96415448ff888a 0x240e0c682d69203 0xd8a482c1cd0eb1 0xa242b049078826))) (q (q (w 0x23ca484c57f0b0a 0x63412a490b88da 0x12ec0e2425584ae 0x24360dd82d484af) (w 0x243e15584bb0b09 0x132a488c28105a9 0x244e2bf85830382 0x135e332864109ad)) (q (w 0x17c2332c3df10cd 0x6dc45945f190de 0x21be40f82a890cf 0x1a5e35186970031) (w 0x163a48ac3cb084d 0x12722d9c5b30cbe 0xa342b149178a26 0x61c00c49198b2a))))) (q (q (q (q (w 0x246e1f58362830f 0x24762bf84af1211 0xbca48fc2690551 0xc34177492184d2) (w 0x249620c85989247 0x143433f822d0e51 0x12a424e492791c6 0x24a61ff8428893b)) (q (w 0x14f206cc43501b1 0xff422e892b883a 0x24be238859c925b 0x24c6264843d0afd) (w 0x160a499c41306c6 0x10a249ac57f0382 0x27a49bc42d06f2 0x6249cc3b7077a))) (q (q (w 0x117249dc0e101d2 0x49249ec4630766 0x150a49fc0b505ca 0x198c2e5494184d2) (w 0x251643082de9287 0x16624a3c4390851 0x1441d249498406 0xcba4a5c45d08b6)) (q (w 0x14e42af494d8612 0x5941f8494f850a 0x25461af835b092e 0x18a2283c3bb0a0d) (w 0x134a2d9c44d0b66 0xdf401b495389d6 0x18aa013c1bf004e 0x1144405837d9286)))) (q (q (q (w 0x110c47f462b8212 0x246e1f3891a91ff 0x250e1c780ff08a1 0x16142a9833b1219) (w 0xbaa292c5250afe 0x532486c285051a 0x1fe4199495581fa 0x2566134853e92af)) (q (w 0x244c14084f70331 0x10cc2a08583126a 0x15bc38f44f78aa2 0x25760f0892092b7) (w 0x1ce44afc5670e61 0x1be439784f712c3 0x258e0da88b289ef 0x15444b2c5670e71))) (q (q (w 0x185e30b835092cf 0x24a4b4c2ff0d75 0xc4214496b82d2 0xbfc16e496d884e) (w 0x25c6175872092df 0x109a4b9c2f505fe 0x244a4bac96d06da 0x25e64b289778872)) (q (w 0x25944bdc439092d 0x25fe01788b292fb 0x25f24c0c2a3054a 0xd8c39883b90776) (w 0x13de397872709ee 0xa8c152818f12fd 0xbd417d897092ff 0x260e177872092e3))))))) (q (q (q (q (q (q (w 0x26161dd83b9092d 0xfe421c898786c6 0x2594397872709ee 0xb0c15144f78e62) (w 0x262e05982a49313 0x26362a982630a7d 0x263e28d88cd0b11 0x15fa4c8c5750b15)) (q (w 0x153c2cc4993882a 0x10e42888974932b 0x42417049978e4e 0x266e16582a69333) (w 0x66416488770545 0x5844568722933b 0x11bc22d499f82b6 0x6e426549a1872a))) (q (q (w 0xf5c0b286729347 0x269e0848450934b 0x158a30ac61506a1 0x26a629e8543050a) (w 0x25924d5c5ad0661 0x25d24cbc731132e 0x184c1a849ad8872 0x184e31a862e86a3)) (q (w 0x18a2317c12308c5 0x10c44ba4629900e 0x26be23f8598900f 0x1ce24d8c6030b19) (w 0x1cbc29a895f12ee 0x69a4afc50b132e 0x69e15282a9036e 0xecc4bec3b112f9)))) (q (q (q (w 0x257c39884f709ce 0x1c9c4cb83f906c6 0x14e44bc44f78e5e 0x69a4bcc72f0e62) (w 0x69e21582a90066 0xf124d9c069029d 0x76c4ce49b586ca 0x1c7c2a981a71276)) (q (w 0x1be42b3856f0e72 0x69e39887270e5e 0x259237cc2ad0665 0x25e429f81a70872) (w 0x142c398899709ee 0x228c0a744f792be 0xb142c148a380d2 0x127e1a7849e9277))) (q (q (w 0x9ca24ec17f0939 0x12bc2af427382fa 0x158625785608abf 0x101a138c17d04e1) (w 0x5ec0f24407869a 0x78e0bd81e283cb 0x6a21d1c34b0745 0xd241b641a982f2)) (q (w 0x1576257855c86db 0x20fa137c17d04dd 0x12bc2b1483f895e 0x79e0bd81e68ac7) (w 0x14121d3c34b074d 0xd2c1d24505895a 0x132e25584ca874b 0x140a284c4ad0a11))))) (q (q (q (q (w 0x12ac2664503895a 0x211e0be8846899b 0x21d2471c32911c5 0x5fc48b4875895e) (w 0x253e257894e922f 0x74248cc41d1231 0x5e442141d182e6 0x74e0b981d29087)) (q (w 0x1532251c4a30985 0x5d412e44a7894e 0x96e0ba825a84bb 0xfd2261c4a509e9) (w 0x5c40cf43f5868a 0x5de0bb849a833f 0x17ca194c329124d 0x1c6415d449b82ea))) (q (q (w 0x13d624089508577 0x23222a6c88d11d1 0x22e444e45f382e6 0x23260c88932913b) (w 0x122d3c5a70009 0x168c00245a98b52 0x162d280048b47 0x6122d2c5d50309)) (q (w 0x17640c245d58bae 0x6162ed81848baf 0x16fa2e1c6630b85 0x19442dc45bf8cb2) (w 0x171631a85c48b73 0x171a2ddc6110b75 0x196c2ef45c78c22 0x176e32d85e48bb3)))) (q (q (q (w 0x168a2eac65d0ba9 0x195c2eb45a38cae 0x1632480048baf 0x169a2dbc6330b6d) (w 0x18cc30a45a78c66 0x16a630285a88bbf 0x620bcc1790031 0x5fc00c418b8316)) (q (w 0x5ee0bd801882ff 0x620bec17d0031 0x1c0c00c41898312 0x181636b80188bcb) (w 0x62308c70f0031 0x1c4c00c46158e2e 0x18d638d80188c67 0x62324c7110031))) (q (q (w 0x2c0cc40198ce2 0x4600881988017 0x66200ac0150331 0xd1c0bb41998e0a) (w 0xd3c24e41778942 0x195e25489168ca3 0x246232cc415129d 0xd3c0bf465b895e)) (q (w 0x179619f85e482ff 0x18120ccc7910331 0x1e5430846058dc6 0x18563d086148c23) (w 0x18d2319c79d0c65 0x1e6432446358f4a 0x6633e80188c93 0x125a32ec34d1191)))))) (q (q (q (q (q (w 0x226c30d46638766 0x19c642f82dc8c37 0x19f639182c50e3d 0x211a36bc10312dd) (w 0x127429e4703853a 0x259c382c4f70e4e 0x1c9c39783630e62 0x1c9c397836307f2)) (q (w 0x44005817c8e1f 0x113c08186ba8e23 0x19f2389c465090a 0x18c4408894d0ade) (w 0x1434394838f089a 0x1aec23285830556 0xfcc1f38497090a 0xf9c24b88630e76))) (q (q (w 0x1c9c398872f1226 0x10e427b87330e1e 0x19f639589610e0a 0xf9e1f383db0a2d) (w 0x1c84382c26912b5 0x1cc433385b10dae 0x9642a7873b0e56 0x2584393849d0a86)) (q (w 0xcf238bc4f70cfa 0x9a429285290af6 0x1cd4391872102d6 0x13ac17a830905fe) (w 0x1aec38b85890b1a 0x11941dd8485076e 0x153c39d85450e66 0x12742a1867d12c2)))) (q (q (q (w 0x149638784f70e4e 0x149424b83db12e9 0x258421c870f0e4e 0x12144b4858c8a4b) (w 0x13c0f1471788ca 0x24059886e8e37 0x7dc0b083268f23 0x3fc49082ed0db2)) (q (w 0x49a3ccc6bb01f6 0x267c4b982ed009e 0x216c32f858d05ea 0x78a3ccc799089e) (w 0x232617982ed03ee 0x1c7a474c00f016e 0x1cac474856f0f32 0x1aec232873b07e6))) (q (q (w 0x216c3894799890a 0x1e6439087170cbe 0x1c4e39d83f30e56 0x1c5e19885ad0a3d) (w 0x153c38983e7092d 0x1c3c39889610aa6 0x149429c854509ee 0x10e44b043e78cfa)) (q (w 0x116a1f3c3e709ef 0xffc237873112fa 0x172a1f3c70f07ce 0x104c49545258ce2) (w 0x14fc20a85428ce3 0x1c3e450814e8cfb 0xdf42294713878e 0x167410185048f33))))) (q (q (q (q (w 0x114248bc9af11d3 0x11ac081858f0f1e 0x3740bf491985fe 0xbec4d5492781c6) (w 0x24ce23589429257 0x1aea4a7c8bb0a3d 0x16a431b4951934a 0x12c0f1417782ee)) (q (w 0x257e466858a8c6f 0x17ea4b3c1b30935 0x25a600880150016 0xf0a4b7c3f30a81) (w 0x25ce034870f8e1e 0x1c3a4bcc0090259 0xa924bec06907ae 0x20824cec26b01ba))) (q (q (w 0xc3c2cf482184b2 0x38407485fa933f 0x26ae0da82a2934b 0x25ec1ff83b108b5) (w 0x19842c649af88de 0x26e6408832e936f 0xf024ddc78f089d 0x13ac1c7858910aa)) (q (w 0x26f6309844e90ab 0x172a4dfc8570b19 0x159439c49c1936e 0x2716156894c9387) (w 0x16ce275838f0b65 0x1cc24e3c37d089d 0xf9c4e4c7370ad6 0x26ee4dd858c9397)))) (q (q (q (w 0x273e17f89cd8206 0xcd24e8c61d078d 0xcba19ac6671022 0x27560a689d39006) (w 0x1fe242cc8590b19 0x31421549d782ca 0x20c612c883093b3 0x117405780510bf5)) (q (w 0x276e214896d08b6 0x273a4eec0fd1365 0x13bc40e49cf88d6 0x19842c544ef89e2) (w 0x264e2918992903b 0x14cc29689b10dad 0x23a42cc452d88d6 0x1172474c5590a67))) (q (q (w 0x15142c149b181f6 0x183c19949df8556 0x3fc235844e8c1f 0x1e4605c879093c3) (w 0x10b24f1c28d0abd 0x278c2cf49e5805a 0x1cbc4b449e38b32 0xd461a883f492d3)) (q (w 0xd8a4f3c0d50851 0x191a244c4890916 0x105c49246478b56 0x2cc203492593c6) (w 0x5da4f4c42b084e 0x134c01d80210156 0x861e18451089a 0x2ae2aa83f90a79)))))))) (q (q (q (q (q (q (q (w 0x14fa0bbc0db0855 0x27ae13185578aae 0x23ba4edc3ff13b5 0xe8422f49ed8226) (w 0xe8423049ef8246 0xc3c17744618246 0x158c41f897e93e3 0x27ce146856292ff)) (q (w 0xbcc177828304e1 0x27d608882ee84e3 0x8e419649f783c2 0x152c2a484ef056e) (w 0xbba2a4c58f0b1a 0x272a2a5c30d03b2 0x27a24fcc49707d6 0x27824fdc35b06ee))) (q (q (w 0xa8a4fec5cb1136 0x271c0a649ff84d2 0x32403685a0938f 0x7c41808239018e) (w 0xcbc199814d029e 0xd8a500c8110ba6 0x74223dc47b08ee 0x10aa0e8c5d70bce)) (q (w 0x186428f45d786d2 0xb1419e4a038786 0x281e27e8598940b 0xaa4153828104e5) (w 0x10ac03289b49413 0x107448449b582ae 0x105c1db87fe9417 0xd6c26289088fff)))) (q (q (q (w 0x16344ef832e941b 0x3f416f49df85f6 0x28462b08582941f 0x1172509c2fb065d) (w 0xbec198410f821e 0x156c1608580942b 0x13ec18a859e942f 0xd6c1c089089433)) (q (w 0x1fe403488ae9437 0x287e13382a8943b 0xb042c14a2181c2 0x289614685609447) (w 0x272a513c2c90b09 0xecc4bd49cb86b6 0x21742274a298762 0x24ae49585209457))) (q (q (w 0x28b6265818f0ac1 0x167a4abc9570e45 0x11ac4a845018a02 0x204e409862092a3) (w 0x265e4cb837b084d 0x1632511c5531445 0x7641754a2f9186 0x10142a14a3184d2)) (q (w 0x28d621082a49467 0x53251bc2490a51 0xed422d4a398196 0x11e44ca4a3b8776) (w 0xffc51d88fe88f3 0x28fe1bd8974947b 0x1c7a1dbc3b706c5 0x29062b78543053a))))) (q (q (q (q (w 0x11e2521c26905d9 0x166a23cc8ff147a 0x28743394a3d89fe 0x39c39181650db2) (w 0x10ac162848d018a 0x272c2b7871f12f6 0x59c4eb4a1d8556 0x28724ebc97b091a)) (q (w 0xe041bd83590892 0xf9c22285830e62 0x1caa522c9611392 0xdec5228a478fee) (w 0x25844e483e7088a 0x25ec0b2848c948b 0x9540d382069493 0x14e40b381450286))) (q (q (w 0x25ec2138a49091a 0x25a41bd851906b2 0x11242648a450aa6 0x272c1f384450702) (w 0x13ac39989c912c2 0x12ec39d898f09d2 0x19ca0a1ca450a8a 0x11240a183d71492)) (q (w 0xf9c1c083591396 0x111452389611392 0x25844e483e706f6 0x69e186833c8287) (w 0x214a12ac2691301 0x19cc3fc897100d2 0x39c1f681db0db2 0x287429c80c5134a)))) (q (q (q (w 0x11141ac84270856 0x25a416287230e76 0x1cc42b7871f0592 0xf124b4c55307ce) (w 0x1b6440880690c42 0x1234339815b0666 0xddc4bd89d71492 0xb14391896906ca)) (q (w 0x272c398856f0e3e 0x25844e483e706b2 0x11142c2857f0556 0x25a64b089c907ce) (w 0x226442d86690041 0x263c2c484b30cbe 0x1ccc275838f10aa 0x14ac37b872512d2))) (q (q (w 0x50c2bf85450e76 0x25844e483e7088a 0x22b451740218e56 0x1c7c16288558e46) (w 0x276c23987310ade 0xaac2bf85450e76 0x50c1f384450b0a 0x8601089611392)) (q (w 0x19cc0b2816d10a9 0x151439d802107ae 0x50c2c282ab0afe 0x25844e483e7088a) (w 0x50e0b389568043 0xbec390870505d9 0x59c0a28723145e 0x256a339c9c9027a)))))) (q (q (q (q (q (w 0x29042144705853a 0x27241f3844507fe 0x27e4339848d12c2 0xaac2858731093a) (w 0x13142bf85850a8a 0x272c39380210e6a 0x27241f3844506b2 0x25ea010c73b12c2)) (q (w 0x25844e483e70702 0x125c1f681428ce7 0x19cc4a889688287 0x84232873b0e56) (w 0x182c3fc894e8e43 0x125c0a183ed02ce 0xaac390873309d6 0x11144a886730b0a))) (q (q (w 0x11ac35d846512c2 0x1cec39589c907ce 0x11144fc41438042 0x276c0a1467387ce) (w 0x8423286730e6a 0x25844e483e7088a 0x113c50086308043 0x39c39186d901fe)) (q (w 0x1bdc392872d058a 0x1aec26287350556 0x125c238872b090e 0xdec21580f30d32) (w 0x153c2c1857f0702 0x27241f384450042 0x265c1f9895b12c2 0x11142a7857f0e62)))) (q (q (q (w 0x844b089c907ce 0x19ce00380ea8287 0x13141df81430a2d 0x1114010854f0afe) (w 0x11944b089c907ce 0x153c2bf8381092e 0x27241f384450042 0x6f4265402192c2)) (q (w 0xd6c2ac89128287 0x1f403c85fa8d77 0x1bde27d859a8bf7 0x15fa390c8e906c5) (w 0xd9c4f4472d8702 0x8e42d5473386b6 0x9d424d4855846a 0x23a61d988f6915b))) (q (q (w 0x10a24a7c12312b9 0x14f24a8c40301c2 0x256e1fc89578aa2 0x2586134881f123d) (w 0x9ba4b4c4030851 0x8dc24d49978506 0x9b417942338466 0x241e1d98906846f)) (q (w 0x43a4ebc2590a7d 0x1044203410f880a 0x276e1af8504880b 0x109a4fcc4bd0a41) (w 0xbb2500c3670806 0x10e44e14a1d9072 0x290621b83e69387 0x1cca522c4f7092d))))) (q (q (q (q (w 0x217416f4a478a56 0x197429c897090bb 0x194020804b10a6 0x260a32ec7230e5e) (w 0xf441c580530c56 0x288c06289a50cba 0x1c7c1b388ed084e 0x11941ac872b0ade)) (q (w 0x19941f38445092e 0x1b64393872f1396 0x56c09e81450ff2 0x125c246816502ce) (w 0xf9c1ac84450a06 0x1cbc4e586651392 0x143439a87310e4e 0x1cec01087290a22))) (q (q (w 0x109a32ec73112ca 0x13dc36cc3ff06ce 0x1ca432e89c907ce 0x96415144f78042) (w 0x1c8e4e187368cbb 0x1c8c24b8a4710c5 0x1ca44e586650e6e 0x13dc393872f0042)) (q (w 0x23b2395ca410e47 0x153c2c1853f0e0a 0x1cac39183e709ee 0x1444393849d0e62) (w 0x1cc44b280210e52 0x12742388a44893b 0x1ca44e5866509ee 0x8639787270042)))) (q (q (q (w 0x190a24ec55b0b05 0xf6c47f44f78c3e 0x1c160ff859a87b7 0x1604391c4190ac1) (w 0x1ca6081844e8e4f 0x1cae01780b302f1 0xbba397c36b0855 0x11942c6473583ba)) (q (w 0x259615c87548e77 0x25c63a9856b0e99 0xcc24c1c1df05e5 0x13c0bd49a585f2) (w 0x272617f858e9387 0x23c24e5c1e105e5 0x9fc2c64a418b5a 0x2852522c303065e))) (q (q (w 0x169a524c2fb1092 0xd8a525c105020e 0x125c526c4850902 0xbdc158832e949f) (w 0x894114818494a3 0xbbc14182f2844b 0x5400886fc8453 0x14f2529c00b0e96)) (q (w 0x1cfa52ac4190822 0x2b424d4a5782ce 0x23ce20b88f294b3 0x296e08d81170df9) (w 0xbb2529c74b14a5 0x20e45194a5d84da 0x14fa52fc7430dfa 0xbaa530c2650aa6))))))) (q (q (q (q (q (q (w 0x22f2531c2ef016a 0x3fc0a74a658206 0x22f430188e694cf 0x1f41e84a6985fe) (w 0x193c22e4a6b86d6 0x282e505857e94db 0x24264848a2d1225 0x1cae213872b0855)) (q (w 0x55a2f8c5f10421 0xcc2516c0df0232 0xa0c19348499092 0xbca538c1fd14df) (w 0x10142154a738542 0x29de058817c94eb 0x118c22f8413076d 0x14f4142826e876f))) (q (q (w 0xde41b64a798a86 0x29f6216842914f7 0xffc2a14a7f8802 0x14f414285429503) (w 0x7b42d04a8387fe 0x2a0c13785428b43 0x7741384a8587fe 0x8ec5208a1484e3)) (q (w 0x17fe2ff82de9483 0x1a5a284c3bb0a11 0x9cc1524a8781be 0x2824459818f036e) (w 0x2a2e11886769513 0x12ec2a2895f0a39 0x1f5a4afc5850b06 0x8bc37c4a8d9172)))) (q (q (q (w 0x17a62f4820c8df3 0x10aa547c247034d 0xb52548c38306f6 0x160c49a8287066e) (w 0x2a562ca8a249527 0x10b4214802d14f5 0xfec20b842894f7 0x2a5e1168a14882f)) (q (w 0x234a32ec19b0cb9 0x63c469c18d036a 0xa9415180e31166 0x24060cd89009533) (w 0x2f608080bd026d 0x9ba080c54f12b1 0xecc14184e705c6 0x2a6e27c85990b36))) (q (q (w 0x2a6c54ec34d11fd 0x153c29f853d0172 0xc3c21d82d49537 0x12b4546826f0b36) (w 0x15c454d81970322 0x153c29f853d0172 0x13ec18a859a8323 0x211c14084ab0e22)) (q (w 0x6442c189350afe 0x14fc29e834d0172 0x1cc33741918a9e 0x19c33f4a9b80d6) (w 0x1cfa54fca9b0dca 0x1ec2550c77d0ade 0x1482551c7450ade 0x15bc3ed4aa587ae))))) (q (q (q (q (w 0x15bc3e64aa78ea2 0x2aae1ff853c9553 0x1b12556c8bb0a39 0x2abe3af86e501fa) (w 0x1dac37780fd0d99 0x1b6c2b786ea9563 0x2ad602883a29567 0x2ade3f0856f0ead)) (q (w 0x2ae624b813d0919 0x2aee423820305de 0x81c189848d12f5 0xd6c1ac81911576) (w 0x142c48983ff0702 0xa04388884703b2 0xd3405c89350b06 0x15fc255853f0a7a))) (q (q (w 0x2ad41774abb8872 0x7640ff81fd09ce 0x139c02383a2956b 0xffc55a8abb040a) (w 0x142c48983590a22 0xa04388884703b2 0xd3405c89350b06 0x15fc255853f0a7a)) (q (w 0x8bc3bb42058872 0x1ddc03986de956b 0x4400586149577 0x90411e8abd8fa6) (w 0x90411e8710957f 0x4400586fe9583 0x47c1794ac38eca 0x6a60d48220958b)))) (q (q (q (w 0xbba561c0151585 0x104c2034ac78236 0x443024ac988ae 0xf0a565c6e90016) (w 0x5456546198c32 0x543804acb8dd2 0x2b363bd800b0022 0x20fe29f867d107d)) (q (w 0x2b3e042808b0e01 0x2b4608b811b0e01 0xe92569c28705d5 0x2b56231893d0122) (w 0xaa246fc8df0abd 0xa045694ad7816a 0x6ec0db822095a7 0x157646f855c95b3))) (q (q (w 0xcc46fc0f70e55 0x45c174817b0552 0x2b6e069888d009e 0x14fa56ec43905ad) (w 0x2a442bf4adf8cae 0x2b8e54884cc95c3 0x2b96214857d0a79 0x29f2573c38f0781)) (q (w 0x21400c4ae98806 0xe9203fc08b00fe 0x55a575c463127a 0x28b2576c0e50116) (w 0x2bb40bd840115aa 0x77c0ee811f11c2 0xd944e8862c945b 0x39c44349d1889a)))))) (q (q (q (q (q (w 0x2bbe0d282a895ab 0x2bc616682d10015 0x23e2579c3fb06c5 0x47c1774af5876a) (w 0x394016815695ef 0x2bee285865095f3 0x18e257ec54f0b35 0x2bfe0cf86398bb2)) (q (w 0xbaa580c3bb0a09 0x15144b74b038622 0xd641ad848c92df 0x297405b8540960b) (w 0x2c2627586ec960f 0x2c062cd8b010b39 0x2c2e214896d01d5 0xd8a03dc07b0441))) (q (q (w 0x268a1f4c3e907da 0x2c362c085830706 0x10641ad89a30b09 0x2162587cb0d0ac2) (w 0x1f43024859845e 0x12f428e407d80f2 0x2c4e187833c9623 0x167a58ac4c50a51)) (q (w 0x15ac3754b1790c6 0x28ae0818a2a9633 0x14a258dc0510249 0xc442cd44cd899a) (w 0x246c24b4b1d8ab6 0x2c8658c86f0963f 0x1142591c56f0db5 0x45422e4b25871e)))) (q (q (q (w 0x27a4004836c964f 0x60c12d4b29880e 0x169c2f185f7033e 0xb6c16f801f0152) (w 0x205c2fe820d041e 0x169e0e6832d0c0e 0x17f4107803b05bd 0xcb42d38607102e)) (q (w 0x73426a403b839a 0x178e16281a68b4f 0x1612595c1610de5 0x2e41394b2d858a) (w 0xfc2597c2850a72 0x1fa2598c35b06be 0xa141514b33871e 0x2cde59782a4966b))) (q (q (w 0xcf251fca3f084d 0x9ca59cc23d063a 0x2cee15382a30162 0x2b2a59ec3d3092d) (w 0x2b2a59fc24d048e 0x1baa5a0c2d1059a 0x45c4434b438ace 0x2d16073883d0236)) (q (w 0x2d1e213837b0b09 0xbb417781dd14ed 0x9341238a529693 0x2d3603987449697) (w 0x167a479c43711e5 0xd3c32b4b4f8646 0x2a5620e8a948caf 0x141a564c0b71591))))) (q (q (q (q (w 0x12ac4d14507895a 0x20e04185fa9347 0x241a2fdc34b11d1 0x20403e48e9869a) (w 0x20600a871080fb 0x27ea388c0e915dd 0xd74506490786fe 0x283621e8b4693f7)) (q (w 0x252a06cc00d01b1 0x22c44d4494b90d6 0xd461a283509353 0xeda35dc3610d75) (w 0x22e458643b791c2 0x13be25284ee95df 0x25a07bc0f715b9 0x20204ac095000e))) (q (q (w 0x10f439940818332 0x2b7628a8a7c812f 0x9c2583c26d160d 0xbfc2964271801e) (w 0x2c360fd85048a5b 0x2d1e0288459074d 0x14fa561c7651585 0x27925a8c67d0ac6)) (q (w 0x16bc0a749e58052 0x2d560d28a0896a7 0x49600380090249 0x1dc45abc309145d) (w 0x119423882ab0a8a 0x1dbc4bd85850afe 0xddc1bc87670ace 0x59409486bf06f6)))) (q (q (q (w 0x2d660b6875902be 0xcf24bcc00712f1 0xe3c48c4b5b857a 0xec61d883a296bb) (w 0x9ce13980091165 0xa9a5afc36d0855 0x56c3604b618052 0x2d9657782a696c7)) (q (w 0x19ba5b3c3f30a85 0x2dae1eb8b6982da 0xd7c20983f1092d 0x2243024b6d86b6) (w 0x2b5c0ab408f811e 0x86606e8219042e 0x114a56bc0e71119 0xe3c26c4b6f871e))) (q (q (w 0x2dce05780ea96e3 0x27845bac78f0b19 0xe1e1c3803696ef 0xbb25bcc2470bc5) (w 0x64c45b871b8e36 0x93446e4b7b8616 0x2df606d82a491bb 0x14a25bfc269107d)) (q (w 0x19445a84b81892a 0x28f25c2c2691707 0x23e25c3c4ff0aba 0x6d44ff4b89890a) (w 0xa6c1754b8b84aa 0x540bf4b8d8442 0x2e3e254800b0022 0x5e25c8c25f0101))))))))) (q (q (q (q (q (q (q (q (w 0x6640088b93802a 0x2e5e11e81a6972b 0x1eda5ccc4150ac1 0x1faa5cdc68b07ae) (w 0x1f1a2a3c7ef0a8e 0xcf25cec6d108d6 0x2e7e18588b7042a 0xb445d0c2410679)) (q (w 0xbbc02881269747 0x10744844ba594c6 0x2ea629c8b0a974f 0x16a25d5c3ff12d9) (w 0x45422f45a98192 0x2ebe1d0862e975b 0x233647388cd11e1 0x2e4224fc49f09cd))) (q (q (w 0xbaa122c2450496 0x2e444c0424b84d2 0x27fc01782a49763 0x2e441524bb384d2) (w 0x166a017c02f0346 0xde447b455d8aba 0x23de214842d111a 0x2c042ae89db0abd)) (q (w 0x116622c8ba493b7 0x16125b0c02b16c1 0x15825dac38106fe 0x1a4a5dbc26904be) (w 0x8c43374bb981b6 0x2ef607082a49777 0x1baa5dfc4211281 0x25bc2c6481b9036)))) (q (q (q (w 0x1c9c596496f889e 0x2c825e0c4c70e4f 0x14443764bc384d2 0x16043918584978b) (w 0xb041648b8e978f 0x158420a896c9793 0xc4417647238e46 0x13c02988ee9797)) (q (w 0x2f3e0af866a979b 0xcb2543c0e5150d 0x25242ce4bd18bda 0x22ec2598aa49293) (w 0x20d408485cf1146 0x298a5e9c06907ae 0x2c0bd4bd583aa 0x2e3c5a84bd7802a))) (q (q (w 0x1c225ecc2c50586 0x1ebc00a80110016 0x1ec40ce874497b7 0x2f7e126833c97bb) (w 0x16025f0c56f0df9 0x1842293c59b0a4e 0x2f9630a8be38ad6 0x2f9e3e2856b0f7d)) (q (w 0x20d45f4c0fd0d8d 0x15ac3b34beb829e 0x149e293833c97db 0x5e42b682a31695) (w 0x2c55e82470332 0x156c04080150022 0x2f7c29384af0a9e 0x2af2293c33d048e))))) (q (q (q (q (w 0x2e3c04088950ada 0xc742b88a8d002a 0x294a5a5c5270632 0x2c0bc8b4b0546) (w 0x2a340088081002a 0xc6418e81990ae2 0x3f43654b4b8a4e 0x217c16d82dd039a)) (q (w 0x16025efcbeb0b96 0x12e41e24bef8a9e 0x2fce2b587d897e3 0x4245f44bf58fca) (w 0x16142c98b8097d3 0x2d2c12684c70b02 0x15b452945278a4e 0x540058615058a))) (q (q (w 0x12b404088950022 0xb4416684ff171e 0xc3c1754b4b8a4e 0x2fde2b786109703) (w 0xb3416882c514a6 0x15bc5294bf98a4e 0xb341688bfb858a 0xc3c2cd4bfd8a4e)) (q (w 0x2c5fe87cc97ff 0x149c16882cd17f2 0x2fe4554801097f3 0xb3416882c514a6) (w 0x2fec3e64a538a4e 0xb341688a53002a 0x143c01042d18a4e 0x2aa603587b694a7)))) (q (q (q (w 0x2fe62b6856f0fb9 0x149c162897192e2 0x2d2c168831d15fa 0x149e2b786ac85a3) (w 0x1d325a5c56f0f7d 0x1d3a5fdc56b0ada 0x1ae25fec73d039a 0x1afa600c1030212)) (q (w 0x20ac41a4c0381fe 0x2c3084c05841e 0x301e3e68011002a 0x301255ec0151579) (w 0x19c41a4c0980ce 0x30360e68c089817 0xffc49e88f708b9 0xdec1c187f6981f))) (q (q (w 0x5f41ce8a3e9823 0x10745d585410162 0x23bc60883630bf6 0x117449e88e1181e) (w 0x1cc1e345fb87fe 0x305611783309827 0x128a60bc2ad065d 0xa8a60cc4b50362)) (q (w 0x1cc4274c1b858a 0x307e0398150983b 0x30861168067115d 0x308e25784ab0afd) (w 0x309647287f90f01 0x26a2128c1bb04a1 0x309e1a7834d06ae 0x30a618681d70495)))))) (q (q (q (q (q (w 0x2dde184846b16ed 0x10a2615c2690a81 0x13940f14c2d8162 0x64c4814c2f8cae) (w 0x217642e84509207 0x159c17b82b30075 0x53a01dc5650ad2 0x215432a42f780ce)) (q (w 0x215601e81d28cab 0x9fe13f8655094d 0x842253c54513ad 0x67a32ac20d10aa) (w 0x1764106820f003e 0x264419645d98b4a 0x194c32688110cc2 0x15e419a858a8c9b))) (q (q (w 0xcd6326851d0ae6 0x18222b9c8c30b15 0x1494405464d903a 0x215611d8aa4903b) (w 0x230e1f985451375 0x25be330889b12dd 0x26462a982cd0b05 0x250a206c40d06a1)) (q (w 0xe0c26549bb86fa 0x17240a749d78b06 0x17243038c169863 0x125a619ca39182f) (w 0x15c1034c358cca 0x30e607e82dc986f 0xb7261dc54f0b39 0x26ca148c32f0522)))) (q (q (q (w 0x20ac1074c3d8ba6 0x31061c789a6987f 0x202a621c1cd05b5 0xa145874c45818a) (w 0x20c416e4c4795de 0x181c2e485fd1016 0x166a418c1090662 0x50a624c289050e)) (q (w 0x50e2ee8bef0706 0x275e50b855b13ad 0x2c02261c6470985 0xa1c15146478ab6) (w 0x1cc41a4a178506 0x312e235896e97df 0x28ca52cc27514b1 0xe3c46d4a3384d6))) (q (q (w 0x31360d08b3a91b7 0x20da627c4b50421 0x27d22ffc1cd0bfe 0x7dc19349f583ba) (w 0x84a628c2ed05e6 0x172a415c1511056 0x15ac3ef4c5392de 0x315e033884e98ab)) (q (w 0x232a62cc803029d 0x1140a34c5b845a 0x19c429404585de 0x317618486c4828f) (w 0x14ee29c853b0409 0x51a62fc2ab1299 0x7d44914147845a 0x1bc5254c61834e))))) (q (q (q (q (w 0x51409e82ec98c7 0x319e20e8bb698cb 0x1b6a634ca950b05 0x259434d4b4d969a) (w 0x445eb42af855e 0x4409349658332 0x30407c4bd7802a 0x3e62d6851c8183)) (q (w 0x34009801717c9 0x1c6e38d82ea8b5b 0x232a55ec7d31579 0x18525f2c22d00d6) (w 0x5e41514c6b8ad6 0x31be005801118db 0x31c63bb806b0cf1 0x181c40b82970421))) (q (q (w 0x1b3418487ee852f 0x31d6024812698e7 0x31de33a856f0d09 0x299a63cc5690da1) (w 0x3ec6184c7b8ba6 0x200c4a64c318c0e 0x1eac08186c498fb 0x66c15582a698ff)) (q (w 0x1a12640c2110666 0x266a641c68d0ace 0x15bc3b3499b81b6 0xcc410582de990b) (w 0x1b22105c60d0c02 0x1af2643c6bd0ade 0x240934c7998f2 0x20a46394c89800e)))) (q (q (q (w 0x2e445e54c8b865e 0x4843844c8d8022 0x131c3ed4c8f8246 0x7160cd819d038a) (w 0x1cf2648c2f5040d 0x15642c14c938212 0x325e1168c0c992b 0x31b2637c08118dd)) (q (w 0x235c3f34c6d82fa 0xa4c14a8c1c9933 0x217c30382909937 0x2bf2148c5cb0b92) (w 0x842190c4fb0642 0x160a32ec2dd0cba 0x154c2c14c9d976e 0xbb2167c2cf193f))) (q (q (w 0x5c3084ca184ca 0x13ac3da4ca38026 0x543194ca58f66 0x211a653c0110016) (w 0x32a629e853f0172 0x2662655c5530b01 0x13dc4a94999839a 0x32b63c7858889ef)) (q (w 0x84a657c1f512c9 0x3f40a74cb180e6 0x31ee63d86309967 0x25f265ac07314cd) (w 0x1a1a65bc38f01fe 0x32e63b486ed1816 0x32ee18e8319171d 0x32f60c983191601))))))) (q (q (q (q (q (q (w 0x53c5ddcbbb0ddd 0x32fe43985d30422 0x22f2660c28d0a7d 0x1fd436886f301fa) (w 0x7343f14cc38ede 0x31ec4994cc58ed6 0x66400a8c6e98f7 0x63c0c9825298df)) (q (w 0x1d7c03986dc998f 0x2a2e545876a9993 0x332e3da82310cfd 0x95e01a819b04ad) (w 0x8c433b80fd0cd9 0x3f42924ccd9562 0x1f02667c2ff02a2 0x15a43f64cb99972))) (q (q (w 0x149c34d4cd18ea2 0x44005870a99a7 0x1f446534015802a 0x1ee42b387b0994f) (w 0x1ec42b587b699ab 0x563de801499af 0x12723dec56b0ef9 0x25945c04cd98582)) (q (w 0x336e43d8b911703 0x1f1a66ec06702a1 0x32d43dd4cdf9076 0x1ac3404cb58da6) (w 0x8c41084ce18f56 0x33863e1868119c2 0x163a671ca171675 0x2c92672c7bb194a)))) (q (q (q (w 0x202673c14f06fa 0x20444a4ce9951a 0x33b61868a3099d7 0x29f2677c029123d) (w 0x33c6153842d0066 0x5440a68073155d 0x33d6271845a99e7 0x33de2c0843d0995)) (q (w 0x1f2267cc5670f99 0x260267dc7710212 0xe142154cfd8412 0x19da013c037004e) (w 0x53403386810212 0x63c5c1438582a2 0x2f6615e8bd89707 0x33fe07080e902fd))) (q (q (w 0x34062b285670fb9 0x1fa2661ccc30fcd 0x1fc2681c771039a 0x32c262acd0118aa) (w 0xcc5444cb1839a 0x10a421587911412 0x22e45bc8bb09a03 0x97c5bd4d05858a)) (q (w 0xd6c1c18a1096f7 0x260412f87270996 0x63c5e04a11858a 0x15ac3ed4bc18586) (w 0x2c5a684c7eb1a0f 0x13fc12385291082 0x204005886e9a17 0x343418e8d0a9a1b))))) (q (q (q (q (w 0x2b8c4468afb13d6 0x283c3684ae385a2 0x3222507c76f1932 0x2e4a685c13d08ae) (w 0x66600881990016 0x1cc66481090f55 0x2c025c9c151029a 0x108429e47058e0a)) (q (w 0x167a687c54f0bba 0x1bda65dccbb09b6 0x153c57746f7863a 0x344e2b387669a23) (w 0xa8c4c081b50679 0xb0c5d9817a9a2b 0x25044b2834d0f22 0x145c67684e513d6))) (q (q (w 0x9a4176804f10f6 0x5ea68bc30f0496 0x2e424cfc99f1a16 0x2c4c15282a7036a) (w 0x3432685c30f10f6 0x12cc1e24d0d8586 0x7ec05b899e9a33 0x30a4125894105da)) (q (w 0x17fa4cfc30f04d2 0xa3450245ff80ce 0x2fc41084c29998e 0x194c32588731132) (w 0x34761188aa51a37 0x6340de83251409 0x22e45878b3a9a3f 0x203640686b49a43)))) (q (q (q (w 0x2cea691c64b0a41 0x1ab2139c98104e6 0x1b1a692c6b30ad6 0x83a693c9551016) (w 0x2a3c5d84845908a 0x21125d8c30f10f6 0x4b441e4d298462 0xffc459800716c2)) (q (w 0x26740738cf1054e 0x23560c688d49a57 0xa9a696c0070259 0x98c0738d2b11a6) (w 0x159c3f048d39532 0x1b5a697c7f51533 0x22c46074a2b9456 0x1a2a698c3ff023a))) (q (q (w 0x21c0ab4aa99552 0x2d1e1d98b469a67 0x23a1c3c1c3070d 0x824612408f8122) (w 0x2a1e06a8a868123 0x203a255c4ab0bf5 0xb445e045fb8162 0x245e23f8916901f)) (q (w 0x2e1a50dc35d1435 0x10445b64b878326 0x2f066668bba96db 0xea261c4a50985) (w 0xb14393403b8302 0x116622c82ee8303 0x2e12393c8b9161d 0x22e46234b0f831e)))))) (q (q (q (q (q (w 0x245e2aa8916970b 0x2e7a50dc37f1435 0x25745c14b9f857a 0x309c63682550236) (w 0x26764ce8bb304d2 0x29d64f2802d14e9 0x2e02612c1fb12c9 0xd941c44b818102)) (q (w 0x311e56488f68713 0xc3c43d8d0d1a15 0x6345718b86999b 0xc3c43d8b7b199a) (w 0x9ac58d4ae38a16 0x33362a1845d08b6 0x147437284eb1789 0x1bd43378bbb154a))) (q (q (w 0x34361a6853c978b 0x73466282310d0d 0x127c28883a29a6b 0x34de08186d28747) (w 0x1b4c69cc06714cd 0x34ee37a868f0f92 0x6060c781bd0301 0x1efa69ec10314d1)) (q (w 0x5f269fc6c90206 0x2e0c4c04d4184ce 0x19441348b7f0a1e 0x12f45e24b838a16) (w 0x2f1637786f30dd6 0x2d426a1cb6d080d 0x3516134865116f6 0x351e3ed82310d09)))) (q (q (q (w 0x159c3fa8b9d12dd 0x173c21f8ce11a8e 0x2f14427814b0b96 0x5b454f8cbf0ca6) (w 0xbd407d81230042 0xcf4062895d0222 0x2ef415281790336 0x2ecc4ff8b8b133a)) (q (w 0x35142888ced17b2 0x52e62a8269184e 0x2d424cec36513b1 0x9a44ff821d116e) (w 0x144c3288c5516fe 0x216c4f0414b8296 0x2f162a28aaa916f 0x2724235858b0f7e))) (q (q (w 0x9645404bd985fe 0x16c45328c430f7e 0x299617f8bd90cce 0x174c4d985150f61) (w 0x2f6453286670e62 0x1b2437588b50d0a 0x1d9c0b3816102da 0x1f843ec84eb0ace)) (q (w 0x31540a586510ace 0x2f145ce47318ff6 0x1b4417f89c90b16 0x26cc28a87b894cb) (w 0x1bcc34680fd141e 0x1b4417f816102da 0x174c2d8876f0fea 0x13ac3b78a650cce))))) (q (q (q (q (w 0x29963fa87ed0fce 0x2992595c0671655 0x194462a873102ce 0x10fc32e47318296) (w 0x351c2e585cf10be 0xbfc039816d029e 0x2d0c36488b50f62 0x844698d130ace)) (q (w 0x52c62a85130a22 0x30da32eca990e62 0x16e428f809b09d2 0xf5c0e385cf1176) (w 0x1a146a38845029e 0x5b45a188b5153e 0x159c60387b102c2 0x25d2469c33b066e))) (q (q (w 0x29961ff89a111f2 0x144416182bd11a5 0x1cc428980210cba 0x313232ec7fb0296) (w 0x8f419e47fb831e 0x59c32e431b8636 0x1bcc4ee868c8cbb 0x842469c16102da)) (q (w 0xf5c21f88a30972 0x1a342e780fd0462 0x5b446986f3153e 0x1fb436887b902c2) (w 0x14443b787df11a7 0x52c39885130042 0x30e20a5c1670cba 0x11ac69e465d85fe)))) (q (q (q (w 0x1b7437686b90dce 0xb0c46a47318dde 0x34e433b48d5831e 0x302a4eec7610d7e) (w 0x1a143df88bd10c2 0x1f643b386c9116a 0x5845a185670fc2 0x19c44d44b9d82da)) (q (w 0x5845ce83ff199a 0x2e0c010850b0ca2 0x2e760b38c550296 0x3f43008b2b16a5) (w 0x1b4466186f30d1a 0x1dbc0b3816102da 0x2e0c010850b173a 0x67a5a9cc550296))) (q (q (w 0x175424d85e10002 0x12942d3400182ea 0x9dc0d680010942 0x266416f821303e2) (w 0x10fc000c1cd106e 0x172c2e7885f0c7e 0xb0c3fd41758212 0x52c2878b52835b)) (q (w 0xd340b0899e8297 0x144432881e31282 0x92c68b82ed009e 0x52c1878c5504d2) (w 0x336c15e8bb083e3 0x9de18788dd170e 0x5ec4cf80e315c5 0x13c0f1834d0f22)))))))) (q (q (q (q (q (q (q (w 0x92c32882ed0a86 0x7c413b850b04d2 0x336a0f1c14b061e 0x155c10e81d51312) (w 0x144c134824b0ca2 0x52c18781e318aa 0x7c62388ccc83c7 0x211213bc9ab1301)) (q (w 0x1b4434680fd1656 0x7c2250c0211932 0x8c425041f187fe 0x129601087ed0d1a) (w 0x1a146a38c0d0f7d 0x20bc25285670fb2 0x59c0b681f11036 0x78c010865102c2))) (q (q (w 0x34aa2d3c14b18aa 0x39c0ac82a7036a 0xd340748c6c82b3 0x18c29e82a700aa) (w 0x137c26d84dd036a 0x166c12981290906 0xcf437b892f0b3a 0x59c2b388d280c7)) (q (w 0x15e409880f08253 0xf5c552809b0aee 0x1ab43d886c90d0a 0xb7409487df0fb6) (w 0x217c2df88bb0b72 0x2fa42e585cd0b9e 0x31440d882f1726 0x14dc29c81f119e2)))) (q (q (q (w 0x5b404a8a9f00c6 0x9ac0ac816702d6 0xcf4111827704b2 0x842d385110296) (w 0x7c2031cc5503c6 0x30da098c4711976 0x13ec2dc809b038e 0x301c2e783d71812)) (q (w 0x1ec43428d470f7e 0x20bc0948beb0fb6 0x5b454f81311036 0xb0c19d816102ce) (w 0x169c2888063057a 0x52c62a81e30042 0x1a146a385fe80c7 0x12945f485670fb2))) (q (q (w 0x5b40f8881b105e 0x4c6010865102c2 0xffc2388cf503e1 0x2a9412b821082b3) (w 0x22ec2dc843f013a 0x351c60385cf07ae 0x2fac3ed87b10d0a 0x56440d882f0252)) (q (w 0x14440b0816d153e 0xc7419c83370262 0x18c17a831f0632 0x52c62a81e30042) (w 0x4a618c8b5a80c7 0x1a143df8cb70f61 0x4c63ec86eb0d92 0x1a343e38cb70f71))))) (q (q (q (q (w 0x159c3f386f30da2 0x31540f885150262 0x18c289865103c6 0x5b40b381610296) (w 0x255436440638ffa 0x277436e41318dd6 0x1f6400087be82b3 0xbf41d784c28003)) (q (w 0x236c59282270456 0x1f1c3dc84a1141e 0x1c643f386d10d1a 0x18fc21f80010ace) (w 0x172c2e7885f1136 0x20bc40d8beb17d2 0x14ac0f8850d153e 0x5840b3816d18aa))) (q (q (w 0x194428c8587051e 0x84031814b0a16 0x6031850f03c6 0x18e039817517dd) (w 0xbaa0bac2671779 0x78e5c882a3042a 0x24320f8c0e11105 0x2dfc5a889ff043a)) (q (w 0x309c134865715be 0x99c070886e842b 0x174c0a6881a844f 0x94e40f8a1e8457) (w 0x95e17783151919 0x2f5c0d08ad913fd 0xc4418a81230092 0x9a40ee824b05e6)))) (q (q (q (w 0x95c0eb8c8c85fb 0xd9c432836284af 0xbb4133817a8633 0x44435c431f85de) (w 0x17a419843378236 0x46608c8ad4875f 0x1502250c0851079 0x99c17944a587f2)) (q (w 0x137623e845c8987 0x1dfc3bc8b6f0eed 0x12cc25a85ee8a6f 0xdb22bccd1d0aef) (w 0x186c57345a786ee 0x8bc46745d588a6 0xd6c2088b5e8bc3 0x99c1294411880e))) (q (q (w 0x10462088a7c84a7 0x17a636f88851079 0x17be13587910a85 0x262a18fc735063d) (w 0x1e4454445ff8172 0x46608e81188c37 0x1cd605a80b70a85 0x207e57b804b1079)) (q (w 0xb72441c0e1181d 0x1834300832f1042 0x20865bf8bb28c1b 0x10aa467c2ab145d) (w 0x2453a48d38066 0x237608e8d3291b7 0x268a4c4c1dd05e5 0x59c5968c1b160a)))))) (q (q (q (q (q (w 0x12962aa84a49317 0x150a2aac55112ed 0x1532135c26b0806 0x1536476801715e6) (w 0x116a4ccc4391845 0x10dc399499f872e 0xd341a484268e67 0xaa406982d69357)) (q (w 0x61c0bc817d18da 0x286c1f840d38316 0x283e14f858493bb 0x117a50dc0e114fd) (w 0x17b21cbc3970246 0x252a53ac829045e 0x8bc28e494b933e 0x9a408d8880933f))) (q (q (w 0x19743af4881968a 0x23e253fc6e50d8a 0xd8a1a5c34b0722 0x10e421b87d70f4a) (w 0x23e436c836295c7 0x26aa579c3ff1162 0x11541e84b2b8872 0x2d6e1b3886296a7)) (q (w 0x2c125afcba71225 0x2e0e0b180f30bba 0x1cf45c9c3d71481 0x1d5c3a2874f0cea) (w 0x37c4b44b9d8ea2 0x233611d88cc92d3 0x239a22ac455092d 0x15145174ba78612)))) (q (q (q (w 0x2ec62c2857f0556 0x160c49a89110a7d 0x19d442a8750978b 0x2d4c2134bd78e8a) (w 0x1dac5d3877096a7 0x26b25ecc6bf0ed2 0x2a4c61d4c0987f2 0x46c3194c378a9e)) (q (w 0x10744bb4c43822e 0x109a20ec4391846 0xc244664c4d86ee 0xd3400b8a78919b) (w 0x14e41024c8d869e 0x32ee69b87c8840b 0x10aa642cc850e79 0x1eca016c02d0052))) (q (q (w 0x7342e487c117de 0x32fe1988a490c0e 0x1e1c5aec4eb16b9 0x1b043bc877f0eee) (w 0x2c943654cc38f02 0xb7c17f86c50d8e 0x349c2e5885f1136 0x2d743774ccd97d2)) (q (w 0x1b9c37286ed0d72 0x336e65b868e96bb 0x113a676c5690fcd 0x202c1be8cf58212) (w 0x345e06283f31a27 0xdb230cc61911e1 0x39c41e842b005a 0x2d2e5a587469a57))))) (q (q (q (q (w 0x1f62676cced0e9d 0x126a69bc74f0ade 0x184c3064d39814e 0xe3c600885c9a7b) (w 0x40c17f885c9a8b 0x33b26a5c38f1a93 0x31043774ced8002 0x39453b4c418f86)) (q (w 0x2f643c789329a9b 0x1e3e3b887690d7e 0x8ca6a7c5690df9 0x294405e86d70ade) (w 0x20442e385b1134a 0x19fc1f987290c62 0x57c4ba87b10d4a 0x119458286c502ba))) (q (q (w 0xbec3d587ad0a56 0x56c0b087770f76 0x35245f2866c8467 0x1eb617d838f039a) (w 0x1a1c3948629152d 0x352a3d6c7ad0d96 0x1eb43bf86c1039a 0x73417d8be48f5b)) (q (w 0x2a5e3e087790d02 0x57c4ba83f30f5a 0x143c010823308ca 0x229c42e47ad960a) (w 0x1e1c65d8d03071e 0x11943d687e90f92 0xb6428780210466 0x8ce285816102b6)))) (q (q (q (w 0xfcc21480c51999 0x73430086130e52 0x1ecc2878021117a 0x1eac37286c518fe) (w 0x7346a247ad8f76 0x2fbc12c8c5298ff 0x31fc376807317be 0x1eb452982fb1802)) (q (w 0x294a5efc23308ca 0x1b0417f8c5398fe 0x8cc3d68bdf0efe 0x21845f54bdf88ca) (w 0x2fae5f48073117a 0x1b9c3e086c714a6 0x119411987ad17be 0x2fbc45e86b897bf))) (q (q (w 0x18c42e985b11972 0x5b44ba83f3089e 0x2c143d682d91802 0x2f7c287802108ca) (w 0x2fac36348bd8466 0x8445e86e70f82 0x119411987ad0a1e 0x1fa44538c52917b)) (q (w 0x5b469d4bdf88ca 0x2f7c3c3850f0042 0x32ec59286310ba6 0x1eb445e87e90f92) (w 0x1eb6285823308ca 0x4240e683291491 0x1eac37287b30eee 0x19ba194c0210f76))))))) (q (q (q (q (q (q (w 0xbec42e8be50212 0x269a42ec1cd071e 0x217436f883506fa 0x8b465f437d871e) (w 0x1dfc343810905f6 0x2a5c54f837d0dda 0x1a3c1168c0486fb 0x1f2437a87871a06)) (q (w 0x59454f832906fa 0x1194287802102ce 0x15bc3a3432985b2 0x2176436896e86fb) (w 0x1eb4119850b0651 0xca60e68be48467 0x184c2e9820b1069 0x82e0848cf50c62))) (q (q (w 0x181c30485fd10b9 0x160c1558a128f5b 0x93c124801490bb 0x2cfc5a08c9e802b) (w 0x131c513424f848e 0x1ddc17d8ce490db 0x34ac696836c917b 0x269e073842b160a)) (q (w 0x129c2c64a9782b6 0xbec41944a785ba 0x216c2d8865f094e 0x206c0848cf50c62) (w 0xfcc2018801152e 0x119432886711352 0x31e259fccdf05b2 0x21c41c7891902ce)))) (q (q (q (w 0x46768cd109d6 0x2002438cb3f0466 0x21c466f4b3f8002 0x2ddc2ba8a1290e3) (w 0x2a5c3188b431022 0x1df41f984030e52 0x2c144ba88010d92 0x15d62b382d908ca)) (q (w 0x2d061f98c450851 0x197c2e9885b089e 0x1f2c2a48bdf8cce 0x1df4084870d0f26) (w 0xdbc5a181090f5a 0x1f344a88a4d152e 0x1f6c16c84651002 0x15d611985670aea))) (q (q (w 0x159c2ba82fb0ef9 0x6cc07782ba8aeb 0x4dc50a8a4509e2 0x197c4e48d271426) (w 0x216c37985d30b8e 0x1eb43948a970c62 0x40c1f98403051e 0x2c1436889751002)) (q (w 0x8cc3f682d908ca 0xaee2ba878505f6 0x150406282591039 0x34e240ec1090852) (w 0x284c50a880b0366 0x174c2d882dd04f6 0x20741f98cf50c62 0xa3c3ea852b0a8a))))) (q (q (q (q (w 0x119417d81090f5a 0x1504289897e903b 0xb74227825907e6 0x199c32f85b110b6) (w 0x1194278881d0b1a 0x13c6084848105f6 0x4242788bdf0b1d 0x20044a88a970de6)) (q (w 0x1fb43c282fb0576 0x8cc16c84650aea 0x100c13742bb90e2 0x337c59f82ba89e3) (w 0x15d61178a148577 0x334c5ce82ad145d 0x244c0ae815f0a8a 0xb642328b051986))) (q (q (w 0x2a5c119815b1846 0x207616c82bb12d2 0x2443948a150d81 0x197c010881110b6) (w 0x16340af85130cce 0x26b448983f30a8a 0x308c1198465160a 0x20760ad881d0576)) (q (w 0x2a5c40e82fb1541 0x33d240ec2d912d2 0x244c1f9854516ea 0x11945828b5d135a) (w 0x9645b348719846 0x16c442d82dd19ea 0x1b94333865f0212 0x197c25348bd917a)))) (q (q (q (w 0x129e318885b0b62 0x27263778c410212 0x150c381c0b10e05 0x2722522c429141a) (w 0x129c67a49c98b66 0xfcc4e486ed0212 0x21c452688bd148a 0x8cc16c84650ca2)) (q (w 0x129e40e82bb1846 0x174c42d8b4119e9 0x15142c686670cbe 0x4243d6885d10e3) (w 0xaec23287770dca 0x230c48948bd903a 0x11945828c01135a 0x215433748c39846))) (q (q (w 0x22ec08481650dde 0x217425d860b0f5a 0x233c50647ad8afe 0x144c2ba802090bb) (w 0x21741f98cf50dde 0x199c32f881110b6 0x11943d685450b1a 0x28fa3d6cc23149a)) (q (w 0x15fa42eca911a2e 0x1eb436f885d10e2 0x129c45e88c3149a 0xaec611823308ca) (w 0x32b459244a7903a 0x2fbc01047ad89d6 0x18c42e988718a26 0x1b7c0848777089e)))))) (q (q (q (q (q (w 0x59404a8054917b 0x2ae40ed805f09c6 0x29141bb87010a26 0x17e4a8842712da) (w 0x1dfc02f83f31179 0x289c2a28acd0f5a 0x1cfc42e8a230afe 0x15bc2408485149a)) (q (w 0x1b7c3be86c10212 0xbec17f87770f02 0x1194611881d094e 0x17e15d823305b2) (w 0x244a0edc2cb16f9 0x58402f44819846 0x1eb658486ee894f 0x14f429f82cd09e1))) (q (q (w 0x2c12278c93b0b06 0x2076611897702ce 0x262c42ec0cb0d79 0x2cbc35c8d130d22) (w 0x25d417f816b07e6 0xb642328b051186 0xaec02f881d094e 0x17e02f81670466)) (q (w 0x16143a389a30545 0x2cbc51782ab0ade 0x2c1424089ad0a8a 0xbec11982d908ca) (w 0xaec02f87bf0ef2 0x181c259888e894f 0xf5c50a892b111f 0x1b9c34080690476)))) (q (q (q (w 0x1eac253815b02ca 0x1efc3bc82330f86 0x2fa461e44a780be 0x163437386810cce) (w 0x1b1c17f816102da 0x8245ec7ab08ca 0x59c45e48c38a26 0x8cc02f881d0a8a)) (q (w 0x1bd202fc2bb094e 0xaee06280e71a26 0x82c253c7110041 0x269c21586f506da) (w 0x15bc12c87570576 0x1ca431885b105ba 0x229c4ba83f30806 0x119458286d31976))) (q (q (w 0x1f843c387c905b2 0xaee0ad820b80be 0x594347823b17a5 0x1eec10582bb0dea) (w 0x8cc3f787870f92 0x1a3a105c05f0fc2 0x5b42e986f51366 0xfcc394863102c2)) (q (w 0x2c143698cbb12ea 0x59c3e487bb08ca 0x17e248820b00be 0x254a105c00104dd) (w 0x159c3684233871e 0x207645482f90577 0x22f640082d90c1a 0x22f2467c2f91829))))) (q (q (q (q (w 0x113c6898613018a 0x24ae1b480d89227 0x231a4e4c2f90c19 0x2c42a148c785f2) (w 0x22f253cc42914f2 0xaec69f48bd937a 0x10a41f988bd0206 0x1194400883301ce)) (q (w 0x2f41c6840c8577 0x170c2278451026e 0xcbc303860910b6 0x1b2445486ad0572) (w 0x114616c85670f96 0x170c09b80bd0819 0x349c31585cb071a 0x244c1f98429018a))) (q (q (w 0x1f5435a86d105f2 0x207205ec52b08a2 0xdbc05e438d85b2 0xfcc214897501b6) (w 0x206c4198cd51226 0x119415d8c011002 0x2f4243805e817b 0x33e43eb40bd99be)) (q (w 0x103607485d68577 0x2e0c29f829d1789 0x17744318a910ca2 0x11462a7857f1846) (w 0x31222ebc05f017a 0x39c0c882d509b6 0x18c417c89b889b7 0x344c22786b90dbe)))) (q (q (q (w 0x274c4aa462b9802 0x1de436386e705f2 0x3145c184db0c56 0x308c23288631522) (w 0xaac2a789350afe 0x28fc24383f30bba 0x2f42a7857f0bae 0x218417040bd80be)) (q (w 0x14fc201820a8baf 0x218c0cb84a91162 0x18ae065882a8417 0xd8a40ecb3f0179) (w 0x11fc241820b095e 0x1bde37b86508417 0x24d427882cd171e 0x2f440e854f0bba))) (q (q (w 0x218a05ec05f05b2 0x207642684f1886e 0x121c02f80bd05b2 0x20b43c0484d80be) (w 0x22c61578332905b 0x2f416c84370415 0x225202fc05f109a 0x10e402f420b8ca2)) (q (w 0x12444d5405f817a 0x21365958c26817b 0x1a4202fc0bd00bd 0x9a44bf40bd90ba) (w 0x22f6400885d92b2 0x17c41786510a1e 0x244c20989749227 0x8ca4bfc491160a)))))))))) (q (q (q (q (q (w 0xfcc33489a90932 0xc245ec85b30cbe 0x1dc435f87590ed6 0x1822119c75f0ed2) (w 0x26ec65a449992de 0x1eec36987e90dea 0x200410a885c8b67 0x17c4bf82330ca2)) (q (w 0x31743dd423388ca 0x201e209880692ff 0x20ba119cb050466 0x234c4b049b980be) (w 0x26ee07388d3923e 0x31411549bd9002 0x322422789610c62 0x2174272892101f6))) (q (q (w 0x144c23289bd1002 0x12444ba83f30922 0x2c1411988071372 0x52c400422b99be) (w 0x3fc51c414b8456 0xf5c1188d228457 0x1eac6708681102e 0x317c2c142338f86)) (q (w 0x204432f858d0a8a 0xc24226863110b6 0x1dc435f8759071e 0x21763b0875f0ed2) (w 0x1a3c33689c50ce9 0xe3c1e3806b0cf2 0x18745518cd31a6e 0x18c431683651022)))) (q (q (q (w 0x3ec0a9844f0856 0xf9c5e2853918a2 0x10e4287815d02be 0x26f63288a6107e6) (w 0x187460f899d078d 0x1134318862d0ba6 0x2a8c69b8073071e 0xfcc21c89bd1566)) (q (w 0x2d2c28783e7135a 0xcdc18486de937b 0x197c2d9814d0b1a 0x113c318885b0ba6) (w 0xe1c294433781f6 0x12419b80151272 0x3a40a9816f024e 0x31442a288d3018a))) (q (q (w 0x26f4134895903b6 0xf9c530848d0776 0xfcc201885d0a1e 0x308c48d8651135a) (w 0x119402f84391812 0x56200acb050296 0x1dc435f86dd13fa 0x131c68241598ec2)) (q (w 0x27843724337965a 0x278437643878d8a 0x11341c3838f0d96 0x71c1868206870f) (w 0x67426382131596 0x93c37586db0a52 0x299c05e8150849f 0x18c443985d3049e))))) (q (q (q (w 0x194453085b3070e 0x2a7c0ac83371696 0x5840b6816b07ce 0x26b41f980150a1e) (w 0x246c24683bb077a 0x2c1402f84651812 0x560a584391846 0x1d7c3ac878f0db9)) (q (w 0x93e1eb88cc817b 0x1afc3ac876b0cee 0xcde3af87690ee2 0xef60738881110d) (w 0x34da2d9c8571829 0x1e3e2c48aa709d6 0xdb432f8711156e 0x54c227842b10b6))) (w 0x57c19b8c5101f6 0x66f 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,16644579511),(2,14794586003383372562438),(5,1026919682631073927),(8,1026919682631073931),(10,5111768931825728345071590386974876),(12,657604719695413264),(16,1425454),(19,6826051995582883504262),(22,14496686215),(23,68915671629080378624761991),(29,299613830707999702000601530415),(32,39881627086777164891029225775240962187),(34,66497856896835771717288075),(47,1094496220117319739),(49,2312459644815663563120083932143647),(61,6494042137350181625991),(62,932325396946477086),(63,788217355763310608),(64,1026919683100868776),(65,932325396946477102),(71,932341339932188702),(72,1080969473349263407),(74,927837191354318991),(75,1121529362753642697),(85,139104530219221),(94,343044507442773455233247416332075552956474),(96,4381525416582647045594305558364296),(105,614076899472173896322188918918),(108,1026932878515314823),(123,977386684672278696),(124,1445717610041507888),(128,9335174031210079281335),(135,1094495670428213395),(140,986388934379659398),(146,837756402579759239),(148,1139516820879220912),(149,105558351282222),(152,10552249264671740616726),(161,9335174031211018780849),(163,2398346971400487747601),(165,623996742166760800759074799772),(172,5111707018198229858482824394784815),(186,102816686727315),(187,118760544854169),(188,873790146729820294),(189,873792345753075846),(190,873796743799586950),(191,124804368777350),(192,76171514204247570341306537),(194,14905419600110310195234),(195,873791246241448070),(196,873793445264703622),(197,873797843311214726),(200,9335174031210683580598),(204,1026919682631073959),(207,10847144912192706764806),(211,869297544769175725),(212,55012618834602977764950150),(214,8929093428670369226921),(226,5050775606442694630595751628365863),(232,2150183021712667094620374800023562),(233,10994736881380184383498),(237,136901480038553),(241,4624854911611423452702424729747624),(242,1053944578930204810),(243,1053944579064422538),(248,120411020255379),(258,75264598447100660375011507),(261,1139547611231764658),(266,9298276039460415529135),(268,824256050333212819),(274,122105197422654854925770786),(275,842273747310370950),(276,102816485294234),(277,10551947467966604615705),(281,594277112914858663136922558502),(283,1094477525197996179),(290,68915893003520062491336849),(293,1094478076094898346),(295,309519165923766788373600247825),(296,8855301948225745174700),(297,6899906537966760255622),(298,8965959894120512471208),(299,76472970648196653763477643),(301,11289920813158069854226),(302,11289920815357093109778),(309,133605830877331),(311,837769598330101906),(312,8929066404873044705419),(313,73146875104243433854058664),(315,828762948696940718),(319,19940793260981850140194676532354359330),(328,10588723865274370416666),(331,11843057419692470886414),(343,1116992773347090489),(349,2031845),(359,1121529912375025817),(360,139104932995265),(379,1288055334031802385),(382,5132051337498636936644635561001099),(396,626466576730749234180510990490),(397,869295894897729693),(399,58639839069354977142194310),(400,9335174031210683146397),(404,32341680553021941620269073),(410,37783396483989135304392752),(411,103678840581145398541441210377745609933873295462116249740809748538),(421,1026941126128033995),(424,34458075586179676921987090),(438,113263121064070),(446,119858982084698),(450,86446239720610822038478870),(451,7018293141067373108565363972071506),(452,8560262142083443261511),(454,1116978473857425467),(459,990912328303599755),(465,73148720008353628869181578),(466,1053955576194228362),(467,1053962173263995018),(471,2398346971951317467174),(472,981899631557959818),(475,8412701700842472407194),(478,8965959893569145815174),(493,9187505488733436240066),(494,8412670175645416308881),(499,133604085973038),(500,1026937277300359313),(506,1522279351851835410),(514,1089990971155439762),(515,1089990970819895442),(518,118760746180743),(520,8929206029653954936966),(523,121510330286227),(526,1121528263443390664),(538,1026940025743884441),(543,3481903),(552,5132066197314314349866151686193344),(554,986407079811612875),(556,66800641758581733673123996),(560,8670960626972128403595),(572,76473745663674071132086466),(573,8412710713539151020189),(576,1121530463741739208),(580,9335079443521531822237),(588,794830954032359615985265115162),(589,282280554095039643588122443794),(590,1139547609419415733),(591,1090000867967975594),(592,824254949747802251),(593,13282196222757367775272),(594,139104530112690),(595,100617260425262),(597,133606300934298),(609,842273747041992851),(613,131957033337000),(614,74962293209714411527602344),(619,1715930838837313578),(621,42041886288399164315498616817104126103),(622,1139531116342124698),(631,2535581007851665260734022372622370),(632,1139536064883138754),(633,2515288693821595256373964144181282),(634,1080982672120594589),(635,12359881541468409315402),(640,1139531665762648237),(641,1135039063399416012),(642,1080994218401956012),(643,1135037413930541228),(644,1135039063399309484),(658,1292566082363998234),(659,10200997912),(662,4612203982417885093917),(665,9335151511563212128460),(667,856725237389638869256136818714),(669,9187573052623585460403),(675,9298249016208954138736),(676,4237577169922119083631047376055497164277121058),(677,1058452027854921882),(678,1026934528185385107),(682,9187573055373505634504),(683,1139544311555596466),(686,9335169527061367193780),(687,1117027414004367540),(688,1135041812513849524),(689,1135043461982617780),(697,4612208495362153349176),(698,11806479219254303875119),(699,31738103154494604124217358),(700,279805581670185881383974608910),(720,16616688737389691836617105506075492358),(721,14647012050793696149510),(722,14315123789751604543522),(723,114912791158918),(724,1012654900665982928595003260938),(725,15089887040847405711394),(726,1982659),(727,3514655),(728,3547451),(729,1715933584797696047),(731,3318029),(732,3481873),(733,3547409),(735,3449113),(737,3416349),(738,3514653),(739,3547421),(740,3383583),(744,136905573728409),(745,3547423),(746,264946674495093971136369180698),(747,1292565532004139034),(748,411078048925814595148352666896638757109794),(749,3186987),(750,1139547611231617208),(751,14942313105852063088706),(752,1418696009391243311),(753,9187347846252058771629),(754,80273610948675),(756,58035191543467790280687646),(758,1445681871819423758),(759,1094498966547316883),(760,34155991687194967395319822),(761,2170465435547780508135207559380998),(764,3383607),(765,103366643605651),(766,3383611),(767,116010826260627),(769,3121467),(770,711649014735487006),(774,129361814882671981649944602),(775,4169432579004432842800),(776,80273610948710),(777,3514715),(778,1089951383434608754),(779,15052993570294320398402),(780,309519165923712745178675937294),(781,73147797450454318183530630),(782,3481935),(783,3514703),(786,132505916866767),(788,2842945),(789,16624464202816157001129998),(791,986403780672577675),(793,1080944184179867760),(794,1116972981198831736),(795,1053937981860438159),(796,2957607),(798,34156139382775536758947882),(799,3416427),(800,3481963),(802,103366643630123),(803,76473745650166568704188588),(804,1053922586415644778),(806,1445724207648178236),(807,9335079443522806939842),(808,1917155),(810,747805852612901954708832616486),(811,1859759),(812,136355885244595),(813,136355885326525),(814,11585118260681968443421),(816,3416445),(817,118761216123083),(818,1026937277300465858),(820,3383659),(824,133605831188693),(825,6715326495144419672203),(830,133605831123122),(843,684627416971264024),(861,1139547611030290645),(875,11585118278274758623261),(876,1094495120471482569),(891,1139544861378617517),(892,11806425149669825175577),(894,819735405792378934),(895,837749804301860922),(896,864771402066083904),(897,102266997989527),(898,9335151511563211866289),(900,927821796849270862),(901,981864992377716826),(903,2951834876848101343246),(904,100617260753031),(905,2914918868503522131982),(907,4169450593402942357552),(909,8633923006042299809964),(910,1134987379708313724),(912,5132066196407620016681475903127746),(913,1135041812513587335),(915,76171514204273408931692711),(916,12765561280206010277917),(917,972886384183664778),(918,1121530462131069129),(919,118761148563591),(920,4868357726708106529163214493966366),(921,133055538389193),(922,133605830647955),(925,1711489362825216060),(967,114856808354487528934244444),(968,116010759078035),(972,1292583126337929242),(982,8855491084563197567006),(990,12885844032),(1019,133605361385670),(1020,864786795631353905),(1021,8929061902373466005673),(1022,16644964464),(1023,1026942225639678146),(1024,2031798),(1025,2629919),(1026,176473696845846),(1027,995412629463302338),(1028,157784281153584),(1029,1288079525166702614),(1030,16644243480),(1031,9187568552321285021865),(1032,3547457),(1033,184172560187440),(1034,157784281120816),(1035,3383599),(1036,981886980193509403),(1037,16644292638),(1038,76472712528893659575697564),(1039,66195625441946408410366091),(1040,76171477315281164759916679),(1041,16644915306),(1042,133605428519114),(1043,76472970792326687528386754),(1044,1441214007528063023),(1045,1734183115005848895502),(1046,8855301932278463569979),(1047,16644522042),(1048,455617246170867498827846647839),(1049,16644571200),(1050,1288079525166702606),(1051,11142315338119512449038),(1052,8965991420966902775942),(1053,14630723674),(1054,100615985512590),(1055,9298276039463032791218),(1056,14027399318),(1057,109413085282471),(1058,1771099123350428139534),(1059,837771247731761298),(1060,2398346977998698528794),(1061,995401079087382592),(1062,16913424579),(1063,1771099121151404851214),(1064,136904768422041),(1065,2398346971950243561486),(1066,13577312602188029632529),(1068,37783212016539602115854383),(1069,3383643),(1071,3416379),(1072,2580767),(1073,1139536064882999490),(1074,1139531116141191322),(1075,101716503879814),(1076,878304192523108507),(1077,14765744323),(1078,1121528812863414441),(1079,824256600021844102),(1080,10552596006107376738335),(1081,3547439),(1082,1117027414004408500),(1083,9187573042176412975271),(1084,1121496924475826326),(1085,16980418748),(1086,869297544769192109),(1087,133606032556210),(1088,8965959893569145757830),(1089,8966144560946687983763),(1090,7084265876919165763648),(1091,824241204979908742),(1092,788217356300238987),(1093,842269348257251467),(1094,1597590),(1095,11843282629912624226318),(1096,932341340804694166),(1097,106113072873496),(1098,1139547611231699122),(1099,2398346971951317434382),(1100,3383631),(1101,3416411),(1102,9335174030109896622264),(1103,1139547611231748312),(1104,2744607),(1105,2951834874649078087697),(1106,990912328639307915),(1107,1134992872366907451),(1108,837755299443515453),(1109,8929061886975671803965),(1110,282280554205729115229634494482),(1111,2398328957551734079502),(1112,11807033199947460124720),(1113,95668787273862),(1114,837756402579324955),(1115,15237573604870793191453),(1116,16711983288),(1117,3481969),(1118,76171477315281166437671086),(1119,1441187618644942865),(1120,2398328957552807952398),(1121,1925166),(1122,102816753819802),(1123,1855518784564428829),(1124,8633918497494601515146),(1125,2398346971951317467150),(1127,11806425149670093611037),(1128,175934544551992),(1129,8966090500158973657238),(1130,76171218835662160956563612),(1131,9150422825756194070571),(1132,990912328639144095),(1133,1089990966658588807),(1134,986402128519151755),(1135,7305784453232726319242),(1136,14698438810),(1137,1080959577744744497),(1138,1080943079768596527),(1139,14020088508102268911676),(1140,1026942225236975816),(1141,118761148981398),(1142,13893181590),(1143,133605361270938),(1144,13577366650333239574576),(1145,1026942225773961410),(1146,7084252354570109820987),(1147,1026942225169875094),(1148,125358889861314),(1149,7084401006900703273116),(1150,115462613680263),(1151,1121521666105114818),(1152,100615380688935),(1153,1116998273120706712),(1154,7084387452663326171179),(1155,133055538405577),(1156,623997044361407790160098787528),(1157,1026942225773822146),(1158,134702725243050),(1159,136903694032953),(1160,7084382990303103352984),(1161,5111781311830842421647131128004814),(1162,118761350373583),(1163,9335147007963584700620),(1164,4612172457219889520669),(1165,1085492868750647490),(1166,9298280542513307254996),(1167,1094477526070509718),(1168,1094477526070542490),(1169,869297544030929050),(1170,9335169527061367455961),(1171,1022417731398590602),(1172,133605361385622),(1173,1026932878716641415),(1174,1094498968963555482),(1175,139104597270716),(1176,136905573867689),(1177,104576695564619044209549341),(1178,136905573990569),(1179,14094508182),(1181,1121530462130938039),(1182,120410617782426),(1183,6973675491067398676618),(1184,1094498968359362743),(1185,104576031414278396255133725),(1186,1292566082363932698),(1187,16711827606),(1188,139104597278893),(1189,8634067138824709456011),(1190,1441220604597829661),(1191,8966176086144348250251),(1192,133605159788691),(1193,13356005721448725102666),(1194,1288061931101593622),(1195,1121529913046376658),(1196,1099011914909311159),(1197,136905506963669),(1198,8966176068551893532811),(1199,616559428347343398083389521968),(1200,8965959893570152480902),(1201,97318457368710),(1202,1026919682631098536),(1203,2312442300053332916468614301057042),(1204,133605159592083),(1205,6420178590514285723782),(1206,14497235079),(1207,1032515441575152628765896966170),(1208,1982646),(1209,2951834876848101343249),(1210,972892982059008194),(1211,1121530463741837512),(1212,981886983818403975),(1213,16711909584),(1214,4169319985712931749905),(1215,9298086840439994327101),(1216,828762948696916136),(1217,1058448728716075162),(1218,15906570445),(1219,8744783630414852456642),(1220,842270998598467723),(1221,5111783786803488685873416168202418),(1222,1121529913046130869),(1223,37783212016548400826384464),(1224,1121529912375124149),(1225,9187564034979104710865),(1226,1139547611231781084),(1227,851282596369686674),(1228,2040037),(1229,136901479940249),(1230,14496096279),(1231,13577312604388730609711),(1232,129207314825421),(1233,131957033336999),(1234,1441187618846277661),(1235,41875164819554403739214933087829065874),(1236,9298276039463033012434),(1237,1769667),(1238,1121511769762234562),(1239,136905506906317),(1240,120960977616923),(1241,1288072926217846801),(1242,100953275647418391828496463),(1243,1878069771875614780),(1244,9150679556780054921402),(1245,8966090500158973657247),(1247,1445724207648047164),(1248,1292601820317450300),(1249,873792346357121158),(1251,3394610782210705539094),(1252,129361814882671981582589978),(1253,1058448728715903115),(1254,309520072064724675183499501597),(1255,4612208486017445355549),(1256,60147454136610015368790030),(1257,157784281153592),(1258,2398346976348290105366),(1259,76473745650139080577949864),(1260,14497136663),(1261,626472622208523650349258932396),(1262,623997044361407779714067169424),(1263,940931153109909574209830920251),(1264,12765709898993713274909),(1265,9335169527061367455956),(1266,14094033031),(1267,118761349963929),(1268,1089990971088339142),(1269,1139544311555612853),(1270,1094495119531548811),(1271,1058466873409495179),(1272,1139516821147566234),(1273,1135043461982617789),(1274,846779546028187787),(1275,1058449279075721355),(1276,13577348635934461657136),(1277,9298280542513911234761),(1278,10588994098295986184221),(1279,1094477526137757862),(1280,1094493470600011923),(1281,34156139261164601313984526),(1282,1121502422705299632),(1283,1139544862318362829),(1284,8929061901822569136274),(1285,76171514204269013838307544),(1286,136903292166328),(1287,9187523502580444749975),(1288,5111783787408652459349597444489384),(1289,1441220604597854264),(1290,1441220604597854256),(1291,103916131229862),(1292,1139539913106481325),(1293,986401580373926022),(1294,73449401725068866288173190),(1295,842273746773524627),(1296,102816619479187),(1297,1121529912375042229),(1298,1135041812513849533),(1299,1121523865061089449),(1300,16711786699),(1301,37782326473739374294351901),(1302,986391134476787871),(1303,4612208486566060326968),(1304,8966176069101918019757),(1305,1094498968963309715),(1306,977397129965658290),(1307,8892393620597372199057),(1309,130306826453197),(1310,1139544862318100653),(1311,1049457474527674562),(1312,37783101309046965024546833),(1313,1094478076094898330),(1314,75264598406562766103584954),(1315,981903479915749491),(1316,4611978784841981575194),(1317,122407096840658888262115334),(1318,1026942224498704541),(1319,8412688189493700214941),(1320,1441187618846318617),(1321,1974318),(1322,133605831155925),(1323,100066094743606),(1324,282280555164973319511150526504),(1325,6899902026121131114550),(1326,1094478076094660755),(1327,601707171482019217629267410998),(1328,1121529913046163637),(1329,103366643761299),(1330,73450914538244491242438850),(1331,1288079523287638030),(1332,309519165923766777377276010522),(1333,936862535503716487),(1334,76472970792326687394119834),(1335,9298023808193931870364),(1336,9298023808193931911324),(1337,6899906535768877908119),(1338,4169256925423617753102),(1339,873796744135131270),(1340,8966135552099978002614),(1341,115462546571407),(1342,115462546571398),(1343,777488611213829415970521333810),(1344,133605831172274),(1345,133605831172277),(1346,8966135553747634798738),(1347,87421308977176),(1348,73146875099734884410867846),(1349,8855274904080005603375),(1350,15369437304),(1351,1085473625619234989),(1352,15638012054),(1353,9187577545776375971992),(1354,134706416558269),(1355,5111714455512012175197135386697874),(1356,16912449657),(1357,711647911263723535),(1358,1121521666105172172),(1359,927828394320977935),(1360,12886392896),(1361,13825917006),(1362,13577312602188029493265),(1363,16107618416),(1364,8929151952371149299727),(1365,134156727894235),(1366,1914091971288039472),(1367,7600896314770914394139),(1368,8855274911783164182555),(1369,12215107614),(1370,7600923311624432263215),(1371,16912924796),(1372,76170370389031857075880091),(1373,7600923336362504347663),(1374,1089970077414260850),(1375,73147133340642768407642226),(1376,564559297937638673671957897362),(1377,837768498281513018),(1378,986391134678106271),(1379,846779545692659851),(1380,133055739748507),(1381,810742502202261534),(1383,7084337941660231131200),(1384,7084391984856363483200),(1385,102816753819818),(1386,824246152782233734),(1387,13087727775),(1388,833262149740863630),(1389,56524108186543937176166553),(1390,115460466196614),(1391,1099011912761753775),(1392,1121530462131003542),(1393,119311240364152),(1394,9187573047675716051094),(1395,12322906976431257542726),(1396,1094487969216225414),(1397,8634062630277010899082),(1398,96217939001479),(1399,1121530463741477031),(1400,9187505475537685807239),(1401,8966104024703361974466),(1402,1067478470576660674),(1403,986391685037899935),(1404,109412078534791),(1405,1974499),(1406,1139547611231781052),(1407,13319008618069786681350),(1408,9335151511563211866284),(1409,1139513522210095274),(1410,1135028616763613340),(1411,1099011912359174291),(1413,7969939295830436675730),(1414,1080994218401956011),(1415,76171477315285562806427817),(1416,13577348635934797389872),(1417,1139516821147680944),(1418,9187564045973885362352),(1419,9335115476166841483452),(1420,10604142622),(1421,7490215850328657715346),(1422,1139547610761617589),(1423,8892357585203820658882),(1424,16241639454),(1425,100066162171934),(1426,12765628834750780792858),(1427,990912328639144093),(1428,73148055839995284340457672),(1430,1121523865061171383),(1431,134704335896755),(1432,1080981022584717456),(1433,9298212923638247186507),(1434,1103483076057931942),(1435,9039854957905986379926),(1436,1139516820946280621),(1437,8929061902373466046630),(1438,14765719633),(1439,2031809),(1442,842273746303697030),(1443,128657693171867),(1444,58639839069350577686372486),(1445,14631223386),(1446,7600878300365559554063),(1447,626468994619191868047584755868),(1448,9298276039463032750258),(1449,66801232180504429300596878),(1450,73146875099735434166681735),(1451,4612208486566060294173),(1452,7416487436222070923322),(1453,9335079443522001625282),(1455,623997044361407790160434364616),(1456,101167351849095),(1457,105563787100188),(1458,9187577558970179969174),(1460,106113475526672),(1461,7121154843320854896670),(1462,1080981022718935184),(1463,12765628834200420999194),(1464,13355924648408021327914),(1465,6715326496793754263686),(1467,37783211917454912755327005),(1468,9187564022332975931565),(1469,8633945524040772264110),(1470,101167352135833),(1471,76171477315281164759933111),(1472,76472970675220451356410024),(1473,616567589962103749681261781143),(1474,76171514204273408931684519),(1475,9335169527061702738093),(1476,1026942225639555229),(1477,8965959894120512495790),(1478,465521978879489530049099808910),(1479,124806650757288),(1480,8412557571359201657000),(1481,37783101309046415268732945),(1482,8412526040113757872262),(1483,869297544769167533),(1484,1135041812513841332),(1485,8929151952371149840465),(1487,7121285486199667286183),(1488,869298094524981417),(1489,1121502422705234089),(1490,65893947393870761792094364),(1491,114852565058373786924490781),(1492,606664069463191116814537130130),(1493,133605361385607),(1494,990912328102273181),(1495,1058466323049701515),(1496,75264192533107112520720444),(1497,1094477526137757831),(1498,136903225057464),(1499,9298262511619103187123),(1500,824245603361079320),(1501,8855148803289835233310),(1502,101167352135827),(1503,8966135552648190288023),(1504,594267439737468380210417491995),(1505,842273747646005278),(1506,616567893005251421378190950552),(1507,9298280542513306992820),(1508,1121521114201645228),(1509,1139513522210095258),(1510,133605361016971),(1511,87421375152144),(1512,19647258430254539801411598),(1513,279805582076014257052965920785),(1514,846779546028318867),(1515,911196412064095052748571549750),(1517,927840490828922958),(1518,927841584031326247),(1520,819735405792378983),(1521,80273610948723),(1522,2914878330610391531537),(1523,16242131034),(1524,981870484633411611),(1526,12483190842),(1527,10551947481162623344671),(1528,12322888955985366671374),(1529,15704416362),(1530,16242262122),(1531,80273610948663),(1532,1982519),(1533,1491059),(1534,8633913996085943459883),(1535,1139544861982597307),(1536,711654509138894875),(1537,6862891406993494630427),(1539,98967590600806),(1541,10551947470166701629457),(1542,32342123247851515010080785),(1543,1094500068474699926),(1544,133606300934345),(1545,12322780866295170981919),(1546,1441214007528095791),(1547,1292568831210217497),(1548,1621361843598065703),(1549,1121502422369714342),(1550,2914801762269296582678),(1551,1288072927291629590),(1552,2398328957001978265617),(1553,16711983320),(1554,1067478468093370536),(1555,138555110088899),(1556,616568195125877223662843969680),(1557,1099011913835569335),(1558,118761350127763),(1559,124806113878154),(1560,176482018385934),(1561,2398346975798534291481),(1562,8412706208291061620930),(1563,76473745663669672883962008),(1564,11584825526706189361181),(1565,1139547611231649980),(1567,1292559484488859662),(1569,8855279415932480438384),(1571,8929251073900189802646),(1572,139104060121269),(1573,1032515441575152628214060523546),(1574,118761350373577),(1575,11142306355109513519118),(1576,76169411027718040785748122),(1578,2031858),(1579,1771099121151404851217),(1580,176473696845838),(1581,2398346971401225904142),(1584,869297544769151130),(1585,1002758937318736161087940681743),(1586,121508585685149),(1587,9298262516566905512115),(1588,9187568541327712297144),(1589,1089951383434608743),(1590,7158165463545855164550),(1591,8412544060560386654376),(1592,7600923328665922953231),(1593,9298239962829606625341),(1594,8043492070650799079567),(1595,12214992912),(1597,37782879876059934434238478),(1598,1292601816894603293),(1600,792372905794208187097280798734),(1601,16644177936),(1602,12483739706),(1603,12215091228),(1604,981871590655615111),(1605,96723363809133160428929071),(1606,133603750527158),(1607,8080601748622762098766),(1608,8707655931444491026493),(1609,6863008500583537827867),(1610,1139547609419653304),(1611,32342123274879160088256529),(1612,9150639005139001606187),(1613,2914842299064660647967),(1614,623997043402050974995499638963),(1616,1094478076094881946),(1617,13087326310),(1618,8855491110951476633678),(1619,1080962878159519856),(1620,9003105606937009922230),(1621,1121529913448792245),(1623,1026919682966642856),(1624,91277847339953085844078623),(1625,1288061931101593614),(1627,34156102417216046910119953),(1630,9335151511563211907253),(1632,1094498966950027442),(1634,8855491099955487432747),(1635,1080963428250927248),(1636,7600896314764337471503),(1637,8855364976073895190575),(1639,37781108803954885181751310),(1640,136355549462640),(1641,12215058456),(1642,16644685902),(1643,16242032718),(1644,1139547609419407541),(1645,5111523784332404990503234255970333),(1646,1288055334031769617),(1647,16644784218),(1649,8929075414271926919334),(1651,32342160285471891861487630),(1652,6789212565475876470904),(1653,626472924476817994559859818664),(1655,8965959893569615552647),(1656,945869183794995350),(1657,708163969013848120570935500822),(1658,12765561280206010277919),(1659,9187577558972394569896),(1661,9298140900131283918875),(1662,828762948696866863),(1663,124806851911818),(1664,8929197011461798740118),(1665,9298212957725321977899),(1667,16107069552),(1668,16242311280),(1669,76471679376112044857458838),(1670,134156727894211),(1671,9335174031210079256727),(1672,9335174031211018780839),(1674,7121289990349184712878),(1676,12322897975829072568334),(1677,111527207249060129654824974),(1678,279805884750195533073965260814),(1679,5111783784686835339746356487331996),(1680,623997044361407767068206882996),(1682,16241590296),(1683,10552519480646496935958),(1684,34153888587224431408062478),(1685,7969921291329209622682),(1687,16913465468),(1688,1094495116645810315),(1689,932332544376094859),(1690,594281947880267333963476230187),(1691,15704965226),(1694,104881067035475740862144538),(1695,981870487519322139),(1696,7158178974346951868550),(1697,73148867505741176723619984),(1699,1080943082251624495),(1700,37782326473734976247775261),(1701,309517351981630540618521722909),(1702,873796744672108682),(1703,819735405792379001)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2576109,get4 s2576109 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2576109 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x8842658a0f0351 0xbac19381fd031a 0xdb4024804f0856 0x2f46288c89024e) (w 0x10e42408545066e 0x154c28b89ad07e6 0x100c21c84810a72 0x3bc5ab40bd935a)) (q (w 0x57c35386e7029a 0x4dc127868102d2 0x174c2e38c5101f6 0x1f0c5d383090cce) (w 0x1d8436387790f82 0x14e405e87ab0f92 0x12044d685450aa6 0x10e4582805f08ca))) (q (q (w 0x1e3a05ec0150296 0xe1c077c85b0cbe 0x1fbc66d86f4849f 0x93c3dd86d30fd2) (w 0x14e41f9898b1696 0x5b424089ad0a8a 0x119400a80bd02c2 0x560a58439160a)) (q (w 0x67433a40bd8a16 0x2f941d7824f8d0a 0x2a8c5508c870612 0x26ec4d343378122) (w 0x1be403585ec870f 0x1d5c35b868f033a 0x1eec3c387e10fde 0x57c0488387066e)))) (q (q (q (w 0xcde58283e702ba 0x2ddc18488590ddd 0x7840938c50870f 0x1d641c387708bdb) (w 0xcdc2f687610d7e 0xf9c0e3805f08ca 0x299c5594337960a 0xe1e2c686670ba6)) (q (w 0x1bbc3a881c50c55 0xe1c64341c58d62 0x1d1c0ce8232870f 0x8ce54f83870f7e) (w 0x1bd434780ff1a51 0x71411987c90da6 0xce42c284bb0386 0x25941768af105ea))) (q (q (w 0x7840ec812702f6 0x5ac4c58a9f02b2 0xf9c19b816102da 0x14d42738513038e) (w 0x12042a285530a72 0x23a424683bb017a 0x26b440383f30806 0x52c21c8c23002a)) (q (w 0x5602f8465160a 0x287205ecc2d1615 0xfcc4e8414b93ea 0x5ea0acc4290856) (w 0x92c521804f021a 0x19443388912838b 0xaac0628c208467 0x33242c2867702b2))))) (q (q (q (q (w 0x56c26281650dba 0x1d942328439149a 0x1d64010838f0ebe 0x5402f875f0ed2) (w 0xbb219bc50f0466 0x58c5218a5d1752 0x131455c857f028a 0x308c526891b02b6)) (q (w 0xcdc1c3c4850872 0x194433880150466 0x1d841c38cde8467 0x17c32886710466) (w 0x59c00a4233802a 0x5ec17542338466 0x27d40a58839021a 0x44408687088297))) (q (q (w 0xe1e2d988e6866f 0x20021f3c0cb183d 0x1944417814b1042 0x51445e805f002a) (w 0x17c3288671105e 0xa7454845b3802a 0x14fc2c1857f108e 0x216c32f85890a8a)) (q (w 0x29141f98403089a 0x13ac2328439149a 0x1da43b8876b071e 0x17b632887650ebe) (w 0xbb407d80ef089d 0xfcc5e285450a72 0x52c1b4896d01b2 0x11940a28c230ca2)))) (q (q (q (w 0x10e46118a4d090a 0x17c2f68517156e 0x3be00a82330b66 0x24840a5c1dd02f5) (w 0x9ac0e28517027e 0x29340778651081a 0x16cc2f684391846 0x59c00a823300be)) (q (w 0x52c17940ef802a 0x9a438881c5027e 0x1efc00a837d04d6 0x194402f80ef0ec2) (w 0x83a077c2330a2e 0x319400a4233953e 0xdf64dc880104d2 0x2c2a227c05f1909))) (q (q (w 0x297417684e5040a 0x51409e816305de 0xdf4227815b0872 0x15e2102c01501de) (w 0x59433b848587ae 0x1d64285876b045e 0x8466487670ebe 0x5454b80ef0a26)) (q (w 0xdf421c820512a2 0x25740bd457980be 0x15e40e2813f1242 0x8144a8840d02ce) (w 0x5421c8c23149a 0x22ba00ac37d01de 0x17c2077c0690476 0x19e404883d700d6)))))) (q (q (q (q (q (w 0x10e4228413f8f02 0x8160dd8142838b 0x20021becb8f19d5 0xbc2228c015038a) (w 0x2bf407584e11912 0x14ec5c18a9309b6 0x24d451f8a910806 0x10e443185dd0afe)) (q (w 0x644254854f089e 0xbc600a880108a2 0x218c64480eb1521 0x30944f88a6302c2) (w 0x15fc49a82cd05a6 0x21ec1dd88ff0bba 0x113c178830f17fe 0x121c00a88010a9e))) (q (q (w 0x10344e142d3802a 0x218c2788a430496 0x9ac4ac84af0cb6 0xb4c00a865105e3) (w 0x13c125444f9372 0x200c60a44519486 0x1ed4270c14d09b7 0x274a2bcc7770dca)) (q (w 0x1bbc3588c1f0572 0x307c40d45b38fda 0x16cc60a86070b92 0x36c01085791066) (w 0xbd407d83bd018a 0x24844a8840d11a6 0x139443184f10496 0x142c17885130952)))) (q (q (q (w 0xb4c4dc844f002a 0xef617a885285e3 0xb4a227c3151461 0x9aa178c2f10002) (w 0x71417844a98ca2 0x332445741c5802a 0x314073822f0dba 0xaac2628a910ed6)) (q (w 0x207443185dd0afe 0x17c3ac87650a9e 0xb4c0e285130042 0x2b0a2d9c01505e2) (w 0x122447f89311446 0x1d942a7848b0642 0xb4c02f81c50b66 0x17720e2c01505e2))) (q (q (w 0x19442278bc9146a 0x153c08082691856 0x714278893a8643 0xbc42a783210eca) (w 0x5602f801505a6 0x4c00b89411a9d 0x1e941a7834d001a 0x1d74426853d0a9e)) (q (w 0x17c00a834f069a 0x25d44038b28802b 0x3840bd405f802a 0x26b20e2c2a90e22) (w 0x11941f9897b120e 0x3fc3d0894308a6 0x31543e287b7071e 0xcbc17688aa85a7))))) (q (q (q (q (w 0x17fc2bf82ab152a 0x2b242038a910172 0xf4c24b841300be 0x10ac214836515ce) (w 0x1edc3e287a10872 0x174c30e814d018a 0xb4c318862d1022 0x3fc097897118aa)) (q (w 0xa1c55e40b98f8a 0x156449a85830b3a 0x1f4c27e84ff06c6 0x242c02f412f8f42) (w 0x10e44bd89fb00bf 0x1662169c7a10fa6 0xd6c2218559025e 0xbc61a78d0c825f))) (q (q (w 0xe3c0e6846b1a91 0x122644d89328643 0x6340dd85070a51 0x15fc26288628b67) (w 0x153c17884391846 0x1b2417f87668bdb 0x196e43488e08c57 0x300a369cc69092d)) (q (w 0x24ea3b2c14d1016 0x5423c7c2c5166e 0xa446d47c180d2 0x20765a4876c8fd3) (w 0x8bc4148297115d 0x211e039822f1936 0xcca426c3090b19 0x26741e24297852e)))) (q (q (q (w 0x1a411d885290af 0x217614482d490b3 0x1bc455480e702b1 0xe3c05c82490e6e) (w 0x1edc3f285290a1e 0x143428584c50f8a 0x121c43184710d9e 0x1e0c3e9897b08ca)) (q (w 0xb0455e84ff05a2 0x10e443687a1113a 0x4ba44ecbf90ea6 0x1f4c44e891b0926) (w 0x264c4d6412f8f42 0x1e843e983e31236 0x227621c812f13f6 0x4bc44e850d05a5))) (q (q (w 0x63c0e180c0825f 0x174442884cb082a 0xb2c00788ed0852 0xb40b7809301b6) (w 0x120c48440c18872 0x3842a68417012e 0xf9430a897b03e2 0x2fe43a987d300f2)) (q (w 0x70e21c802d025e 0x6f450283cd0da5 0xb4e59682c50996 0x158420bc47112f5) (w 0xb4c1ad83df012e 0x10e4060893b1852 0x2fe43a981c30a2a 0x105448a40c1825e))))))) (q (q (q (q (q (q (w 0x1f4c1ef866512ee 0x70e21c812f0f42 0x1e843e9886316bd 0xd9c5a9809685a7) (w 0x70c21c897b05a6 0x13ba060c12f0182 0xccc26084bf0562 0x22ec30385210a3e)) (q (w 0x820e1c5cf0b92 0x54403384ef8a2a 0x1fcc21480c50386 0x25dc20486bb082a) (w 0x1f4c1e983df0cca 0x10e438a879f0f42 0x1e0c11d81630d66 0x1fac0b2868b02ce))) (q (q (w 0x25a0e1c7dd025e 0x1f4c4bd8a4f08e6 0x3040e184390f42 0x3143e040c18de2) (w 0xb0459a85828387 0x174c0e182a68813 0x2a942f886530336 0x6b426541c380e6)) (q (w 0x1b4c5128bb5061e 0x6b649d8b2d058a 0x281455f82170811 0xb142ff812f035a) (w 0x1d4c21c893b082a 0x2e6c0e141ad97f2 0x28140b682230d16 0x1edc378812f0fd6)))) (q (q (q (w 0x6b439b84bb058a 0x2fe43a98b2d147e 0x70e21c87a10182 0x5b41e98d1d0d15) (w 0x1cdc03981c30da6 0x2cb425d8a3f035a 0x2fe43a987a1058a 0x1edc378812f0fd6)) (q (w 0x6b621c87dd0182 0x105468e83e90d15 0x1b4c25d8a3f07a6 0x1e843e985830b0a) (w 0x10e43ee812f0fd6 0x1bc406087b700e6 0xe2c24f87e48387 0x232c1e3851d09a2))) (q (q (w 0x7dc10188991176 0x12d425c86070c16 0xb245e8832d157a 0x8bc0e182ab0582) (w 0x1fac5fc875300e6 0x3043db86f1025e 0xbd40d687830fba 0x2a5457082d28387)) (q (w 0xd941e283d312f6 0x4bc0a880c50856 0x172421c80c10f6e 0x1bc419786071132) (w 0xaac17a81ad0f06 0x1a404f868a8973 0x9c215836d06ee 0x19411081a5053e))))) (q (q (q (q (w 0x7f40fb82010972 0xb0416482cb157a 0x10e406087b70de2 0x2fe43a981c30042) (w 0xc5c1cb893e804f 0x1fec1518a29076e 0x132c4d18363080e 0xe042ff84151732)) (q (w 0x1b4c1468a95147e 0x8401385830b0a 0x1d4c3d087d30386 0x10e4060812f17f2) (w 0xd8c1dc8b16804f 0x1e843e98bb51212 0x255440e80208387 0x199c40885d3182a))) (q (q (w 0x1fcc36783090b1a 0x3144f4847108e6 0x2b242068a9106f6 0x70c4bd846505a6) (w 0x16142a28a3f082a 0x2fe43a987a10b06 0x304378812f0fd6 0x9c0d687830872)) (q (w 0x181c2e489548387 0x3144367894d0eda 0x27a449784730fe6 0xdec56480c5053a) (w 0x1e8451f857b1522 0xb0415580270182 0x1bc45fc87530386 0xb4c1ad81ad0f06)))) (q (q (q (w 0x299a013c12f0872 0x1cc41483b79006 0x2e43f285130e6e 0x11c424387c50d9e) (w 0x1fac3e980271416 0x10e406087b7025e 0x1e0c37881c30556 0x3140774027835a)) (q (w 0x2e61f688410d16 0x8ec199888f0c1d 0x10541f4868b00d2 0xf4c05c89ad12ee) (w 0x70c155802712f6 0x1edc3ee81ad0f06 0x1e843e986f10182 0x2822013c12f0fd6))) (q (q (w 0x2dc0198407023e 0x10543328d2b06da 0x1e843e9884112ee 0x39c214842b025e) (w 0x10e40138bf90ea6 0x26d415588128173 0x2e6c3db85850476 0x23b454887830d16)) (q (w 0xb4c564816102be 0x39c21480b912f6 0x1d4c09787eb0872 0x9e62a802717f2) (w 0x269205cc5af0c19 0x2ef2060c0fd18b2 0x3a4397412f84c2 0x70e03983c4835b)))))) (q (q (q (q (q (w 0x7740918a730441 0xb4e54884ca84c3 0x19c1f6cc3f02a1 0x8c0d785a08973) (w 0x84410780a5007e 0x174c4398151029e 0x1e4453e402384fa 0x8c198403f8012)) (q (w 0x3202011c8110666 0x2052c81110e6 0x46c4e5454d965a 0x16861848c148ac3) (w 0x117a22cc459093d 0x2bc17945f1823e 0x2cc57545ff84ce 0x99c0bc46158242))) (q (q (w 0x1a2e15382a5034a 0x2d1a359c46b16c5 0x124c367c3d10a22 0x29c40c681a88de3) (w 0xd940e141a994de 0x1c5603486888387 0x17c58f8993092d 0xb82397c50d12ea)) (q (w 0x2242170c1cd04b2 0x1444328473781f6 0x1db651f857e8ea7 0x1e7e1c580fb0e25) (w 0x1e8608487991069 0x187424b83d30785 0x53c67385cf08ca 0x15ac60347b7871e)))) (q (q (q (w 0x1f7608d82568f8b 0x1d9669387650ec1 0x147a3f2c57b1301 0xb0c5d047eb8476) (w 0xb0c0f1833c8587 0x78e0cb830b172e 0x13ca161c38f0c31 0x9f418281af00b2)) (q (w 0xcc4108809b0a3e 0x16ec32585a11052 0x188444c881110e6 0xa5e14a829680b3) (w 0x1612182c2cd1955 0x21522ddc57f10ba 0x156433246198976 0x191a3f9c4970b3a))) (q (q (w 0x31242ae46478326 0x2bec660871a9027 0x99613281930a16 0x249240ecbd70e7d) (w 0xed44f144f189e2 0x2bac22f83f7074a 0x2c6c22e43a588e2 0x102c09a43b588b6)) (q (w 0x303c48e4135817e 0x10e402f48359522 0x92c684485d92f6 0x259432387fc911f) (w 0x1f4444781df03aa 0xc5465341df8342 0x77e0d081df0622 0x2e4465382870549))))) (q (q (q (q (w 0x3422323c1a10fa2 0x1f8c49987c31502 0x145428986570f6a 0xaac4a6860710b6) (w 0xb9462186ef054a 0x1e040ef87ef034a 0x191c18986cd061a 0x1f464908d08861b)) (q (w 0xc3632381f7061a 0x191e1868a431a11 0x43608681110c65 0x227618681d5111d) (w 0x2d5a027c04f111d 0x1e0458387ed0a8e 0xaac15e82890582 0x11ac34586cd0fde))) (q (q (w 0x13c31981210f86 0x6843ce889d194e 0x1b3418681df0fde 0x13e0d28647021a) (w 0x13e027891f1a11 0x38c3198c431311 0x274a086c04f01ba 0xb2465341df85ea)) (q (w 0x2752186c7fd0582 0xbcc37782f501f6 0xaac062810d05d6 0xc340ea804f053a) (w 0x3422086c2c50f02 0xbac0868315042a 0x13c14e830d03aa 0x3840748632821b)))) (q (q (q (w 0x13a186c04f042b 0x27fc684454781ce 0x1243e84647821a 0x172a345c30d03ba) (w 0xc540a687ef0912 0x1f0c14686cd194e 0x2bbc3f180fb0222 0x144c3da82f304c2)) (q (w 0x1ff408680c50a2a 0xa84377830d03ba 0x151c32381a1009e 0x3ec40244898d16) (w 0x122411182f30662 0xc340ee80c505ea 0x191c02782a10dde 0x77444785470f02))) (q (q (w 0x154c684404f861a 0x13c5cb8aef194e 0x4343fe86470342 0x1f0c084876a809f) (w 0xc361ff8970821b 0x122610185970a0d 0x8aa106c22f0419 0x218432e422b93fa)) (q (w 0x78e15e81e28a8f 0xd0c1a384d30f2d 0x165e2b58026857b 0x2b1a323c0b518e9) (w 0x20244d9465d83c2 0x2164342468b8476 0x1f462cb8cd70efa 0x1dc28a8b31092d)))))))) (q (q (q (q (q (q (q (w 0x2541e6897a900b 0xd5c53b880502da 0x13245898b5f1212 0xa4134880f037a) (w 0x256596829d1172 0x24c02489f11421 0x2e5c54781f5048a 0x9a404a8081034e)) (q (w 0xa7445c802904be 0x1f4459040958872 0x314134831f05ea 0x22402480130052) (w 0x13c042809500ee 0xe0c64e40778a1e 0x9a45e384cb06b6 0x31ac651408984be))) (q (q (w 0x3a4133817d04d2 0x69e0488232812b 0x23c2119c3d71a39 0x60404443cd845e) (w 0x1f460de80888303 0xf6e33283db0d75 0x20162388483074d 0x140624183150a01)) (q (w 0x19c673850d19ad 0x165c5fa86850f7e 0x119401082070492 0x143c07d81230086) (w 0xc540eb82570b3e 0x92645c818d09fe 0x924040843910d9 0x22e404a825f04d2)))) (q (q (q (w 0x9262858bc3053a 0x319c26286251359 0x4c21c85831732 0x9a412f8249178e) (w 0x9260738095053a 0xe5a430c0770129 0x16142c088ff152a 0x9840fe8081037a)) (q (w 0x9a4091831f10c2 0x254009800704be 0x101a0dec29d1172 0x161451f8261882a) (w 0x9a40de84390b06 0x99c04a8013053a 0x1f4411041bd8042 0x97c1348bc700ee))) (q (q (w 0x77412482a1053a 0x78422c4077812a 0x11660eb8206863f 0x16063c08c730661) (w 0x172445d86070a3a 0x25fc4af48618b9e 0x307c3da87bb0eee 0x11843d5486190c2)) (q (w 0x1b143dd80ff194a 0x25ea447c14d183e 0x1604290889d87a6 0x173c2e488bb0c0e) (w 0x16060628861111e 0x25ec21383d30385 0x31460f85cf0c3a 0x70c55a87b48387))))) (q (q (q (q (w 0x2e645e384bb0b02 0x25ea0e1c4390b06 0xcf4122858193ba 0xd7c63388b90492) (w 0x9a421c8583176e 0x2e9424f4245853a 0x13a43d681e108c2 0x1bd4184822f12be)) (q (w 0x70c37786df0d72 0x319c5cc8249037a 0x25407384390b06 0x91414e826904be) (w 0x107c0888044848b 0x160c5db8c67048a 0x11604a829d0872 0x78458683b912f5))) (q (q (w 0x254022859f0492 0x10e45068986848b 0x914177812304c2 0x9a42ce859f0ab2) (w 0x22e404a801304ce 0x145a122c045053a 0x11142c18591063e 0x114122848710c6)) (q (w 0x92404a801304d2 0x82414e88b901ce 0x127c28b4045837a 0x160c47f83b30776) (w 0x91645c8013152a 0x107e20282610b05 0x1df21ccc399093d 0x17242cb8607182a)))) (q (q (q (w 0x11ac4df4445983e 0x1ae437a86e7182a 0x15140e186ef0dbe 0x10e427a84390b06) (w 0x2e6422e8bb705ea 0x91412f84390b06 0x39c0de820905c6 0x9a414e80950492)) (q (w 0x16020e1c04505ca 0x2edc1af81c302da 0xb8c12284390b06 0x9240de8209008a) (w 0x70e134829d012a 0x160a122c4431929 0xe6428b44438872 0x10e42c284c906c6))) (q (q (w 0x95c12284430b26 0x11417182e50386 0x9a445c81bd0412 0x92404a8013053a) (w 0x307c4508c12808b 0x1b4c5cc8914837b 0x9a402284430872 0xcf20e1c25f053a)) (q (w 0x9a45e381c30fa2 0x70e12f829d0492 0x1fcc4318471012d 0x9a40e1830f0872) (w 0x22e402280950026 0x10437841c3853a 0x218c264837b04ae 0x199436984970b22)))))) (q (q (q (q (q (w 0x110c21c82450b0a 0x9240e188b90026 0x114134825f053a 0x51c3424041812a) (w 0xbd42cb877d0dd6 0x12c177807904d2 0x8404a80c50092 0x1dc02280e70386)) (q (w 0xe743df42458082 0x1740e38a4b00aa 0x3ec34285d9030a 0x1bc3648303060e) (w 0x1684198814d19ba 0x204443985d30046 0x8bc275851d0ca6 0x1bac3c9870d0f96))) (q (q (w 0x34245fa877d0fc2 0xa3c04481ab0b2e 0x2f1c25d8095018a 0x70c010825f053a) (w 0x114288826901ce 0x914124804100ee 0xb242638bc68083 0x1145c282a6808b)) (q (w 0x97c13480810592 0x68463740458082 0x15c454688b303c6 0xe3c387405d858a) (w 0x6d41028b3a80df 0x22654f884e80ef 0x259204ac3d70789 0x1c220d5c1b7118a)))) (q (q (q (w 0x70e045821f143e 0xa945cb81a11721 0x2cbc56e41e3854e 0xa9c1528b65034a) (w 0x1b92102c001058a 0x8840328155199e 0x87e06282590542 0x39c5408d270dc9)) (q (w 0x15142c586670ba6 0x194410f8c1b15de 0xbd40fb8513194a 0xcf469087bb0d8a) (w 0x64c11e8b390636 0x8140628001058a 0x154c2cb421f8ebe 0x68457787b117b6))) (q (q (w 0x8f610f8001058a 0x2b04204828519ed 0x1e2c16288b90482 0x9060008c1b0162) (w 0x194468781670649 0xcf450b8ce30a26 0xb1410f823d0482 0x81628a82050002)) (q (w 0x6e410fc4390a99 0xa8400082c51302 0x9062a78704847b 0xed417f849112bd) (w 0x1bbc39887ad0d72 0x9262a38954848b 0x19b436581cd0971 0x2ab2122c2450492))))) (q (q (q (q (w 0x54442785cf096a 0x19dc36e84eb00ce 0x9143b587670ed2 0x1a3c25c86f4848b) (w 0x2cbc22142579a06 0x31400082c5048a 0x5840b380b104b2 0x9040b0824584ae)) (q (w 0x88c6638b3b0a22 0x306c06282c5140a 0x8411e816d0002 0x34d42eb814c8483) (w 0x9145dd8a8b1782 0x5840b38259018a 0x416286511a1e 0xb141208ce30a22))) (q (q (w 0x8f40b680011836 0x1e3c214423d8042 0x8f4120c0010872 0x50c53f87ba847b) (w 0x10fc108819b1676 0x32cc2e585cf10be 0x58436286e5153e 0x1d7c00082c502ce)) (q (w 0x814010823d1996 0x1494659424584b2 0x1b143728aaf153e 0xcf40b3816105ea) (w 0x912142c75f058a 0x412c8285198e 0x9161028021047a 0x2260b080890dc9)))) (q (q (q (w 0xa9460d80c50336 0x41628ccb048a 0x5b41028021047a 0x2266658088840b) (w 0xa9c12c80c50491 0x32f211ec2c51836 0xe0c4d142458ab6 0x98c4c883051836)) (q (w 0x98e28682048493 0xa1610282d10001 0x217c53f82591301 0x1b9454f8cb30b96) (w 0x59c0b086c511aa 0x1eec00082c502da 0x1d7c0108205050a 0x816102850f04c6))) (q (q (w 0x281468a8b8b0301 0x2e7c5ca4181858a 0x10415181a1034a 0xb1445c8b9703c6) (w 0x98e102800103c7 0x290c2f78471024d 0x75c0fd88130b3e 0xa1602082a683af)) (q (w 0x2e12182c2c51836 0x311c2cf4307858a 0x2c4c28081ff18c2 0x104183830f1a16) (w 0x418282c51172 0xc3c3934307840a 0x2242888b7b0e36 0xc1c43e82a5018a))))))) (q (q (q (q (q (q (w 0x5b416282630042 0x81400083050336 0x21f421c88768113 0xb14182808904d2) (w 0x2efa044c2050002 0xb4402282a515f6 0x2de418288771172 0x98e16282050112)) (q (w 0xbc131880f00b9 0xb1445c830516f2 0x1760008089040a 0x2d440ae816303ad) (w 0x32bc294857b1206 0x260429f824b03f6 0x2d42044c269031a 0xc540fe85290af6))) (q (q (w 0x6344c080890406 0x14a2044c2690a7e 0xb240e08b510b26 0x2c7a0ebc53f0376) (w 0x164c2838b0f0872 0x27fc13b81b90a52 0x22438d8bdb03ae 0x143c132850b00ba)) (q (w 0x2bec33e891b0a7e 0x14343c587af04d2 0xcc018891e8113 0x75e0158cee8063) (w 0x8162ff81f70bf5 0x7dc0d58b8f10fd 0xa1c0db82691242 0x5fc1a6894083ef)))) (q (q (q (w 0x92c2fd826382f6 0x8146178940860b 0xc1e00785ff0166 0xa9415481f71485) (w 0x195c4b041f784d2 0x2418381f70e6a 0x31c46f86a4860f 0x47c2d186e5029a)) (q (w 0x19543d5803d0bce 0x172440b8c4b041a 0x181c30487bb0d8a 0xcb40f4844f0626) (w 0x8bc17a8b8f17a2 0x1ed43bb824b15a6 0x144427287890e0e 0x210c003801b099e))) (q (q (w 0x195c01088670ca2 0x22416c805d069e 0xa940db82ab0336 0x7dc07d82690552) (w 0x20842be842a8037 0x12bc0058031062a 0xa940db853f0512 0x322201ec2690552)) (q (w 0x36456d859f0916 0xffc2be82d716a2 0x28c46128517035a 0xc4005803d0496) (w 0x250415481b703ee 0xa9429f8289095e 0x2ddc372403d84d2 0x17401e896081b3))))) (q (q (q (q (w 0x1eea01ec01b0112 0xc5408d87ab01b2 0x2e5419b8c8f0d8a 0x1454095824b02f2) (w 0xf4104821d034a 0xfcc2a284af0512 0x6c4a0853f069a 0xaa415281f7036e)) (q (w 0x6e183826900ba 0x234464782ab1765 0x172462586070f56 0x1eec372814d0b96) (w 0x3ec17a87770d8a 0xc54134831318a2 0xf4201ec05d0326 0x4ae21280d98cca))) (q (q (w 0x3a40c480510092 0x19444a0867d069a 0x314183803d0a22 0x9a41898c51032a) (w 0x39c02e8193062a 0xbc456f88b2807b 0x7a60c7828d142e 0x15e2178c0e70035)) (q (w 0x195c32880210a22 0x139c06c85168627 0x1094257859305fa 0x129418989410a7e) (w 0x4440288049064e 0xbd4062805d0026 0x7a41788089007a 0x6c17380fb04d2)))) (q (q (q (w 0x14542708020807b 0x1c0431986050e12 0x22402e80fb007a 0xbd400d80c5060e) (w 0x12bc095403d85e2 0x145c4a0853f0cfa 0x4c4ae81dd0ca2 0x2484131804b00a6)) (q (w 0x22400d8307007a 0xf600d80e904d2 0xf422880e90609 0x13243f2401b8036) (w 0x14cc32c82f2807b 0x117422f839700a6 0xa8a044c12308e2 0x2340ab40d9850a))) (q (q (w 0xd6c1fb8a6c811b 0x22c07181568257 0xb2406c41e9823e 0x1a32173c1a3050b) (w 0x194454042f180d2 0xc6e2188ae28627 0x992196c54f0a79 0xd7c48b42658a1e)) (q (w 0x89e0048226866f 0xc121afc0091435 0x26ac395430588a2 0xe5e02e85e88707) (w 0x252a129c00904a5 0x1c4404399914a 0x10c62358d4a878b 0x24aa20ec35b0839)))))) (q (q (q (q (q (w 0x3c30a446186b2 0x4ae1b0812a8917 0x282a270c9ab12e9 0x26ac51f44e59846) (w 0x141e0a48cf289eb 0xc62292c35b0aa9 0xd6c40343198692 0x7060e085b28693)) (q (w 0x207a0e8c17303a1 0x111c5c145478236 0x70e28a81c28aab 0x2d7a2accc231211) (w 0x26ac02f45799846 0xc7e4fb831e80bf 0x8ca2bdc43d1069 0xd74230423380d6))) (q (q (w 0xd861b0852486bb 0x275a1a4c3570691 0x38401f43578582 0x70e04281c2807f) (w 0x53a18fc65d063d 0x1186033822d1012 0x12e2292c4411755 0x11c46444581845a)) (q (w 0xc541888b8e8b27 0x16ce09189888623 0x18dc025802d0311 0x13c457a845e8baf) (w 0x3f44a244f188e2 0x119c2ef45d99966 0x542cc446788d2 0x11a625784ad0fa6)))) (q (q (q (w 0x12b6187887b1701 0x63c00082c500ed 0x12be0b08b6a80ef 0x2a3467481990545) (w 0x166600082c50ae2 0x110a2efc37b1345 0x4a41628b3b0a9e 0x10e400045e78002)) (q (w 0x132c1248d1e8bd3 0xefc59883810ab2 0x4162858500ba 0x2da411986ea8493) (w 0x26cc23289c08bdf 0x22d4375897b0c56 0x165a2fdc7e10d0a 0x59c07d8be90956))) (q (q (w 0x1fdc00a897a8bff 0x17fc451859706ca 0x161402e83bf07ae 0x165a2ffc001058a) (w 0x268c30acb051822 0x19b4347823d12f6 0x17ec16285850bfe 0x17a449d85450492)) (q (w 0x40b0816d02ce 0x144c3d6423d80ba 0x25ec0108465131e 0x2da425786f50466) (w 0xb142c284bb047a 0x24ec2a282490bf6 0x5840b681670bd2 0x217211ec05d0002))))) (q (q (q (q (w 0x1534124897b0c2a 0xb142b88a8d0872 0xefc0b3816d0002 0x1d743b3824980ba) (w 0x9243ed423d847a 0x166211ec23d0f3a 0x42f18a050616 0x40f181808493)) (q (w 0x10e45134181847a 0xce412481b98372 0xb1411e80d90302 0x6e42cc41818002) (w 0x4a4589831d0bce 0x40c082c5140a 0x166459c82728253 0xb140a1807706ae))) (q (q (w 0x164c2cf40778002 0x2ce40ff89f112c6 0x5842ad8599195e 0x3641878aef036a) (w 0x15c4546812900ee 0x40c08167058a 0x4162827680ef 0x50e28780768253)) (q (w 0x4a603b82430251 0x415084390811 0x1dc12682470b32 0x11412041818252) (w 0x2a3412381290302 0x416282d10ae2 0x2de4022412980ee 0xb441628571151a)))) (q (q (q (w 0x25ea022c00100ee 0x13140c0c43900be 0x15c454683bf0a52 0xc9410182c500ba) (w 0xb441418167008a 0x403b8129140a 0x12542918584808b 0x1dc00082c5008a)) (q (w 0x17610f8000808b 0x131c2cc828d0885 0x4a4502807700ba 0x260202ec001058a) (w 0x11402e818d0286 0x1502000c001058a 0x3840c440458e06 0x1264198405d81d2))) (q (q (w 0x1ad42b4869a80ef 0x1eac084875e8253 0x4245b741438dca 0x100c1368542836b) (w 0x78e59987c88373 0x30ec4ca82030101 0x10642b1421f912a 0x30ec1018994847b)) (q (w 0x1bbc11d866e8483 0x1cc3da42438dbe 0xfcc11542478dde 0x9261f989e08457) (w 0x229c35f83090ee1 0x9de32386ce84e7 0xa0e4d58b5b084d 0x27b2146c40d0311))))))))) (q (q (q (q (q (q (q (q (w 0x23fc2c242c58742 0x2bc0bf8542863b 0xe84214845d14ee 0xc9641283ff12da) (w 0x1944192839511f1 0x3ec16e82591502 0x1e543e6882508ba 0x23fc5d5433987fe)) (q (w 0x2c467f817d1002 0x23bc607893d0742 0x194412c82dd01f6 0x16342a2853d0a82) (w 0x1f341ff833908ca 0xce6330885f0f2a 0xe24d800303a1 0x74634982b90de5))) (q (q (w 0xaac1528b7d01ce 0x12be0738bb88933 0xb7a291cbb312c1 0x316a29ec58f0c06) (w 0x1f4010866f039a 0x1bd22a6c065011e 0x9ec379858d0416 0x142fa825b0076)) (q (w 0xb6c16f82590152 0x182400f85fd0cc2 0xcc446583af0c0e 0x1b5437081cd045a) (w 0x1cc201dc6ed0a56 0x218c52686f50a1a 0x2a637186e91216 0xbec0b784870de9)))) (q (q (q (w 0x1444215803b01b6 0x23c3378021079e 0x436f828f00fa 0x11941df801b0dba) (w 0x25440d686050072 0xaac2ee86f48077 0x8bc414881b142a 0x2c8c00d83970dba)) (q (w 0xe2c22686311022 0x1bc41f984030dce 0xefc21387f707a2 0x1bbc28a802108ca) (w 0x2c8a03ec6eb0a1a 0x1f41b380a90036 0x145428880210dd6 0x1b8c3748665077e))) (q (q (w 0x1b74139854c80fb 0x400d84a90dbe 0x23e55986ed077e 0x5452688630a22) (w 0x2a637486e31216 0x206c21c841d00f9 0x15bc01d86da8417 0x82c05484370dd6)) (q (w 0x45ab86de8077 0x15fc36d82ab0a8a 0x1bac40d856f0b0a 0x1bd421b8c110d72) (w 0x54238890b08e6 0x119437186e90076 0x2a616585d08077 0x19c400a808f00f9))))) (q (q (q (q (w 0x242c248850b0ca2 0x1ba43718a4d10c6 0x1f6590803b1642 0x1af433a8cb70e9d) (w 0x27e43c2408f8ea2 0x167a105c7810efa 0x27a213dc1fd03fe 0x6542d6886306f6)) (q (w 0x7f40ff8afd08fe 0x250a16dc27b08e2 0x1df437583330c52 0xe5e2cb8cd70d92) (w 0x1df437588a90889 0x3142cb8cd71a12 0x3c18f80210822 0x121c28583a30a26))) (q (q (w 0x2fd21e7c4710906 0x121c23283cf072e 0x1e421cbc47117ce 0x39c47b84110432) (w 0xcec1cb815d0b76 0x218c155836706d2 0xb6c4d589e90b0a 0x6540c6822315fa)) (q (w 0x11fc0fa81fd03fe 0x7d613d84710906 0x19e43bb83d70415 0xd41c4420b8f02) (w 0x215404e80950976 0xf5c45d85b90c3a 0x300435f40358476 0x2765f4876101fe)))) (q (q (q (w 0x1d1a10cc54f1269 0x8641be427b9926 0xd6c2af853285b7 0xf5c3f5433b86b2) (w 0x2524130894686d3 0x7ec175804114c6 0xa321c4c3150b3e 0x21ac091872111fe)) (q (w 0x286428081950712 0x7ec1778a6309fe 0xdb2146c3150b3e 0x125c4b684270796) (w 0xa3432c88750676 0x13fc50c89490326 0xc542cf81fb05d6 0x108c0738276851b))) (q (q (w 0x14040ca88f70506 0xbbc175847f080e 0x11c40fd831514c6 0xa0a13bc28d090e) (w 0x298c2038277091e 0x11fc18a819503f6 0x36213bc28d08e2 0x23fc2be800d1166)) (q (w 0xa0a19dc195031a 0x11c4129828384c2 0x145419d8195051a 0x64c13b855d0b36) (w 0xa0a129c501062a 0x145419d8253040a 0x64c13b855d0b36 0x11c418a8501032a)))))) (q (q (q (q (q (w 0xc7c1d14205851a 0xc5428084fb03b2 0x1162129c28d08e2 0x4c02188ff03ea) (w 0x10e18a8501032a 0x7d410b857d01b1 0x49c0af8061040e 0x2f540ea82ef0086)) (q (w 0x64c2ae859b0a2e 0x11c424383150a02 0x10e1028253051a 0x1924385838f1405) (w 0x1fc045823b07ae 0x2e340328acf0386 0x10428b804f16ca 0x315453182eb0002))) (q (q (w 0x1861778a63024e 0x8845c682a119e1 0xbbc02482eb0a2e 0x11fc531840700c2) (w 0x13a42c881ff03f6 0x11c412982050086 0x10e18a828d090e 0x11fc431891b1629)) (q (w 0x143c19d81f51356 0x10c5c384ff147a 0xc542808195051a 0x240c0ae81268087) (w 0x2bf45d9848708e2 0xc1c0fd82630b3e 0x10c12584511486 0x92a021c001062a)))) (q (q (q (w 0x259a030c20103f2 0xcc40f780a104f2 0x204409c8137065e 0x23bc00a407f8b8e) (w 0x49e0048ae88143 0x27ea09cc00118ed 0xa3c03f41958a56 0x14bc63b86790d06)) (q (w 0x16c432f86d70b1a 0x40c592863110b6 0x19e4184846b0862 0xeb4269407f8272) (w 0xa1c1be41398756 0x30ec2ee82191846 0x11743cf845a8387 0xb7c2fe88c683df))) (q (q (w 0x42461941f585f2 0x7ee654858283f3 0x6aa0ffc56d0e7d 0x86c43341ab83b2) (w 0x12c0bd81751442 0x14ac0ff87e90eea 0x1e120ffc1570892 0x56421c82018aca)) (q (w 0x1e0c3bc838f0d66 0x63445941598efe 0x20f42618acf0056 0x29bc2c3884a840b) (w 0x17c42a382f3028a 0x81e41e804d0892 0x1c0469982050822 0x39c0fb802b0986))))) (q (q (q (q (w 0xb241004205907a 0x1c043c387dd0403 0x39c3bd87e902b2 0x566442878300ca) (w 0xe942788b1f0111 0xc545c882c908e2 0x1dd43bd87870256 0x1e142bd890a8113)) (q (w 0x1c0402685f10aca 0x3dc214802d07ee 0x2bdc04485870402 0x221412f83bf02b2) (w 0x81450f82a9054e 0x1e0c41e87750ef6 0x1c02044c0e703ee 0x3dc24f802d009a))) (q (q (w 0x2e440ec82ef0406 0xa9a0acc25f0ef6 0x1e0c0ac80e70402 0x287c15382a903ee) (w 0x10420acc83d01ce 0xbcc1338885077e 0x7dc3c1877903fe 0x20f40ac802b01ce)) (q (w 0x1974101849e8403 0x20f4025804d040e 0x80610080e703ee 0x5d413381ab05e5) (w 0x56401582010e02 0x2d82015c83d0ef6 0x63438085d701ee 0x232431b826704be)))) (q (q (q (w 0x12c0ff8779145a 0x7dc3c1802b0112 0xae3ba80e7107a 0x70a025c3ff13c9) (w 0xc2c65040898482 0x1bac0af868482b3 0x1f620bac07300d6 0x1f8418483870a22)) (q (w 0x14343ed41ab8d92 0x11cc23884650356 0x31407d857a8357 0x57c3758c1f029e) (w 0x182c2e480350d0a 0x1b243f085a10c0e 0x1f343ca88ff02ea 0x11cc238846d0926))) (q (q (w 0x242c23781ab0f62 0x2ec201ac7cd0f2a 0xc2401a87db098a 0x242c3f086c911fe) (w 0x1e54238847308de 0x114a01ac4650f9a 0x19c01141758212 0xc2436441ab845a)) (q (w 0xaac06c41c38fc2 0x284c401880a83ff 0x8160048b548403 0x3242103c4390359) (w 0x85e199832f0446 0xc8a120c0e911f9 0x10aa129c59d1292 0xa3c40042779086))))))) (q (q (q (q (q (q (w 0xa0e17d829084f3 0x10e41ff8afb14f1 0x9c147880105b2 0x1142c142878ada) (w 0xa362868014808b 0xa1e2b68027050e 0xfe42a880450851 0xa3c4bd88008523)) (q (w 0xfe42704287850e 0x10e448d83eb0543 0xd6c21982a08617 0xc7e62684e08543) (w 0x1e54286830b050d 0xa3c2b788010f9a 0x4c2143c56d004e 0xce43be85cb02c2))) (q (q (w 0x11cc364862b16ae 0x1f8419282ab08ca 0x15142a78651141a 0x11453c8363018a) (w 0x10e44d78361128e 0xb642b6802707fe 0x1f341478801050e 0x2732022c56f0f2a)) (q (w 0xb64364862b08d6 0x1df407786ea8673 0x151419c816702b6 0xe0415580c50afe) (w 0xa1c5538bb51082 0x2243f087b11696 0xfa463b831f07e6 0x1e54022801512f6)))) (q (q (q (w 0x15b401388010542 0xa86147856f0f9a 0x1bac66982fb03f1 0x59c0ad81630efa) (w 0xa844bb85450672 0xa1c4bd831f07e6 0x2243f08b4b0f9a 0x15b40138045002a)) (q (w 0x10e42b7828f1002 0x265a0fcc28f1002 0x153c196853f0806 0x10e43a981fa8543) (w 0x15b4013854f0673 0x7e4147880105b2 0xe06065880a8677 0xb642b68339004d))) (q (q (w 0xce60fc828f1002 0x34da1c0c5d30701 0xa1c55384eb0a22 0x15bc19d87e103f2) (w 0x8ec03b4389851e 0x1df463b862b1a7e 0x5840af815b04de 0xa1c55382d912d2)) (q (w 0xcec3f080451696 0x154461a84650aa6 0x15bc3e6879503f2 0x9c14783391002) (w 0xa5440540778ada 0x1f8417d8283145e 0xce42a2856f0676 0xa3c0228b4b0212))))) (q (q (q (q (w 0x334c1c0866684df 0x1df41c4816b0b12 0x119403b86eb04de 0x2d2c3ca87cd186a) (w 0xcec3f081f9008a 0xce42a885450ade 0x15b4013828f1002 0x11614788010872)) (q (w 0x30ea03bca410cd5 0x1fc33641f98542 0xc5c125407f8d02 0x11ec1ff81ee84df) (w 0x183c36887c70966 0x3061eb80c117a6 0xd7411f868d00d2 0x2b6411182d70102))) (q (q (w 0x1e143eb87a50442 0x7be15582810de6 0x1e94034823b0181 0x30637987850fae) (w 0xd7406081690d19 0x1fb40f781e51206 0x1dbc28a87b90a1e 0x1c44153891f0556)) (q (w 0x400381a501d2 0x7be0da87c68183 0x145454080ad0f72 0x96413a81b30936) (w 0xcc419781cb11ae 0x226c30382df05ba 0x1f542e585c910be 0x19443c2828f0fe2)))) (q (q (q (w 0x1f9c16c80010de6 0xfcc1ff81ee815b 0x3043068a7d0c26 0x1e143dc80730042) (w 0x1f9c00086f30fbe 0x14343f641ef80ca 0x1e1428a8739182a 0x145446b42238002)) (q (w 0x294430385fd05be 0x16f42fa80cd04b6 0x1e8c38c80a7000a 0xb640008785051e) (w 0x181c11140058072 0x18d400282dd0bfa 0x1fb2002c01d0a56 0x326428682df0bc2))) (q (q (w 0x12a400280c10e72 0x53403280c503de 0x1e1429580ad029e 0xb6400086f30fbe) (w 0xbc2002cc550fce 0x1b4428a87b902ca 0x76000878505f2 0xffc49684dd1351)) (q (w 0x3f408486d10f8e 0x13a41b440ad81f6 0x121c0b2859f0d1a 0x173c3dc87ed1176) (w 0x740a785150a1e 0xbe436882f50de6 0x43c282fb0fea 0x1bcc32880ad000a)))))) (q (q (q (q (q (w 0x7611884b8800b 0xa12056c3ad09e5 0x24345c889db0342 0xaa060cb0105d6) (w 0x1c02015c00115a2 0x33600080e901c2 0x167a0f7c5670d69 0x10e4406422385ca)) (q (w 0xa0e1fc831e84b7 0xa163128497163e 0x96c35186ab0b2e 0x224c34f42878d5a) (w 0x20442e9894d0f82 0xb5428581c0852b 0x70634984af02c2 0x3ac57d87350141))) (q (q (w 0x18841e380010716 0x26414a806902de 0x1fdc1b28bab0d4a 0x1a4412d8929018a) (w 0xa560a4801508e6 0x1a6434f8c7d183d 0xa54335850f02da 0x96c49480c50d4a)) (q (w 0x70400a84730d22 0x542a982ab1252 0x27ec1f5857f063a 0xa1c02f8359098a) (w 0x1adc12d86a30d56 0xa320e0c50d101a 0x1aac0e0828508e2 0x706692825b0d46)))) (q (q (q (w 0x14540f480311a85 0x10a421581c10d2e 0x39c0af888b04b6 0x25442cb41e98d36) (w 0x96c34d86ad03d2 0xc421541e98a4e 0x1a5c356859719a6 0xa1e543825b022e)) (q (w 0xa360168227110d 0xa3434d896917f1 0x7a4543828702ae 0xb434b428d84b6) (w 0xa1c0ab828d005b 0x1ada143ca8704b6 0x28432588f1186e 0x26d4013889900b2))) (q (q (w 0x1a5434d856d04f2 0xf5c34f822f0d52 0x18844da40598d4a 0xf5c02c80a5814a) (w 0x1340aa80870d4a 0x46c34f822f00ca 0x1645a28cd280b3 0x57c335815b0d22)) (q (w 0x7a434c8287000e 0x1660e086b104b6 0x1344357851310dd 0x119424b83d30e2e) (w 0xb74229872904b2 0x181c42485fd10b6 0x1a4411d89a505f2 0x42c33583f30d4e))))) (q (q (q (q (w 0x57c21480fb023a 0x1a7c66980e7107a 0x1ac400380590d3a 0x2920f4c25b0382) (w 0x238c1eb8cd301ce 0x12433586a50d32 0x19403a8087010a 0x704358825b03d2)) (q (w 0x340434d40758d3e 0x16412d80270ada 0x2961048075150e 0x26d2016c9690059) (w 0x1a444d286071132 0x19ac352815b07ae 0x294010815f1122 0x704358825b005a))) (q (q (w 0x2a1c02c869d0d3e 0x11434d402d80ea 0x1ac411d802d107a 0x16434e869f0382) (w 0x2eac692402d979e 0x10a405b8697025a 0x16403a8a8702b6 0x2cf2016c02d04b6)) (q (w 0xcac3488521090e 0x704358825b05f2 0x31449440598d3e 0x1d65f78c1f0d4e) (w 0xfcc4bd846519e9 0x159c1f284290d6a 0x302c405866b018a 0x1a7401686930d4e)))) (q (q (q (w 0x216c2e486ad04b6 0x242c4d8814c814b 0xffc49486d9018a 0x1a8c35585c9014a) (w 0x3494016869304b6 0x16425e86b4814b 0xccc35b82ab0bba 0x181c3258a15182a)) (q (w 0x1a7434f822f014a 0x96c0e086b11a4a 0x161202cc4ef0d5a 0x30444948a810e06) (w 0x1da052c05f002a 0x125c35b83d307d2 0x194405280778112 0x1d401085130d5e))) (q (q (w 0x1ad41b080590d4a 0x1a8c35585c90ace 0x1a7401686930d3e 0x1ab412d81c10d62) (w 0xd8403b40759a4a 0x1ac412d86a30d56 0x349434e869f0382 0x19aa03bc6ad03de)) (q (w 0x1adc1f482fb0d16 0x20341b0808912f6 0x1abc19286a70212 0x96c35186ab00ee) (w 0x1a4c34f81c10d62 0x1a94692869d005a 0x103c13f407780b2 0x163407e81370a92)))))))) (q (q (q (q (q (w 0x1a441398a151426 0xdbc23884730d6e 0x1dc232805f002a 0x181c2e0865f00b2) (w 0x1a74692852b00ea 0x1aac35486a10d2a 0x1a7c0e086b104b6 0x1aba02cc02d0d26)) (q (w 0x181c4738c151186 0x5342e585c90cc2 0x1ac412d8929018a 0xb4349869f0382) (w 0x6c669405f88ca 0x1de00a83bf00eb 0x17e35b805900be 0x3492052cbf90d35))) (q (q (w 0x11cc03b405f80be 0x16cc34b407780b2 0x4de5d5895104d2 0x2c2c05e89830915) (w 0x1a940de8021026e 0xd941b380c50716 0xffc494890b11de 0x1a4407f86a70fee)) (q (w 0xb434986a30d56 0x1dc12d80fb00b2 0x1a4202fc05f1a4a 0x1a7c02f830900ee) (w 0x201202fcd250d6e 0x5bc0038a6b0a22 0x2804476801b01d6 0x349400a83bf07be)))) (q (q (q (w 0x17c243886308e2 0xb412d86a30d56 0x224094405f80b2 0x2c3203bc25b00be) (w 0x9bc2cf898509be 0x12941f4816f062e 0x1a8c355807704d2 0x125c02c802d0382)) (q (w 0x1a5a03bc05f04b6 0x144c4fb840d044e 0x167c4c2850507e2 0x30d41f4816f062e) (w 0xb40e086a30d56 0x10c02f825b092e 0x1aec62a412980b2 0x1dc12d81c10252))) (q (q (w 0xfa203bc077014a 0x1a8c35583e50506 0x29602f825b092e 0x6ac11986211a31) (w 0x1a428986990d5a 0x19ac35486a10d2a 0xb4349869f014a 0x1d41e981c10d62)) (q (w 0x16412d805f092e 0xe3c5d686a68253 0x8ec0348a030716 0x13ac052866b02de) (w 0x1ac403a81290d5e 0xb4349869f0382 0x125c1e986b700b2 0x349412d805f00ee))))) (q (q (q (w 0x195c5558014805b 0x466940598a2a 0x215c3e0405f805a 0x1bdc0fd407580d2) (w 0x2644000854f05b6 0x23fc148836280ef 0x4a60c88026814b 0x1d1209bca81004d)) (q (w 0x17a0c8c67500d2 0x11c422e41ab8196 0x7a603385d88383 0x21aa0f7c543004d) (w 0x58436d41fb88e2 0x9be21c84e084b7 0x242a13fc34d06a6 0x1272141c0151822))) (q (q (w 0x6c2cb428791fe 0xa4606d82d6851b 0x9a14ac1650da1 0x49c0134237846e) (w 0x42417d82dc824f 0x93c0358bdc8543 0x1b8c039878a849f 0x2c7427c828685e3)) (q (w 0x65e1668197048a 0x9a122c3ff004d 0x150401342878a7e 0xc5e41c8026859b) (w 0x101a19cc535004d 0x153c013433b8a56 0xda61fc802686bb 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1581239),(1,18943649122957368540276134029824450600),(2,614091710362990686518079586363),(5,1026919682631073927),(8,1026919682631073931),(10,133605495619790),(12,657604719695413264),(13,133603213631566),(14,4169175852932669816849),(16,1425454),(17,8782530966338704686193726175043598),(19,1982578),(21,842273746303631424),(22,12886147096),(23,68915671629080378624761991),(24,1094484123408851079),(26,9187473964628374462511),(29,1094506665678716958),(30,75264672225056010184048814),(31,113261980008595),(32,1121499123834839191),(33,139100771770541),(34,483383),(37,133605360787591),(39,1080966727188471920),(44,134156727853231),(46,873798944634888330),(47,1245208),(48,1094477526070567053),(49,2312459644815663563120083932143647),(55,32342123342444148541308942),(58,100955858448253203230482449),(59,76473745663674070930563258),(61,6494042137350181625991),(62,121509457936414),(63,539789010548616072404778049552),(64,1026919683100868776),(65,932325396946477102),(68,1139547611231650008),(70,932332544376094855),(71,4868357715826667284900997350473759),(72,1080969473349263407),(74,12322933991431280402446),(75,1121529362753642697),(78,8043618172539943247899),(80,1094496219311980698),(82,75264598415563367617413306),(84,136905573720217),(85,139104530219221),(86,2515288693821595278891962281033762),(92,86747179741256303241551898),(94,7969939295831846011032),(96,344405969339219948460585438679841136541866),(102,100615448510528),(105,614076899472173896322188918918),(108,1121499123901980838),(119,34155069282441684479819793),(123,977386684672278696),(124,1445717610041507888),(128,9335174031210079281335),(134,8855419042361449373723),(135,1094495670428213395),(140,986388934379659398),(146,837756402579759239),(147,113259765194866),(148,9335174026812032729202),(149,1139531116543754394),(151,101167352160403),(152,10552249264671740616726),(154,85836869512945915763302412),(155,124259512238194),(156,1630361895557537869),(159,594269252609454745176567570470),(161,8043708259925788049435),(163,2398346971400487747601),(165,7158178969948368552070),(172,1094480824873951386),(186,12765556771658043711519),(187,118760544854169),(188,873790146729820294),(189,873792345753075846),(190,873796743799586950),(191,124804368777350),(192,1121521665501151432),(194,14905419600110310195234),(195,873791246241448070),(196,873793445264703622),(197,873797843311214726),(200,7600878292668978028559),(202,9298280541962477576307),(203,76473745650144578807226549),(204,1026919682631073959),(207,10847144912192706764806),(211,747788326878469900157426458666),(212,41874576557865098696580131602163679366),(213,83566574952471),(214,118761148833927),(218,104576031409769848825667615),(220,133605830910099),(222,2914918868504595914774),(224,139102919475354),(225,1134992874849968189),(226,58639654561377445085495434),(232,9150296712868308394014),(233,10994736881380184383498),(235,1094477526070321287),(237,136901480038553),(239,157792602693688),(241,9298212975317508284491),(242,1053944578930204810),(243,1053944579064422538),(244,18136064221712409658892305),(247,124258908258418),(248,120411020255379),(250,2398342472749400956954),(251,1094477526070411414),(252,76473745663672971687313590),(253,16980336835),(255,1121499123834732601),(256,37782289463144991978414102),(258,8929061901823173116039),(259,136903090692231),(261,911198831170220991801190776880),(262,11142342363015744405542),(266,1080964526017429616),(267,96722773211589328304087096),(268,1139547611231617193),(271,626472924476817994562544238760),(273,9335115471767922434203),(274,122105197422654854925770786),(275,102816619544723),(276,102816485294234),(277,63775449080547921094746137),(281,4169432591649756012561),(283,842266599142613106),(286,1135043461982658740),(288,115462613950599),(289,8855301933380122583070),(290,14698569842),(291,8855364983772758269967),(292,12766097227253968789533),(293,1094478076094898346),(295,7600878292668508332047),(296,8855301948225745174700),(297,76473561092630749182853276),(298,8965959894120512471208),(299,5111746632279486936597428240244758),(301,106115086336030),(302,11289920815357093109778),(304,1103514964244193426),(305,73449143448125039587704966),(306,133606837543093),(309,133605830877331),(311,136903292207304),(312,8929066404873044705419),(313,1135009371148263485),(315,972873188299301014),(316,2031671),(317,8043618185727237677083),(319,16711794883),(321,8966167083895177724098),(322,8966203112692129661122),(323,134155586650226),(326,102816618963022),(328,74960485199097861758058647),(330,136349173612572),(331,2398324453953180459022),(336,94905288935630121780789279),(343,1116992773347090489),(349,2031845),(350,199027308986435),(353,309519165923762285324668370958),(354,1094503916765421707),(358,134154512908402),(359,1121529912375025817),(360,139104932995265),(361,131957033074838),(365,76473745663674070930456748),(368,11585361481450729627674),(371,1121499123834757255),(376,927848736225615887),(379,1288055334031802385),(382,5132051337498636936644635561001099),(386,8965964399369407094918),(387,133603213631635),(389,75264598474123357516841154),(390,14698569910),(392,1139535512979595432),(393,133606368043186),(395,7158178972145177116786),(396,76472970792327787375550618),(397,14564294776),(398,9187523509178924023992),(399,118761350373582),(400,37782879876059936313434141),(402,8966176086696251818178),(404,32341680553021941620269073),(406,1139547611231699154),(410,37783396483989135304392752),(411,1139544312495554773),(412,134705409843314),(413,981901281160478835),(420,14832804046),(421,1026941126128033995),(424,34458075586179676921987090),(427,9335174029557926109352),(430,139104933027954),(431,120410349166739),(432,136905507078357),(436,14295916658),(438,113263121064070),(446,76473745663674068514472104),(449,118760544723082),(450,86446239720610822038478870),(451,37783101309053562094321711),(454,1116978473857425467),(460,1053963273782313099),(467,1053962173263995018),(471,2398346971951317467174),(472,981899631557959818),(474,66499000698567076326113426),(475,1445705510245605390),(478,6973162020228349214734),(482,1094477526070452363),(486,111225787599529898595065903),(493,76473745650163271578804418),(494,8412670175645416308881),(499,10551893424772149927961),(500,1026937277300359313),(502,1771099123350428106766),(506,1522279351851835410),(514,1089990971155439762),(516,1121515066753458342),(518,118760746180743),(520,8929206029653954936966),(523,139104932815056),(527,9187568539678109270162),(538,1026940025743884441),(543,3481903),(545,16712106168),(551,9335147005211651268781),(554,986407079811612875),(560,2398346971400487780369),(563,122407429003680743806222365),(564,1139536614437535858),(572,76473745663674071132086466),(576,1121530463741739208),(578,34155954789203220348674062),(580,130307833176253),(581,8634062628076712550547),(588,9150409317152643817502),(591,1090000867967975594),(592,824254949747802251),(593,13282196222757367775272),(595,100617260425262),(596,133606367748243),(597,133606300934298),(598,9334921798841533825192),(599,100615447625752),(613,131957033337000),(614,74962293209714411527602344),(619,1715930838837313578),(621,1292595219824869423),(622,1139531116342124698),(626,9298280542513307295960),(631,1695790),(634,128107601871054),(635,12359881541468409315402),(640,139101979762861),(641,1135039063399416012),(642,1080994218401956012),(643,86445796998759650079006742),(644,1135039063399309484),(657,8965959894120512471190),(658,1121529912576123015),(662,4612203982417885093917),(667,856725237389638869256136818714),(669,9187573052623585460403),(670,37782916774041237999403034),(677,1058452027854921882),(682,75264598384045866873987223),(683,1139544311555596466),(684,76171514204273411079438536),(688,1058448728715944075),(697,4612208495362153349176),(698,11806479219254303875119),(699,31738103154494604124217358),(700,76171514204273411415015624),(704,2398288421856552861713),(721,14647012050793696149510),(722,14315123789751604543522),(723,114912791158918),(724,1012654900665982928595003260938),(725,15089887040847405711394),(727,3514655),(729,986391134678147211),(731,3318029),(732,3481873),(735,3449113),(737,3416349),(738,3514653),(740,3383583),(744,136905573728409),(745,3547423),(746,264946674495093971136369180698),(749,3186987),(750,1139547611231617208),(751,131957033328807),(754,80273610948675),(758,1139547611231822045),(759,58336500476497087697379358),(761,2170465435547780508135207559380998),(764,3383607),(766,3383611),(770,711649014735487006),(774,129361814882671981649944602),(775,4169432579004432842800),(776,80273610948710),(777,3514715),(779,15052993570294320398402),(780,13577853039091116417041),(781,73147797450454318183530630),(782,3481935),(783,3514703),(786,132505916866767),(791,986403780672577675),(793,1080944184179867760),(794,1116972981198831736),(796,2957607),(798,34156139382775536758947882),(799,3416427),(800,3481963),(802,103366643630123),(806,1445724207648178236),(807,9335079443522806939842),(808,1917155),(811,1859759),(813,986395533261389980),(816,3416445),(817,118761216123083),(818,1026937277300465858),(820,3383659),(825,6715326495144419672203),(830,133605831123122),(837,34155069282443883503108113),(861,1139547611030290645),(871,8154397743114857177230),(876,1094495120471482569),(892,11806425149669825175577),(894,819735405792378934),(895,837749804301860922),(896,864771402066083904),(901,981864992377716826),(903,2951834876848101343246),(904,100617260753031),(905,2914918868503522131982),(906,8855085735304879136783),(907,4169450593402942357552),(909,8633923006042299809964),(910,1134987379708313724),(912,5132066196407620016681475903127746),(913,1135041812513587335),(915,76171514204273408931692711),(918,1121530462131069129),(919,9187564041576375713986),(921,133055538389193),(922,133605830647955),(923,932341340804661275),(925,1711489362825216060),(946,10552519497145680912406),(950,9187577545777785454786),(972,1292583126337929242),(976,3357676757270472679438),(982,8855491084563197567006),(987,65285942272292748158779406),(990,12885844032),(992,1288072926217814033),(994,98967590600819),(1019,133605361385670),(1020,864786795631353905),(1021,8929061902373466005673),(1022,16644964464),(1023,1026942225639678146),(1024,2031798),(1025,2629919),(1029,1288079525166702614),(1032,3547457),(1034,157784281120816),(1035,3383599),(1036,981886980193509403),(1037,16644292638),(1038,911196412064140109638250856502),(1041,16644915306),(1042,133605428519114),(1043,76472970792326687528386754),(1044,1441214007528063023),(1045,1734183115005848895502),(1046,8855301932278463569979),(1047,16644522042),(1048,455617246170867498827846647839),(1049,16644571200),(1051,11142315338119512449038),(1053,14630723674),(1054,100615985512590),(1055,9298276039463032791218),(1056,14027399318),(1058,1771099123350428139534),(1059,4169319980766740209695),(1060,2398346977998698528794),(1061,995401079087382592),(1062,14020088509750529499165),(1063,1771099121151404851214),(1064,136904768422041),(1065,2398346971950243561486),(1068,34155069282443883503075345),(1069,3383643),(1071,3416379),(1073,1139536064882999490),(1074,1139531116141191322),(1076,878304192523108507),(1077,14765744323),(1078,1121528812863414441),(1079,824256600021844102),(1080,10552596006107376738335),(1081,3547439),(1084,1121496924475826326),(1085,16980418748),(1089,8966144560946687983763),(1091,824241204979908742),(1092,788217356300238987),(1093,842269348257251467),(1094,1597590),(1098,1139547611231699122),(1099,2398346971951317434382),(1100,3383631),(1101,3416411),(1102,16711909457),(1103,1139547611231748312),(1108,837755299443515453),(1110,282280554205729115229634494482),(1111,2398328957551734079502),(1112,11807033199947460124720),(1113,95668787273862),(1114,837756402579324955),(1115,15237573604870793191453),(1117,3481969),(1119,1441187618644942865),(1120,2398328957552807952398),(1121,1925166),(1124,8633918497494601515146),(1125,2398346971951317467150),(1127,11806425149670093611037),(1131,9150422825756194070571),(1132,990912328639144095),(1134,986402128519151755),(1136,14698438810),(1138,1080943079768596527),(1141,118761148981398),(1142,13893181590),(1143,133605361270938),(1144,13577366650333239574576),(1145,1026942225773961410),(1146,7084252354570109820987),(1148,125358889861314),(1149,7084401006900703273116),(1151,1121521666105114818),(1152,100615380688935),(1153,1116998273120706712),(1154,7084387452663326171179),(1155,133055538405577),(1157,1026942225773822146),(1159,136903694032953),(1160,7084382990303103352984),(1164,4612172457219889520669),(1165,1085492868750647490),(1166,9298280542513307254996),(1167,1094477526070509718),(1168,1094477526070542490),(1169,869297544030929050),(1171,1022417731398590602),(1172,133605361385622),(1174,1094498968963555482),(1178,136905573990569),(1179,14094508182),(1182,120410617782426),(1184,1094498968359362743),(1186,1292566082363932698),(1187,16711827606),(1190,1441220604597829661),(1191,8966176086144348250251),(1193,13356005721448725102666),(1194,1288061931101593622),(1195,1121529913046376658),(1196,1099011914909311159),(1197,136905506963669),(1200,8965959893570152480902),(1202,1026919682631098536),(1205,6420178590514285723782),(1207,1032515441575152628765896966170),(1209,2951834876848101343249),(1211,1121530463741837512),(1212,981886983818403975),(1213,16711909584),(1214,4169319985712931749905),(1222,1121529913046130869),(1226,1139547611231781084),(1228,2040037),(1229,136901479940249),(1231,13577312604388730609711),(1232,129207314825421),(1233,131957033336999),(1236,9298276039463033012434),(1237,1769667),(1239,136905506906317),(1242,100953275647418391828496463),(1243,1878069771875614780),(1251,3394610782210705539094),(1252,129361814882671981582589978),(1255,4612208486017445355549),(1257,157784281153592),(1258,2398346976348290105366),(1260,14497136663),(1261,626472622208523650349258932396),(1263,940931153109909574209830920251),(1267,118761349963929),(1268,1089990971088339142),(1269,1139544311555612853),(1271,1058466873409495179),(1272,1139516821147566234),(1273,1135043461982617789),(1279,1094477526137757862),(1283,1139544862318362829),(1284,8929061901822569136274),(1286,136903292166328),(1289,1441220604597854264),(1290,1441220604597854256),(1291,103916131229862),(1295,842273746773524627),(1297,1121529912375042229),(1299,1121523865061089449),(1301,37782326473739374294351901),(1303,4612208486566060326968),(1304,8966176069101918019757),(1305,1094498968963309715),(1307,8892393620597372199057),(1309,130306826453197),(1312,37783101309046965024546833),(1313,1094478076094898330),(1315,981903479915749491),(1316,4611978784841981575194),(1318,1026942224498704541),(1321,1974318),(1322,133605831155925),(1323,100066094743606),(1324,282280555164973319511150526504),(1325,6899902026121131114550),(1326,1094478076094660755),(1327,601707171482019217629267410998),(1328,1121529913046163637),(1330,73450914538244491242438850),(1331,1288079523287638030),(1332,309519165923766777377276010522),(1338,4169256925423617753102),(1341,115462546571407),(1342,115462546571398),(1345,133605831172277),(1346,8966135553747634798738),(1348,73146875099734884410867846),(1351,1085473625619234989),(1356,16912449657),(1357,711647911263723535),(1358,1121521666105172172),(1359,927828394320977935),(1360,12886392896),(1361,13825917006),(1362,13577312602188029493265),(1363,16107618416),(1365,134156727894235),(1368,8855274911783164182555),(1369,12215107614),(1371,16912924796),(1373,7600923336362504347663),(1378,986391134678106271),(1380,133055739748507),(1381,810742502202261534),(1386,824246152782233734),(1387,13087727775),(1388,833262149740863630),(1390,115460466196614),(1394,9187573047675716051094),(1397,8634062630277010899082),(1398,96217939001479),(1400,9187505475537685807239),(1401,8966104024703361974466),(1403,986391685037899935),(1404,109412078534791),(1405,1974499),(1406,1139547611231781052),(1407,13319008618069786681350),(1408,9335151511563211866284),(1409,1139513522210095274),(1413,7969939295830436675730),(1416,13577348635934797389872),(1420,10604142622),(1423,8892357585203820658882),(1427,990912328639144093),(1428,73148055839995284340457672),(1431,134704335896755),(1439,2031809),(1445,14631223386),(1446,7600878300365559554063),(1447,626468994619191868047584755868),(1448,9298276039463032750258),(1452,7416487436222070923322),(1462,1080981022718935184),(1464,13355924648408021327914),(1465,6715326496793754263686),(1467,37783211917454912755327005),(1471,76171477315281164759933111),(1474,76171514204273408931684519),(1476,1026942225639555229),(1479,124806650757288),(1480,8412557571359201657000),(1481,37783101309046415268732945),(1489,1121502422705234089),(1491,114852565058373786924490781),(1493,133605361385607),(1495,1058466323049701515),(1497,1094477526137757831),(1498,136903225057464),(1508,1121521114201645228),(1509,1139513522210095258),(1510,133605361016971),(1513,279805582076014257052965920785),(1520,819735405792378983),(1521,80273610948723),(1526,12483190842),(1527,10551947481162623344671),(1528,12322888955985366671374),(1529,15704416362),(1531,80273610948663),(1533,1491059),(1534,8633913996085943459883),(1542,32342123247851515010080785),(1543,1094500068474699926),(1546,1441214007528095791),(1547,1292568831210217497),(1548,1621361843598065703),(1550,2914801762269296582678),(1551,1288072927291629590),(1552,2398328957001978265617),(1555,138555110088899),(1560,176482018385934),(1562,8412706208291061620930),(1563,76473745663669672883962008),(1564,11584825526706189361181),(1565,1139547611231649980),(1572,139104060121269),(1575,11142306355109513519118),(1576,76169411027718040785748122),(1578,2031858),(1579,1771099121151404851217),(1585,1002758937318736161087940681743),(1590,7158165463545855164550),(1592,7600923328665922953231),(1595,12214992912),(1597,37782879876059934434238478),(1601,16644177936),(1602,12483739706),(1604,981871590655615111),(1605,96723363809133160428929071),(1606,133603750527158),(1611,32342123274879160088256529),(1612,9150639005139001606187),(1624,91277847339953085844078623),(1625,1288061931101593614),(1634,8855491099955487432747),(1636,7600896314764337471503),(1640,136355549462640),(1641,12215058456),(1642,16644685902),(1643,16242032718),(1644,1139547609419407541),(1646,1288055334031769617),(1647,16644784218),(1651,32342160285471891861487630),(1656,945869183794995350),(1658,12765561280206010277919),(1661,9298140900131283918875),(1662,828762948696866863),(1663,124806851911818),(1665,9298212957725321977899),(1667,16107069552),(1671,9335174031210079256727),(1672,9335174031211018780839),(1677,111527207249060129654824974),(1687,16913465468),(1688,1094495116645810315),(1689,932332544376094859),(1691,15704965226),(1694,104881067035475740862144538),(1695,981870487519322139),(1696,7158178974346951868550),(1699,1080943082251624495),(1702,873796744672108682)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2576109 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x9a1c0c3fd004d 0x14e401343898806 0x9a61348026872f 0x9a136c26d004d) (w 0x14ac48e43a391de 0xeae4a08026874b 0x9a1d6c92d004d 0x265401343c79352)) (q (w 0xf3e48f80268797 0x9a19bc337004d 0x14ac4f443df935e 0x2ae055802687d7) (w 0x9a1f8c67d004d 0x1fdc01343f992b6 0xffe23c802687fb 0x9a201c52b120d))) (q (q (w 0x95401344079446 0x103e52a802684ab 0x25a20ec6d9004d 0x43c01340978a56) (w 0x108e5428026821f 0x9a218c52b1511 0x14ac50444339506 0x4060808026888b)) (q (w 0x9a224c52b0ab1 0x14ac138445194c2 0x116652f802684e3 0x9a23cc52b09c9) (w 0x14ac564447b95ca 0x120e295872688ff 0x9a247ca5d004d 0x22540134493907e)))) (q (q (q (w 0x12765bf80268937 0x9a252cb51004d 0x2aac01344b39756 0x130e5d980268973) (w 0x9a268c959004d 0x27fc013424b8496 0x137e57e802689a7 0x9a270c557004d)) (q (w 0x14ac39144e5984e 0x13ce29589da89e3 0x9a27fcbcd004d 0x12ac01345279462) (w 0x14ce60780268957 0x9a24fc52b093d 0x30ec0134535931a 0x14fe2ee80268a73))) (q (q (w 0x9a2a0c9eb004d 0x14ac5c2454392de 0x15262958c548a8f 0x9a2a6c52b19ad) (w 0x3444013454f94ca 0x154e69880268aa3 0x1cca2abc52b0ff5 0x258401345598a56)) (q (w 0xd861b080268ab7 0x9a135c26b004d 0x2bcc013455d9466 0x158e295861a8abf) (w 0x9a208c52b0821 0x220c01342fd85fa 0xf161e280268ad3 0x9a2aac555004d))))) (q (q (q (q (w 0x54013457b8e6a 0x16264128026802b 0x9a227c44f004d 0x3234013458d986e) (w 0x15e629585788b1f 0x9a29dc53b004d 0x14ac59445919242 0xcb619680268b27)) (q (w 0x9a2cbc89f004d 0x17b401345999a1e 0x168652180268b37 0x9a132c265004d) (w 0x14ac20f401b8036 0x98e1318026883f 0x9a0fbc1f7004d 0x14ac2024305860a))) (q (q (w 0xc4e1898026880b 0x9a292c525004d 0x75c0134307860e 0x986295826083af) (w 0x9a018c031004d 0xec01345ad92ae 0xdf61be80268077 0x9a16dc2db004d)) (q (w 0x2840134325864a 0x87e10f80268143 0x9a10cc219004d 0x12a401342c5858a) (w 0x6e60dc80268953 0x9a291c523004d 0x7e4013406180c2 0x5660ac802683f3)))) (q (q (q (w 0x9a002c005004d 0x14ac102430b8616 0x2260448026840b 0x9a2d8c94f004d) (w 0x12c01345bb9252 0x30629580c08097 0x9a142c285004d 0x1dc013405980b2)) (q (w 0x296052802680ef 0x9a141c283004d 0x20b43b54027859e 0x14ae21c8800859f) (w 0x1c0d280330706 0x14ac2c688008b7b 0x245b6833b002a 0x2bb408f85150a1e))) (q (q (w 0x20022c6c15f02ba 0x1636072858d128e 0xb94174887b0181 0x16341e787110086) (w 0x144c28780e515da 0x15fc16b40c18b7a 0x13c456c82d301ee 0xf3c388828105d2)) (q (w 0x16f42878aed054e 0x22c072815d02c2 0x3065fd808b8182 0x34dc551838f0ba9) (w 0xfcc21583651696 0x20044a38439113a 0x3ec04580c1002a 0x47c289851501ca)))))) (q (q (q (q (q (w 0xfcc29b408b95da 0x123c0a582ee8183 0x2b545fb8a5a81ef 0x14de08d808b022e) (w 0x30a2c6c24515d5 0x3d420d81410516 0x123c1c484290176 0x184405dc0df04da)) (q (w 0x14dc045856f0ada 0x3d656a86fc8187 0x50629b8bfb0175 0x99c50f821b05e5) (w 0x3d406f81570282 0x30e29b808b0186 0x5140d4859500b1 0x584045824511b2))) (q (q (w 0xbcc2508271010a 0x14dc06181dd05de 0x5840ad81a880b3 0x77417782f3010a) (w 0x22c29b80c30942 0x2b642cc88008117 0x145423486570022 0x21402c822904e2)) (q (w 0x22c18a84a11116 0x14dc06181dd05de 0x216085888880b3 0x2bb4446888902f1) (w 0x30e0b581aa8117 0x2fea06fc18f06ad 0x58439f41418002 0x111c01341578612)))) (q (q (q (w 0x172444c80748437 0x285417d864c80eb 0x15141ae875709d6 0x1d1c4ec880a8453) (w 0x30d4526847306ce 0x181c21c83610b92 0x1d0c3a5823b142a 0x19d45fd815b0db6)) (q (w 0x25ea133c75102ca 0x99c3ab848707b6 0x1d0c3a581670e7e 0x121c4bd42678e7a) (w 0x11cc1c5845e84e3 0x42444c87470786 0x2854345860701f6 0xf5c0ad86db05f6))) (q (q (w 0xee447f428b8476 0x121c04483cb04e2 0x1d0c3a5828b0eae 0x295c0b2867517f6) (w 0x56c36d81650322 0x1cf43a882670e8a 0x99e23980148323 0x1d0c3a58439050a)) (q (w 0x14340c88bfb04e3 0x20020c8c8010322 0x9c62868bfb04e2 0x1d2c21c83611869) (w 0x2fec40082710e86 0x276432285808517 0x12440a2813d06ce 0x1d0c3a5828b149a))))) (q (q (q (q (w 0x59433a815b0db6 0x145438f81670e7e 0x243c40e413d8322 0x1d4303864b0666) (w 0x56c36d88010872 0xf5c0b3873f0476 0x9c43a8813d0e8a 0x1d3209ec1650cea)) (q (w 0x28da0a2c7550ace 0x3e20c8c4c507de 0x14ca07ccc15045e 0x108c09b857b0162) (w 0x9c647f88008163 0x91449e874b0e86 0x55c517873e8517 0xaac0798b0b02c2))) (q (q (w 0x1af43ab83c7063a 0x1194145813d08e2 0x12ac1d6845d127a 0x12e42a282450e86) (w 0x1944058813704da 0x88c49e41578e96 0x23e41e3846f1476 0x103c09b82450872)) (q (w 0x1bf45d781568447 0x14cc49e88ff0966 0x4dc13682450e86 0x12ca0abc74b0162) (w 0x1d0c09184590446 0x512136c74b0162 0x9c20a2c26d02ae 0x1d2c3a18651072a)))) (q (q (q (w 0x55e2598589028a 0x10641b1839106d9 0x10b42dd82cd06f2 0x55c37e80af016a) (w 0x1d0c2c4845d00a2 0x23ca0abc2450e96 0x9b60ab87430e96 0x1d2c3a1841d1215)) (q (w 0x19d2138c26d02ae 0x173c30e8169012a 0x1b6c5858b4d12aa 0xb1408e873d0d7a) (w 0x28405786fd175e 0x1d4438f865109c6 0x9c43a28afb0cae 0xff42dd8365018a))) (q (q (w 0x5140ab826d0966 0x5a433a4145848a 0x9cc47a878682af 0x204432f89de84db) (w 0xa2e4cc82ba84e3 0x2c9a15dc43b13cd 0x3a410242c588e6 0x21a4239886a840b)) (q (w 0x25ec286803a862b 0xa2c1a686651036 0x7421abc6eb0ad6 0x15fa1bcc2ab0886) (w 0x159430786f30976 0xf4c1f2824306f2 0x104c31286ef092e 0x1b7c1ab8369082a))))))) (q (q (q (q (q (q (w 0x90e21080db0002 0xda420a84810a91 0x14341e883dd07c2 0x1c721abc28b069a) (w 0x14341be82150aea 0x181c00d86350dfe 0x5442e4856b0ace 0x1c0402e818b0c22)) (q (w 0x19403c8083030e 0xd3406283bf06ae 0x10840d680010166 0x13ac0e9405d8516) (w 0x169425a85db0a3a 0x5c450a87630ece 0x62e28882568107 0x20bc41b85111045))) (q (q (w 0x7b4041818b0a7e 0xaac13e8039035e 0x3054049884f07da 0x22ec10488e51052) (w 0x172430385cf087e 0x1992049c06502a2 0x30343bf418b8516 0x74e3bc87590cf2)) (q (w 0x3143fc85110126 0x6c01081ad0002 0x1fba049c50d077e 0x1ff417d82ab0a7e) (w 0x1e043b58853115e 0x24403280c50126 0x6c28680010042 0x14542108245077e)))) (q (q (q (w 0x2fca049c24300ba 0x15ac3b38511039a 0x1df445781ff06af 0xfb40cd856b0a92) (w 0x2440498001109e 0x31428685150042 0x194121805d0002 0x31b41558c208127)) (q (w 0x6600087010032 0x95a0ffc00102dd 0x33140418b2f0b3a 0x404881ff0222) (w 0x104c33240838072 0x26c02b80550106 0x22ec2dc86070546 0x7b40e3819b035e))) (q (q (w 0x173c2e482f504fa 0x19c0a3858118ae 0x404883d319ba 0xaac1a681ad0032) (w 0x36459740558516 0x2ed42c289a30546 0x19ac15c868d0b06 0xe1202ac2ab00aa)) (q (w 0x181c00d82450b92 0x308419986850ad6 0x2cc06283bf00aa 0x24406d84210486) (w 0xa343ac40558002 0x1df43bf801d039a 0x8402a87810cf2 0x14341e885150a22))))) (q (q (q (q (w 0x3141df805d0126 0x74a00ec2430002 0x156000877d051a 0x160c41781cd1045) (w 0x66c15182ef165e 0x160462b82ab05ea 0x1e6202bcc21028e 0x19dc1c2805d8212)) (q (w 0x15c342828d0d02 0xe74029805100aa 0x143401080910032 0xd341df85150a22) (w 0x661c5800107e6 0x6202ac05d1015 0x6b412180b3018a 0x1c2a00cc01d0842))) (q (q (w 0x9142e486ff1016 0x20a42b586070036 0x14542868021042a 0x3141df87010c22) (w 0x6b412180010166 0x1d9202bc2ab0842 0x85c30385c902ca 0x120202ec49b0a06)) (q (w 0x4402e8a4704c2 0x143415584090592 0x176145865105e6 0xdc6248a470925) (w 0x94404f81bf05ae 0x1d6201bc9030a0a 0xfcc02e877900aa 0x194401b82f30002)))) (q (q (q (w 0x428a850d0792 0xe4c03c838b035a 0x144023839f073a 0x108412180b3018a) (w 0x6414e829f01b6 0x15c029801d00ae 0x104c24b4037803a 0xe5c01e404787d6)) (q (w 0x1b1a01ec5830b0a 0x181c3fe882f119e 0x161c2e489c71096 0x11942468765013a) (w 0xd8c01e849702ca 0xd34023801b06d2 0xefc010800107e6 0x145428683c90516))) (q (q (w 0x90c0628393073a 0xdc00c801d0842 0x10840d6803718da 0x6621280b3069a) (w 0x7613682730eb1 0x2fea01bc0191001 0x2d2a01ec2450032 0x1146424047938e)) (q (w 0x199422a83d080a3 0x14e145834d07ee 0x15e1e88663074d 0x1763328bfb06d1) (w 0xa2c1a6805300ae 0xa44b580ea80af 0x64059851500ae 0xa628884250842)))))) (q (q (q (q (q (w 0x63404e83270e35 0xe5c03e84cb008e 0xcec2aa821b0a7e 0x104c2e88585007a) (w 0x14340b180f308ca 0xfcc06284970a22 0xa400380eb02d6 0xdc21080b30032)) (q (w 0xda4079841e807b 0xdc01e866507ee 0xa400380eb069a 0x145414580b30032) (w 0xa2c1a6805c8033 0x86448885988053 0xecc24688010936 0xf4402986510676))) (q (q (w 0x5840ad81550826 0x3542108425092e 0x144401480190166 0x5200cc01901ce) (w 0x131c42840298676 0xf61458362806f 0x10d2023c28b10c5 0xa2c32740538516)) (q (w 0x17614588f880af 0x25da03cc28b1235 0xa2c47f407d8516 0x4614580108107) (w 0x1c82005c28b0015 0xa2c1ff40938516 0x27e14587fe8137 0x209a040c28b0101)))) (q (q (q (w 0xa2c1f440b38516 0x4461458b1e81ab 0x2bc20a3c28b1539 0xa2c5c841558516) (w 0xbe145802e835b 0x25920d7c28b0a65 0xa2c2a741bf8516 0x7b6145856883a7)) (q (w 0xd2a0ffc28b0631 0xa2c48542158516 0x90e1458b888437 0x1cba128c28b1499) (w 0xa2c0cc42578516 0x98614583da8333 0xb6a0c0c28b0301 0xa2c10f426d8516))) (q (q (w 0x9ce145831c843f 0xc2a13ec28b1869 0xa2c03b428d8516 0xa16145828480ef) (w 0x292141c28b0505 0xa2c17e40a58516 0x2c614580b085b7 0x23ca111c28b0445)) (q (w 0xbc06c428b8516 0x5d20c9c1930582 0x1b820bac3450686 0xd0c0ba84530e6e) (w 0x15bc3c942fd868a 0xc660af867a8617 0x1b0a028c28f00a1 0xaf2081c10302b6))))) (q (q (q (q (w 0x1e9c23883cb09d2 0x1e5c1a3834312a6 0xcee14e8a0c863b 0x91409b8181128e) (w 0x190c30f83c107a6 0x1e8c28a8789063a 0xd0c1a086510ace 0xc2c3a0850f0f36)) (q (w 0x159c3d1431d8f26 0xc76289831c8697 0xc621b1c5670f25 0xc6630e83c107ae) (w 0x1e241b4c1bd0dc1 0x251c2af80c501ce 0x1e8c122836107be 0xd0c1a0851906c6))) (q (q (w 0x1c941858741067e 0x142c3cd431d863a 0xcec052431d863a 0x159c3d183df128e) (w 0xcfc12281370756 0x19443c9830b0e82 0x11d404940a5863a 0xc761c085ac8127)) (q (w 0x20a19dc3630f45 0xd741b1c089140e 0x143400a834b06f3 0xdf63c980a5067e) (w 0x1134318885b04e1 0xd0c21c828508ca 0x43b98345067e 0x2943c6830b0e82)))) (q (q (q (w 0x1d6c1a5837d0f4e 0x1e44bd42718f26 0x9941f88015094a 0x142c00d8651077e) (w 0xcfc1be827104d2 0x9c6052830b0e82 0xf4c3d384f70781 0xd0421c897b0112)) (q (w 0x9c43cd83470686 0x6c05283bf002a 0xcfe18587410f2e 0x39c0cd8c1d0dc1) (w 0x9a415282a3018a 0x144c392822f0036 0x1d040008773067e 0xd2e138879b0616))) (q (q (w 0xcc14f84390855 0xb2419f85131166 0xa7e18587410696 0xaa406280e706d1) (w 0xcfc2898725053e 0x9a41a183410036 0xa7e19d830b0e82 0x19404387a10dc1)) (q (w 0x2943c683450686 0x1963c4829f0eb6 0x1b82043c5110f11 0x114c0ba80fb107a) (w 0x136403286430c26 0x1e5c25481cd0bca 0xd141a38343010e 0x2943c6829f0eb6)))))))) (q (q (q (q (q (q (q (w 0x1e241858741040e 0x184c4e486c280cb 0x128417e808501f6 0x1d6c000877301ce) (w 0x1e24052878d053e 0x1e9a042c30b0e82 0xaf44a984e909be 0x1e6c1a383430f2e)) (q (w 0x183417a851304e2 0x18b430980c50c82 0x1b840ba810900aa 0x1dcc1a28343010a) (w 0x1e3414f875b0002 0x1d040328725014a 0x144c25440858616 0x21c04285e4810f))) (q (q (w 0x1d0410380650e4a 0x19619d87890616 0x1e8c042c01512f5 0xf041e987930ace) (w 0xd040ba862d0c3a 0x1d6c052878d0686 0x21e03283bf053e 0x1d6c05281030f19)) (q (w 0x40e04386e1053e 0x40c22983190c59 0xd0c1a080870dc2 0x194052878d068a) (w 0x1e4a032c2710f36 0xbe461c40878ad6 0x1960438064814b 0x21e0c982e7037d)))) (q (q (q (w 0x40e0368107029d 0x41e03280c70b51 0xde20bac0d512f5 0xb9c0054271802a) (w 0x4ee09d824a853f 0x53a03dc23f00f5 0xbc0bd423f902a 0x1172017c1e103b2)) (q (w 0xf9a15ec3f70692 0xd9c09342e7982e 0x53217ec389085a 0x268402e430b928a) (w 0x53218cc245064a 0x546032815118c6 0xa7a19dc1650d11 0x9ac0be429f8326))) (q (q (w 0x15ac2b78145026e 0x2c0d68b0284d7 0xcfe21c8cd08017 0xd0609081230c65) (w 0x241a1c20910dd 0x195c01080b5015e 0x2a9c3ed856b0aba 0xbf41cd80b2815f)) (q (w 0x2a9c68381ec816b 0x144425440af815e 0x126c27082d685fb 0xd1e21c87fc868b) (w 0x41a1a4c001154d 0x10a2081c14d0206 0x1942f940d181a2 0xda603285a28697))))) (q (q (q (q (w 0x8a1bcc0650c2d 0x194233402380ca 0xefc00d8aa680cb 0x4ee09d859086fb) (w 0xc144158327038e 0x15440c7818d018a 0x95429187ed0336 0xaac15c84c309a6)) (q (w 0x43c0804f0042 0xc140ef8c1e8727 0x7da0efc0c501d2 0x77e0ef832f1862) (w 0x16442d981a901ed 0x6f427f804d0042 0x10741b286330f6a 0xa2c10d84270966))) (q (q (w 0x118c22e81c10716 0x91416280af0f3a 0x3a419f404d8692 0x31402683410966) (w 0x1bbc0738aa6809b 0xc64328404d809a 0x1342dd82230516 0xc4553404d8f3a)) (q (w 0x21044bd87fc815f 0x10ac026801506da 0x10ac057837d068e 0xe4c0ef404d868e) (w 0x1ac4377824705ea 0x36c07383050042 0x1ed4553804f01d2 0xd243c0804d06fa)))) (q (q (q (w 0x13e0a4809c809b 0x98204ec00101a5 0xf8c14640af87c6 0x237400c846281a7) (w 0xe8a07bc39d023a 0x4c2af41a9873a 0x1da20e0c35b06b2 0x1d643b58771070e)) (q (w 0xed40e0821a83bf 0x6a4122800f0226 0x4c07b83bf0036 0x1f841178a4881ef) (w 0x15ac68383570ece 0x8428680f701f6 0x407b87bd0a2a 0x70600c84308353))) (q (q (w 0xe74007800708c6 0x14540d4822381ee 0x64476821a8353 0x48c1ce845f0c5e) (w 0x15220d4c0130352 0x640ff842b0106 0x48c31788650256 0x6a407b839d0026)) (q (w 0x109a0ffc2230257 0x15c1b386cf06fe 0x70422d405788fe 0x3c009800700ae) (w 0x4ac0d480f7073a 0x3e28a81ff0092 0x1cf43ab8a410ce9 0x1263a8874f0e7e)))))) (q (q (q (q (q (w 0x3c1ce830d08c5 0x3de028814480af 0x2c63288bfb0161 0x3c02b81230a22) (w 0x15e122845c801f 0x1482095c56b0029 0xa920d4cd1b0aee 0x70613484c3060a)) (q (w 0x7fe08d810b0039 0x184c22983f315b9 0x1eec0a981e30c1a 0x3ec00385130a2a) (w 0x46c08e87c90ee2 0x47600081ff0f0e 0x1d5c08d80450ee1 0x34c4bd411b823a))) (q (q (w 0x1f8409585670fea 0x22b208ec50d0f52 0x49a095c1b303d6 0xb4a06ec0dd05fa) (w 0x1dfa0a9c5970432 0x98c5f041b3920a 0x7ae308856b0c22 0x7fe2b3826f0f49)) (q (w 0x5ec1a683530a2a 0x3141f6421b8c22 0x2b5c443860505e2 0x163c0008701045e) (w 0xaac41442238c66 0x14442b5822284c3 0x86c01081e70a16 0x18440bd81c703d6)))) (q (q (q (w 0xd341a981fe82f7 0xc5447041e78c22 0x21ac23e865a83d7 0x1c4400b817a83ff) (w 0x3141de41c5838a 0x1de408487588437 0x98e57d84a48447 0xa0614482810599)) (q (w 0x351a144c8e11a99 0xc6c4d5419d833a 0x1014216428d86aa 0x19441e342c58856) (w 0xc56220808885e3 0x109a110c2210041 0x23b41b3831b8032 0x16142ef8444867f))) (q (q (w 0x5de06d81770596 0x2b121a0c3670079 0x13e41e542898512 0xd26062860c868f) (w 0x84a0eac1d50041 0x2e9a0b8c17302e2 0x2fbc3bb41738cc2 0x4c0f343538ef2)) (q (w 0xd5e1b2871286ab 0xa5617c82950d19 0x1eec1bec2fb08c1 0x32c43f3437f8cfe) (w 0x5fc09b43938f72 0x43c1cc839582fa 0x1392087c24508fa 0xe4c3b741ff83fe))))) (q (q (q (q (w 0xe6621d85ba8727 0x2b210ac2150b11 0xcac588852103e6 0x1ab425e82b3056e) (w 0xae435886a90d2a 0x7ce0b28684815b 0xade09c84ed0a35 0xcfa195c4e90ae5)) (q (w 0x337a121c2510486 0xe6e41782518212 0x1fd4368847d00ad 0x22d21cec0fd01f6) (w 0x159c12287e109ba 0xe6c417839d01f6 0x2dc21cdc5490292 0x208c64c8393096e))) (q (q (w 0x173c31f843f0a16 0x1f7c3dc8bef0b96 0x143c28680210f8e 0x8bc03981a88727) (w 0x5941c68c14873b 0x2f4c2e4868d0c0e 0x1fb43ef822f17de 0x144c002439f8f72)) (q (w 0xe7e0a4839f0042 0xe9e1c987c70a22 0x326464b82951091 0x8411783a70fce) (w 0x1fb43e3839f0a2a 0xe6c2a488010726 0x18c3df4295905e 0x142c2b38cd51046)))) (q (q (q (w 0xe4e2878021051e 0xe7e35681690d09 0x1524400850d0725 0xe340b180ac8727) (w 0x230c3fe8c151052 0x173c2e488bb0c0e 0x1cc46140ad899e 0x2b6056814f19aa)) (q (w 0x10bc05182b901e1 0x109c1a8839f018a 0xdc41ea85bf085a 0x17341f9840b06ca) (w 0x339c3d087130e1e 0xe3c4be87cb029e 0x2940b286c88147 0x6d41f981ef04b2))) (q (q (w 0x3c62e5885f1136 0x16c0da813507e9 0x16d40e585c50c26 0xda40fa860d0752) (w 0x1b241c6805d0c4e 0x125c15c8103018e 0x3141cf816501aa 0x1b403880f1029a)) (q (w 0xe3c4be86850146 0x208c38687950f7e 0x542b387fd19aa 0xe4c05686510156) (w 0x15241cd882f052a 0x5941c6406d9002 0x325c0e686851092 0x8411785111046))))))) (q (q (q (q (q (q (w 0x159c3fe87bf0a2a 0xe6c41782950726 0x1b614a8a9900da 0x194441182e1026d) (w 0x53c2e5885f0a16 0x143c0108cd500e6 0x9040be813680e3 0x28e2ae800f048a)) (q (w 0xc62038c50d00e1 0x1cc42240ab88e2 0x140108c99045e 0xd5c21640ad8292) (w 0x43c2c480e90716 0x217c05286c908fa 0x964122814f0b96 0x1b22078c651026e))) (q (q (w 0x964052810383e6 0x492052c651026e 0x3140d78a7d02ca 0x29430085af029a) (w 0x159c07880690d0a 0x7fc66a80ab015a 0x91403887fd0292 0x5fc67f80b480e3)) (q (w 0x3c12080a30ca2 0x5240ff824500e2 0xe6c2a4882f1a5e 0xa036c80100da) (w 0x305413a82350472 0x217c30382a1142a 0x202c18585cb0b92 0xe08482fb0402)))) (q (q (q (w 0xc06280b910e1 0x133c147850b0fda 0x42403682fb0faa 0xe2a4876f0f8e) (w 0x284c50a80a70255 0x217c30382a105be 0x42417d85cb0b92 0xc28887b880e3)) (q (w 0x42441d40039002 0x136c0a740a5905e 0x142c46180730ffa 0xc052882f05f6) (w 0x144466a400380da 0x14343dc40038006 0x8bc03887fd17de 0x235c0108a490616))) (q (q (w 0x5243ea87c7000a 0x1641182fb051e 0x13ac34589190205 0x18c010850f0ffa) (w 0x1efc17d828f071e 0x8bc27740638ace 0x14343fe84eb066a 0x208c002806319aa)) (q (w 0x1b4417825105f6 0xe40085490006 0x18d423b83a105e1 0x90c13340058da2) (w 0x3a40028567116a 0x7b40d783a300ae 0x3f407d81ff048a 0x52400185490b0e))))) (q (q (q (q (w 0xc62002c06d105e 0xb3432885450e76 0x198416e8259026e 0x33c202bc24510be) (w 0x8543dc4063877e 0x3142dd828b00c6 0x172c509814d0556 0x5240ff80570c12)) (q (w 0x17a031c24505f6 0x53415c80c50732 0x15c30485cb1426 0x18c17d814903fe) (w 0x1b42a4882f000a 0xf2001c8010006 0x74a002c05311d6 0x1b0202fc245126e))) (q (q (w 0x3ec07e845d08e6 0xe001883280c7 0x8e43981710045 0x4ba036c0150629) (w 0x18845f840718582 0x2960398023112e 0x6a2053c0e1024d 0x1d7c0a48cc9045e)) (q (w 0x20c04440ab8ed6 0x108415340ad868e 0x87c19682c90342 0x8e452c40b58112) (w 0x72c42f88310542 0xc2c02a85cb0556 0xbec147880b0402 0x2e621e819480ab)))) (q (q (q (w 0x1db2074c2c90aad 0x26e122835d0136 0x20c0de836507f9 0x6bc49e838b018a) (w 0x15fa078c24508c6 0x14bc515410389ea 0x3aa087c9cf08d6 0x3ae21584270712)) (q (w 0x12092c0011909 0xf41b380530636 0x50400080f6800b 0x226c1248ab6807b) (w 0x14ac2e58077128e 0x7ac02f40539002 0x2fba093c0c50292 0x4289802100a6))) (q (q (w 0x4f43a386bd0e8a 0x3140a0812700a2 0x14e28881250002 0xbfc235853b0a85) (w 0x2adc35e831f0b96 0x9ec00a84971016 0x14ac5a58077027a 0xf40a08801008a)) (q (w 0x494000851100a6 0x14e0698084808b 0x2adc2358a6909dd 0x14ac5a580770d7a) (w 0x1445538c851a6e 0x1140008bfb1002 0x1de01e8167009e 0x1443a3808f0e89)))))) (q (q (q (q (q (w 0x1dc022800102da 0x2ada01ec03d02ce 0x20040f482d105fe 0x1cf435e867517fa) (w 0x114287802100a2 0x5b40b3803d0002 0x11620080d0807b 0x8cc118806b189d)) (q (w 0x2160d0802080ef 0x82047c1a50041 0x82428b40d183ba 0x49e10e8020824b) (w 0x82095c2091165 0x82412a412f8cae 0x50656c8020826b 0x156a0b8cba30041))) (q (q (w 0x824113417d8412 0x656104856282ff 0x23220d0c4a10041 0x71401041a58412) (w 0xfe104803e837b 0x148a0e2c5b30041 0x82413b41d38412 0x7a6576802083bb)) (q (w 0x820f6c2db0041 0x22c010414b8296 0x16602c80208117 0x8203dc07b0041) (w 0x3a4010411b8236 0x2d605a802081d3 0x6a2010c2050041 0x14b408741f580d6)))) (q (q (q (w 0xf4028825a821f 0x26c00a403d8002 0x11c24b40ad815a 0x24e1ad8092808f) (w 0x20c0498341084d 0xd641c880b28127 0x110402240938126 0x1a3c0f18972808b)) (q (w 0x1bd467d86f50f76 0x78e04d82708167 0x7fe01e80031035 0x251a100c01902a5) (w 0x11a102c0e10802 0xa3421c8097015e 0xf441940478ae2 0x2be01e81b2812f))) (q (q (w 0x3ec085838d1091 0xbf407380f51a66 0x1ff4417822f039a 0x208c2a481ff00a2) (w 0x13bc2888801012e 0x28c0ad812c812f 0x2400680e3011a 0x7fc2a48097000e)) (q (w 0x143440085110ca2 0x21242888bfc8013 0x4f435e82f901fa 0x1cf439f8751045e) (w 0xf427780510db6 0xf43de408d8a1a 0x24c2008610812f 0x144400782070ad6))))) (q (q (q (q (w 0x18f2049c08d0012 0x8bc10684b5096e 0x11c0fd80928147 0x8145f140938012) (w 0x240468207001e 0x15ac50a87e081c7 0xe1207ac5c90c0e 0x10541f28947018a)) (q (w 0x15e4224848112f6 0x2427784390ab2 0x38c04b822f01ea 0x341c04984ef17da) (w 0x64476807c8127 0x25e1ae8651065a 0x15740f5826b0c21 0x240468207001e))) (q (q (w 0x23628886510126 0x1194121801d0a79 0x13ac21c836104fa 0x1dfc05787870446) (w 0xf43ac87750f02 0x1444049809709de 0x340a057c08d0012 0x30544248609136e)) (q (w 0x151400e804f03be 0x9f424084650486 0x10e41b0828d067e 0x8bc0048571007a) (w 0x1444049809709de 0x13e057808d0012 0x1b3432f85451099 0x5942fe848108ca)))) (q (q (q (w 0x1a2416f833f04fa 0x325c17d843906c2 0x1f8c08687c30fde 0x13c3ce876b198a) (w 0x25c277808d015e 0x13e00485110126 0x18e460c408d9632 0xdd400f84b5033e)) (q (w 0x1c5c46583af0362 0x1bd43d682fb01f2 0x8bc0e6808d012e 0x1b7436f86ef0dda) (w 0x15c4028803d009e 0x143427785110012 0x39c0ca8428803f 0x13bc5fd82070872))) (q (q (w 0x1f2027c01f0012 0x8bc114852b067e 0x1cfc39e87510e9e 0x13c2778051007a) (w 0x1f2046c5110012 0xcfc4a38343072e 0x234103843901ce 0x7c00484ef009e)) (q (w 0x1bc3bc40098a1a 0xf400487770446 0xd7c08c808a803f 0x39c222841101ce) (w 0x7e2027c0090042 0x543a180ad0ca2 0x1be0048051028a 0x240c16b81e50281))))))))) (q (q (q (q (q (q (q (q (w 0x33c4097847a8117 0xd7c027408d848a 0x105c1d240938012 0x10ac1fb836d06ee) (w 0x2be21c894705a6 0xde402d80bf0265 0x132c29882b706de 0x161416e85b70976)) (q (w 0x18fc45d81850b56 0xac415a85c310be 0x172c2e781cb0556 0x1b24098830b13aa) (w 0x2640b288b51152 0xf43be86eb0872 0x16e3e5870d0ece 0xaac45d86190b09))) (q (q (w 0x1a143e080ef0b9e 0x18443ec803900b6 0x15ac375877d0f62 0xb405780c51186) (w 0x3a401e81f102ee 0x15245fd80210872 0x22a469e40998012 0x25ec232848719ea)) (q (w 0xfec2c98377074a 0xb4c208842b07e6 0x1df421c8009128e 0x20643df8767007a) (w 0x1b2434581f2815f 0x1a1205fc10f05f6 0x1f641c7805b12fa 0x184401680391186)))) (q (q (q (w 0x2bc06280e101b6 0x1bac3d887bf1032 0xf401080990ad6 0x15240048bfb01d2) (w 0x24c5fd40219a0e 0x187c4da40398042 0x1a1405b860d07ae 0x57c4a38d3f1152)) (q (w 0x10e402780e702b6 0x1d343be87670f62 0x14401e80390ad6 0x341c01085490012) (w 0x13d414e82728043 0x23412283df026e 0x7fc01cc12f0872 0x2401080f703d6))) (q (q (w 0xd8400a8174809f 0x1a2c046c67500b7 0xc13d86bd05f2 0x1b6c3a8813d0e8a) (w 0xf439f873d0e86 0x13c010800900a2 0x1dfc034801e8007 0xf436f87770cf2)) (q (w 0x1a4161401f8012 0x1d8433b87690476 0x1a600486dd0ebe 0x24e33f8a410f65) (w 0xe3c309834900a9 0x1a0c3438109036a 0x15617d866f0d02 0x285437680750c0d))))) (q (q (q (q (w 0x24c02a823b1482 0xc7c1f9801f00d2 0x2d44bd889d0166 0x10e400a827f00b6) (w 0x230c32885350012 0x7fc001804f0042 0x16c38a87b68007 0x1f0c3da879d0872)) (q (w 0xc37787e3021a 0x8400481ff1186 0xa040454003809e 0x33c453d805f0aa6) (w 0x9140738ad70576 0x24028803d028a 0xe200fc0030042 0x341aa40398012))) (q (q (w 0x4bc2ae80090072 0x8400f88c30162 0x27409681e8803f 0x2141a2403995ae) (w 0x94c59782a9054a 0x1fa027c03d0a82 0x13c08d40559726 0x68453e815d00aa)) (q (w 0x19444118039000e 0x3740af815b1186 0x1ff4417801501ce 0xf44008cd51066) (w 0x7c00180210012 0x16c44e80488073 0x1d0c461801500de 0x840048051007a)))) (q (q (q (w 0x2b52024c039003e 0x7c0ad812d03d2 0xdb2027c0490006 0x25ec21580559082) (w 0x1a621c801501ce 0x1240018009000e 0xe010801f0072 0x2400180a7009d)) (q (w 0x79a001c0210092 0x1e0068013002e 0x1443a6856b0289 0x200403b808c801b) (w 0x181c40b856b001a 0x1d3435e82f9182a 0x1d0c3a8813d0e8a 0x14401e873f0e7a))) (q (q (w 0x1612009c0030012 0x1d425d860704c2 0x35432986850a42 0x8bc1e983f70046) (w 0x10e44bd831f00e6 0x1bac3be87cb006a 0x15242b58d070a9a 0x5e0018009007a)) (q (w 0x11942e5801d136d 0x15144bd814f0226 0xc7c0318787019a 0x26c2dd80f10206) (w 0x1ddc55d8439048a 0x2401e87590dbe 0xf5c055401f83fe 0x1b743af87670cee)))))) (q (q (q (q (q (w 0x8600180090ed6 0x914011c31f12f5 0x7fc23980398872 0x3c2024c009002e) (w 0x60421c83fd16b2 0x1d9c010839d07a6 0x7fc3b586dd0ebe 0xc0098017003e)) (q (w 0x200c283404f8012 0x16ec00e80c5182a 0x2401e84390136 0x172c02b87ee80c7) (w 0x1b345588cb30136 0x2401e8247059e 0x1240ff80170006 0x7c0ff8063009e))) (q (q (w 0x1240018013002e 0x12401d80388093 0x5e004801703fe 0xf43ac83530dbd) (w 0x1dc33c40498012 0x15ac2e7843f00b6 0x1e043bb877d0092 0x5c0018009007a)) (q (w 0xdec2c9404983fe 0x1aec2c283eb09ea 0x1cc11f87e10556 0x20641178439017e) (w 0x341c2a687670f7e 0x13e00180090ad6 0x5c004805b0041 0x16a010c04903fe)))) (q (q (q (w 0x7fc024804f0012 0x50c1bf4057802e 0xdf43f040638012 0x18c0d488190d0a) (w 0x10e400a889d0112 0x7fc024804f0042 0x2a7c01e8091002e 0x18e004800300ae)) (q (w 0x1f6c3f782fb0149 0x18c04487cf0f6a 0x2421c8015113a 0x7fc024804f0042) (w 0xc02b8091002e 0x2a7c0d44021807a 0x8bc00a805b113a 0x1bac37286ef0ad6))) (q (q (w 0x5c0ff80490042 0x2400380030012 0x492010c15f002f 0x1112024c0e700be) (w 0xfc16284110066 0x5a019c00901ce 0x1dc346404f82b6 0x240444b40578ace)) (q (w 0x1a1469f806b05ba 0x181c40b85fd00ae 0x57c027838d182a 0x20bc0738049045e) (w 0x152466a88330ffa 0x5c0018009007a 0x31c424240498026 0x1ddc3be80578cf2))))) (q (q (q (q (w 0xf404880090f02 0x2be40ad897880c7 0x39c2dd842b00d2 0x1a6004856b0872) (w 0x9460c81b115fd 0x22ec04a8aa506e6 0x225c303860b1132 0x14402788a9182a)) (q (w 0x18c01e80910ae2 0x1ec4010868500d6 0x4c00b804900d2 0x1a43ed80030012) (w 0x1c00b80130092 0x4e52980038012 0x110401b81dd054d 0x11840ab40178596))) (q (q (w 0x9626284788043 0x25ec0c08267090e 0xde21c80030012 0x4440c084710049) (w 0xc00483f700f2 0xd401140258872 0x1df421c8009004a 0x142c3ec4023807a)) (q (w 0x8c3df88190f6e 0x242a6856b00e6 0x141a012c4390006 0x31400f82ab13a6) (w 0x742dd81450b0a 0xa1401b80150506 0x10e401281e301a6 0xc0ff8051007a)))) (q (q (q (w 0x5a00ec0090026 0xcaa00bc693095e 0x15fc0c882ab0a8a 0x2b2c17d816f0b0a) (w 0x1bd40c080370506 0x78c0698285080e 0x3b421c886d1632 0xc0048013002e)) (q (w 0x1b6c01e86df0dba 0x5e0ff8051003a 0x5c2b580230065 0x765fd80130a92) (w 0x8f427e8903169d 0x10cc145805d19e2 0x5742dd82450972 0x1944004803d02b6))) (q (q (w 0x39c001801d0a16 0x634266401f802e 0x13f42cf832311f6 0x8e001803d0a82) (w 0x47403f83290025 0x17421b838d0046 0x54142815b092a 0x20cc417815f003e)) (q (w 0x142c328882319aa 0xc004803d1002 0x125a00fc01d002e 0x2429580d3002a) (w 0x34001801f003a 0x91423d8cf0801b 0xc0048afb01ce 0x5c006801d003e))))))) (q (q (q (q (q (q (w 0x7400481e28047 0x1d9a012c003003e 0x3400f801700d2 0x1f6419086c88067) (w 0xcc03487b10f7e 0x342858009023a 0x8c012801d0026 0xc00f801702b6)) (q (w 0xb64001c009000e 0xc3c0b884ac800f 0xa004c003032e 0x764001400d84be) (w 0x5e0f080028027 0xa00ec3170005 0x484001401f8246 0x9608a80028047))) (q (q (w 0xa019c11f0005 0xb94001403585d2 0xf608b8002806f 0xa024c2eb0005) (w 0xbb4001404f85de 0x18e179800280a3 0xa003c00704b9 0x754001406984d2)) (q (w 0x1d6068800280df 0xa03fc30f0005 0xeac001408b85c6 0x24e1e78002811b) (w 0xa04ac9ef0005 0x152c0014099826a 0x27611b80028137 0xa052c1010005)))) (q (q (q (w 0x27c400140a788a2 0x2be57b80028157 0xa058c9230005 0x6b400140b3893a) (w 0x2de5d78002816b 0xa05fc4d10005 0x134c00140d18496 0x3565e5800281a7)) (q (w 0xa06ec5270005 0x5f400140e1951e 0x3a60bf800281c7 0xa076cc510005) (w 0x164400140ef834a 0x3d62b0800281e3 0xa07bc48b0005 0x99400140f98b42))) (q (q (w 0x406280800281fb 0xa00dc01b0005 0xc440014103838a 0x36606c80028213) (w 0xa020c0410005 0xc14001410b83ee 0x43e0eb8002821b 0xa018c0310005)) (q (w 0x6e400140438086 0x44e0e980028223 0xa030c0610005 0x16c4001411582b2) (w 0x4661e28002822f 0xa015c02b0005 0x7b4001411b889e 0x47e0a58002823b))))) (q (q (q (q (w 0xa05dc0bb0005 0x64c001405980b2 0x48e6a080028243 0xa043c0870005) (w 0x4ec001412d853e 0xbe01780028263 0xa005c00b0005 0x1340014133860e)) (q (w 0x4d60e08002809b 0x2c02001c2890005 0x4ee1ae849b0116 0x506164808501b1) (w 0x7f4047810f0441 0x1bc004408f8312 0x21c08f40098156 0x1bc09d408780de))) (q (q (w 0xe0422e40ab94a6 0x22c279410f88da 0x1d5c1848330823f 0x4ee39f813d0d7a) (w 0x22c0a1c9f3050d 0x1260a180488297 0x13ac1c784d70b15 0x2a8c69b8ab71696)) (q (w 0xa1c2a2830d154e 0x5c417a808b03de 0x4540e3806f037e 0x4bc4618a5309de) (w 0x914506826e8117 0x24d41cb8b0a8287 0x18c05880810a56 0x240b5808b013a)))) (q (q (q (w 0x20045fd8a53022a 0x31421c85ba8013 0x2c621c84b28117 0x5ac295830d1615) (w 0x2fec004812f0af6 0x2dcc02a80ea822b 0x544bd81671912 0x13bc0b581150a56)) (q (w 0x26400800917f6 0x1562018593063d 0xc7c02a841500f9 0xfaa02ac4390806) (w 0x25ec1ad847906f6 0x15621c80550302 0x4dc0a180f30179 0x3ce21c8245035e))) (q (q (w 0x20045fd812f09de 0x7bc058801c822b 0x4bc277803908ae 0x45400f880117f6) (w 0x22404e80288163 0x294c055832d066e 0x22609788c309de 0x1df204ec72d00f9)) (q (w 0x2a8c2b78c7710b2 0xbd409e81630356 0x2741cb805101da 0x13402d897b063e) (w 0x13bc5298009002a 0x2c4044812f014e 0x26559880117f6 0x16c1c7897d18ed)))))) (q (q (q (q (q (w 0x2a9c5518d371696 0x14ac0048ab301f6 0x294c27788c30162 0x2602c880117f6) (w 0x1a2028c0b500c5 0x6f2006c00d023e 0x3406a81bf010a 0x1d403788c30012)) (q (w 0x3e41f8814a801b 0x1944004854900d2 0x3c2006c00d1186 0x36004800d0a92) (w 0x1bc0438071037d 0xe92037c0090282 0x10c21c82bd05a6 0x5040318041016a))) (q (q (w 0x10c028404181e2 0x1c62a380d880a3 0x3c4020805100a9 0x24006814100de) (w 0x285c148400d89de 0x10600082a30552 0x6f2006ca530019 0xd403a8009024e)) (q (w 0x61c0204035801a 0x15ec08e84a702f2 0x152403480d10262 0x2401a800d0ca2) (w 0xfc402440419186 0x24020854900d2 0xd601a88c30ca2 0x37c3e2404180de)))) (q (q (q (w 0x1460a080498086 0x8e011801f0c21 0x129c01184ef00a9 0x3400480510ad6) (w 0x23c0684023806a 0x76c02d816e80a3 0x13bc19380510206 0x29c24d81310af6)) (q (w 0x1944000802301a2 0x2401a800d1186 0x1ec0b740238082 0x4012801f0246) (w 0xa6c165800d0082 0x50405a804300e2 0x8c004803500d2 0x2d4277804300aa))) (q (q (w 0xd40a0802300d2 0x2602c8a530012 0x361d08017093d 0x4f409d83b70d79) (w 0x13c10185088047 0x25400f8017001a 0x5e00087bc801b 0x289c06c84c91345)) (q (w 0x10e402480258592 0x1034278807c806b 0x345f184390242 0x24074803500aa) (w 0xcba006cbfb0a92 0x49201ac2b30602 0x25ea006c009001a 0x267c1e984bb08f2))))) (q (q (q (q (w 0x22020c439079a 0x33640084049824a 0x3a421c861110da 0x2fec021812d0ad6) (w 0x95a008c009001a 0x3400880b90872 0x46288800d8a92 0x10e006800f008d)) (q (w 0x13ac30588bb0081 0x4aa020c7db0fc2 0xaac06c8483031e 0x10c3ed80411052) (w 0x18440088bf3002e 0x81c2b5800901d2 0x34286800d17f6 0x460b281c2801b))) (q (q (w 0x2b4006c00d0a91 0x3aa020c801002f 0x86a021c4970b4e 0x744089813500e6) (w 0x3ec08540478556 0x2460f814f018a 0x20ca027c00d0036 0x1cc0274051802e)) (q (w 0x13e006801b0012 0x20a430385c91036 0x14411780470012 0x142c004801b009a) (w 0x5e00b8041001a 0x181c2e48c1f1545 0xab436d40419052 0x253435e40478d26)))) (q (q (q (w 0x2a9a028c757027a 0x10600480410a16 0xfcc35e88b70c0d 0x251c09e80511696) (w 0x10406281ab0116 0x5c0068801156e 0x2dda020cab31542 0x151427a86bd07e6)) (q (w 0x160c2c28b4b027a 0x334c2958143055a 0x341558017156e 0x11c5508041055e) (w 0x4c2020caa10082 0x66c1938213038e 0x34c09a818f031a 0x11e004800d0132))) (q (q (w 0x3408b80cd00bd 0x20cc03b867900b6 0x1e0402785cf087e 0x2400d86df0efa) (w 0x14600680410a16 0x20a445f833b1915 0x10fc30380470556 0x1cc02785cf0b92)) (q (w 0x156006801b0012 0xec337803900b5 0x181c40b881b00ee 0x1bac004801b1052) (w 0xee006850b0dde 0x74404c84390049 0x14402a803b0556 0x10428580170012)))))))) (q (q (q (q (q (q (w 0x3dc3394017801a 0x2002012c1af0b1a 0x24423804d03c6 0xd4112403b801a) (w 0x181c03287551162 0x339c2e483710872 0x299c38787130f6e 0x1d1c35e838f01fe)) (q (w 0x1d243a78145027a 0x34039803b0df6 0x5c5508aa30012 0x30840088c76806b) (w 0x6ac156856f05ce 0x31ec35e40118012 0x1d5c0a2813d0e8e 0x2403980110e9e))) (q (q (w 0xd45508aa3001a 0x465598017005a 0x844155819b01a5 0x34004822f1052) (w 0xa1409b8014806b 0x1a421c804915f6 0x20cc020c00d0077 0x662024c0170022)) (q (w 0x40404980e30346 0x25ec02e842104c6 0xfc40148079050a 0x2bec07e808d026e) (w 0x3403480090266 0x10fc30380348053 0x13c03985cf0b92 0xd6006801b0012)))) (q (q (q (w 0x12401a80411035 0x440068029009a 0x166c1b14011802e 0x44a00bc00d06ba) (w 0x46c0528bc9124e 0x3403480f50012 0x19441a284928093 0xac04982a50346)) (q (w 0x15a015c06901ce 0x1e043be815f0122 0x10400487770a16 0x57c0cd813e8083) (w 0x1ddc00480e70126 0x142c3c0877d097a 0xac0208785001a 0x440068aa10082))) (q (q (w 0x3940bd80028057 0x91405d81af016e 0x13fc2c640038066 0xa020c033015e) (w 0x83a001c011001a 0x139c0e3820d049e 0x147c07a84e90762 0x205c45d853b0672)) (q (w 0x181c305809d063e 0x1be4117897b113a 0x10e4026805b002a 0x24285802b005a) (w 0xb6001800d0022 0x5433a889d03e9 0x1d14006800900b6 0x1d44117874d0ea2))))) (q (q (q (q (w 0x242858003005a 0x494001c8010056 0x6ec294402d8012 0x104255848905aa) (w 0x3f401980390286 0xc087802d00f2 0xe00680110066 0xc00682790289)) (q (w 0xce00680528007 0xe4008003005a 0x2c40b81c70419 0x20a40cd81a30c0e) (w 0xfc02688870126 0x52400480e70932 0x3408d806901ea 0xc01580110092))) (q (q (w 0x19440db83448017 0x440738093054a 0x2c006800300d2 0x124c2be83828017) (w 0x5e43288031017e 0x3bc04982a5007a 0x1a4004811901ce 0x10e4641402d801a)) (q (w 0xc453a838300d6 0x221c0af819b0556 0x13401f8093054a 0x6c034800901ce) (w 0x3403480f5001a 0xac008800b005a 0xa4001400b8006 0x2e28880038016)))) (q (q (q (w 0xc1df801b1541 0x25c0014011801a 0x6c400800d0016 0x14340068003077e) (w 0x27c2c4402b8006 0xdac025839107a2 0x4dc585801d0106 0xefc00d82450222)) (q (w 0x1944007c00f001a 0x1a016c0030016 0x306425182990306 0x4142fb863b06ea) (w 0x5340a888f1133e 0x182c2e485f91176 0xab437c870d0c0e 0x8bc00680cb0ade))) (q (q (w 0xe1a003c4eb0012 0x6144a983030896 0x267c0e484b10982 0x22ec0a681510146) (w 0x182c2e488170cd2 0x8bc09d84eb0c0e 0xc63a486fb0012 0x2304311806707b1)) (q (w 0x12c425a81070272 0x23c44cf81cf097e 0x205c33488bb0146 0x8bc19986070c16) (w 0x12c44cf403989d6 0x205c31f864b09aa 0xac41a580a30bd6 0x3240638039056a)))))) (q (q (q (q (q (w 0x1bec3a4874d0062 0x334c5a584eb000e 0xefc00d8d37156e 0x2acc004800d0006) (w 0x6c008804d0016 0xac0068003077e 0xc286802d0ae2 0xc1df801b1002)) (q (w 0x143404b4007801a 0x11941c3402b801a 0xf4c0ad897b0386 0x1be430588bb079a) (w 0xac55b80090ade 0x14345538cd30022 0x6c0058d37000e 0x1e0068003077e))) (q (q (w 0x1af4304846502e5 0x4f40c5813b12f6 0x34dc1fc822f000e 0x440158ab7154e) (w 0x2400586510a1a 0x3400183bf0036 0xc1df801b1002 0x138c0884003801a)) (q (w 0xc945858b730142 0xc00085bb0966 0x2f2003c00d048a 0x674415400b8a76) (w 0x1b92008c0c307da 0x8cc33a402b8bde 0xac00887450e9a 0x5540e385850976)))) (q (q (q (w 0x2a7c644809b00c6 0x5402d81670086 0x421c80070016 0xc285804d0012) (w 0xc0008801001a 0xcf41268080800f 0x2c2c01b857d01c2 0x9412281370972)) (q (w 0xcc08880fd0002 0x240068003024a 0x440080070ca2 0x51c0a940078006) (w 0x137c19683bb0032 0x1944286807f0a72 0x2cfc00680030a22 0x1efa005c0070006))) (q (q (w 0x2c2c37586c90456 0x14ac2b78111001e 0x40b38ab719a6 0x3428886510016) (w 0x1d1a008c003000e 0x3c21c8b0b0492 0x1af436d800d0222 0x560018001027a)) (q (w 0x5b42e982f70ce9 0x5435e863101fe 0x1d5c0078747027a 0x144432880110db6) (w 0x1c00180010012 0xc00088010016 0x137a000c00302c2 0x864136810909f6))))) (q (q (w 0xe000800d004e 0x91402280b70729 0x1e00680010a4a 0x22ba005c8471545) (w 0xc9a007c84f0526 0xbc0c7818d0262 0x33c06b810d19fa 0x2443c82cb1336)) (w 0x4600680690002 0xe00680030251 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1589400),(1,9335174026811361738934),(2,954876934147817625),(3,136904970035394),(4,1589294),(5,62266394833938728486297631),(6,1589363),(7,19647073926784454857244686),(8,9298280538662466224311),(9,15772000427),(11,139104932995266),(13,12281856078),(14,873796743262683250),(15,14698111115),(16,450656418110825654879065989146),(17,623979814954197860835947438094),(20,132504977162423),(26,873798940607651871),(29,9187532504282879680626),(35,91283197413721545480003598),(38,16107061360),(39,157243183390751),(48,100616924930162),(52,12282388594),(54,9335174017464841478258),(70,124258908299378),(72,1080969473349263407),(73,100616455241842),(84,136905573720217),(89,9298276030114432475250),(96,856725237389661394958237040666),(104,103366375325810),(110,1058449278807416946),(121,616562451953529349322319282290),(133,100615649935474),(155,124259512238194),(158,12215099446),(211,747788326878469900157426458666),(256,76473745650156674643255410),(261,911198831170220991801190776880),(267,96722773211589328304087096),(331,2398324453953180459022),(393,128657558749298),(394,1139547609687597170),(398,1121520566727778418),(406,1139547610090717298),(430,139104933027954),(495,136903896178802),(543,3481903),(588,9150409317152643817502),(658,1121516714007257202),(740,3383583),(775,4169432579004432842800),(808,1917155),(1024,2031798),(1037,16644292638),(1049,16644571200),(1065,2398346971950243561486),(1101,3416411),(1117,3481969),(1229,136901479940249),(1357,711647911263723535),(1360,12886392896),(1369,12215107614),(1445,14631223386),(1479,124806650757288),(1595,12214992912)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2576109 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (w 0x24006800b0099 0x2e550850b0a22 0x1af407f83090041 0x2c3a38757027a) (w 0x111c00380031542 0xe40080010012 0x2aca003c1690001 0x214c10540038006)) (q (w 0x24c4cd82f5018a 0x8440e3819b01a2 0x173c45d843f034e 0x2a6c1df8001009e) (w 0x24048800d0036 0x341ae80a88017 0x126430740158002 0xf5c00a86f3097a))) (q (q (w 0x1b7c37586ef0cde 0x40b480910016 0xc00d850b00d2 0x20ca005c009001a) (w 0x4c06e8203042e 0xafc0598b8f00c2 0x181c02382ab058e 0x1cc2e785c9087e)) (q (w 0x3400d8001009e 0x4440d80110012 0x1b2001c0030016 0x3419684410402) (w 0xa5c007400b8002 0x340348312801f 0x400683148023 0x5600f80f28027)))) (q (q (q (w 0x5c00984710015 0x2e00186511002 0x4dc00280150039 0xc7400083df0a4a) (w 0x160018651001a 0x19c116800f0045 0x2a840028c771696 0x2004004800b000e)) (q (w 0xefc01d40059566 0x302003c00d0036 0x42c214803501f6 0x10ec06d8011009a) (w 0x402785cb1136 0x1400d83bf0006 0x6c1df8029001a 0x1c40d8005001a))) (q (w 0x2001c003000a 0x40b5800302ba 0x2001c34f0003 0x2343a14005869a) (w 0xc002856b0ade 0x87950002 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1.H3 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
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
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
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
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z887 := (m.upC 17 0 [16, 25] (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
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
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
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
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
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
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1990 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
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
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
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
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2602 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2603 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2614 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2915 := (m.upC 56 0 [57, 58, 40] (by decide))
  have Z2916 := (m.upC 56 0 [57, 58, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [58, 40, 24] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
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
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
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
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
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
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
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
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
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
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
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
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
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
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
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
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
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
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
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
  intro h59 h80 h95 h107 h112 h115 h125 h128
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u43 := (R u107 Z2170 107)
  have u48 := (R u112 Z2435 112)
  have u123 := (R u59 Z3018 59)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u59 Z3233 59) 63)
  have u61 := (R u63 (R u59 Z3237 59) 63)
  have u55 := (R u63 (R u59 Z3241 59) 63)
  have u47 := (R u63 (R u59 Z3242 59) 63)
  have u31 := (R u63 (R u59 Z3243 59) 63)
  have u2 := Z3893
  have u66 := Z3894
  have u111 := (R u127 (R u112 (R u107 Z2414 107) 112) 127)
  have u119 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u123 123) u125 125) 127) u128 128)
  have good : Claims4 f s2576109 := ⟨⟨⟨⟨⟨(R u1 Z9 1),(R u82 Z1119 82),(R u107 Z2103 107),Z3595⟩,⟨Z335,(R u82 Z1316 82),(R u112 Z2368 112),Z3908⟩,⟨Z625,Z1512,Z2799,Z3988⟩,⟨(R u18 Z887 18),(R u98 Z1837 98),(R (R Z3119 u123 123) u128 128),Z4075⟩⟩,⟨⟨(R u1 Z101 1),(R Z1176 u95 95),(R u107 Z2200 107),Z3688⟩,⟨(R u1 Z414 1),Z1381,(R u34 (R u18 Z2551 18) 34),Z3926⟩,⟨Z663,Z1546,(R (R Z2884 u55 55) u64 64),Z4018⟩,⟨Z948,Z1898,Z3317,Z4098⟩⟩,⟨⟨(R u65 Z221 65),Z1213,(R u107 Z2259 107),Z3806⟩,⟨(R Z510 u66 66),Z1424,Z2654,Z3946⟩,⟨(R u80 Z709 80),(R u34 (R u1 Z1663 1) 34),(R (R Z2961 u123 123) u125 125),Z4036⟩,⟨(R u82 Z1011 82),(R (R Z1979 u47 47) u55 55),Z3451,Z4128⟩⟩,⟨⟨(R Z295 u66 66),Z1264,(R Z2327 u125 125),Z3874⟩,⟨(R u107 Z554 107),(R (R Z1473 u31 31) u61 61),Z2733,Z3967⟩,⟨(R u112 (R u80 Z813 80) 112),(R u98 Z1742 98),Z3016,Z4055⟩,⟨Z1069,Z2044,Z3500,(R Z4157 u115 115)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1129,Z2117,Z3615⟩,⟨Z342,(R u82 Z1329 82),Z2374,Z3914⟩,⟨Z634,Z1516,Z2805,Z3994⟩,⟨(R u82 Z902 82),Z1850,(R (R Z3198 u61 61) u64 64),Z4079⟩⟩,⟨⟨(R u65 Z125 65),Z1187,(R (R (R u107 Z2219 107) u111 111) u123 123),Z3733⟩,⟨(R u1 Z423 1),(R (R Z1393 u95 95) u123 123),(R u98 (R u82 Z2577 82) 98),Z3932⟩,⟨Z667,Z1606,(R Z2911 u128 128),Z4022⟩,⟨(R Z967 u115 115),Z1905,Z3327,Z4102⟩⟩,⟨⟨(R u65 Z231 65),Z1224,Z2276,Z3823⟩,⟨Z517,Z1429,Z2693,(R Z3955 u115 115)⟩,⟨Z724,(R u98 (R u65 Z1689 65) 98),Z2977,Z4042⟩,⟨Z1027,(R u119 Z1987 119),Z3460,Z4132⟩⟩,⟨⟨Z309,Z1274,Z2338,Z3881⟩,⟨(R u107 Z558 107),Z1490,Z2753,Z3974⟩,⟨(R u112 (R u80 Z821 80) 112),(R u107 Z1781 107),(R u63 (R u59 Z3025 59) 63),Z4060⟩,⟨Z1076,(R u112 Z2052 112),Z3536,Z4161⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z1154 u31 31) u55 55),(R u98 Z2145 98),Z3620⟩,⟨Z346,(R u59 Z1345 59),(R u112 (R u80 Z2474 80) 112),Z3918⟩,⟨Z652,Z1533,(R u127 (R u119 Z2846 119) 127),Z4008⟩,⟨(R u82 Z909 82),Z1880,Z3220,Z4090⟩⟩,⟨⟨(R u65 Z129 65),Z1192,(R u112 (R u107 Z2250 107) 112),Z3741⟩,⟨(R u65 Z446 65),Z1406,(R u59 Z2596 59),Z3936⟩,⟨Z688,(R (R (R Z1630 u16 16) u31 31) u64 64),(R u59 Z2927 59),(R Z4028 u115 115)⟩,⟨(R u18 Z974 18),(R u98 Z1932 98),Z3339,(R Z4108 u115 115)⟩⟩,⟨⟨(R u65 Z238 65),Z1230,(R (R Z2300 u47 47) u61 61),Z3830⟩,⟨(R u107 Z542 107),Z1438,Z2710,Z3959⟩,⟨(R (R (R Z749 u16 16) u31 31) u47 47),(R u34 (R Z1729 u2 2) 34),Z2994,Z4046⟩,⟨Z1046,(R Z2006 u111 111),Z3465,Z4146⟩⟩,⟨⟨Z318,Z1285,(R u112 Z2358 112),Z3899⟩,⟨(R Z588 u16 16),(R Z1498 u125 125),Z2768,Z3978⟩,⟨(R u18 (R u1 Z833 1) 18),(R u34 Z1800 34),Z3071,Z4064⟩,⟨(R u18 Z1087 18),Z2060,Z3543,Z4165⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),(R u119 Z1165 119),(R u98 Z2157 98),Z3680⟩,⟨Z353,(R Z1362 u31 31),Z2488,Z3922⟩,⟨Z657,Z1539,Z2859,Z4013⟩,⟨(R u82 (R Z916 u66 66) 82),Z1888,(R (R Z3224 u125 125) u128 128),Z4094⟩⟩,⟨⟨Z194,Z1200,(R u112 (R u107 Z2255 107) 112),Z3793⟩,⟨(R u65 Z452 65),Z1413,(R u59 Z2614 59),Z3940⟩,⟨(R Z695 u16 16),(R u80 Z1646 80),Z2948,Z4032⟩,⟨(R u82 Z1000 82),(R u98 Z1943 98),Z3395,Z4112⟩⟩,⟨⟨Z262,Z1235,Z2311,Z3861⟩,⟨(R u107 Z547 107),Z1447,(R (R Z2726 u55 55) u61 61),Z3963⟩,⟨(R u80 Z806 80),(R u98 Z1735 98),Z3003,Z4050⟩,⟨Z1058,(R Z2033 u48 48),Z3491,(R Z4153 u115 115)⟩⟩,⟨⟨Z330,(R u18 Z1296 18),Z2363,Z3903⟩,⟨Z615,Z1503,Z2787,Z3982⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z1827 98),(R u59 Z3080 59),Z4069⟩,⟨(R u82 Z1108 82),(R u107 Z2093 107),Z3572,(R u82 Z1108 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u82 Z1120 82),(R u107 Z2106 107),Z3596⟩,⟨Z336,(R u82 Z1319 82),(R u112 Z2369 112),Z3910⟩,⟨Z628,Z1513,Z2800,Z3991⟩,⟨(R u18 Z891 18),(R u98 Z1839 98),(R (R Z3120 u123 123) u128 128),Z4076⟩⟩,⟨⟨(R u1 Z102 1),Z1182,(R u107 Z2205 107),Z3696⟩,⟨(R u1 Z415 1),(R (R Z1389 u95 95) u123 123),(R u34 (R u18 Z2557 18) 34),Z3927⟩,⟨Z664,Z1547,(R u119 Z2891 119),Z4019⟩,⟨Z951,Z1900,Z3321,Z4099⟩⟩,⟨⟨(R u65 Z225 65),Z1217,(R u112 Z2261 112),Z3808⟩,⟨(R Z511 u66 66),Z1425,Z2671,Z3947⟩,⟨(R u80 Z712 80),(R u34 (R u1 Z1666 1) 34),(R (R Z2964 u123 123) u125 125),Z4037⟩,⟨(R u82 Z1012 82),(R (R Z1982 u47 47) u55 55),Z3452,Z4129⟩⟩,⟨⟨(R Z299 u66 66),Z1265,(R (R Z2328 u111 111) u125 125),Z3875⟩,⟨Z555,Z1478,(R u119 Z2738 119),Z3968⟩,⟨(R u112 (R u80 Z816 80) 112),(R u98 (R Z1745 u66 66) 98),Z3017,Z4057⟩,⟨Z1072,(R u112 Z2045 112),Z3505,Z4158⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1132,(R u34 Z2122 34),Z3617⟩,⟨Z343,(R u82 Z1331 82),Z2375,Z3915⟩,⟨Z646,Z1527,(R u127 (R u119 Z2834 119) 127),Z3998⟩,⟨(R u82 Z903 82),Z1852,(R (R Z3199 u61 61) u64 64),Z4080⟩⟩,⟨⟨(R u65 Z126 65),Z1188,(R (R (R u107 Z2221 107) u111 111) u123 123),Z3735⟩,⟨(R u1 Z424 1),Z1394,(R u98 (R u82 Z2583 82) 98),Z3933⟩,⟨Z668,Z1617,Z2912,Z4024⟩,⟨Z970,(R u34 Z1906 34),Z3328,Z4104⟩⟩,⟨⟨(R u65 Z232 65),Z1225,Z2285,Z3826⟩,⟨Z518,Z1430,(R Z2696 u115 115),Z3956⟩,⟨(R (R Z745 u16 16) u31 31),(R u98 (R u65 Z1692 65) 98),Z2978,Z4043⟩,⟨Z1032,(R u119 Z1990 119),Z3462,(R Z4141 u115 115)⟩⟩,⟨⟨Z310,Z1277,Z2339,Z3895⟩,⟨Z559,(R (R Z1495 u95 95) u125 125),Z2755,(R Z3975 u115 115)⟩,⟨(R u112 (R u80 Z822 80) 112),(R u107 Z1790 107),(R u63 (R u59 Z3029 59) 63),Z4061⟩,⟨(R u18 Z1077 18),(R u112 Z2054 112),Z3538,Z4162⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z1155 u31 31) u55 55),(R u98 Z2148 98),Z3632⟩,⟨Z347,(R u59 Z1350 59),(R u112 (R u80 Z2476 80) 112),Z3919⟩,⟨Z653,Z1534,(R u127 (R u119 Z2847 119) 127),Z4010⟩,⟨(R u82 Z910 82),Z1882,Z3221,(R Z4091 u115 115)⟩⟩,⟨⟨(R u65 Z130 65),Z1196,(R u107 Z2252 107),Z3756⟩,⟨(R u65 Z447 65),Z1407,(R u59 Z2602 59),Z3937⟩,⟨(R Z692 u16 16),(R (R (R Z1631 u16 16) u31 31) u64 64),(R u59 Z2928 59),Z4029⟩,⟨(R u18 Z981 18),(R u98 Z1936 98),Z3341,Z4109⟩⟩,⟨⟨(R u65 Z239 65),Z1231,(R (R Z2302 u47 47) u61 61),Z3832⟩,⟨Z544,Z1439,(R (R Z2721 u55 55) u61 61),Z3960⟩,⟨(R u80 Z751 80),(R u98 Z1730 98),Z2995,Z4047⟩,⟨Z1048,Z2011,Z3467,Z4148⟩⟩,⟨⟨Z320,Z1286,(R u112 Z2359 112),Z3900⟩,⟨(R u80 Z597 80),(R (R Z1499 u95 95) u125 125),Z2778,Z3979⟩,⟨(R u18 (R u1 Z836 1) 18),(R u34 Z1802 34),(R u59 Z3073 59),Z4065⟩,⟨(R u18 Z1094 18),Z2064,Z3553,Z4166⟩⟩⟩,⟨⟨⟨Z88,Z1167,(R u98 Z2158 98),Z3682⟩,⟨(R Z377 u16 16),Z1369,Z2512,Z3923⟩,⟨Z658,Z1540,(R (R Z2880 u55 55) u64 64),Z4014⟩,⟨Z917,Z1892,(R (R Z3225 u125 125) u128 128),Z4095⟩⟩,⟨⟨(R u1 Z205 1),Z1202,(R u112 (R u107 Z2256 107) 112),Z3799⟩,⟨Z455,Z1418,Z2647,Z3943⟩,⟨(R u80 Z700 80),(R u80 Z1649 80),Z2958,Z4033⟩,⟨(R u82 Z1007 82),(R u98 Z1948 98),Z3399,Z4113⟩⟩,⟨⟨(R Z270 u2 2),Z1259,(R (R Z2323 u111 111) u125 125),Z3866⟩,⟨(R u107 Z548 107),(R (R Z1469 u31 31) u61 61),(R u119 Z2727 119),Z3964⟩,⟨(R u112 (R u80 Z807 80) 112),(R u98 Z1736 98),Z3004,Z4051⟩,⟨Z1059,(R u112 Z2039 112),Z3495,(R Z4154 u115 115)⟩⟩,⟨⟨Z332,(R u18 Z1297 18),Z2364,Z3904⟩,⟨Z618,Z1504,Z2788,Z3983⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z1828 98),Z3112,Z4072⟩,⟨(R u82 Z1109 82),(R u107 Z2094 107),Z3582,(R u82 Z1109 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u82 Z1121 82),Z2109,Z3613⟩,⟨Z340,(R u82 Z1323 82),(R u112 Z2370 112),(R Z3912 u115 115)⟩,⟨Z631,Z1514,Z2802,Z3992⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1840 98),(R (R Z3122 u123 123) u128 128),Z4077⟩⟩,⟨⟨(R u1 Z104 1),Z1184,(R u107 Z2211 107),Z3697⟩,⟨(R u1 Z417 1),(R (R Z1390 u95 95) u123 123),(R u34 (R u18 Z2560 18) 34),Z3928⟩,⟨Z665,Z1551,(R u119 Z2892 119),Z4020⟩,⟨Z960,Z1901,Z3323,Z4100⟩⟩,⟨⟨(R u65 Z226 65),Z1222,(R u112 Z2266 112),Z3813⟩,⟨Z512,Z1427,Z2690,Z3949⟩,⟨(R u80 Z713 80),(R u34 (R u1 Z1668 1) 34),Z2965,Z4038⟩,⟨Z1021,(R (R Z1983 u47 47) u55 55),Z3456,Z4130⟩⟩,⟨⟨Z300,Z1268,Z2329,Z3877⟩,⟨(R u107 Z556 107),Z1479,(R u119 Z2739 119),Z3969⟩,⟨(R u112 (R u80 Z818 80) 112),Z1746,(R u63 (R u59 Z3019 59) 63),Z4058⟩,⟨Z1074,(R u112 Z2046 112),Z3517,Z4159⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z1151 u31 31) u55 55),(R u34 Z2126 34),Z3618⟩,⟨Z344,(R u82 Z1332 82),Z2380,Z3916⟩,⟨Z650,Z1528,(R u127 (R u119 Z2840 119) 127),(R Z4005 u115 115)⟩,⟨(R u82 Z906 82),Z1854,(R (R Z3200 u61 61) u64 64),Z4083⟩⟩,⟨⟨(R u65 Z127 65),Z1190,(R (R (R u107 Z2222 107) u111 111) u123 123),Z3738⟩,⟨(R u1 Z426 1),Z1400,(R u98 (R u82 Z2586 82) 98),(R Z3934 u115 115)⟩,⟨Z669,(R (R Z1628 u31 31) u64 64),(R u59 Z2915 59),Z4026⟩,⟨(R u18 Z971 18),(R u34 Z1917 34),Z3335,Z4106⟩⟩,⟨⟨(R u65 Z233 65),Z1226,(R (R Z2297 u47 47) u61 61),Z3827⟩,⟨(R Z536 u43 43),Z1433,(R Z2697 u115 115),Z3957⟩,⟨(R (R (R Z747 u16 16) u31 31) u47 47),(R u98 (R u65 Z1694 65) 98),Z2989,(R Z4044 u115 115)⟩,⟨Z1038,(R u119 Z1994 119),Z3463,(R Z4142 u115 115)⟩⟩,⟨⟨Z315,Z1280,(R u112 Z2356 112),Z3896⟩,⟨Z565,(R (R Z1496 u95 95) u125 125),Z2756,Z3976⟩,⟨(R u112 (R u80 Z823 80) 112),(R Z1795 u115 115),(R u63 (R u59 Z3031 59) 63),Z4062⟩,⟨(R u18 Z1081 18),(R u112 Z2055 112),Z3540,Z4163⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1156,(R u98 Z2151 98),Z3639⟩,⟨Z350,(R u59 Z1351 59),(R u112 (R u80 Z2479 80) 112),Z3920⟩,⟨Z654,Z1535,(R u127 (R u119 Z2852 119) 127),Z4011⟩,⟨(R u82 Z912 82),Z1886,Z3222,(R Z4092 u115 115)⟩⟩,⟨⟨Z141,Z1197,(R u107 Z2253 107),Z3763⟩,⟨(R u65 Z449 65),Z1411,(R u59 Z2603 59),Z3938⟩,⟨(R Z693 u16 16),(R (R Z1632 u16 16) u64 64),Z2946,Z4030⟩,⟨(R u82 Z997 82),(R u98 Z1937 98),Z3375,Z4110⟩⟩,⟨⟨Z244,Z1232,Z2307,Z3849⟩,⟨(R u107 Z545 107),Z1441,(R (R Z2722 u55 55) u61 61),Z3961⟩,⟨(R u80 Z755 80),(R u98 Z1731 98),Z2997,Z4048⟩,⟨Z1051,Z2014,Z3488,Z4149⟩⟩,⟨⟨Z328,(R u18 Z1290 18),Z2361,Z3901⟩,⟨(R u80 Z604 80),Z1500,Z2779,Z3980⟩,⟨(R u18 (R u1 Z838 1) 18),(R u34 Z1811 34),(R u59 Z3075 59),Z4066⟩,⟨(R u82 Z1103 82),(R Z2088 u43 43),Z3559,Z4167⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u119 Z1168 119),(R u98 Z2160 98),Z3684⟩,⟨(R Z378 u16 16),Z1370,(R Z2537 u115 115),Z3924⟩,⟨Z659,Z1541,(R (R Z2881 u55 55) u64 64),Z4016⟩,⟨Z935,Z1893,(R (R Z3226 u125 125) u128 128),Z4096⟩⟩,⟨⟨(R u1 Z206 1),Z1210,(R u107 Z2257 107),Z3801⟩,⟨Z460,Z1421,Z2652,Z3944⟩,⟨(R u80 Z701 80),(R (R Z1654 u95 95) u128 128),(R (R Z2959 u123 123) u125 125),Z4034⟩,⟨(R u82 Z1009 82),(R u98 Z1949 98),Z3427,Z4126⟩⟩,⟨⟨Z275,Z1260,(R (R Z2325 u111 111) u125 125),Z3868⟩,⟨Z550,(R (R Z1470 u31 31) u61 61),(R u119 Z2729 119),Z3965⟩,⟨(R u112 (R u80 Z810 80) 112),(R u98 Z1737 98),Z3013,Z4052⟩,⟨Z1063,Z2041,Z3496,(R Z4155 u115 115)⟩⟩,⟨⟨Z333,(R u18 Z1299 18),Z2365,Z3905⟩,⟨Z621,Z1506,Z2793,Z3984⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z1829 98),Z3113,(R Z4073 u115 115)⟩,⟨(R u82 Z1113 82),Z2096,Z3589,(R u82 Z1113 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1126,Z2115,Z3614⟩,⟨Z341,(R u82 Z1325 82),(R u112 Z2371 112),Z3913⟩,⟨Z633,Z1515,Z2804,Z3993⟩,⟨(R u82 Z901 82),(R u98 Z1841 98),Z3177,Z4078⟩⟩,⟨⟨(R u65 Z118 65),Z1185,(R (R (R u107 Z2217 107) u111 111) u123 123),Z3706⟩,⟨(R u1 Z420 1),(R (R Z1392 u95 95) u123 123),(R u34 (R u18 Z2561 18) 34),Z3930⟩,⟨Z666,Z1552,Z2898,Z4021⟩,⟨(R Z966 u115 115),Z1903,Z3325,Z4101⟩⟩,⟨⟨(R u65 Z227 65),Z1223,(R u112 Z2268 112),Z3817⟩,⟨Z513,Z1428,Z2691,Z3951⟩,⟨Z722,(R u34 (R u1 Z1669 1) 34),Z2966,Z4040⟩,⟨Z1023,(R (R Z1984 u47 47) u55 55),Z3458,Z4131⟩⟩,⟨⟨Z308,Z1273,Z2336,Z3879⟩,⟨(R u107 Z557 107),Z1481,(R Z2751 u125 125),Z3971⟩,⟨(R u112 (R u80 Z819 80) 112),(R u107 Z1777 107),(R u63 (R u59 Z3023 59) 63),(R Z4059 u115 115)⟩,⟨Z1075,(R u112 Z2051 112),Z3521,Z4160⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z1153 u31 31) u55 55),(R u34 Z2137 34),Z3619⟩,⟨Z345,Z1341,(R u112 Z2472 112),Z3917⟩,⟨Z651,Z1530,(R u127 (R u119 Z2841 119) 127),(R Z4006 u115 115)⟩,⟨(R u82 Z907 82),Z1866,(R (R Z3201 u61 61) u64 64),Z4084⟩⟩,⟨⟨(R u65 Z128 65),Z1191,Z2223,Z3739⟩,⟨(R u65 Z443 65),Z1401,(R u98 (R u82 Z2587 82) 98),Z3935⟩,⟨Z671,(R (R (R Z1629 u16 16) u31 31) u64 64),(R u59 Z2916 59),Z4027⟩,⟨(R u18 Z972 18),(R u34 Z1922 34),Z3337,Z4107⟩⟩,⟨⟨(R u65 Z237 65),Z1227,(R (R Z2299 u47 47) u61 61),Z3829⟩,⟨Z541,Z1436,Z2700,Z3958⟩,⟨(R (R (R Z748 u16 16) u31 31) u47 47),(R u98 (R u65 Z1695 65) 98),Z2992,Z4045⟩,⟨Z1039,(R u119 Z2003 119),Z3464,Z4145⟩⟩,⟨⟨Z317,Z1282,(R u112 Z2357 112),Z3897⟩,⟨Z568,(R (R Z1497 u95 95) u125 125),Z2767,Z3977⟩,⟨(R u80 Z824 80),Z1799,(R u63 (R u59 Z3036 59) 63),Z4063⟩,⟨(R u18 Z1082 18),Z2056,Z3542,Z4164⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u119 Z1162 119),(R u98 Z2154 98),Z3641⟩,⟨Z351,(R u59 Z1361 59),(R (R u112 (R Z2482 u111 111) 112) u128 128),Z3921⟩,⟨Z656,Z1536,(R u119 (R Z2855 u115 115) 119),Z4012⟩,⟨(R u82 Z914 82),Z1887,Z3223,Z4093⟩⟩,⟨⟨(R Z191 u66 66),Z1199,(R u112 (R u107 Z2254 107) 112),Z3774⟩,⟨(R u65 Z450 65),Z1412,(R u59 Z2609 59),Z3939⟩,⟨(R Z694 u16 16),(R u80 Z1644 80),Z2947,Z4031⟩,⟨(R u82 Z998 82),(R u98 Z1942 98),Z3378,Z4111⟩⟩,⟨⟨Z247,Z1233,Z2309,Z3854⟩,⟨Z546,Z1446,(R (R Z2724 u55 55) u61 61),Z3962⟩,⟨(R (R Z776 u95 95) u111 111),(R u98 Z1732 98),Z2998,Z4049⟩,⟨Z1057,Z2021,Z3489,Z4150⟩⟩,⟨⟨Z329,(R u18 Z1293 18),Z2362,Z3902⟩,⟨(R u80 Z610 80),Z1501,Z2783,Z3981⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1826 98),(R u59 Z3079 59),Z4067⟩,⟨(R u82 Z1107 82),(R u107 Z2091 107),Z3560,(R u82 Z1107 82)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u119 Z1174 119),(R u98 Z2163 98),Z3686⟩,⟨Z402,Z1375,(R Z2538 u115 115),Z3925⟩,⟨Z660,Z1542,(R (R Z2883 u55 55) u64 64),Z4017⟩,⟨Z941,Z1894,(R (R Z3227 u125 125) u128 128),Z4097⟩⟩,⟨⟨(R u1 Z211 1),Z1211,(R u107 Z2258 107),Z3803⟩,⟨Z472,Z1423,Z2653,Z3945⟩,⟨Z707,Z1659,(R (R Z2960 u123 123) u125 125),Z4035⟩,⟨(R u82 Z1010 82),Z1958,Z3434,(R Z4127 u115 115)⟩⟩,⟨⟨Z281,Z1262,(R (R Z2326 u111 111) u125 125),Z3873⟩,⟨(R u107 Z551 107),(R (R Z1471 u31 31) u61 61),(R u119 Z2730 119),Z3966⟩,⟨(R u112 (R u80 Z812 80) 112),(R u98 Z1739 98),Z3015,Z4053⟩,⟨Z1064,(R u112 Z2042 112),Z3498,(R Z4156 u115 115)⟩⟩,⟨⟨Z334,(R u18 Z1303 18),(R u112 Z2367 112),Z3906⟩,⟨Z622,Z1510,Z2794,Z3986⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z1836 98),(R (R Z3118 u123 123) u128 128),Z4074⟩,⟨(R u82 Z1115 82),(R u107 Z2102 107),Z3591,(R u82 Z1115 82)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
