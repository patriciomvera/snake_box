import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H4_R1_H3_R1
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
private def s2539082 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 15436374118) (lf 90119) (lf 90119)) (lf 58827026571307) (lf 43435743043599) (lf 3227907)) (node (node (lf 96217938911367) (lf 14630469699) (lf 96217938911367) (lf 96217938911367)) (lf 97318457409680) (lf 5973401623) (lf 3473723)) (node (lf 32437673631771) (lf 1414162721943142426) (lf 12986944727638820388896) (lf 3391851)) (node (lf 53330676293649) (lf 127007486173319) (lf 62129722712109) (lf 1875992))) (node (node (node (lf 9597689991) (lf 11677728814) (lf 9597689991) (lf 9597689991)) (lf 1417261) (lf 62127843434569) (lf 3424531)) (node (node (lf 114910844690577) (lf 133054732320846) (lf 114910844690577) (lf 114910844690577)) (lf 1089971177462849698) (lf 53332287348761) (lf 3293509)) (node (lf 102265185861787) (lf 68723570860061) (lf 1908965) (lf 3342709)) (node (lf 434217) (lf 14564270279) (lf 1990771) (lf 119857237147676))) (node (node (node (lf 1006739467) (lf 15369420854) (lf 1006739467) (lf 1006739467)) (lf 12684992653) (lf 63228026200147) (lf 3440927)) (node (node (lf 29138736029715) (lf 14630649946) (lf 29138736029715) (lf 29138736029715)) (lf 9002857885867424759956) (lf 121510733373595) (lf 3539279)) (node (lf 8117414157133615939724) (lf 581699) (lf 127558852821190) (lf 85771570872336)) (node (lf 88859811120682653817520134) (lf 99740291179273090748661770) (lf 68727329415253) (lf 113260301500446))) (node (node (node (lf 1171471) (lf 12483166266) (lf 1171471) (lf 1171471)) (lf 792729753094504590) (lf 6241853525) (lf 3244331)) (node (node (lf 100615985488007) (lf 16241279077) (lf 100615985488007) (lf 100615985488007)) (lf 100617260679318) (lf 53332555702301) (lf 3408225)) (node (lf 35736342749213) (lf 125358554317000) (lf 58830516477995) (lf 133050571571216)) (node (lf 3825541159) (lf 5436448781) (lf 16443580633) (lf 12483584058)))) (node (node (node (node (lf 155659) (lf 1335408) (lf 155659) (lf 155659)) (lf 58827026554891) (lf 1504245711217672206) (lf 3350935)) (node (node (lf 783713206245908614) (lf 15704342595) (lf 783713206245908614) (lf 783713206245908614)) (lf 32439284441139) (lf 12617969311018801217558) (lf 3326269)) (node (lf 50029859659795) (lf 102816351084699) (lf 106994141352965631956762658) (lf 3244397)) (node (lf 10805805200) (lf 1035945575462789254) (lf 68727060930605) (lf 16241279000))) (node (node (node (lf 10134610055) (lf 128654538260526) (lf 10134610055) (lf 10134610055)) (lf 4094042157) (lf 62128917192781) (lf 3211543)) (node (node (lf 7674638256168252850316) (lf 14362124374) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 4094074931) (lf 14564384981) (lf 3293511)) (node (lf 1286173) (lf 95509714816837451367415836) (lf 7047274595) (lf 3342711)) (node (lf 1482915) (lf 15638077641) (lf 64329148424243) (lf 126454307012636))) (node (node (node (lf 5033287691) (lf 133053121708086) (lf 5033287691) (lf 5033287691)) (lf 1433647) (lf 120410953392339) (lf 3178789)) (node (node (lf 14228553877) (lf 1876064) (lf 14228553877) (lf 14228553877)) (lf 3825655831) (lf 120960977551514) (lf 3342675)) (node (lf 17044242358287) (lf 598083) (lf 127008761233574) (lf 100065222246416)) (node (lf 100616656707719) (lf 129207314784459) (lf 16443662517) (lf 10604027934))) (node (node (node (lf 43433863553039) (lf 13825065024) (lf 43433863553039) (lf 43433863553039)) (lf 1450033) (lf 7852433429) (lf 3408175)) (node (node (lf 100066162565254) (lf 128658296356966) (lf 100066162565254) (lf 100066162565254)) (lf 35737953558553) (lf 121510733389981) (lf 3514795)) (node (lf 53328528793625) (lf 47834057990151) (lf 1630361895557480490) (lf 286744)) (node (lf 7046832169) (lf 14832738507) (lf 1908921) (lf 1335363)))) (node (node (node (node (lf 1105927) (lf 1335420) (lf 1105927) (lf 1105927)) (lf 90068884532266470469812234) (lf 936862535504150670) (lf 3383707)) (node (node (lf 26940249612303) (lf 117661569302606) (lf 26940249612303) (lf 26940249612303)) (lf 63225878437907) (lf 118211661586583) (lf 3440961)) (node (lf 50031738707987) (lf 102816283967642) (lf 1089997568963535010) (lf 3408241)) (node (lf 811043) (lf 4899528713) (lf 130307833233580) (lf 10940022812))) (node (node (node (lf 13355901063) (lf 102266795671606) (lf 13355901063) (lf 13355901063)) (lf 7315365933) (lf 114912858316945) (lf 3244315)) (node (node (lf 1812111379) (lf 14362214486) (lf 1812111379) (lf 1812111379)) (lf 7852204085) (lf 51133398212635) (lf 3195211)) (node (lf 85837127663781805736280084) (lf 103915929829532) (lf 6913024071) (lf 3375485)) (node (lf 1482925) (lf 1663051) (lf 134706483716307) (lf 10469998620))) (node (node (node (lf 1155085) (lf 113262180548666) (lf 1155085) (lf 1155085)) (lf 1360113478899417102) (lf 119861130461395) (lf 3309861)) (node (node (lf 30238650343447) (lf 16241279072) (lf 30238650343447) (lf 30238650343447)) (lf 11437233557518980268054) (lf 53332555817037) (lf 3359067)) (node (lf 88521357615255) (lf 696393) (lf 62129453998121) (lf 113259361976336)) (node (lf 127005875364007) (lf 128657491853515) (lf 942135) (lf 10604118046))) (node (node (node (lf 43432789794823) (lf 1876032) (lf 43432789794823) (lf 43432789794823)) (lf 62126769446959) (lf 14295916693) (lf 3522863)) (node (node (lf 48932092846103) (lf 15704391786) (lf 48932092846103) (lf 48932092846103)) (lf 12416639157) (lf 121510263619740) (lf 3309923)) (node (lf 35736342732825) (lf 118211393167559) (lf 129758144512202) (lf 12482723864)) (node (lf 12416524455) (lf 15906513101) (lf 68726792364093) (lf 14362632278)))) (node (node (node (node (lf 4764852231) (lf 11677491246) (lf 4764852231) (lf 4764852231)) (lf 129205167055019) (lf 1712209) (lf 3195149)) (node (node (lf 114910844559501) (lf 15369617486) (lf 114910844559501) (lf 114910844559501)) (lf 133602945179827) (lf 118211594469526) (lf 3547567)) (node (lf 102815008792731) (lf 35738222026781) (lf 860261) (lf 3506545)) (node (lf 1859747) (lf 5973286921) (lf 1657386792527921232) (lf 10469507100))) (node (node (node (lf 40133852274697) (lf 117659958689846) (lf 40133852274697) (lf 40133852274697)) (lf 11611234445) (lf 114912656949392) (lf 3391773)) (node (node (lf 3422773267) (lf 14630559834) (lf 3422773267) (lf 3422773267)) (lf 12685058227) (lf 1558296054712647706) (lf 3359055)) (node (lf 103914386186381) (lf 1441187618913452080) (lf 128108608643271) (lf 3506557)) (node (lf 1368103) (lf 58829979639883) (lf 134156727894194) (lf 100066161770526))) (node (node (node (lf 112710479126669) (lf 12483076154) (lf 112710479126669) (lf 112710479126669)) (lf 97318524477583) (lf 1744981) (lf 3309863)) (node (node (lf 30238650327047) (lf 15704342629) (lf 30238650327047) (lf 30238650327047)) (lf 101167352135846) (lf 68725718605853) (lf 3539291)) (node (lf 87421510402190) (lf 1876169) (lf 1049465172316979368) (lf 15369109520)) (node (lf 8486285992611741450374) (lf 6241755211) (lf 1684408939645157430) (lf 11678277678))) (node (node (node (lf 113809185431687) (lf 16241279040) (lf 113809185431687) (lf 113809185431687)) (lf 62126769446929) (lf 14832803989) (lf 3522871)) (node (node (lf 84628054252200188107210760) (lf 1015920) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 33539064422427) (lf 1585320401323098192) (lf 3211625)) (node (lf 53330676293661) (lf 118210990497927) (lf 129207784521898) (lf 14362001432)) (node (lf 11879653513) (lf 15906480269) (lf 1711436585126035516) (lf 1335392))))) (node (node (node (node (node (lf 155655) (lf 15704342563) (lf 155655) (lf 155655)) (lf 58827831877675) (lf 1504246261309063238) (lf 3260675)) (node (node (lf 113810124955783) (lf 786499) (lf 113810124955783) (lf 113810124955783)) (lf 97318457376912) (lf 5839151175) (lf 3506491)) (node (lf 50029859676187) (lf 103916399648939) (lf 1859683) (lf 3457387)) (node (lf 88521357631633) (lf 127008023044231) (lf 68726792478797) (lf 15435874328))) (node (node (node (lf 10134560903) (lf 11677769774) (lf 10134560903) (lf 10134560903)) (lf 3288703019) (lf 62128917192783) (lf 3178773)) (node (node (lf 6493974569610265067656) (lf 13825441870) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 1089973376486105250) (lf 53332287332377) (lf 3342661)) (node (lf 119857371906203) (lf 68723839311925) (lf 1941733) (lf 3162487)) (node (lf 10773348927599370633250) (lf 15638012103) (lf 7852679267) (lf 10469769244))) (node (node (node (lf 5033271307) (lf 126456051843126) (lf 5033271307) (lf 5033271307)) (lf 15906349229) (lf 50033618214931) (lf 3473695)) (node (node (lf 46730922074131) (lf 133055537627226) (lf 46730922074131) (lf 46730922074131)) (lf 1499191) (lf 120410684874907) (lf 3342673)) (node (lf 8117414155484147122316) (lf 614467) (lf 127558852821158) (lf 86871082516496)) (node (lf 100617059377319) (lf 99740291233316286277107722) (lf 68727329415221) (lf 117658348077086))) (node (node (node (lf 43431850270727) (lf 133053390143546) (lf 43431850270727) (lf 43431850270727)) (lf 96768768688270) (lf 7852466261) (lf 3309867)) (node (node (lf 118208171532423) (lf 16242221170) (lf 118208171532423) (lf 118208171532423)) (lf 1515577) (lf 68725987057693) (lf 3440993)) (node (lf 53328528793629) (lf 1630279) (lf 1630362445917470794) (lf 9664692240)) (node (lf 7046766631) (lf 7315628109) (lf 16443580601) (lf 524323)))) (node (node (node (node (lf 9518817198302440800262) (lf 16241279011) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 58827831861259) (lf 114912858267791) (lf 3482023)) (node (node (lf 927828394321764486) (lf 917571) (lf 927828394321764486) (lf 927828394321764486)) (lf 63225878454323) (lf 119311441748167) (lf 3350935)) (node (lf 32437673615371) (lf 103366643826858) (lf 106994141370980030466244642) (lf 3342701)) (node (lf 319523) (lf 1646665) (lf 110016382146554406048989228) (lf 1015832))) (node (node (node (lf 11208351879) (lf 11677859886) (lf 11208351879) (lf 11208351879)) (lf 3288702989) (lf 62128917192777) (lf 3375385)) (node (node (lf 7674638256168252850312) (lf 15369683030) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 7852171315) (lf 14564384969) (lf 3342663)) (node (lf 51129237069837) (lf 103916399665309) (lf 57731273482279) (lf 3449251)) (node (lf 1417385) (lf 15638143177) (lf 7718330451) (lf 128653330300956))) (node (node (node (lf 2885902347) (lf 12214829110) (lf 2885902347) (lf 2885902347)) (lf 26941189349391) (lf 133605092925651) (lf 3195173)) (node (node (lf 1237015) (lf 15435874400) (lf 1237015) (lf 1237015)) (lf 3691405351) (lf 120410617757850) (lf 3359063)) (node (lf 1288047087694594070) (lf 630851) (lf 1908841) (lf 102264245534736)) (node (lf 127005875314855) (lf 129207314800843) (lf 1103514964915290292) (lf 15369224222))) (node (node (node (lf 25840603750411) (lf 14362001472) (lf 25840603750411) (lf 25840603750411)) (lf 35737416622125) (lf 14564368595) (lf 3440943)) (node (node (lf 117658348609670) (lf 15435956326) (lf 117658348609670) (lf 117658348609670)) (lf 35737953542169) (lf 121510666338508) (lf 3539297)) (node (lf 35736342749201) (lf 98530627489893313900199942) (lf 130307900334283) (lf 1335320)) (node (lf 7046897705) (lf 15906480331) (lf 1777849) (lf 13825064995)))) (node (node (node (node (lf 1006706695) (lf 100067235512366) (lf 1006706695) (lf 1006706695)) (lf 102816082665643) (lf 114363102478478) (lf 3424519)) (node (node (lf 82209907429036952849072140) (lf 119860592590926) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 92487031301390908245950482) (lf 118761685926086) (lf 3473729)) (node (lf 50031738707979) (lf 1548349) (lf 1089999767986790562) (lf 3441009)) (node (lf 1368227) (lf 5973352521) (lf 130307430383788) (lf 95667980976156))) (node (node (node (lf 13356032135) (lf 12214337590) (lf 13356032135) (lf 13356032135)) (lf 7315234829) (lf 114912858284177) (lf 3277083)) (node (node (lf 1812127763) (lf 133055269191766) (lf 1812127763) (lf 1812127763)) (lf 4094074901) (lf 50033349713947) (lf 3244363)) (node (lf 85837127663781805736280076) (lf 35738222010417) (lf 6913024039) (lf 3391869)) (node (lf 1876141) (lf 50033081294923) (lf 134706483716275) (lf 10603487262))) (node (node (node (lf 24740957921293) (lf 117660227125306) (lf 24740957921293) (lf 24740957921293)) (lf 1360113478899384334) (lf 133055269994707) (lf 3326245)) (node (node (lf 47830836387863) (lf 1015904) (lf 47830836387863) (lf 47830836387863)) (lf 101717107957927) (lf 68725987057755) (lf 3391835)) (node (lf 87971601793174) (lf 11953940565911115726914) (lf 13282128667113555558440) (lf 117657408552976)) (node (lf 127005338427527) (lf 128657491869899) (lf 843863) (lf 133051511095326))) (node (node (node (lf 43433863667727) (lf 15435874368) (lf 43433863667727) (lf 43433863667727)) (lf 62125695688721) (lf 14832836821) (lf 3162419)) (node (node (lf 84626873552489231146975240) (lf 133056611369066) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 12416639145) (lf 53332555800657) (lf 3342691)) (node (lf 53328528777241) (lf 127007486189767) (lf 129758144512170) (lf 524312)) (node (lf 11342766217) (lf 14027432077) (lf 1711436585663037532) (lf 14630469667)))) (node (node (node (node (lf 2617434119) (lf 113261375242286) (lf 2617434119) (lf 2617434119)) (lf 837765199746654370) (lf 53331750412365) (lf 3457297)) (node (node (lf 97317584773257) (lf 126457662455886) (lf 97317584773257) (lf 97317584773257)) (lf 133603213615283) (lf 1777753) (lf 3178821)) (node (lf 120407194837147) (lf 68723839311931) (lf 893029) (lf 3539313)) (node (lf 368675) (lf 7047028745) (lf 1657386792527921200) (lf 10469531676))) (node (node (node (lf 9740205152083120300038) (lf 119858981978166) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 15906218155) (lf 1728595) (lf 3490077)) (node (node (lf 5570256915) (lf 15369715802) (lf 5570256915) (lf 5570256915)) (lf 12148170901) (lf 1558296054712582170) (lf 3408207)) (node (lf 121508719730843) (lf 1441187618913452064) (lf 128108608643239) (lf 3539325)) (node (lf 30239724216359) (lf 50033081278475) (lf 134156727763122) (lf 102265185058846))) (node (node (node (lf 94568470151309) (lf 15369453626) (lf 94568470151309) (lf 94568470151309)) (lf 96218744414351) (lf 5973385299) (lf 3326247)) (node (node (lf 47830836371463) (lf 15705350250) (lf 47830836371463) (lf 47830836371463)) (lf 101167352135830) (lf 68725987057749) (lf 3244381)) (node (lf 1318945) (lf 1745101) (lf 1925227) (lf 126453501706256)) (node (lf 8486322021408760414342) (lf 7315497035) (lf 2007273) (lf 12214255651))) (node (node (node (lf 96217938927759) (lf 1015872) (lf 96217938927759) (lf 96217938927759)) (lf 97318524526737) (lf 1761367) (lf 3211577)) (node (node (lf 84628054252200188107194376) (lf 16241361010) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 1414163272303001642) (lf 1585320401323098144) (lf 3309929)) (node (lf 35736342700049) (lf 127007083520135) (lf 1941613) (lf 14630469656)) (node (lf 15637815465) (lf 8707854109071898132620) (lf 3162371) (lf 1335397))))) (node (node (node (node (node (lf 286727) (lf 15704809578) (lf 286727) (lf 286727)) (lf 32438747488267) (lf 1504246261309063182) (lf 3293443)) (node (node (lf 113811198697607) (lf 1876035) (lf 113811198697607) (lf 113811198697607)) (lf 97318323159184) (lf 5839151127) (lf 3522875)) (node (lf 50031738724379) (lf 103916399648923) (lf 63229100089443) (lf 3506539)) (node (lf 10805821596) (lf 963883583378350214) (lf 68726792478765) (lf 15704342552))) (node (node (node (lf 11208302727) (lf 15369355310) (lf 11208302727) (lf 11208302727)) (lf 4094009387) (lf 53331750412305) (lf 3277077)) (node (node (lf 7674566190327676371080) (lf 119861129461846) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 1482805) (lf 53332287234073) (lf 3162439)) (node (lf 119859250954395) (lf 68723839311917) (lf 2007269) (lf 3211639)) (node (lf 1384611) (lf 13490512009) (lf 7852679251) (lf 10469810204))) (node (node (node (lf 1812062219) (lf 128655075131446) (lf 1812062219) (lf 1812062219)) (lf 15906218125) (lf 63228026183699) (lf 3490079)) (node (node (lf 46732801155093) (lf 14630748250) (lf 46732801155093) (lf 46732801155093)) (lf 3825655859) (lf 120960977617098) (lf 3162451)) (node (lf 1302559) (lf 680003) (lf 1044962122311188646) (lf 10939924496)) (node (lf 96218610196615) (lf 120410416455883) (lf 13724904574675183108148) (lf 119857371365406))) (node (node (node (lf 25840603766799) (lf 12483264570) (lf 25840603766799) (lf 25840603766799)) (lf 96768768655502) (lf 5973385237) (lf 3326251)) (node (node (lf 118209782210711) (lf 1015909) (lf 118209782210711) (lf 118209782210711)) (lf 35737953558581) (lf 105180088500219139439820828) (lf 3473761)) (node (lf 18144022437905) (lf 47834058006599) (lf 1630362445917470762) (lf 10469212184)) (node (lf 3825606697) (lf 7315496973) (lf 16443449529) (lf 1335360)))) (node (node (node (node (lf 1335431) (lf 16241680498) (lf 1335431) (lf 1335431)) (lf 90067113590792198824411146) (lf 113813078204559) (lf 3514795)) (node (node (lf 927837191354310790) (lf 16241279043) (lf 927837191354310790) (lf 927837191354310790)) (lf 32439284424723) (lf 119311441748119) (lf 3375425)) (node (lf 50029859659787) (lf 103366643826842) (lf 133606435250403) (lf 3285391)) (node (lf 352291) (lf 5973286983) (lf 110016824868412175078228012) (lf 86871887822876))) (node (node (node (lf 13355835527) (lf 133052584837166) (lf 13355835527) (lf 13355835527)) (lf 7315267629) (lf 62128917192721) (lf 3424537)) (node (node (lf 7674638256168252833928) (lf 126458199326806) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 4094107701) (lf 119311374647496) (lf 3424585)) (node (lf 51131384569883) (lf 103916399599773) (lf 7047274567) (lf 3187075)) (node (lf 1482921) (lf 15638012041) (lf 7718330419) (lf 10469900316))) (node (node (node (lf 5033385995) (lf 12482773050) (lf 5033385995) (lf 5033385995)) (lf 26941189316623) (lf 133605361361107) (lf 3227941)) (node (node (lf 17044108140563) (lf 15704342624) (lf 17044108140563) (lf 17044108140563)) (lf 3691405335) (lf 1810525) (lf 3424599)) (node (lf 1288047087694594062) (lf 696387) (lf 62129454243913) (lf 9664200720)) (node (lf 127004935774343) (lf 119860593524939) (lf 942183) (lf 126454441230366))) (node (node (node (lf 43432789794827) (lf 14630469696) (lf 43432789794827) (lf 43432789794827)) (lf 35737416622121) (lf 14832804051) (lf 3457327)) (node (node (lf 117659959279767) (lf 133056342933606) (lf 117659959279767) (lf 117659959279767)) (lf 35737953443865) (lf 121510666338460) (lf 3162467)) (node (lf 53328528793617) (lf 98531217785703672605851654) (lf 130307900334251) (lf 11677319192)) (node (lf 7046766601) (lf 13758980237) (lf 15638143161) (lf 13825761358)))) (node (node (node (node (lf 1543626759) (lf 102266258800686) (lf 1543626759) (lf 1543626759)) (lf 129204361732267) (lf 114363102445710) (lf 3211529)) (node (node (lf 82209907429036952849072136) (lf 13825212494) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 92487031319405306755432466) (lf 118761685926038) (lf 3506497)) (node (lf 85231410240267290920763402) (lf 35738222026805) (lf 1876069) (lf 3457393)) (node (lf 1400995) (lf 7047094345) (lf 62129722499121) (lf 100066027552796))) (node (node (node (lf 7305658333200028598407) (lf 12214362166) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 11879686315) (lf 114912791199888) (lf 3293467)) (node (node (lf 3422740499) (lf 14362312790) (lf 3422740499) (lf 3422740499)) (lf 7852236853) (lf 1558296054712647754) (lf 3293515)) (node (lf 121506840682651) (lf 35738221944865) (lf 6912794663) (lf 3416479)) (node (lf 1876149) (lf 58829174317131) (lf 133605898215603) (lf 10940039198))) (node (node (node (lf 9887797121271134789642) (lf 119859250413626) (lf 9887797121271134789642) (lf 9887797121271134789642)) (lf 1360112928808026126) (lf 133055538430163) (lf 3162407)) (node (node (lf 47832447000599) (lf 15435874405) (lf 47832447000599) (lf 47832447000599)) (lf 101717107957911) (lf 53332555816989) (lf 3473755)) (node (lf 87971601793166) (lf 1679561) (lf 15638257865) (lf 119856431841296)) (node (lf 127005875298439) (lf 1679437) (lf 843831) (lf 10604216350))) (node (node (node (lf 87420906365063) (lf 15704342592) (lf 87420906365063) (lf 87420906365063)) (lf 62126769446957) (lf 16443449557) (lf 3309875)) (node (node (lf 84628054144109948558278664) (lf 15704490090) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 101717040857256) (lf 53332555735073) (lf 3359079)) (node (lf 35736342732817) (lf 113812943986823) (lf 129758144315562) (lf 548888)) (node (lf 15637749927) (lf 15906611405) (lf 1711436585663037500) (lf 14631067738)))) (node (node (node (node (lf 4764917767) (lf 117659421818926) (lf 4764917767) (lf 4764917767)) (lf 1053937981860438178) (lf 62127843434573) (lf 3490065)) (node (node (lf 114909770817673) (lf 128656685744206) (lf 114909770817673) (lf 114909770817673)) (lf 133603213631667) (lf 53332287348821) (lf 3195205)) (node (lf 120409073885339) (lf 68723570860085) (lf 958565) (lf 3277173)) (node (lf 434211) (lf 99135754527527676485877768) (lf 1657386792527724592) (lf 113260167282716))) (node (node (node (lf 109962438189190) (lf 12214599734) (lf 109962438189190) (lf 109962438189190)) (lf 12685025453) (lf 50033618231379) (lf 3359007)) (node (node (lf 5570453523) (lf 126458467762266) (lf 5570453523) (lf 5570453523)) (lf 16443154611) (lf 1558295504352788506) (lf 3457359)) (node (lf 121508719763613) (lf 1441187618913386528) (lf 128108608413863) (lf 3383707)) (node (lf 56628003282983) (lf 58829174300683) (lf 133605831098546) (lf 10603724830))) (node (node (node (lf 112161729937549) (lf 126456320278586) (lf 112161729937549) (lf 112161729937549)) (lf 792729753094504590) (lf 7852433491) (lf 3162411)) (node (node (lf 47832447049751) (lf 917605) (lf 47832447049751) (lf 47832447049751)) (lf 828762948696850582) (lf 53332555767837) (lf 3318163)) (node (lf 18144022470681) (lf 1876173) (lf 59930565173291) (lf 128652524994576)) (node (lf 1384489) (lf 6241787981) (lf 2007257) (lf 12215148598))) (node (node (node (lf 113810124972175) (lf 13825065027) (lf 113810124972175) (lf 113810124972175)) (lf 97318524493969) (lf 5973401683) (lf 3359035)) (node (lf 1269787) (lf 1414163272303001626) (lf 1585320401323032608) (lf 3342697)) (node (lf 53328528744465) (lf 127008023109831) (lf 68727060930667) (lf 786456)) (node (lf 15637881001) (lf 1695823) (lf 3187075) (lf 1876131))))) (node (node (node (node (node (lf 548871) (lf 917539) (lf 548871) (lf 548871)) (lf 58827831894059) (lf 1504246261309030414) (lf 3326211)) (node (node (lf 113811198828687) (lf 15435874371) (lf 113811198828687) (lf 113811198828687)) (lf 1466419) (lf 5839052823) (lf 3277117)) (node (lf 32437673615379) (lf 103916399583387) (lf 106993846205060452603936802) (lf 3539307)) (node (lf 10805821584) (lf 1035941177416278150) (lf 68727060930637) (lf 917528))) (node (node (node (lf 13355786375) (lf 126455514972206) (lf 13355786375) (lf 13355786375)) (lf 7315234859) (lf 62127843434513) (lf 3326229)) (node (node (lf 7674638247921714299016) (lf 14362083414) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 3825639475) (lf 12691760790363645214744) (lf 3211591)) (node (lf 119859250970779) (lf 68723839311901) (lf 1892455) (lf 3252619)) (node (lf 1417379) (lf 14564335817) (lf 7852679219) (lf 15369207836))) (node (node (node (lf 2885804043) (lf 12214730806) (lf 2885804043) (lf 2885804043)) (lf 8707709976289488486540) (lf 102158438002440724053245970) (lf 3522847)) (node (node (lf 10182981059645553156114) (lf 827488) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 3825655847) (lf 120960977617050) (lf 3277139)) (node (lf 18144022454287) (lf 811075) (lf 127558852591782) (lf 95667175669776)) (node (lf 127005338443943) (lf 129206509478091) (lf 16443662549) (lf 10603986974))) (node (node (node (lf 43432789811215) (lf 548928) (lf 43432789811215) (lf 43432789811215)) (lf 96218677297294) (lf 7852499029) (lf 3359023)) (node (node (lf 118209782145159) (lf 1876092) (lf 118209782145159) (lf 118209782145159)) (lf 35737953558569) (lf 121510733455517) (lf 3490145)) (node (lf 35736342749209) (lf 43435608825863) (lf 1630362445917274154) (lf 10603446296)) (node (lf 3288670217) (lf 14027432139) (lf 1908953) (lf 548899)))) (node (node (node (node (lf 1327238) (lf 1015843) (lf 1327238) (lf 1327238)) (lf 90068884478223274941366282) (lf 114363102478534) (lf 3547567)) (node (node (lf 1187857) (lf 1015875) (lf 1187857) (lf 1187857)) (lf 63225878470707) (lf 119311441649815) (lf 3408193)) (node (lf 50031738740763) (lf 103366643761306) (lf 1053968771944571042) (lf 3375473)) (node (lf 417827) (lf 7047028807) (lf 130307900154029) (lf 10469269532))) (node (node (node (lf 11208417415) (lf 11677958190) (lf 11208417415) (lf 11208417415)) (lf 4094009357) (lf 101553310987325458780586000) (lf 3522841)) (node (node (lf 1543675923) (lf 128657222615126) (lf 1543675923) (lf 1543675923)) (lf 3825639445) (lf 1794139) (lf 3162443)) (node (lf 51131384569877) (lf 103916332548268) (lf 7047274535) (lf 3219847)) (node (lf 1876137) (lf 8560262142083443769480) (lf 7718199347) (lf 133051376877596))) (node (node (node (lf 5033517067) (lf 12482797626) (lf 5033517067) (lf 5033517067)) (lf 1360113478899417126) (lf 133605361377491) (lf 3260709)) (node (node (lf 17044108140551) (lf 917600) (lf 17044108140551) (lf 17044108140551)) (lf 3691307031) (lf 53332555817045) (lf 3211609)) (node (lf 1288047087694561294) (lf 630857) (lf 62129454243881) (lf 9664225296)) (node (lf 100617059360903) (lf 128656686547147) (lf 942167) (lf 128653464518686))) (node (node (node (lf 25840603750407) (lf 786496) (lf 25840603750407) (lf 25840603750407)) (lf 35737416622097) (lf 16443416787) (lf 3506479)) (node (node (lf 117659959222406) (lf 15436054630) (lf 117659959222406) (lf 117659959222406)) (lf 11511025036863824265240) (lf 121510666272924) (lf 3195235)) (node (lf 53330676293663) (lf 98531217821732469624815622) (lf 129207851638955) (lf 12214255640)) (node (lf 11879653543) (lf 14832771277) (lf 134155989614776) (lf 14362001443)))) (node (node (node (node (lf 2617368583) (lf 11677466670) (lf 2617368583) (lf 2617368583)) (lf 129205167038635) (lf 113813011087502) (lf 3293449)) (node (node (lf 82209907429036952849055752) (lf 13825253454) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 102816619602099) (lf 118761685827734) (lf 3522881)) (node (lf 85232590957988797898440714) (lf 35738222026797) (lf 827491) (lf 3482023)) (node (lf 1466531) (lf 7047159881) (lf 62129454063665) (lf 102265050841116))) (node (node (node (lf 40133852209159) (lf 113261912113206) (lf 40133852209159) (lf 40133852209159)) (lf 12684992683) (lf 114912791167120) (lf 3375389)) (node (node (lf 5570224147) (lf 14630518874) (lf 5570224147) (lf 5570224147)) (lf 12416622771) (lf 12765561280206010400794) (lf 3342667)) (node (lf 121506572230805) (lf 35737953509409) (lf 13208337187768711561254) (lf 3473789)) (node (lf 1026919682631073954) (lf 58829979623499) (lf 134156727894226) (lf 95668115193886))) (node (node (node (lf 95118293082253) (lf 12483035194) (lf 95118293082253) (lf 95118293082253)) (lf 97318524510351) (lf 133055538446547) (lf 3211559)) (node (node (lf 47830836371475) (lf 15436914790) (lf 47830836371475) (lf 47830836371475)) (lf 828762948696850582) (lf 68725718605909) (lf 3490139)) (node (lf 87971601760398) (lf 1745097) (lf 15638257833) (lf 9664462864)) (node (lf 6715398561535624495238) (lf 5436448843) (lf 712759) (lf 11677319203))) (node (node (node (lf 96216999387271) (lf 917568) (lf 96216999387271) (lf 96216999387271)) (lf 62126769446953) (lf 16443482325) (lf 3359031)) (node (node (lf 84628054252200188107210772) (lf 16241279088) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 1531963) (lf 53332287299617) (lf 3178857)) (node (lf 53328528777233) (lf 127008023060679) (lf 1062978719843958954) (lf 13825064984)) (node (lf 12416589993) (lf 14832738445) (lf 1711436585662906428) (lf 786467)))) (node (node (node (node (lf 79187223900077411688054791) (lf 119858445107246) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 1053944578930204834) (lf 53331750412361) (lf 3522833)) (node (node (lf 114910844559497) (lf 13825343566) (lf 114910844559497) (lf 114910844559497)) (lf 837769598330101922) (lf 53332287348809) (lf 3227973)) (node (lf 120409073901723) (lf 68723570860077) (lf 1876195) (lf 3309941)) (node (lf 368681) (lf 14027399367) (lf 1657386792259289136) (lf 117658213859356))) (node (node (node (lf 109962438246537) (lf 12214640694) (lf 109962438246537) (lf 109962438246537)) (lf 15906250925) (lf 47834460741651) (lf 3408159)) (node (node (lf 82814444134824463330082835) (lf 128657491050586) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 12685090997) (lf 121510733439131) (lf 3490127)) (node (lf 6936696433977169445004) (lf 1441187618644951072) (lf 127008828350631) (lf 9663873040)) (node (lf 56628540203047) (lf 99739700883462732043010058) (lf 2007157) (lf 10603749406))) (node (node (node (lf 112161730035853) (lf 128655343566906) (lf 112161730035853) (lf 112161730035853)) (lf 96768768688294) (lf 5704933397) (lf 3195179)) (node (node (lf 84023517546404981246148614) (lf 1876080) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 101167352037526) (lf 68725987057741) (lf 3375457)) (node (lf 18144022470673) (lf 1876181) (lf 59930564976683) (lf 9664593936)) (node (lf 3288670247) (lf 7315529805) (lf 2007225) (lf 12482723875))) (node (node (node (lf 113811198713999) (lf 14362001475) (lf 113811198713999) (lf 113811198713999)) (lf 97318457409704) (lf 5973401671) (lf 3391803)) (node (lf 17044376608787) (lf 1414163272302936090) (lf 1585320401054597152) (lf 3359083)) (node (lf 53330676293657) (lf 118211393151111) (lf 62129722712141) (lf 827416)) (node (lf 1400875) (lf 44535523139599) (lf 3195139) (lf 15435874339))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x163247ec44f0925 0x9e440b48ff8a36 0x9c43a6490184e6 0x100a480c9010e8e) (w 0xe9c1b049038846 0x105c1cf8412920b 0x1bd639e86f4920f 0x1a34484c73d0c79)) (q (w 0x1a32486c14b1217 0x242c19e490f8e7a 0x244e087814a9223 0x1a5a48ac4310825) (w 0x245e19f86978c1e 0x191419f860d0d29 0x246e08788569233 0x199a48ec50d0a81))) (q (q (w 0x5bc27f491f8e7a 0x248e48486de9243 0x1cf433e4925829e 0x23ac216875a8cfb) (w 0x1f442168742924f 0x24ae0f882da9253 0x1312496c90f0ccd 0xb8c16d492f8796)) (q (w 0x24ce01484149263 0x105449ac3e71209 0x24e639e870e926f 0x10ce218843306c1) (w 0x1c2249dc60f0c8d 0xd4c2c6869f0e4e 0x1876374861c8b1b 0x93a49ec21904cd)))) (q (q (q (w 0x7fc18741bf837e 0x250614e82da927f 0x250e26285b10ae1 0xcfa4a2c91f0e1d) (w 0x13543d6494784e2 0x1c5c32149499182 0xc643d6494b8cda 0x253e06582da929b)) (q (w 0x21724a8c1b905c1 0x5f427f49538ba6 0x43c0a64955885a 0x105a4acc16f12af) (w 0x81c1284937926e 0x5bc0b5875692b7 0x257e0e9854692bb 0x19ca4b0c197001d))) (q (q (w 0x68c14986490e5a 0x258e07281588ce7 0xf24b2c31b0671 0xe9c24b4967804a) (w 0x252c0a64969873e 0x5a4068814e92d7 0x25be15b829e92db 0x1eaa4b8c67d0d19)) (q (w 0x25ce3d0879d0796 0x25d6305866d04a5 0x24d24bbc14f0c86 0x1c9c34f497988d6) (w 0x139627283530db6 0x53a36dc1d10a85 0x1b824bdc33d1216 0x3a4bec7330e6a))))) (q (q (q (q (w 0x1f74007497f8fe2 0x260630887308fbb 0x1a544c1c6e90dcd 0x1af24c3c4fd130b) (w 0x1ba435f46bd8e2e 0x101c4c4c66f0d7f 0x260431e498b84a6 0x263649184fc9303)) (q (w 0x263e39987350d1d 0x1b7c4c8c73d0da1 0x265630686829327 0x18fc4cbc7350cfd) (w 0x26564ca86d69333 0x3a3f0c7e1001d 0x1f8408e87f58fea 0x26764c887309337))) (q (q (w 0x3a4cfc6e109f9 0x1f9400749a19022 0x1fe63fc800e8fcb 0x194c1a986090d45) (w 0x26961be840e9347 0x19b24d3c9850679 0x25d4349466d8c16 0x1844333825292eb)) (q (w 0x1ff63fe800e8ccf 0x1cf433b49a986c2 0x26ae14382fc8cef 0x1b2a366c72b0d99) (w 0x24e431e46cb8e7a 0x167c307871a8c7b 0x21ac2eb8832935b 0x1ee42eb87c2935f)))) (q (q (q (w 0x26ce30786709363 0xb824dac5d71095 0x1b2c36f49b783a2 0x26ee39a87329373) (w 0x6da322c60d0c89 0xd4a3f8c8ab0fe2 0x20440db49bd8d36 0x1824329481191ce)) (q (w 0xabc35186098346 0x14942dc42af86a6 0x1b7a4dfc51f0ca7 0x270e12989c1923e) (w 0xb824e2c11f02b1 0x1fd24e3c193032e 0x8642ba49c9823e 0x21ac2e788789397))) (q (q (w 0x273e2eb883c939b 0x183437384fd114e 0x18364d7833d0d2a 0xcf24e8c50d0ae5) (w 0x74413249d392ea 0x275e39e86b893ab 0x276e20389d98dbe 0x10524eec7350da5)) (q (w 0x1af432149df86e2 0x278e0a7840713c3 0x99a4f2c1d10a8d 0xc643d849e783a2) (w 0xc643d449e98636 0xc6443149eb90ba 0xc9c41749ed8f5e 0x24640a749ef8f26)))))) (q (q (q (q (q (w 0x27ce3ec800e93e3 0x3a4e3c9c7001d 0x40c45b47ed8fda 0x64c0ec49f58f46) (w 0x174c2e688b283b3 0xe9c1f3843893ef 0x1c521d3c415082e 0x27ee2cf89f98c16)) (q (w 0x1e8c46984d9116d 0x27fe39e86fe93fb 0xcfa500c3810829 0x25d419f4a0384de) (w 0x281e1f383d0940b 0x1bfa504c415082e 0x15942cd8a0b9272 0x283e48786fe941b))) (q (q (w 0x131c26583e9079d 0x284e4c7833a9423 0x105250ac0e3001d 0xafc1864a178832) (w 0x25c417e4a19856e 0x5fc3bc4a1b8676 0x287e39685fa943b 0x28860d1800b0c92)) (q (w 0x1d52511c2010412 0x272608f89c900ea 0xcf2512c2e90ef1 0xb5a513c251125a) (w 0x17ec00542d7850e 0x1bfc2b345fb8bfa 0x1bfe4dd87108bfb 0x10522fec6110bf9)))) (q (q (q (w 0x19b41274a298062 0x8d410f4a2b8d02 0x19fc39a8668843f 0x28b64b8833a8cff) (w 0x20c2517c97105fd 0x47c2634a3185d2 0x183e30786849467 0x14460cc851f0a21)) (q (w 0x55a342c67d0e61 0x15ec2b94a358106 0x28e62fa81ff146f 0x1ae251dc3cb082d) (w 0x28f62cf89399272 0x99a305c60b0d25 0x8641314a3f83fe 0x182e30587149483))) (q (q (w 0x1df238ac06104a1 0x1c5c3814a4385d2 0x291e2b48681148b 0x292611b823d04c5) (w 0xbf2525c1ef04c5 0x81c2b3428f851e 0x1c0639a8700949b 0x1b124a2c94504a1)) (q (w 0x1aba362c69b0e5a 0xefc34d86af8e5a 0x21c4f94a4f86a6 0x9bc3af4a518106) (w 0x9241388a539056 0x294e4808a5294ab 0xb6a52bc57d0bf1 0xe841c34a59850e))))) (q (q (q (q (w 0x297624c849514b7 0x167252fc44f0995 0x24ac0ec4a618afa 0x298e1be84169257) (w 0x1262532c3210f31 0xd82533c02f0066 0x21c2094a6988e6 0x21a404187e494d7)) (q (w 0x29be0d8828494db 0x12624bcc979092d 0x11b41b04a7186fe 0xa0c0d5828094e7) (w 0xa0e4a2859c8503 0x19c253ac087082d 0x24ac1704671935a 0x1dae3b5800e935b))) (q (q (w 0x184630887310bf1 0xd4c0058a1f0d35 0xa241468a20943f 0x6960d2800e851b) (w 0xc4253bc29d05c1 0x268c0d14a79853a 0x204c174876c9347 0x143e28f850e94f7)) (q (w 0x13ea53ec3a10709 0xd6c27749a7934e 0x10b427f44ed89da 0x29fe374871889df) (w 0x16da540c44f0929 0x11342638a8388ee 0x12641d08494950b 0x2a260328748950f)))) (q (q (q (w 0x2a2e1f783f7014d 0x131a546c0e7001d 0x52a547c4cb07d2 0xa742de4a9181a6) (w 0x2a5629f85109527 0x287a54bc7350c7d 0x151a54cc3b30776 0xbfa54dc3a9073e)) (q (w 0x4045488a9d9332 0xf3e1e784c4953f 0x1b42550c3270675 0x13e2308c4b50c22) (w 0x2a8e211840513b2 0xf2552c57d0ac5 0x13ea01ec027074a 0xc6c4254aa78902))) (q (q (w 0x2a5c3694aa99066 0x43c25d89130da7 0x110c21e8a1e952f 0xee408184ba9557) (w 0x1c0c38b86d4955b 0x1c0e1dc8569096a 0x13fa557c1d3001d 0x2ace0a68ab19246)) (q (w 0xf3255ac1010295 0x126255bc3610892 0x134c25d4ab986fa 0x292e52582669577) (w 0x12e455ec99309f5 0x29fe53f86e6957f 0x16e2560c3c51229 0xbac2534ac3853a))))))) (q (q (q (q (q (q (w 0x1ccc39a868f0676 0x1b3c0d183230bf2 0x1a7436e872f0ca2 0x17e2562c3530d42) (w 0x1662563c4fd066a 0x552564c54d0856 0x5bc3db807d0232 0x46c0aa4acb82b6)) (q (w 0x2b3e227881e959b 0x100a568c1690ed9 0x209a569c4ff13b2 0x2ac40a54ad58baa) (w 0x2b5656a881295af 0x204a56cc4230b31 0x174c40e4adb8baa 0x2b7e37084fa95bb))) (q (q (w 0xd4a570cad10f6d 0x5fc3b646a38d46 0x16da572c81715c7 0x2ba62868ae78b8e) (w 0x17bc2c981ab0ab1 0x12a42dd849505aa 0x2bae412835b0b8e 0x13f2576c98f0bf1)) (q (w 0x2bac56a4aef8832 0x1672575c82715ba 0x174c4134ac7958e 0x2bce250876c95e3) (w 0x52a57ac6850bf1 0x1a5c5504af79246 0x1a6433c4af98dd6 0x124c01884948cf3)))) (q (q (q (w 0x104c016840e95f7 0x2bfe579881c95fb 0x29c41bf8029082d 0x2be657c84fa9603) (w 0x2072581c32105f9 0x29fc27c4b0595e2 0xc2c40a4b078b32 0x2bae5748aea9613)) (q (w 0x2c2e57d83870925 0x56c13480a90e8d 0x1eda048c0610122 0xe22586c74700fa) (w 0x3a587c40f15fa 0x2b5a588c7d915fa 0x1edc0b48b13821e 0x126c06580e50eda))) (q (q (w 0x2c5640a84930932 0x2c5e019803105bd 0x108c1798b15070e 0x6dc5888add1036) (w 0x1f6456a8299053a 0x2c56413882b104a 0x2c663ec8a8d05b5 0x2c62546c7d91519)) (q (w 0x2c3c54684950bca 0x7cc0564b1b8b76 0x6dc17982d91202 0x16740ad82690b92) (w 0x2c6c40d842309fa 0x1cd4370871115b6 0x16ec2df85f30e66 0xfac2bd87d9162a))))) (q (q (q (q (w 0x20ac1fc858f07e2 0xd8441784d3104e 0x167258ac82515d6 0x2c544104b1b8846) (w 0xb6c01781d8962b 0x131440f4b1d85b2 0xd841fa83eb162a 0x258258ac82515d6)) (q (w 0x150458fc5430066 0x16f415e81b70aae 0x163c58a850d0b6e 0x20943ec8aeb06c2) (w 0xc6c57a82fa95d7 0x15e440a81ff102e 0x15ec14385b5053a 0x264c27e4af595d6))) (q (q (w 0x13f40b787b6962b 0x1cd422886e101ca 0x177c2f982db0e66 0x205c26984af0b7e) (w 0xc4c18d8b089643 0x1b8457184fc9613 0x2c242fc87330e6a 0x205c59085b90ada)) (q (w 0x2c4440d842315ea 0xfc441784d315aa 0x20ac575857b06b6 0xd842258adc8adb) (w 0x2bac412856d0e67 0x1cca2b6c821104e 0x2bac412856d07d6 0x3740a5456d904e)))) (q (q (q (w 0x207c2278adc8e67 0x15b64138aeb0ada 0xd4c376872d0d35 0x1bb60fb82de8d37) (w 0x152c2a08383001d 0x134c40d8423160e 0xfac1f8882f134a 0x112c2278361103e)) (q (w 0x2bac2bd88250fb2 0x114256ac56d0a1a 0xec42bc4af588de 0xc6c2c986110476) (w 0xa74228881506b6 0x134c40b8af50b72 0x10ec2bd8825095e 0x2c8640e85d71026))) (q (q (w 0xa742a4803105c1 0x15e4007821b03aa 0x11341b083eb0b1e 0x2c844174b238a1a) (w 0x175c4098b23103e 0x20943ec8ad5103a 0x20ac2b6850d15d6 0x7a42318ac495ab)) (q (w 0x16742f9839704ea 0x1ba438c87390b32 0x205c57184fd0dce 0xfc44d2881b0846) (w 0x112c1b083d507d6 0x208c3eb8819103a 0x15b4575857b104a 0x204a562caf309a6)))))) (q (q (q (q (q (w 0x113c591881d0bae 0x15b457588250fb2 0x2b54562882e8adb 0x20842b6881f1056) (w 0x155c0e585428adb 0x172414c85b8958b 0x1a7e34f835295ab 0x2bae2a180330709)) (q (w 0x2c8e2a58b218a82 0x1052592c3810a91 0xc6c40b4b278056 0x2c044f94b2985f6) (w 0x2b82596c3c71657 0x2b6a50ac7d9142a 0x179416e4adb951a 0xec42ba4ae18b76))) (q (q (w 0x1ae4594890303fe 0x1b7c374873d0d06 0x108c26984f90dce 0x20545708287105e) (w 0x39c24c836314ee 0x175440989f314ce 0x126c40d88270ada 0x20941b08b2d1616)) (q (w 0x2a8440b46b99056 0x299c07382df05c6 0x209c2ea881313e6 0x1ba434a876d02e6) (w 0x108c24d84f90dce 0x20bc595881b1616 0x131426684e90f26 0xd8435c881f0792)))) (q (q (q (w 0x1ae6410882b104a 0xc02373c5e505b5 0x1ae456e473d821e 0x7d42ac46b9904e) (w 0x2ca62df85f695c3 0x2cae2e482990b75 0x12ea596c5bf0be5 0x1a841a94b2f821e)) (q (w 0x2cc61e484c48d43 0x2c32599c5030b6d 0x53a586c16f0302 0x191e34c80cb0c8e) (w 0x2cd620289d909f9 0x13fa362c6c506a5 0x2bec00749db93b6 0x1b5a59bc7d90952))) (q (q (w 0x2cdc58246d78dd2 0x243c36846b98d72 0xf342b846d18676 0x2c160dc82d8921f) (w 0x2cde18182370435 0x1ae259cc37d0925 0x299c0074ae995d2 0x16dc2ed85431642)) (q (w 0x2ba41b083c70fb2 0x1ae42868571104a 0x19c0a646b98ada 0x2ba61b184068fb3) (w 0x259a59dc2e9067d 0x664287496783e6 0xa8e0cb82a28a1f 0x172a0ebc19303ad))))) (q (q (q (q (w 0x66428945cb8a4a 0xa860cb82a08a27 0x87210dc1950435 0x64c0ed421d832a) (w 0xa7e0cb829e83b7 0x164a2acc5210ab1 0x148c2c845938a46 0x25be0cb896e8b23)) (q (w 0x2cda10fc195043d 0x6341074197832e 0xdbe1a0836e841f 0xf021e1c3430785) (w 0xd0c1df43c18686 0x8460c68210877f 0x17122a9c5190aa5 0x63c14a45c58a3a))) (q (q (w 0xa4e0c78292852b 0x111a2c5c51b0b15 0x6341064447868a 0x7060c581c0841b) (w 0xdaa1b6c34106d9 0x644284436b8682 0x141e0c885068a13 0x19ca0c8c1910a15)) (q (w 0x654557450b831e 0x288e0c68a228ce7 0x2aaa54cc3431531 0x69c0074aab868a) (w 0x1816302800a834f 0x2a303c6070015 0x180400545ff8bfe 0x2e301800a8c03)))) (q (q (q (w 0x2fa00fc613003d 0x19240d140bf8c42 0x184e32581a28c07 0x68a310c64d0345) (w 0x19440d146498c9e 0xd4e34e83528347 0x17621cec6ad0739 0x1ca42ec464b8e4a)) (q (w 0x176639185d88c9b 0x18b231cc7350c71 0x1cac00f462d8e56 0x2fe39580be803f) (w 0x186a1cec72b0739 0x1ba431d461b8e2e 0x187e34c861e8c77 0x1a92317c6990c5d))) (q (q (w 0x1cb432a464f8e5a 0x1956396865c8ca3 0x1bba2ecc72d0bb1 0x1cbc30c465d8e5e) (w 0x197e397865e8c33 0x17fa34cc72f0d61 0x1cbc30945ff8e5e 0xd4e39783528c27)) (q (w 0x1882300c7270c01 0x1c9c34f46218e4e 0x2e386800a8d3b 0x185a324c70d0c91) (w 0x1b7431a46178dba 0x1a7e36e86a88c6b 0x1812352c6dd0d69 0x1b7435046058dba)))))))) (q (q (q (q (q (q (q (w 0x189e34586268d43 0x199232dc68b0cb5 0x1a2c34446658d16 0x181e34586068d13) (w 0x3a0c9c193001d 0x66400741a98352 0x6560ca800e8333 0x3a345c7e9001d)) (q (w 0x1ed400746a98ff6 0x1ac6400800e8d5b 0x3a35ac80d001d 0x1e4400746dd9012) (w 0x1bbe402800e8dd3 0x6da007c745001d 0xd1c284400d801a 0x141e1a38506836f))) (q (q (w 0x6da0c8c3470321 0x145c28341b78a2e 0x64628b81908a0f 0x2a7a284c51f0a25) (w 0x75414f451382ba 0x1c5e4ee86ba8e1b 0x25ba391c1051605 0x1a142fa472585aa)) (q (w 0x940ec468585fa 0x1c9e0068960804b 0x872394c02901dd 0x1cae188830d046e) (w 0x1672396c2f90acd 0x19d2397c33d0c16 0x6e416f47358c0a 0x1e461e28b0e8e8b)))) (q (q (q (w 0x16f23dac46d1505 0x5323f4c5b908de 0x200620487fb93c2 0x1eda402c0fd02a9) (w 0xf442074809829a 0x2a0e36984bc901b 0x181a54fc1ff1611 0x2abe0a780db01ae)) (q (w 0xcf2581c3250c11 0x12ea584c90113de 0x136408285f9133a 0xd9450f4b0f8642) (w 0x3840cc436586d2 0x26064c085f886d3 0x2cde18d860b0679 0x2cca556c4d91559))) (q (q (w 0x29145524b338876 0x16642818b22967b 0x275c380870f154a 0x16f2591c57d0d76) (w 0x181c3794b3f8a06 0xc4c2fc4b41836e 0x2d1600689f29687 0x53a5a3c43b0b75)) (q (w 0x6e42a34b499276 0x1fec2024b4b8a96 0x1fea5a6c0670ff7 0x2cfa5a7c067084e) (w 0x24c259fc2870876 0x47440a4931850e 0x2a8419d87930636 0x2d4e1c1849896a3))))) (q (q (q (q (w 0x12d25aac4451531 0xee43084b578e2e 0x173c40e4b598afa 0x2d7636984b896b7) (w 0xcea5afc5cd104d 0x1eda5b0c14b1216 0x8ec2c94b638296 0x2d9e2b8857916cb)) (q (w 0x64a5b4c0cb092d 0xa1c4a74b6b8056 0x2db635086fa929f 0x55a5b7c3cb0991) (w 0x2bec4f94b7180ea 0x2c462618b1096e7 0x268e2c485871345 0x16625bac9bb0be9))) (q (q (w 0x3f42644b778afa 0xec42624b798762 0x2d9e1e58b6696f7 0x167a5bec43b0929) (w 0x12e25bfc33f0c16 0x12625c0c10309b2 0x20945a24b83805a 0x2e160bc89a6968b)) (q (w 0x12d2362c6c5088d 0xdba5c3c43b0772 0x260c27c4b898032 0x2e3621d84b49717) (w 0x10ec2b883b10969 0xcea5c7c6b90a1a 0x26ec2f94b9182fe 0xd8c21d84929727)))) (q (q (q (w 0x162a5cac903096a 0x10ec25c458b8e12 0x15025ccc0fd172f 0xd544874b9b86ee) (w 0xe0c0ea8548973b 0x10145c48402973f 0x14345ce8b8e9713 0x2ec5a04b9d895e)) (q (w 0x12d42b180450032 0x27fc20184050976 0x13e436f89d71322 0xd445c44b418772) (w 0x17fc36386a7088e 0x11400c80bb0016 0x100c20284bb096a 0x13e436f89d71322))) (q (q (w 0x2e8e28685709743 0xf761ee83d90805 0x20941b0844d0d71 0x100c02483c2974b) (w 0x39c5a94049880e 0x2dce2278b7296a7 0x2e925d3c6090df9 0x25f427d4ba58792)) (q (w 0x261427d4ba98bee 0x24741d584929757 0x164a5d6c6b906ee 0x15e42b6823b06aa) (w 0x15225d7c50d1746 0x14344f981d506f6 0x15241d185429763 0x2ed608e830c9767)))))) (q (q (q (q (q (w 0x243a5c2c3191709 0x2ede2868ba307d2 0xa825dcc383092d 0x2eee188830f0572) (w 0x26aa5dec98d0295 0x2efe26385bb01fa 0x205c0ba8b09102d 0x20a20bac7470f26)) (q (w 0x161c2cc4b098afa 0x2df25e1c41d1783 0x27745c04bc58196 0xa7416c4bc78c7e) (w 0x2f165e284b89793 0x1c825aecb5d0295 0xb8c19d4bcb8c12 0x13a42738360979b))) (q (q (w 0x15e41fa8b64979f 0x173c4164b658ae2 0x1884330820e97a3 0x2f560718bb897a7) (w 0x7545ebc5e70a8d 0x3944f983831772 0x2f663db85d11026 0x2d7a5edc0e3092d)) (q (w 0x54a5ecc82d17b2 0x7544f94bdd942a 0x20725f0c54717bf 0x1eda5eccbd117b2) (w 0x2f760ad881d17ba 0x1abe02486af1379 0x154a1bcc379092d 0x25f42fc4b6d96da)))) (q (q (q (w 0x2f8e271832109fa 0x150c2a0803303ad 0xb7c15b82a297cb 0x3840ea8be785c2) (w 0x2fae24d84fe97d3 0x1e4a5f6c4231055 0x8341c58be3179e 0x1bf433083bd0aa6)) (q (w 0x18243108aa50aca 0x7a411485c30b46 0x16642ce85f30bf2 0x1f5c41188250afa) (w 0x1b944fc86df13fe 0x133427e86e11376 0xddc255849697df 0x125c0308ae897e3))) (q (q (w 0x12a41b04ae982b2 0x163c10d4bf38956 0x15025fac5710af2 0x15545cd4bf78aaa) (w 0x2fe60738bb89737 0x2ff64098bfb93e6 0x2ffe40e882d0ba2 0x2d442a38bdf14f5)) (q (w 0x131426486970916 0x2fcc49083c90dd6 0x20745ff849b0bce 0x205c211816f0b9e) (w 0x208441688251056 0x29ee417881f17b2 0x2ffe26d849d09f1 0x30062a083a11641))))) (q (q (q (q (w 0x29ee4168a7b16bd 0x241623983ef1209 0x173c2e88bfd1039 0x840464bfd905a) (w 0xcf413480a9015a 0x205c0c2817513de 0xfdc274876d02d2 0x1bac40e869717e6)) (q (w 0x126c48284f90b9e 0x20b41fe882517fa 0x20ac21184cd028a 0x29ec4168b5f1042) (w 0x1312010c81f17b2 0xc6c19d408d88a6 0xe5c0f48b6c82eb 0xcf2229c5990b3a))) (q (q (w 0x2dec5694a7b8636 0x2db624d83630916 0x20742cc854b0a82 0x13fc37285cf13f2) (w 0x15f456884230936 0x14244168bfd1056 0x20b45af882f1052 0x845ec8821103e)) (q (w 0x2b445f7882a97fb 0x20a4416852717da 0x2ff44168b5f105e 0x2f64410881f0042) (w 0x2b4601780e88043 0x29ea5ecc2a10615 0x8325f7c8171202 0x15025fec6030caa)))) (q (q (q (w 0x2e645744c038a96 0x52a5ccc0e5092a 0xd8c4814bc5978a 0x2fec4134c058926) (w 0x20b42e888130b9a 0x2e625e8cbd1103a 0x12e25ccc9d71322 0x167a5fdc2ff132a)) (q (w 0x27fc5524b37966e 0x2d562208b54980f 0x3e407a82ad018d 0x3943db8103028e) (w 0x3945b141478196 0x14ec16f4b638196 0x26f41c881469813 0x17ec24c85f70c4a))) (q (q (w 0x169422084450016 0xd8c00c80450876 0x100c2028abb096a 0x18bc4eb89911376) (w 0x13e437586df0dc2 0x134c3eb88191046 0x174440985cf103a 0xe720a3c49b105a)) (q (w 0x188401b83670aa2 0x83c33086010d3a 0x17dc1808589063a 0x11142d784b30be6) (w 0x206441185a50882 0xde1dd83b90fae 0x24041b3c31b134d 0x54c5ee8183102e))))))) (q (q (q (q (q (q (w 0x43c3c987b701ca 0xdc25c80fd020a 0x2fcc1ea85d11026 0x173c40e876d104a) (w 0x1bac30786e3105a 0x1b844dd86df1322 0x126c01084d309f2 0x14fc2b8403797a2)) (q (w 0x2d8c2bd82df0932 0x10ec2d284b30be6 0x174440985cf103a 0xa5c5a2439d8762) (w 0x2a3416f82db0396 0x15ec5a14441842e 0x3f42208575061e 0x5fc40a839d0972))) (q (q (w 0x17ac4158817006e 0x1b7c4c886eb1276 0x126c27c86e11376 0x51c1dc88290762) (w 0x134c2e8881317da 0x20745f983d50eda 0x2f44412882d0b9e 0x264c25d40218042)) (q (w 0x51e2f68c08806f 0x2d7c4108021105d 0x122c35c4021905a 0x247428683a11802) (w 0x12ce37385b8873b 0x1b7c1d889910969 0x108c2da84f90ae2 0x134c2f5882b05b6)))) (q (q (q (w 0x15b42ea88130936 0x12ac35c848d0876 0xe7441385d3103a 0x2b3c1fe80210bce) (w 0x174c40e84ab0d72 0xff42f3839d104e 0x24427e439d8042 0x27e437084050b3e)) (q (w 0x27741f683e70d7a 0x108c1d8890f0daa 0x20ac5d7856d171e 0x12bc1fe850d0aaa) (w 0x2462a5882f09a6 0x154635c83a30925 0x43c40a829d1631 0x26445cc87b7178a))) (q (q (w 0x13f437586df1276 0x20ac40b842315c6 0x134c1ce80210bd2 0x209c2ea8813105e) (w 0x209c56e80210122 0x17da048c0210122 0x85c18545af9426 0xc6c40a8625853a)) (q (w 0x5fc2d786e38626 0xbcc40b8b450eda 0x2f3416d45af85c6 0xa741868a8d0626) (w 0x2f1407e810f102a 0x26440108b990f6e 0xddc2b68b9c8dcf 0x204c2ea8827123a))))) (q (q (q (q (w 0x1a5c49d89910dce 0x2b8c27e86eb0dbe 0x2b1a373c02107fa 0x15ec4dd86e50e1e) (w 0x243c35d86bd13ae 0x2c841d883551206 0x24742868baf06c6 0x1b9c40e85d3104e)) (q (w 0x24441588170846 0x841fe84af09a6 0x1542048c82f073a 0x2e945d74551889e) (w 0x20742e988270aaa 0x2b6c41345518aa2 0x1b9e2278bad092a 0x209c2868bdf0a85))) (q (q (w 0x20742eb85d31026 0x24440f85510dce 0x84410882f073a 0x108c2be8b068123) (w 0x20645f68ba0873b 0x154601085a10fae 0x13e42948c070dbd 0xd9a509c423073a)) (q (w 0xc6c3684ac782fe 0x1544509882a8da3 0x126c41483b908f6 0x15f45a0455189a6) (w 0x174c41584d30846 0x20644178551103a 0x208401085a10fae 0x154624d80911052)))) (q (q (q (w 0x264448184830969 0x108c27c86df13ae 0x284e53f84fc8907 0x2b6e4eb89911729) (w 0x108c57184fd0dbe 0x20a41dc882b102e 0x240a56ec82f09a6 0x120c23f847d16ae)) (q (w 0x134c56e881d1056 0x154441483b9105e 0x154a241c0911042 0x149c2a8c5c506a2) (w 0x184c287871d0df2 0xad411485b70c92 0x17cc2fc81e90b7e 0x1b844fc89bb0b3a))) (q (q (w 0x15f41ce84f90dca 0x52a56ec5a10846 0x2b744154ae381a2 0x126c41487d71046) (w 0x2c1e4178021089e 0xe762a5839d1055 0x27bc40a829d1769 0x2a7c2fc4b198636)) (q (w 0x1b844ff89bb0aca 0x2b7427c85b50dbe 0x205c28184230afa 0x20bc1ce8c011056) (w 0x20a41fe87d71046 0x174c413849b0042 0x120c40f8b07103a 0x12621cec8210122)))))) (q (q (q (q (q (w 0x2db456b8a9f8196 0x2fb426380fd0936 0x1db408d87b702d2 0x2a92583c44f098e) (w 0x17842db850316f6 0x1a6e34d81b69683 0x27fc5a0846b0959 0x152c1d585990e1e)) (q (w 0x13342718793160e 0x84241881f073a 0x20a42be88210846 0x260c3824b418122) (w 0xd541ad84ac9687 0x13fa5abc3cf095b 0x2f7c16c4b6d82fe 0x17ac6008b570b6a))) (q (q (w 0x175c40983fd1682 0x2c1c40e85d3104e 0xe7426684e30f26 0x20840488483103e) (w 0xe76417882b0042 0x2db2583c3ef06c1 0x2d063b688170942 0x15f42cc87191306)) (q (w 0x2d5e2a5882b0846 0x20545b6c29d0619 0xcec5a883130636 0x205c375817f0d2e) (w 0x841718b410eda 0x240c1b18be09683 0xf3c1d883551646 0x108c41483fd098a)))) (q (q (q (w 0x240c1da84529647 0x127423f89d713f2 0x17cc56e87310e6e 0x20644118b23099a) (w 0x209c2eb88130fae 0x15f4211881d0ba6 0x27ca1dac5bf1052 0x16c4590854106f6)) (q (w 0x108c5a085ef076a 0x204c5ab882707fa 0x2dcc40e85d30bae 0x20ac414882f0042) (w 0x244241881f073a 0x108c5bb40219042 0x172414d85ba8123 0xed622885b6873b))) (q (q (w 0x2e6a229c29d1639 0x60c0aa44838a1a 0x1e4c591c07d15bb 0x3f408781050f6e) (w 0x2d941ad808c9683 0x26945af408d96ce 0x2d464128bf3078e 0x55a5abc37d0a81)) (q (w 0x1edc3a3807d142a 0x28560ad816902fa 0x206c5ad8b5716bd 0x1f40aa4b5f8042) (w 0x1edc3c987470236 0x56c0b4817302fa 0x29444044b7b8eda 0x110440a480980c2))))) (q (q (q (q (w 0x1db44808575158e 0x2d441e3843107e2 0x209c409850917e6 0x17342e88b5f103a) (w 0x8440d88250b9e 0x20ac40b849b105a 0x20842f385eb105e 0x1db650a876c8883)) (q (w 0x125a50ac23b0435 0x13f2499c37f1266 0x1db440d4ac78eda 0x2d7e03c89f296a3) (w 0x27ca5cac93313e5 0x2c3658684150702 0x2325ccc2e30bdd 0x11045e8408d8796))) (q (q (w 0x2e6e07e88088883 0x13225ceca7f0b39 0x1db440e4ba1979e 0xf2c5cd84c8974b) (w 0x24bc58884c89737 0xac4f94b118796 0x18225dac37d082a 0x53a5e2c27504ee)) (q (w 0x15b45c74bcd81ba 0xa9c285456d8906 0x113c25586b8971f 0xbc42d746e78dce) (w 0x205414e8a8d05b6 0x16be41785f70636 0xb640fa848d0bdd 0xa7422985bb05b6)))) (q (q (q (w 0xbf45b18a58951b 0x20545f78b410636 0x1a5c010881b151a 0x296640b860f1276) (w 0xbcc19d86e31689 0x16fc52c82e305e2 0x175440b88130b5e 0x1b9c40f856d104e)) (q (w 0x1a5c220882f1042 0x26ec36f89910dd6 0x15b456746e38dc2 0x1db4371456d975a) (w 0x8440d882b1042 0x10ec5d886b88dc7 0xec41e5881f096a 0x175c4138813175e))) (q (q (w 0x1b8c40e86b98ba6 0x264422080211036 0xec420946e38dbe 0x13ec0108b508edb) (w 0x205a546c8210dc6 0x20742e98827161a 0x13e420c84fb151a 0x8440d88210dc6)) (q (w 0x2a9459984b48dc7 0x1bf43908550951b 0x16740f482290c12 0x207a2a8c2b50b32) (w 0xec45f98a8d078a 0x154420c89a5172a 0x1f5c41188250a4e 0x1b7c4ff89910b42))))))))) (q (q (q (q (q (q (q (q (w 0x16fc2fc86e513f2 0x15f437089bb0be6 0x3945288158959f 0x2afc07e810f0f6e) (w 0x113c14e881f102a 0x16dc2dc88130876 0x2b3c413850f0baa 0x1b844dd85f30b7e)) (q (w 0x104a3dbc8290afa 0x2a3654683b116be 0x2a3440f8b19102d 0x204c20c842d0e8e) (w 0x20742e985d70aa2 0x206c3eb88230f6e 0x27fc4c885a10042 0x16fc37289f90dbe))) (q (q (w 0x26ec2fc83130be6 0x20bc414857d0dc2 0x27bc56588148f6f 0x10b43a388170636) (w 0x1f5c41185270aa2 0x26ec2fc85f30b42 0x1b944fc857d0dc2 0x174c5d24747905e)) (q (w 0x206c3db8747104e 0x17123a3c8290042 0x13ea38fc6a10e3e 0x2084371874715ca) (w 0x29a2371c82b0882 0xf2c5d7474787d2 0x2e5420c8ac68f6f 0x20a24f7caff102b)))) (q (q (q (w 0x1b7c4c88acf0ada 0xad4214871e8adb 0x15f42fc85f30aa2 0x206441186b91052) (w 0x1684010881b0fae 0x1b7c4c8882f1056 0x1b844dd86e513f2 0x15b440e849f093a)) (q (w 0x206c41785271056 0x8440d89ef0042 0x2f2c2e245518936 0xc8c19282770adb) (w 0x2964171833b067e 0x205c2d785bf08c6 0x20bc2d087d71046 0x1b844dd86eb0d2e))) (q (q (w 0x204c57285d3103a 0x15b235cc8270baa 0xad4231854f0452 0x17e42f985990b3a) (w 0x208c35c88290afa 0x209c41785a10fae 0x1b844dd86e513f2 0xb8c15a833a8d73)) (q (w 0x16fc2318a590e3e 0x1a5c2d088191046 0x174c40e85d51026 0x2c223ebc817104e) (w 0x205c3eb85f30b5e 0x2b9435c83930852 0x1b844dd86eb105e 0x174c40e85d51026))))) (q (q (q (q (w 0x118c38f45af904e 0x15f459642b5856a 0x113c414850f0b6e 0x20742d7881f0dce) (w 0x209c417882b0ba6 0x208422086e30aa2 0x103a2d7c6e11376 0x112c57346b98746)) (q (w 0x17e415a85f28dcf 0xa744958a76856b 0x174c40a881c8faf 0x15442d788270936) (w 0x110441080211036 0xf1c48a44418dc6 0x103e1e3840e8aa3 0x1baa2d7cb290769))) (q (q (w 0xdc440646e3922e 0x20361f48a7286e3 0x20562cc8a7f09fd 0x15242a58bb50832) (w 0x158a411c37d16ae 0x24ec5cd43bf877e 0x13fc1bf86eb082e 0x2c441e5841913e6)) (q (w 0x1104269881f099a 0x2456010881b1042 0x17342be8823104d 0x206c48a88290a12) (w 0x20ac41688210042 0x14445fa8b669047 0xdfc20b80291772 0xf2c26489f3023a)))) (q (q (q (w 0x152401789f2922b 0x1734413837d092e 0x208c24d89150a12 0x207c2718793099a) (w 0x2084220882f09a6 0x1e4e41680211036 0x2d6a411c381082d 0x15a23c9c82d0f26)) (q (w 0xf145f9420b8416 0x20945b9844f098a 0x1e4c010881b099a 0x110441784d3103e) (w 0x1edc57849159042 0x207c3c980211036 0x2084220882f09a6 0x2c923dbc915103a))) (q (q (w 0x24ae4f9891783aa 0x15541ba81d50a8d 0xf14226836113e6 0xdd641284c9098e) (w 0x260c4048a1709fd 0x206c38387051276 0x2ac440448258042 0xec457e84170832)) (q (w 0x27cc1c08825154a 0x24ac281837501fa 0x174c2eb88271026 0x20bc269881f099a) (w 0x8440d88210882 0x20ac48a881d0f26 0x151a1bac7b71052 0xdd23c9c1d50702)))))) (q (q (q (q (q (w 0x208448a881d15e6 0x1ede235845486eb 0x75a404c37317ed 0x29fc2cf482583de) (w 0x20a621684ef104f 0x20bc2698b7b103d 0x11041ba80211036 0x258418640219042)) (q (w 0x11064ca82fe86eb 0x13ba40dc28705b1 0x13fa410c42d173a 0x1f40ab482b904e) (w 0x24560ff8564905f 0x12e2495c3ed00b9 0xbc0c949ef820a 0x9940e9850e93e7))) (q (q (w 0x38c0ac4a178432 0x29ce1bf849694b3 0xdfc42185d31071 0x204a546c4150702) (w 0x2b1e134827104ca 0x211a565c17f0edd 0xc3c4184acf8846 0x134c4254ae58626)) (q (w 0xd9a579c9a715e3 0x2aa4579436789a6 0x2bfe567883695e7 0x8ac1f08465055d) (w 0x8ae099813103ca 0x15ec2be85751089 0xcf453d8ae4855f 0x11940ff825088cb)))) (q (q (q (w 0x211a232c6971366 0x132441d4ae584e6 0x13f41d884cd09a6 0x119436086eb080a) (w 0x20f40a9815b1066 0x101c23f84fe88cb 0x2c3636086eb1613 0x20c419381190f29)) (q (w 0x2c3434b8a7b067a 0x20f423288331596 0x20f42128ae51096 0x1d441b88130e92) (w 0x18401480830102 0x9c442344658fba 0x2be62718af89623 0x2c6619384e3134d))) (q (q (w 0x2112594c3270f29 0x2c444d34b2d8432 0x1e54419832709c6 0x17344214b118306) (w 0x193c29a836e9667 0xab40f083910c06 0x94c04a8407044a 0x275c19e833f04a2)) (q (w 0x1b7c34b89b30c3e 0x1f6c56584ff0dd6 0x20cc5728425107e 0x125c41b87490936) (w 0xa40418075005a 0x18441e87dd0022 0x276a1c8c4651072 0x125424c849b06c6))))) (q (q (q (q (w 0x2b2e10c831088cb 0x1f725a0c279108d 0xe461c888130102 0x23c1c8818902ad) (w 0x134c4c38a7a968b 0x2d045adc84b16a3 0x20f4419883b1062 0x56c5a2811b0232)) (q (w 0x6525a0c39102ae 0x204c1318265005e 0x15e2572c26915ca 0x2b343ca4b458a1a) (w 0x212c41d89a709c6 0x5fc2508af31552 0x20e40a88391107a 0x2aa63ee876f01c6))) (q (q (w 0x13544d383271095 0x20f40b888390942 0x46408f87951076 0x1dbc0718aa91062) (w 0x105c41b4aa98fba 0x2aa6554883295e7 0x2bce1d883b915e5 0x105420b843107a1)) (q (w 0x2dce26a883c96c7 0xe44563cac7108d 0x2e560178b7b9066 0x1f725cdc3210bf1) (w 0x98a554caa9172a 0x9c440982ff03fe 0x9a407e860f108e 0x60c3ca88310632)))) (q (q (q (w 0xe4455481571066 0x138c4254b958e92 0x17e25d2c4fd173b 0x211c425859509c6) (w 0x1e544188319107a 0x2aa40ab88330306 0x2e5439d87490722 0x1e540ad883d174a)) (q (w 0xe4455481570306 0x47c5ca86eb0e92 0x125c2358936972b 0x204a5d6ca7106fe) (w 0x2d8c42382711482 0xcc5634b6384d2 0x2b1e1c8883316c6 0x26444228af30975))) (q (q (w 0x2e9413186df0432 0x211c13884231026 0x49456388370066 0x9a4419815b01fa) (w 0x2dec0c1879516e6 0x55c41e8b951076 0x1f743a483911552 0x12e44c98ba4958f)) (q (w 0x211c41b843b0846 0x128441c8bad092a 0x1dbc07e88410936 0x2dcc0ad883d0fba) (w 0x2aa40ab81830f2a 0xaba579c7490722 0xabe409857d165a 0x212c1938b110bf2))))))) (q (q (q (q (q (q (w 0x26ec25d83b1108e 0x13ec36f86e11322 0x12bc5b9812515e6 0x20cc0c1879501fa) (w 0x55c0ad8749107a 0x2bfa579c3911552 0x260c5d28419151a 0x20c418c833d0d2a)) (q (w 0x1e54579883b023e 0x20cc3ee8ac70306 0x55c0ad8749107a 0x211a546c3911552) (w 0x2d045464aa9885a 0x2aa60a88a8d1552 0x47c3ca8b851061 0x2a340ab8ae5159a))) (q (q (w 0x14c0d14ac78722 0x3d417582ed018e 0xe4311809701f2 0xeec54c86050bf6) (w 0xec420b8837084a 0x2afc25d8443087a 0x18bc4c88ac71076 0x13ec37586df0c3e)) (q (w 0x3f441f87db106a 0x445468ae50196 0x38c41c84a10062 0x2aa40ab87dd0ede) (w 0x14e57880398722 0x20ec5668b9d0f29 0xe44554803900a6 0x29ea01cc83d1066)))) (q (q (q (w 0x5ec419405395da 0xe654680390ede 0x152c2a385d31085 0x9e4018802f0b3e) (w 0x1b944fc842d1066 0x12840aa815b09de 0x56407188390ede 0xeee42383910072)) (q (w 0xc420c841515fd 0x10f61c8803902b2 0x20cc27183270c19 0x60c3ca802f16f6) (w 0x56c21e83bb0e92 0xe40ac80e302aa 0xe641e884b0722 0xcf41c8c60b14c1))) (q (q (w 0xe601c87dc8777 0x10f6083810b0c0d 0x17da221c3230675 0x1836191833b0562) (w 0x188e135826d0c05 0x28be18d8a2f14f5 0x99a546c07f04c5 0x2a660e985490ade)) (q (w 0x2aa6084810d0c09 0x2b1e27e8993096d 0x2b9618a82eb0675 0x2bb6135826d0345) (w 0x2bc618782b90621 0x96601582591049 0x300a412c00d0fb9 0x11ac2db4af38a06))))) (q (q (q (q (w 0x1dc132447588ea 0x2cb6069876e9623 0x13e25a0c219061d 0x11d201bc10f006e) (w 0x11ac2284b638a1a 0x2dee05e850a96e7 0x99a54ac5a11529 0x17d210fc265043e)) (q (w 0x150a5c2c4ff12fa 0x21c20a4b95838e 0x2e964c984b4973b 0xfac1e64baf89f6) (w 0x27642024bb18ae6 0x2096420882493b3 0x29405481f90079 0xa6c2e485b88153))) (q (q (w 0x55c016849683f3 0x2f2e0e3825e976b 0x2f46131802b04bd 0xd825eec1030299) (w 0x17ac24b437386e6 0x1e42084bdf85be 0x1e420a4be186fe 0x6e41294bed86fe)) (q (w 0x2fd64f9849697df 0x94a5fbc02912c1 0x81c4a246718ce2 0xae4198494594c2) (w 0x1edc24b4c01847a 0x301e07187f89807 0x132c264846d160d 0x16dc15e829e960f)))) (q (q (q (w 0x281c20a4c098b7a 0x25e64bc8414940f 0x302e1bf8a7114ea 0x16f2606c44f0b79) (w 0x303e22785b7057a 0x16f2608c2251441 0x303e2278c0f053e 0x29ea609c2e90eed)) (q (w 0xb7a1c8c2790722 0x64c1334c1583a2 0x38c6054c17832a 0x7d40eb4c0b810e) (w 0x1dea60cc5410a92 0x290c41e4c1b82fe 0x29c423584969487 0x19fc17d446b86fe))) (q (q (w 0x15e450a85708cff 0x30761d58546942b 0x2c1a60fc37d0a91 0xe7e20b8413073e) (w 0x3062583c37706c1 0xa8c16d4c2186fa 0x2f9c0ec81ad03e2 0x298453f85009847)) (q (w 0x3096139874a8a03 0x235a613c57b0ae9 0x30a628f852116ae 0x2ae2615c2711675) (w 0x25e61be8a6312f2 0x151a496c92d049d 0x27401f4c2d86fa 0x12540168a5a807f)))))) (q (q (q (q (q (w 0x90c2c9409d8932 0x308c0158be694b7 0xac0168548985f 0xdde1bb84969863) (w 0xdc2619c313144d 0x29ea1b8c35512d2 0x3844bf496984de 0x30de0188548986b)) (q (w 0x562613c1ff184d 0x10643b64c39986a 0x1c560ff87148edb 0xb7c16c80e112c1) (w 0x30f60418a009877 0xfae2b983eb0af1 0x21ac61fc5d310e5 0x1a403987429883))) (q (q (w 0x1f0403287509887 0x17544194c439886 0x175444d4c4590e6 0x17544654c47906e) (w 0x109c2cf4c49907a 0x211c2ea88ea9897 0x20562118814989b 0x276621189d909fd)) (q (w 0x1d32627c3270f45 0x5b643787bd02da 0x174c628c5d51071 0x22b42eb884298a7) (w 0x27240ab4c5398a6 0x25540b487c502a6 0x54a4e4c15b0ef6 0x1ec40b487d50232)))) (q (q (q (w 0x272426984d50f16 0x108c27c84ff02b6 0x1f04080879c9393 0x4043d64c5590a2) (w 0x13ea62bc8610fa2 0x3444f84c5989c6 0x20ec2eb88a498b7 0x26d64da88b498bb)) (q (w 0x212a62fc5d311d5 0x318e4778c618baa 0x31963dc85d50f99 0x21a2633c4230809) (w 0x174c4534c6984e2 0x317e62f88b098d7 0xfac2bc84c30799 0x296c1874c6d8612))) (q (q (w 0x1ef252dc3eb0ae6 0x296a637c86900e6 0x31b62dc85b718da 0x31c610686050cc5) (w 0x31ce471800d0d69 0x31d642d800d0fc1 0x97a63bc11f0621 0x84c5b5c26316d6)) (q (w 0x1f2c00686ac98f3 0x298449c840498f7 0x343f24c7d8772 0x3206438821318ff) (w 0x1f9263fc87118fd 0x2ecc1c24c838102 0xeb41d28546990b 0xeb62868548874b))))) (q (q (q (q (w 0xc2a643c50d0a85 0x7c412f4c89857e 0xd8c2a44c8b83ee 0x99c10a821e991b) (w 0x84c524830e991f 0x322615b8c889493 0x3246212842d113d 0x324e26984d50f61)) (q (w 0x16da509ca130b3d 0x6da64ac4950bca 0x100a64bc6090de6 0xee42024c998772) (w 0x20403d800e9937 0x299c0198c02993b 0x38c0408158993f 0x328e08f81951943))) (q (q (w 0xb82652c0e5138d 0x38c0ca4ca7839e 0x32ae2698abe9953 0x32b60728075138d) (w 0x324c3d084e31189 0x5545fb830c9927 0x32be2a5854297ef 0x27f25a3c5bf168d)) (q (w 0x140c2b249fd9926 0x32ce2be87ce9963 0x32d624a8afb01d1 0x32de61881d304c9) (w 0x1ab265cc1c51621 0x1dc12e4cbb80ee 0x32f613e81c504bb 0x32fe014802f04c9)))) (q (q (q (w 0x10da660c23b18f5 0x13f221ac43506aa 0xba43b344378846 0x17443dc4cc38f72) (w 0x1d9a663c7d3198b 0x174c3e14cc982fe 0x33362eb87b89997 0x12ea667c5cd0f99)) (q (w 0x4742634cd18772 0x7040d0829299a7 0x2e430286590cea 0x94417d82ff002e) (w 0x1a3448f867d049e 0xbfa149c2070672 0x247c33e8251008a 0xce4149868d0cb3))) (q (q (w 0x81c32c4293840e 0x335610385648cb3 0x1d9a66bc4d30f89 0x247266cc78d02e6) (w 0x1ab266dc3ab0742 0x155c2a14cdd8702 0x33861c186ac99bf 0x338e1b083c908a1)) (q (w 0x3302672c37b0d59 0x2c841f58ba30aae 0x3384672836119c6 0x171c66e850d0f96) (w 0x155c58f4cc18b92 0x1ab258fc50d18f6 0xa7a671c5430066 0x178c356803105be)))))))) (q (q (q (q (q (q (q (w 0x2c7c10b8ce30a7a 0x171c3e5836107d6 0x339428685bd0b92 0xa64666453d9982) (w 0xb7a2f1c50d0b72 0x16e414f8b1f8bd2 0x31b2660c50d1642 0x178c63d8cc1042e)) (q (w 0xcc0188b210aae 0x33843e186ad06f6 0x14f666e850d0a7a 0x7e410d81d30d59) (w 0x7d411d8c7b0bc7 0x14f448e850d0a92 0x15240d885e298db 0x1ab22f1c53d0a1a))) (q (q (w 0x2fd457a470d8e1a 0x15542f083610792 0x1f2c38685b90fd2 0x31ec10b8c6d1746) (w 0x14342a481f50bc6 0x15222f0c53d123a 0x17842de470d8e1a 0x178c63d82170e1a)) (q (w 0x2474286854903ea 0x1b9c4d845e18a7a 0x14f448e855506c2 0x1f2c28685e107d6) (w 0x178c14e870c8bc7 0x6c42aa83610fd2 0x14f448e87cb0b26 0x14342f083eb0ae6)))) (q (q (q (w 0x17861e584128a7b 0x25822f1c07f0825 0x1c3613282d900ee 0x224257ac3b911e9) (w 0x1e12636c7770942 0x234263dc8cd0942 0x271a660c7890942 0xb62666c0e51942)) (q (w 0x14f43e94cdd8546 0x1d9a671c7cd19c3 0x7d413240d581aa 0xf4448341f583f6) (w 0x574571490786aa 0x133426389fc95c7 0xd4c00381c099cb 0x154c37b86f90ca2))) (q (q (w 0x1f1a003c51903c6 0x25764ae87430302 0x20da673c1ff0ae9 0x2cb441c4ce980e6) (w 0x33ae21184fe965b 0x2b82676c48d16e5 0x1fc5af4ae18a42 0x30d60728c3496bf)) (q (w 0x329a0b6c95d02d9 0x258c61c495d81ce 0x1b161a286c49873 0x31c238fc51d0e3d) (w 0x5e458c4c71831a 0x1e461aa87909633 0x2e0a4d1c51b1345 0x73c5f34b838052))))) (q (q (q (q (w 0x24742868aea994f 0xe7e1e5839e95d7 0x2c3a677c98309f5 0x10ec52e4cf18772) (w 0x33d601482de99e7 0x33de37089bb14ad 0x33e614c81a718fd 0xe2267dc57d0ac9)) (q (w 0x46c4364389920e 0x33f60b98798920f 0x154a10dc21b0ae5 0x73c0c94ba7974e) (w 0x38460b4cff9876 0x1d5c21388949a03 0x34160428a289a07 0x164a683c29905b1))) (q (q (w 0x1522684c57307d6 0x15f44104c85990a 0x34361dc84bc9a17 0x97a687c3b90ad1) (w 0xc40754d11842a 0x147c00681989a27 0x345e14b87269a2b 0x22822e5c46f0b95)) (q (w 0x2ff268cc761084e 0x19243434bfd844a 0x11c423782c09a37 0x15641d486b888df) (w 0x156622785b68753 0x10da35cc44f15f5 0x33c3034cf799ee 0x347e08e84c89a3b)))) (q (q (q (w 0x1bfe52b86ff14c1 0xc44187832d1a2d 0x348e03b82669a43 0xb6a692c29d0615) (w 0x349e14e8bc9005e 0xbc0e48d1705b5 0x34ae5e286a29a53 0x125424c83a114d1)) (q (w 0x34b64ae86ac94d3 0x143c697c3830a8d 0x34ce0bf8abe9a63 0x99a67ac02b19e9) (w 0x8fc2b94d35839e 0xa5c16c4d379a12 0x34ee0e882d89a73 0xb6c16f81cb1a2d))) (q (q (w 0x12e45a385f69a7b 0x34fe2e787c2968f 0x35063e9853d0f9d 0x34526a1c0e51829) (w 0x1daa6a2c2f105e6 0x3843b54d4781c6 0x1e04006876a9a93 0x352e243814e8f03)) (q (w 0x1fb26a6c00d0329 0x21226a7c899001a 0x173445e4b339666 0x354e2e6885c9aa3) (w 0x355644a83b9116d 0x23a26abc535080d 0x17444124d598b9a 0x35761dc8a969ab7)))))) (q (q (q (q (q (w 0x22826afc1ff04bd 0x17544764d6180d2 0x1de2599cb330ba2 0x22b26b1c0dd01a2) (w 0x17543c14d658baa 0x35a62ea88bc9acf 0x35ae2e685d11085 0x20f26b6c5d11075)) (q (w 0x343fc4d6f8ba2 0x5dc0b9873e9ae3 0x414087878c9ae7 0x1eec06988529aeb) (w 0x358c5964d778ee2 0x211464d8836965b 0x9444a589569ac7 0x35c64648d709af3))) (q (q (w 0x1ac24e0c9c104a1 0x10126bdc8d7001a 0x159a4c4c2511312 0x1946bc4d7d8762) (w 0x35fe2e788909af3 0x131a677ccef0cdd 0x29a62278a8f14d2 0xeae1d183ab11f9)) (q (w 0x11dc35c89610b75 0x297c1d583610e8e 0xeae22784c7151e 0x360621b80731249) (w 0x30426c1c0730811 0x3616129824f008e 0x93a6c3c5df1585 0x299c49e4d8983fe)))) (q (q (q (w 0x54a6c5c44f1706 0xcf26c6c1550052 0x59c3be4d8f84e2 0xba40b3833a9b23) (w 0x2f4669b8bd09b27 0x16fc30485890be9 0x140c0c885b90de6 0xbf4025820e9b2b)) (q (w 0xfe42c9420f85f6 0x14bc0f1855287f3 0x366603988949b2f 0x27c26cdc07312ed) (w 0x22ca6cec26f00ca 0x21da6cfc5d10bae 0x21d26d0ca551202 0x33526d1c8f512ca))) (q (q (w 0xa742dd4da58afa 0x36a622084ba9b4f 0x35e20e2c1c504c9 0x14cc5154dab840e) (w 0xa74429831b05f6 0x27cc16d4a2b850e 0x28ac2dc85df05b2 0x22c413888b50a06)) (q (w 0x15e44574a2b90d6 0xec428181ff0ac2 0x15845158c508ac3 0x22443c88b668ac3) (w 0x1e4645884190846 0x28ae2b883cb1121 0x2292628c4db0d41 0xc8c5814dad8796))))) (q (q (q (q (w 0x86469b8b6a9607 0x36be18d88531a6f 0x2fde08c8bf702a5 0x35f25e0c4291781) (w 0x98c2098d7d83fe 0x2f143904db180fe 0x1f0c5fb879e9b67 0xc4c0ad816f02f2)) (q (w 0x182c19cc339067e 0xce44294db58b36 0x11642d7433992ca 0x10ac45286a109a6) (w 0x1bc42cf8bc10f22 0x173445981910a52 0x140c454887f0636 0x22d443588a70a4e))) (q (q (w 0x1a3c4dd88af1162 0x84222cc69313f2 0x162412785af808e 0x167c2ce852b04a6) (w 0x10ec54988388a57 0x229426984b50baa 0x1bcc332852b0f22 0x27dc2d085610322)) (q (w 0x11644298d37103a 0x1a4c48f899113f2 0x229c29385030d1a 0x116645788b1116a) (w 0x22d4295ca1d14f5 0x1e4655d8dac8ac3 0x36de5e489f31281 0x214c2ea89f71072)))) (q (q (q (w 0x116419c82e30ac2 0x116645a886b114e 0x165445280491455 0x15862fa84d30af6) (w 0x2f1410782ab0bee 0x1bc437986a50cca 0x64429485311782 0x275c2e689bb13f2)) (q (w 0x1a3434786930cfa 0x9d445387ef1152 0x207469b88531b5e 0x21ac458845904e2) (w 0x28ae45a8503115e 0x1cc45e085610c19 0x1a0433e89f90d7a 0x2f1415382b1041e))) (q (q (w 0x1bc437986a50cca 0x173429485310322 0x28744298a2b0676 0x9d440e8daf1a6e) (w 0x22a4457845904e2 0x21ac45385030fde 0x295a0c8c8b1116a 0x1a3418d8a7b09ea)) (q (w 0x11663878a610e62 0x36c413d827d0fe1 0x1a964f98bc88ac3 0x287453d8db710a5) (w 0x1c6c34b833905c6 0x175429488390b36 0x22d42be886b114e 0x64428288b31162))))))) (q (q (q (q (q (q (w 0x136c158871e9457 0x295c2fa833b09be 0x136c3514db98afa 0x10646d84dbb89be) (w 0x2442cc8dbd9122 0x1a3434989ff13f2 0x36cc2e24dbf8afa 0x13f42fa84db0562)) (q (w 0x1c6438889831376 0x27fc6d84db38b32 0x108c6dc88910e62 0xcec6d984190856) (w 0x15f43f788a910fe 0x9e43a98dbf143a 0x36c61348271103a 0x214c6d9cd871b6d))) (q (q (w 0x14a441c8db10636 0x14144598a2b0baa 0x21ac45385030322 0x34220c8c8b1116a) (w 0xbec282c22103fe 0x16bc1294a2b841e 0x137c62845af849e 0x1fc410a857298a3)) (q (w 0x7746e0c57b1b73 0x16fc2e48d950bea 0x22cc32585b90512 0x22c451582870b5a) (w 0x22bc28187ef1152 0x141c37986650cba 0x26ec346867d0322 0xbea144c81d0d1e)))) (q (q (q (w 0x140c2d685a31472 0x1a3c4dd868d0cfa 0x7fc0d88d089457 0x16e414382fb053e) (w 0x6e46c485729473 0x176c2fa85430af6 0x192c1618a390b7e 0x26ec1448a2b1166)) (q (w 0x1a34347891f0cfa 0x197445788ad0a06 0x28ae42981910a0e 0x14aa33fc67f049d) (w 0x229c429831b1456 0x6e466f87f08a57 0x16242b985af042e 0x22bc45685030af6))) (q (q (w 0x64428386f30cca 0x3142515c8b105ee 0x1de26cac59d0856 0xc8c192860905da) (w 0x1fbc4548339067a 0xa5c5824dc3943a 0x162451585af05e2 0x17442d188390bea)) (q (w 0x64428386f30cca 0x34dc40e88b105ee 0x17e2582c503115e 0x22cc0fc8a2b1b2a) (w 0x22c469b881d160a 0x22bc28188a910fe 0x2c160c885070de2 0x20e451585e91a71))))) (q (q (q (q (w 0x6e40dd8db50a86 0x18242d781e103c6 0x34dc1918325103a 0x26ec4fc8b051162) (w 0x1a343478693123e 0x229c29582f71b86 0x22b428187ef1152 0x141c3798665115e)) (q (w 0x9c440e41bb8322 0x22c2295c8b11a6e 0x6ec18d828904e2 0x7442d08cdc8513) (w 0xb8c17288390c96 0x20741528a1d0676 0x229c4588271178a 0x28ae45687ef1152))) (q (q (w 0x14ac429831b0512 0x141c379865d0376 0x6ee0c88503115e 0x25fa144c1d31649) (w 0x2e9a283cc15197e 0x29842cd842b03d6 0x15f43f788a90672 0x10dc6de84fc8a57)) (q (w 0x94400b81c0960b 0x10ac34d4b25849e 0x298426f84db0b46 0x26ec4fc8a570bea) (w 0x34e619e868f0d26 0x644454887f143a 0x1a6a6cac1bb0afa 0x137c26d85a3072e)))) (q (q (q (w 0x165c52b85f509fe 0x1a546df89bb1306 0x644454887f0d1e 0x325a34dc2690afa) (w 0x13fa158c5a30562 0x325e2158599072e 0x325c6dd83531455 0x260c58284df09b6)) (q (w 0x1cdc39c89ff13f2 0xcec15885f50e62 0x9e413b87530d36 0x28746ca826904ea) (w 0x1fbc454887f114e 0x6ec458857d0322 0x1932515c8530636 0x16b416580b90c0e))) (q (q (w 0x93c17d82ff002e 0x247c33e865912b6 0x1fbc43f88a708b2 0x81c138831b0322) (w 0x214c515881d0376 0x7e46cf45ad9162 0x1d4c36d85611072 0x108c216854b1122)) (q (w 0x27e4530859b0832 0x140c346869313fe 0x229c2be8191115a 0xb9c56188388ac3) (w 0x16fc2d182b11166 0x64428187ef1152 0x13246be830e8563 0x133426988a5023a)))))) (q (q (q (q (q (w 0x27fc4dd82b10be6 0xce4295870f0e22 0xc943cf85610b47 0x36541898323064e) (w 0x22c42be8191114e 0x1de22b0c5ad0376 0x325c62881a305d6 0x27fc4fc8983160a)) (q (w 0x17d439887370e72 0x21fc34d833b0562 0x6ec2be87ef1152 0x287413b827504d2) (w 0x158413c8753114e 0xb62158c8b10b5a 0x74434dcd170bd2 0x174441c8ac50db6))) (q (q (w 0x2f1410986f3036e 0x9a4158832316d6 0x1fbc45588a90ac2 0x22c40c888ad0a06) (w 0x15f469c42b18b5a 0x15041c0897e8ac3 0x166c211854b1122 0x140c34989f914c2)) (q (w 0x168c2be8191115a 0xc8c19383250f3e 0x229c50e85610626 0x15f40c888a910fe) (w 0x207413885ad0376 0x64645a88b10562 0x25820ddcb2d0f85 0x152416f82d90062)))) (q (q (q (w 0x93c28285ae8563 0x6460c8886a8a0b 0xac22b0c1191645 0xac636d81d10bd2) (w 0x172416c81c30fe1 0xbec14385b90bbe 0x25fa2d1c1ff042a 0x27dc2d1c5a317a2)) (q (w 0x1a3433e82b1115a 0x34dc6d78853067a 0x16b64538a1d116a 0x293a515c96105b1) (w 0x134c26f84db0846 0x2984564804f149f 0x27e4552856514ae 0x1a3c34989ff1376))) (q (q (w 0x15f418d8a7b08b2 0x214c6d989f69593 0x22bc15888ad1592 0x229c45a8a1d0b5a) (w 0x21ac0c888a910fe 0x15ec0e38db88563 0x176c2e485f50a86 0x367c4568a390b7e)) (q (w 0x1a3c33e89bb0baa 0x36bc429833d0d1a 0x287445a88391a6e 0x325c52745ad914e) (w 0x13c2edca5714c2 0x15944dd89f91306 0x1a3c3498695154a 0xc6c22c8a7b13fe))))) (q (q (q (w 0x229c0c888a910fe 0x176a22cc8b50afa 0x1a544dd89f91306 0x15f419e868f0d26) (w 0x152c0e985428bb7 0x2ff41738db512c2 0x176c18983230616 0x2a942b2804f03fe)) (q (w 0x6443f788a910fe 0x214c2be8a1d0492 0xb941928ba6949f 0xcf464b859b05ce) (w 0x1a5c4c1870f0672 0x293c383870513fe 0x28743f788a90a4e 0x22bc22c8d650afa))) (q (w 0x229c45a8a1d0b5a 0xac643582b11072 0x1cc0878dad1121 0x3f40308c390f86) (w 0x16b618d8a2f144e 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,31738066279019207557824551),(5,14794586003383372562438),(6,1026919682631073927),(7,9664774160),(15,127242025229758921382625287),(16,1425454),(18,1035923583082487945),(27,240188176272918691969226989599),(28,12215115830),(30,13356040329),(31,941362284558819465),(36,827043686533867342118183862342),(41,309517654212968340240143351840),(70,8929282601847367581903),(72,111225787599529900205940815),(78,8486470663288824971407),(84,7674741838959682371724),(95,127242468005662085500534803),(106,711616573571579927),(163,8597223194671707512982),(182,10604380193),(186,11806479192865622130720),(200,14362107990),(201,1368198),(202,1400966),(203,103915862737067),(204,1859718),(209,14905419600110310195234),(210,1384582),(211,1417350),(212,1482886),(219,194621209362531),(221,963870386419318807),(223,11142297321521979711530),(224,10847144912192706764806),(226,792729753027199111),(235,819750800968704134),(236,1035923583082487942),(237,1035927981128999046),(250,128104850071694),(252,133605830910133),(261,13355924648406880313355),(262,10994520702001000833034),(263,777516413555760094553181634604),(264,10994736881380184383498),(269,8707921672960638042284),(270,128654538801323),(271,1053944579131490446),(277,212523165492200682788326650029407069528578917757329434),(300,100067437764751),(302,6494042137350181625991),(320,11879694480),(321,34156139261147557071765518),(324,1040455772629491847),(326,16616688732438838669006218255830958086),(327,11585073225236054728730),(329,1271288134118283426971757827006145081196797986),(330,11289920815357093109778),(335,102266796671155),(336,133053122248883),(337,133053390684339),(343,500184299868538469886584078382),(344,8338892187851826053168),(346,63140865383266934065693321275441217602),(363,828762947891413043),(412,792346307286115673470891655216),(425,14499591248083033849922),(434,16617114724944771795730637837180223498),(435,309514329630174497402702397472),(436,124806851977367),(437,12027664488512367419398),(438,12027736546106405347334),(439,12027736550504451858438),(440,8634058129426230091926),(441,8523422699330979070151),(442,103366643630214),(443,1040450275608436886),(444,972895730502123655),(452,579425459663930110100766834822),(456,309519165923712737481087778833),(462,133604757168309),(463,8670996655768945770638),(466,127007083249801),(467,977394931881607310),(468,1049465170907709608),(469,8966167083895043580058),(470,1094503917571063974),(474,9003105606939157643476),(477,309519165923712737481155018784),(479,7343049349592778218679346689310730),(480,12175328513094859710474),(481,12175328519691929477130),(487,8634067138824709456076),(494,1504253408134668358),(501,129207784546474),(508,15906209933),(519,1058460275534569670),(537,1026937277300465809),(538,14027440272),(539,12987016787981905813536),(542,123615100291544634567647238),(544,1562782060006162458),(545,11806479192865420779552),(547,12470512451469814947858),(553,73450729886136926427529384),(556,529872492916537448010896244768),(562,532377691032703401500782886926),(565,968391031765778567),(567,7859263338288086687922),(570,133605831155925),(577,1094503917571203273),(598,14564376781),(601,8966135552647921811606),(626,2028478672963555933725056765018140),(630,14832844956),(631,12987016787981636993041),(640,2535581007247682056356713288040480),(642,6126025583598948862770140057821222),(643,69823362117971331090079830),(644,16242262243),(645,282280554095039643588122443794),(647,15705358563),(648,16242229475),(649,26296350451642499535708185),(661,33618106069145009582322096114794204290354862489644),(670,1094503917570736158),(680,1058459725644046478),(681,1621353597059530792),(684,1099011914909573335),(688,932347937874485393),(694,289712427268365146958739079202),(709,14610325769466728251436),(710,2515288693821595292415957181939756),(712,15906717868),(713,15906472108),(721,52177128041991766036355120541561487419),(726,2620628876266304925965884201131082175868125216),(727,747805852612901954708832616486),(738,1675403390463148084),(741,134706416476340),(748,1751962934055714870),(749,1393950400318465135298120220238428231199621130),(752,1058466322915647630),(753,936862535503962257),(765,14351864145614343323654),(766,1860046026913169450),(767,14499438098204019736582),(768,14647012050793696149510),(769,14315123789751604543522),(770,14942159955973048975366),(771,15089733908562725388294),(772,15089887040847405711394),(773,3023169),(774,114859759342597481028821024),(775,3547451),(776,37782916774058281973399612),(777,14499591230488700059682),(779,3318025),(780,3219725),(781,3481873),(782,3514641),(783,3547409),(784,14647165183078376472610),(785,117269494144196338226946082),(786,8966176069101918019757),(787,3350805),(790,3449113),(791,3547417),(794,3318043),(796,3416349),(797,3514653),(798,3023135),(802,3514655),(803,1950141653927059470),(804,14794739135668052885538),(805,1765473732937826358),(806,1837531326975754294),(807,3187015),(808,3186983),(809,133606032556210),(810,3186987),(812,124825538748690652589318155),(813,3350823),(814,3219811),(815,3219755),(818,3350827),(819,1860013037537509390),(822,3481903),(824,34155991687194967395319822),(825,127005338460327),(827,3383607),(828,3547447),(830,3383611),(831,18136064235226508149735462),(834,37783211994004011390222362),(836,3350845),(837,1097795),(843,3547457),(844,3219787),(845,70428341550123508158496934),(846,14647165200672710262850),(847,3318087),(848,14942313105852063088706),(849,15052993570294320398402),(850,1094477526137757847),(852,1097829),(854,10604298270),(855,454634856505781752285016908601761049657410),(856,15436136550),(858,16241442930),(860,1094495120471548039),(862,3481935),(863,3514703),(866,282280555275775397087943393298),(869,3383639),(870,3449175),(872,12802603372845937917984),(873,2842911),(875,3514715),(877,1044962122311065775),(878,1097840),(881,1589806406348177440),(883,133605831139541),(884,10470080540),(886,824256049930616982),(887,15704572010),(890,3383655),(895,37783101309053563100954672),(896,3416427),(897,32342381650910976496230442),(902,6789226074625692450961),(906,1360181105307025455),(907,2842959),(911,35365286459720864111280180),(913,11585118278274758623261),(914,102266997989527),(915,1026919683100868776),(916,117659959222415),(917,1053945129088696474),(918,109411771653769707727052827),(919,34156139261156903793066016),(921,10551929453568162258970),(922,11326598117525976858630),(926,11584965138294637936671),(930,101167351906343),(931,1026942225639629000),(949,1097752),(950,113808983597131),(960,98967590600728),(968,57493877713855375860888194889378512922),(969,1044962121035997319),(986,133605831188693),(987,133055538471123),(1003,73450729886136376067539078),(1004,10551893412126692425745),(1006,12214911030),(1008,12483346490),(1010,1097792),(1012,133605831123122),(1014,13825523790),(1016,963869287847886934),(1018,14630830170),(1020,1097824),(1021,24181431311140196295327758),(1022,1876102),(1024,23879015370781403396653070),(1026,87971601694747),(1028,127008761307337),(1030,1026942225236975816),(1032,98967590600828),(1034,34156139369260888915304480),(1037,101167352037427),(1040,34156139337730741036646417),(1041,1040445326933213319),(1042,819754099772031030),(1043,1589832797848731696),(1044,34155991763778151360233489),(1045,34155991763778153507848224),(1047,932333094467453073),(1150,1094495120471548102),(1151,13429788191944845393964),(1152,95667176218673),(1153,12322934001327489499206),(1154,125359158403281),(1155,716158662817300544),(1156,3383583),(1157,2629919),(1158,1445673074652561430),(1159,8707921672962785788108),(1160,1292568831210160160),(1161,10551947470165694996502),(1162,1630397080600928354),(1163,1040455772629557383),(1164,1292568830941724704),(1165,837722313356206107),(1166,1094503917638443206),(1167,3383599),(1168,12986944725439260139551),(1169,2892063),(1170,1589788262728384526),(1171,1035907085978312785),(1172,711647912471961630),(1173,111611974123661),(1174,1445681871819456550),(1175,1058466873409683663),(1176,100615380738099),(1177,972895730972352647),(1178,1026940026280878283),(1179,8412692695292820635790),(1180,3023183),(1181,3547423),(1182,1058448728514674830),(1183,103366643630123),(1184,1094477526137757846),(1185,74055672631994579234283722),(1186,309519165923712734181814820878),(1187,11806425149669892284448),(1188,981870488190722141),(1189,2482463),(1190,702623118883528763),(1191,101167351095319),(1192,100617260548135),(1193,126456320155706),(1194,12987016787981636935697),(1195,10551947470165694996494),(1196,86441775180659589822799886),(1197,11142315338119512449038),(1198,968374537145409671),(1199,1044962120431952007),(1200,1466502),(1201,968374535870169230),(1202,11806479192865622130736),(1203,13423141001),(1204,96718677547955175890878481),(1205,1364608281359892494),(1206,10551974489564368805902),(1207,102266998014131),(1208,2629947),(1209,7490080713748104462364),(1210,1445681871819423758),(1211,14508844000472858901004302),(1212,8523422700980246069390),(1213,19647258394216945615552526),(1214,3121505),(1215,14362394710),(1216,1292601819780579388),(1217,3514721),(1218,2892097),(1219,1445708812874547232),(1220,24181431311148993462222862),(1221,24181431293134594952708110),(1222,1292586425543950368),(1223,3121473),(1224,3383643),(1225,2892123),(1226,2842939),(1227,3416379),(1228,2580767),(1229,707150362641645626),(1230,3121499),(1231,1873550777474744352),(1232,1097852),(1233,2535581007851665260734022372622370),(1234,1040449725382910154),(1235,29319845722916825407553568),(1236,116561924391046),(1237,1414228693312036890),(1238,8486326530506415587462),(1239,14362787904),(1240,117659959279646),(1241,3547439),(1242,14362787964),(1243,1040432131183337622),(1244,2892119),(1245,3416445),(1246,14315123807345938333762),(1247,16309330098),(1248,1589797059895312398),(1249,1589797059895279630),(1250,986391133402873998),(1251,12282151046),(1252,871575681013834596459400069199),(1253,1062978718233223343),(1254,16242098240),(1255,12214599767),(1256,1094504467595583658),(1257,19647258394225192422604814),(1258,1040432131049119886),(1259,3383631),(1260,34155733468823776722681870),(1261,29319698112943135964528654),(1262,3416411),(1263,968388282987126926),(1264,2744607),(1265,24181431293125797785813006),(1266,1044962120432017583),(1267,1040432130981970062),(1268,85766269542459),(1269,8486340029205837258813),(1270,8929061886975671803965),(1271,12765561280206010277917),(1272,19647110820264355939139598),(1273,1368215),(1274,981870487116439579),(1275,16242098279),(1276,3481969),(1277,1914091971019407408),(1278,14631010397),(1279,3383659),(1280,1040445877024571527),(1281,11806208971939372072977),(1282,19647110820272602746191886),(1283,8634058125027915120782),(1284,1053962173465280654),(1285,3023211),(1286,34156139382775536758947882),(1287,2974017),(1288,1053962723422486682),(1289,34155991763780352531103776),(1290,1058470170803519662),(1291,68613440138143526198296711),(1292,102816753819802),(1293,19647258443769736931311642),(1294,963823652343128097),(1295,2028448957264014187361744988487686),(1296,2028404384168011861222355525255174),(1297,2170465435547780508135207559380998),(1298,963817603619823671),(1299,19647258394225192691040270),(1300,936862532081139847),(1301,101167352037510),(1302,1418669620776599584),(1304,6863008486290155315225),(1305,990912328639144095),(1306,932333094467453063),(1307,129207784259693),(1308,6369280803736710307912736110510139),(1309,1058466322848465038),(1310,1508768004556062768),(1311,96218408665131),(1312,1058448728581857422),(1313,100062001111097),(1314,3481963),(1315,1418692713071067178),(1316,842269349196808334),(1317,96218677321870),(1318,13355929156954310008879),(1320,113810124955694),(1321,95667175825457),(1322,79169199677487),(1323,14020088508102268911676),(1324,968361341394993287),(1325,1058470169796755610),(1326,8486470663288824971398),(1327,1094495120404332698),(1328,13577366650333239574576),(1329,1040449725315760270),(1330,702630265642000443),(1331,118211594215559),(1332,8966144560948835467414),(1333,936862535503962271),(1334,87420771614784),(1335,99517681959056),(1336,968389382498336903),(1337,972895730904776839),(1338,932356186829086879),(1339,1094477526070509718),(1340,1094477526070542490),(1341,11806479192865622065184),(1342,977398780709625990),(1343,3023201),(1344,1094495120471548054),(1345,1292583126337929242),(1346,1094498968963555482),(1347,118211594494102),(1348,6715263390866586460175),(1349,8154384215269987958920),(1350,932341891634380945),(1351,120410617782426),(1352,10551929440923711389721),(1353,1094498968359362743),(1354,124807925784691),(1355,27808651491856696322809878),(1356,71032915212461105579409543),(1357,127007620407462),(1358,1292566082363932698),(1359,118211594469399),(1360,11806479192865420607517),(1361,34155733486843123370377230),(1362,13356005721448725102666),(1363,12986944727638752886807),(1364,122407096840658888262115334),(1365,2028466291749516060052333485178886),(1366,104576695564619044209549341),(1367,8296213655892576140887563882840074),(1368,1292586425275514912),(1369,29319698112917294823981070),(1370,10551803340134145040406),(1371,68916704768358342830153928),(1372,1040449725517127830),(1373,12765709902292852490266),(1374,1562802403186245664),(1375,29319845736440270149648410),(1376,986402131606118542),(1377,1099011914909311159),(1378,127008761110697),(1379,240188176272891670371462545434),(1381,1058448728716075162),(1382,986376289995956366),(1383,819708463931842614),(1384,100066766602391),(1385,29319698112943136233275424),(1386,133605830877365),(1387,29319698112917294823981078),(1388,13577312604388730871887),(1389,8377170021389043374715695199281226),(1390,716158662750642318),(1391,1873550777474809888),(1392,128108541313191),(1393,10551785325185745502233),(1394,11806208973589042167833),(1395,133605831123154),(1396,827009236169709322316370542671),(1397,73450914556265487358607560),(1398,122105197422654854925770786),(1399,1585381974309830688),(1400,102816485294234),(1401,127006881423459),(1402,1053910488633172043),(1403,1589788262728417302),(1404,37782510927659966457446429),(1405,118761685926023),(1406,114363102478471),(1407,927841585306673206),(1408,968389382498762887),(1409,123617277192009961460531234),(1411,8523422700980582056135),(1412,871610736541905742518072639502),(1413,8486475169637500305608),(1414,130567567578587403869487118),(1415,4612172457219889520669),(1416,792729752825897095),(1417,240187873930747283524966146070),(1418,1562802403186180128),(1419,109413756493959),(1420,4612122915974116933661),(1421,13577312604388260962352),(1422,8486331036855090659496),(1423,128105386918038),(1424,8560329705974331457736),(1426,747804643539490373091471999016),(1427,936862535235461255),(1428,6715317473095985897526),(1429,133604757135541),(1430,117659958239255),(1431,12765561280205473407007),(1432,1058466873409683661),(1433,16242229430),(1434,29319845686895725909377038),(1435,309519165813032273038830600224),(1436,1040450275608510671),(1437,11806208971389683367961),(1438,15680295474736128606282),(1439,133597307232307),(1440,1058449279075868826),(1441,2974049),(1442,1094503917571096746),(1443,7708172377343631389729685710012442),(1444,1950076232918024206),(1445,127006881423399),(1446,24181431311140196295327761),(1447,34155069322960886986653713),(1448,309514329630138468605683433504),(1449,1040449725516931207),(1450,2332724719933924086383570313297926),(1451,1044962122311327951),(1452,309519165923766794971811274812),(1453,3691638735738239548982752413351968),(1454,27808651527870649867649046),(1455,113809185431598),(1456,19647258430245742634549270),(1457,1094503917571219669),(1458,129207784677578),(1459,1058470171944542412),(1460,118761685827607),(1461,11812593834),(1462,1094478076094898330),(1463,1058466873409659034),(1464,720663361621205127),(1465,119861331804371),(1466,1878069771875745852),(1467,13577366650333239771216),(1468,120960976511003),(1469,282280555164959807612756787240),(1470,118761685434451),(1471,34155991687204313848217632),(1472,12765709898993713274909),(1473,118211594018951),(1474,309520072655047510439846445088),(1475,12766097217358431739983),(1476,827042477460455760500823244872),(1477,1932097572630626384),(1478,1558361475721683018),(1479,282280554205729115229634494482),(1480,11806353092076122865689),(1481,1878069771875745884),(1482,1044962122311000233),(1483,1558361475721682970),(1484,134155989614649),(1485,14020088505352482938909),(1486,936862535235526815),(1487,1040455773166428295),(1488,8412701696994047139994),(1489,1094504467595583690),(1490,1589821252104241226),(1491,259998239548003133278107533346),(1492,37783211944482009621430304),(1493,1445708812874612768),(1494,8412683685340961161351),(1495,29319845736440270149992480),(1496,8670987648019868508330),(1497,127008761258150),(1498,7969961801734012715143),(1499,73450951463264434129682638),(1500,1040450275608019079),(1501,1089973926376063130),(1502,29319845686869884500394006),(1503,777500098112323837167787278395),(1504,13577366650333038387277),(1505,13577366650333038239821),(1506,123616834470152191827386402),(1507,10588994098295986184221),(1508,1094477526137757862),(1509,1040428282691272873),(1510,10551929453568162258958),(1511,1026942225773822109),(1513,2150183021712667094620374800023562),(1514,1040450275608092807),(1515,127008157253798),(1516,8929070911221921120426),(1517,972895730300870791),(1518,10551947455322220896270),(1519,968382783818088598),(1520,7933036814230610911367),(1521,37782916796570231252451357),(1522,8560329705972183711912),(1523,1089973376687325334),(1524,8929264565456209174663),(1525,1585386372356243488),(1526,968388282986668167),(1527,1360178899908419598),(1528,127008023060630),(1529,125358889951436),(1530,118761685827751),(1531,846779545021571229),(1532,1040450275608289415),(1533,27808651527886044909617178),(1535,12987070831177098764368),(1536,103915862761628),(1537,8929206034605851328662),(1538,827009236169938983353821290570),(1539,118208171532384),(1540,1094498968359354550),(1541,8412683685342639022215),(1542,1094498968963571890),(1543,8966135553749580988598),(1544,16616688737389691836617105506075492358),(1545,927784408554348599),(1546,1040432681274695830),(1547,11745214598),(1548,8523413684433464967302),(1549,981838051121045537),(1550,1040450824424702118),(1551,1040455773166624934),(1552,69823804979453883109982342),(1553,73148498426729119146492038),(1554,6862837375892594237487),(1555,129206173147179),(1556,125908511481958),(1557,96718234826095207838384153),(1558,1044962121573064870),(1559,73148498426729119146492047),(1560,127008760782983),(1561,57124143269719434202447886),(1562,100615985487958),(1563,1040455769877831815),(1564,824246153319137366),(1565,101167352037535),(1566,1040445877024710791),(1567,15435751488),(1568,15436791872),(1569,927828394320977935),(1570,15436529728),(1571,126457663111246),(1572,15436529760),(1573,13577312602188029493265),(1574,15436529776),(1575,702630267789516861),(1576,122408351372412926619615298),(1577,15436791990),(1578,7600896314770914394139),(1579,837756402579406875),(1580,12987070831177165439005),(1581,160949132097932079029763121166),(1582,119861130215514),(1583,15436791920),(1584,12214829159),(1585,15436529788),(1586,126456052301854),(1587,12322934001327489499150),(1588,927803650880184367),(1589,14362140768),(1590,963883576465236046),(1591,927828388952268815),(1592,163425616307353245215308726278),(1593,1089970077414260850),(1594,837768498281513018),(1595,986391134678106271),(1596,102816149790893),(1597,128649974718551),(1598,309519165923762285324668370958),(1599,98967590600768),(1600,6899893027719043416128),(1601,96217938911296),(1602,8523413693231168536710),(1603,1094503917638443174),(1604,102816753819818),(1605,101716571013289),(1606,127008760971335),(1607,837765749569536142),(1608,113256207884305),(1609,119857237205085),(1610,8966135551550222180502),(1611,111234162421339913628229664),(1612,12322906976431257542726),(1613,12322906976431257542670),(1614,96217938911248),(1615,8929206034602898145415),(1616,968370137823658119),(1617,8080642281020750913695),(1618,118209782210694),(1619,8929061901823173116039),(1620,118208976904343),(1621,37782510941183411468107802),(1622,968374535870095503),(1623,127008760971369),(1624,1630427866926506026),(1625,8633787863964255625246),(1626,972895731106365598),(1627,1040455770549117063),(1628,792729753027223687),(1629,788216805940387870),(1630,788223404620783751),(1631,96768768532615),(1632,133048558100567),(1633,819741997962567710),(1634,100066162270238),(1635,133053122068510),(1636,711622071800832030),(1637,117658348216350),(1638,968374536943952026),(1639,126454441336862),(1640,12765628834750780792858),(1641,990912328639144093),(1642,13355929156955920621615),(1643,8043492053604476100638),(1644,711654509541335070),(1645,1094503917571219657),(1646,8929061902373466046630),(1647,127008760996006),(1648,1058472916629209118),(1649,1058432781501906974),(1650,115459191160925),(1651,129758144315435),(1652,7600878243190485016591),(1653,12987016787981637378080),(1654,119861331779735),(1655,1364644019581943840),(1656,37782916841612276182507549),(1657,8486470661086043488339),(1658,101167351849095),(1659,309519165923789313519502458912),(1660,8965941876972216959040),(1661,13356005721448725102634),(1662,702614872478982169),(1663,101167352111263),(1664,824254949747777678),(1665,927820695659610193),(1666,936862533691826311),(1667,1094475876803190950),(1668,129207784276138),(1669,309519165923789311318398599185),(1670,12765628834200420999194),(1671,13355924648408021327914),(1672,1058442681200779430),(1673,117661100130455),(1674,124806650757288),(1675,8412557571359201657000),(1676,8929151952371149840465),(1677,11695686131284848214050),(1678,1012654900665982928595003260938),(1679,990912328102273181),(1680,68915671624569631903293594),(1681,788223404419457159),(1682,1094478076094898346),(1683,1094477526137757831),(1684,68915671629080378624761991),(1685,18777373889419200718953653516160606242),(1686,7932924208295196213278),(1687,1044962121572728967),(1688,8634121186418619629703),(1689,240188176272918693068134367257),(1690,824254950485901447),(1691,129207784399023),(1693,1040432681274720431),(1694,69823878640316744065187990),(1695,117658348314654),(1696,1040418382992457758),(1697,8523364137141049614495),(1698,124806986391724),(1699,118208171532312),(1700,100615985487896),(1701,10551929462364255281166),(1702,1026919682631098536),(1703,927840490828922958),(1704,126458467868762),(1705,126456320385082),(1706,981897975645864011),(1707,12322888955985366671374),(1708,128658296430698),(1709,819754099772031091),(1710,264946977058585753522872246294),(1711,96768768655403),(1712,8929151935873978343439),(1713,827014676003959742973000204302),(1715,15435489304),(1716,126458467663927),(1717,15436529779),(1718,119858982183002),(1719,12214755424),(1720,98967590600800),(1721,79171347030045),(1722,711654509138894875),(1723,963872585442344983),(1724,225322920576877649162462814225),(1725,1035926881885814886),(1727,117661569540174),(1728,279803768724178316658479456278),(1729,12322780866295170981919),(1730,3367548648892260790728930442054176270729756678),(1731,1094498966815842487),(1732,1360181098931675174),(1733,73450914497709894297575559),(1734,87971601793159),(1735,11806425149670160719904),(1736,52780920479775),(1737,11806208974138932191257),(1739,197919140020263),(1740,927794302950825999),(1741,23878056036510077672480790),(1742,19647110815760756311769105),(1743,16242098231),(1744,95667175694383),(1745,11806970107764993884208),(1746,109412398870107956040917039),(1747,1099011913835569335),(1748,27808651491857247890653210),(1749,264946673646399610962649014289),(1752,291302477584231965642934744574133545697329),(1755,133603213639863),(1757,123315045737123898500644930),(1760,581900130668954163450116677718),(1761,1012731674096779702034655354928)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2539082,get4 s2539082 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2539082 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x11742d280bb0d89 0x134c55d84b50bee 0x108c44883cb114a 0x26441d888a90856) (w 0x28be34789bb0d1a 0x152c29785431159 0x116c50f4a4f8372 0x2aec25a80450176)) (q (w 0x17c41e584fb114a 0x10ac2118a2f1122 0x94400b8a4f0b3e 0x26444fc8983049e) (w 0x1a343498695123e 0x161c3f788a910fe 0x15c41d8857303fe 0x2f244fb40178af6))) (q (q (w 0x247c1278b250372 0x128c4d14ac98586 0x2b2436f84fb094a 0x1de417686030ca2) (w 0xcf417183230be2 0x16b442980170672 0x16242b9857103fe 0x1fbc454887f0af6)) (q (w 0x16b64538a1d103a 0x17cc22e85a50e3d 0x28bc26984b50646 0x17842bc88a50762) (w 0x94c44881ff00c2 0x10642148423049e 0x166c2ce8c97149e 0x26444dd89f91306)))) (q (q (q (w 0x1a3c3498695123e 0x22922d2c87f0d1a 0xec407e811d1576 0x268e453857914b6) (w 0x78430186511591 0x26444d181ff049e 0xb8c3f788a9123e 0x17cc23184fa960b)) (q (w 0x10a40d18c510d42 0x325c2cd859d03d6 0x2c1436f870f0e62 0xc9c19288530f3e) (w 0xce419e8a7b0646 0x229c50e85ad0b4a 0x20743f788a910fe 0x5a2d2c2b110d6))) (q (q (w 0x93c1638339143a 0x229c2bd857303fe 0x36246844017923e 0x2f942a181ab0372) (w 0x1a5c50e833c8b5b 0x16b42a5859b0e36 0x229c40e891f002e 0x5e41c85d5115a)) (q (w 0x5c3468a250671 0x1fc200bc8a71072 0x16b44d18557042e 0x16b640e891f1322) (w 0x15042a1803312fd 0x268c10b87f10aae 0x1954282866913ba 0xce417382c70c06))))) (q (q (q (q (w 0x22b40fc85ad0d1a 0x214c3cf85d51b3e 0xc8c18d8327064a 0x1fbc45488a7002e) (w 0x5e41c88af103a 0x5a282c11d16dd 0xac443588af0b4a 0x15241c08890802f)) (q (w 0x229445681d50772 0x1e7c08e89f712fe 0xc4c193830f1a4a 0x159402781ff0bb6) (w 0x644454887f154a 0x287422c88530afa 0x7fc69245a5914e 0x293c5d3824f13ee))) (q (q (w 0x7ac1898323064a 0xce419e859b192e 0x1a5c4d989830e1e 0x1694383870513fe) (w 0x229c50e845910a6 0x21ac2be87ef1152 0x169600b82b1103a 0x30c41dc88231121)) (q (w 0x1e7c08e897f114a 0x176c1898327061e 0x13c42981ff143a 0x2a946d285650762) (w 0x15f40c888a910fe 0x14ac192833c8b5b 0x1c3c19c82e5143a 0x16b438389ff0d2e)))) (q (q (q (w 0x20e42ea88ad114e 0x207443580170b4a 0x194459240178562 0x5c45a42b18c06) (w 0xce6065814a802f 0x169649e80850331 0x1fc4f3856f0825 0x16b620c842d0ea6)) (q (w 0x138c45285050f3d 0x3ca282c4cd09a6 0x7b417080c70196 0xa1c145829103d6) (w 0x1b3c1078553094e 0xd4c33186fb0c4e 0x138c26d8c511b76 0x13f42c38589072e))) (q (q (w 0xc6c59b859d09fe 0x1a4c4fc86910c5a 0x31e53d86951306 0x3ce21185ad1121) (w 0x279411f85570d35 0x101c1d883631396 0x97c448806118ce 0x214c10c85a5127a)) (q (w 0x229c50e80f3018e 0x22cc4fb851103a2 0x19f445588a910fe 0x31e40e88af13ae) (w 0x17bc079c2151a89 0x22441e589430aea 0x126c26684db0d5e 0x1534296857b0b0e)))))) (q (q (q (q (q (w 0x13fc27e88a50a96 0x21fc5a88b370b3a 0x1a4c4fc88ad1152 0x287453d86951306) (w 0x7b6457850d114e 0x28bc44885e30ea5 0x10642148423085a 0xc6c53d81ed041f)) (q (w 0x7b645788a7143a 0x136c28286af1121 0x1534296858709a6 0x21fc2cf859d09fa) (w 0x83c145c8af1152 0x1a4c34a89f91306 0x8646928313067a 0x229c50e81ed10a6))) (q (q (w 0x275c063850d115a 0x22b2063c81d115e 0x7b62ea8d9f0a1a 0xf0c1e58b891121) (w 0x193c0ff82050aea 0x1a744de824f0d66 0x161c1cb84db000e 0x13fc27e88a50af6)) (q (w 0x21fc5a88b370b3a 0x22bc4eb891f1152 0x1a544c1869313f2 0x8164538a1d14f6) (w 0x2244107cafd0331 0x10642148423145e 0xc6c53d82050b4b 0x28744fb8839018e)))) (q (q (q (w 0x81645781ed114e 0x314400386630b5d 0x161c2c4839709b6 0x167c2ce84ff09fa) (w 0x1a4c34a89f91306 0x22441c680488b5b 0x134c26f85051b76 0x22a443f84ff09fa)) (q (w 0x8422f1c6b7115e 0x16bc56481c10002 0x188430186610ca2 0x1b944fc859f03d6) (w 0xc8c19282e30bc6 0x16b46e1833d067e 0x247c3f788a910fe 0x229c50e883913ae))) (q (q (w 0x18451345ad90a6 0x28bc2ba841303fe 0x108c44884290832 0x1c5420945e3914e) (w 0x3f43c846278aea 0x1a6e1d8856f061e 0x247c2f183130c4e 0x224420c8a1d1322)) (q (w 0x94a2f1c8a70846 0x104c2e08061000e 0x15ec2b5859b0be6 0x1a4c4dd89f90bc6) (w 0x27dc0f6891f0d1e 0x141421584290832 0x22cc45384231122 0xc4c34d820e8ad7))))) (q (q (q (q (w 0x108c448856b067a 0x81442985ad0832 0x26444fb88a7143a 0x22bc0f68839018e) (w 0x22441e58574840b 0x136c12786af03fe 0x1534296857b0b0e 0x167427e88a50a5e)) (q (w 0x22a443f8b51166e 0x27e445789d7123e 0x29ec34a89830d26 0x31c18d8a7b0b4a) (w 0x229c50e88ad1072 0x22bc0f682050a1a 0x27e44c1828a841f 0x662145c6930d2a))) (q (q (w 0x15ae19f82e31a4e 0x189c51783130d35 0x141427d82b50af6 0x10a421584231122) (w 0xa2c4dd89830832 0x214c2b5868f0d2a 0x22b44538a1d041e 0x31c10285a10a1a)) (q (w 0x275c48f88a910fe 0x22bc0f688391322 0x31e00b886b116a 0x229a102c0791401) (w 0x83e4298459143a 0x53444880611045 0x22943e181990772 0x1e7c07e811d0232)))) (q (q (q (w 0x176c1898327061e 0x7fc02788a7143a 0x2a942be83b10aca 0x143c0c888a910fe) (w 0x31c10788b50ab6 0x5c435890913fe 0x16742f884fc809f 0x1a8c2518778818f)) (q (w 0x13ec454887f1b86 0x10ac21188910a0a 0xcf442980c70852 0x229c45a8a1d14f6) (w 0x1b7c346886b115e 0x14aa063c04f0e1e 0x287419e8323064a 0x1c3c34688a7116a))) (q (q (w 0x31c2ad850f0a4e 0x5e4358017009e 0x13e132807712fd 0xe12063c3e30b19) (w 0x2ecc2a48c3100fe 0x37042fa420f84ca 0x367c51c85bf0b92 0x83c0e381d11072)) (q (w 0x1a3433e82f7116a 0x206a145c68f1376 0x7fc10a82fb1a8a 0x7b441c81d104be) (w 0xa2e346867d0516 0x83c22cc1d312fd 0x207413c875304d2 0x141c41c450584e2))))))) (q (q (q (q (q (q (w 0xcec171850503da 0x9e43a982690516 0x20744538a1d115e 0x21ac18d801704e2) (w 0x19f42d1428b916a 0x73c4bf45058d1a 0xcec17185078e1a 0xc6c4538a1d0a0a)) (q (w 0x3cc3864505916a 0x73c0cc40f384be 0x20e428280f30a57 0xa2c45685d513ee) (w 0x22bc13c875304d2 0x21ac00b8271103a 0x97c295883881e7 0x214c69b821903da))) (q (q (w 0x9c440e826901e6 0x3ce457886b002e 0x2daa027c459009d 0x1a344ff856503fe) (w 0x28742be831b0676 0x9a40c888a7116a 0x21ac00b8271103a 0x17145c2419181e6)) (q (w 0x165c3908351072e 0xb946d88bc5174e 0x22d441c857d0ba2 0x149c10781d1114e) (w 0x9d413487ef1152 0x1d4c138881d04ee 0xcdc19980f304f2 0x20e20f6c86b002e)))) (q (q (q (w 0x7b445685d50a0e 0x2074134819105c6 0x5c13c875304e2 0x9a4027419190d6) (w 0x9e43a98271103a 0x644287886b002e 0x1c320c8c0f30ab6 0x20e46c3894113e6)) (q (w 0x13c45685d513ee 0x7b4027850e83db 0x9c440e82790ea6 0x156c00b826910d6) (w 0x5e0c8885301e6 0x3212027c4d309f9 0x1aac1b740f39862 0x2dd434741918c0e))) (q (q (w 0x83e042821e83db 0xa2e67a81cf04c9 0x15a2199c3cb15f9 0x19f44ff82ff16f2) (w 0x5e00b88b0866f 0x337a1a8c10b0bf5 0x14162868459838e 0x29aa283c6210b15)) (q (w 0x9e4625452b8832 0x16f43f484508ad7 0x17e42af84ba8b17 0x26ec4ee8b468b1b) (w 0x13e216804e8b2f 0x2bc00a8393143d 0x17dc1f0804108d2 0x5340a584fb09fa))))) (q (q (q (q (w 0x260c39881330262 0x1a0c33e863b0c8a 0xc8408084e305fa 0x43c2698bbc8083) (w 0xf862148d2a815f 0xbf22d1c4d513dd 0xbea2d2c33b058a 0x247c33e824f0596)) (q (w 0xb14163867e8597 0xc6c165868d12ca 0xd4608383508597 0x134c2fb45ad8c06) (w 0x1bc03586048bc7 0x166c1ca85528c0b 0x189e11482310b3a 0x165a31dc94b04a1))) (q (q (w 0x43c4d584d3021e 0x1a6e1dc8b2e8cff 0x129e1a986cf094d 0x1aae11a823f0ae9) (w 0x15f432c85db0acd 0xcf434689ff040e 0xbea2edc31b04e2 0x2e45c74659840e)) (q (w 0x1b6a367c2ff05f6 0x32fc4b0470d8a96 0x1c560e88c1505b2 0x19f4489894f05f9) (w 0x43c19e868d1212 0x1d4e211859e8e43 0xae615c82bf05b1 0x165a3c8c07312ad)))) (q (q (q (w 0xa9c5bd47f189b2 0x20761dc8a4c9037 0x166a411c1c319b9 0x14bc12948398a52) (w 0x250e03482509153 0x209239ac7350529 0x13fa4a5c32b065a 0xd8c2a34925924a)) (q (w 0xc4411b8330929f 0x10a438f497f861a 0x27be04282649347 0x93450ec2650041) (w 0x93613480610372 0x2e60c780b90e69 0x2afc27d848515ed 0x11f42408b5c8e6b))) (q (q (w 0x352c20347358e6a 0x1bac36f893b13ae 0x120423f89e2943f 0xca24f1ca1f09fe) (w 0x1944bd4a1f9a36 0x163e2c78574944b 0x348a517c3270f39 0x85c2c74a398432)) (q (w 0x293e0428266949b 0x1d7a512c26f1449 0x1d4664887510846 0x2aa2535c5570a8d) (w 0x175c4234ac980de 0x2c162eb876e95fb 0x84c591c27b04c5 0x2d1e67487b8964b)))))) (q (q (q (q (q (w 0x3525aec1b9129d 0x53a06ac47b165a 0x2dd60698b6f80e6 0x2de613e81c304c9) (w 0x289a5bdc1cd1765 0x2c6a5c2c26f00d2 0x64c16c4b1b84e2 0x21a4034874c97a3)) (q (w 0x324653f843697fb 0x29fc56c4cdd9636 0x9c46374cdf886e 0x108c413843699d3) (w 0x346e1dc8aba904f 0x348e3b184d30ea9 0x23e266bccd70fa9 0x251a695c7ad064e))) (q (q (w 0xc4269cc437130a 0x1a8a6b2c7271a9a 0x13f226ec4e109ba 0x24ec5ee44e1899a) (w 0x1cd608787349afb 0xb7a6c4c5cf0f5d 0x94c19f81b905c6 0xcf412582fe9b2b)) (q (w 0x2f226d2c6950d06 0xc8c05c4dad8396 0xcec4a38d2a9b5f 0x36ce006800e9b63) (w 0x1cd25e8c96117a1 0x1341e0473589a6 0xb1c1648d9a8783 0x1a3416786669b6b)))) (q (q (q (w 0x37e31480de8ccf 0x24244cb868d0b49 0x18c408a45a58c7e 0x66208ac0bb0c02) (w 0x1f42300c50f03aa 0x338a314c54b0122 0x12e2318c5d50ba2 0x227a5aac4bb16aa)) (q (w 0x10da671c89d0afa 0x175c3cf4db9930a 0x36fe00686e89b7b 0x27dc45685cf11d9) (w 0x36266c4879e915b 0x926e0c00d0db9 0x134c45f402583e6 0x81c39e41f391ea))) (q (q (w 0x370e26a87988e7b 0x35326e2c99d0be5 0x174435a4dc7846a 0x5326e4c825001a) (w 0x35f436c4dcb8202 0xee40818b4e9afb 0x373e393858a9b9b 0x374626a898d17b9)) (q (w 0x374e430820711e1 0x375643289570fa9 0x18a63e786290fa9 0x1eea556cd7d1559) (w 0x21826bec85100e6 0x18c43dc4c25984a 0x3766291821a9baf 0xa0e0ff857b0505))))) (q (q (q (q (w 0x21da6edc73114ad 0x1dca6eec78702fe 0x33226efc16f02d2 0x359c3b74cc982de) (w 0x378668a8dce9acf 0x1d926f1c00d0fe9 0x336666c816902c6 0x22826e0c8df1b81)) (q (w 0x378a6f2c89b0b9a 0x17344394de39176 0x1d663ac8db29bcf 0x35cc3b2817d0e81) (w 0x2d1411d8ba29ae7 0x1e7427188a29b67 0x37ae032814e9bd3 0x37b647c84e30f59))) (q (q (w 0x37be3c584a11169 0x22f26f8c03b01e9 0x23ba452c8a50ba6 0x1e0a6f9c8b50ba6) (w 0x1a43aa4df58942 0x2dcc5954df79126 0x37e667188a296e7 0x37ee3c381730f59)) (q (w 0x37f64518ce30bf1 0x33426ffc0fd1521 0x11e406446d38da6 0x29da0a0c13f0282) (w 0xcc52e44798052 0x2312700c2df0932 0x14fc24c4dd59baa 0x380e03c8bac8a7f)))) (q (q (q (w 0x2b5a702c0e70331 0x1cc4ec4e0781fa 0x219410388f493b3 0x1cc21189249c13) (w 0x382e2e688ea924b 0xdf424b4e0d91ee 0x38462e688ee9c1f 0xbf2709c37d126d)) (q (w 0x123c53e4d759aea 0x355c129448f8062 0x1c6c38789b313ae 0x355e1398c4b14fb) (w 0x298270ac03303b1 0x9cc4144e17885a 0x72c0fd85429053 0x25ae4b582509c33))) (q (q (w 0x22ba6dfc7a71b7d 0x22c270dc8e90ba6 0x1eb270ec7870942 0x230270fc741085a) (w 0x174c3cf4e2194ae 0x12844294e238f52 0x15f45f148538ee2 0x1d94250879e97c7)) (q (w 0x2f440ea8c3a9c4b 0x389e0708b709877 0x32b4714c0e502ad 0x38b62278b829c57) (w 0xfe26b0cd610ec1 0x9246d043f9848a 0xeae29083aa9b43 0x34b206ac2c301a9)))))))) (q (q (q (q (q (q (q (w 0x14645d34d2d81ca 0x141e28d8506974f 0x2892063c51b018d 0x5ac6ce4a2582d6) (w 0x57e0af8dcc9b3b 0x1026e6c0e1034d 0x67c313404182c6 0xa360c7828c8c4f)) (q (w 0x2be2717c50d0b6d 0x58c6e84af982f2 0x3746212840482c7 0x3292718c0e10329) (w 0x327e072811f193e 0x300e5c1802d1805 0xbf211dc23b1a99 0x15f44664e338c1e))) (q (q (w 0x38de0698ab49c6b 0x81c6e982730eb9 0x38ee0708a349c73 0x824a2c4271289) (w 0x134c27d4e3d8e2a 0x5760ae87a29c7f 0x348a5b4c36316d1 0x7fc17f4e41885a)) (q (w 0x39162258b0a9c87 0x2512411c1ad1045 0x113c262494584e6 0xc8408082fc9c8f) (w 0x2df624d8b7c9c93 0x142c32b80030381 0x3352001c18f0c26 0x77c00185170a36)))) (q (q (q (w 0xbfc12a82290552 0x19b4103895b0e7a 0x18fc32189970e02 0xe0398791021e) (w 0x255a0c7c2131a99 0x34220efc04f1246 0x33243de42a9832a 0x5f43a645179bbe)) (q (w 0x93c67482548e7b 0x320c0c08c9c99ab 0x69c0d4833099d3 0x21340bf87709a13) (w 0x39364c18cea9c97 0xc34619c1ff1865 0x24b419e4e4f8622 0x39463058946925b))) (q (q (w 0x271a39ec73d0ee5 0x6541884e53986a 0x370e6e1886c9cab 0x395e434816f0f81) (w 0x3966439816f0f99 0x262e296852f1315 0x32c4c88b9714b9 0x108c21b8bbd0dbe)) (q (w 0x1c5e38b8c989cb7 0x397643d84e30f31 0x397e0c0817f0e7d 0x39863e78cd10f81) (w 0x21c2731c7b509d5 0x19fa732c7cb02de 0xbf2733c9970636 0x1a54341833b1262))))) (q (q (q (q (w 0x39a614386589263 0x99413381f7031d 0x39ae0198496831f 0x39b6235845514e1) (w 0x376628f81b31bb1 0x16d42a385ed05b9 0x21c60b42dd983e 0x251c13889749cdf)) (q (w 0x2fd40cc8c1e92eb 0x9c42cd4e7186fa 0x1e7472488509ce7 0x9a46af4e758f82) (w 0x17f60ff85fc9abf 0x93a06ac0d50375 0x24cc73841bb8aba 0x2e4e2be8b928abb))) (q (q (w 0x2dc24a2c0691289 0x11341e74e7781c6 0x5ec3c343cf86b6 0x69c1544e798ebe) (w 0x39f613c86fe9cf7 0x23f273dc1991cf5 0x9e43a54b07960e 0x3a0607e82fc9cff)) (q (w 0x38c741c08302b1 0x211c59b88309d0b 0xfc42b84e879096 0x3a2e4f380209d13) (w 0x231238bc71719a1 0x3a3647a88a319a2 0x3a3e41885d510b9 0x22fa516ca2d05fd)))) (q (q (q (w 0x81c4c44e219c42 0x12e47104e918772 0x3a4e4dd89dd1d1a 0x147436381e50c91) (w 0x111c53d860d0446 0x1b1e19d85f708ba 0x3a560168029092d 0x21a443d857d19e1)) (q (w 0x21dc3cc886d10ea 0x3a5e05e86c699e3 0x21ca74cc10f0971 0x3a541c34e9b8baa) (w 0x3a760728963092e 0xb2a6b4cd691075 0x17544744e9f840e 0x395c44a4ea1908a))) (q (q (w 0x23340b788749caf 0x3a960b7886c9d47 0x39f238bc10f0e2d 0x23343ab831b1a06) (w 0x142a73ec86f119e 0xa9c1648ea7816a 0x244c17e81e504ea 0x24ec3078a7b0676)) (q (w 0xc6c6fe873b0d2e 0x227c4498869021e 0x295a754c7c1112e 0x1f1c18d8b2f133a) (w 0x233c45b88cd1aaa 0x1b5c4984eab90de 0x1f12757c0cb1d5b 0x3a8c3e74ea59d4a)))))) (q (q (q (q (q (w 0x264421d8e989d47 0x3ace0b4878a9d63 0x26446684eb58faa 0x3ae64c781749d6f) (w 0x3aee08283211b51 0x5fc3bb4ebd8772 0x359c0bf8c449d7f 0x306e60d886c9d83)) (q (w 0x21d4761c17f0f09 0x260c75f84fa9d8b 0x21a418d8dfd0e72 0x1402763c8a31d7f) (w 0x3b261b388770846 0x237422e85850ad9 0x178c2fc81e5100e 0xc6c306817514ae))) (q (q (w 0x295c2be872c88bb 0x12d4764845d10ee 0x1bac34b8cd10772 0x26ec36f89ff1322) (w 0x388222ec4fb0dc2 0x1ce2764c86d0636 0x3b242118b8b9716 0x9e459d4ecb9182)) (q (w 0x228c72b8ea89677 0xbfc05b86c69d53 0x43c4898e990636 0x11743e7880310ea) (w 0x24ec30789911376 0x1bac36f86e10d2e 0x2e2c52b46c789f6 0xc6c0b787d10846)))) (q (q (q (w 0x1ef421180369717 0x3a8c1dc8b8b10ee 0x262201bcecb0d8e 0x2d7412946c780d2) (w 0x230434d87d096bb 0xee43968cd08d37 0x2582396c9ff1322 0x3444864b8b81c6)) (q (w 0x26ac2cb4ea39b26 0xd541ab84ea9d9b 0x1d242ea875a9d9f 0x15a459f84b49da3) (w 0x19f41dc82070cb2 0x1d5a59fc9ff1322 0x397e72f877d02f6 0x1a5c0ba860f0d9d))) (q (q (w 0x14341fa8e629da7 0x26ac2dd4bb7976e 0x1cec23684770c1e 0x15ec1fa85f909d6) (w 0x19f47664477899a 0x5d24d5c68d0d1e 0x24243c84e6385c6 0x5d2766c0210d1a)) (q (w 0x1f624b8c2fd12e2 0x3a6276ac425131a 0x20ea220c10f0882 0xc6c6fe4ed78baa) (w 0x37744674ed990d2 0x275c1b18c989db7 0x295c21d87310926 0x2ed276ec42316b2))))) (q (q (q (q (w 0x10da5dac387026a 0x363473d4edf8dc2 0x295c59f87309b1b 0x3b8e1cb8ba69dc3) (w 0xedc36284a50eed 0x12e425d80bd08b6 0x225c2d0847b05fa 0xede5c88776817b)) (q (w 0xedc6668c130071 0x1cec34b8869112a 0x13dc37f43b79db2 0xedc01082710bb6) (w 0x183c4c880bd01fa 0x3b64763873b0e62 0x21f444f889d10d2 0x1c7a05ec895112e))) (q (q (w 0x11745638463083e 0x16ec21d8ddd0772 0x160c2df88cf1116 0x17dc52b82870556) (w 0x183c39882fd0bf2 0x168466886d91322 0xbfc74b82fc876f 0x1bac370860f1d26)) (q (w 0x13de21b897d086e 0x200c47888cd1d86 0xede2d089ab076e 0x13f4362c41f0d89) (w 0x1a544c88983096a 0x7942b64ac78d1a 0x2b1c0ba8a7b0c1a 0x16141dc845d08c6)))) (q (q (q (w 0x118e2fc85f70b06 0x13f422d841b0d89 0x1ce44c88983096a 0xee422e84630e62) (w 0x201c46e8ddd08b7 0x3022231c47b119e 0x125455280e50a06 0x2d64398843b13fe)) (q (w 0x16841dc846314ae 0x327456e446385ee 0x9c413c80210eba 0x160c7618b508b07) (w 0x118c47888cd0846 0x11ec1db80fd0222 0x21d476e886e876f 0x2f605e83b710ee))) (q (q (w 0x13e404881e91dc5 0x108c36f870f14c2 0x21d4437857d0e5a 0xc7c3f1886910ee) (w 0x2f40f4c31b063a 0x2d417e431d8a4e 0x18fc489845b0c1e 0x43c733816f0db2)) (q (w 0x201c46e87d10d36 0x11ec76e88770b42 0x5bc4d584f6863f 0x23c443a87cf021e) (w 0x2bca1dbc5a11006 0x32642b1809106c6 0x1cdc4eb89ff13f2 0x295c2be84230e62))))))) (q (q (q (q (q (q (w 0xc7c1db40918772 0xc747558ea9063f 0x149c2768bb703d2 0xc762d084cd08f6) (w 0x334222dc31b1889 0x125a231c57d1b8a 0x13de0728e9d176a 0x60c5a882790eb5)) (q (w 0x3f45fd458382b6 0x21cc21185831b1a 0x17540ff88cb11d6 0x133405e80390aea) (w 0x13ac1f483f50876 0x13dc6238b0b08da 0x116c18e84ed1d9e 0x3b3c276831d09ee))) (q (q (w 0x13ec0788776817b 0x18fc37081751226 0xc6c0878e671356 0x225443487c11cae) (w 0xc7c755445b899a 0x9dc769431f88f6 0x108c21b8b510dd6 0x108c28b8b5104ea)) (q (w 0x1f443e487c70c62 0xfa42ba81ff0882 0x10ec23684eb07ea 0x1684266831f1616) (w 0x2f422d8ecf063a 0x295c4ce8cd0863f 0x203467384408b07 0x160c1db8b0b0876)))) (q (q (q (w 0x1ef4437810f08ee 0x11ec18f887110ee 0x116c767831d099a 0x377c21b431f817a) (w 0x10ec74c89910dbe 0x21dc3de886f1616 0x2f422d831f0636 0x2f6266831d1d9e)) (q (w 0x18fc18ec9970cfd 0x5a40688d80863f 0x32cc3e843b78f0a 0x116e03980208883) (w 0x1ce44c18c1b086d 0x133445b8bb71d92 0x11de05e88c11126 0x9dc13a8ce70d9d))) (q (q (w 0x26ec53d81751d92 0x1b842ea86970c1e 0x230445c84fd0dd6 0xfd460d886d0636) (w 0x2c2c236880d09d6 0x22f445d85a1099a 0x22dc2118ecf08ee 0x2f605e88c11126)) (q (w 0x11de0b78b15165d 0x31822c2c95d0041 0x2682318c8ef09ee 0x1b7c21b8eb517aa) (w 0x2edc47a83b915b6 0x23e446284cd11a6 0x10da33fc0bd1146 0x3a644c886df1d66))))) (q (q (q (q (w 0x2c2c21d86310faa 0x19fc2768ecf11a6 0x228c47c88c5099a 0xdc75540bd817a) (w 0x18c675f8894806f 0x233233fce35119d 0x3772362c8cf1dc2 0x168422e8b3f1bb6)) (q (w 0x9c40bf8b508e5b 0x23c43c2842310ea 0x7a4362c6c50e5a 0x1cde76588b68e5b) (w 0x160c0c1807b1009 0x200e4678e7d119a 0x201622e80911bb9 0x1a5c43a82e91721))) (q (q (w 0x1e1421184f90dd6 0xe4401880511e2 0x1cb401085eb1a86 0x18c401b873703d2) (w 0x133423d8527176e 0x2f4276849b0b42 0x395c7338ade83d3 0x265432c472d8f82)) (q (w 0x16e421d8287096a 0x1cc42fb85bf0b6e 0x233418d83b9167e 0x200c010480590de) (w 0x200e43788050636 0x397c402ce2b1d81 0x17ac67f480d82b6 0x203422e8ea111d7)))) (q (q (q (w 0x133418d86c50042 0x38a2362c49b0b42 0x2a8c0ad8ec100c2 0x21d443b83b908ba) (w 0x13b42d088030d8a 0x126c0f4850f0c62 0x18c439b84cd017a 0x117605e849b099a)) (q (w 0x2254449872d10d1 0x133423d845d006e 0xde05e849b0b42 0xb6c0ff85b50aed) (w 0x20dc36780e51c02 0xb8c17482ed045a 0x183c4dd8b910bf2 0x269c37586e10d2e))) (q (q (w 0x1ddc18d817f09f6 0x168444a889710d2 0x274c2da895088bb 0x3f40ac8061013a) (w 0x29ec41e89ab01ca 0xc6c46582710baa 0x175467f80388c63 0x32b43ab46c58bd6)) (q (w 0x39407e8b8502b2 0x15dc41e89ab03fe 0x9c431885d514f6 0xc6c46586c50042) (w 0x1754715883c8c63 0x233c318815b1cbe 0x126c22e886f1196 0xb143674631899a)))))) (q (q (q (q (q (w 0x7941168ce705f6 0x183c4dd81750bf2 0x1bac370851d0d2e 0xc6c27d89a71752) (w 0x126c266880d0d8b 0x258c09a81568e5b 0x2404129473781ca 0x1842038535195a)) (q (w 0x108c47580210e6e 0x20cc4d989d710ee 0x13ec2ea86eb0dbe 0x21cc05e849b099a) (w 0x5f4402874c9007 0x1cb43b9880302b6 0x117427685a10c62 0x7a401b84cd0936))) (q (q (w 0x11cc27583f507d2 0x9c4460445d817a 0x269c41d88eb0042 0x22dc0bf831b0baa) (w 0x11743bd886d117a 0x2f40f4849b099a 0x841458e7a88bb 0x9a417188cf04e2)) (q (w 0x26ac41e8a7b02ea 0xc6c08781671d46 0x22dc43787c70efa 0xfd43624631899a) (w 0x1b16266849b07d2 0x10ec41985eb1c01 0x244c74c85d50196 0x1b1443687bd10e6)))) (q (q (q (w 0x1bac36f893b1322 0x1174318851709f6 0x168426681e9006e 0x2f423984eb0936) (w 0x7a62be881c806f 0x230222ec6190df1 0x23c230cc8930846 0xee455246318d36)) (q (w 0x22dc3c887c68d37 0x5bc55e8b2e8d8b 0x3dc22f84468e5b 0x212c06586c905d2) (w 0x644b184990c0e 0x2a8c481806106c6 0x12d43ea843b11f2 0x3f4089810f0222))) (q (q (w 0x11ec47a8e8d0772 0x228c447880f0b42 0x275c375862f118a 0x5fc27d86df1322) (w 0x66266849b0f16 0x18413888a90b3d 0x44647587370042 0x2cac5bc8c8f1021)) (q (w 0x1d8c010843b039e 0x1f643c88e9900c2 0x1f546ea810f1cb6 0x231447c84230222) (w 0x1bac49d89b309da 0x1b944fc86df1322 0x1754425817f09f6 0x13343c582f71146))))) (q (q (q (q (w 0x645db88ef0936 0xdc05e88d310f6 0x6bc2908be48033 0x3b1446640378a3e) (w 0x41418c8da8817b 0x224c2d1879c8223 0x1e8c0b087c68227 0x1f1a22fccd910de)) (q (w 0x168e28b886f1b22 0x200e3e084230fa1 0x1baa1bcc0e706f1 0x21ba402c2871c66) (w 0x21da39ece5f0e7a 0x2794010480d929a 0x23ae2118ddc903b 0x3a846238b870b6d))) (q (q (w 0x28bc45149018a1e 0x29dc73587d6929b 0x25460818ae28faf 0x26563c382e9108d) (w 0x1ea24cec98f1b1d 0x84c39349ab8baa 0x32fc5dc4a2f8536 0x11403181149547)) (q (w 0x264420284b519a2 0x109427e86df13ae 0x1ecc3a180458772 0xc32031c7cf0f7e) (w 0x2c4208ac30f145e 0x1b4c3ae4a2f83a6 0x1caa369ced5029a 0x39c53b4abd92c2)))) (q (q (q (w 0x6546924ac783aa 0x2b7e725885695b7 0x13dc14e80e50965 0x2c4628b8c4895e7) (w 0x23c2259cced0965 0xcd45304b3f8846 0x27fc4c1870f086e 0x1c3a19ac4230e0a)) (q (w 0x834530804b1d6e 0x6dc3798665178a 0xc8c19a8aa50ace 0x2442be8423064a) (w 0x213443088570772 0x214442f885910ca 0x83612485270fbe 0x3452332cafb0331))) (q (q (w 0x84c2f485570582 0xc2c1c1895f026e 0x16c42da8199061a 0x155c6988198826f) (w 0xcb41888d4d0ce6 0x16d409b813b0656 0x168410686650a3e 0xe0c4af4137899a)) (q (w 0x179c339c1990583 0x338c2b24137826e 0x18a379c8a3113a 0x71c53546d38da6) (w 0xe0c0e9854894d7 0x25840ca830a970b 0xcb422c8d64970f 0xd745c28b870276))))))))) (q (q (q (q (q (q (q (q (w 0x4dc3da81f909d6 0x642d084cd041a 0xcd437f413789da 0x8434d82710846) (w 0x2194426886110ae 0x30aa106c85110be 0x1ddc0bf8bab9756 0x2254434889f106e)) (q (w 0x1a6c5078946976b 0x233443788cf1486 0xee459f4bfb91a6 0x2fea59fc409080e) (w 0x2940b68c430da6 0x4a426680fd026a 0x1f3c34d87d08da7 0x27fc5b78c138faa))) (q (q (w 0x13ec37586df1276 0x1b4c0a0815b17f6 0x38c0118021176a 0x2b1c5c184990196) (w 0x24141fb81990706 0xe74332849b17e6 0x4dc281820d0a3e 0x1996266801909da)) (q (w 0xede42283b711e1 0x129434789bb0569 0x1ddc5da8e571856 0x21a4671889f106e) (w 0x225444b887d1146 0x53403187c68da7 0x1b640b68c431276 0x3f409a84b9014a)))) (q (q (q (w 0x1b4c1868129099a 0x2f545dc8e950046 0x13ea011c021099a 0x234a031c8cd017a) (w 0x145c27d40bd8cfe 0x18c1dc8563017a 0x1b544c88a450dbe 0xc3407e81190972)) (q (w 0x84011849b176a 0xfbc1fb8199158e 0x11b42da84eb07aa 0x8342d086650876) (w 0x6427681370a06 0xedc7304023899a 0x7342a3406399a2 0x34542ab81990706))) (q (q (w 0x834011832b065a 0x13b400c84cd0a06 0x392c66e4023826e 0x218442b80210afa) (w 0x214442f8865109a 0x8364ce8a56826b 0x1d5c1dc8d030d8d 0x4d21dbc8cd119e)) (q (w 0x1522332c4cd170e 0x1996332838317ea 0x345fa85570a89 0x4ec1968abd0706) (w 0x4d40fc835d0cca 0x1cc62d4665899a 0x290c3e3877d04e2 0x19fe437883d119e))))) (q (q (q (q (w 0x1e1c363c0d116dd 0x19fa369c8470fa2 0x21bc3e3877d02ce 0x13ec4c980628cff) (w 0x3f408c867f0a2e 0x942031c49b176a 0x7fc03083b719de 0x38c1878da102b2)) (q (w 0x358a1dbc15b0306 0x18a40398d81059e 0x18a621181b90a8a 0x1b4c314893f19a9) (w 0x26cc49d89d713f2 0x13ec37586df0dca 0x5040ad83b70cfe 0x2b1c0108bb500c6))) (q (q (w 0xfdc2668b870706 0x2a4a031c49b03f2 0x15121dbc29d0966 0xe0c0068557039a) (w 0x18c09d832d157a 0xd7409a81f90cca 0x4dc01187b509d6 0x8e2768019099a)) (q (w 0x46456c8ea51921 0x29ac2a381150a96 0x22ec5c3838303a6 0x97c281891480c7) (w 0x9a40e3845913fe 0x388437f8de30e62 0x18c189832b065a 0x230421188bf0afa)))) (q (q (q (w 0x207c60d8cdc80c7 0x23042be88b700c6 0x231442a886d117e 0x6426680231126) (w 0x46452c402389da 0x4de08c8ca080c7 0x3272259c5d51061 0x51439b8e4b008a)) (q (w 0x213c3ef8129099a 0x240c298869a808b 0x10dc36f89d713fe 0x12cc02287bb02de) (w 0xee4266884d026a 0x2194430885110be 0x3952022c85d10ae 0x4d608c813712c2))) (q (q (w 0x3f439885fd061d 0x15f41dc84630be6 0x312436f89c88967 0x16dc4808ced1322) (w 0x2972298c49b0a1e 0xcf4437454581d2 0x31c40b68223086e 0x1c9c2a28011197a)) (q (w 0x2ec0ff804b0b7a 0x2d642b3843b068a 0xcb434b89ff1306 0x1cec39887390626) (w 0x16fc23185f30966 0xee4626857d0a62 0x3a8463182490a1e 0x3962231c50f03f2)))))) (q (q (q (q (q (w 0x32642cc84fd0a5a 0x108c4fc86bd0dbe 0x313436a89910afa 0x3a84259c3b9096a) (w 0x2c2c631843b1892 0xd74767813508c6 0x143c3da84eb188e 0x13b40118019008a)) (q (w 0x33744394135899a 0x3a8476085d50afa 0x118e01c8c63189a 0x13ec6268b930dc1) (w 0x16dc58585bf0936 0x318c75084b30876 0x143c62484631622 0x133462381350042))) (q (q (w 0x395209ac0231d9e 0xa744ae8adb0276 0x361c0738bd088c7 0xedc28784630fae) (w 0x642768045026a 0x3b5a022c0230a1e 0x215445e84ed08c6 0x4d60118019008a)) (q (w 0x337476b8af31d49 0x13344368ecf116e 0x22f400c88551126 0x4d440f88c50afa) (w 0x143c02288bf1182 0x2daa011c4ed0046 0xfa44e5404584d2 0x11cc585413587ea)))) (q (q (q (w 0x6474743b788da 0x652231c023176e 0x38c0cc447380c6 0x15dc09e81530967) (w 0x312209ec119061e 0x54a298c15b086e 0x19bc4c185311952 0x7fc239806104a2)) (q (w 0x842668271027a 0x4f66268c450232 0x34e2239c0731381 0x25aa298c17f05d2) (w 0x1cc0b78e4f01fa 0x31341388c491bae 0x3a540318c45188e 0x8458585b5032a))) (q (q (w 0x11cc21b454583fe 0x19fc1388cc91bae 0x2ed409e8c4d188a 0x8426685450936) (w 0x4d42b8857503fe 0xfa41fa84ed08c6 0x8c5db83b709d6 0x35f412841359d9e)) (q (w 0x73c5e8413d84e2 0x36da239c2df08c7 0x15de52685459a8a 0x844ae8e05138d) (w 0x2c2c27b85b5027a 0x11ca27bc84d03fe 0x14bc41545999c0a 0x84138824f0bfb))))) (q (q (q (q (w 0x13dc24d85eb0b32 0x10dc21186eb1366 0x213442b8adf10c2 0x64266885110ba) (w 0x7fc2b8813509da 0x13ac1f483f50aea 0x3b3c0118bb7076e 0xfd41f485710aee)) (q (w 0x2edc76783b709d6 0x27c200cc1350046 0x4d6033802384f2 0xcfa1dbc0390f71) (w 0x25740ca4045808a 0xb8c1438a1a87d3 0x13ae0e88c1505c2 0x82276c0291a69))) (q (q (w 0x3543dc44f784c6 0x136475d40d5965a 0x16662eb88368aef 0x18a63d4832110b9) (w 0x21743e685130f51 0x19c0a745138f06 0x16741188ba68ccb 0xf144d2467f8b3e)) (q (w 0x1bfe0148c028da7 0x2fcc2848bf5183d 0xdf447183c50796 0x98613080208e6f) (w 0x23dc5bf826904e2 0x1064284856f0a96 0x15242a3816705d2 0x21e46638789082a)))) (q (q (q (w 0x39b40718029005e 0x2ccc6cf837d0e6e 0x34401147378586 0x2e7403f8cc70ec2) (w 0xba447b85091832 0x1e241e3806102fe 0x2fcc4688e13126a 0x367c1be88e30952)) (q (w 0x39c439b82c31666 0x1cdc6cf82c31666 0x3a54738473790f2 0x20ac5a582528faf) (w 0x1f4c043882d04e6 0x1bac4d9893b12da 0x23dc3b0817d12aa 0x2fcc46887890862))) (q (q (w 0x10641be88e30936 0x1cdc5318061134a 0x1f5c6cf82c31666 0x2ccc6cf873714c6) (w 0x199c4f844318586 0x9c46da8271128e 0xc9c2fb466780e6 0x207e5b484068e6f)) (q (w 0x240625184a50d45 0x13fc21b8b0307b2 0x1a3436f84051b26 0x190c48482770d7a) (w 0x108c068814f13e2 0xf74480491585d2 0x364c27f84371606 0xf76211868d0dbe))))))) (q (q (q (q (q (q (w 0x2e459282a51b91 0x52c168828d10c6 0x71c1ee89090cee 0x9d413b824d04ca) (w 0x8459988e304d2 0xba409a87610cce 0x1c4036806101a2 0x23ec43c8517122a)) (q (w 0x202c3c488d111ee 0x10c445088e1111a 0x2402146c2c3198e 0x23cc4e58863087a) (w 0x1674530857b07b6 0xec4405888d11c2 0x260c0a584ff0e36 0x1a3434a86971212))) (q (q (w 0x36bc16843db867e 0x19e46c981750296 0xa3436086971276 0x34420083db049a) (w 0x199c01082e90846 0x145c48a807100da 0x234447b88fb10f2 0x2384446880b0f12)) (q (w 0xb0c66384311142 0x93405c82d0851b 0x5d419f814b0646 0x1a5c49d86791b26) (w 0x2e2205cc2e901a2 0x129426f83530d4e 0x1bac27f84370946 0x1c414680b90d82)))) (q (q (q (w 0x145c211891500da 0x234447b88fb10f2 0x202c44688e1198e 0x22842eb85d50586) (w 0x132205cc7890862 0x1a9c08d8b890762 0x134c1a987af1186 0x129426684e309be)) (q (w 0x1bac27f84370946 0x175c2ea888d11c2 0x228421180b90f12 0x2b743b0424d8862) (w 0x218c3d782790232 0xba40ba8aa1067e 0x21e4146c0b90f12 0x184126869707b7))) (q (q (w 0x230c0c18acc849b 0xf7627184d30f5e 0x936468824d11f5 0x1a5c03083db11f5) (w 0x1ad2126c24d0d82 0x27b21edc15701c6 0x98c1ed8ca30306 0x843b0826900f6)) (q (w 0x30ac19d8b3b067e 0x21e417480b91b3e 0x2f5435a42638f12 0x126c1618b3307b7) (w 0x260c27f80b91b3e 0x98e46882630d2a 0x1006450842311a1 0xee411984cf018d))))) (q (q (q (q (w 0x24c0278437071e 0x260c20384050b3a 0x2dfc4eb89f90c36 0x9e434686930d2a) (w 0xa3228bc2e91676 0x1bac010869700f6 0x23ec26984371a72 0x230c46885170ec2)) (q (w 0x223443c82e904c6 0x2e420087891142 0x2342126c24d0862 0x1e24126887902fe) (w 0x9a471e424d91ee 0xcf46c7833b05c6 0x321410a850884c7 0xa3613d8a2f04be))) (q (q (w 0x31cc179827d0e29 0x93442481d1051a 0x2dfc0bd8788851b 0x19c20bdc27905c6) (w 0x30540dc882d1ac2 0x212413c817b05be 0x5ee68c8761049a 0x7444168d6104a5)) (q (w 0x100612688490372 0x22846b0894f080d 0x27e42b5854b0802 0x1a34349891f13ae) (w 0x1d8413c8d191142 0x145e40f814e8863 0x22ca2b5c27110f1 0x280435a46799982)))) (q (q (q (w 0x13f41f1859c922b 0xf8e21486df0e1e 0x1ad449ac0e714e5 0x22841268849127f) (w 0x23ea4a7c7d300e6 0x253c459496b966e 0xbb458188fa929f 0xf8c4a38d8f0d46)) (q (w 0x202c44688e10d1a 0x27ea4cec8d110f2 0x26f43498d970852 0x12c2fd833f0dee) (w 0x94406680cf01e2 0x253c0a78253029a 0x1e244ce8909123e 0x126c405888d11c2))) (q (q (w 0x1f4c43c816f1982 0x1cc20346f791a2 0x106c26884fc929f 0x1bde37b88f6933b) (w 0xb6c24a82bd0b95 0x260c49842bd8bde 0x270607386b48b97 0x9344248715115a)) (q (w 0x2726126884908e6 0x272e16f81cf0d69 0x1ad24fdc24d1092 0x21244fd8a1b81c2) (w 0x106458949fb849a 0x28ec20888631186 0x8d4284856f1a2e 0xe042768a6b0a92)))))) (q (q (q (q (q (w 0x74416c896119ea 0x270445988ad1982 0x2724126884911c6 0x21e44fd87d302de) (w 0x25aa521c0cb11a2 0x345c47b88630846 0x279453582350a96 0xb644b0803109da)) (q (w 0x238c4e088ad03a2 0x2724134824d1092 0x21e44fd87d302de 0x25ae52188a111a2) (w 0x272a4e4c0b11be1 0x25ae126884912d6 0x25ac178807f0519 0xa36456824d1092))) (q (q (w 0x27c43b0827911ed 0x323c3e98061051a 0xb8406589c11b9a 0xbcc1788c7305c6) (w 0x21244b5878902fe 0xa3643c88d1049a 0x13f24e5c0cd0c0d 0xa8c14649fb93fa)) (q (w 0x1ad40e7896b05e2 0x84c146c24d1092 0x212417982f118e6 0x2a32151c96b049a) (w 0x10dc3b088a104f6 0x3482521c4d3009e 0x1fc3b04a4d823a 0x10b447988a10bc2)))) (q (q (q (w 0x13f452b84370832 0x29343d7832709c6 0x26ec4c18a431186 0xa34022868f0d2a) (w 0x5fc47b88fb0546 0xbc41798c730f12 0x2344471896b05c6 0xa36126884910f2)) (q (w 0x53a151c1f71045 0x25ae032863b8c76 0x2344521c17f0f11 0x286c3e94a7390f2) (w 0x122250dc24d1092 0x68c1c786050176 0x16740f582310cfe 0x122205dc2ad1056))) (q (q (w 0x1a84302836d087e 0x1e221b6c06f0d3e 0x1bec31381a305da 0x10ac214836d86da) (w 0x52c0a782ad0176 0x1b2c4fc833f067a 0x1b7c37286971276 0x202c44688e10dd6)) (q (w 0x3304492856b10f2 0x20b40658a731436 0x93a21fc8d1051a 0x18448a469f83c2) (w 0x32c49288a1029e 0x286c660828d105a 0xdb248ac8d114e6 0x2494405888d11c2))))) (q (q (q (q (w 0x13fc214842b0196 0x234450d8cc1087e 0x190c4fc86410d9a 0x1a3419e833f055a) (w 0x20b42b589151212 0xdb643c8a73051a 0x137447f82070651 0x1a1c384859b18a2)) (q (w 0x18845d381a30c12 0x18ec0f082250c92 0xcf4156836d12ee 0x24244fc868d067e) (w 0x10ac21489150c86 0x238421f84ff09f6 0x21e4468880b111a 0x286c6608a730196))) (q (q (w 0xdb6146882d0ad6 0xcfc19e80bb029d 0x1a5c49d86cb13f2 0x2b5c37586df0dca) (w 0x15ac1b6841909fe 0x27dc4568cc111ee 0x202c44688e11166 0xa34416887911a2)) (q (w 0x2ee50d8a730196 0x2ec12689c11091 0x129425186f68177 0xdb6146882d11a2) (w 0x89417c80ff143d 0x93c53082ad1b0a 0x26cc4fc833f067a 0x1b94297854f0d2e)))) (q (q (q (w 0x13fc56b882b0dd6 0x185c4e4860481ff 0x20e42b242f980de 0x304221fc2010b02) (w 0x2cc025801b03c2 0x53c0a6825304a2 0x1606156893b1366 0x17ec33d80cd05dd)) (q (w 0x223447086030c26 0x93a177c24d1016 0x93442482250e8a 0x19ee05d828d105a) (w 0x1a8c26e84cf022d 0x2e00586070c66 0x2cc00d804b0c0d 0x2dbc0a6825304a2))) (q (q (w 0x6e0398909123e 0x54a26ec36d0f11 0x23fa319c1190306 0xd3c366c20714f6) (w 0x2e9c15888630e12 0x7ac1188d3d0c42 0xcfc19e82e3055a 0x208437586971366)) (q (w 0x238447184ef1052 0x234412688491016 0x23dc2b580bb10f2 0x1bde293828d105a) (w 0x126c6608e0f1165 0x20e605d86f70e13 0xe6c1238051012d 0xc4c158867f03fe)))))))) (q (q (q (q (q (q (w 0xcfc19e82ad03d6 0x1a5c4d9861f13f2 0x208437586e50af6 0x88421684ef1052) (w 0x238441c870900a3 0x2ec468824d1016 0x149c41688f70ad6 0xa3443c82810ec2)) (q (w 0x247c387867e812f 0x5ec200839703d6 0x934424880b05be 0xab417185270176) (w 0x25c218833d067e 0x15ac4688761085a 0x21e4146882d11ee 0x25c02886f6812f))) (q (q (w 0x202c47087610502 0x15ac43c88d1049a 0x149c146882d11ee 0x16bc2be88fa80a3) (w 0xa34416856b05ee 0x1c2c36688630e8a 0x180c304834f0caa 0x7ac11882b10cfe)) (q (w 0xcf42ce82e3055a 0x1a5c4d989f9067e 0x20ac27f86eb0dca 0x934424880b11c2) (w 0x15ac05d887911a2 0x25e146882d11ee 0x23ea0bdc1eb174d 0x1a7c15841eb8be2)))) (q (q (q (w 0x228410286b4848f 0x234404b84190846 0x146028852711ee 0x15ac26e849b07b5) (w 0x23dc028828d105a 0x24fa028c0510cf2 0x22b412688490936 0x24fc456409780a2)) (q (w 0xa06126884900a2 0x20a4032852f1385 0x160419e434f92aa 0x52a1edc697067e) (w 0xbbc33783510c8a 0x81c18b824f0c06 0x21e4405888d11c2 0xa3441688f70ad6))) (q (q (w 0xbe617c814a8803 0x13fc0d182ef0856 0x19144c1870f087e 0x19bc48f87010c5a) (w 0x223447086690cd6 0x23b404b834f1016 0x234447b856b00a2 0xa34416806b00de)) (q (w 0x10c643c82ed05d6 0x13ec0968dbb143d 0x18bc48486eb0296 0xec06180f50c56) (w 0x185c07f842b0d46 0x361430481a305de 0x6e420084310cf6 0xb8c17582ed05be))))) (q (q (q (q (w 0x2234470833f067a 0x21e412688491016 0x1ac03783d50176 0xd3c3b0855111e6) (w 0x15ac47680970f12 0x2344146882d11ee 0x184471828117e6 0xbe2061c051115a)) (q (w 0xbac17681a305de 0x21e4405888d11c2 0x1444768097069e 0x1bc46888f70ad6) (w 0x3d6146882d00d6 0x1a8c01d80c501f5 0x17fc30381a30c2a 0xee035806f0c0a))) (q (q (w 0x33407b80b10295 0x14dc0dd859a8163 0x1a9c2a781bd06d6 0x3d405885ff0076) (w 0x260c21f84ff0856 0x1bd44ff862d13f2 0x1a4c34a8909123e 0x23cc061868d0d22)) (q (w 0x1bc03587610aa2 0x202c44688e1069e 0x20b447b856b11a2 0xff447685d3051a) (w 0x2fcc1ea8789012e 0x14445688e30502 0xf145f0403b80c2 0x1ebc26a88c3194a)))) (q (q (q (w 0x13bc20c87610306 0x93442484ff09f6 0x14445688f711a2 0x2eb461140c3812e) (w 0xcfc17182df193e 0x55c06186eb0d2e 0x18401d87d312c6 0x2ec43c824d1092)) (q (w 0xa3441688f70ad6 0x22b4471828117e6 0x26cc6ca403b80a2 0x30c0ab40c58d2e) (w 0x238c1408bf300fa 0x13bc3b08051115a 0x15ac01d80c50dd6 0x21e4146882d0176))) (q (q (w 0x23dc04b824d1092 0x14bc2cd40c391a2 0x1a34129833d03d6 0x53432189090cda) (w 0x20b447b856b10f2 0x3d602888ed051a 0xca4067810b05dd 0x6e43438dbb12ee)) (q (w 0x4b416f86490c12 0xcf417182eb05da 0x202c44688e1067e 0x10fc27f842b0f12) (w 0x23cc07a88ed0e0e 0x238c1408bf30aa2 0x14445684ef0ec2 0x1bac27d80c30fa6)))))) (q (q (q (q (w 0x31438d88d1012e 0x20b405d88f70ad6 0x9344248879051a 0x82400540fb8076) (w 0x9444ad80cf019a 0x1a34484891f029e 0x154447980f501f6 0x1e24405888d11c2)) (q (w 0x238c1408bf307aa 0x13ec38d8051115a 0x13bc3b084ff0856 0x15ac01d80c50dd6) (w 0x21e4146882d0176 0x23dc04b824d1092 0x2e06187d311a2 0x1d8400580790d69))) (q (q (w 0xec06286eb09de 0x21e4468824d1092 0x20b447b856b0176 0xb7a005c097051a) (w 0x125c15e83a315c2 0x128c1ee80c68077 0x1846b087d30abe 0x240c4a78b1b09fe)) (q (w 0x27e44c18a05049e 0x14bc110891f13ae 0x1a3434986950a9a 0x251c69c8b7f18e6) (w 0xec17182f105e6 0x21e4446849706c6 0x108c476882d0ad6 0x23dc468800b1142)))) (w 0x2ec02888ad0f12 0xee1268849051a 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,18943669410329915909079727572120764447),(3,31738066279019207557824551),(5,133054799429664),(6,1026919682631073927),(7,9664774160),(11,1753174),(12,1094496220117393614),(13,8377647825138995449960361045000223),(15,127242025229758921382625287),(16,1425454),(17,279794095989244148338743451662),(18,126455515504777),(27,127008962429102),(28,12215115830),(29,133055403409440),(30,13356040329),(31,941362284558819465),(32,2535548817783202240660741470543901),(34,11806704430571753766944),(36,827043686533867342118183862342),(39,106390084321065885076029457),(40,133056410042400),(41,309517654212968340240143351840),(49,7932942212247137140871),(70,8929282601847367581903),(72,4685546137609459657245335354990652),(78,8486470663288824971407),(84,7674741838959682371724),(87,309514329630138465305336471574),(88,708186330525489717430808944659),(92,133051511095351),(93,16241582194),(94,15704367200),(95,127242468005662085500534803),(98,1072111387911702669827462397966),(99,307042076882487431396084695084),(106,117659959279639),(111,118477903405421912725274630),(121,8523413693231168536719),(136,27808651491859996669722653),(137,856720401243413320762238025787),(138,73450656103665879947215002),(154,279798327561762279809043578897),(155,7932942221043364503687),(158,6125797787819870336855373083172906),(160,6936786507619185672332),(163,8597223194671707512982),(174,702614320642777113),(175,34156102417216046910119953),(177,3579078221848289452046),(182,10604380193),(186,11806479192865622130720),(189,31738066224965565326655522),(199,68915671633582329186009230),(200,2069018727022511956627962493747206),(201,1368198),(202,1400966),(203,103915862737067),(204,1859718),(209,14905419600110310195234),(210,1384582),(211,1417350),(212,1482886),(219,194621209362531),(223,11142297321521979711530),(224,10847144912192706764806),(226,792729753027199111),(235,819750800968704134),(236,1035923583082487942),(237,1035927981128999046),(239,2535581004225145997741678519263246),(244,896306371543924372040243961903),(246,1445724207648178236),(249,1053962166686457949),(250,128104850071694),(252,133605830910133),(258,1040445877024596103),(261,13355924648406880313355),(262,309519165923766780676683456544),(263,8634008573885262643335),(264,10994736881380184383498),(269,8707921672960638042284),(270,128654538801323),(271,1053944579131490446),(277,212523165492200682788326650029407069528578917757329434),(285,1067478468093370536),(291,411078048925822023393198867443441444667426),(294,16241279031),(300,100067437764751),(302,6494042137350181625991),(304,792727004046802990),(305,96722588789153246367678496),(321,71635164107590728847581198),(324,1040455772629491847),(325,828762948562706567),(326,16241778802),(327,11585073225236054728730),(329,1271288134118283426971757827006145081196797986),(330,11289920815357093109778),(335,102266796671155),(336,133053122248883),(337,8929061901823307538601),(340,129207784276102),(343,500184299868538469886584078382),(344,411078048925814595148352666896638757109794),(346,63140865383266934065693321275441217602),(348,103916131229862),(350,73148572348830995663216790),(352,1044962121572802695),(357,37781330205429361757511722),(363,828762947891413043),(366,40379986145916227773438749987652812950),(398,1032515439619671655611281924127),(399,710651029405472784137509625887),(409,1058466322915647623),(410,7362824205291480153206371719323709),(411,1022604971449958754996294475818),(412,1288112508703596570),(424,117570471193471488694116358),(425,14499591248083033849922),(434,16617114724944771795730637837180223498),(435,309514329630174497402702397472),(436,124806851977367),(438,8928935763094683385881),(439,12027736550504451858438),(440,8634058129426230091926),(441,8523422699330979070151),(442,103366643630214),(443,1040450275608436886),(444,972895730502393991),(452,579425459663930110100766834822),(456,309519165923712737481087778833),(462,133604757168309),(463,8670996655768945770638),(466,127007083249801),(467,977394931881607310),(468,1049465170907709608),(469,1094502817254269082),(470,1094503917571063974),(474,9003105606939157643476),(475,12214255646),(477,309519165923712737481155018784),(479,7343049349592778218679346689310730),(480,12175328513094859710491),(481,12175328519691929477130),(487,8966171583096624423118),(493,71946493676246668789299004826024402958),(496,153824247165813226898073070772647151149090),(497,15200626076826045120544),(500,968374537145409707),(501,129207784546474),(508,1941645),(519,1058460275534569670),(537,1026937277300465809),(538,14027440272),(539,12987016787981905813536),(542,123615100291544634567647238),(544,1053929182612791326),(545,11806479192865420779552),(547,12470512451469814947858),(553,73450729886136926427529384),(556,127008761045161),(557,95662813470735),(558,2957581),(559,10604478497),(561,101167352111271),(562,532377691032703401500782886926),(565,968391031765778567),(567,7859263338288086687922),(569,101167352111254),(570,133605831155925),(571,240188176272882659873069162527),(572,8965959893569615552647),(577,1094503917571203273),(583,119310837670039),(595,247614909629780805311978291224),(598,14564376781),(601,124808999461015),(624,1585388571379499040),(626,2028478672963555933725056765018140),(629,4685689757393953241241532473016346),(630,824254950485975175),(631,12987016787981636993041),(635,96768432914478),(640,2535581007247682056356713288040480),(642,1094503917570875561),(643,277331515939561726010775109666),(644,16242262243),(645,282280554095039643588122443794),(647,15705358563),(648,16242229475),(649,569508638951760751625241067562),(651,6775032974612055878588697816588302),(661,932356185285451857),(664,279803768724178326555627741209),(670,1094503917570736158),(671,8523418197380820164758),(674,1094499516571639980),(680,1058459725644046478),(681,1621353597059530792),(684,1099011914909573335),(686,1040450275608494287),(688,932347937874485393),(693,1089933789570146351),(694,289712427268365146958739079202),(699,4612095886679368613917),(705,309519165923766794971609792538),(706,968374537145081902),(709,1094498968896454834),(710,7708172341677700124820318760296474),(711,1058458625931321514),(712,15906717868),(713,15906472108),(715,1032515441575152628765896966170),(716,113261912186958),(721,1294369),(722,86742825904327642453377050),(726,16616688732437931716369072554770653190),(738,1675403390463148084),(741,874040981626041832441477595162),(748,1751962934055714870),(749,20771479611373918284407259527203119136),(752,1058466322915647630),(753,14020088509750865256508),(765,14351864145614343323654),(766,279805582297415729878999031840),(767,14499438098204019736582),(768,128658095661223),(769,14315123789751604543522),(770,122406174417886809864421391),(771,15089733908562725388294),(772,15089887040847405711394),(773,3023169),(774,114859759342597481028821024),(775,3547451),(776,37782916774058281973399612),(777,14499591230488700059682),(780,981897974974726225),(781,3481873),(782,3514641),(783,3547409),(784,14647165183078376472610),(785,117269494144196338226946082),(786,8966176069101918019757),(787,13578424996245335941165),(788,8486340029207381065789),(790,3449113),(791,3547417),(792,856725237389422652494229135419),(793,842260552030011537),(794,3318043),(796,3416349),(797,14508844018487257410486286),(798,3023135),(802,3514655),(803,1950141653927059470),(804,14794739135668052885538),(805,1765473732937826358),(806,1837531326975754294),(807,3187015),(808,3186983),(809,133606032556210),(812,11585037196439035723823),(813,3350823),(814,3219811),(815,3219755),(818,10551893412126692392977),(819,34155069282441135797829663),(822,3481903),(824,34155991687194967395319822),(825,1044962122378436783),(827,3383607),(830,3383611),(834,37783211994004011390222362),(836,3350845),(837,1097795),(843,3547457),(844,3219787),(845,109412398870107956041179215),(846,14647165200672710262850),(848,14942313105852063088706),(849,15052993570294320398402),(850,1094477526137757847),(852,1097829),(853,129206173704365),(854,10604298270),(855,454634856505781752285016908601761049657410),(856,15436136550),(860,1094495120471548039),(862,3481935),(863,3514703),(866,708167594758010030823435526176),(867,86441110935733452277014553),(869,3383639),(871,52174511276858908223245567086349860904),(872,12802603372845937917984),(873,8523382168583667310797),(875,3514715),(877,1044962122311065775),(878,1097840),(881,1589806406348177440),(883,133605831139541),(884,10470080540),(886,824256049930616982),(887,15704572010),(889,13356496664934795034666),(895,1089990971020664967),(896,3416427),(897,32342381650910976496230442),(902,1040455771018879081),(906,1040432681274704047),(907,264946977058590268120166260767),(911,35365286459720864111280180),(912,3732416480631746550397719739105311),(913,11585118278274758623261),(914,102266997989527),(915,1026919683100868776),(916,117659959222415),(917,1053945129088696474),(918,240188176272918688670088126495),(919,34156139261156903793066016),(921,10551929453568162258970),(922,37782510941182860168790047),(923,14020088509750529499165),(926,1179681),(931,1026942225639629000),(936,113259362132049),(937,13577312602189237706800),(940,810742502202146832),(949,1097752),(950,113808983597131),(960,98967590600728),(968,86441553765684210439553055),(969,1044962121035997319),(986,133605831188693),(987,133055538471123),(1003,1040450275608486031),(1004,10551893412126692425745),(1006,12214911030),(1008,12483346490),(1010,1097792),(1012,133605831123122),(1014,13825523790),(1016,1032515441575152628214060523546),(1018,14630830170),(1020,1097824),(1021,24181431311140196295327758),(1022,1876102),(1024,23879015370781403396653070),(1025,927828391167139870),(1026,1589869078779486234),(1028,127008761307337),(1030,85769423659067),(1032,98967590600828),(1034,34156139369260888915304480),(1037,282280555164973319511150526504),(1038,1044962120432017454),(1039,100953275899579284265820174),(1040,34156139337730741036646417),(1041,8929061902373466005673),(1042,819754099772031030),(1043,34155991763780352463994912),(1044,34155991763778151293124625),(1045,34155991763778153507848224),(1047,932333094467453073),(1065,963872581348958266),(1106,126458468679770),(1108,11142306355109513519118),(1110,16242229462),(1141,53331750412321),(1150,1094495120471548102),(1152,123314123386405014953541657),(1153,12322934001327489499206),(1154,125359158403281),(1155,716158662817300544),(1156,3383583),(1157,2629919),(1158,1445673074652561430),(1159,8707921672962785788108),(1160,1292568831210160160),(1161,10551947470165694996502),(1163,1040455772629557383),(1164,1292568830941724704),(1165,837722313356206107),(1166,1094503917638443206),(1167,3383599),(1168,12986944725439260139551),(1169,2892063),(1170,279803768576604364068803043350),(1171,1035907085978312785),(1172,711647912471961630),(1173,111611974123661),(1174,19647258394225192691089440),(1175,1058466873409683663),(1176,1059731987518848873676346228762),(1177,972895730972352647),(1178,972895730905047175),(1179,8412692695292820635790),(1180,3023183),(1181,3547423),(1182,1058448728514674830),(1184,1094477526137757846),(1185,11142189231282564972561),(1186,37783101309046414865981457),(1187,11806425149669892284448),(1188,981870488190722141),(1189,6973711533059362496566),(1190,927827290380312637),(1191,12322785372643577421855),(1192,10551947467966604615705),(1193,126456320155706),(1195,10551947470165694996494),(1196,86441775180659589822799886),(1197,11142315338119512449038),(1198,968374537145409671),(1199,1044962120431952007),(1200,1466502),(1201,968374535870169230),(1202,11806479192865622130736),(1203,13423141001),(1204,96718677547955175890878481),(1205,14508844018487257410486289),(1206,10551974489564368805902),(1207,102266998014131),(1208,309504657079788838461712367642),(1209,7490080713748104462364),(1210,34154552733070276633559054),(1211,14508844000472858901004302),(1212,8523422700980246069390),(1213,19647258394216945615552526),(1214,3121505),(1215,842272098311438490),(1216,1292601819780579388),(1217,3514721),(1218,2892097),(1219,1445708812874547232),(1220,24181431311148993462222862),(1221,31738103154494604124217358),(1222,1292586425543950368),(1223,3121473),(1224,3383643),(1225,2892123),(1226,100063074852921),(1227,3416379),(1228,2580767),(1229,707150362641645626),(1230,12986944727088460570656),(1231,1873550777474744352),(1232,1097852),(1233,2373324208111935957114982991675444),(1234,1040449725382910154),(1235,29319845722916825407553568),(1236,116561924391046),(1237,126454306627612),(1238,8486326530506415587462),(1239,14362787904),(1240,117659959279646),(1241,3547439),(1242,14362787964),(1243,1040432131183337622),(1244,2892119),(1245,3416445),(1246,14315123807345938333762),(1247,16309330098),(1250,986391133402873998),(1251,12282151046),(1253,1012654900665982928595003195398),(1254,16242098240),(1255,12214599767),(1256,1094504467595583658),(1257,19647258394225192422604814),(1258,1040432131049119886),(1259,3383631),(1260,279803768576604378913216659487),(1261,29319698112943135964528654),(1262,3416411),(1263,968388282987126926),(1264,2744607),(1265,29319661219454985995280398),(1266,1044962120432017583),(1267,1040432130981970062),(1268,85766269542459),(1269,8486340029205837258813),(1270,8929061886975671803965),(1271,932341891634348167),(1272,19647110820264355939139598),(1273,1368215),(1274,981870487116439579),(1276,3481969),(1277,12987489698378708287520),(1278,14631010397),(1279,3383659),(1280,1040445877024571527),(1281,11806208971939372072977),(1282,19647110820272602746191886),(1283,8634058125027915120782),(1284,1053962173465280654),(1285,3023211),(1286,34156139382775536758947882),(1287,2974017),(1288,1053962723422486682),(1289,34155991763780352531103776),(1290,1058470170803519662),(1291,68613440138143526198296711),(1292,102816753819802),(1294,96768164479022),(1296,2028404384168011861222355525255174),(1297,2170465435547780508135207559380998),(1298,2398346971400487747601),(1299,19647258394225192691040270),(1300,936862532081139847),(1301,101167352037510),(1302,19647258443769736394440730),(1303,1040428282691068039),(1304,6863008486290155315225),(1305,990912328639144095),(1306,932333094467453063),(1307,129207784259693),(1308,8670811983992216232071),(1309,1058466322848465038),(1310,1508768004556062768),(1311,96218408665131),(1312,1058448728581857422),(1313,1089933788496535585),(1314,3481963),(1315,1418692713071067178),(1316,842269349196808334),(1317,96218677321870),(1318,68916852234211894783967389),(1319,932341341542989959),(1320,113810124955694),(1321,95667175825457),(1322,79169199677487),(1323,14020088508102268911676),(1324,968361341394993287),(1325,1058470169796755610),(1326,8486470663288824971398),(1327,1094495120404332698),(1328,13577366650333239574576),(1329,1040449725315760270),(1330,702630265642000443),(1331,118211594215559),(1332,8966144560948835467414),(1333,127006881996969),(1334,87420771614784),(1335,99517681959056),(1336,968389382498336903),(1338,932356186829086879),(1339,1094477526070509718),(1340,1094477526070542490),(1341,11806479192865622065184),(1342,111527207249060129654824974),(1343,3023201),(1344,1094495120471548054),(1345,1292583126337929242),(1346,1094498968963555482),(1347,118211594494102),(1348,6715263390866586460175),(1349,8154384215269987958920),(1351,120410617782426),(1352,10551929440923711389721),(1353,1094498968359362743),(1354,124807925784691),(1355,27808651491856696322809878),(1356,71032915212461105579409543),(1357,127007620407462),(1358,1292566082363932698),(1359,118211594469399),(1360,11806479192865420607517),(1361,8523368657782637453447),(1362,13356005721448725102666),(1363,12986944727638752886807),(1364,122407096840658888262115334),(1365,2028466291749516060052333485178886),(1366,309517351944682983435171766286),(1367,8296213655892576140887563882840074),(1368,1292586425275514912),(1369,29319698112917294823981070),(1370,10551803340134145040406),(1371,68916704768358342830153928),(1372,1040449725517127830),(1373,12765709902292852490266),(1374,1053945128820097158),(1375,29319845736440270149648410),(1376,986402131606118542),(1377,1099011914909311159),(1378,127008761110697),(1379,8966158069546815512711),(1380,1002758937318736161087940681743),(1381,1058448728716075162),(1383,819708463931842614),(1384,100066766602391),(1385,29319698112943136233275424),(1386,133605830877365),(1387,29319698112917294823981078),(1388,13577312604388730871887),(1389,1094478076094898310),(1391,12482723873),(1393,10551785325185745502233),(1394,11806208973589042167833),(1395,133605831123154),(1396,827009236169709322316370542671),(1397,73450914556265487358607560),(1398,122105197422654854925770786),(1399,1585381974309830688),(1400,102816485294234),(1402,1053910488633172043),(1403,1589788262728417302),(1404,4612122915974116999197),(1405,118761685926023),(1406,12214730839),(1407,927841585306673206),(1408,968389382498762887),(1409,123617277192009961460531234),(1410,12214525976),(1411,601708682971479263127449272524),(1412,871610736541905742518072639502),(1414,130567567578587403869487118),(1415,4612172457219889520669),(1418,1562802403186180128),(1419,109413756493959),(1420,4612122915974116933661),(1421,111225344855148633803726895),(1422,8486331036855090659496),(1423,128105386918038),(1424,8560329705974331457736),(1425,788225053955334286),(1426,842269349196734606),(1427,936862535235461255),(1428,6715317473095985897526),(1429,133604757135541),(1431,12765561280205473407007),(1432,1058466873409683661),(1434,29319845686895725909377038),(1435,309519165813032273038830600224),(1436,1040450275608510671),(1438,15680295474736128606282),(1439,100953939450947229094297614),(1440,1058449279075868826),(1441,2974049),(1442,1094503917571096746),(1443,7600878300365559554063),(1444,1950076232918024206),(1446,24181431311140196295327761),(1447,34155069322960886986653713),(1448,309514329630138468605683433504),(1449,1040449725516931207),(1450,57491443542417847953778846112267059206),(1451,1044962122311327951),(1453,3691638735738239548982752413351968),(1454,91282459710525253729247246),(1455,113809185431598),(1456,19647258430245742634549270),(1457,1094503917571219669),(1458,129207784677578),(1459,1058470171944542412),(1461,11812593834),(1462,1094478076094898330),(1463,10551893420373096783894),(1464,720663361621205127),(1465,8966099523852983263413),(1466,86441406191725022686732313),(1467,13577366650333239771216),(1468,824254950418817166),(1469,1040455772226789511),(1470,118207567044691),(1471,34155991687204313848217632),(1472,12765709898993713274909),(1474,1040455773166362759),(1475,12617998470),(1477,118209513775255),(1478,1558361475721683018),(1479,282280554205729115229634494482),(1480,11806353092076122865689),(1482,1044962122311000233),(1483,1558361475721682970),(1484,134155989614649),(1485,14020088505352482938909),(1487,1040455773166428295),(1488,8412701696994047139994),(1489,1094504467595583690),(1490,1589821252104241226),(1491,31738066224962816010682402),(1492,37783211944482009621430304),(1493,2292152473388800892537029227970585),(1494,8412683685340961161351),(1495,29319845736440270149992480),(1496,8670987648019868508330),(1497,127008761258150),(1500,1040450275608019079),(1501,1089973926376063130),(1502,29319845686869884500394006),(1503,777500098112323837167787278395),(1504,13577366650333038387277),(1505,13577366650333038239821),(1506,123616834470152191827386402),(1507,10588994098295986184221),(1508,1094477526137757862),(1509,1040428282691272873),(1510,10551929453568162258958),(1511,1026942225773822109),(1512,12349530246),(1513,2150183021712667094620374800023562),(1514,1040450275608092807),(1515,127008157253798),(1516,8929070911221921120426),(1517,972895730300870791),(1518,10551947455322220896270),(1519,968382783818088598),(1521,309519165923789306921090285597),(1522,8560329705972183711912),(1523,1089973376687325334),(1524,8929264565456209174663),(1525,1585386372356243488),(1526,968388282986668167),(1527,1360178899908419598),(1528,127008023060630),(1529,125358889951436),(1530,118761685827751),(1531,846779545021571229),(1532,1040450275608289415),(1534,927820692370874383),(1535,12987070831177098764368),(1536,103915862761628),(1538,827009236169938983353821290570),(1539,118208171532384),(1540,1094498968359354550),(1541,8412683685342639022215),(1542,1094498968963571890),(1543,8966135553749580988598),(1545,109416420462973059682918430),(1546,1040432681274695830),(1547,11745214598),(1548,8523413684433464967302),(1550,1040450824424702118),(1551,1040455773166624934),(1552,69823804979453883109982342),(1553,73148498426729119146492038),(1554,837748699420827695),(1555,129206173147179),(1556,125908511481958),(1557,96718234826095207838384153),(1558,1044962121573064870),(1559,73148498426729119146492047),(1560,127008760782983),(1561,57128054056024804384047118),(1562,100615985487958),(1563,1040455769877831815),(1564,824246153319137366),(1565,127005942538399),(1566,1040445877024710791),(1567,15435751488),(1568,15436791872),(1569,927828394320977935),(1570,15436529728),(1571,126457663111246),(1572,15436529760),(1573,13577312602188029493265),(1574,15436529776),(1575,702630267789516861),(1576,122408351372412926619615298),(1577,15436791990),(1578,7600896314770914394139),(1579,837756402579406875),(1580,12987070831177165439005),(1581,160949132097932079029763121166),(1582,119861130215514),(1583,15436791920),(1585,15436529788),(1586,126456052301854),(1587,12322934001327489499150),(1588,927803650880184367),(1589,14362140768),(1590,963883576465236046),(1591,927828388952268815),(1592,163425616307353245215308726278),(1594,837768498281513018),(1595,986391134678106271),(1596,102816149790893),(1597,128649974718551),(1598,309519165923762285324668370958),(1599,98967590600768),(1600,6899893027719043416128),(1601,96217938911296),(1602,8523413693231168536710),(1603,1094503917638443174),(1604,102816753819818),(1605,101716571013289),(1606,127008760971335),(1607,837765749569536142),(1609,119857237205085),(1610,8966135551550222180502),(1611,111234162421339913628229664),(1612,12322906976431257542726),(1613,12322906976431257542670),(1615,73147945028910507017625755),(1616,968370137823658119),(1618,118209782210694),(1619,8929061901823173116039),(1621,37782510941183411468107802),(1622,968374535870095503),(1623,127008760971369),(1624,1630427866926506026),(1626,972895731106365598),(1627,1040455770549117063),(1628,792729753027223687),(1629,788216805940387870),(1631,96768768532615),(1633,819741997962567710),(1634,100066162270238),(1636,86867928686625),(1637,117658348216350),(1639,126454441336862),(1640,12765628834750780792858),(1641,990912328639144093),(1643,981871586695684126),(1644,86871888371745),(1645,1094503917571219657),(1646,279807093454708262015361998880),(1647,34156139369260889183739936),(1648,1058472916629209118),(1649,1053955570891857998),(1650,115459191160925),(1652,788217355561607201),(1653,12987016787981637378080),(1656,8634058124475004092475),(1657,8486470661086043488339),(1658,101167351849095),(1659,309519165923789313519502458912),(1660,8965941876972216959040),(1661,13356005721448725102634),(1662,702614872478982169),(1663,101167352111263),(1664,824254949747777678),(1665,927820695659610193),(1666,936862533691826311),(1667,1094475876803190950),(1668,12684853382),(1669,309519165923789311318398599185),(1670,12765628834200420999194),(1671,13355924648408021327914),(1672,1058442681200779430),(1673,117661100130455),(1674,124806650757288),(1675,8412557571359201657000),(1677,104576695564622343550132250),(1678,1012654900665982928595003260938),(1679,990912328102273181),(1680,68915671624569631903293594),(1681,981863890114289680),(1682,1094478076094898346),(1683,1094477526137757831),(1684,68915671629080378624761991),(1685,85769423691837),(1686,7932924208295196155934),(1687,1044962121572728967),(1689,240188176272918693068134367257),(1691,129207784399023),(1692,279803768724178326555694850080),(1693,1040432681274720431),(1695,117658348314654),(1696,1040418382992457758),(1698,124806986391724),(1699,118208171532312),(1700,100615985487896),(1701,10551929462364255281166),(1702,1026919682631098536),(1703,927840490828922958),(1704,126458467868762),(1705,126456320385082),(1706,981897975645864011),(1707,279805884750195533073965260814),(1708,128658296430698),(1709,819754099772031091),(1710,264946977058585753522872246294),(1711,96218407903275),(1712,8929151952371149299727),(1715,15436529688),(1716,126458468417626),(1717,15436529779),(1718,119858982183002),(1719,12214755424),(1720,98967590600800),(1721,85771571437601),(1722,94906506713487256108621874),(1723,963872585442344983),(1724,225322920576877649162462814225),(1725,1035926881885814886),(1726,7600896314764337471503),(1727,117661569540174),(1728,279803768724178316658479456278),(1729,12322780866295170981919),(1731,1094498966815842487),(1732,133055269535772),(1733,73450914497709894297575559),(1735,11806425149670160719904),(1737,11806208974138932191257),(1739,197919140020263),(1740,927794302950825999),(1741,23878056036510077672480790),(1742,2398328957001978265617),(1744,9664077871),(1745,11806970107764993884208),(1746,1059696320886729280101571313679),(1747,1099011913835569335),(1749,264946673646399610962649014289),(1750,8966158054153451397289),(1752,11806618804453869215776),(1753,1094503917571096749),(1754,23878388113937700028153887),(1756,11843318655411913613344),(1757,123315045737123898500644930),(1758,117658213605404),(1759,810742502202245148),(1760,98967590600816),(1761,981870487184056384),(1763,1026919682966642856),(1765,10551803340134145040398),(1767,601707776203323071159241900200),(1768,12322861933837510909966),(1769,1053944574902657067),(1771,129204831371294),(1772,129207985717422),(1774,7516987425),(1776,73450656238788712510881960),(1777,981883686357368922),(1778,133056343687246),(1779,15435980864),(1780,927827291655610446),(1781,10551749296938616537105),(1782,85769423954013),(1783,117656066465881),(1785,15436791932),(1786,1035883995898519639),(1787,8043708236831480209423),(1788,128656685768782),(1789,85769423953953),(1790,14020579451587936239676),(1791,10552235715935009497113),(1792,69521167673662056447795350),(1793,8412683685340961185927),(1794,124808999657623),(1795,46849454574777929994330134),(1796,1053944575707963435),(1797,15435980912),(1798,16242229360),(1799,1040450275608486038),(1800,15436054643),(1801,69823878775441777262977166),(1802,1035937327380496551),(1803,111225787599529899735777297),(1804,1040455771018895529),(1805,128658297241706),(1806,117655261159513),(1807,702640713217220636),(1809,126458199769116),(1810,963856088674541596),(1811,824246703410520199),(1813,968374535937319057),(1814,1094495120403849351),(1815,1099011915513651410),(1816,100616790859927),(1819,86441406101644783734988825),(1820,70729023284802011896602667),(1821,932345738918355079),(1822,1040432681274703918),(1823,12987070831177367224352),(1824,8043428996612623147089),(1825,1414224295265525786),(1826,73450730016758360065032392),(1827,1094495670428688586),(1828,11585118260681968443421),(1830,15827815375332908326944),(1831,463043377573595008880301309966),(1832,13614206068893428342816),(1833,100615985348694),(1836,1035914782559707169),(1838,85768417288256),(1839,9664208929),(1841,11806749441829015871520),(1842,125904685375521),(1844,11585361481450796834863),(1846,8929206034605582499975),(1847,113811198828678),(1848,1040450275608486022),(1849,13577312604388730609711),(1850,777488611213829415970521333810),(1851,968361891486376071),(1852,79172353925153),(1853,1925254),(1855,6862837375893064073265),(1856,1414215499172503602),(1857,932332544376094855),(1858,968387730009702535),(1859,460568704576237018929451892768),(1860,1058470171273437386),(1861,1040432130646196270),(1863,126456320933946),(1864,264946674421302480245042307086),(1865,1032512722968162813316231036954),(1866,118761685377159),(1868,12765561280206010277919),(1869,15435563063),(1871,37782879758955350617096239),(1872,128658296979562),(1873,19647258425742143007178777),(1875,282280554095039643588122443799),(1878,859185701154617269142688104474),(1879,859185698018648258062359674903),(1880,15237960914989107077151),(1884,14056981969858187427872),(1886,309517351981630540618521722909),(1888,126456051802145),(1892,114856586921469712085499963),(1894,97022716900882642953830431),(1896,126456052187152),(1901,917537),(1903,15348200029416728420384)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2539082 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1cc1ed86eb09fd 0x223447087d306da 0x20b42b588791016 0x234400588a10846) (w 0x25e146878911ee 0xb7c0c18c9f13d9 0x3584171896302ae 0x31419f833d00c2)) (q (w 0x126c27f86eb0d2e 0x228421180970076 0x15ac02888ad0016 0x2344126884911ee) (w 0x2ec146882d10f2 0x2e46888791486 0x292a01dc3f10ae9 0xba419d40518432))) (q (q (w 0x2ee0398800812f 0x363a061c42313b5 0xf6c38d40f5864e 0x3fe08f84c881f7) (w 0x12d2096c0e10fc9 0x389c3a641bb89a6 0x25820dec15b02ee 0x24e420341eb949e)) (q (w 0xa0607387e4849b 0x295a146c4d310dd 0x7442a442ef8626 0xb84184826685f3) (w 0x349c64f82de869f 0x2d0c34d436b81c6 0xe8e0068c1686db 0x1d5c4668dab0f8d)))) (q (q (q (w 0xea61d883a887bb 0xfc60878a8312ad 0x3a8a200c5cd1af5 0x21bc41e877d13ea) (w 0x35cc72f886e8863 0x13760b38ea2887f 0x11229bc27116fd 0x9e42ce40458432)) (q (w 0x160610a8b228ad7 0x2a422d7c5d31135 0x12140a545f182ce 0x280c02280208c2b) (w 0x18ae1718d388c2f 0x195645785d71089 0x26cc19f82c7049d 0xe545d3466b8d2e))) (q (q (w 0x29ac1c081948cf3 0x53233dc115061e 0x134c21b467f9212 0x10541e283728d0f) (w 0x13f21b9c4330826 0x135425d4691885a 0x1a9e0e98a4e8d3f 0xc2a35ac2791c2d)) (q (w 0x1840a6421d843a 0x1bd62e780168d9b 0x94c12a8e391849 0x1c262eb80168def) (w 0x21b2385c12d14ed 0x12ee1d883cb0976 0xbfa3a2c12d02b1 0x1d861908b9b184e))))) (q (q (q (q (w 0x213453b80330fc9 0x1b8430789bb0ec2 0x55c0ad84fd0dd6 0x104c20b8419025a) (w 0x2bbc20a412d81fa 0x1c2c3f28033037a 0x4b425d89910dbe 0x39743a280fd0f32)) (q (w 0xf2c092887b10de 0x21bc72e8745025a 0x30fa096c87b0f32 0x264425d84170702) (w 0x1dcc25084fb0dbe 0x21ac0ad828d10de 0x1f940708bad02ae 0x21c407e811b10da))) (q (q (w 0x4b643d812d0e8a 0x6f624e849f0d45 0x13fa146c44f0541 0x41434f44bb8942) (w 0x8a41598a208d3f 0x2c407b81e70026 0x4e0a780f9067e 0x104c20a83a10e8d)) (q (w 0x3e609084c68163 0xb7c0f3c1cf0db9 0x322c11e8dc08453 0x279a159c2bf04be) (w 0x1424706870b9862 0xbcc6e0821314ee 0x79c36e82970452 0x185c48587d88e8b)))) (q (q (q (w 0x1d7c73c87d101fa 0x28e404082b31682 0x293c44f8745127a 0xb8c1798dc10426) (w 0xa5c36e88770452 0x79e0f382e103ce 0x1b72009c0130675 0xa5e0f3822981c2)) (q (w 0xace17882f31b81 0xc4c07e816716c1 0xa5c18583110fa2 0x79c16a82e30196) (w 0x1e1c43b82b30426 0xa5c69386dc852f 0xace07386dc852f 0xacc16ac5cf1161))) (q (q (w 0x79e14b88f703ce 0x9fe0d381a504fd 0x1e343d08b2f0f2d 0x23040878860852f) (w 0x93e138824e8c2f 0x39223a2cbc712a1 0x173400547619332 0x1f4e21d84bc8f13)) (q (w 0x202e6c7860b1635 0x316a416c1ff1311 0x1064500483985d2 0x218e27e88b69093) (w 0x37aa43cc06512ed 0x9c450e488d82d6 0x319c45148a184d2 0x24443ec48b391a6)))))) (q (q (q (q (q (w 0x109c6ab48c384f2 0x23864918e3e91a3 0x178a471c5cf0015 0x2982476c33d131e) (w 0x238c00b48f384e2 0x258414e80e711ef 0x23fe2e7886a91f7 0x3aa02fc3ed00bd)) (q (w 0x387446743ed97e6 0x245613380209223 0x24fe43b8d2b0679 0x255647c827110f5) (w 0x1f1a4c4cc69113d 0x27846c1498f99ae 0x313c43749c196de 0x272673288c89387))) (q (q (w 0x27863a88d03119d 0x10424f6c59f127d 0x28943ad49f587e6 0x22c24fbc8730f9a) (w 0x8642b94a039a72 0x287e1dc87fa9437 0x22dc71b89991ae9 0x1df445387a30f8e)) (q (w 0x18545c04a2190ae 0x18564c889090206 0x17e430a853d0881 0x238c346868f1376) (w 0x48c5b6453d89b2 0x1f34193853c9487 0x174c34686150f7a 0x26c413187d08a7b)))) (q (q (q (w 0x98c3ed4a7388f6 0x171438e8649100e 0x17e411984690a3a 0x4cc09887370c1a) (w 0x40c30a86370e62 0x13642e785d714e6 0x2a84193833d03ca 0x8cc234856c8a3b)) (q (w 0x4c439b860d0bf2 0x185431b87310266 0x1ffc3e688d50206 0x2a8419e81e50a3a) (w 0x13642e985cf064e 0x2b0c2bb884c8207 0x2e8c28681ff0762 0x15f443b413193a2))) (q (q (w 0x16fc09888750467 0x13642fc85f70af6 0xc84521884c8263 0x185439881310626) (w 0x40c41987bd10e6 0x238c2eb81290a7a 0x50a081c4af0ba6 0xed4238846d024e)) (q (w 0x1142098c50d1c5e 0x121425e43b5895e 0x1a0c32286d70296 0xed42de82870602) (w 0x213408781310b8e 0xc0610b8239046e 0xec45628ad51b9e 0x27445d1850d03fe))))) (q (q (q (q (w 0x11ec2bd823310ea 0x40c3cc84af11c6 0x1ef443885d71066 0xc02119c5d310e6) (w 0x36cc1d887bd03fe 0x2b14438847b1b9e 0x175c419850d15aa 0x238c2e98873095e)) (q (w 0xd8c05d80208603 0x202448e86db10d2 0x171c08783610aaa 0x90c3128131109a) (w 0xc042b983eb048a 0x2b546e78db30762 0x238c23d850d158a 0x21c42eb8833095e))) (q (q (w 0x2ee2e988730f7a 0x3492122c73510dd 0xbc46f08c81065a 0x21c40e88bc905e6) (w 0x7fc658858a8603 0x238c14e847b1a4a 0x11a61798dac876b 0x11b610e832b18fd)) (q (w 0x1c1c49d8dff0ee5 0x11b41968b6d076a 0x213414e830108d2 0x8cc05d8875048a) (w 0x1e6441987bd10e6 0x174c47185d708f6 0x1f4205dc103095e 0x1a5c49d89470296)))) (q (q (q (w 0xec420b889e8467 0x7fc2b48cfb1a1e 0xc401485031a4a 0x162c0cc81d514ee) (w 0x238c257829d08f6 0x1f3c4868946848b 0x8cc383824511e2 0x7541718a770196)) (q (w 0x162c01081991a4e 0x2db469280fd0426 0x12bc23d832d0c4a 0x25fa119c8e3053a) (w 0x2ec25782330246 0x8ce471829d0362 0xcb4312850f0b15 0x238c14e847b1c46))) (q (q (w 0x8ce08184af0466 0xf02122c27b0041 0x12d425c857d0d66 0x127423e82b50d3a) (w 0x13ec21b84290856 0x1b64375873b09fa 0x175c41f88350b9e 0xbb43b7430189a6)) (q (w 0x363c30282ad0346 0x42408a8021128e 0x24ec0a5814f01fa 0x238c42383010d2e) (w 0x1ee411081b30356 0xcb441f87db106a 0x20f405d81030f2a 0xf6a1dac5d70466))))))) (q (q (q (q (q (q (w 0x1834301802104da 0x1a5c4dd85fb022a 0x1b8402680fd0292 0x2a9c5d78abf0dd6) (w 0x35c24080db090a 0x2ec41e84d3076a 0x8840d981ab11c6 0x20fc3ed88350f72)) (q (w 0x175c1198795065a 0x109c20340db8206 0x166c1ca817a8467 0x8442be88f3076b) (w 0x195c33081c10002 0xc8c0f086130c42 0x251c6c7863b12ee 0x1a3432189f904e2))) (q (q (w 0x373a0f0c14f1212 0x19ea1e0c1f908b2 0x1b8441b89bb05de 0x120455380fd0186) (w 0x24ec0a7814d1a96 0x238c41e84d30602 0x175c420847b18a6 0xf042868845108e)) (q (w 0x11ec62984af11c6 0x25ea177c5d71082 0x9c406a81e1064a 0x11ec3ed87b90ba6) (w 0x8442385d7107e 0xbbe2eb87b905de 0xcf4234c313170d 0x1c1c41b86970702)))) (q (q (q (w 0x7fc3a48cfb00ce 0x99c422826904fa 0x144535850304ca 0x210447183c1038e) (w 0x11ec629884700c2 0x35c0a541c78bae 0xac40d18a231552 0x24ec19e8323064a)) (q (w 0x20f2158c6971366 0x2114180c2b10602 0x20d42e988e3190e 0x211c138883f0fb6) (w 0xf0623d8c530bae 0x1f6c41a85d30601 0xc0613885d7107e 0xc0432a850d0551))) (q (q (w 0x8403783c1039a 0x7742ab8847038e 0x11ec62988e3095e 0x80433c41c78bae) (w 0x1c6c2b288f30b36 0x174c2eb82b10e0e 0x8720eec2710afa 0x8760fc850d0536)) (q (w 0x211c19f8a0f19f5 0x285c237826905c6 0x2e1c185845103fe 0x140c2868845043a) (w 0x252c14d81f9073a 0xbbc03081c7104a 0x11ec3dc879518a6 0x71e47184af0bae))))) (q (q (q (q (w 0x238a10ec29d0b15 0x11ec471821d0a8a 0x7c450c8d4c8553 0x36c15481c68563) (w 0x36e05d8103095e 0x34542e48b730bdd 0x71e6a281cb0a76 0x155c154cd130a8d)) (q (w 0x216c6838de105be 0x20c2177c1c71a8a 0x2a92180c5d705b2 0x1c3c20b89ff0762) (w 0x7842cd885100c2 0x21643ef82711b02 0x13b44b043c18afa 0xf040108715046a))) (q (q (w 0x14e442b80cb09a6 0x20c42f7854b163e 0x143442f85030bae 0x238c2d988610442) (w 0xaa21e0c5d310ba 0x174c42e847b0bce 0x20c418083c105be 0x1592154c7bb0bae)) (q (w 0x27fc0a78013008e 0x1b7c34b893b0c5e 0x134c42984fb0dd6 0x1dc442c884f0fbe) (w 0xb8c2be88570027 0x20c417782a91aee 0x143442f84af0bae 0x21743dd850311c6)))) (q (q (q (w 0x11ec05d80db0ba6 0x772154c0db10c2 0x1dc400982eb05da 0x216442787df08f6) (w 0x78403788570afa 0x21643ef85d30bae 0x1eec23d8d770042 0x238c286885f0a06)) (q (w 0x74443085d310ba 0x11ec17782210552 0x20c405d84af11c6 0x36c2e9885d0bae) (w 0x167451b885e8027 0x13ec37289f90a02 0x12240a48abe83bb 0x774214842b1556))) (q (q (w 0x91c037806b03fe 0x26cc1ed86cb067e 0x1bac36f83230d2e 0x1f7c26984fb134e) (w 0x15041b18859109e 0x218436d802104e2 0x175c41885d310ba 0x11ec3dd885710a6)) (q (w 0x21742f486da80d7 0x28ac2eb88310ba6 0x20c40e885490702 0x7762e9885d0bae) (w 0x1ac562822118e9 0x20c456a85d310ba 0x166a035c8e30bae 0x1eec1388d7d01f6)))))) (q (q (q (q (q (w 0x3ee42c884f0fbe 0x17cc24e849f1345 0x215c2698e3f09fa 0x260c4dd82630646) (w 0x1c6c38c87110d2e 0x175c41885cf0b36 0x9c442785d310ba 0x171c09842a990c2)) (q (w 0xf1c11c823706c2 0x15f442f8db30ae6 0x82098c85b0af6 0x218409882a903ba) (w 0x31d42aa854b08f6 0x174c42e806b0aae 0x12bc2eb883115aa 0x30c4647413191c6))) (q (q (w 0x36ca0eec1d1190a 0x121c42f8d830762 0xf6c0f0857d0d82 0x841388d7d01f6) (w 0x884098885103ba 0x1ac2a5855718ea 0x2164009886115aa 0x1e5c3dd87df109e)) (q (w 0x11ec06d883110ba 0x40c2e988e30bae 0x1cd446540138176 0x1ae2e987cd0ba6) (w 0x23ba05dc0871a01 0x1ae2e988a500d6 0x36e20b83e70829 0x2c9a07dc7611569)))) (q (q (q (w 0x178a081c1d91c2a 0xbf4098ce990b52 0x18fc4cb89dd1376 0x7662698957021e) (w 0x28d20f0c8fb05bd 0x1d340b6817d1a92 0xc453b417d82b6 0x17a42a342a98066)) (q (w 0x349c2878d8685df 0x48c1968d448603 0x162c2b78d250622 0x105c17783011476) (w 0xbc07380e10052 0xf061548d27053a 0x26444c184b710c5 0x36c421d868d0d2a))) (q (q (w 0x28d40968da702b6 0xcb409189fd0bbe 0xc4464480fd1a2a 0x349c171856f1a4a) (w 0xec40e780210392 0xa74170802b1476 0xc0420c8d870552 0xac0ea8103082e)) (q (w 0xf0417081c9039e 0x4b61548d27053a 0x143a015c02b08f1 0x353a177cd8705de) (w 0x2db450c823705e6 0x24242f880fd14f2 0x24f401089470d1a 0x22443e0816705de))))) (q (q (q (q (w 0x29dc07380e10eee 0xac69382e30552 0x1e72177c869113e 0x31b457c8625065a) (w 0x22546a78bf51146 0xb8c15482f10bd6 0xbbc0e488691a4e 0x177c2dc4301825a)) (q (w 0xbbc0ea83010a1e 0x4b614e8d27025a 0xac4177cd150ca5 0x7c414e8a79046e) (w 0x6646c342b1857e 0x1a9215fc29d05b6 0x4b415f81991b0e 0xb841588b6c825b))) (q (q (w 0x2daa158c29d05b6 0x78416c42bf860e 0xc06070815883c3 0xde2183c11f0102) (w 0x7821bcc36117e6 0x8ea1e0c1c905e6 0xbbc6a6423b8a46 0xf9e22780ea85df)) (q (w 0x3034227853f0a1d 0x11be1388dd288db 0x3af205cc5d10171 0x59c41c447189b2) (w 0x11f60c68bd288f3 0x234216ec2dd1571 0x5ac09a448580d2 0xb761be82dc826b)))) (q (q (q (w 0x33aa048c4d30121 0x9bc4b544b78936 0x71604281c489b3 0x113c24c83830331) (w 0x14762198bec8a03 0x30c41be8e1317e9 0x53a29ecc21183e 0x1a43af453f8196)) (q (w 0x23bc07d87cc8a8b 0x3ec3e1456d8f52 0x15b42e9879f116a 0x13244cd87968adb) (w 0x15be25784cd09c6 0x1f322bbc5cd1195 0x1ac4a945a99996 0x172639285ba8b8b))) (q (q (w 0x69a2f8c4a115a5 0x5743be461381ce 0xc7c4ac415d99b2 0x164c487431f8636) (w 0x1dec068883a8c2b 0x2e540fd8bca8c43 0x18de59280208c5f 0x1d343b18b510ea9)) (q (w 0x2d443de46498e96 0x194e3e287bb0faa 0x1bb232bc10f1a19 0x84c133466183de) (w 0x19e60308c430042 0x18da33dcaf51189 0x18433c868380e6 0x23e433d88b28cf3)))))))) (q (q (q (q (q (q (q (w 0x17543ee46a59146 0x191449846cb8d62 0x1d5c6818b4c8ddb 0xee43e38895119e) (w 0x1c7645b8895119a 0x1922392c2c902e9 0x137239bc7570ea2 0x275401047618636)) (q (w 0x1f4413c87428f3f 0x194e32988098f7a 0x228a412cd990f8d 0x1cc44f483989a6) (w 0x1d8443748638fa2 0x1e5c19388649167 0x20e444948d193d2 0x24360c18e269073))) (q (q (w 0x167c2cd84231bf1 0x14e18d80529297 0x8ee2b8823b0af1 0x5f6437817d0fc9) (w 0x13e24a9c2710041 0x21a2475c4fb11d6 0x21824b5c8770846 0x8542c749a38846)) (q (w 0x25840cc85bc8b1f 0x36ea4eac44f15f6 0x283e27d84ff083e 0x17e4306822d0c05) (w 0x28ae19e833b03ca 0x275451ac3c917e5 0xbf41438c0d0a1e 0x235c72384c701fa)))) (q (q (q (w 0x2fcc35c4a37889e 0xbf407e8a8f12c2 0x17dc2df85bb050e 0x235c2278a37099a) (w 0x36ea51bc9bb132e 0x10dc6758b37072e 0x1a3413884230036 0xc6c6c786951306)) (q (w 0x12c111847c9487 0x11f2539c2fd05f6 0x8aa004c50b0012 0x57c422422b8726) (w 0x57e42387950e92 0x5a1c9c0610d05 0xba4436447d8ba6 0x5ac461450b8ef6))) (q (q (w 0x1d7c0b583da8d07 0x201c46e888b1b42 0xb8c5b0416b90ee 0x1eb2461c2d90196) (w 0x15aa0b0c7d102c2 0x9c42ce456b884e 0x90411c8d24951b 0x13f411584fa8473)) (q (w 0x1a3436f833d0676 0xc6431f89090c72 0x90652f80188457 0xc661eb83df0ac5) (w 0x260c348812b0125 0x5ea095c42d0c3a 0x261413143d78a5e 0xcfc4b28ade87bf))))) (q (q (q (q (w 0x1df40bc87728ac7 0xa0c2bc461d8eca 0x179c2a042838ae2 0x2d8c66d836092cb) (w 0x30f401f8034954f 0xff453680e11c76 0x1e4a01fc38103aa 0x10e2536c1d5163e)) (q (w 0x29b40148a0101b6 0x21cc3c985550702 0x2d0c27f44398ba6 0x21bc2d185690942) (w 0x8420c83b1040e 0x81420b884d043e 0x152428183fd025a 0xeb443a877300f2))) (q (q (w 0xfc21c838103aa 0x21cc3c985550aae 0x1f9443589cd0ba6 0x56c71d85a2807f) (w 0x4845e7892e8873 0x29b61ab839f089a 0x2982555c10f0979 0x3a0a55ac8771b42)) (q (w 0x43c3de8acd81c2 0x1941ed4add81fa 0x47c5664adf84de 0x28ec0148b1e95c3) (w 0x2bbe0ea83810f26 0x2bce47783270f51 0x2bd61fe812d11ed 0x2b7a57cc5e903c1)))) (q (q (q (w 0x1d6c44387ff11aa 0x7f468b4adf8f9a 0x2c2e29082df05c2 0x2d9c40883671bc5) (w 0x31d468a835d0942 0xfc0068d710f02 0x2bd410f8c8f002e 0x2140e7826504d2)) (q (w 0x269c51047818872 0x15c2588c9fd11a2 0x144a1fcc92b07f2 0x144e00b88d10ba6) (w 0x50449589f500b9 0x28ec19781270a26 0x1e4c67f8b17030e 0x1e040fd81f716f2))) (q (q (w 0x2bd410f8c8f007e 0x73c1328a4f03fe 0x26409f405d810a 0x9941428d050142) (w 0xb7c15c81ad010a 0x73c17882d90576 0x2c5c51d8127191e 0x33fc04281cf043e)) (q (w 0x26657a805d05e2 0x128442980fb0ecd 0x2c445108def1c4a 0x5c01f809911a2) (w 0x33fc21c826504d2 0xb6414382df0196 0x1741788b171476 0x2140e78af5043e)))))) (q (q (q (q (q (w 0x2661ee885680bb 0x232c42e85db11dd 0x386c2e9888711aa 0x2a4207dc01718be) (w 0x21843e88ae50b5a 0x1e1c44588dd100e 0xcfc136826b024f 0x5c01f8011128e)) (q (w 0x4fe02e802115ea 0x441358271024d 0x49e424882a8023 0x21743c9854b10c2) (w 0x53c03080110ba6 0x214c6bb87bb05da 0x5c01f877110ae 0x4fc02e802115ea))) (q (q (w 0x1e4c2a581268023 0x174010803f04e2 0x4fe0a2806a824f 0x29b418d843313ed) (w 0x4fc07d88ef0bc2 0x238c01f812711ae 0x17401081450ba6 0x2bd400b80d30942)) (q (w 0x7540708b1e824f 0x374c1d88a46827f 0x8420b831b0cb2 0x83c01488f9050e) (w 0x1e4c58f85e905b2 0x23c443089170a06 0x5061c081d5075a 0x23944078e09048d)))) (q (q (q (w 0x446c78a7b062a 0x1c6c34b89b31276 0x5041388b7f0b3e 0x280401f82210832) (w 0x10e414c87270042 0xb64107802901ce 0xeb409f8b1f0bd2 0x149c16183fd025a)) (q (w 0x152c2ab838103aa 0x23dc008c7930a42 0x445778508827f 0xb747364011922e) (w 0x245c0ea8e051772 0x5a008c011027e 0x242c489413f8b8a 0xa4514414182ea))) (q (q (w 0x24d46fa8016830f 0x25a2107c0110936 0x13fc37588ef0d2e 0x249c3ad885d041e) (w 0x2b7c37542218022 0x126c22a84ff15c2 0x39c538846b025a 0x249c1108af5126a)) (q (w 0x4b2110c01107fa 0x17f412942b987fa 0x13fc37589b302d6 0x5ac032864882d7) (w 0x20c1d3416b8936 0x294c0b586530577 0x113c49a837f0492 0xae400b80e714e2))))) (q (q (q (q (w 0x5ae11087890ba6 0xaee49a837f0575 0x40a16ec5eb1269 0x106416e82df0392) (w 0x174c00b80e702d6 0x40e11082490022 0x3ec71f85e11149 0x260c27f841911de)) (q (w 0x251c2e98695041e 0x4457a8c5f002e 0xb74171810300f2 0x7260738e0282d7) (w 0x243458b8a3b0249 0x217409387cd159a 0x317c00b85d30f06 0x49e03c80110392))) (q (q (w 0x49c57a80e71759 0x1edc24c412780f2 0x2d9c47d8af51a4e 0x17bc58e8dd9162e) (w 0x6bc292835d0a42 0x49e00881270a3e 0x216c3c4855915e9 0x239c20b85db07a2)) (q (w 0x235c46f88db162e 0x14941ae8515110a 0x5ac093850f00f2 0x83e00882490206) (w 0x3ea110c1c915e9 0x49c10782210392 0x44124810302d6 0xd404f841481f7)))) (q (q (q (w 0x24d4073837f074e 0x2140e7826500ba 0x3ec46481c880bb 0x262081c05d0042) (w 0x1edc45b82b90576 0x8407d88cf04e2 0x39c538893500ba 0xdfc1d340998206)) (q (w 0xea093c103126a 0x35e420783c703fe 0x113c42b88b70132 0x20c3e387890572) (w 0x2fcc0818757024e 0x24d4073837f14e2 0x9c400888cb1192 0x17401080fb119e))) (q (q (w 0x8407d88cb18d6 0x21ea01dc01100ba 0x21b456e8abf09a6 0x1e24096844f109a) (w 0x44439886f07fa 0x29c421d89350936 0x10e401d803f01ce 0xee138882a8023)) (q (w 0x31e204cc0e714e1 0xcfc468802104d2 0x1ea207dc33b1b62 0x75437441038f12) (w 0x40e14e810303c2 0x40c16d802f0dd1 0x389c374410383c2 0x49e0ad845f087e))))))) (q (q (q (q (q (q (w 0x49c6c784630041 0xa1c17e867d0d1a 0x23443d682db05be 0x3f408187970f32) (w 0x5ae0708120824f 0x1ba20e4c17f1a91 0x49e081812702d6 0xc020b5c17f0c39)) (q (w 0x49e09386e919ea 0x36242b6854b190d 0x32c0738287166e 0x87c16f82d904d2) (w 0x290c01081cf0516 0x4467a879d0846 0x5ac093878d0dd2 0x1e3c3d281030f2e))) (q (q (w 0x1ec43d687a30f36 0x14b43d441038f32 0xd8c59b80211532 0x319c4818a4300c2) (w 0x133426483b112e6 0x1e945a884fd0f42 0x1eb43d1879b0f1e 0x1a544c1868d13ae)) (q (w 0x4843cc87b114f6 0x49e2ad814505ee 0x17841d889fd052d 0x387c3ce80790826) (w 0x1e8c09384190846 0x26440a282f70f5a 0x1e643d88a7b0d1a 0x2e4227801680f3)))) (q (q (q (w 0x295c6498ce50bae 0x1e8c09080790f56 0xbdc08187950f5a 0x1a3c4dd81450636) (w 0x1ba43cc87b114f6 0x1ba451789aa80f3 0x9c413c80210e82 0x1eb403c80b984d2)) (q (w 0x1e63cc81030f2a 0x40c3ca80b90f59 0xd8c5ed40b98f32 0x33ac481849b1c4a) (w 0x36f2093c7ad0f46 0x1eba107c7a71816 0x389464985d10d72 0x1e7467584370936))) (q (q (w 0x29ec34a8983041e 0x1e643d687a30f62 0x2ee42868964841f 0x1ebc3d4838301c6) (w 0x17442ea87ab002e 0x83c01085db0bae 0x1e43c680b90dd2 0x1eb43d1879b0f4a)) (q (w 0x40c3ca87990f62 0x1e63cc87a302d6 0x113c47e8a6717ad 0x2f5c57d40b98706) (w 0x1caa107c38314ce 0x25944af891d0b6a 0x337c3ce42218bce 0x152c3d58a090afa))))) (q (q (q (q (w 0x3a545fa8547075a 0x1e8c22f81230442 0x27f41c187b10f5a 0xa5e374820f0172) (w 0x8843b280fd1a65 0x10ec14b8bd50936 0x2e43d089fd041e 0x5c3d787a90706)) (q (w 0x1e8c2eb85d10baa 0x2e637487950f32 0x108c70f8bed0f39 0x1e5a107c7ad0832) (w 0x1e608180790172 0x40e649844f19c9 0x886134827109ed 0xa5e3cc816b0f45))) (q (q (w 0x10dc27e852b0f39 0x5fc07d86951306 0xbc417987651b7e 0xb8c3cc87ad0f46) (w 0x20437442b980f2 0x1e9c6df81f1031e 0xae405c42bb80f2 0xb7617880b88573)) (q (w 0x4d43a0430180f2 0x7dc0e28cb90f3a 0x1eb43ca82f501a2 0x1d9403c82e30f32) (w 0x1e746dc80fa826b 0x1e8c17980111b7e 0x1e417187990f5a 0x117c1808135038b)))) (q (q (q (w 0x4d637482b90f1a 0x5ac0e2c1c50171 0xae63cc87a30dd2 0x6e43d48c2d1c49) (w 0x260c12781bf09f6 0x1a3434a879d123e 0x1d940bf8c2b0a62 0x322417881ff0f2a)) (q (w 0x4d401082710572 0x17a43cc87ad0f46 0x944010413580f2 0x104c0ff806100fe) (w 0x106470f85950aea 0x13f43d5857b0f3a 0x260c52b85f9086e 0x1a3c34a891f1376))) (q (q (w 0x1eb43d1833b0d1a 0x234403c82e30f62 0x1e8c0b581350f32 0x38c6de41358f32) (w 0x1d471381570f2a 0x1ebc7238016837f 0xae63ca828f0bae 0x7540198bf51c45)) (q (w 0x6fc0a882b905c2 0x1a3433e82fd050e 0x1d9446887971722 0x17ac171879901fe) (w 0x1ba426480fd00f2 0x4d426687a31926 0x24241c9814c82a3 0x343ce80fb0d1a)))))) (q (q (q (q (q (w 0x1e9c17882f30022 0x3f403c82e30f32 0x4843c686e9052e 0x1e8c64984c902a2) (w 0x48405c8135099a 0x1e8c64984c902a2 0x1cba090c135099a 0xbfc0ff85750af6)) (q (w 0x132407e88d10f2e 0x387c09a84cd1926 0x1ad43d5868d0cfa 0x9e419f869313f2) (w 0x1e6414b807905c6 0x1e8c09087410f62 0x443ce41518f5a 0x3fc3c687d90172))) (q (q (w 0xcfc346890902a2 0x1ba4090874104f2 0x324c26480fd052e 0x1eb43d18135099a) (w 0x3fe03c82e30f32 0x4863ce8af50171 0x2c940c781f11b7d 0x1cc0108301026b)) (q (w 0x2d3c3fd874100c2 0x48c2618afb0242 0x1e42f587ad0f4e 0x1ba407f878d0762) (w 0x63e107812082a3 0x1e8c0a884230dd2 0x108c0c741518f5a 0x2bea0c7c7ad0f46)))) (q (q (q (w 0x1e740908011051a 0x1e450c897f0bd6 0x4d4010412182a2 0x1fec3a0806100e6) (w 0x1e9c0c78121169e 0x28643c680ff0762 0x4863d6807902a2 0x286409089fd0389)) (q (w 0x486374807902a2 0x47c0ac88fb0171 0x1f435a8740826b 0x184633879d12e6) (w 0x47c4bf81350762 0x26444fc8abb0f42 0x1e8c346869313ae 0xec43cc87b10f5a))) (q (q (w 0xaec010413581fe 0x1e6409a8db101f6 0xb74090807905c6 0x204524412180f2) (w 0x48407e8a190576 0x1e7209ac079052e 0x260c05c8011024e 0x251c346869513ae)) (q (w 0x1eb437481350042 0xec403c82e30f32 0x319a05cc29701fe 0x1a343ce89d70cf2) (w 0x36fc37480fb0022 0x1eb43d182f305a6 0x3fc1d882e30f32 0x48407e8a1912fe))))) (q (q (q (q (w 0x2e43c68079052e 0x83c08184fc8173 0x5c37482a10207 0x1e8c34a89830bae) (w 0x48407e8a1912fe 0x2e43ca8079052e 0x1d0465c86e88173 0x9a413c80211b7e)) (q (w 0x2e419f8db101f6 0xa5c09080fd1432 0x1e417187990f5a 0x130c5df87ae8173) (w 0x3f4092828f0982 0x234407f80790bbe 0x3ee05c87970f32 0x1e8c2eb8103002d))) (q (q (w 0x234419d86951306 0x1e417187990172 0x17443d786e901f6 0x234419d868d0cfa) (w 0x1e417187990172 0x1e643d1816b0f2a 0x2fd43098bde81f7 0x240c67583631c4a)) (q (w 0x3fc1d885eb0f5a 0x5fc17882f31b7e 0x1a544c1868d13ae 0x1e8c07d87651722) (w 0x2e4468807905c6 0x4437440798f32 0x1e607d80790f3a 0x30da05cc1ad14dd)))) (q (q (q (w 0xd3c0ac40fb805e 0x33aa07fc081039e 0x303a081c947130a 0x4865348501023e) (w 0x49e60c84911811 0x94a09ac5dd1c5d 0x546139859f1b2e 0x25c20b5c31b0b49)) (q (w 0x5ac48982cd0592 0x36c1b0418f8636 0x7160688ad6837f 0x7c616181731acd) (w 0x18a4107ca370dc1 0xd5c2548e44851b 0x25e18d8096851f 0x1334274828d09f1))) (q (q (w 0x2fcc1e488ef1c8e 0x226c21188d70936 0x30242878c4d0baa 0x174400582f7089e) (w 0x275416185d7002e 0x174400585d7002e 0x1ac2146c5d51196 0x83c62c42978d72)) (q (w 0x2f3c3d4862903e2 0x2fcc1e288ef1c8e 0xa3414b849b0956 0x175c00b88d705ee) (w 0x175446585d10016 0x25e04b887283e3 0x17541618ec11195 0x9dc1628a72841f))))))))) (q (q (q (q (q (q (q (q (w 0xcec3068d8f14ae 0x2354626831b16a2 0x7c46b484d30baa 0x183c4dd88730586) (w 0xa3637586e10d2e 0x108c269820f086e 0x35a462688ef1196 0xb0c0f885d51136)) (q (w 0x1a5c04b8d66852f 0x1c9448940978dd6 0x43c18e816b0d1e 0x174400587cd1cb2) (w 0xc6c16181f11ad2 0xa862ea88ef10e6 0xae624b837f1cf5 0x18440d683a90bdd))) (q (q (w 0x16e421d829f12de 0x3a84287857d1812 0xa5c46584d3189a 0x2c0f88d6905ee) (w 0xb0c439831b0ba2 0x39ea15dc5d511de 0x232c15082b901c6 0x5c14b82bb0baa)) (q (w 0x34448942a18bae 0x83c04b84fa8573 0x232c26982a10936 0x23bc16181f11ad2) (w 0xb0c76040978baa 0x5c49986b0841f 0xa5e14b85d50bae 0x134c20c828d09f9)))) (q (q (q (w 0x7c46b482971196 0x83c2ea88ef0586 0x25c2ee85d51196 0x81c68786f2812f) (w 0x2274034875c83e3 0x1d920f8cdf703e2 0x142c17482fd020a 0x1a5c307833b058a)) (q (w 0x33c427d89e90dd6 0x143424d820f93fa 0xa3604b85d10016 0x384c14bc0830331) (w 0x12cc09042a18a3e 0x12cc00b41218a3e 0xb1c6d142bb8bae 0x27fc0f886f712b6))) (q (q (w 0x1bac36f86971366 0xbdc4f08da109fe 0xb362f382c083e3 0x840f8818316e1) (w 0x140c24d8199059a 0x12a415082bb051a 0x2c04b81210a1a 0xb0c2eb80170ba2)) (q (w 0x23e413c876283e3 0x1cfa146c175067e 0x1e1c3c587850722 0x384a146c28d05d2) (w 0x259215dcc29010e 0x24209ac1350916 0x1fd43f289a10636 0x4d43f686dd0dde))))) (q (q (q (q (w 0x17545c28c0f0576 0x25c17b85d10016 0xb0c2eb80170952 0x176c3f242d383e2) (w 0x1b74354868b0dde 0x60c73b82dd9342 0x175c00b849b041e 0x14f2107c2d30042)) (q (w 0x4d410742f59852 0x175425482d305ea 0xbdc0f88097181e 0x175c00b85d10016) (w 0x2ad443a420f8586 0x27e409a828d10f6 0x13fc37586e50d2e 0x8417a820f13c2))) (q (q (w 0x2c2ea81f105a6 0x12a424d80970ba2 0x7c616185d7002e 0x1c1c34b8c2b10dd) (w 0x225446981e9041f 0x12a42ea802105ea 0x22dc466877d119e 0x2c17b8097181e)) (q (w 0x175c00b81f10ba2 0x1ec60b41e98586 0x1d5c1c8886e851b 0x234c14682d393c2) (w 0x17540f48b850576 0x233446784a9012e 0x7a60f885d7002e 0x12a415082d3119d)))) (q (q (q (w 0x25c46981e9119a 0xaee0f885d7002e 0xaec0c18e770519 0x234c2be8b0f0f46) (w 0x12a41508d55119e 0x7a409088b7119a 0x7c42e8800b012e 0xaee16185d7002e)) (q (w 0x84103820f0ad1 0xa840908d550576 0x2c46681e90a06 0x233c25480970ba2) (w 0x175c00b81f10efa 0x143409a41e98586 0x2c2eb801703d2 0x6fa09ac0970ba2))) (q (q (w 0x1d520dfc37d1852 0x108c0488391051a 0x175c00b813517aa 0x26843f6831b012e) (w 0x1fe43f286dd0dde 0x4d45ea8e7b1ce2 0x2c17b8097181e 0xb0c2eb80170ba2)) (q (w 0x7c62e485ee83d3 0x25c5ea819903d1 0x7a62eb8017026a 0x113c607812101f1) (w 0x664040821e841f 0xaee49c8c4a851b 0x2cd2169c69701e9 0x132c26383b1099a)))))) (q (q (q (q (q (w 0x1b7c27084c48603 0x5343fd89090762 0x24f2180c30101fa 0x26da197c02f0052) (w 0x272c480434f856e 0x7ec0f785468727 0x10142a58a3c83df 0x1d3401684270a8e)) (q (w 0x1aac13d81a70762 0x18443881f71a2e 0x21a412f8269127a 0x86443b81d103d6) (w 0x1f921d3c1d103c2 0x8641d389b709da 0x25741d689cc874f 0x7444db87e50062))) (q (q (w 0x32dc0fe8cf88753 0x8fc4e841fd8e2a 0x7f40fd8dc718fe 0x21c4643850d0532) (w 0x2f9a0fec3a903a2 0x7f41d381d10502 0x7f640b81fd139a 0x1b6c12b85e90e29)) (q (w 0x8fe40b81fd0a12 0x87a0b2c1650cc9 0x205c0fe81d1047e 0xdd470c8cbe847f) (w 0xc0c1848d171616 0x744438823f0426 0x205c0fe85090db6 0x8fc1f489cc847f)))) (q (q (q (w 0xaec119423f902e 0x142438587e484af 0x8fe40b823f03fa 0xaee40b80850fc9) (w 0x21ec67d8a0b16ed 0xb428189e50a96 0x97c0ff87e5196e 0x7f443a881703a2)) (q (w 0x5b46a5430390ee 0x326c43688fd10d6 0x1c3c1b1893b13ae 0x17b462582570e36) (w 0x21dc21387bd0a96 0x298443d42578e9a 0xd8c11989d70e1e 0x21d4134825713ca))) (q (q (w 0x205c11f8c8303fa 0xaec4348877084e 0x21dc21383030e9a 0x8ce3a682bb10d2) (w 0x8ce1198cf517a1 0x95e1fe848f0bdd 0x17bc43d849b1a15 0x21a43a6886f02fa)) (q (w 0x279469d85b304ae 0x386433081fb03ee 0x7f443a8877050a 0x9a44f38235047e) (w 0x205c0e8823304ca 0x95e03388688467 0x29dc71887bd007e 0x8fc0fe8061043e))))) (q (q (q (q (w 0x8cc03089e70e9a 0x95a15dc81703a2 0x3944f287bd06fa 0x184132866103f6) (w 0x8d415d828503a2 0x8cc03089e704ca 0x7ee40b81d10e9a 0x31fc14c82f11a75)) (q (w 0x8fc40b827b04fa 0x28bc3f2423383f6 0x7ee40b81fb0466 0x34ea082c1050f31) (w 0xcbc0104233850e 0x19c40f8664846b 0x95e1d6800a847f 0x26f215dc5d70ef1))) (q (q (w 0x1daa181c4cf09a2 0x389c3b5432f9cee 0x1dbc19782ba86eb 0x1df4664815b06ea) (w 0x2fcc58342bb9cbe 0x2a1bac4e909ce 0xaec3b943a7981a 0xc7618e800a8753)) (q (w 0xeb63a48067106d 0x2a1e3c09d02b1 0xec441643d18b7a 0x37f21eec5710ae6) (w 0xc6c17e43e9929a 0xcac68a4439821e 0x11ae2a2889e88c7 0x2a245c9d10015)))) (q (q (q (w 0xa64005444f889e 0xa6e14d800a8533 0x2a247c5b90015 0x16ec00544b38b6e) (w 0x1386286800a8983 0x2a273c5a10a11 0x16c400544ed8b6a 0x11562d0845489ef)) (q (w 0x2a225c44b0015 0x168422b444d889a 0xa7614e800a88af 0x2a27cc5c70015) (w 0x1684288450194be 0x142e549800a8a13 0x2a286ca850015 0x2cac005451194ee))) (q (q (w 0x14ae48e800a8a27 0x2a2a2c7b50015 0x1b9c005456d8fd2 0x120e241800a8ae3) (w 0x2fa22b9c8fd0015 0x2efc00545958b42 0x114e229800a8b4b 0x23223ac4750015)) (q (w 0x303c005408d8b42 0x16c62d08c228b5b 0x2a2d9c5a117cd 0x168461741f983f2) (w 0x16de64a800a8b6b 0x2a2dccaeb0015 0x156400545bb8d72 0x16f6693800a8ab3))))))) (q (q (q (q (q (q (w 0x2a2e2cac30015 0x2f2400545c79a4a 0xe761ce800a8b93 0x2a2efcc090015) (w 0x362c00545e19282 0x1846312800a8bfb 0x2a30eca810015 0x29a400543ab8756)) (q (w 0x18a656a800a8c4b 0x2a2c5c58b0015 0x2d1400545978b2e 0x1416282800a8c93) (w 0x379232cc5a11159 0x168441146618b42 0x1aa62d086fe8cf3 0x2a00cc0190015))) (q (q (w 0xf3c00546ab958e 0x1ae6723800a879f 0x2a373cadb0015 0x2c1c0054115822a) (w 0x1bde53c800a8dd3 0xaf2151c5a10545 0x378400542bd8b42 0x1c2e2d08bd88dff)) (q (w 0x2a395cc870015 0x4b4005473f96da 0x71e0e3800a825b 0x2a3a0c7f10015) (w 0xac400542ef85de 0x1d762d08bba8563 0x2a3b2c5a10f6d 0xf9c005446d88da)))) (q (q (q (w 0xae015800a87cf 0x2a3bcc9bf0015 0x2b9c00542a98552 0x1e0e4ea800a8f03) (w 0x2a120c2410015 0xc7c00542398472 0x83e107800a863f 0x2a3c4caa70015)) (q (w 0x16846534127824e 0x7c60f8800a8b43 0x2a147c28f0015 0x87400541218242) (w 0x1e3e716800a843b 0x35a2005c3750015 0x38c07f4375957e 0x35ac0fc82ee81ff))) (q (q (w 0x26c01a83830a1e 0x9f40c4409b850a 0x24f410983090136 0x38c0ab826704ca) (w 0x328407f8081026e 0x17541ba88ca8137 0x126c21d803902b6 0x74c0198bf514ce)) (q (w 0x3f409b89fd0136 0x38c0ab8ca1023e 0xcc204dc08101fe 0x26c0d381a90232) (w 0x26c0ca89610616 0x4de2278a1081ff 0x1fd2177c49b0bdd 0xc4c37781370122))))) (q (q (q (q (w 0x4543fc86dd1a6e 0x1ac43f684591342 0x17440cc87fd1cde 0x3fe07f809b0baa) (w 0x26c07f8ca50fb9 0x3fe0b880788137 0x1e620b8c60f1c85 0xc2643a886908e2)) (q (w 0xf821bac3b50b39 0x5fc15d43b58856 0xf8663f8d710577 0x2b4a22cce770ff1) (w 0x174441847938846 0x8407a88328f3b 0x1d2451787dc81eb 0x212c58c826904f2))) (q (q (w 0x20f43ca849b1ad6 0x211a3d0c833108e 0x3164375869701ea 0x1dbc41e81731096) (w 0x3d63d087950936 0x2ac20b9c169076d 0x13023d0cb750942 0x5cc41e47a5850e)) (q (w 0x275c11f41738ede 0x138469b423f9212 0x416082886c8f4f 0x1f921d0c3a11839) (w 0x33f443747ab9cee 0x316207fc3a901fe 0x3f43dc884b15ee 0x334c2638a330f2a)))) (q (q (q (w 0x113c24c80cb02e6 0x16b42b9883d0936 0x1ec62dd87dc8f5f 0x21042278a8f17e6) (w 0xeb40c280a48f6b 0x18424c8a71004e 0x5cc0a5814d0196 0x1b7c08f89090f72)) (q (w 0xfdc2dd849b09f6 0x47427887dd07de 0x113c0b987b501fa 0x20f42a284cd0b5a) (w 0x20f45678ad2830b 0x16ec1bf849b106e 0x1ebc1d883630fba 0x6160b981850d72))) (q (q (w 0x12641c18a350a1d 0x1ae40c2844f1082 0x210451a43f78b76 0x211a278c5bb0d72) (w 0x143c500883719d6 0x1b7c56b841909e2 0x1ee40a58909107a 0x126c1fb80cb01c6)) (q (w 0x6140b9878f0b76 0x1f7422784c701fa 0xbf42df87a487ef 0x5cc41883211752) (w 0x28e428743219096 0x2d1c1c183ad1026 0x20dc0b983630186 0x299c5de8a9f0f72)))))) (q (q (q (q (q (w 0xc8408f81990f72 0x1d1c3ca824101fa 0x13340c2844f179e 0x33ac375860f0846) (w 0x20dc42083f7107a 0x211c25581730936 0x2c43c781988483 0xfdc4208905030a)) (q (w 0x5a058c7b10482 0x61642085cf17e6 0xbd46b54241895a 0x103c27342f58b9a) (w 0xd6c21982f506fa 0x2d7420342f59ad6 0x39dc5a3432193ae 0x151c0dc81d704a6))) (q (q (w 0x2840f7882b0a96 0x108c1fe881304d2 0x5cc67586eb1366 0xec2a585468143) (w 0x60c051883312ce 0xff40b98061168e 0x9c441940a38846 0x28c2a381b904a6)) (q (w 0x26cc40983550142 0xfcc0b98ceb0dd6 0x2841c187dc8143 0x61407a84350bce) (w 0xff42e780171ad6 0x28624d8847107a 0x2a405289670a8d 0x9644b380ac8147)))) (q (q (q (w 0x18406183630a8e 0x9c41ed40a38146 0x60c41987b9168e 0x20fc02c85e70146) (w 0xff41aa88350fb6 0x126c0b98ceb0dd6 0x15422e81508147 0x37441cd85890086)) (q (w 0x20840348093012a 0x28c3a4882904e6 0x187c4eb89f90142 0x1bac36f86e51366) (w 0x5cc24d842319d6 0xf5441e80f50252 0x211c4258813030a 0x2fbc61640439ad6))) (q (q (w 0x9cc375854b1366 0x1843a484ef1052 0x5cc24d8e1305ea 0x6141ad883d1082) (w 0x173c00b8d6b1026 0x10c41b4055908e 0x2e143ee404380aa 0x35ac16687dc80ab)) (q (w 0xe8a021c2410086 0x33a43fc409583ea 0x6043f240a18102 0x3212051c00f0ff2) (w 0x299443d40a58332 0xc6c48380a991a2 0x3d61138210815b 0x7540398ca50f95))))) (q (q (q (q (w 0x84290854307ba 0x4a6291851f1436 0x174442086db0801 0x6cc0d785210a3e) (w 0xa7c3bc4151836a 0x39c2d04185836a 0x6d40d783e083af 0x156448741ef8366)) (q (w 0x1ff42e9805d1156 0x5440c286db1af6 0x6bc28f81b51bb2 0x14841ae81b30a4a) (w 0xb8c177405d8a46 0x1a5c4c1817509f6 0x7bc52b873b0e72 0x22ac2ac88bb09a6))) (q (q (w 0x149428f8d7b0ba6 0xc6c46f88c90a42 0x6d40d78c7f1022 0x17446d885b0366) (w 0x1b6c0c2422782a2 0x148428f8151044e 0x1d6471389a8830b 0x56c0c089c91082)) (q (w 0x8413885db1d3e 0x204402e88db030a 0xd7c1ae835910b6 0x6bc63f88850a2a) (w 0x237c46481b3036a 0x251c30588f280bb 0x14942f782e31022 0x6d40d78c7f0a42)))) (q (q (q (w 0x239a0c2c8df0366 0x33ac37289f911e6 0x236c0f781850936 0x2d5c44c84230252) (w 0x173c2e688ab11ae 0x1484292851f0b8a 0x31fc138805d1192 0x237c0d981b5035e)) (q (w 0x134c2be8cdc8253 0x175401b88d6830b 0xde01081291082 0x226440884690121) (w 0x15645ab8b851176 0x175c2ea88ab11ae 0x54446d85c51082 0x149428f80371436))) (q (q (w 0x6d40d785230a42 0x17446f88c90366 0x1760648142806f 0x3aa094c9290ca5) (w 0x2e9427e40eb8022 0x123449a86ac82a3 0x9c453d41af81d6 0x4b43f082b31342)) (q (w 0x53c48485cd0d1a 0x39c43b586b102ce 0x105c0308b5f0fca 0x123449a80cb07fa) (w 0x184c142825e8367 0x24d44f98195034a 0x123449a8089091a 0x27c20d9c1af0366)))))))) (q (q (q (q (q (q (w 0x2f4412f82e304d2 0x6ce0d98416836b 0x21720f7c10f1505 0x89e6ac85cd12b6) (w 0xe2c6e983d70b3d 0x1064113844b06c2 0x1fd2113c037031a 0x89c1e587e107e2)) (q (w 0x136443c81b903c2 0xab417183b10876 0x8bc33689f91b3a 0x2234321861b0126) (w 0x2894137841900ca 0x5b473887e5001e 0x24d40d980db082a 0x24e06581af091a))) (q (q (w 0x305a0d9c1ef1225 0x24c010848d126a 0x1f940da80888127 0x24c03089f3032a) (w 0x24d40d780cb02da 0x9c436e4089891a 0x24e0308b5f13e2 0x105421985cd0895)) (q (w 0x123449a8e710d62 0x1dac0b38093006e 0x24d40d780cb0fca 0x2f441718089091a) (w 0x226075848d126a 0x139c54d844d06c1 0x152451d818701b6 0x344a049c0370052)))) (q (q (q (w 0x2132044c0890922 0x13f2054c0a911a2 0x542075c7571a46 0x61c20b84190762) (w 0x3b20c3c0290062 0x147407440ed8112 0xdc076844b0112 0x61e2698186835f)) (q (w 0x10ec6248d6918c6 0xbc12b81af02da 0x22407480ed0922 0x6d62e8884a835f) (w 0x10ec6b68d6f030e 0x61e04480e9035e 0x2240c385d102e5 0x6642bc4187835e))) (q (q (w 0xf2c01481af832a 0x3b424881871476 0x7be60f8d6a830f 0x113c273808913e6) (w 0x6fa113c0ed030e 0x149c4f987d71536 0x21920dfc48d0aba 0x2b42117c8c50366)) (q (w 0x139c07681ef0112 0x3a3a0f7c089030e 0xa45044241812e 0x89c24880890d96) (w 0x7bc22581bf030e 0x175c01c408981da 0x61e2e8803881db 0x2220dfcc350111))))) (q (q (q (q (w 0x2f8c43d41ef8176 0x21bc43a8877109a 0x150c35842278f32 0x5fc01d854b0ba6) (w 0xfc3fc86dd0942 0x3844f98d4906d2 0x840df808901ca 0x6fe20c803f83de)) (q (w 0x96627f89b90911 0x29c055818300bd 0x1f420a8413007a 0x9fc01f842d001e) (w 0x1fe40d381a50dba 0x22407081ef037e 0xfe12b8c52807b 0x38c01e8e710d95))) (q (q (w 0x13a02fc48d0112 0x281a03eca6114fe 0xbc01e8c530126 0x3bc01880890106) (w 0xfa049c05f007a 0xc404983cb08ae 0xf402f80ef005e 0x105c0148c18807f)) (q (w 0x1244077405f807a 0x662049c03d0062 0x29d402f84170052 0x17e044803f0126) (w 0x17e02f803d0d95 0x22402f8083082d 0x1f201fc093007e 0x3b44631805f885a)))) (q (q (q (w 0x31246268ea11ad2 0x20c4057884a80fb 0x1ee40b9883d1076 0x24e22a80188113) (w 0x2ae01b8bf31969 0x24e1ad84e90125 0x2ada077c03706c1 0xdc49b41bf806e)) (q (w 0x3601b800c83df 0x241213fc03717e5 0xdc5e742cd806e 0xbd601b8bac85df) (w 0x1c9a1acc03712f1 0xdc3a3435d806e 0xd8601b8d1686bf 0x34a21cdc0371a41))) (q (q (w 0xdc31243d7806e 0xf8601b8d4c87bb 0x4521f9c0371741 0xdc3744115806e) (w 0xe8e01b83a287ef 0x2932200c0370dfd 0xdc6e3440f806e 0x105601b84328827)) (q (w 0x14f220bc0370a39 0xdc1f64433806e 0xde601b837887db 0xe7a1b9c03706e5) (w 0xdc3c4439f806e 0x2e01b800a88ab 0xcea01bc0370129 0xf5c0f040959606)))))) (q (q (q (q (w 0x223a1ebc1b105e2 0x19a43808457954a 0x1a22ec3470686 0x53c2cd82cf0a5e) (w 0x1c1c4ff893b0e1e 0x94c447857d154a 0xd2c1a3834308ba 0x21fa167c34d0692)) (q (w 0xfc707434b8bae 0x117613f834d9672 0x11a61a283431555 0x6ee1a283430375) (w 0x221a244c17f0ee9 0x5bc441448d8baa 0x10fa256c8670f7e 0x12b45fb868b1cee))) (q (q (w 0xc8c1ba443f82b6 0x1c3c19e833f0402 0x1c1c4ff86970cd6 0xd1c1a18aa50afa) (w 0x175444582710fce 0x219c21f888f095b 0x220a21fc5d710fe 0x1cc45308a5709ea)) (q (w 0x2a9425689ff0e1e 0xd0c21f8313111e 0x222c4338271068e 0xe0c0e68256887f) (w 0xfac10b819507c2 0x7e4241857101de 0x222427085d710fe 0x206421f85d1091a)))) (q (q (q (w 0x213c74f888e839b 0x222c40c8271039a 0x3bc0ff83ea887f 0x138444785710596) (w 0x9c421f88890906 0xb0c12085d110ce 0x73442788191116 0x11d421941cd8696)) (q (w 0x7ba165c4e1069a 0x25921a5c08506fe 0xd341be843f89c2 0x240c552887d1112) (w 0x6ec36a86bd148a 0xd1c1a18341111e 0x175c43f85d11116 0x16b223ac5d5110e))) (q (q (w 0x9fa241c4e10f4e 0x1d3c1a6807f1582 0x1c3c48186b510fa 0x2a9438289ff0d7e) (w 0x223c43384831112 0xd0c1a084751102 0x174444582c3068e 0x175444385d710fe)) (w 0xe6c883039a 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,18943669410329915909079727572120764447),(3,31738066279019207557824551),(4,18943649122957368540276134029824450600),(5,8523391177982414659698),(6,98967590600839),(7,9664774160),(8,13893034119),(9,5829734127279257632800),(11,1753174),(12,995415378846400626),(13,8377647825138995449960361045000223),(15,127242025229758921382625287),(16,1425454),(17,279794095989244148338743451662),(18,126455515504777),(21,842273745229897842),(27,1049437680969285774),(28,12215115830),(29,279805884528870633537433624608),(30,116012369764503),(31,14161666199),(32,2535548817783202240660741470543901),(33,119309226369078),(34,96722736381154319414001696),(36,827043686533867342118183862342),(39,106390084321065885076029457),(40,1058448728514699406),(41,37782916774043986778521632),(42,8523413693779313811510),(46,66498742345067553988231308),(47,309519165923789312967666040849),(49,7932942212247137140871),(53,69521278372114502424944672),(60,1277980),(62,70730646931614497103020064),(68,65893320177534708943863830),(70,8670987648570161225843),(72,571966081251154743316013768764),(73,8154429270511809306781),(74,8296297847301297351307029624668192),(75,15435522103),(76,968389382498607239),(77,118210050777247),(78,8486470663288824971407),(80,96217938911265),(81,9664774177),(82,1040449175492542598),(84,12483526717),(85,968389382297272478),(86,56220917374822364020711483),(87,309514329630138465305336471574),(88,986406528108871734),(92,12148154512),(93,932345739924988055),(94,15704367200),(95,127242468005662085500534803),(97,34155733468823776454246414),(98,1072111387911702669827462397966),(99,307042076882487431396084695084),(106,117659959279639),(109,113813212414094),(111,118477903405421912725274630),(117,12987489691780497276944),(118,12215115863),(119,14228750536),(121,8523413693231168536719),(122,10994750418568285085706),(124,8117553796211801309340),(125,127008760848519),(127,1277985),(129,279803768576604373966018437152),(130,981870484969185307),(136,27808651491859996669722653),(137,856720401243413320762238025787),(138,6936818041063652671602),(144,69823841890960827084955762),(147,4685796232327918672648607372460146),(148,65893320069440622446247966),(149,8701433523733667265032464413892622),(150,102816619053134),(152,517286689366230118061172669833153459150879),(154,977368534273679392),(155,8634062633025789968498),(158,6125797787819870336855373083172906),(159,8486484176285388226592),(160,309512515282083774287235506198),(163,8597223194671707512982),(168,29319845736436971480891424),(174,86871887847455),(175,579410950266383153657041829919),(176,711654510548230177),(177,3579078221848289452046),(178,10551893411576533925905),(181,86745039536134485736423450),(182,10604380193),(184,1950152650922614810),(185,12214255649),(186,11806479192865622130720),(189,31738066224965565326655522),(190,932345737843834913),(194,2535581007247682051848164851703840),(195,12215115891),(199,309512515282083773737479692314),(200,2069018727022511956627962493747206),(201,1368198),(202,1400966),(203,103915862737067),(204,1859718),(209,14905419600110310195234),(210,1384582),(211,1417350),(212,1482886),(215,15772237958),(217,27506087995559712257204246),(218,12214829171),(219,194621209362531),(221,1558314197057232963),(222,123314123386405015691821122),(223,7933050324479871901896),(224,10847144912192706764806),(226,240186966941122062539573903385),(227,571996912733853104283539791986),(228,6752224486338085789729),(230,548919),(235,7932937721842857205875),(236,2535585955985303143781221217329166),(237,1035927981128999046),(238,571996610354788220889556443309),(239,2535581004225145997741678519263246),(240,102816686727334),(243,102816619552880),(244,788217349924118560),(245,932343540901822630),(246,1445724207648178236),(247,977397681265098894),(248,73753035258635561605455986),(249,1053962166686457949),(250,128104850071694),(252,124257364779122),(253,127005874454574),(254,1058472918306521134),(258,1040445877024596103),(261,13355924648406880313355),(262,309519165923766780676683456544),(263,571994797150566772079468970098),(264,10994736881380184383498),(269,8707921672960638042284),(270,8338910223695779127410),(271,1053944579131490446),(272,765690009562390577),(275,8633913981794037268512),(276,100615985487984),(277,390660774542806199975480254115423709274138),(279,539798076754199746246133145622),(281,1040432681274695731),(282,1058448726903808046),(284,842273747243212914),(285,1058470170803470504),(287,1022603762376443580140264611857),(288,126456320933943),(290,97318390079534),(291,411078048925822023393198867443441444667426),(294,1661872248266997774),(295,11142342363015744405542),(299,1058472919313989746),(300,240186967199498103152342990870),(302,6494042137350181625991),(304,792727004046802990),(305,96722588789153246367678496),(319,14564384972),(320,118209782145088),(321,581900130225930512271197724686),(324,1040455772629491847),(325,828762948562706567),(326,8634098645877810053279),(327,1035946126091075698),(329,1271288134118283426971757827006145081196797986),(330,11289920815357093109778),(331,124808462590095),(332,100617462112370),(333,102816485367922),(334,102816619585650),(335,102266796671155),(336,69823841881953629843873951),(337,6863013051470286495859),(340,896319142465953906),(343,500184299868538469886584078382),(344,842273745968218226),(345,118209782145136),(346,63140865383266934065693321275441217602),(348,86441553675610017862246425),(349,6510092321),(350,70125667499463421895819379),(351,851283145722814619),(352,1044962121572802695),(357,71032915266509249380204658),(358,14832836817),(359,279806790116250537957490155534),(361,130870832168244530724995101),(362,14362239088),(363,828762947891413043),(366,8633679762176411557920),(375,121510733349021),(378,968387729405624455),(380,1040455772025577647),(384,542281209391555010140188172302),(385,117269494288334069109948482),(387,8080516178032161185927),(388,579418203821215273038163435562),(396,1630361895557537869),(398,1032479775902164654429017956383),(399,309519467786282299260091490318),(400,8377382952218088548518203918508046),(407,968361891486375960),(409,1058466322915647623),(410,7362824205291480153206371719323709),(411,1022604971449958754996294475818),(412,1288112508703596570),(421,8006855318471955570823),(422,127008090284239),(423,8523229028602338467990),(424,117570471193471488694116358),(425,14499591248083033849922),(428,1040449725315334286),(430,98968060395688),(431,121510599155912),(432,842273747646120104),(434,16617114724944771795730637837180223498),(435,309514329630174497402702397472),(436,124806851977367),(437,64986662715332832934453383),(438,106692315775975040398090319),(439,12027736550504451858438),(440,8634058129426230091926),(441,8523382166934332252302),(442,7464206541237453734074509424951330),(443,1040450275608436886),(444,968390481808908423),(452,579425459663930110100766834822),(456,309519165923712737481087778833),(457,136129065463146919049809389030130734678022),(461,6899906535768945041562),(462,115461271756914),(463,1058466322848104590),(464,127008157278374),(465,810744151738220686),(466,127007083249801),(467,1017933926738837618),(468,270360),(469,1049459124130234482),(470,7600878292668978028559),(474,18777373921608059924054163248659177506),(475,12214255646),(477,309519165923712737481155018784),(479,7343049349592778218679346689310730),(480,102816619503751),(481,12175328519691929477130),(483,69521167673662054769836182),(487,8634067138824910782578),(488,124258908258418),(491,102816619602055),(493,71946493676246668789299004826024402958),(494,986406526230118514),(495,106696226800973937059004448),(496,98967590625448),(497,15200626076826045120544),(499,8080624250677711913074),(500,114856586867443558987186241),(501,129207784546474),(502,977393279929868422),(504,27506087995559712257204238),(505,986399382491603098),(507,69823546729544850863652978),(508,1058470168789909645),(512,8043744285425212391538),(519,8080516178031825715357),(521,98967926169768),(522,116562259992721),(523,968390482009923719),(536,65893172486454442752999455),(537,69823804979456633566838958),(538,14027440272),(539,12987016787981905813536),(540,94905288935630121780789279),(542,123615100291544634567647238),(543,1058472920589320306),(544,1053929182612791326),(545,11806479192865420779552),(547,12470512451469814947858),(549,118211795902578),(550,120410819158130),(551,120410953375858),(553,69520134538887693346340978),(554,1058472920589369458),(555,13355951674954057596995),(556,968361891486376032),(557,95662813470735),(558,127008023109836),(559,10604478497),(561,8375673092609590755485),(562,532377691032703401500782886926),(564,1558295503346032671),(565,927820695592099855),(566,70730241089731879131857010),(567,8633913931764177690667),(568,37782879876059936313393181),(569,101167352111254),(571,240188176272882659873069162527),(572,2398324453952106733582),(574,1753191),(577,71032915284528045936205938),(578,4169432591649756012561),(580,53330810773537),(581,1062978720179241074),(583,134155586650226),(595,247614909629780805311978291224),(601,134155586912370),(603,12987485171139580911648),(605,12986944724889504055321),(608,134154512908402),(622,2398346975798534291481),(624,129208120270962),(626,2028478672963555933725056765018140),(627,15705333875),(629,4685689757393953241241532473016346),(630,124808731189362),(631,12987016787981636993041),(635,134705409843314),(636,16443416690),(640,986406529451376754),(642,1058472917770510450),(643,277331515939561726010775109666),(644,15436898419),(645,1017928977057505394),(646,1017933926604423282),(647,15705358563),(648,842273746773524594),(649,115461003321458),(651,6775032974612055878588697816588302),(661,1058473471284658290),(664,279803768724178326555627741209),(667,34155991687204313848209440),(671,1288112508703596558),(680,1058459725644046478),(681,1621353597059530792),(684,1099002568590942322),(686,1040450275608494287),(688,932347937874485393),(689,11806753945428643217456),(693,13577312604387052888081),(694,124259109585010),(695,542278794823679445675146977338),(696,124259244089458),(697,986407080079966322),(699,15435980896),(704,1058442131310518414),(705,309519165923766794971609792538),(706,968374537145081902),(709,1017933376915914866),(710,7708172341677700124820318760296474),(711,1058458625931337901),(712,15906717868),(713,15906472108),(714,8523233532200489115763),(715,1032495794575179479632694444058),(716,113261912186958),(721,1294369),(722,777500097263769101223275757627),(724,126458199785502),(726,8338914727845095194738),(727,126457662333006),(728,69520097640890996886650995),(729,837770147146154099),(730,69520097640890996886724723),(731,8338896710697739272306),(732,71032952232058840738758770),(733,986407080079450226),(734,842274297670066290),(738,1099002566443196530),(739,846779546565165170),(740,842274297670320242),(741,874040981626041832441477595162),(748,1751962934055714870),(749,20771479611373918284407259527203119136),(751,1017928976990388338),(752,842274297670189170),(753,14020088509750865256508),(760,240186664709775268365698596889),(765,14351864145614343323654),(766,71032472544640484764606578),(767,14499438098204019736582),(768,128658095661223),(769,14315123789751604543522),(770,122406174417886809864421391),(771,15089733908562725388294),(772,15089887040847405711394),(774,114859759342597481028821024),(775,3547451),(776,8670816494190054449266),(778,8670987648019868516524),(779,981886980864598043),(780,981897974974726225),(782,986407080079573106),(784,981884780364947479),(785,117269494144196338226946082),(787,13578424996245335941165),(788,124257096343666),(789,458071970269077539887304269856),(790,3449113),(791,1040455770481967273),(792,856725237389422652494229135419),(793,842260552030011537),(794,3318043),(795,842268247806033966),(796,3416349),(797,14508844018487257410486286),(798,3023135),(802,3514655),(803,1950141653927059470),(804,1058472919582457970),(805,1765473732937826358),(806,1837531326975754294),(807,3187015),(808,3186983),(810,128657223237738),(811,104576031409769848825667615),(812,15436791923),(813,3350823),(814,3219811),(815,3219755),(816,126457662562382),(818,10551893412126692392977),(819,34155069282441135797829663),(821,130868618297737561342558240),(822,3481903),(824,34155991687194967395319822),(825,1044962122378436783),(827,3383607),(828,6863017558368448749683),(829,1053962167894270027),(830,3383611),(831,1860004240370647054),(833,34155069282443883503108113),(834,37783211994004011390222362),(835,106390084321065885076414496),(836,3350845),(837,1097795),(840,12987016787981905428497),(843,3547457),(844,3219787),(845,109412398870107956041179215),(846,14647165200672710262850),(847,12765583798203610259485),(848,14942313105852063088706),(849,15052993570294320398402),(850,12323479003411378044942),(851,1040445325121503367),(852,981902925864427635),(853,8523364138790316728434),(854,10604298270),(855,454634856505781752285016908601761049657410),(856,15436136550),(858,111225787599529899735916561),(860,990912328974811250),(862,3481935),(866,708167594758010030823435526176),(867,86441110935733452277014553),(870,1288108110657085466),(871,52174511276858908223245567086349860904),(872,12802603372845937917984),(873,8523382168583667310797),(875,3514715),(877,1044962122311065775),(878,1097840),(881,1589806406348177440),(883,846779546564870258),(886,710632896440371636154793197594),(887,15704572010),(889,13356496664934795034666),(890,1753203),(891,842273747041992818),(896,3416427),(897,32342381650910976496230442),(900,1753143),(901,6936818044912748806259),(902,1040455771018879081),(906,1040432681274704047),(907,264946977058590268120166260767),(910,579421832443497172223551340570),(911,35365286459720864111280180),(912,3732416480631746550397719739105311),(913,11585118278274758623261),(914,96718677547955176427749399),(916,117659959222415),(917,1058473471284396146),(918,240188176272918688670088126495),(919,34156139261156903793066016),(921,10551929453568162258970),(922,37782510941182860168790047),(923,65894058065304357106352144),(926,1179681),(927,846779546565034098),(928,1032495794575179479080858001434),(930,37782289539703984942719001),(936,113259362132049),(937,13577312602189237706800),(942,842273197286178931),(944,37781330205429360616488985),(946,119861331779699),(949,1097752),(950,113808983597131),(960,124259109847154),(961,120411020517490),(967,986406525491798130),(968,86441553765684210439553055),(969,34155733468823776722993184),(974,102266796138554),(975,1040432131048849454),(976,240186664709775253519741476889),(979,1058472918575865970),(981,968361891486376000),(1001,1558361475654434842),(1006,12214911030),(1008,12483346490),(1010,1097792),(1014,13825523790),(1018,14630830170),(1020,1097824),(1021,24181431311140196295327758),(1024,23879015370781403396653070),(1025,927828391167139870),(1026,1589869078779486234),(1028,86871082672158),(1029,279807093454649707523289243680),(1030,85769423659067),(1032,98967590600828),(1034,34156139369260888915304480),(1037,282280555164973319511150526504),(1038,1044962120432017454),(1040,34156139337730741036646417),(1042,927828391099752463),(1043,34155991763780352463994912),(1047,932333094467453073),(1052,981897974974750798),(1073,927828392173494287),(1104,747675611052908593),(1108,11142306355109513519118),(1113,37782473903561930608689177),(1121,3712121714298234006444545384112154),(1136,10588994101595125514272),(1141,1585320401323098191),(1142,309520072249192106574746091552),(1145,111225787599529898595065903),(1149,102816619585687),(1151,14362239040),(1152,123314123386405014953541657),(1153,12322934001327489499206),(1156,3383583),(1158,824246153520488583),(1160,14362214489),(1161,10551947470165694996502),(1162,93469629595694),(1163,1040455772629557383),(1164,1292568830941724704),(1165,837722313356206107),(1167,3383599),(1168,12986944725439260139551),(1169,2892063),(1170,279803768576604364068803043350),(1174,19647258394225192691089440),(1175,1058466873409683663),(1176,1059731987518848873676346228762),(1181,3547423),(1182,1058448728514674830),(1183,1441237650182111264),(1185,11142189231282564972561),(1186,37783101309046414865981457),(1187,11806425149669892284448),(1188,981870488190722141),(1189,111229809408576032768532528),(1191,12322785372643577421855),(1192,10551947467966604615705),(1193,95665095450673),(1194,8321900591),(1195,10551947470165694996494),(1196,86441775180659589822799886),(1197,11142315338119512449038),(1198,968374537145409671),(1199,1044962120431952007),(1200,1466502),(1201,968374535870169230),(1205,113256207884352),(1206,10551974489564368805902),(1210,34154552733070276633559054),(1211,14508844000472858901004302),(1213,19647258394216945615552526),(1214,3121505),(1216,1292601819780579388),(1217,3514721),(1219,1445708812874547232),(1220,113254932553775),(1221,31738103154494604124217358),(1222,1292586425543950368),(1223,119857371389982),(1224,3383643),(1225,2892123),(1226,100063074852921),(1227,3416379),(1228,2580767),(1229,707150362641645626),(1230,12986944727088460570656),(1231,1873550777474744352),(1232,1097852),(1233,837722862441324602),(1234,1040449725382910154),(1235,29319845722916825407553568),(1238,8486326530506415587462),(1239,14362787904),(1240,117659959279646),(1241,3547439),(1242,14362787964),(1243,1040432131183337622),(1245,3416445),(1246,14315123807345938333762),(1248,23879015370789649801011222),(1249,85770296361021),(1250,986391133402873998),(1251,12282151046),(1255,12214599767),(1257,19647258394225192422604814),(1259,3383631),(1260,279803768576604378913216659487),(1261,29319698112943135964528654),(1262,3416411),(1263,968388282987126926),(1264,13825605713),(1265,29319661219454985995280398),(1266,1044962120432017583),(1267,1040432130981970062),(1269,8486340029205837258813),(1270,111232982023371780029546528),(1271,932341891634348167),(1272,19647110820264355939139598),(1273,1368215),(1276,3481969),(1277,12987489698378708287520),(1278,14631010397),(1279,3383659),(1280,1040445877024571527),(1281,4340675843357545881435299715080224),(1282,19647110820272602746191886),(1283,8634058125027915120782),(1284,1053962173465280654),(1286,34156139382775536758947882),(1287,8276094665860160089353458796740640),(1289,34155991763780352531103776),(1290,1058470170803519662),(1291,68613440138143526198296711),(1294,96768164479022),(1295,264946674421302465400494309390),(1297,2170465435547780508135207559380998),(1299,19647258394225192691040270),(1301,64475265903537215234865257122017591328),(1302,19647258443769736394440730),(1303,1040428282691068039),(1304,6863008486290155315225),(1311,96218408665131),(1312,1058448728581857422),(1316,842269349196808334),(1317,96218677321870),(1320,113810124955694),(1322,79169199677487),(1323,14020088508102268911676),(1324,968361341394993287),(1325,1058470169796755610),(1326,8486470663288824971398),(1328,13577366650333239574576),(1329,1040449725315760270),(1331,118211594215559),(1333,127006881996969),(1341,11806479192865622065184),(1342,111527207249060129654824974),(1343,3023201),(1347,118211594494102),(1348,6715263390866586460175),(1349,8154384215269987958920),(1350,13577312604387119996975),(1351,120410617782426),(1354,124807925784691),(1355,27808651491856696322809878),(1358,1292566082363932698),(1360,11806479192865420607517),(1361,8523368657782637453447),(1362,13356005721448725102666),(1364,122407096840658888262115334),(1366,309517351944682983435171766286),(1367,8296213655892576140887563882840074),(1369,29319698112917294823981070),(1372,1040449725517127830),(1373,12765709902292852490266),(1374,1053945128820097158),(1375,29319845736440270149648410),(1378,127008761110697),(1380,1002758937318736161087940681743),(1381,1058448728716075162),(1385,29319698112943136233275424),(1387,29319698112917294823981078),(1388,13577312604388730871887),(1393,10551785325185745502233),(1394,11806208973589042167833),(1396,827009236169709322316370542671),(1398,122105197422654854925770786),(1400,102816485294234),(1401,1035913683047817277),(1402,117661637238967),(1404,128105655492774),(1405,118761685926023),(1406,12214730839),(1407,927841585306673206),(1408,968389382498762887),(1409,123617277192009961460531234),(1410,12214525976),(1412,871610736541905742518072639502),(1414,130567567578587403869487118),(1418,1562802403186180128),(1421,111225344855148633803726895),(1423,128105386918038),(1424,8560329705974331457736),(1426,842269349196734606),(1428,6715317473095985897526),(1432,1058466873409683661),(1435,309519165813032273038830600224),(1438,15680295474736128606282),(1439,100953939450947229094297614),(1440,1058449279075868826),(1441,2974049),(1443,7600878300365559554063),(1444,1950076232918024206),(1448,309514329630138468605683433504),(1449,1040449725516931207),(1450,57491443542417847953778846112267059206),(1453,3691638735738239548982752413351968),(1455,113809185431598),(1456,19647258430245742634549270),(1458,129207784677578),(1459,1058470171944542412),(1461,11812593834),(1463,10551893420373096783894),(1466,86441406191725022686732313),(1467,13577366650333239771216),(1468,824254950418817166),(1469,1040455772226789511),(1470,118207567044691),(1474,1040455773166362759),(1477,118209513775255),(1478,1558361475721683018),(1479,282280554205729115229634494482),(1483,1558361475721682970),(1484,134155989614649),(1487,1040455773166428295),(1491,31738066224962816010682402),(1493,2292152473388800892537029227970585),(1495,29319845736440270149992480),(1496,8670987648019868508330),(1497,127008761258150),(1500,1040450275608019079),(1502,29319845686869884500394006),(1504,13577366650333038387277),(1505,13577366650333038239821),(1506,123616834470152191827386402),(1509,1040428282691272873),(1510,10551929453568162258958),(1512,12349530246),(1518,10551947455322220896270),(1519,968382783818088598),(1522,8560329705972183711912),(1525,1585386372356243488),(1528,127008023060630),(1530,118761685827751),(1532,1040450275608289415),(1534,927820692370874383),(1535,12987070831177098764368),(1536,103915862761628),(1538,827009236169938983353821290570),(1539,118208171532384),(1545,109416420462973059682918430),(1546,1040432681274695830),(1547,11745214598),(1551,1040455773166624934),(1552,69823804979453883109982342),(1557,96718234826095207838384153),(1558,1044962121573064870),(1560,127008760782983),(1561,57128054056024804384047118),(1562,100615985487958),(1564,824246153319137366),(1565,127005942538399),(1567,15435751488),(1568,15436791872),(1570,15436529728),(1571,126457663111246),(1572,15436529760),(1574,15436529776),(1576,122408351372412926619615298),(1577,15436791990),(1578,7600896314770914394139),(1579,837756402579406875),(1582,119861130215514),(1583,15436791920),(1585,15436529788),(1586,126456052301854),(1587,12322934001327489499150),(1591,927828388952268815),(1592,163425616307353245215308726278),(1594,837768498281513018),(1595,986391134678106271),(1597,128649974718551),(1598,309519165923762285324668370958),(1602,8523413693231168536710),(1606,127008760971335),(1607,837765749569536142),(1609,119857237205085),(1611,111234162421339913628229664),(1612,12322906976431257542726),(1613,12322906976431257542670),(1618,118209782210694),(1621,37782510941183411468107802),(1622,968374535870095503),(1623,127008760971369),(1626,972895731106365598),(1628,792729753027223687),(1629,788216805940387870),(1633,819741997962567710),(1634,100066162270238),(1639,126454441336862),(1640,12765628834750780792858),(1641,990912328639144093),(1646,279807093454708262015361998880),(1647,34156139369260889183739936),(1648,1058472916629209118),(1649,1053955570891857998),(1653,12987016787981637378080),(1657,8486470661086043488339),(1659,309519165923789313519502458912),(1663,101167352111263),(1668,12684853382),(1672,1058442681200779430),(1674,124806650757288),(1677,104576695564622343550132250),(1678,1012654900665982928595003260938),(1679,990912328102273181),(1681,981863890114289680),(1685,85769423691837),(1686,7932924208295196155934),(1687,1044962121572728967),(1691,129207784399023),(1692,279803768724178326555694850080),(1693,1040432681274720431),(1695,117658348314654),(1696,1040418382992457758),(1699,118208171532312),(1704,126458467868762),(1705,126456320385082),(1706,981897975645864011),(1708,128658296430698),(1709,819754099772031091),(1710,264946977058585753522872246294),(1711,96218407903275),(1715,15436529688),(1716,126458468417626),(1717,15436529779),(1718,119858982183002),(1719,12214755424),(1720,98967590600800),(1725,1035926881885814886),(1726,7600896314764337471503),(1727,117661569540174),(1728,279803768724178316658479456278),(1729,12322780866295170981919),(1735,11806425149670160719904),(1737,11806208974138932191257),(1739,197919140020263),(1741,23878056036510077672480790),(1742,2398328957001978265617),(1744,9664077871),(1746,1059696320886729280101571313679),(1752,11806618804453869215776),(1754,23878388113937700028153887),(1757,123315045737123898500644930),(1760,98967590600816),(1761,981870487184056384),(1765,10551803340134145040398),(1769,1053944574902657067),(1771,129204831371294),(1774,7516987425),(1779,15435980864),(1780,927827291655610446),(1782,85769423954013),(1783,117656066465881),(1785,15436791932),(1788,128656685768782),(1789,85769423953953),(1790,14020579451587936239676),(1792,69521167673662056447795350),(1794,124808999657623),(1795,46849454574777929994330134),(1796,1053944575707963435),(1797,15435980912),(1800,15436054643),(1806,117655261159513),(1811,824246703410520199),(1813,968374535937319057),(1816,100616790859927),(1821,932345738918355079),(1822,1040432681274703918),(1823,12987070831177367224352),(1824,8043428996612623147089),(1828,11585118260681968443421),(1830,15827815375332908326944),(1831,463043377573595008880301309966),(1832,13614206068893428342816),(1833,100615985348694),(1841,11806749441829015871520),(1844,11585361481450796834863),(1847,113811198828678),(1849,13577312604388730609711),(1850,777488611213829415970521333810),(1851,968361891486376071),(1853,1925254),(1855,6862837375893064073265),(1856,1414215499172503602),(1858,968387730009702535),(1859,460568704576237018929451892768),(1860,1058470171273437386),(1861,1040432130646196270),(1863,126456320933946),(1864,264946674421302480245042307086),(1865,1032512722968162813316231036954),(1866,118761685377159),(1869,15435563063),(1871,37782879758955350617096239),(1872,128658296979562),(1875,282280554095039643588122443799),(1878,859185701154617269142688104474),(1879,859185698018648258062359674903),(1880,15237960914989107077151),(1884,14056981969858187427872),(1892,114856586921469712085499963),(1894,97022716900882642953830431),(1901,917537),(1903,15348200029416728420384)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2539082 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x11d61e581950c91 0x1c1c34b848904c5 0xd1c1a1831b154a 0x222c0e6883510ce) (w 0x213c23a8889111e 0x20d443e8011025a 0x174c4438883039a 0xd1c22b447590fe)) (q (w 0x220c48186bb0e02 0x1e0222bc3410686 0x2ecc0778489889a 0x8ec1e4868b03aa) (w 0x22242708ac50c52 0x174c443847508ae 0x222c0e6883510fe 0x1dd40bf879288af))) (q (q (w 0xd0c1a085bb0936 0x222c22b888310ce 0x26434544758d16 0x115c227847510fa) (w 0xac204cc1cd106a 0x134c58a4457823e 0xd0c0a844758376 0xaec2f84151868a)) (q (w 0xd0c1a088830846 0x12363ba888b10ce 0x12b618980fd0e7d 0x223c21182bb08e9) (w 0x2204433812d1106 0x73441a888b0132 0x11d6008868a8577 0x21f426cc1cd106a)))) (q (q (q (w 0x1af4481888289e3 0xd0c1a084690daa 0xaec42780991102 0x21fa15dc88b09e2) (w 0x12f407e8963091a 0x220c48186bb13ba 0x22041a283430682 0x1efc44584f10132)) (q (w 0xaee0e688350576 0x277444181bb111d 0xaec03084090d76 0xd0404c888109e2) (w 0x3a5434540998686 0x1d3c2128ad30936 0x258c0a9815b0306 0x20d407283430682))) (q (q (w 0x1d9424b42bb839a 0x16cc3458a670066 0x39404c811b0232 0xaec204c1cd106a) (w 0x126c277888a8577 0x1bac2e68887069a 0x21c40c826f018a 0x26443382bb10fa)) (q (w 0x1d3c0ad896300c2 0x39420481530306 0x21fa043c1cd106a 0x220c04c80870b9e) (w 0xaee2e78098810f 0x1e4c24d8bf91949 0x73441a83430682 0xaec43f887d1116))))) (q (q (q (q (w 0x1e6c0bc85cd110e 0x2644418867010e 0x21e0e6883508ea 0x222a0bcc5cd110d) (w 0x5e404c44099206 0xf240df84c682f3 0x2fc41f982ef037f 0x404440879b08d3)) (q (w 0x20041f8887f01fa 0x270403985cf0196 0xd0442784d910fa 0x5bc04c83450686) (w 0x220c43380870f7e 0x9c444543f182f2 0x360c03986c1018a 0x1efc0b783430682))) (q (q (w 0x20d44418867010e 0xb344d2448d839a 0x21f225ecaf5069a 0x73441a848d08ea) (w 0x15745b7887c88eb 0x126c20c887f1276 0x2ebc0a885cf0db2 0xd141a184d30376)) (q (w 0x21c3df816f0132 0x32c0bc888310ce 0xd044e0415188ea 0x21c3df816f0686) (w 0x223a0ddc88310ce 0x12f4497415182a2 0xf40a888810796 0x11d406581bb10fa)))) (q (q (q (w 0x5e40e6883507e2 0x20d448b868a807b 0xf42738179039a 0x9c416741518132) (w 0x219c04387bf02de 0x21f4039888b1106 0x1efc01e888902a2 0x357c2cf403d810e)) (q (w 0x275c380870f0ad2 0x21f448184230d76 0x173c43f837d1116 0x220c1a383430682) (w 0x1b6c2a582f903a2 0x20d404c855b09ce 0x5e401e8819039a 0x30b4702814682a3))) (q (q (w 0x7440a3cc1f069a 0x6ec204887c8377 0xd0436085cf10fe 0x20d444180990686) (w 0x5e401e8819039a 0xd0c1a084088377 0x222c0bd8752859f 0xcf418b833f054a)) (q (w 0x213c15182690826 0x1844f3893d04ca 0x1efc0b783490fce 0x544444852710ce) (w 0x275c38781bb0d2e 0x20640bc81d1059e 0x20d40438883007a 0x3442151c099039a)))))) (q (q (q (q (q (w 0xbcc19f835d04d2 0x26dc60a82e3056e 0x5bc151814f0196 0x220c43380870f7e) (w 0x20640e6883503a2 0x5444448179007a 0xa8e0dd893b0d2e 0x305417180450b65)) (q (w 0x21c3df816f0132 0x20640e8888310ce 0x73441a8179007a 0x6ec34b81511112) (w 0x21fc7028c1e808b 0xa8c43e80450576 0x20d401e881903a2 0xf8201ec179039a))) (q (q (w 0x532022c3d70782 0x3472043c06d021a 0x45204cc03d019a 0xde0fa80370656) (w 0x1f920a8c4630229 0xc2443d4179921a 0x6ee1fe855b040e 0x741c7804d0321)) (q (w 0x24940618ab30166 0xf4211807313b2 0x361e0800c809b 0x64c4e381671185) (w 0x3f435687e50ed6 0xcb4006829d0232 0x6462e383130656 0x5320e6c27b04b9)))) (q (q (q (w 0x3a2419941f59232 0x3ba12ecb670796 0xe8422483f30792 0xa8e5fc8b5303aa) (w 0x56215bc11f14b1 0x38c4d0407580ea 0x1ab460b845a8577 0x76a167c0610fda)) (q (w 0xe8a0edc93d00a2 0x8640288a4915e2 0xcce0c18e2a8613 0x1dc21a0ca9d0295) (w 0x1a5c1b3833f1462 0x1a421a1ce3f0dd6 0x234a0c0c1810dc6 0xdda1a2c7d502d2))) (q (q (w 0x10fa1a3c0ef08aa 0x12521a4cbb90706 0xd1e22a83470896 0xd1c1f583490329) (w 0x464009434789c2 0x211c39f8d2b11f2 0xc4c45885cf0bae 0x2b240a5436790c2)) (q (w 0x321bbc03d029e 0x1b04584400d87ae 0xd9601e836487e3 0x95a204c961074d) (w 0xd261a4802f0706 0x233a21fca0714c5 0x1e1c423886312da 0x59c0a544558fa2))))) (q (q (q (q (w 0x2c9401b887701fa 0x1eb42a384550042 0xe0c0b289510ebe 0x1f443c386ab108e) (w 0x2e3457d4037913e 0x151c46785e709a6 0xdc31f89dd0706 0x10fc44f83b911f2)) (q (w 0x32c01480e3005e 0xd2447883831182 0x134c6ee8bae806f 0x23041dc88f90936) (w 0x2ee41a488f1119e 0xe0c01b84990876 0x21dc6d0847882cb 0x20c01087d10f0e))) (q (q (w 0xd6420b8061010a 0x12642258165113e 0x1aac1c18847006e 0x59662686dd006f) (w 0xe0c0ea80e717bd 0x1744705884702cf 0x230465588f886b3 0x126c21d844f119e)) (q (w 0xac424b849901fa 0xd2462682a901ce 0x26040a6435986b2 0x23e43e881611a56) (w 0x18341f2850682c3 0x34ac40381610266 0x79431f89bb0c72 0x24fc3d688f91542)))) (q (q (q (w 0x1f440a689090d1a 0x1a3449f8161045a 0x4ce3e8814d1212 0x26b20b0c9b70041) (w 0x79436743e58492 0x1a5c307833d0676 0x233c48888ea882f 0x118e62b813288ab)) (q (w 0x11d64a48dfb09f5 0x1236269898702e9 0x11d6467891108e9 0x12f643086170ec1) (w 0x13660a580870131 0x181a277c03d1445 0xf455744f1807a 0x141e01e869c89eb))) (q (q (w 0x26f228ac03d0d41 0xf4351451d807a 0xd4e01e83528a3f 0x17fa290c03d0bf5) (w 0xf415a4523807a 0x149601e871e856b 0x139229ec03d0d5d 0xf455444e5807a)) (q (w 0x10f601e843c8a87 0xa4a2a2c03d18e1 0xf46284293807a 0x15a601e8dba8abb) (w 0x1022bcc03d0bb5 0xf43024041807a 0xd4601e83508b13 0xf6a063c03d018d))))))) (q (q (q (q (q (q (w 0xf448043db807a 0x6e01e801a8b43 0x6f2253c03d094d 0xf41da41bd807a) (w 0x176e01e8a0e876b 0xc0a115c03d0455 0xf41c94303807a 0x78411b81c6807b)) (q (w 0x3f4171830d0622 0x21dc1b385970676 0x175c423829d043a 0x12bc17b88b118be) (w 0x1b84375869709a6 0x6620e3c8f91c7e 0x66201bc4af006e 0xde01b850f06b2))) (q (q (w 0x16fc25c84ad0bc5 0x134c28585c50876 0x2644257803702ca 0x38fc37089bb0dbe) (w 0x271a01bc1c711f2 0xacc17084970066 0x71e70e849b053a 0x71c25781651c39)) (q (w 0x6460c886f682cb 0x71e34680fd0cfd 0xf7454780e70155 0x13ea055c145089e) (w 0x18b436f80f7025e 0x137457186411212 0x3de0b782e901a2 0x4be14e80e705c1)))) (q (q (q (w 0x4743d680f70f0d 0x233c43b80ab01fa 0x4bc42385bb0936 0x1f42055c44f14ce) (w 0x1b743c780ab056e 0x233c0b280368157 0xde05588c11db6 0x572055c2c30481)) (q (w 0xbdc05640f7828a 0x4be0b487a0815b 0x4aa035c06b002d 0x3dc218412b82ee) (w 0xd343b28ab881ef 0x5960ea85b282bb 0x20c442583910e91 0x5a642388451066))) (q (q (w 0x5de6b585ad18a5 0x1e2a11bc44f098d 0x21417a4241868a 0x10ec068822e856f) (w 0x12643c587d50482 0x2e141c181d3051a 0x3a52120c84b18c6 0x73c16f821f0bd6)) (q (w 0x113c33d8240868b 0xd1463183830932 0x87a120c2b71146 0xa61208029005e) (w 0xb41798c8f06b9 0x73c5ef829905be 0xd2463180e712ba 0x9bc4a140298052))))) (q (q (q (q (w 0x29f44c5859e8483 0x393c07e81f4868b 0x21ec14e82e312aa 0xd66432812d00e6) (w 0x32c0dc895512ed 0x1cc1ac85e10b92 0x234a1acc865025a 0x29e053841913f6)) (q (w 0x1d8c137806913a5 0x8401281b9014e 0x3844518a410a22 0x31dc4d080110056) (w 0x960c8887b053a 0x184520845b0259 0x260c01287d5029a 0x122c34686951212))) (q (q (w 0x90c11e80fd0676 0x85c30886f70626 0x82012c23910f6 0x1b9a053c2f706b2) (w 0x16f44d042398b7a 0x231433d87d28487 0x22d40e7846d14ba 0x34c4c88511136e)) (q (w 0xcec5b0868d0196 0xc2c37b831301fa 0x20443c58213004a 0x90c17182f105e6) (w 0x29c43d829d07fa 0x179424b40a7825a 0x180415485c5043a 0x204401285111342)))) (q (q (q (w 0x9617182f305e2 0x92137c0e11341 0x29c3ea826f08ae 0x5fc46940258486) (w 0x96012887b0f16 0x2e3a053c5150df5 0xb5a0f2c1e50446 0x1a3419d82fd05c6)) (q (w 0x53431f8909132e 0x82e1de820a8447 0x12e17d804b05f9 0x177a121c5a11c7d) (w 0x5bc3dd426f89c2 0xa1c2cb416f909a 0xd66211830085f7 0x255a1b3c57d19bd))) (q (q (w 0x5ea1c9c4d3131a 0xcfc67582ad072e 0xef634686df067a 0xca21a7c34f1829) (w 0x168401e8689033a 0x67606784d309a2 0xdbc1d9864f0a39 0x1b7c4eb8407080a)) (q (w 0xcec13a819d09fa 0x53c06780f1067e 0x1a5c49d808712ae 0x108c0b184a50946) (w 0x154c0638ad882c7 0xef20cec27704ea 0xcf42cf859d0462 0x2424002868d033a)))))) (q (q (q (q (q (w 0x193c37c814d06de 0x14741a984d30962 0x101464d899d09fa 0x1b04375871b080e) (w 0x108c25284a302c6 0x3264063859c800b 0xca2063c6c10e36 0xcfc17580f11226)) (q (w 0x31c34b893b067a 0x167c31e814a818f 0x26427885530212 0xdbc063819b033e) (w 0xd4c32786890df2 0x135426883030b42 0x108c25284a309a6 0x31e002807100da))) (q (q (w 0x58e27e899316a9 0x2fe06080bf0c81 0x68c4bd822d0bf1 0x2424346860d1606) (w 0x3060a7863f1376 0x101a0cdc3db0dd5 0x21320cecb3f0c32 0x37a0cfc86d021e)) (q (w 0x134c3fa40df8a46 0x8b66918e771342 0x2f92118cc21012d 0x102c1fd432989c2) (w 0x1d9424c436f881a 0x5bc42b43b3892e 0x99c0fb841282df 0x2a1c07741f784ca)))) (q (q (q (w 0x102e1388e9e84cb 0x1cf422c817f0f55 0x10360ad85a30752 0x1b72218cb8b18ed) (w 0x8420682e91a72 0xccc3ee832f0136 0x23c11685610fda 0x38c0c181950862)) (q (w 0x60c22c87ab0c66 0x1f747378230811f 0x8b673b81990fc2 0x108c3fa8b511341) (w 0x174436e85ad04e2 0x6643f087dd081a 0x1eac11680210fda 0x7a419981831cee))) (q (q (w 0x39dc22c87dd0fc2 0x23c1998183081a 0x4862e88120811f 0x820c1c2130041) (w 0x14401042139492 0x8b6535802080a3 0x176a118c3170679 0x1a3436f8ae50c12)) (q (w 0x25ec484826b04da 0xc6c069807316ea 0xc261848020865f 0x5460a8832d0229) (w 0xcba22bc7a70041 0x2494430880711ba 0x1cd400940d381a6 0x774010432f828a))))) (q (q (q (q (w 0x11b62a5803a88b3 0x952256c91b116d 0x3052291c18d0316 0x1b7c1f8459783ee) (w 0x199403389091276 0x10962eb8749084a 0x121e240848713b5 0x175c41b83ad084a)) (q (w 0x9542378252884b 0x1676275802088df 0xd3e0e8834f0b2d 0x16f6065859780c2) (w 0x171642b8d1b10bd 0x8ca2efc0cb09d5 0x265c0a0843905c6 0xc6c2ef89130c7e))) (q (q (w 0xd1c00b4233821e 0x369206ec0cb01ba 0x64c60f45df9306 0x2b5c2de8ab28bc3) (w 0x17c6702834e8b7b 0x167a2fcc34d002d 0x19321dec423077a 0xc541de8bc5037a)) (q (w 0x27e43468263062e 0x2b5c321890909a2 0xb0c2938913177a 0x8218ac423021e) (w 0xee400187fb0b2e 0xc5e08782c30a4e 0x11922cbc34f0041 0x1fc21f446589da)))) (q (q (q (w 0x17ee04286dc887f 0x13f22ffc1d1043d 0x176a20dc41b09be 0xbac30486018b42) (w 0x2ee43ee46058836 0x6fe0df83f28c0f 0x7d40958695067d 0xef2095c06704f2)) (q (w 0x1b0463343bd8e1e 0x9c414183db0762 0x1f7c42c81451afa 0x8c41de42838846) (w 0xd2420442318d1a 0x113413743bd89c2 0x102624885b287e7 0x302248c9170bc1))) (q (q (w 0x127427981bd0a2a 0x5ac0a540c18902 0x13ce2ff8020893b 0x113c18080611afa) (w 0xf6a28ac851028a 0x1786010807304e2 0x3e46e584cd0455 0x201c46e87ad18ae)) (q (w 0x51403983010846 0x36606c814e81f3 0x17fe0c5824f100d 0x44203fc07f06e5) (w 0x22e4301411189aa 0x6021b9c10f06a2 0x4c421c418184f2 0x1a3c33e89911376)))))))) (q (q (q (q (q (q (q (w 0xcea098c31b0d1a 0x277c07741ed83da 0xa640fb4415882a 0x39c0e7895d05be) (w 0x9c4039834489ab 0x182e26a80208c07 0x1b2215bc2b70041 0x882223c44709e2)) (q (w 0x25841e8461383fe 0x186e3c784d48c2f 0x33ac30fc49b0f05 0x9d413b80088c4b) (w 0x10e453d8d8f054e 0x18fc48489970d1a 0xc6c0a089130682 0x2d40f24009821e))) (q (q (w 0x10e417f817514f6 0x18fc48489970d1a 0x8205ac10f0636 0x39c3f041e580ee) (w 0x2df471f462d87ba 0x24244ee86df0972 0x532319c4d30c7e 0x70c1ae422b8456)) (q (w 0x18e616d82df0532 0x134c057876d152d 0x26cc29183da8c7b 0x233c18d86828c83) (w 0x2254256875711a6 0x174457f464f90ae 0xb5e16b82fc8ca7 0x2f142228291017d)))) (q (q (q (w 0x147c01e852109b2 0x58c06384d10606 0x14251806d00e2 0x8541f04005894a) (w 0x8cc22d81d8817f 0x108c47c88610636 0xc6c0988262818f 0x227c42888a31072)) (q (w 0x31e30c80c70263 0xc6c1198ecd04c5 0x225445b88d3119e 0x16843b8416390ae) (w 0x21642cf8bc3178a 0x9dc19f41d98fbe 0xe5c0bd8ba7042b 0xc943ef852703b2))) (q (q (w 0xbc405f417b84c6 0x9a442f871504be 0x152c2ab859f16ee 0x18406140bf83a2) (w 0x1b6c4f283630be2 0x18342f0817b017e 0x1b8434b89f91376 0x134c27e86eb0dca)) (q (w 0x1f7c42a886510c2 0x8cc22d417b90b2 0x230447c81d98726 0x16f4002878a888b) (w 0x149c11988e5101e 0x8c2002c10f08f6 0x1e445a88909101e 0x149c002802104e2))))) (q (q (q (q (w 0x264038814e800b 0x13aa251c10b087a 0x1dec2d084a30672 0x15a219cc8b90fe6) (w 0x6c4a78b37071e 0x106c19c802104e2 0x275c4c1892109fa 0x98c34686951212)) (q (w 0x1fcc45c88c50636 0x160bd8445000a 0x1bd2098c1311125 0x58c0638131000a) (w 0x12544c88b96800b 0x13f406580430dbe 0x134c05785d1002e 0xdca063c10f0e6a))) (q (q (w 0x31c6b6413185ca 0x35bc329879d036a 0x268c4284005800a 0x84431831e818f) (w 0x5ee0a288f90466 0x98c0dac31d0d1d 0x5ec21188a30636 0x8219cc619018e)) (q (w 0x4f427088270e1a 0xc94108885f178a 0x98c043869b0c1a 0x26cc49d89ff1376) (w 0x1b7c37081b70d2e 0x13f432e865f0dd6 0x134c009864b0c9a 0x1f7c432885110c2)))) (q (q (q (w 0xb0c293814510b2 0x23942528302827b 0x2bc56b8bbd0f16 0x23d2108c10f0196) (w 0x8441a3831703b2 0x11ec16185270bb2 0x8cc4a98b5083b3 0x121c2de845a8423)) (q (w 0x76418a80170902 0x84445188e5101e 0x4f609e817b021e 0xe341cb8b770091) (w 0x52a024c69906a6 0x1204038851d06a2 0x12432583f1093e 0x248427e841b09b6))) (q (q (w 0x24244eb89f91306 0x1a3434986950d2e 0x2314460831b04c6 0x21543f988b91126) (w 0xb0c0b18339027a 0x2aea024c0050a4e 0x244c1ff82c90da2 0x108c47c816b12b2)) (q (w 0x3ae46fe413d821e 0x5ac48980dd0592 0x20e4451831b021e 0x2bfc30c80c7027a) (w 0x58e1738214827b 0x1bec0d186271455 0x42430685430a42 0x36603880d882d7)))))) (q (q (q (q (q (w 0x5ac2e280dd1779 0x26ec043816301b2 0x1a5c49d899113f2 0x1bac36f86e50dc2) (w 0x218441884d309fa 0x21643ef886510a2 0xd1c42241638a4e 0x1cd42698583002e)) (q (w 0x20dc42380cb0636 0x43c0a280891096 0x123416480ae8113 0x8401489a082d7) (w 0x5ac4da816b0cce 0x2240b588f91146 0x1fd2044c13d02c6 0x25f476441638692))) (q (q (w 0x7c389416b89fa 0xe341cc8c9700e2 0xb9416384a706e6 0x7e18d81751b26) (w 0x36464b843d0a3d 0x1a34349890913f2 0x4c200fc921003e 0x1a5c49d817501b2)) (q (w 0x136c24e801f0dd6 0x9dc13a816b09be 0x58c45f857d0e5e 0xc6c46088b90fe6) (w 0x20ec310847b10aa 0x22444988c518ba 0x160248005027a 0x12b4469818f1079)))) (q (q (q (w 0x1240028857116e 0x7e06585ca800b 0x125c253838b070d 0x7c0574049807a) (w 0x382c00fc423086e 0x43c708831b09a6 0x33ca044c6611aa6 0x264448986570196)) (q (w 0x1404440d99212 0x145a044c0051aa2 0x1b7c4eb86eb1276 0x18426a8e7a8263) (w 0x218421b8131027b 0x32c2c7863882c7 0x4f4202814f0762 0x275c0b1827f0bd6))) (q (q (w 0x10dc37586df1276 0x58e430886509a6 0x5146be82710689 0x4fa0b5c86110a2) (w 0x31c0b5802102c6 0x4fe0a2885d10a2 0x23e409ec13d063d 0xa473d41638846)) (q (w 0x134c18e899e82d7 0x58e0b1816b0636 0x4f60b1813d1145 0x108c13883450461) (w 0xc7c336852311f2 0x1e4403986431212 0xc6c0da8a7a82c7 0x58c44f82711146))))) (q (q (q (q (w 0x37ca09ec13d0042 0x4f40b1c0170e6a 0x4f60448005027e 0xd9c27e852906d9) (w 0x31c42f886509a6 0x4fe42e885110c2 0x190c21d86bd1809 0x1220b5c913045e)) (q (w 0x33ac24d816b0196 0x239423d80d90dbe 0x1b40388029101e 0x11dc3fd84cf09a2) (w 0x23d433d88f90846 0x3abc6ae4049821e 0x43c0a288f10c62 0x12418d84d3003e))) (q (q (w 0x23a200fc13f021e 0x11bc59f85350006 0x1cc321866d0d7a 0xb0c00f80210f22) (w 0xa9c7534003827e 0x183c0ba89130872 0x9dc13a86971276 0x338c52b80530e76)) (q (w 0x225c45188390636 0xb0c001889d113e 0x4f409f8163027e 0xe8a001c089000a) (w 0x2f7a00fc58116f2 0x39c0e784d5005a 0x21540a2806b0fea 0x224c46086030042)))) (q (q (q (w 0x22400188bd0c32 0xbc431c4003800a 0x1842c08b791ae2 0x2d436289570042) (w 0x234c32780090196 0x5142ad88cf0b9a 0x1446588570586 0xc45b8895118e)) (q (w 0x10e413b881a8013 0xb8c10189970e42 0x5041a081b30c7e 0x12618d82c31226) (w 0x1c432b80b7088d 0x24c44ab80870dae 0x135c02480cb016a 0xb0c469831b0b06))) (q (q (w 0x225423d88c70fee 0x233c23e8d55116e 0x12b400488cd0aee 0x1400188571196) (w 0xc0028d6a8007 0x134c18e8ede8013 0x311c6268c630636 0x140048d691d1e)) (q (w 0x140018c490006 0x260ea8d2e8007 0x15ba024c1d70fc1 0x13f41d8849b17f2) (w 0x1b0437584051242 0x124010827107b6 0x12643087df10b2 0x840eb819513cd))))))) (q (q (q (q (q (q (w 0x219402480611afa 0xc0638851028a 0x2fc1b1824c8093 0x1c6a029c6db05f2) (w 0x22613888f307b6 0x1452024c0490de9 0x77463a40b5877a 0x2b1414186290042)) (q (w 0x279205fc85109c2 0x26dc2f483e70062 0x14c1ac84ed1a76 0x18410f4053828a) (w 0x21440e8805301b3 0x31c05a80bf10ca 0x35f4044405390c2 0x217c43280530042))) (q (q (w 0x31c02480b5017e 0x51442c87df10c2 0x8ac3d640498006 0xbbc231405398ae) (w 0x37b40994089899a 0x17b416b40b598ae 0x2fe40a6863f132e 0x6fc36e82b301fa)) (q (w 0x156c0a28089016a 0x22647c831b0aaa 0x18403985f10041 0x1322044c53b0112) (w 0x2e7c73d40b596ca 0x2a41ef40898112 0x2fe26682ef086e 0x4ce0eb85e917a1)))) (q (q (q (w 0x167c47286410e35 0x4f60398271166e 0x4f4099c1330041 0x2262a580890846) (w 0x39ea09fc0610601 0x12404481418012 0x191c24a40898006 0x30c203849b0d82)) (q (w 0x102436e80d90846 0x7440eb82f906c6 0xbbc02940c389ce 0x23744038145099a) (w 0x1b74159816480a7 0x58e204854881b3 0x8406c84230279 0x224024854b0186))) (q (q (w 0x253c1b185408187 0x4f428c86410d82 0x1cc06c842304e2 0x30c27386db0042) (w 0x22637a80490112 0xbbc2fb85a71ce9 0x6fc62a40c3899a 0x10ac01d40d981fa)) (q (w 0xf42fb80210ad2 0xa441a784f101be 0x11c06580150b4e 0xbfc0a582fd00c2) (w 0x2f0406180d9029a 0xb0c0a2854b0aaa 0x242423d87eb112e 0x1a3c4dd868d0cfa))))) (q (q (q (q (w 0xc6c131869313f2 0x5644f81411146 0x252c26d85c30769 0x152c6fe85f516ee) (w 0x1a4c36d89bb13f2 0x15f413180210d1e 0x2274451831b0af2 0x227c44b801509ce)) (q (w 0xc04486f50fd6 0x12ac1fb40158092 0x13ca01dc35506ae 0x1b741ac806100e6) (w 0xf61de844f16a6 0x1cac12b8031163d 0x4fa018ce7b03aa 0x9ec4f384ed13c2))) (q (q (w 0xa641ae841303ba 0x155c2f487151a76 0xe14016821e808f 0xc40e8804713ca) (w 0x14e05f8052808f 0x107c06080d30f0d 0x9ac20b86eb07e2 0x374c18d8a2704da)) (q (w 0x1cc40388dd11f2 0x2c32044c3d50042 0x9c409e85190c82 0x3bc04480bf8846) (w 0x840398053079e 0xc400b82c3008e 0xc0248015007a 0x27941bd8198808f)))) (q (q (q (w 0x13ea029c5550db6 0x1bac1f8841b0182 0x289c136826b082e 0x237447c8dd30636) (w 0x3602044c073100e 0x1cc0448423090e 0x13d44cc86ce8113 0x1c1c346820b0676)) (q (w 0x9ac0db8417066e 0x157451386f104da 0x23e46e985690636 0x1cc40388dd11e2) (w 0x1cc05f8089099a 0x11c1c580530042 0x5c29382c30062 0xc0248015007a))) (q (q (w 0x6dc02583be807b 0x149437886b30556 0x137c26d855d0a0e 0x260c6fe85f5192e) (w 0x19f44ff89bb13f2 0x1a3434786930d2a 0x228c18d8ce304c6 0xf444e8897113e)) (q (w 0x149c02480150062 0x19e200ac003095e 0x75c358403d85e6 0xf0a023c0150b9a) (w 0x1adc21b810b07b2 0x1bac0a6895b18ce 0x242448f89d70036 0x1cc13882310c82)))))) (q (q (q (q (q (w 0x23543ff80470042 0x354c25785cd1c16 0x5432c8003002a 0x185a023c0150cc2) (w 0x113c56b849b0b76 0x32c2db8e008093 0x3f400f850f0092 0x184033874b0c5a)) (q (w 0x5c227851306b2 0x217443080c70ba6 0x12e15983dc8093 0x1b7415981cf0445) (w 0x23e418d804b01fa 0x11c001844f06b2 0x14e30d82ce8097 0x11c02481450096))) (q (q (w 0xb62025c003002a 0xbc414c863913e6 0x1a1200fc01f0b02 0x131c14385bf01fa) (w 0x962044c3d10966 0x52421e8365037a 0x2fe0368071020e 0x2f144cb82a705f9)) (q (w 0x52c5b081bd0c7e 0x393449840c195ae 0x2fc06080cb0902 0x136c26f80890876) (w 0x15f467b872f099a 0xc6c00f850f11d2 0x184033875b1be6 0x108c46a87ff13c6)))) (q (q (q (w 0x12c00b8c5f0ba6 0xc02380150092 0x299c2f282de803f 0x113c1ac88608093) (w 0x12e039885d08fa 0x2704033c3630ae5 0xec406580e707da 0x51426583dd151e)) (q (w 0xec46c140c3889e 0x126427483630d72 0x3e436e82b306f2 0x3f40a686430d7a) (w 0x113c14783590186 0x317a025c04b00e6 0x5c03989e30846 0x5400f80210096))) (q (q (w 0x1fb200fc003008e 0x3f41ee804b81ce 0x53402586ec81a7 0x2144451831b01a6) (w 0x3660a280528097 0x297424a80490981 0x52c17e80cb050e 0x369434686450cfa)) (q (w 0x34c06c80211b1e 0x227c451831b0096 0x226c23e8851089e 0xc00a8047003e) (w 0x540eb87f8802b 0x1e8c23488cc803f 0x372c4ad80cb01fa 0x20941388b6f029a))))) (q (q (q (q (w 0x242448f801f0042 0x234c18d82630d1a 0x215c0018145119e 0x15dc37a8015112a) (w 0xaac724401f802a 0x108420e852509ca 0x28bc3fc404788ce 0x12447980208093)) (q (w 0x1d5c0238a6104d2 0x27e452b85f50ad6 0x1a3c349867d1376 0x2f418d82630d1a) (w 0xc446688cf11a6 0x22544638857095e 0x12630d87f8808f 0x209406181c71b1d))) (q (q (w 0x234c18d80490042 0x233c44a8857028a 0x7c02388cb08fa 0x5da00ac003002a) (w 0x8fc118401f8a12 0x654133404784f2 0x2bec2498061152a 0x1554339404986b2)) (q (w 0x4040b8404b81de 0x10dc3ca85750dd6 0x20dc266809307ea 0x1dc51f83408127) (w 0x181c3ee80cb005e 0xf2404984c901fa 0xc6c02484490096 0x2bfc02387491096)))) (q (q (q (w 0x20dc3ed8043108e 0xbe27385271062 0x10dc1cb84db000d 0x4c402689d30b0e) (w 0x1cc09e82711016 0x152023c31b08f6 0x2bfc0238021005e 0x1f6c021884b108e)) (q (w 0x149c00188371062 0x7c37a85d1002a 0x83a00fc0150006 0x3f44cd8bbd099a) (w 0x7c427c83f7151e 0x16ec2b980cb0a72 0x16b422784af0c3a 0x2a3c0688e06805f))) (q (q (w 0xbc24d827f0ee2 0xbe058844f018e 0x1372023c5bb0331 0x1e1c024ca8f01fa) (w 0x23e418d804704fe 0xa40cc404b889e 0x1a5c3928ad68053 0x33ac54786eb01fa)) (q (w 0xa4023849b04fe 0x12c21186670042 0x183c7404029889e 0xfdc39d82c5151e) (w 0x16fc27c85f503da 0x18742b9853903e2 0x1dda025c31b089e 0x338c025827f0092))))))))) (q (q (q (q (q (q (q (q (w 0xbc01488a30636 0x113c05885ad09c2 0xa600f80150006 0x131c07e80d50181) (w 0xbe3ed883f028a 0x152c34b8e630bdd 0x120467588150dd6 0x10ec27b80bf0182)) (q (w 0x133426d84df005e 0x19542be8cf70e5e 0xc6c3ed883f09c2 0x278c41888471096) (w 0xbe41b8aff002e 0x1cac2a588a11d0d 0x1264238e7b03a6 0x15a42a5838b1641))) (q (q (w 0x35c24084f1102a 0x22421d80bf0182 0x1cbc26684db09be 0x12432a857d19ee) (w 0x212c18d87db107e 0x1c40308831108e 0x278c5a3802100da 0x51441b8aff002e)) (q (w 0x9d430984168093 0x15f4675872f0dd6 0x138401786550936 0x5c4f180610092) (w 0x212c18d8aff107e 0x175c4188837108e 0x540018029002e 0x2c46294029803e)))) (q (q (q (w 0x13fc71f8618805f 0x1561a686f48093 0x1de2e8806d8086 0x2d22049c03f0c2d) (w 0x13fc08786eb0c42 0x103438440bf9566 0x23ba061c1730183 0x13c43040c7809e)) (q (w 0x13e42a874b10ca 0x1b4c1e283ef0d71 0x3ec618815681a7 0x366726870481af) (w 0x121413980691151 0x39e0e1802081bf 0x8207cc2190041 0x21401040fb839e))) (q (q (w 0x41e0e98020810b 0x82085c95f0041 0x97c01040818102 0x4f60e88020821f) (w 0x8203dc07b0041 0x9f4010413f84b6 0x59652580208283 0x114a0b5c249032d)) (q (w 0x285c01041718492 0x5ee1248a1482ef 0x820c7c2490b61 0x9242da4197982e) (w 0x6d65e580208367 0x820dbcb6b0041 0x33fc01041bd927a 0x70e36d8020837f))))) (q (q (q (q (w 0x820e3c5fd0041 0xa2c01041cf9a5a 0x74e124821a83a3 0x820ecc5050041) (w 0x92455e4115822a 0x7c65c2802083bb 0x82101ca2f0041 0xb04010420b9546)) (q (w 0x8462398020841f 0x8210ac3a30041 0x2b2c01042199682 0x79e0f380208437) (w 0x8210fc6a70041 0xafc0104223860e 0x8be12484328457 0x8205dc0bb0041))) (q (q (w 0x32ec01041eb83d6 0x8fe65c80208467 0x49a126c62f0041 0x7a401041278492) (w 0x95e146802083d3 0x8212ccd370041 0xa24010425b93de 0x99e737802084bf)) (q (w 0x8204dc09b0041 0x92416540a18142 0x9d6241802084e7 0x820a8c1510041) (w 0x76c01041cd839a 0x9de1a5802083b7 0xca20fbc1f70041 0x17ec01042498492)))) (q (q (q (w 0xf601e802084f7 0x8213ec43f0041 0x14c01041d783ae 0xa0e30d802080a7) (w 0x5a010c07f0041 0x1ca40aa407f881a 0x556206815b02a6 0xa2624d84a10bf1)) (q (w 0x65a145cb1519a1 0x23c3ad428d8142 0xf2c12e81ae8523 0xc7c030863c835f) (w 0xa66047874c84bb 0x13841a48127068d 0xa9e5d88648824f 0x213442b801f0f75))) (q (q (w 0x1f1a0b7c16f0557 0x15ec1ba41298252 0xafe13987088567 0x18f42168b5f0e99) (w 0x21ec43b886d015e 0x97c73d42c190de 0xb0c15f825f89c2 0x215a15fc0ab0ba2)) (q (w 0x26ba162c84d0052 0x25ac057886d04ea 0x1c22163c86f10f6 0xb0c05585d104ea) (w 0x37416182c7000a 0x156c6a082bf058a 0x21b2002c0ab0ba2 0x25ac05789af0b5a)))))) (q (q (q (q (q (w 0x225213ac86f10f6 0x9d401488cf0cce 0x37415f82c5000a 0x1384161855b1a82) (w 0x1c22002c0ab0ba2 0xd243f040dd824e 0x2ac2e885d7002e 0x174406e800503d2)) (q (w 0x74a002c2c30156 0x6c41ad80dd8b26 0x9bc2c5829f08a2 0x49e27081af04be) (w 0xa320e9c5a30009 0x2ac27081d301ae 0x35e002815b0ba2 0x155412481ab01b9))) (q (q (w 0xfcc0bd83c901de 0x6c430a40dd89c2 0x162c228829f06b6 0x35c06e84e104de) (w 0x2ac002840d024e 0x17fa002c5d10586 0xc941ba40d7831a 0x39fc23c417b8afa)) (q (w 0x7bc3b8806116be 0xb141a6837d0952 0x175c00b8861109a 0x11720e9c2c31d1e) (w 0x29440f7c37d01b6 0x9be08d82368493 0x133427188550f2e 0x158a048ccf70122)))) (q (q (q (w 0x15ac174871b0d2e 0x23c3a5877104f2 0x92442880910152 0x174442b81d30f76) (w 0x2184432857d109a 0x175c00b800510be 0x2152048c2c31d1e 0xd34069849b0686)) (q (w 0xb142eb801708ba 0x9c42e882c30156 0x2184048886510ae 0xa8411741d3909a) (w 0x8be22e834d06b6 0x1334269826f10a9 0x21444058cdd0152 0x175c7478017045e))) (q (q (w 0x21942be81d30f76 0x217c2e882c310ae 0x244430884d000a 0x109c2af84048123) (w 0x74e120856b00d2 0xb02048c0c10121 0x1174069877301a2 0x3f40e287728483)) (q (w 0x2c02382370936 0xa2a005c2c30b5a 0x2c436819f09a6 0x904434896b044e) (w 0x2ac0f489af0f7a 0x21d404885d10586 0x11e437887b000a 0x11c0e2c40d135d))))) (q (q (q (q (w 0x248c15c40478586 0x126c3b9886d1c7e 0x90622e834d01a6 0x89c005839310d9) (w 0x514120896b18de 0x21bc02380ab135e 0x1744048800510f6 0xa64113400b8586)) (q (w 0x8bc434896b128a 0x2ac4d7800b0f7a 0x21d443b80910586 0x11c437887b000a) (w 0x1d8a005c2c3038a 0xba406880610046 0x1e2c06980db04fa 0x1f54014845d06fa))) (q (q (w 0xec43964023800a 0x10b472089a50eaa 0x126c03080bf0832 0xd3406980db04fa) (w 0x14014845d06fa 0x5c055800b0ba2 0x11e04882c30bae 0xdf4069827d0251)) (q (w 0x2ac2e8800508ba 0x2440f485d7002e 0x126c06c8aa4817f 0x1ae4281804b0762) (w 0x33dc266898f0b5a 0x350422080bf0f82 0x14011831b008e 0x7a4055800b0ba2)))) (q (q (q (w 0xb0c2eb80170122 0x11e06984bc8047 0x1f44014845d0f0e 0x175c00b802311f2) (w 0x2442e880ab03d2 0x12b445940238016 0x174422e877d01a6 0x22ca05fc8d30122)) (q (w 0x9fc3be8a8f01fa 0xc2d6844f0096 0x7a404b87c7017e 0x2f446989cf002e) (w 0x2442e882c30046 0x11e2011c00b000a 0x1e2c3ea80db00c2 0xb0c117845d06fa))) (q (q (w 0x93c0538d968097 0x15fc48f839708c2 0x2c6c1188ceb086e 0x1c6c02588a31296) (w 0x2394704866b0dd6 0x1404888f5101e 0x2c13880ab0a4e 0x25e2eb80170046)) (q (w 0x1f3c06982b9117d 0xb0c117845d0f0a 0x7cc033853c814f 0x4d45a8839709b6) (w 0x108c67584370836 0xa444e894b1a82 0x275c4fc8983014e 0x1a4c34a88d91212))))))) (q (q (q (q (q (q (w 0x25c53d8e9f0d1a 0x174413885d7002e 0x14011800b0122 0x11c3e840678156) (w 0xb0c117845d0f0e 0x11e47c800b0ba2 0x11c446081210b59 0xa43e8808f0f5a)) (q (w 0x175c00b8047113e 0x23c46e98e9f14aa 0xb0c055806711f2 0x8c00580910ba2) (w 0x102c4694047800a 0x8c02388cf119a 0x3040058091000a 0x1ac2005c039000b))) (q (q (w 0x35ac011c0110b9a 0x19e0088196808f 0x5d471f80f10edd 0x97418e868f0dc2) (w 0x11c62980b11076 0x212c18d87b9107a 0x11e00288331062 0x1d52048c0111cf5)) (q (w 0x11a04bc8bf0d6a 0x10b41c8406780ce 0x26843fc800f0fca 0x1b7404886ef0fc2) (w 0x77c00740a78022 0x9ec3fa89a10ff2 0x29a007cb5f00c2 0x11e023806716be)))) (q (q (q (w 0x4413340678016 0x1dc023c04700ce 0x139c60f86f480cf 0x2ae1788bd0814f) (w 0xf47458a1d0826 0x32c2d9403d827a 0x1eec3a5827913e2 0x4f40a340bf90c2)) (q (w 0x2360cc808c8183 0x304046800f0251 0x2d7c5e882e3017e 0x7ec008803d00c2) (w 0x29c0238067027a 0x3e0238067027a 0x11c00782490de9 0xec459e8680801f))) (q (q (w 0x1e5417784c50b4a 0x130428182870082 0xd5c27c844d0912 0x5a2020c83f0fb6) (w 0x144238749085a 0x20ec020802080cf 0x2d7c0f78017065e 0x20cc425831b00ce)) (q (w 0x211441e88471062 0x14023800f04be 0x582010c005076e 0x440cc89610126) (w 0x3e0238021001e 0x168c05080bb02ad 0x14007817302b6 0x862068658801f))))) (q (q (q (q (w 0x1fe2020c3891411 0x3fa023c15b1c76 0x1fa033c17d02f2 0xc7441d407f8b9e) (w 0x29ec629868f0162 0x20c46b5884b0636 0x211c13887b902e6 0x23600780051066)) (q (w 0x2340368273024d 0x212a036c005001e 0x1b44228579000a 0x5cc41f88311066) (w 0x20f40078005108e 0x443f0406d800a 0x1b2049c06d011b 0x443f240a18122))) (q (q (w 0x14bc2998a0c814f 0x13ea05dc271049e 0x260c4dd80bf856a 0x1c64388842b0852) (w 0x12e2060c59b1426 0x24244c88377016e 0x1be03785430b12 0x1b7c39883e3017d)) (q (w 0x2fe2bc87d4816f 0x1ef43e887c70f9e 0x5ea06cc7bb0f92 0x258424740db855a) (w 0xb743fc41218332 0x24c0078011024f 0x1b62d1806d0142 0x20e04180e305e9)))) (q (q (q (w 0x2e048800b00d9 0x211c42285791095 0x20cc418883f107a 0x24e005800f000a) (w 0x440078127011a 0x20ba005c00b0126 0x19c05180470392 0x140b9815b1c76)) (q (w 0x20f2005c06d0016 0x1441987b9003e 0x7f46f3400f8016 0x4cc40e401f801e) (w 0x1844eb840706c6 0x75c131803d0d1a 0xc6c2e68d3f0f9a 0x1f443e387d50846))) (q (q (w 0x2c15580150f82 0xba00fc01f001e 0x1ee441e80030052 0xe00580051066) (w 0x5c227805306b1 0x21a43de88770ba6 0x7f4439886f0016 0x2972014c01f0006)) (q (w 0x32c36f860b1d62 0xe4c057843700c2 0xa4035886d09a6 0x21a4437887b12d6) (w 0x21340fe88770f7a 0xa600f80030016 0x33842d482830d59 0xb8c0e88bd0805f)))))) (q (q (q (q (q (w 0x1f145a8848d04d2 0x1f1c3ea8423005e 0x543dd87c10fa2 0xa400f80030016) (w 0x4041518798803f 0x2fe424d8ab301fa 0x173447f88731cf6 0x31bc43d839310da)) (q (w 0x3c3de886f12d6 0xa6005801f02de 0x1f342a580090d59 0x1f542e68d3f166e) (w 0x1f443e3842304e2 0x3c01480150f82 0xa6005801f02de 0x21b4017c44f06b1))) (q (q (w 0x278c00b887b0726 0x21a4437896b18de 0x7c42688770f7a 0x189201ec0290016) (w 0x2d4434a87c51306 0x9c43ea85a914f6 0x1f443e38ce10846 0xf400a87bb0f82)) (q (w 0x2c00f80290006 0xa60fd8de6803f 0x21a40cf8a1f10d9 0x13440a403d8016) (w 0x126c5fc8126808f 0x21cc43d857d008e 0x31bc4f185cd11fe 0x21bc43a896b0052)))) (q (q (q (w 0x1f8c43b87bd10d2 0x2c00f82ab001e 0x12544b081ce8053 0x34fc09e81d702c6) (w 0x1f340e18e3d0bda 0xc6c39782690b9a 0xaac27387d50882 0x1f443e387c10846)) (q (w 0x2c00f8029002a 0x1f1c3e780bf001e 0xa400a87c90fa2 0x2c00f800f0556) (w 0x3ec2db82de801f 0x5422787e50502 0x14b438b40298016 0xa443684d306ce))) (q (q (w 0x143c43d85d3002e 0x21d44b581fb10e6 0x213443b886910de 0xc005801f002a) (w 0x16742874029801e 0x8dc04480fd1c0a 0x16a2026c31b089e 0x9a4119804d0f3e)) (q (w 0x1cbc3a184cd131e 0x110418d839119ee 0x1f1c3e784230faa 0x1eec3de87c10fa2) (w 0xc005801f0052 0xbc00b4029801e 0x25ac63789e3007a 0x21dc434886f10ea))))) (q (q (q (q (w 0xc005801f002a 0xa406c8029001e 0x1401c8003803e 0xc0eb8ca4801f) (w 0x1f9200ac6f5001e 0x5e43a6401f8b2a 0x21ca014c227128a 0x17340078003003e)) (q (w 0x33ac4f585de803f 0x247c24d811b04a6 0x6e424b83b301fa 0x16cc01989630462) (w 0x6cc330885d0ffe 0x1734072800b031e 0x1654652402f84e2 0x3c00f8003005e))) (q (q (w 0x44c4284015802a 0x260c24a84370876 0x1a3434a849b1322 0x27f40548d8f134e) (w 0x1bd200fc2710016 0x36840624015802a 0xbe0728061195a 0x1b7201ec0151c15)) (q (w 0x54001803d0b2a 0x16543fc4015801e 0x1441e85cd1196 0x182a00ac0150006) (w 0x274305403d8102 0x3292026c44f14ba 0xc00a800f007a 0x165c04089c680a7)))) (q (q (q (w 0x20417881f680cf 0x1ac4035c1bf01f6 0x14c00780170ba6 0x3cc10a406d8006) (w 0x13840ec84590c52 0x3212040c13d0016 0x20403380e104ae 0x14c007806d027a)) (q (w 0x3e00a80030016 0x2c41388b5b1075 0x14419883115fe 0x201467540538016) (w 0x126c07e80ad05c2 0xf7443d8a5d14ce 0x394257844f0c3a 0x2260058869109a))) (q (q (w 0x41405482fb0e45 0x37c3a681790f32 0x1bac37089b30c1e 0x21b443d84d3086e) (w 0x213443488730112 0x3c029800b0006 0x13344d34089802a 0x46c2878b310152)) (q (w 0x38042db82650936 0x394227861d07ba 0x228a046c00b051e 0x2c428889316a2) (w 0x1bac06388bc8127 0x24c03480c5068a 0x7c19989e10e6e 0x3940448271011a)))))))) (q (q (q (q (q (q (w 0x3c00a800300a6 0x24e62080898016 0x14f2050c00b0b5d 0x33ac5ff849f08fe) (w 0x202c34a85871306 0x8c418d8a7b13ae 0x1ffc46a857916a2 0x108c2e98df310ba)) (q (w 0x5c04982710142 0x3292044c00f0112 0x3a42049c44f16a6 0x6ec0bc8da117fa) (w 0xd1c43a809310da 0x21a4419896b01ca 0x2860058005109a 0x14e00a8053001d))) (q (q (w 0x28e44e85791145 0x2a60058851112e 0x1a940278b51012d 0x31436086eb0e36) (w 0x7c199873700d2 0x24c1a380a90846 0x284138805301ca 0x224005800f0006)) (q (w 0xa443d401f802a 0x54001803110ea 0x21a44268089001e 0x2c4b580051066) (w 0x211406e883a8053 0x2bfc425857916a2 0x2c0028831107e 0xa41388089002a)))) (q (q (q (w 0xc4051404f801e 0x2240058851112e 0x13c0078029002a 0x260c25d877080a7) (w 0xc442f88f30e32 0x8c2034c42310ca 0x1b044eb89b301ae 0x11b4295409784e2)) (q (w 0xec4201836308fe 0x138456286290476 0x382412740a18846 0x1a5c4d981b914f6) (w 0x33ac17186eb05be 0x1dfc2bc40a38206 0x2a62508def18f6 0x25c05080e105b9))) (q (q (w 0x14c293800300d2 0x7c00b8029009e 0x2b600a800f0112 0x1a404b80a10151) (w 0xa402780530a4e 0x3c044801f002e 0x28405680a3002a 0x13c0298069012e)) (q (w 0x7c00b802904e2 0x5400780890a4e 0x317c01e86dc803f 0x20407280668053) (w 0x7c42380150052 0x6fa014c003000a 0x1a7a01ec48d05c6 0x258c3d680fd1d5a))))) (q (q (q (q (w 0xf44f0807b0666 0x23041dc88f90636 0x317c44f80e5009a 0x211c001886110ee) (w 0x23c40058015000a 0x19a014c01f0052 0x211c00180290452 0x3a42014c005003e)) (q (w 0xccc4f08da108d6 0x374c1dc81110f5a 0x24c1a388c111e2 0x21dc002884701ca) (w 0xf6005889f10c2 0x29540138a8b1661 0x297404e826504d2 0x21dc227808d0932))) (q (q (w 0x211c00180e50052 0x541478005003e 0x36845a840278016 0x218443b800b13c2) (w 0x258a026c029003e 0x1341998cad024a 0x211c00188f91182 0x16da026c01f000a)) (q (w 0x113c0138e010a1e 0x5400580e5009a 0xc002801f108e 0x2c32013c01f18be) (w 0x27846d0846b018a 0x14423889f10ee 0x9c01e80170016 0xc00a801f0052)))) (q (q (q (w 0x3f44068a2c807b 0x30ec03a890d05c6 0x540188dd30dba 0x7c423886110ee) (w 0x9c0148003000a 0x7c4238229007a 0x49200fc003000a 0xb841f28a67089e)) (q (w 0x258c07e82fd050e 0x37c3ab8333195a 0x29ec346891f0cfa 0x225442b88d30636) (w 0x1441e80030016 0x1b413888cb002a 0x39400f886f119e 0xc46585d3002e))) (q (q (w 0xe002801f107a 0xb62005c31b11a5 0xb8c0dc867d1cd2 0x363c149892d0d1a) (w 0x2334005820704e2 0xc293800f0062 0x215c3fb886f119e 0x1400a801f107a)) (q (w 0x2e60987c48007 0x1fe2007c5a30005 0xea407f817902fe 0x5639e815b1c4e) (w 0xc007800502e6 0x1620d86008007 0x962007c2f70005 0x314a00fc0030a12)))))) (q (q (w 0xc00f8e7b038e 0x8f40068e7a803f 0x14242e386f70456 0xc07c801f04b2) (w 0x9e14d8002803f 0xa014c32b0005 0x3e4001403d842e 0x13e08e8002809b)) (w 0xa029c11f0005 0x4640014067860a 0xd3 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(1,186),(2,1010265462141132823406800273433),(3,31738066279019207557824551),(4,1044962121572868231),(5,109416420733222023143743518),(6,102816619528327),(7,59),(8,13893034119),(9,5829734127279257632800),(10,12282224673),(11,1753174),(12,995415378846400626),(13,1022662088029581465168818470943),(15,129208053096494),(16,15435980833),(17,126457730228339),(18,102816619135090),(19,12148170866),(20,12685058205),(21,842273745229897842),(23,1072121060536168086318673682464),(24,129208119910514),(27,118210050277488),(28,12215115830),(29,1040451924875878514),(30,15772000427),(31,14161666199),(32,70730646931632093517693062),(33,119309226369078),(34,842273747176349831),(35,153825576495253248389362498283154331402271),(36,106393515834313753963986976),(37,571993285550160501928903442479),(38,15771983918),(39,14698127515),(40,1058448728111824942),(41,14698143899),(42,127008090218611),(46,66498742345067553988231308),(47,309519165923789312967666040849),(49,7932942212247137140871),(51,12685041819),(52,10671595675),(53,100615985356846),(55,8377637925548612413358645560205327),(58,716157013214765191),(59,127007486034035),(60,1277980),(62,70730646931614497103020064),(63,942113),(65,118211392823431),(66,113809051148334),(67,10551947481160811274251),(71,118208171581585),(72,15772278967),(74,8296297847301297351307029624668192),(76,15089589791725851959306),(77,118210050646062),(82,1040449175492542598),(83,13893034048),(85,12282404998),(88,986406528108871734),(90,1058470171944501402),(91,560806112185615229008011314614460590981152),(92,12148154512),(93,747749939867752461023859564586),(94,15704367200),(96,20771499908641220517549033045258272800),(97,1490977),(98,1072111387911702669827462397966),(105,8523382168583600185458),(106,117659959279639),(109,61147023387113378019977310188389924898),(115,100616656707630),(117,12987489691780497276944),(118,12215115863),(119,14228750536),(122,10994750418568285085706),(123,8043600157037895843871),(125,100616522227758),(127,1277985),(129,279803768576604373966018437152),(131,127004801294382),(133,1044962120431624238),(135,96768433111086),(138,6936818037214422122542),(144,16375660658),(149,2292152469458943388017051666980881),(150,102816619053134),(151,29319661219454987001913369),(152,874050957662197947152369704974),(155,8634062633025789968498),(158,127005875298350),(159,94019452526638),(160,97318121644078),(168,68613440102104832433602606),(170,100066229698593),(174,8523377664983972364403),(175,579410950266383153657041829919),(178,93469830922286),(179,127008022913159),(181,103915862712367),(182,10604380193),(184,69520134538887692943245359),(187,68613440138141325228826670),(192,4169401060404111015953),(193,102815948431406),(194,2535581007247682051848164851703840),(195,12215115891),(200,842273747042017394),(201,1368198),(202,1400966),(203,9530556462),(204,1859718),(205,7159938197743712403565036066562062),(206,827014676446789690431554240526),(209,14905419600110310195234),(210,1384582),(211,1417350),(212,1482886),(215,129207784661199),(218,1040428282355720238),(219,11812552750),(222,1058448727910498350),(223,101167351980078),(224,10847144912192706764806),(225,1044962122311065646),(230,6383339152709354840110),(233,7464753769368126177029977337618449),(237,71032878246906565814698030),(238,1053945127477755951),(240,102816686727334),(242,79724190687278),(243,102816619036718),(245,932343540566245422),(246,37783211994006760236449824),(247,127008023109774),(248,1040455773166034990),(249,1053962166686457949),(250,19647110820264355939172366),(251,833264898251276334),(252,124257364779122),(253,127005874454574),(257,1040428280677720110),(258,1040445877024596103),(261,8523368657782637125678),(262,309519165923766780676683456544),(263,1044962121572474926),(264,101167351906350),(265,842268248410013742),(266,810742502202130478),(268,1058449279075696686),(269,1058448728715903022),(270,8338910223695779127410),(271,1040445324785672238),(272,765690009562390577),(273,8080516178031087247406),(278,127006881947694),(279,8523364149785366093871),(282,1058448726903808046),(283,990912328974418034),(284,846779546632380530),(285,1058470170803470504),(287,792726452881645614),(289,8276094665860160089355107862577177),(290,97318390079534),(291,411078048925822023393198867443441444667426),(294,1040455770146414638),(300,129207784398894),(301,932341891030114350),(304,792727004046802990),(315,8006855318471955243054),(319,14564384972),(324,1040445319886348313),(327,1035946126091075698),(328,8486470635247989735440),(330,11289920815357093109778),(331,124808462590095),(334,102816619585650),(339,71032915316054894205812850),(340,896319142465953906),(343,500184299868538469886584078382),(344,842273745968218226),(345,7464513551878353782900970876141602),(346,7707625168855826912316079257256008),(347,968387729405567022),(349,118208171532412),(350,70125667499463421895819379),(358,14832836817),(359,113260301959183),(361,130870832168244530724995101),(362,14362239088),(388,1058448727105191982),(396,1630361895557537869),(400,8377382952218088548518203918508046),(410,7362824205291480153206371719323709),(418,34155954793723862473629710),(419,1058472920454709362),(420,1058472920454586482),(422,127008090284239),(431,121510599155912),(432,842273747646120104),(436,124806851977367),(437,64986662715332832934453383),(439,71334740857013389673750668),(440,8634058129426230091926),(443,1002817873374779577945752330262),(461,6899906535768945041562),(462,115461271756914),(463,1058466322848104590),(464,127008157278374),(466,127007083249801),(467,1017933926738837618),(469,1049459124130234482),(470,7600878292668978028559),(473,981902929555538035),(477,309519165923712737481155018784),(480,102816619503751),(483,69521167673662054769836182),(488,124258908258418),(491,102816619602055),(493,8782530966035846037480816169443342),(494,986406526230118514),(496,98967590625448),(497,15200626076826045120544),(500,114856586867443558987186241),(501,129207784546474),(508,1058470168789909645),(512,8043744285425212391538),(518,1761313),(519,8080516178031825715357),(522,7933054828629254611086),(525,12987070831176561827872),(530,510086307623468329112218894367),(536,8080642281020415271063),(538,14027440272),(539,12987016787981905813536),(544,1053929182612791326),(545,11806479192865420779552),(549,118211795902578),(550,120410819158130),(551,120410953375858),(554,1585384724095533135),(555,1058472918575366190),(558,127008023109836),(559,10604478497),(562,37721205541689645991482902957818904590),(570,1585386929964417136),(572,2398324453952106733582),(581,1062978720179241074),(583,134155586650226),(584,1040455773166624951),(603,12987485171139580911648),(605,12986944724889504055321),(624,129208120270962),(627,15705333875),(630,124808731189362),(631,264949393471234821048244518918),(636,16443416690),(640,986406529451376754),(644,15436898419),(645,1017928977057505394),(646,1017933926604423282),(647,15705358563),(648,842273746773524594),(655,1837523629186318408),(657,166029410197518),(664,279803768724178326555627741209),(667,34155991687204313848209440),(671,1288112508703596558),(673,14942272545964605792262),(674,17531121683048928624328710),(680,1058459725644046478),(681,1621353597059530792),(684,1099002568590942322),(688,932347937874485393),(694,124259109585010),(696,124259244089458),(697,986407080079966322),(699,15435980896),(706,968374537145081902),(709,1017933376915914866),(710,7708172341677700124820318760296474),(712,15906717868),(716,113261912186958),(720,15052993577442018426905),(721,1294369),(732,71032952232058840738758770),(733,986407080079450226),(739,846779546565165170),(740,842274297670320242),(749,1010265462141132823407404638240),(753,14020088509750865256508),(767,1360122824748253219),(770,3925101312742167678799194081404364583195639833),(771,8523368657783039901750),(772,15089887040847405711394),(776,8670816494190054449266),(778,8670987648019868516524),(783,120410952581209),(784,981884780364947479),(785,117269494144196338226946082),(786,871575984278145038657843224608),(788,124257096343666),(789,458071970269077539887304269856),(793,710642567847198789508945674266),(794,3318043),(795,842268247806033966),(797,14508844018487257410486286),(800,1072086299564922611997035716622),(806,1837531326975754294),(808,3186983),(810,128657223237738),(812,15436791923),(813,3350823),(816,126457662562382),(819,34155069282441135797829663),(822,3481903),(824,34155991687194967395319822),(827,3383607),(835,106390084321065885076414496),(843,3547457),(845,109412398870107956041179215),(852,981902925864427635),(854,10604298270),(856,15436136550),(860,990912328974811250),(862,3481935),(867,86441110935733452277014553),(870,1288108110657085466),(878,1097840),(883,846779546564870258),(887,15704572010),(889,13356496664934795034666),(890,1753203),(891,842273747041992818),(896,3416427),(897,32342381650910976496230442),(900,1753143),(901,6936818044912748806259),(910,579421832443497172223551340570),(919,34156139261156903793066016),(921,10551929453568162258970),(928,1032495794575179479080858001434),(930,37782289539703984942719001),(936,113259362132049),(942,842273197286178931),(967,986406525491798130),(1006,12214911030),(1010,1097792),(1014,13825523790),(1018,14630830170),(1024,23879015370781403396653070),(1025,927828391167139870),(1028,86871082672158),(1029,279807093454649707523289243680),(1038,1044962120432017454),(1040,34156139337730741036646417),(1043,34155991763780352463994912),(1052,981897974974750798),(1073,927828392173494287),(1136,10588994101595125514272),(1141,1585320401323098191),(1142,309520072249192106574746091552),(1145,111225787599529898595065903),(1149,102816619585687),(1151,14362239040),(1156,3383583),(1160,14362214489),(1162,93469629595694),(1167,3383599),(1168,12986944725439260139551),(1174,19647258394225192691089440),(1181,3547423),(1187,11806425149669892284448),(1189,111229809408576032768532528),(1191,12322785372643577421855),(1200,1466502),(1201,968374535870169230),(1205,113256207884352),(1210,34154552733070276633559054),(1211,14508844000472858901004302),(1213,19647258394216945615552526),(1217,3514721),(1220,113254932553775),(1223,119857371389982),(1224,3383643),(1226,100063074852921),(1229,707150362641645626),(1239,14362787904),(1240,117659959279646),(1241,3547439),(1242,14362787964),(1245,3416445),(1249,85770296361021),(1250,986391133402873998),(1251,12282151046),(1255,12214599767),(1257,19647258394225192422604814),(1259,3383631),(1264,13825605713),(1270,111232982023371780029546528),(1272,19647110820264355939139598),(1276,3481969),(1278,14631010397),(1279,3383659),(1280,1040445877024571527),(1281,4340675843357545881435299715080224),(1282,19647110820272602746191886),(1284,1053962173465280654),(1325,1058470169796755610),(1328,13577366650333239574576),(1331,118211594215559),(1343,3023201),(1348,6715263390866586460175),(1350,13577312604387119996975),(1351,120410617782426),(1360,11806479192865420607517),(1362,13356005721448725102666),(1366,309517351944682983435171766286),(1373,12765709902292852490266),(1375,29319845736440270149648410),(1396,827009236169709322316370542671),(1398,122105197422654854925770786),(1400,102816485294234),(1401,1035913683047817277),(1404,128105655492774),(1405,118761685926023),(1406,12214730839),(1407,927841585306673206),(1408,968389382498762887),(1409,123617277192009961460531234),(1410,12214525976),(1421,111225344855148633803726895),(1428,6715317473095985897526),(1441,2974049),(1443,7600878300365559554063),(1455,113809185431598),(1463,10551893420373096783894),(1469,1040455772226789511),(1484,134155989614649),(1493,2292152473388800892537029227970585),(1500,1040450275608019079),(1510,10551929453568162258958),(1518,10551947455322220896270),(1525,1585386372356243488),(1530,118761685827751),(1532,1040450275608289415),(1536,103915862761628),(1539,118208171532384),(1557,96718234826095207838384153),(1560,127008760782983),(1561,57128054056024804384047118),(1562,100615985487958),(1564,824246153319137366),(1565,127005942538399),(1567,15435751488),(1570,15436529728),(1571,126457663111246),(1572,15436529760),(1574,15436529776),(1577,15436791990),(1582,119861130215514),(1585,15436529788),(1586,126456052301854),(1587,12322934001327489499150),(1591,927828388952268815),(1595,986391134678106271),(1598,309519165923762285324668370958),(1606,127008760971335),(1609,119857237205085),(1611,111234162421339913628229664),(1613,12322906976431257542670),(1618,118209782210694),(1623,127008760971369),(1626,972895731106365598),(1633,819741997962567710),(1634,100066162270238),(1639,126454441336862),(1641,990912328639144093),(1646,279807093454708262015361998880),(1648,1058472916629209118),(1653,12987016787981637378080),(1659,309519165923789313519502458912),(1668,12684853382),(1674,124806650757288),(1679,990912328102273181),(1692,279803768724178326555694850080),(1695,117658348314654),(1696,1040418382992457758),(1699,118208171532312),(1708,128658296430698),(1709,819754099772031091),(1715,15436529688),(1716,126458468417626),(1717,15436529779),(1720,98967590600800),(1725,1035926881885814886),(1727,117661569540174),(1739,197919140020263),(1741,23878056036510077672480790),(1742,2398328957001978265617),(1744,9664077871),(1752,11806618804453869215776),(1754,23878388113937700028153887),(1760,98967590600816),(1761,981870487184056384),(1771,129204831371294),(1779,15435980864),(1780,927827291655610446),(1782,85769423954013),(1788,128656685768782),(1797,15435980912),(1816,100616790859927),(1823,12987070831177367224352),(1832,13614206068893428342816),(1833,100615985348694),(1849,13577312604388730609711),(1853,1925254),(1858,968387730009702535),(1865,1032512722968162813316231036954),(1866,118761685377159),(1869,15435563063),(1872,128658296979562),(1903,15348200029416728420384)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2539082 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0xa036c30b0005 0xc34001407b861e 0x22618880028103 0x45a046c00f0529) (w 0xa740014093801e 0x2760c18002812f 0x266a050c32d0005 0x142c00140a3801e)) (q (w 0x2b628880028153 0xa057c1710005 0x296c00140bf82ee 0x35e0fc8002818f) (w 0xa06cc00f0a89 0x84c00140dd837a 0x386669800281bf 0xa079c3610005))) (q (q (w 0xabc00140f98736 0x4162e380028203 0xa088c5c90005 0x18440014113873a) (w 0x46631b8002822f 0xa031c0630005 0x7740014115822a 0x47668f80028237)) (q (w 0xa08fc6f70005 0x86400141258e16 0x4a610d8002824f 0xa099c40f0005) (w 0x79c001413586d6 0x1460288002828b 0xa009c00f0025 0xf04001412d825a)))) (q (q (q (w 0x55e1118002828f 0xa0adc1e10005 0xac4001416191f6 0x5a6373800282c7) (w 0xa0b7c75d0005 0xaa4001402b8056 0x5ce12c800282e3 0xa0bacaf90005)) (q (w 0x8d40014177843a 0x5ee578800282f3 0x3d20becc770005 0x1584001400f801e) (w 0x26e04d800281eb 0xa0bfc3d70005 0x114001418388ae 0x5460a88002808b))) (q (q (w 0xa006c00d0005 0x2714001418f8322 0x67e0ed80028323 0xa0d9c3090005) (w 0xdc0014025804a 0x6ee11c8002806f 0x852001c4310005 0x37e06f816582ca)) (q (w 0x16ea0dec141047d 0xe9c2ac89610bba 0x314c6b5801f0a1e 0xbcc073815a838b) (w 0x274022819481cf 0x1b20e3c1c5008b 0x4cc00889611a12 0x161435841c981ce))))) (q (q (q (q (w 0x73e0e286590b9a 0x734171812b0eb5 0x1ea44b0821101f6 0x173433088730f9a) (w 0x5140e7816101e6 0x71c0e480e70266 0x982079c577038a 0x69c11e80fb0056)) (q (w 0x3cc08286290662 0x143c07381c70266 0x7e2d181c5003e 0x37a019c0331411) (w 0x5ec0448961010a 0x3ee15b819481e7 0x25840f580850065 0xadc0cf403380da))) (q (q (w 0x36611280d88257 0x4aa0bcc1790331 0x318c6b486330d9a 0x5e407e8dd718a6) (w 0x7c02680f302e6 0xfc13b8afa8257 0xf842b880fb034a 0x3ee629809d01ae)) (q (w 0x125c1b8836f01dd 0x177401f859102ca 0x15b409d81390142 0x48c24783d10b16) (w 0x35c079803300ce 0x4ac28780fb0067 0x6ca033c01f1ad6 0x52c0a780fd00c2)))) (q (q (q (w 0x524232812881e7 0x37207dc0cb01fa 0x18421d819f14ce 0x3cc07d814d0972) (w 0x1bac36f893b1322 0x35a421184d309fa 0x31346298c4718c6 0x7c0338d6b02e6)) (q (w 0x1c408480d881bb 0x21c64d8abb0ace 0x24ec4eb899113fe 0x13f467b86eb0dbe) (w 0x108c2be83b909a6 0x311c7508c631ad2 0x19c63280dd189a 0x19e62485a3003e))) (q (q (w 0x1060088b5f0081 0x462038c0110155 0x9e402f408796be 0x1c46bd80870eb6) (w 0x356445e88ef10e6 0x14240b980e70b9a 0x1040b64071828a 0xbc40ad4041881a)) (q (w 0x39c04e813f07c2 0x5cc0208070810f 0x15dc00f80670a12 0x26442d584b48083) (w 0x10dc19a86df0d36 0x21cc1dc84d319ee 0x19846ac88bd11de 0x10400f81450b9a)))))) (q (q (q (q (q (w 0x15dc033850902e6 0x18411040218042 0x21b40a6833d0083 0x1a5c49d87410f8a) (w 0x27f421b86eb0dc2 0x9403c80fd0626 0x1340948105031e 0x1c60a28097025a)) (q (w 0xc4c4fe8e931dbd 0x47c082818f01fa 0x143c054843b008a 0x4b41fe801f00e2) (w 0x1c60338021028a 0x18fc19e804117b9 0x3f418987410d1e 0x4140c7802500f2))) (q (q (w 0x51404b804d0252 0x35c42c281a68083 0x10428780d702ee 0x1c43e388b710de) (w 0x8404b80e7003e 0x314a00fc5a300ce 0xf82010c01f0136 0x10609980290142)) (q (w 0x19e0438e310321 0x55c033896102f9 0x1c604d865880cf 0x1004050c23d036d) (w 0x1141788071020a 0x19c073809b037e 0x37a00fc01f0042 0x1ccc1d6402182f6)))) (q (q (q (w 0x22c0284045829a 0x1bd2028c1b50282 0x33dc41e406783e2 0x211c422884b106e) (w 0x139c033801e80e3 0x5bc026c195009a 0x2a6074815c80cf 0x1f3c3e2805f0e85)) (q (w 0x1f443ea88090f8e 0x2ab403081188157 0x20ec3ca883702be 0x33146ad88451096) (w 0x69c19840d98ba2 0x1bd206ec04f024a 0x13400f80dd0152 0x372054c1a900ce))) (q (q (w 0x28468a40dd8352 0x7c0b9812500a2 0x2002028c04d0152 0x1bbc16783b9191a) (w 0x28c3f681930d5a 0x364050c0fd003e 0x7c02884e7049a 0x13403380dd0152)) (q (w 0x8f409240518352 0xb411682850172 0x41c48a810f03ca 0x19c03f805080cf) (w 0x3172026c01f009a 0x20f2009c9b50026 0x2784028c5d7084a 0x6f41c180171362))))) (q (q (q (q (w 0xf8411681950702 0x222033c01f013a 0x345204ec06712c2 0x30c4087822d047a) (w 0x8404e8107005a 0x8600f806700f6 0xcc402781990065 0x7c10f896100da)) (q (w 0x1340c1821f034e 0xce0338021003e 0x1b203dc1990141 0x65a04ec33112c2) (w 0x2740db82450116 0x8400f818300f6 0x1ee026803300ce 0x278405584250e39))) (q (q (w 0x27e434689ec8117 0x26c204ec6431212 0x22c027809d008a 0x152c2f38e95002e) (w 0xb40f2810b13c2 0x41c0db891504d2 0x3f4033803300f6 0x7c02681830042)) (q (w 0x4c00b40218186 0x840cc80d68027 0x27c05c4033809a 0x96c500803f006a) (w 0xd60838381010a 0x224c45187450eed 0xfe4fe80f7104e 0x35043e287030f81)))) (q (q (q (w 0x152c4fe8071007e 0x60c01b820f026e 0xfe03c81150626 0x211c41e8aff0775) (w 0x175c32a89b5135e 0xc4c0c1803f002e 0x14400b403f822a 0x202408585e71d2a)) (q (w 0x2fc10189e1005a 0xcc01a803f04d2 0x6b40bd815103fe 0x10ec06b8503003e) (w 0xce02680210226 0x27fc0a5800b0de5 0x167c38d870f1276 0x1641fd80cb0832))) (q (q (w 0x15542f380ef1772 0x83c22580190a96 0x80c13483d3006e 0x2e4105400b803e) (w 0x4c107800b0bce 0xa4027806d03fe 0x140c0d88591004e 0x6a401a80fd01ae)) (q (w 0x8408981830066 0x1cba005c04d003e 0x211c41e8aff0202 0x26d44d785d7064e) (w 0xe841d74029802e 0x3bc2aa837b074a 0x80c21a805b07f6 0x130c25f802904d2))))))) (q (q (q (q (q (q (w 0x1e4091844f089a 0x6a408380350016 0x6c42c881130066 0x7c02681830042) (w 0x3e4600400b8b46 0x70a010c129024e 0x43c01084e702ea 0x7dc043811f01ce)) (q (w 0x7c09e815b05e2 0x1aa469f40218016 0x168c03081f50d5a 0x39c0fd818f0266) (w 0x21c087826905c6 0xbc40fb802101fa 0x7c005813d02b6 0xb40ba881c8053))) (q (q (w 0xa422f81f50d5a 0xb8c0fd802101fa 0x21c087826900c2 0x4f40ad82f103ee) (w 0x1bd2005c01f0016 0x5a010c00b0136 0xa6005809b01da 0x4b41fe806b0149)) (q (w 0x26c014813d0042 0x1f8a005c01f0016 0xc8200fc18d0bfe 0x14dc346854b123e) (w 0x1dca010c271128e 0x952014c96b025e 0x4743ca403389de 0x10dc27183b1099a)))) (q (q (q (w 0xd637586c118ce 0x32c2e78607002d 0x10c01a893b16de 0xd6423800b106e) (w 0xfe13883270e5d 0x1a1a01ac0351079 0x5c41e8aff0262 0x211c01a883b0b9e)) (q (w 0x2d1c41b884b0086 0x17443dc8d6b0016 0x35ac2e8804300aa 0x10e0b38e7a806b) (w 0x11617981cb02b5 0x10e37a80430069 0x9fc1e684c315f5 0x8ec01e80c707d6))) (q (q (w 0x39ec0a3817f001a 0x196401a80430a12 0x2fe43f240438086 0x21bc2be80470936) (w 0x149c43d87e310ea 0x12dc15e404788f6 0x19bc065854b1306 0x6e412989770ce2)) (q (w 0x108c01082e302b6 0x25d2010c27100e6 0x13613889d301b6 0x1bf41718b0303d9) (w 0x365c0f1815b0b82 0x107402681b9000e 0x1c6c5468e730842 0x2f446688d30c82))))) (q (q (q (q (w 0x9c401087f7118e 0x1cc29382c3008e 0x136c2f940218dea 0x13421480070b82) (w 0x1cec4a58a8d192e 0x1e32086eb0e36 0x252c2a580090fd9 0x264c488950e36)) (q (w 0xb8c0ad81d50fd9 0x21a40048697128e 0xd40108d7f0016 0x1a004c0430016) (w 0x235447788cb0afa 0x1cc6ac85cd0ffe 0x379c33082710586 0x10c00580350012))) (q (q (w 0x176c2d08786800f 0x172004c8cf11ba 0x38402080570892 0x37042fb84cd1bda) (w 0x2430482a50b86 0x1a34484814d01fa 0x11440388dd0676 0x21dc136826b1b42)) (q (w 0x1bac20d873b0016 0x22010c8f9119e 0x2302004c8cf0836 0x182401085c30bc6) (w 0x1bac39d80091606 0x233c47c880711ba 0x2c43b826d04d6 0x40e082548043)))) (q (q (q (w 0x12bc099809303fe 0x742a140018586 0x275c00088c1033a 0x2431a86510dbe) (w 0x2c0c0598aed0c46 0x36c40a7814d0646 0x26cc49d8aa10676 0x201c46e80210d2e)) (q (w 0x149c46788f9113e 0x2c43b826d008a 0x56c0ea86dc8003 0x1e1a000c00105c6) (w 0xcf419f8b0305da 0x1bac004801b0d1a 0x237400580010c82 0x21dc47c889f100e))) (q (q (w 0x1c43182d51c16 0x6021800b006a 0x1e49d853f0189 0x4cc4a381ff048d) (w 0xc943c686971366 0xfc38d898f0646 0x15f44798cdd1016 0x1f1c40180450faa)) (q (w 0x1f043e487b30586 0x1ef413880430f9e 0x2c00087d1006a 0x60008ccf0a4e) (w 0x18ec18981ff00d9 0x26065816112f6 0x9ac13686050129 0x7634686df000a)))))) (q (q (q (q (q (w 0x2640e0820904a9 0xca010c0cf0cb6 0x9b431186510382 0xcc17584428067) (w 0x8400286eb0d2e 0x2dbc05980cf04da 0x1cc00e8909029a 0x2010c01d123e)) (q (w 0x2372019c0350122 0xfe28c851b1ce6 0x15f40dc8caf1ce5 0x22d445787ef009a) (w 0x9c4003871b0922 0x29c2e685cf0016 0x1e00886dd09ce 0x1c03081ef002d))) (q (q (w 0xd400080330b9e 0x40118034800f 0x139c2484007800e 0x34fc00080350066) (w 0x1fc0038ccf000e 0x1e1c183b28003 0x394a011c1870001 0x5d42a340338b9e)) (q (w 0xcc0ea8c39005a 0xb62e780230002 0x1b043758beb15d1 0x108c0728963005e) (w 0x196470588731196 0x2c2e6802d0cc2 0x2242016c0230002 0x1c47f88a71406)))) (q (q (q (w 0x271c0058c3b05c6 0x1e2e78001186a 0x21cc465862b0269 0x1c33086591c16) (w 0x173c2e68c35138e 0xb4029806913fa 0x1e000800b0046 0x3292011cd6b00ee)) (q (w 0x1c00086f50022 0xd1a000c07f0046 0x58a003c34901d2 0x2dbc0a680cb01fa) (w 0x1cc000812d0016 0x46000812d0016 0x8e437802910d1 0x9c44f885d7168d))) (q (q (w 0x72014c0d5002e 0x211c5e689f11212 0x1e1c46e880711f2 0xa443188cf113e) (w 0x122a014c0d5002e 0x89415689f90566 0x25ec321818b03fe 0x1cc5b78d9b0c76)) (q (w 0x2c13885270002 0x1ddc1748836805b 0xbc0168994805f 0x338400580230052) (w 0x400380d5002e 0x6c00240078b46 0x311c6318c491ace 0x1a544c1868d04e2))))) (q (q (q (q (w 0x7c01f8c65128e 0x1a34349891f13f2 0x2c0038c45128e 0x1600080370b46) (w 0x31244218aff0689 0xdc13880731b6a 0x330c017800b0002 0x168c0038005188a)) (q (w 0xc2002c00718a6 0x1a1c43640078002 0x174c43580370c4a 0x21cc00889090dbe) (w 0x9409687bd10de 0x168c00280070002 0x9540ff818e8037 0x6b40d581b90662))) (q (q (w 0x405781110376 0x340b4401f8016 0xb8c19d8313022e 0x2424336868d003e) (w 0x4b403980110c86 0x36003800b0002 0x4b425081030fa1 0x263a00fc00b0002)) (q (w 0xdc69c81030c3e 0x4b4005801f0f86 0x7e3e387670002 0x9c40c781ff1259) (w 0x6e418987d10662 0x4440dd81ad0356 0x3400f82e3015e 0x2c00085a30036)))) (q (q (q (w 0x21b2002c005000e 0x326c1b1849b0ae6 0x4005894f09fe 0x21bc4d7800d92d6) (w 0x1af4637800510ea 0x1b1c48486df0c86 0x1dcc43488330f7a 0x20ea00dc5a30016)) (q (w 0x20f40588aff18fa 0x9c433388451096 0x2c0398001006e 0x20e415a8048803f) (w 0x325c07e8429026e 0x27e44c1814b14c2 0x1a4c34a89091376 0x37e4615868d0d1e))) (q (q (w 0x400580371312 0x225444b801b0b46 0x344002889d1146 0x1400f88370eee) (w 0x181200fc01b0b46 0x18ec36f82ed0402 0x53c010890913e2 0x2d1c41b876f107a)) (q (w 0x19542eb87db107e 0x7c00b80d5136a 0x168c00580050a4e 0x7c62940218036) (w 0x394458d401f8042 0x40058441006e 0x168c00287d50043 0x1ee417487c70f82)))))))) (q (q (q (q (q (q (q (w 0x26c400f87670036 0x6e4088401b803e 0x9c44a3825305c6 0x21d200fc0010016) (w 0x1cc002886f001a 0x1af4000812d0016 0x4448486df0c86 0xda006c01b0b46)) (q (w 0x2c039800d003e 0x190c3368001025a 0x168c00889090d1a 0x8c435400d8036) (w 0x58a011c00d0016 0x746f68009009e 0x233c46e84550092 0x1b7c01287871222))) (q (q (w 0x8c00f800d0a46 0x190c33689090d1a 0x409680730022 0x26005801b0b46) (w 0x202c17183130375 0x2c22080370042 0x943e38001025a 0x29fc675400d8002)) (q (w 0x128422087d11636 0x1ef43e3800d0f86 0x168c01280090ece 0x6c09680050016) (w 0xd2473d40058002 0x3674d80098002 0x2982008c053026d 0x27e463385670496)))) (q (q (q (w 0x1b7c37289d713fe 0x4443683b90d0e 0xdc4b5887b0afa 0x103400588690002) (w 0x20cc002800d10ea 0x1a40aa400d90de 0x344d7401b81fe 0x126c55f886c801b)) (q (w 0x3f4029843b1b86 0x5c4533806317ea 0x1f9405681630056 0x34002840d01ca) (w 0x58a00ec86f0002 0x25c029817d1c62 0x1c61f401f8002 0x2d0c4754007801a))) (q (q (w 0x21b428184d30d36 0x21d4012801f02ee 0x140008877000e 0x21ac250800d10d2) (w 0x1e3b9886f003a 0xf7407181950005 0x134c298400380a6 0x1fd46a382bb0fba)) (q (w 0x30ca006c0e3180e 0x564040808900c2 0xfe40a1401d8016 0x1d401e816b0312) (w 0x9c0648e7b018e 0x54c1e3801d09da 0xdc138828f081a 0xc00c800b000e))))) (q (q (q (q (w 0x6600080050012 0x14c437582d30f29 0x31246b38c63086e 0x3400c806913fa) (w 0xdc20680070016 0x400280030012 0xf82001c009188e 0xf40ca80ef16f6)) (q (w 0x31c06b850d0792 0x314c00084e1016a 0x26002800300a6 0xf841aa85570b71) (w 0x138406b803d0c2a 0x2462984e1054e 0x34e2001c0010006 0x13341af84f91732))) (q (q (w 0x8dc1d58a8f01de 0x14c22785010076 0x2620680010016 0x260c04781d301d5) (w 0x324c48f89d713f2 0x1a34349869503e6 0x108c20689471a72 0x15f4581880a801b)) (q (w 0x20fc422884b0c9a 0x2c17482ed0fb6 0x401b840d08f6 0x1e140c2877a8033) (w 0x2400680190f16 0x401b840d0016 0x14c11b40098a4e 0x270c10684cd13fa)))) (q (q (q (w 0x27e40e98757011e 0x1a34349891f13ae 0x20f446688d31856 0x103400580090efa) (w 0x1c0018001006e 0x37a41f44009800a 0x27e45308751011e 0x30ac34786931376)) (q (w 0x1ddc41b88a3113a 0xc0028009112a 0x401b8271081a 0x359a004c00b000e) (w 0x3124623800d05d2 0xdc00480390022 0xc0058007000a 0x298442540098002))) (q (q (w 0x1b9417489f9108a 0x9c425084bb0206 0x273c2cc8b050846 0x2400b801b15fa) (w 0xc0058007000a 0x261488af28007 0x36001801f0009 0x1e8c45b89c30e81)) (q (w 0x27f43478d390023 0x3f403482e3067e 0xdc0b182db04e2 0x4b404b800b01ca) (w 0x4200bc001004a 0x1a544c18475086e 0xb8c4fe8db10d1e 0x58c16d80fd00d2)))))) (q (q (q (q (q (w 0x9409680970016 0xc00680170002 0x5dc1b48005000e 0xc0038005002e) (w 0x1400a800d0002 0x4b462240038006 0x4001800587fa 0x344470814e800f)) (q (w 0x20cc437886d10f6 0x38fa006c7bd0ee6 0x1da43bd80118336 0x12c23c877d0efe) (w 0x422e80d30016 0xd3424d81ef00c2 0x20f4008884a802b 0x543ed883f1076))) (q (q (w 0x34c1fe812d0016 0x7bc030800108ba 0x1f1a008c34d0936 0x1d9c3dc898f1756) (w 0x126c00682710022 0xd3401b80d300c2 0x4b4005845d03de 0x36000800307fa)) (q (w 0x2482008c4e1035d 0x1f7200ac8f314fe 0x1d2400a8419040a 0x9c4144857d1042) (w 0x211c41e88451096 0xff409687090ede 0x26c400580010022 0xff4096800d135e)))) (q (q (q (w 0x3400980010006 0x400183fd025a 0x314c2278b00801b 0xff409683cb1cf6) (w 0x4600680030002 0xf1420882cd0d71 0x258413f837f0f1e 0x4b422783a7196a)) (q (w 0x143c629800107fa 0xc1fe812d0022 0x1a008c00d0002 0x112c65a4007801a) (w 0x4e2a8827f082a 0x11e46ce80610eb6 0x359c00585d505d2 0x5600083fd025a))) (q (q (w 0x27c43a480610025 0xff4096800b1b3a 0xf8c12140178002 0xf6c4848b030dd6) (w 0x66138814f12f6 0x2c03080131511 0x4e00083fd025a 0xbb400980191079)) (q (w 0x543ed883f002e 0x4b46318d671ad2 0x2c138800107fa 0x198c0078250802b) (w 0x4342a1891f1ce6 0x25d40fa868d0a5e 0x20f2007c271067e 0x1c6c00780f11c7e))))) (q (q (q (q (w 0x210c00983db0dd6 0x33c06887db107e 0x543108c631ace 0x156c00883fd025a) (w 0x401b82710006 0x375c005800d000e 0x400183fd025a 0xb440d0808c801f)) (q (w 0x1bec1ca8d970aa6 0x298473981090cea 0x19dc4fc814b06ee 0x1ffc34686931212) (w 0x3442ea82e91856 0x15f400582710002 0xc8c258820c8027 0x14a42a781a3154a))) (q (q (w 0xddc05d8e730402 0x247c4ff89f90296 0x15f434686931212 0x1bc2a680b6802b) (w 0x68c26980190182 0xbb41758325107a 0x400a833f067a 0x1f6c2be800b04e2)) (q (w 0x136c2c64015907e 0x1940a48323085e 0x281427786c30a3e 0x14bc2a780990632) (w 0x39cc104854d0a52 0x26ec4fc80bb14c2 0x1a4c48f899113fe 0x9c419f868d0d1e)))) (q (q (q (w 0x5e06680cf0afa 0x1c3c2b285291ce5 0x2ec334891f0e02 0x5c17682eb09de) (w 0x210c00a80cf019a 0x15f400987db107e 0x3a846318d671ad2 0x400183fd025a)) (q (w 0xdc0078c650016 0xff4096800718a6 0x4400680010006 0x8bc38440078b46) (w 0x4b400380390016 0x36000800307fa 0x14c0d78297073d 0x23b42df8120801f))) (q (q (w 0xba413881810012 0x3124626808309a6 0x314c6318d670baa 0xe474d800f1ad2) (w 0xc1fe812d0016 0x3e000800d000e 0xc00680010009 0x46c7428c52800b)) (q (w 0x2c1fe812d00a6 0x1c006800f0002 0x2410640118006 0x314c624805f09a6) (w 0x35a40078ea118c6 0x4b462682710022 0x4001800707fa 0x17540058005001a))))))) (q (q (w 0x3d4594820c8013 0x318c624807d09a6 0x446b4800f1d42 0xff40968c4d04e2) (w 0x340008003000e 0x30c004800b000a 0x400183fd025a 0x0)) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H4_R1_H3_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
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
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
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
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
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
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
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
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35] (by decide))
  have Z1715 := (m.upC 33 0 [32, 37] (by decide))
  have Z1716 := (m.upC 33 0 [32, 41] (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1753 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2178 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2184 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2186 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2190 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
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
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2602 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2603 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2614 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2915 := (m.upC 56 0 [57, 58, 40] (by decide))
  have Z2916 := (m.upC 56 0 [57, 58, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [58, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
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
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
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
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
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
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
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
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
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
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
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
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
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
  intro h59 h69 h73 h76 h95 h97 h124 h128
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u123 := (R u59 Z3018 59)
  have u60 := (R u124 Z3071 124)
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
  have u126 := (R u128 (R u127 (R u124 Z3291 124) 127) 128)
  have u120 := (R u128 (R u127 (R u124 Z3295 124) 127) 128)
  have u112 := (R u128 (R u127 (R u124 Z3296 124) 127) 128)
  have u96 := (R u128 (R u127 (R u124 Z3297 124) 127) 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2539082 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z4006,(R u1 Z8 1),(R u1 Z8 1)⟩,Z1027,Z1971,Z3321⟩,⟨⟨Z343,Z4083,Z343,Z343⟩,(R (R Z1232 u96 96) u120 120),(R u59 Z2180 59),Z3594⟩,⟨Z621,(R (R Z1473 u31 31) u61 61),(R Z2461 u64 64),Z3803⟩,⟨Z797,Z1791,Z2757,(R Z3933 u76 76)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4025 u112 112),(R u65 Z115 65),(R u65 Z115 65)⟩,Z1076,Z2017,Z3405⟩,⟨⟨Z399,Z4111,Z399,Z399⟩,(R Z1285 u73 73),Z2230,Z3639⟩,⟨(R (R Z665 u69 69) u73 73),Z1510,(R u98 (R u82 Z2583 82) 98),Z3849⟩,⟨(R u18 Z891 18),(R u98 Z1827 98),Z2912,Z3951⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4043,(R u1 Z195 1),(R u1 Z195 1)⟩,(R u82 Z1119 82),Z2070,Z3463⟩,⟨⟨Z462,(R Z4129 u120 120),Z462,Z462⟩,Z1337,Z2311,Z3688⟩,⟨Z721,(R u34 (R u1 Z1663 1) 34),(R (R Z2641 u119 119) u123 123),Z3896⟩,⟨Z941,Z1875,Z2971,Z3969⟩⟩,⟨⟨⟨Z300,(R Z4061 u120 120),Z300,Z300⟩,(R Z1178 u119 119),(R u34 Z2128 34),Z3521⟩,⟨⟨Z555,Z4147,Z555,Z555⟩,(R (R Z1393 u95 95) u123 123),Z2344,Z3759⟩,⟨Z780,(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2719,Z3915⟩,⟨(R u18 Z972 18),(R u34 Z1918 34),(R u124 Z3111 124),Z3986⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4010 u120 120),(R u1 Z12 1),(R u1 Z12 1)⟩,Z1039,(R (R Z1984 u47 47) u55 55),Z3328⟩,⟨⟨(R Z347 u69 69),Z4093,(R Z347 u69 69),(R Z347 u69 69)⟩,Z1236,(R Z2192 u47 47),Z3604⟩,⟨Z631,Z1490,Z2512,Z3813⟩,⟨(R (R (R Z829 u76 76) u96 96) u112 112),(R Z1796 u97 97),Z2768,(R Z3937 u76 76)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4029,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u18 Z1087 18),Z2025,Z3424⟩,⟨⟨Z403,Z4116,Z403,Z403⟩,(R u18 Z1293 18),(R u124 Z2252 124),Z3649⟩,⟨Z671,Z1525,(R u59 Z2596 59),Z3857⟩,⟨(R u82 Z903 82),(R u98 Z1837 98),Z2922,Z3955⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4047,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1129,Z2091,Z3488⟩,⟨⟨(R (R (R Z509 u66 66) u73 73) u76 76),(R Z4134 u112 112),(R (R (R Z509 u66 66) u73 73) u76 76),(R (R (R Z509 u66 66) u73 73) u76 76)⟩,(R u59 Z1351 59),(R (R Z2326 u111 111) u125 125),Z3706⟩,⟨Z735,(R u34 Z1714 34),(R (R Z2646 u119 119) u123 123),Z3901⟩,⟨Z951,Z1886,(R u124 Z2995 124),Z3973⟩⟩,⟨⟨⟨Z310,(R Z4067 u96 96),Z310,Z310⟩,Z1182,(R u34 Z2137 34),Z3538⟩,⟨⟨(R (R Z559 u73 73) u76 76),Z4153,(R (R Z559 u73 73) u76 76),(R (R Z559 u73 73) u76 76)⟩,Z1400,Z2364,Z3763⟩,⟨Z784,Z1764,(R (R Z2726 u55 55) u61 61),(R Z3920 u76 76)⟩,⟨(R u18 Z983 18),(R u98 Z1936 98),(R u128 (R u124 Z3115 124) 128),Z3991⟩⟩⟩,⟨⟨⟨⟨Z88,(R Z4016 u126 126),Z88,Z88⟩,Z1048,(R Z2006 u111 111),Z3341⟩,⟨⟨Z361,Z4103,Z361,Z361⟩,Z1254,Z2211,Z3616⟩,⟨Z637,(R (R Z1499 u95 95) u125 125),(R Z2538 u97 97),Z3827⟩,⟨(R u18 (R u1 Z840 1) 18),(R u34 Z1803 34),(R (R Z2801 u120 120) u126 126),Z3942⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4034,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u18 Z1094 18),Z2041,Z3445⟩,⟨⟨(R u1 Z411 1),(R Z4120 u120 120),(R u1 Z411 1),(R u1 Z411 1)⟩,(R u18 Z1303 18),Z2285,Z3663⟩,⟨Z694,(R (R Z1552 u96 96) u126 126),(R u59 Z2608 59),Z3873⟩,⟨(R u82 Z910 82),Z1852,Z2946,(R Z3960 u126 126)⟩⟩,⟨⟨⟨Z247,Z4053,Z247,Z247⟩,(R (R Z1153 u31 31) u55 55),(R (R Z2112 u73 73) u97 97),Z3495⟩,⟨⟨Z518,(R Z4138 u112 112),Z518,Z518⟩,(R Z1362 u31 31),Z2331,Z3733⟩,⟨Z751,(R u34 Z1720 34),Z2666,Z3906⟩,⟨Z961,(R (R Z1903 u69 69) u97 97),(R u63 (R u59 Z3031 59) 63),(R Z3977 u120 120)⟩⟩,⟨⟨⟨Z318,(R Z4072 u96 96),Z318,Z318⟩,Z1191,(R u98 Z2152 98),Z3543⟩,⟨⟨Z575,(R Z4158 u120 120),Z575,Z575⟩,(R u124 Z1424 124),(R (R Z2381 u112 112) u126 126),Z3773⟩,⟨Z789,Z1777,(R (R Z2747 u119 119) u125 125),(R Z3924 u76 76)⟩,⟨(R u82 Z998 82),(R u98 Z1943 98),Z3197,Z3996⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4020,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1064,Z2011,Z3373⟩,⟨⟨Z395,Z4107,Z395,Z395⟩,Z1265,(R (R Z2222 u111 111) u123 123),Z3620⟩,⟨Z647,Z1503,(R u34 (R u18 Z2557 18) 34),Z3831⟩,⟨(R u82 (R u65 Z866 65) 82),(R u34 Z1814 34),(R (R Z2880 u55 55) u64 64),(R Z3946 u96 96)⟩⟩,⟨⟨⟨Z159,Z4039,Z159,Z159⟩,(R u82 Z1108 82),(R (R Z2063 u112 112) u120 120),Z3452⟩,⟨⟨(R u1 Z423 1),Z4125,(R u1 Z423 1),(R u1 Z423 1)⟩,(R u82 Z1319 82),(R (R Z2299 u47 47) u61 61),Z3680⟩,⟨Z705,(R (R Z1628 u31 31) u64 64),Z2623,Z3878⟩,⟨Z917,Z1866,(R (R Z2960 u123 123) u125 125),Z3964⟩⟩,⟨⟨⟨Z288,Z4057,Z288,Z288⟩,Z1161,Z2117,Z3505⟩,⟨⟨Z529,Z4143,Z529,Z529⟩,(R (R Z1389 u95 95) u123 123),Z2339,Z3741⟩,⟨(R (R Z776 u95 95) u111 111),(R u98 Z1737 98),(R Z2696 u120 120),Z3911⟩,⟨Z966,(R u34 Z1910 34),(R (R u59 Z3042 59) u60 60),Z3982⟩⟩,⟨⟨⟨Z333,(R Z4076 u96 96),Z333,Z333⟩,Z1202,(R u98 Z2161 98),Z3579⟩,⟨⟨Z590,(R (R Z4164 u120 120) u126 126),Z590,Z590⟩,Z1455,(R (R Z2456 u47 47) u64 64),Z3794⟩,⟨Z793,Z1781,(R (R Z2752 u119 119) u125 125),(R Z3929 u76 76)⟩,⟨(R u82 Z1008 82),(R u98 Z1950 98),(R (R Z3201 u61 61) u64 64),(R Z4000 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4007,(R u1 Z9 1),(R u1 Z9 1)⟩,Z1032,(R (R Z1979 u47 47) u55 55),Z3323⟩,⟨⟨Z344,(R Z4085 u112 112),Z344,Z344⟩,(R (R Z1233 u96 96) u120 120),(R u59 Z2184 59),Z3595⟩,⟨Z622,Z1478,Z2488,Z3806⟩,⟨Z805,Z1792,Z2761,(R Z3934 u76 76)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4026,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u18 Z1077 18),Z2019,Z3412⟩,⟨⟨Z400,(R Z4113 u126 126),Z400,Z400⟩,(R Z1286 u73 73),Z2236,Z3641⟩,⟨(R (R Z666 u69 69) u73 73),Z1513,(R u98 (R u82 Z2586 82) 98),Z3850⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1828 98),(R u59 Z2914 59),(R Z3952 u112 112)⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4044,(R u1 Z201 1),(R u1 Z201 1)⟩,(R u82 Z1120 82),Z2077,Z3464⟩,⟨⟨Z463,Z4130,Z463,Z463⟩,Z1341,Z2320,Z3696⟩,⟨Z722,(R u34 (R u1 Z1666 1) 34),(R (R Z2642 u119 119) u123 123),Z3897⟩,⟨Z948,Z1877,Z2972,Z3970⟩⟩,⟨⟨⟨Z307,Z4062,Z307,Z307⟩,(R (R Z1179 u95 95) u119 119),(R u34 Z2131 34),Z3524⟩,⟨⟨Z556,Z4148,Z556,Z556⟩,Z1394,Z2345,Z3760⟩,⟨Z781,Z1746,(R (R Z2721 u55 55) u61 61),(R Z3917 u126 126)⟩,⟨(R u18 Z974 18),(R u34 Z1922 34),(R u124 Z3112 124),(R Z3987 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4011,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1043,Z1991,Z3335⟩,⟨⟨(R Z348 u69 69),(R Z4095 u120 120),(R Z348 u69 69),(R Z348 u69 69)⟩,Z1242,Z2198,Z3613⟩,⟨Z632,(R (R Z1495 u95 95) u125 125),Z2513,Z3817⟩,⟨(R u18 (R u1 Z833 1) 18),Z1799,Z2776,(R (R Z3939 u76 76) u126 126)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4030 u120 120),(R u65 Z126 65),(R u65 Z126 65)⟩,(R u18 Z1088 18),Z2028,Z3432⟩,⟨⟨Z404,Z4117,Z404,Z404⟩,(R u18 Z1297 18),(R u124 Z2257 124),Z3651⟩,⟨Z680,Z1532,Z2598,Z3861⟩,⟨(R u82 Z906 82),(R u98 Z1839 98),(R u59 Z2926 59),Z3956⟩⟩,⟨⟨⟨(R u1 Z211 1),(R Z4049 u126 126),(R u1 Z211 1),(R u1 Z211 1)⟩,Z1132,Z2093,Z3489⟩,⟨⟨Z512,(R Z4135 u112 112),Z512,Z512⟩,(R u59 Z1356 59),(R (R Z2328 u111 111) u125 125),Z3716⟩,⟨(R (R Z747 u31 31) u47 47),(R u34 Z1715 34),Z2647,Z3902⟩,⟨Z952,Z1892,(R Z3016 u126 126),Z3974⟩⟩,⟨⟨⟨Z314,(R Z4068 u96 96),Z314,Z314⟩,Z1184,(R u98 Z2145 98),Z3539⟩,⟨⟨(R (R Z560 u73 73) u76 76),(R Z4154 u120 120),(R (R Z560 u73 73) u76 76),(R (R Z560 u73 73) u76 76)⟩,Z1406,(R (R Z2376 u112 112) u126 126),Z3764⟩,⟨Z785,Z1768,Z2732,(R Z3921 u76 76)⟩,⟨(R u18 Z985 18),(R u98 Z1937 98),(R u128 (R u124 Z3116 124) 128),Z3993⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z4017,(R u1 Z89 1),(R u1 Z89 1)⟩,Z1051,(R (R Z2008 u111 111) u119 119),Z3343⟩,⟨⟨Z377,Z4104,Z377,Z377⟩,Z1259,(R (R Z2217 u111 111) u123 123),Z3617⟩,⟨Z638,Z1500,(R Z2539 u97 97),Z3828⟩,⟨(R u82 (R u65 Z859 65) 82),(R u34 Z1810 34),(R (R Z2805 u120 120) u126 126),Z3943⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4035 u96 96),(R u65 Z130 65),(R u65 Z130 65)⟩,(R u18 Z1095 18),Z2044,Z3446⟩,⟨⟨(R u1 Z417 1),Z4121,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u18 Z1305 18),Z2294,Z3665⟩,⟨Z695,Z1617,(R u59 Z2609 59),Z3874⟩,⟨(R u82 Z912 82),Z1854,Z2947,Z3961⟩⟩,⟨⟨⟨Z261,Z4054,Z261,Z261⟩,(R (R Z1154 u31 31) u55 55),(R (R Z2114 u73 73) u97 97),Z3496⟩,⟨⟨Z519,(R (R Z4140 u112 112) u126 126),Z519,Z519⟩,Z1369,Z2332,Z3735⟩,⟨(R (R Z773 u95 95) u111 111),(R u34 (R Z1729 u2 2) 34),(R Z2671 u60 60),Z3907⟩,⟨Z962,(R (R Z1904 u69 69) u97 97),(R u63 (R u59 Z3035 59) 63),Z3978⟩⟩,⟨⟨⟨Z320,(R Z4073 u96 96),Z320,Z320⟩,Z1192,(R u98 Z2154 98),Z3553⟩,⟨⟨Z586,Z4159,Z586,Z586⟩,(R u124 Z1429 124),Z2446,Z3774⟩,⟨Z790,Z1778,(R (R Z2748 u119 119) u125 125),(R (R Z3925 u76 76) u96 96)⟩,⟨(R u82 Z999 82),(R u98 Z1944 98),(R (R Z3198 u61 61) u64 64),Z3997⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4022,(R u1 Z102 1),(R u1 Z102 1)⟩,(R Z1070 u69 69),Z2013,Z3395⟩,⟨⟨Z396,Z4108,Z396,Z396⟩,Z1268,Z2223,Z3632⟩,⟨Z648,Z1504,(R u34 (R u18 Z2560 18) 34),Z3832⟩,⟨(R u18 Z886 18),(R u34 Z1815 34),(R (R Z2881 u55 55) u64 64),Z3947⟩⟩,⟨⟨⟨(R Z164 u2 2),Z4040,(R Z164 u2 2),(R Z164 u2 2)⟩,(R u82 Z1109 82),Z2064,Z3456⟩,⟨⟨(R u1 Z424 1),Z4126,(R u1 Z424 1),(R u1 Z424 1)⟩,(R u82 Z1322 82),(R (R Z2300 u47 47) u61 61),Z3682⟩,⟨Z707,(R (R Z1629 u31 31) u64 64),Z2624,Z3879⟩,⟨Z922,Z1867,(R (R Z2961 u123 123) u125 125),Z3965⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z4058,(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,Z1167,(R u34 Z2119 34),Z3506⟩,⟨⟨Z530,Z4144,Z530,Z530⟩,(R (R Z1390 u95 95) u123 123),Z2341,Z3745⟩,⟨Z777,(R u98 Z1739 98),Z2700,Z3912⟩,⟨Z967,(R u34 Z1911 34),(R u128 (R u124 Z3108 124) 128),Z3983⟩⟩,⟨⟨⟨Z334,(R (R Z4078 u96 96) u126 126),Z334,Z334⟩,Z1211,Z2170,Z3582⟩,⟨⟨Z591,(R Z4166 u126 126),Z591,Z591⟩,(R (R Z1469 u31 31) u61 61),(R (R Z2458 u47 47) u64 64),Z3799⟩,⟨Z794,Z1782,Z2753,(R Z3930 u76 76)⟩,⟨(R u82 Z1009 82),Z1955,Z3317,Z4003⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4008,(R u1 Z10 1),(R u1 Z10 1)⟩,Z1037,(R (R Z1982 u47 47) u55 55),Z3325⟩,⟨⟨Z345,Z4088,Z345,Z345⟩,(R (R Z1234 u96 96) u120 120),(R u59 Z2186 59),Z3596⟩,⟨Z628,Z1479,Z2499,Z3808⟩,⟨(R (R (R Z826 u76 76) u96 96) u112 112),(R Z1794 u97 97),Z2762,(R Z3935 u76 76)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4027,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u18 Z1081 18),Z2020,Z3417⟩,⟨⟨Z401,Z4114,Z401,Z401⟩,Z1288,Z2241,Z3642⟩,⟨(R (R Z669 u69 69) u73 73),Z1515,(R u98 (R u82 Z2587 82) 98),Z3852⟩,⟨(R u82 Z901 82),(R u98 Z1829 98),(R u59 Z2915 59),Z3953⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4045,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u82 Z1121 82),Z2083,Z3465⟩,⟨⟨Z475,(R Z4132 u126 126),Z475,Z475⟩,(R u59 Z1345 59),(R (R Z2323 u111 111) u125 125),Z3697⟩,⟨Z724,(R u34 (R u1 Z1668 1) 34),(R Z2644 u123 123),Z3899⟩,⟨Z949,Z1880,(R Z2989 u60 60),Z3971⟩⟩,⟨⟨⟨Z308,(R Z4064 u126 126),Z308,Z308⟩,(R (R Z1180 u95 95) u119 119),(R u34 Z2132 34),Z3525⟩,⟨⟨Z557,(R Z4151 u126 126),Z557,Z557⟩,Z1395,Z2351,Z3761⟩,⟨Z782,Z1751,(R (R Z2722 u55 55) u61 61),(R Z3918 u76 76)⟩,⟨(R u18 Z981 18),(R u34 Z1924 34),(R u124 Z3113 124),(R Z3988 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4012,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1044,Z1997,Z3337⟩,⟨⟨(R Z352 u69 69),Z4097,(R Z352 u69 69),(R Z352 u69 69)⟩,Z1247,Z2200,Z3614⟩,⟨Z633,(R (R Z1496 u95 95) u125 125),Z2525,Z3823⟩,⟨(R u18 (R u1 Z836 1) 18),(R u34 Z1801 34),Z2778,Z3940⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4031,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u18 Z1089 18),Z2031,Z3434⟩,⟨⟨Z405,Z4118,Z405,Z405⟩,(R u18 Z1299 18),(R (R Z2271 u76 76) u112 112),Z3654⟩,⟨Z681,Z1534,(R u59 Z2602 59),Z3866⟩,⟨(R u82 Z907 82),(R u98 Z1841 98),(R u59 Z2927 59),(R Z3957 u120 120)⟩⟩,⟨⟨⟨(R u1 Z212 1),(R Z4050 u96 96),(R u1 Z212 1),(R u1 Z212 1)⟩,Z1135,Z2096,Z3491⟩,⟨⟨Z513,(R Z4136 u112 112),Z513,Z513⟩,(R u59 Z1357 59),Z2329,Z3719⟩,⟨(R (R Z748 u31 31) u47 47),(R u34 Z1716 34),Z2653,(R Z3903 u96 96)⟩,⟨Z953,(R (R Z1900 u69 69) u97 97),(R u63 (R u59 Z3029 59) 63),Z3975⟩⟩,⟨⟨⟨Z315,(R Z4069 u96 96),Z315,Z315⟩,Z1187,(R u98 Z2148 98),Z3540⟩,⟨⟨(R (R Z561 u73 73) u76 76),Z4155,(R (R Z561 u73 73) u76 76),(R (R Z561 u73 73) u76 76)⟩,Z1411,(R (R Z2378 u112 112) u126 126),Z3765⟩,⟨Z786,Z1769,Z2733,(R Z3922 u76 76)⟩,⟨(R u18 Z986 18),(R u98 Z1938 98),(R u124 Z3117 124),Z3994⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4018,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1053,(R (R Z2009 u111 111) u119 119),Z3352⟩,⟨⟨Z378,(R Z4105 u112 112),Z378,Z378⟩,Z1260,(R (R Z2219 u111 111) u123 123),Z3618⟩,⟨Z639,Z1501,Z2541,Z3829⟩,⟨(R u82 (R u65 Z862 65) 82),(R u34 Z1811 34),Z2875,Z3944⟩⟩,⟨⟨⟨Z139,Z4036,Z139,Z139⟩,(R u82 Z1103 82),(R (R Z2061 u112 112) u120 120),Z3447⟩,⟨⟨(R u1 Z420 1),(R Z4123 u126 126),(R u1 Z420 1),(R u1 Z420 1)⟩,(R u18 Z1306 18),(R (R Z2297 u47 47) u61 61),Z3668⟩,⟨Z701,Z1620,(R u59 Z2614 59),Z3875⟩,⟨(R u82 Z914 82),Z1855,Z2958,Z3962⟩⟩,⟨⟨⟨(R Z272 u2 2),Z4055,(R Z272 u2 2),(R Z272 u2 2)⟩,(R (R Z1155 u31 31) u55 55),(R (R Z2115 u73 73) u97 97),Z3498⟩,⟨⟨Z522,Z4141,Z522,Z522⟩,Z1370,Z2333,Z3738⟩,⟨(R (R Z774 u95 95) u111 111),(R u98 Z1735 98),(R u124 Z2681 124),Z3908⟩,⟨Z963,Z1905,(R u63 (R u59 Z3036 59) 63),(R Z3980 u126 126)⟩⟩,⟨⟨⟨Z331,(R Z4074 u96 96),Z331,Z331⟩,Z1197,(R u98 Z2157 98),Z3560⟩,⟨⟨Z587,(R Z4161 u126 126),Z587,Z587⟩,(R (R Z1441 u76 76) u96 96),Z2450,Z3784⟩,⟨Z791,Z1779,(R (R Z2750 u119 119) u125 125),(R Z3926 u76 76)⟩,⟨(R u82 Z1000 82),(R u98 Z1948 98),(R (R Z3199 u61 61) u64 64),Z3998⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4023,(R u1 Z103 1),(R u1 Z103 1)⟩,(R Z1072 u69 69),Z2014,Z3397⟩,⟨⟨Z397,Z4109,Z397,Z397⟩,Z1274,Z2224,Z3633⟩,⟨Z654,Z1507,(R u34 (R u18 Z2561 18) 34),Z3847⟩,⟨(R u18 Z887 18),Z1824,(R (R Z2883 u55 55) u64 64),Z3949⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u76 76),(R Z4041 u112 112),(R (R Z191 u66 66) u76 76),(R (R Z191 u66 66) u76 76)⟩,(R u82 Z1113 82),Z2065,Z3460⟩,⟨⟨(R u1 Z426 1),Z4127,(R u1 Z426 1),(R u1 Z426 1)⟩,(R u82 Z1323 82),(R (R Z2302 u47 47) u61 61),Z3684⟩,⟨Z713,(R (R Z1630 u31 31) u64 64),Z2630,Z3881⟩,⟨Z924,Z1868,(R (R Z2964 u123 123) u125 125),(R Z3966 u96 96)⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z4059,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,(R Z1176 u95 95),(R u34 Z2125 34),Z3517⟩,⟨⟨Z531,(R Z4145 u120 120),Z531,Z531⟩,(R Z1391 u123 123),Z2342,Z3756⟩,⟨Z778,(R u98 Z1740 98),Z2707,Z3913⟩,⟨Z970,(R u34 Z1916 34),(R u128 (R u124 Z3109 124) 128),Z3984⟩⟩,⟨⟨⟨Z335,Z4079,Z335,Z335⟩,Z1214,(R u59 Z2173 59),Z3589⟩,⟨Z618,(R (R Z1470 u31 31) u61 61),(R (R Z2459 u47 47) u64 64),Z3800⟩,⟨Z795,Z1789,Z2755,(R (R Z3931 u76 76) u112 112)⟩,⟨(R u82 Z1011 82),Z1958,Z3318,Z4004⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z4009 u120 120),(R u1 Z11 1),(R u1 Z11 1)⟩,Z1038,(R (R Z1983 u47 47) u55 55),Z3327⟩,⟨⟨Z346,Z4091,Z346,Z346⟩,Z1235,(R u59 Z2190 59),Z3602⟩,⟨Z630,Z1481,Z2511,Z3809⟩,⟨(R (R (R Z828 u76 76) u96 96) u112 112),(R Z1795 u97 97),Z2767,(R (R Z3936 u76 76) u120 120)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4028,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u18 Z1083 18),Z2021,Z3420⟩,⟨⟨Z402,(R Z4115 u112 112),Z402,Z402⟩,(R u18 Z1290 18),(R Z2247 u60 60),Z3644⟩,⟨(R (R Z670 u69 69) u73 73),Z1516,Z2594,Z3854⟩,⟨(R u82 Z902 82),(R u98 Z1836 98),(R u59 Z2916 59),Z3954⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z4046 u120 120),(R u1 Z206 1),(R u1 Z206 1)⟩,Z1126,Z2088,Z3467⟩,⟨⟨(R Z484 u2 2),(R Z4133 u112 112),(R Z484 u2 2),(R Z484 u2 2)⟩,(R u59 Z1350 59),(R (R Z2325 u111 111) u125 125),Z3703⟩,⟨Z726,(R u34 (R u1 Z1669 1) 34),(R (R Z2645 u119 119) u123 123),Z3900⟩,⟨Z950,Z1881,(R u124 Z2994 124),(R Z3972 u112 112)⟩⟩,⟨⟨⟨Z309,(R Z4065 u96 96),Z309,Z309⟩,(R (R Z1181 u95 95) u119 119),(R u34 Z2134 34),Z3536⟩,⟨⟨Z558,(R Z4152 u126 126),Z558,Z558⟩,Z1399,Z2362,Z3762⟩,⟨Z783,Z1753,(R (R Z2724 u55 55) u61 61),(R Z3919 u76 76)⟩,⟨(R u18 Z982 18),(R u98 Z1932 98),(R u128 (R u124 Z3114 124) 128),Z3989⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97),(R Z4015 u126 126),(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97),(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97)⟩,Z1046,(R (R Z2005 u111 111) u119 119),Z3339⟩,⟨⟨Z353,(R Z4101 u126 126),Z353,Z353⟩,Z1248,Z2205,Z3615⟩,⟨Z634,(R (R Z1497 u95 95) u125 125),(R Z2537 u97 97),Z3826⟩,⟨(R u18 (R u1 Z838 1) 18),(R u34 Z1802 34),Z2789,Z3941⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4033 u126 126),(R u65 Z128 65),(R u65 Z128 65)⟩,(R u18 Z1093 18),Z2033,Z3439⟩,⟨⟨(R u1 Z408 1),Z4119,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u18 Z1302 18),Z2276,Z3661⟩,⟨Z690,(R (R Z1548 u96 96) u126 126),(R u59 Z2603 59),Z3868⟩,⟨(R u82 Z909 82),Z1850,(R u59 Z2928 59),Z3958⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4051,(R u1 Z213 1),(R u1 Z213 1)⟩,(R (R Z1151 u31 31) u55 55),Z2102,Z3493⟩,⟨⟨Z517,(R (R Z4137 u112 112) u120 120),Z517,Z517⟩,(R u59 Z1361 59),Z2330,Z3726⟩,⟨(R (R Z749 u31 31) u47 47),(R u34 Z1719 34),Z2654,Z3904⟩,⟨Z960,(R (R Z1901 u69 69) u97 97),(R u63 (R u59 Z3030 59) 63),Z3976⟩⟩,⟨⟨⟨Z317,(R (R Z4070 u96 96) u112 112),Z317,Z317⟩,Z1190,(R u98 Z2151 98),Z3542⟩,⟨⟨(R (R Z562 u73 73) u76 76),(R Z4157 u126 126),(R (R Z562 u73 73) u76 76),(R (R Z562 u73 73) u76 76)⟩,(R Z1418 u60 60),(R (R Z2379 u112 112) u126 126),Z3767⟩,⟨Z787,Z1770,Z2745,(R Z3923 u76 76)⟩,⟨(R u82 Z997 82),(R u98 Z1942 98),(R u124 (R Z3121 u123 123) 124),Z3995⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),(R Z4019 u96 96),(R u1 Z100 1),(R u1 Z100 1)⟩,Z1058,(R (R Z2010 u111 111) u119 119),Z3357⟩,⟨⟨Z379,Z4106,Z379,Z379⟩,Z1262,(R (R Z2221 u111 111) u123 123),Z3619⟩,⟨Z643,Z1502,(R u34 (R u18 Z2551 18) 34),Z3830⟩,⟨(R u82 (R u65 Z864 65) 82),(R u34 Z1813 34),Z2878,Z3945⟩⟩,⟨⟨⟨Z150,Z4038,Z150,Z150⟩,(R u82 Z1107 82),(R (R Z2062 u112 112) u120 120),Z3451⟩,⟨⟨(R u1 Z421 1),(R Z4124 u112 112),(R u1 Z421 1),(R u1 Z421 1)⟩,(R u82 Z1316 82),(R Z2298 u47 47),Z3670⟩,⟨Z704,Z1623,(R Z2617 u55 55),Z3877⟩,⟨(R u82 (R Z916 u66 66) 82),Z1860,(R (R Z2959 u123 123) u125 125),Z3963⟩⟩,⟨⟨⟨Z287,(R Z4056 u112 112),Z287,Z287⟩,Z1158,(R (R Z2116 u73 73) u97 97),Z3500⟩,⟨⟨Z525,Z4142,Z525,Z525⟩,(R Z1388 u95 95),Z2335,Z3739⟩,⟨(R (R Z775 u95 95) u111 111),(R u98 Z1736 98),(R u124 Z2682 124),(R Z3909 u112 112)⟩,⟨Z964,(R u34 Z1906 34),(R u63 (R u59 Z3037 59) 63),Z3981⟩⟩,⟨⟨⟨Z332,(R (R Z4075 u96 96) u120 120),Z332,Z332⟩,Z1200,(R u98 Z2160 98),Z3572⟩,⟨⟨Z588,(R Z4162 u120 120),Z588,Z588⟩,Z1447,Z2453,Z3793⟩,⟨Z792,Z1780,(R Z2751 u125 125),(R Z3928 u76 76)⟩,⟨(R u82 Z1007 82),(R u98 Z1949 98),(R (R Z3200 u61 61) u64 64),(R Z3999 u112 112)⟩⟩⟩,⟨⟨⟨⟨Z113,Z4024,Z113,Z113⟩,(R Z1074 u69 69),Z2016,Z3399⟩,⟨⟨Z398,(R Z4110 u120 120),Z398,Z398⟩,(R Z1282 u73 73),Z2228,Z3635⟩,⟨Z660,Z1509,(R u98 (R u82 Z2577 82) 98),Z3848⟩,⟨(R u18 Z890 18),(R u98 Z1826 98),(R (R Z2884 u55 55) u64 64),Z3950⟩⟩,⟨⟨⟨(R (R Z193 u66 66) u76 76),Z4042,(R (R Z193 u66 66) u76 76),(R (R Z193 u66 66) u76 76)⟩,(R u82 Z1115 82),Z2068,Z3462⟩,⟨⟨Z429,Z4128,Z429,Z429⟩,(R u82 Z1325 82),Z2309,Z3686⟩,⟨Z718,(R (R Z1631 u31 31) u64 64),Z2636,(R Z3895 u76 76)⟩,⟨Z935,Z1874,Z2965,Z3967⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z4060,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,(R (R Z1177 u95 95) u119 119),(R u34 Z2126 34),Z3519⟩,⟨⟨Z536,(R Z4146 u120 120),Z536,Z536⟩,(R (R Z1392 u95 95) u123 123),Z2343,Z3758⟩,⟨Z779,(R u98 Z1742 98),Z2710,(R Z3914 u120 120)⟩,⟨(R u18 Z971 18),(R u34 Z1917 34),(R u128 (R u124 Z3110 124) 128),Z3985⟩⟩,⟨⟨⟨Z336,Z4081,Z336,Z336⟩,(R (R Z1230 u96 96) u120 120),(R u59 Z2178 59),Z3591⟩,⟨Z619,(R (R Z1471 u31 31) u61 61),(R (R Z2460 u47 47) u64 64),Z3801⟩,⟨Z796,Z1790,Z2756,(R Z3932 u76 76)⟩,⟨Z1023,Z1962,Z3319,Z4005⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
