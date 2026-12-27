import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H4_R1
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
private def s1959329 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 101717107859607) (lf 136905574121656) (lf 141838208024582)) (node (lf 12013756563) (lf 21475295280) (lf 3293515) (lf 12013756563)) (node (lf 19193348118) (lf 9003002018649834406036) (lf 1917034) (lf 19193348118)) (node (lf 1360113478899417102) (lf 1630362445917470762) (lf 1360113478899417102) (lf 1360113478899417102))) (node (node (lf 900812294115631238) (lf 136901614297269) (lf 3162371) (lf 900812294115631238)) (node (lf 10268893331) (lf 1663051) (lf 3391851) (lf 10268893331)) (node (lf 11745435815) (lf 14564368537) (lf 11745435815) (lf 11745435815)) (node (lf 7583703057) (lf 1080994218401956012) (lf 7583703057) (lf 7583703057))) (node (node (lf 95118293049483) (lf 102816351084699) (lf 3490079) (lf 95118293049483)) (node (lf 7969822190145161576596) (lf 15906611405) (lf 3416479) (lf 7969822190145161576596)) (node (lf 12416524425) (lf 8389369885) (lf 12416524425) (lf 12416524425)) (node (lf 133603213615283) (lf 134706483716275) (lf 133603213615283) (lf 133603213615283))) (node (node (lf 114909770817679) (lf 95509714816837451367415836) (lf 3309875) (lf 114909770817679)) (node (lf 10478164998020038606868) (lf 1522279351851835410) (lf 1277980) (lf 10478164998020038606868)) (node (lf 1417261) (lf 15637995687) (lf 1417261) (lf 1417261)) (node (lf 12148170901) (lf 139104933028053) (lf 12148170901) (lf 12148170901)))) (node (node (node (lf 9799024774) (lf 101167352037526) (lf 1711436585663037532) (lf 9799024774)) (node (lf 1220629) (lf 1745101) (lf 3473755) (lf 1220629)) (node (lf 10805805208) (lf 14564253847) (lf 2064508) (lf 10805805208)) (node (lf 792729753094504590) (lf 129758144315562) (lf 792729753094504590) (lf 792729753094504590))) (node (node (lf 1812062219) (lf 136901614280857) (lf 3326211) (lf 1812062219)) (node (lf 819738705199775878) (lf 15705145547) (lf 3285391) (lf 819738705199775878)) (node (lf 100617059360903) (lf 136903762026649) (lf 100617059360903) (lf 100617059360903)) (node (lf 132503030849681) (lf 1657386792527724592) (lf 132503030849681) (lf 132503030849681))) (node (node (lf 112711552868493) (lf 846779546229620890) (lf 3260709) (lf 112711552868493)) (node (lf 3959660571) (lf 7583965261) (lf 95667175669776) (lf 3959660571)) (node (lf 58827831894059) (lf 121510263619740) (lf 58827831894059) (lf 58827831894059)) (node (lf 133602945163411) (lf 134156727894194) (lf 133602945163411) (lf 133602945163411))) (node (node (lf 7674638256168252850316) (lf 139100906021037) (lf 3506491) (lf 7674638256168252850316)) (node (lf 103914654638221) (lf 5973385299) (lf 1425454) (lf 103914654638221)) (node (lf 15906218155) (lf 15570878630) (lf 15906218155) (lf 15906218155)) (node (lf 16443187381) (lf 991347) (lf 16443187381) (lf 16443187381)))) (node (node (node (lf 11208302727) (lf 3825655849) (lf 139104664527069) (lf 11208302727)) (node (lf 954862087519248530) (lf 5973352521) (lf 3375457) (lf 954862087519248530)) (node (lf 160532187676712) (lf 118761350283414) (lf 160532187676712) (lf 160532187676712)) (node (lf 96218677297294) (lf 139104396091627) (lf 96218677297294) (lf 96218677297294))) (node (node (lf 11476787339) (lf 1116994424494424216) (lf 3547567) (lf 11476787339)) (node (lf 119307817394327) (lf 7315529805) (lf 3506545) (lf 119307817394327)) (node (lf 819750800968704134) (lf 190221686226970) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 1080961229026328720) (lf 132506990739632) (lf 1080961229026328720) (lf 1080961229026328720))) (node (node (lf 3154239499) (lf 4094124077) (lf 3309863) (lf 3154239499)) (node (lf 221195) (lf 132505178579089) (lf 85772107743256) (lf 221195)) (node (lf 129204361732267) (lf 23623073872) (lf 129204361732267) (lf 129204361732267)) (node (lf 1089973376486105234) (lf 68727597867093) (lf 1089973376486105234) (lf 1089973376486105234))) (node (node (lf 1543675923) (lf 851282596235411612) (lf 3375425) (lf 1543675923)) (node (lf 121508719730829) (lf 14564368595) (lf 128655075131446) (lf 121508719730829)) (node (lf 12684992653) (lf 16175145161) (lf 12684992653) (lf 12684992653)) (node (lf 1499191) (lf 2039929) (lf 1499191) (lf 1499191)))) (node (node (node (lf 11208417415) (lf 3825541145) (lf 139104597409980) (lf 11208417415)) (node (lf 3691192343) (lf 15638077641) (lf 3514795) (lf 3691192343)) (node (lf 12081004712) (lf 8120901705) (lf 12081004712) (lf 12081004712)) (node (lf 3288719377) (lf 139104396091597) (lf 3288719377) (lf 3288719377))) (node (node (lf 13624500363) (lf 1414163272302936090) (lf 3490077) (lf 13624500363)) (node (lf 101715631349897) (lf 15906480331) (lf 3187075) (lf 101715631349897)) (node (lf 11342766217) (lf 761933) (lf 11342766217) (lf 11342766217)) (node (lf 63225878437907) (lf 1990771) (lf 63225878437907) (lf 63225878437907))) (node (node (lf 79174434898054) (lf 8389107765) (lf 3457327) (lf 79174434898054)) (node (lf 85772310036618) (lf 131955422757008) (lf 136349643374616) (lf 85772310036618)) (node (lf 129204361715851) (lf 16309379299) (lf 129204361715851) (lf 129204361715851)) (node (lf 7852236853) (lf 136905641320661) (lf 7852236853) (lf 7852236853))) (node (node (lf 10403094675) (lf 1135011022027194524) (lf 3522881) (lf 10403094675)) (node (lf 8117414155484147122316) (lf 16443449557) (lf 1523770) (lf 8117414155484147122316)) (node (lf 1433647) (lf 136905372803273) (lf 1433647) (lf 1433647)) (node (lf 3691405335) (lf 136905641238745) (lf 3691405335) (lf 3691405335))))) (node (node (node (node (lf 1138823) (lf 100617327796375) (lf 136905573990584) (lf 1138823)) (node (lf 14161240211) (lf 178126521466952) (lf 3162451) (lf 14161240211)) (node (lf 19193348110) (lf 1777875) (lf 1966192) (lf 19193348110)) (node (lf 1360113478899384334) (lf 130307900334251) (lf 1360113478899384334) (lf 1360113478899384334))) (node (node (lf 900812294652502150) (lf 101717107875993) (lf 3187075) (lf 900812294652502150)) (node (lf 12282175639) (lf 7181262859) (lf 3457387) (lf 12282175639)) (node (lf 100616656707719) (lf 16711885001) (lf 100616656707719) (lf 100616656707719)) (node (lf 97318524526737) (lf 1135037413930401964) (lf 97318524526737) (lf 97318524526737))) (node (node (lf 112711552835723) (lf 103366643826858) (lf 3522847) (lf 112711552835723)) (node (lf 7969822190145161576584) (lf 14832738445) (lf 3506557) (lf 7969822190145161576584)) (node (lf 15637881001) (lf 139103053717661) (lf 15637881001) (lf 15637881001)) (node (lf 133602810945683) (lf 134706483585203) (lf 133602810945683) (lf 133602810945683))) (node (node (lf 6493974569610265067656) (lf 103916399665309) (lf 3506487) (lf 6493974569610265067656)) (node (lf 10478164998020038606860) (lf 16309199059) (lf 131951865233436) (lf 10478164998020038606860)) (node (lf 11879686315) (lf 15235342503) (lf 11879686315) (lf 11879686315)) (node (lf 16443154611) (lf 139104933028021) (lf 16443154611) (lf 16443154611)))) (node (node (node (lf 1543626759) (lf 100617260679318) (lf 1711436585663037500) (lf 1543626759)) (node (lf 10182981059645284720658) (lf 14228750536) (lf 3490139) (lf 10182981059645284720658)) (node (lf 10805805200) (lf 1728711) (lf 138554572243056) (lf 10805805200)) (node (lf 96768768688294) (lf 129207784521898) (lf 96768768688294) (lf 96768768688294))) (node (node (lf 10403029131) (lf 136901614182553) (lf 3350935) (lf 10403029131)) (node (lf 1253401) (lf 13691871370) (lf 3375473) (lf 1253401)) (node (lf 12282355879) (lf 136903761928345) (lf 12282355879) (lf 12282355879)) (node (lf 132503030833297) (lf 132507057856721) (lf 132503030833297) (lf 132503030833297))) (node (node (lf 112711552966797) (lf 102816283967642) (lf 3309861) (lf 112711552966797)) (node (lf 237595) (lf 5436448785) (lf 102264245534736) (lf 237595)) (node (lf 10994520702001000833034) (lf 138553297895580) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 133603213598867) (lf 134156727763122) (lf 133603213598867) (lf 133603213598867))) (node (node (lf 7674638256168252850312) (lf 139100906021021) (lf 3522875) (lf 7674638256168252850312)) (node (lf 121506840682637) (lf 7852466261) (lf 131953073193006) (lf 121506840682637)) (node (lf 12685025453) (lf 15168225446) (lf 12685025453) (lf 12685025453)) (node (lf 16443220149) (lf 991287) (lf 16443220149) (lf 16443220149)))) (node (node (node (lf 10134610055) (lf 3825655833) (lf 139104664395965) (lf 10134610055)) (node (lf 1237015) (lf 7047159881) (lf 3408225) (lf 1237015)) (node (lf 1417385) (lf 1777753) (lf 1417385) (lf 1417385)) (node (lf 1450033) (lf 132507057873101) (lf 1450033) (lf 1450033))) (node (node (lf 13624270987) (lf 1531963) (lf 3383707) (lf 13624270987)) (node (lf 101715631349909) (lf 5436448781) (lf 3539313) (lf 101715631349909)) (node (lf 3825606697) (lf 190221015138330) (lf 3825606697) (lf 3825606697)) (node (lf 1080961229026295952) (lf 132506990543024) (lf 1080961229026295952) (lf 1080961229026295952))) (node (node (lf 3154239495) (lf 4094124061) (lf 3162411) (lf 3154239495)) (node (lf 483355) (lf 132505178546321) (lf 100065759117336) (lf 483355)) (node (lf 102815948431499) (lf 23623041104) (lf 102815948431499) (lf 102815948431499)) (node (lf 1482805) (lf 68727597867061) (lf 1482805) (lf 1482805))) (node (node (lf 3422740499) (lf 1135011022429913260) (lf 3408193) (lf 3422740499)) (node (lf 8117288054694580748428) (lf 14832804051) (lf 131953610063926) (lf 8117288054694580748428)) (node (lf 15906349229) (lf 16175145129) (lf 15906349229) (lf 15906349229)) (node (lf 3825655859) (lf 8121131097) (lf 3825655859) (lf 3825655859)))) (node (node (node (lf 7305658333200028598407) (lf 8120639529) (lf 139104597278908) (lf 7305658333200028598407)) (node (lf 3691175955) (lf 14027399305) (lf 3539297) (lf 3691175955)) (node (lf 1368103) (lf 5973286937) (lf 1368103) (lf 1368103)) (node (lf 7583703087) (lf 139104396091565) (lf 7583703087) (lf 7583703087))) (node (node (lf 7453250302387237781643) (lf 1414162721943142426) (lf 3359007) (lf 7453250302387237781643)) (node (lf 119307817394313) (lf 13758980237) (lf 3219847) (lf 119307817394313)) (node (lf 15637749927) (lf 1024093) (lf 15637749927) (lf 15637749927)) (node (lf 11289920813158069854226) (lf 7852679251) (lf 11289920813158069854226) (lf 11289920813158069854226))) (node (node (lf 95667176464522) (lf 4094009373) (lf 3506479) (lf 95667176464522)) (node (lf 102265051635858) (lf 131955422724240) (lf 138548666662936) (lf 102265051635858)) (node (lf 129205167022219) (lf 16242262243) (lf 129205167022219) (lf 129205167022219)) (node (lf 7852171285) (lf 136905641320629) (lf 7852171285) (lf 7852171285))) (node (node (lf 12013707411) (lf 175925887434800) (lf 3178821) (lf 12013707411)) (node (lf 8117414157133615890572) (lf 14564368533) (lf 131953878499386) (lf 8117414157133615890572)) (node (lf 26941189349391) (lf 136905372803241) (lf 26941189349391) (lf 26941189349391)) (node (lf 11437233557518980268054) (lf 136905641238713) (lf 11437233557518980268054) (lf 11437233557518980268054))))) (node (node (node (node (lf 1204359) (lf 101167352135846) (lf 136904768684216) (lf 1204359)) (node (lf 14161436819) (lf 1679561) (lf 3359067) (lf 14161436819)) (node (lf 19193315342) (lf 1777863) (lf 1982578) (lf 19193315342)) (node (lf 1360112928808026126) (lf 129758144512202) (lf 1360112928808026126) (lf 1360112928808026126))) (node (node (lf 1138699) (lf 136901614297257) (lf 3260675) (lf 1138699)) (node (lf 12282159251) (lf 1486246156249423882) (lf 3506539) (lf 12282159251)) (node (lf 12282306727) (lf 14564270233) (lf 12282306727) (lf 12282306727)) (node (lf 132503030849709) (lf 1657386792527921232) (lf 132503030849709) (lf 132503030849709))) (node (node (lf 95118293082253) (lf 103366643826842) (lf 3178789) (lf 95118293082253)) (node (lf 7969822190145161560200) (lf 8707854109071898132620) (lf 3539325) (lf 7969822190145161560200)) (node (lf 15637749897) (lf 139103053652125) (lf 15637749897) (lf 15637749897)) (node (lf 102816619585683) (lf 133605898215603) (lf 102816619585683) (lf 102816619585683))) (node (node (lf 7674566190327676371080) (lf 139100906021045) (lf 3359035) (lf 7674566190327676371080)) (node (lf 121506840682651) (lf 16309182611) (lf 136349911810076) (lf 121506840682651)) (node (lf 12684992683) (lf 15571108038) (lf 12684992683) (lf 12684992683)) (node (lf 12685090997) (lf 1135041812513849524) (lf 12685090997) (lf 12685090997)))) (node (node (node (lf 2617368583) (lf 1515577) (lf 1711436585662906428) (lf 2617368583)) (node (lf 117108525703317) (lf 1646791) (lf 3539291) (lf 117108525703317)) (node (lf 10805772432) (lf 1728663) (lf 138555109113976) (lf 10805772432)) (node (lf 96768768688270) (lf 1941613) (lf 96768768688270) (lf 96768768688270))) (node (node (lf 11476770955) (lf 833265998702641304) (lf 3482023) (lf 11476770955)) (node (lf 101715094462613) (lf 15705137290) (lf 3457393) (lf 101715094462613)) (node (lf 11745419399) (lf 1117012018828214424) (lf 11745419399) (lf 11745419399)) (node (lf 132503030800529) (lf 132506789224625) (lf 132503030800529) (lf 132503030800529))) (node (node (lf 1171471) (lf 1548349) (lf 3326245) (lf 1171471)) (node (lf 3959660571) (lf 7583965257) (lf 1179664) (lf 3959660571)) (node (lf 102816082665643) (lf 138553297830044) (lf 102816082665643) (lf 102816082665643)) (node (lf 837769598330101906) (lf 133605831098546) (lf 837769598330101906) (lf 837769598330101906))) (node (node (lf 7674638256168252833928) (lf 139100905971869) (lf 3277117) (lf 7674638256168252833928)) (node (lf 121508719763613) (lf 5973385237) (lf 102266795671606) (lf 121508719763613)) (node (lf 11879686285) (lf 1908841) (lf 11879686285) (lf 11879686285)) (node (lf 16443154581) (lf 942135) (lf 16443154581) (lf 16443154581)))) (node (node (node (lf 11208351879) (lf 8120639543) (lf 139104127525053) (lf 11208351879)) (node (lf 1677910035) (lf 15638012103) (lf 3473761) (lf 1677910035)) (node (lf 1482921) (lf 8120901717) (lf 1482921) (lf 1482921)) (node (lf 3288719405) (lf 132507057873069) (lf 3288719405) (lf 3288719405))) (node (node (lf 11476885643) (lf 1414163272303001642) (lf 3178773) (lf 11476885643)) (node (lf 119307817394325) (lf 14027432139) (lf 3309941) (lf 119307817394325)) (node (lf 11879653543) (lf 1810525) (lf 11879653543) (lf 11879653543)) (node (lf 1080961228892078224) (lf 132506722107568) (lf 1080961228892078224) (lf 1080961228892078224))) (node (node (lf 96216999387275) (lf 8389107771) (lf 3359023) (lf 96216999387275)) (node (lf 102814874558611) (lf 131955422757064) (lf 102264782405656) (lf 102814874558611)) (node (lf 129205167038635) (lf 1859683) (lf 129205167038635) (lf 129205167038635)) (node (lf 3825639475) (lf 13724918087124272185396) (lf 3825639475) (lf 3825639475))) (node (node (lf 3422773267) (lf 1135011022429913244) (lf 3473729) (lf 3422773267)) (node (lf 8117414157133615939732) (lf 16443416787) (lf 136351656640566) (lf 8117414157133615939732)) (node (lf 15906218125) (lf 16712016073) (lf 15906218125) (lf 15906218125)) (node (lf 3825655847) (lf 8121131065) (lf 3825655847) (lf 3825655847)))) (node (node (node (lf 84122371432583) (lf 8120639513) (lf 139104060407996) (lf 84122371432583)) (node (lf 3691175943) (lf 15638143177) (lf 3342691) (lf 3691175943)) (node (lf 1324087979945549830) (lf 8120901657) (lf 1324087979945549830) (lf 1324087979945549830)) (node (lf 7583703085) (lf 132507057627309) (lf 7583703085) (lf 7583703085))) (node (node (lf 86321394720907) (lf 103916399648939) (lf 3408159) (lf 86321394720907)) (node (lf 119309428072601) (lf 14832771277) (lf 3375485) (lf 119309428072601)) (node (lf 12416589993) (lf 761885) (lf 12416589993) (lf 12416589993)) (node (lf 102816619602099) (lf 7718199347) (lf 102816619602099) (lf 102816619602099))) (node (node (lf 95667176464518) (lf 8389107757) (lf 3522863) (lf 95667176464518)) (node (lf 102265051635850) (lf 1728595) (lf 100066027552796) (lf 102265051635850)) (node (lf 1053937981860438154) (lf 15638225095) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 12416622771) (lf 139104664576213) (lf 12416622771) (lf 12416622771))) (node (node (lf 10403111059) (lf 21475328056) (lf 3293509) (lf 10403111059)) (node (lf 1812127759) (lf 16443482325) (lf 136351925076026) (lf 1812127759)) (node (lf 11142049619144025096206) (lf 1117024664621220008) (lf 11142049619144025096206) (lf 11142049619144025096206)) (node (lf 101717107957927) (lf 136904835801273) (lf 101717107957927) (lf 101717107957927))))) (node (node (node (node (lf 1204363) (lf 101167352135830) (lf 2072701) (lf 1204363)) (node (lf 7748434236364146507923) (lf 1745097) (lf 3391835) (lf 7748434236364146507923)) (node (lf 88521223381137) (lf 1777815) (lf 2031736) (lf 88521223381137)) (node (lf 97318524510375) (lf 129758144512170) (lf 97318524510375) (lf 97318524510375))) (node (node (lf 1006739467) (lf 136901614297241) (lf 3293443) (lf 1006739467)) (node (lf 12282159239) (lf 129206375243915) (lf 3539307) (lf 12282159239)) (node (lf 11342766215) (lf 16711884953) (lf 11342766215) (lf 11342766215)) (node (lf 132503030849705) (lf 1657386792527921200) (lf 132503030849705) (lf 132503030849705))) (node (node (lf 112710479126669) (lf 103366643761306) (lf 3195173) (lf 112710479126669)) (node (lf 1269787) (lf 1712209) (lf 3383707) (lf 1269787)) (node (lf 1400875) (lf 138553297895628) (lf 1400875) (lf 1400875)) (node (lf 133603213631667) (lf 134156727894226) (lf 133603213631667) (lf 133603213631667))) (node (node (lf 7674638247921714299016) (lf 103916399599773) (lf 3391803) (lf 7674638247921714299016)) (node (lf 121508719730843) (lf 133055135768722) (lf 138548935098396) (lf 121508719730843)) (node (lf 11611234445) (lf 15571108006) (lf 11611234445) (lf 11611234445)) (node (lf 12416622741) (lf 1135043461982617780) (lf 12416622741) (lf 12416622741)))) (node (node (node (lf 9597689991) (lf 3825655861) (lf 1711436585126035516) (lf 9597689991)) (node (lf 954862087250813074) (lf 1630343) (lf 3318163) (lf 954862087250813074)) (node (lf 434217) (lf 1630359) (lf 434217) (lf 434217)) (node (lf 96768768655502) (lf 68727060930667) (lf 96768768655502) (lf 96768768655502))) (node (node (lf 10403045515) (lf 1116994424628740264) (lf 3514795) (lf 10403045515)) (node (lf 101715631349911) (lf 5436448843) (lf 3482023) (lf 101715631349911)) (node (lf 12282290311) (lf 190221686292506) (lf 12282290311) (lf 12282290311)) (node (lf 797232803100295312) (lf 132506990739664) (lf 797232803100295312) (lf 797232803100295312))) (node (node (lf 3154255887) (lf 4094124085) (lf 3211559) (lf 3154255887)) (node (lf 221203) (lf 7583965201) (lf 131951059927056) (lf 221203)) (node (lf 96218878664843) (lf 23623073880) (lf 96218878664843) (lf 96218878664843)) (node (lf 1089971177462849682) (lf 2007157) (lf 1089971177462849682) (lf 1089971177462849682))) (node (node (lf 1204243) (lf 139100905906333) (lf 3350935) (lf 1204243)) (node (lf 121508719730837) (lf 7852433429) (lf 1490998) (lf 121508719730837)) (node (lf 15906250925) (lf 16712081641) (lf 15906250925) (lf 15906250925)) (node (lf 9002857885867424759956) (lf 205616728391734) (lf 9002857885867424759956) (lf 9002857885867424759956)))) (node (node (node (lf 13355835527) (lf 3825639449) (lf 139104597410012) (lf 13355835527)) (node (lf 1677910023) (lf 14564335817) (lf 3490145) (lf 1677910023)) (node (lf 1482925) (lf 5973385241) (lf 1482925) (lf 1482925)) (node (lf 3288719401) (lf 139104127639725) (lf 3288719401) (lf 3288719401))) (node (node (lf 13624369291) (lf 1414163272303001626) (lf 3391773) (lf 13624369291)) (node (lf 119309428007061) (lf 14832738507) (lf 3277175) (lf 119309428007061)) (node (lf 12416524455) (lf 761941) (lf 12416524455) (lf 12416524455)) (node (lf 1466419) (lf 1085497268139327664) (lf 1466419) (lf 1466419))) (node (node (lf 96216999387271) (lf 68723570860061) (lf 3408175) (lf 96216999387271)) (node (lf 102814874558603) (lf 114912656949392) (lf 1245208) (lf 102814874558603)) (node (lf 102816082649227) (lf 23757471843) (lf 102816082649227) (lf 102816082649227)) (node (lf 7852204085) (lf 139104933028083) (lf 7852204085) (lf 7852204085))) (node (node (lf 5570453523) (lf 1135011022429847708) (lf 3506497) (lf 5570453523)) (node (lf 8117414157133615939724) (lf 14832836821) (lf 138550679928886) (lf 8117414157133615939724)) (node (lf 8707709976289488486540) (lf 16712016041) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 3825655831) (lf 8120901689) (lf 3825655831) (lf 3825655831)))) (node (node (node (lf 92919001391241) (lf 101717107974297) (lf 1139544861982818492) (lf 92919001391241)) (node (lf 100615582834835) (lf 15638012041) (lf 3359083) (lf 100615582834835)) (node (lf 100617059377319) (lf 16711885013) (lf 100617059377319) (lf 100617059377319)) (node (lf 7583703081) (lf 139104127393965) (lf 7583703081) (lf 7583703081))) (node (node (lf 95117487743115) (lf 103916399648923) (lf 3473695) (lf 95117487743115)) (node (lf 7969714099905612644488) (lf 15906513101) (lf 3391869) (lf 7969714099905612644488)) (node (lf 15637815465) (lf 8389369885) (lf 15637815465) (lf 15637815465)) (node (lf 133602945179827) (lf 134706483716307) (lf 133602945179827) (lf 133602945179827))) (node (node (lf 95667109314694) (lf 8389107741) (lf 3162419) (lf 95667109314694)) (node (lf 102264984453258) (lf 7718199315) (lf 102265050841116) (lf 102264984453258)) (node (lf 1053944578930204810) (lf 15638225063) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 12685058227) (lf 139104664576181) (lf 12685058227) (lf 12685058227))) (node (node (lf 12013723795) (lf 21475328048) (lf 3342661) (lf 12013723795)) (node (lf 157231907782670) (lf 16443416725) (lf 138550948364346) (lf 157231907782670)) (node (lf 1360113478899417126) (lf 1630362445917470794) (lf 1360113478899417126) (lf 1360113478899417126)) (node (lf 101717107957911) (lf 136905574121688) (lf 101717107957911) (lf 101717107957911))))))
set_option maxRecDepth 65536 in
private def p1959329 : Prog := (q (q (q (q (q (q (q (q (q (w 0x6860d0819b0991 0x10ea264c2970515 0x1446238850f898e 0x131c23845138202) (w 0x145e06981008a2b 0xa0423cc43108f1 0xa0421784768a33 0x31c122451b8882)) (q (w 0xc96192828a8a3b 0x124228fc4c708a9 0x131c23245218a1e 0x1152291c49108cb) (w 0x149614085158a2a 0xdf2293c20d040d 0x10c422145298276 0x31c0a382468887))) (q (q (w 0x10ec22a81030302 0x66c140443b8866 0x1164257843e8a57 0x1496292817e8a5b) (w 0x40a297c093040d 0x5240c0453181a6 0x14d60e580088a67 0x6ec22284b908bd)) (q (w 0x44011445f8222 0x63401983888a6f 0x14e60a881a5072a 0x147229dc52d0205) (w 0x10fc13e8103049a 0x1164219842d08e2 0x264082451d88aa 0x14fe0ee81cc8a7b)))) (q (q (q (w 0x15060b281690831 0xeba2a1c46508e1 0x11640c145458722 0x151e082843f085a) (w 0xdbc2a4c12b06cd 0x153619384048a97 0x4122a7c3d70795 0x125a2a8c27f0a22)) (q (w 0x155623b85538932 0x11540c1455786a2 0x10ce13f84710866 0x11ca22ac52106a1) (w 0x9fa2acc4bf0982 0x156e24b842f08ee 0x1244242c4c70909 0x119e26084668abb))) (q (q (w 0x121425e455f887a 0xc9619083248ac3 0x11622b1c12b0315 0x1c06d4459885a) (w 0x6dc11b40db81ba 0x15961f584ee81bb 0x10c422e45678a0e 0x15a6095820a88bb)) (q (w 0x110225fc4c1097d 0xc9c201442f885e 0x15ae23d82828883 0x10ae088842b0899) (w 0x100a226c02f0321 0xd4121456d87ae 0x147c248456f848a 0x15ce1eb83c88ae3))))) (q (q (q (q (w 0x63a2bac359070d 0x130424345778256 0x15ee1eb83fe8af3 0xda22bec3990765) (w 0xda22bfc12106e6 0x4ac0c845818256 0x95412984e68b07 0x146e28d81048b0b)) (q (w 0x11360ab844d048d 0x3e2048c1e10121 0x81a2c3c34504de 0xed204fc09f038a) (w 0x12b22c4c297053a 0xe241ad458b885a 0x131c24f458d806e 0x95c0a48238893f))) (q (q (w 0x163e0cc8280898f 0x8da2c8c55904f9 0x10822a1c27d0a86 0x145413f45938972) (w 0x108400045958302 0x58c0af44218846 0x84c10a84d88847 0x10c6218846a89b3)) (q (w 0xe2a235c4650979 0xa022cbc035006e 0x10b423a4599842a 0x166e17e8348885b) (w 0x128a216c42d0959 0x5ac0c644a3895e 0x130425044ad82ca 0x12be1c6841c8943)))) (q (q (q (w 0x120a2cec371075d 0x133a241c47b0972 0x66c267c4eb0332 0x68426744eb82f2) (w 0x133e1c7840e8343 0x9c22cfc38f0751 0x6dc10545a182d6 0x169608982308b47)) (q (w 0xffc20281e907c9 0x6cc08981b08b4f 0xdb41e783fe8363 0x42c9847a8367) (w 0x7ac1f3447b8506 0x71c10545938826 0x16ae17c84168b53 0xd322adc55b069d))) (q (q (w 0x12c21a5c34b0512 0xbf41e3434d8932 0xffc0a184028963 0xaf416180668b5b) (w 0x404290834e8b5f 0x16c6260843c8a43 0x8e22d9c359078d 0x5cc20b455f8abe)) (q (w 0x16de12f827c8b6b 0xdfa2dcc2c10745 0xdbc1da437f871e 0x121e2d884868b77) (w 0xed41d7816f0b71 0xec41ce828a8b63 0x7ac12145bd8b12 0x32408045bf83c6)))))) (q (q (q (q (q (w 0x1a400780228b83 0x15741a7400f80da 0xd3424b455d865e 0x125e249834e869b) (w 0xa0a2e1c2230411 0x1564207447f88fe 0x171e12a827d0b8b 0xd422e4c15b0a69)) (q (w 0x89420245238a46 0x173609e82088b97 0xddc1b381370809 0xd94294836a8b9f) (w 0x17461b783fe8a53 0x8ea2e9c3d7082d 0x7403245d581a6 0xf6c0df83ca8baf))) (q (q (w 0x176e06983308bb3 0xf9a23ec47d0505 0x17761e383cd03c6 0x122a141c4830505) (w 0x23418044838932 0xe1401c82aa811b 0xdbc1d74039870e 0x122e10982808603)) (q (w 0x177e10380190409 0x24209cc1390a6d 0xbf42c9409180f6 0x161e02585868a6f) (w 0x2213c4270001 0x109400044298852 0x109622281108003 0x442222c4470221)))) (q (q (q (w 0x112c08844478892 0xfbe25b83ee8223 0x10e221bc4c1086d 0x12e422944398932) (w 0x111625d84448893 0x111a000c4a90001 0x123c24044478952 0x109e24784268897)) (q (w 0x10a2229c48f08f9 0xd42c6442988de 0x11f60ff853e88df 0x9e2240c2c10765) (w 0x5940ae448f82ca 0x12c224cc24b048a 0xbd41e644a985e6 0x5cc1d044b18792))) (q (q (w 0xf642e843a18836 0x12e62e2827e896f 0xf2a25dc03102b9 0x16360db84c185ba) (w 0x16a410381250461 0x17161b785b08b27 0x12e2293c1b70a4d 0xebc1da838d0326)) (q (w 0x5400444b986de 0x14be0db852e8bc3 0xcba1d0c3a1082d 0xb8219fc0cb067e) (w 0xd1414542838506 0x178e20e82e18686 0x2322f2c16b0839 0x170a046c3dd05c6))))) (q (q (q (q (w 0x16aa2e1c0a3024a 0xa341b245ab85ee 0xecc14c83b08bcf 0xe161ac83848bd3) (w 0x17ae1ee82e3078d 0xd3a2f6c3df0791 0x17c613e85ef8aaa 0xa561b5829506cd)) (q (w 0xd641c282b70071 0x17ce22a81008073 0x151614b829d0a89 0x56c2fac0d7048d) (w 0x17e60e382048bef 0x103410683cf0801 0x124c23c84bf04fa 0x12e416383510936))) (q (q (w 0x7740e844b986de 0x100a2fdc20b0412 0xde414545fd8626 0xc8c18f828a8bff) (w 0x179e1ba85e68c03 0xcae19583290515 0x132617b82bd0991 0x9fa301c25504f9)) (q (w 0x2040e7460584aa 0xa642d341cf848e 0x11240a545a7850e 0x714105414b884a) (w 0x181e1b083108893 0x1014201820905ea 0xe92304c2270146 0x12542c584090366)))) (q (q (q (w 0x100a0d9c493097e 0x6f412244958442 0x9bc20e460b84c6 0xddc2e5460d872e) (w 0x7e00f80c28b97 0xd420d7c163035d 0xe7c20e41b38366 0x184618283648c1f)) (q (w 0x103224ac3db0929 0x55412145918b22 0xdd41ff4613838e 0xede0d583b68c2b) (w 0xd4230bc2550971 0x264080434d869a 0x186e0e382448c33 0x18761ed81c10795))) (q (q (w 0x40a30fc39b0831 0x12d41ea4621818e 0x76417583d588a6 0x103c20482c903b3) (w 0xb8c1ec83c685d7 0x103c0ec840888a7 0x15142d5828a83b3 0x146424d44b58722)) (q (w 0x15161eb85d08a33 0xb9a0e1c1c30795 0xa7429442f185e2 0x8ac202452986ca) (w 0x14d412245ab86ee 0x18961f184028c47 0xf92313c3e30835 0x18ae200862985f2))))))) (q (q (q (q (q (q (w 0x156a316c0cd065d 0x13d2317c25f0682 0xd641c544f5843a 0x108421a808a8c63) (w 0xc7410e85f08117 0x9f40eb840c886b 0x65c21241d784b2 0x3442134633832a)) (q (w 0x85c13e40cf819e 0xb442be4635849e 0x6540cb81108afb 0x15e02b818e8c6f) (w 0x64231cc1df0835 0xd9a211c18f0846 0xcd41a7463b8242 0xe1c15c82aa8c7b))) (q (q (w 0x72c122463f8716 0x3dc03c80fa8c83 0x51414f800e80f3 0xf6c1e4406d80da) (w 0x4840c546438382 0x91c04082428c8b 0x192606581028c8f 0x95c263846b099d)) (q (w 0x131e0b483a288d7 0x9e2325c2b505ad 0x2213cc16b03be 0x78c0e6464d80fe) (w 0x822327c3cd078e 0x4ec09846518256 0xd22329c36506d6 0x106c20c86558582)))) (q (q (q (w 0x122e0cd848a8caf 0xdaa28ac51502fd 0x165200bc015002e 0xdbc1b34595849a) (w 0x168e08d85a28cb3 0xae61c382b90715 0xe9a1c3c04f0999 0xbc2f0438b8336)) (q (w 0x191c2f0c18d0316 0x196e0a68647848e 0xec41da82bf0745 0x92c0b282448747) (w 0x7740fe822e8cbb 0x794121422f826e 0x4f409b818a8cbf 0x197e0ee865e8cc3))) (q (q (w 0x62609e81370311 0x139a331c2cf0a05 0x1342273c33b067a 0x82a268c4e5063a) (w 0xf5c20c41298252 0x13061e784c08ccb 0xafc14c83ab05a9 0x4c00c818e8757)) (q (w 0xaf41a446678c9a 0xb6a334c2fd05c2 0xb5a16cc2d9050a 0xd412242db8512) (w 0x16fe0f181eb0b7e 0x19ae0b4816f0315 0x19b60c7803102bd 0x4f409b81130cc2))))) (q (q (q (q (w 0x1064334841c8cdf 0x19c61b783b08cd3 0x106a339c2d30515 0xa741be467584da) (w 0x6ea1fec3fd0286 0x1144230811d021e 0x8e40068075084e 0x11940bf8181046a)) (q (w 0x52413d84710a3e 0x604014823880eb 0x1d4238851f08ca 0xe02014c14904f6) (w 0xddc1b340758292 0x6ee1ba828a821f 0x9da228c03701bd 0x107a13ac275022e))) (q (q (w 0x74213bc2e104de 0x107e0f183c3010a 0x62a230c1e30409 0x1fc0e846778062) (w 0x63a33cc209040a 0x55c32646778cee 0xea2326c245048e 0x7ba257c335095e)) (q (w 0x103404481b7079e 0x119c25f80e1046e 0x4a2044c257086e 0xc840464129814e) (w 0x7be18f8608811b 0x16e02d800300b9 0xd3a02ec3430119 0x5a40af408d8aa6)))) (q (q (q (w 0xaaa0afc18b0cee 0xd42f04321856a 0xd9c14a837c8687 0xdf60958204852b) (w 0x8a304c07d01b1 0x1f4122429f853e 0x19ee051820680fb 0x17e233ec39b0839)) (q (w 0x5a4121467f824a 0x1a0e0de81188d03 0x11b2342c2f507c9 0x25c2144447888e) (w 0x91c133868288db 0x71c12146878496 0x17e400c82068d13 0x934121468b838e))) (q (q (w 0x1a3e14783688d1b 0xf960e381bd07c9 0x90c125802f0959 0x1a4e0b586768d23) (w 0x1a0a34ac0a5040d 0x1a5e1038209024a 0x130619784c10819 0x7a409b82010459)) (q (w 0xc3c20285d106d2 0x46234cc36f060e 0x46234dc65f0cc2 0x1a7e110869d844a) (w 0x100a350c2650489 0x16d420d46a3845a 0x88c08f82088b6b 0x1a9e1eb84008d4b)))))) (q (q (q (q (q (w 0x14c2354c0cb09bd 0x602296c1810a5a 0x145413d45718ae2 0x14560e085ec84f7) (w 0x9fa2f6c16b0315 0x84c13e46ab8336 0x16fc03e80088d5b 0x814103801903d6)) (q (w 0xcfa03ec1e303d2 0x13c28d4487890e 0xf3c2fe451b8332 0x462357c40d069e) (w 0xf2a115c2290456 0x45c2d246b1838e 0x1ace095866a8b4b 0x1ad60ba816f00d1))) (q (q (w 0x19e235bc47904f9 0x3408e46b98772 0xd4a006c17f0302 0x47616683a50526) (w 0x133a149c1570d21 0x9fc23984bf0676 0x176e15085da874b 0x232348c33b06a1)) (q (w 0x10342c884c307ee 0xfd41f985f08987 0xdbc20043f38986 0x43e090810e87eb) (w 0x1302141c2910505 0x63a200c4bf0af2 0xbbc1ea44c1809a 0x38420682b10522)))) (q (q (q (w 0xd041a7840f06a2 0xf5616786908563 0xb4c19584b70515 0x11ea195c5bb05a2) (w 0x1c400584c38522 0x1034159802705de 0x40c080834f06a2 0x154c25e80e301c2)) (q (w 0x11a42328439085e 0x95c0648341046e 0x95e2ab82808193 0xe6c20e85e905c1) (w 0x11940fc823685df 0xd061bb86a683f3 0x106a2abc33d0c59 0x7cc11b45e987ae))) (q (q (w 0xb1c18041f384fa 0xb0414545f1871a 0xa2a2c4c3b30b12 0x14421346918732) (w 0xbdc2c4442780a6 0xcec06984008b13 0xe22353c0d301ba 0xe9235dc16302de)) (q (w 0xfba1d2c2550336 0xe742ff40018002 0x19ca1f7c3b3076a 0xfbe1f785ff85a2) (w 0x1a2339c0930a2d 0x19dc33346bd808a 0x4ac333c651040a 0x145c29782368d7f))))) (q (q (q (q (w 0x9fc238850f08ca 0x79420c452f81a6 0xb4c2ce46c183d2 0xdc416983b48b3b) (w 0xfdc31e841c8d87 0x11c403a8281071a 0x116c28f84a10aa6 0x113c1ab800d08ae)) (q (w 0x5242158445093a 0x16742f1400d8772 0x11160cc859886af 0x8240a3811b02f9) (w 0x9340638093048e 0x110c13f8103020a 0x17d2082c47908ba 0x123c125417d82ae))) (q (q (w 0x5a4123444f848a 0x9c045445782e6 0x38c07083d307a2 0x11cc21b825f0b22) (w 0x12fc35740278b6e 0x22e2878491087a 0x1032130c44704c1 0xd6415c43d18676)) (q (w 0x83e107863687a7 0x140a223c25f09c1 0x5ac338448f86de 0x198c266449d82e6) (w 0x16662df81188943 0xda2290c0cb0a41 0xb2c23d459d86ee 0x3b407282448597)))) (q (q (q (w 0x16fe19d834e88f7 0x178e0a681a30319 0x134e26c84f509a5 0x13661f182290805) (w 0x13d62f486550cc9 0x177e2ef856f0011 0x17d62b782690231 0x163c31ec1f50305)) (q (w 0x117623c845d0cab 0x13c0cc83d50936 0x414106858e87ab 0x462082c19908f2) (w 0x1a02331c223043e 0x1f420c468184d2 0x198c103407d84ca 0x148619e85208cc7))) (q (q (w 0x34418a83190595 0x154c081834f06a2 0x11dc04e809b0a1e 0x13c222851b08e2) (w 0x34612f83f2813b 0x73e08b8169039d 0x19f2165c57106a1 0xfb4282431584d2)) (q (w 0x7dc080431989de 0x138412f85910116 0xc42045c50909de 0xf54247457186ba) (w 0x123e28484ef099a 0x22a357c54d09d2 0x242045c4e10196 0xf3c04542ff85fe)))))))) (q (q (q (q (q (q (q (w 0x139c08383270806 0xd42045c6af020e 0x154c1e784090be2 0x11cc23b85d1097e) (w 0xcec1ea858f0a06 0xf5628484ef099a 0x13a425084eb0595 0x8341ea84e88597)) (q (w 0xac205ec08b017a 0x154c1dc80e103b6 0x11dc18c8437097e 0x97c2db859108e6) (w 0xfc428484e10196 0x138c12f850a83b7 0x138e01780d88563 0x76a2aac5550a55))) (q (q (w 0x83405e810709ce 0x13ac12b408b8116 0x117205ec4e90942 0x85404e41db8332) (w 0x13bc28384cd0676 0x110c310409d8a12 0xd440a3849b048e 0x9a12bc4a10596)) (q (w 0x40c08080530136 0x32c2db84710a1e 0x13bc28384e1042a 0x27408384e70a12) (w 0x9e27480ab0116 0x22e1f685450a09 0x128428184af04ad 0x6640ed84b30116)))) (q (q (q (w 0x13a41c384ef099a 0x9c193810b04d6 0x10ec238408b8ace 0x8ac0e78680813b) (w 0xdb41ff840507ae 0x15c2055c38d074e 0x13d42f484a905c6 0x8ac13483d707fe)) (q (w 0x41c18c856d015e 0xb441a441cf864e 0x18f429541db8766 0x27414042158336) (w 0xc5417e81da813b 0x76e0d5861f0736 0x9c04581cf0acd 0x7bc1738606804f))) (q (q (w 0x28c2a681c70412 0x1012045c67b064e 0x27c04541cf86de 0x272045c027044e) (w 0x16fc1f9824d07ee 0x66419d81050936 0xe1c28384cd0a12 0x51c08d8184820b)) (q (w 0x71c34485a90a3a 0x41608284e8830b 0x83428281c70cf5 0x13340cc809d07d2) (w 0x7be27483870a0e 0x71c0c2820d0cf5 0x9ac0f741858146 0x42c0458027020a))))) (q (q (q (q (w 0x7be3408662820b 0x34627080d10a11 0x166a12bc4e70a0e 0x106402681630b5e) (w 0x9a40c28689083a 0x19ec0f786630172 0x141c1f48505038e 0x95c08380a309d2)) (q (w 0x41408380270116 0x22e1ed8118804f 0x19f205cc32b0a09 0x334270410584de) (w 0x6160928678819b 0x143c22c84710ca9 0x13342988199087e 0x181a0f7c38709de))) (q (q (w 0x15342018209083e 0x28c165c2270cf6 0xb46274832703de 0x133422285110a61) (w 0xc561c384ef0a0e 0x163c08d820d0411 0x143c22c84710306 0x13342988199087e)) (q (w 0x9543534319870e 0x28c18c432b88ce 0x13a427c82d1062a 0x5ec11c42d1804e) (w 0x5ee23b846904fe 0xbb403882b30985 0x38c28b8351069e 0x10e4217855301c2)))) (q (q (q (w 0x1384129833d02f6 0x1c60298051019a 0x1dc15983bd0505 0x8dc1a8834f05d2) (w 0x94c19e855701c6 0x119c21b80cd09c2 0x143c248843d0af2 0x13e4038c0710a62)) (q (w 0xb44083802709d2 0x1de0d586bc804f 0x18a066c2c90365 0x54c0b18009003a) (w 0x99c02282470c82 0x10fc22c8214803b 0x91a070c50f08e2 0x1406c40e382a6))) (q (q (w 0x14ac15841b38006 0x1a0c350421584fa 0x54c08c42398232 0x38a141c60b0d0e) (w 0x1406f40e384ce 0xd1430742b18006 0xd040c242b384de 0xb461cd8670830b)) (q (w 0x35c16385d70011 0x1bc023801d0be6 0x109c1458119019e 0xf641ed804d00a6) (w 0x4442a3848f06ea 0x7d40fb854d0806 0x142419d820d0422 0x13bc2d583ed0a0a)))))) (q (q (q (q (q (w 0x55408c401d864e 0x14041ac85750c86 0xb240ec838d071e 0x22a023c2910a0a) (w 0x11c28185d100ee 0x154c1a78351058e 0x11cc23b804d097e 0x7414083d5013a)) (q (w 0x13841f685050b56 0xcec12f825d04b2 0x13bc19384e90a12 0x13404e401d849a) (w 0x5bc10680bd00d2 0xffc19a81750756 0x19942b681190ba2 0x14142d583d70bd2))) (q (q (w 0x93400e84d907da 0x13bc19384e9004e 0xd440238502803b 0x12fc19d84b90ab6) (w 0x9fc23b855308e6 0x140c0558664808f 0xf5c08c85d104d2 0x16ac023850909b2)) (q (w 0xfb423a85050b16 0x13bc193801d04fe 0x13341f680b8803b 0x64c0cd81990a06) (w 0x7627484ef003a 0x11e00480d70505 0x100c09d801105fe 0x30c060809f0a9a)))) (q (q (q (w 0x28c1138209040e 0x761938027003a 0x141a037c05d0515 0x834292401d803a) (w 0x16a433d81470236 0xfa428281c70d12 0x95a03bc0a3049a 0x1a24045c26904ce)) (q (w 0x46c106827b028e 0x71c2d4867b0cc6 0x28c1f883e90a0a 0x27e1f48504813b) (w 0x76a03bc0770139 0x88c00f409d85de 0x2406a8256803f 0x22c122856f013a))) (q (q (w 0x71c2d48663025e 0x28c1f883e90a0a 0x66c0cc8503099a 0xfac27780770326) (w 0x1b0c348835680ef 0xcec1f9405d80ba 0x2760e386628117 0x7600e807709d1)) (q (w 0x4641ff83ab0d69 0x14142d583d70cca 0x1de26c804d07da 0x16ac1eb861f0231) (w 0xfb407085050a06 0x142426c80770a62 0x13bc274824d04aa 0x9fc107827c80ef))))) (q (q (q (q (w 0x7e404d8471084e 0x34c0bd842f0a2e 0x119c23881f28137 0x26c298843d0a1e) (w 0x13bc069832700ee 0x13a427c850703de 0xb2a03bc027003a 0x19ea04dc0a3064e)) (q (w 0x141a055c21f037e 0x1de00e80770136 0x26e30683970071 0x3409285010232) (w 0x7c4106821b0412 0x8ea006c3e90a0a 0x46205cc17f0b46 0xae41cb8325003e))) (q (q (w 0x52428083590aea 0x147c23280b9028e 0x2ac006828108e2 0x94412683e90a0a) (w 0x14240698071049e 0x36051831904aa 0x140c1f4805d0a09 0xc6400681930336)) (q (w 0x93405180710a12 0x9c27c825509d2 0x3600e80770aca 0x464282809b0a01) (w 0x88c10f83e90052 0x7e0f8852f041a 0x15f428286c300dd 0x7c0c9819b0a06)))) (q (q (q (w 0x28c03885090632 0x3427c83e90116 0x7403b856509d2 0x5541ca8176801b) (w 0xdd4170401d808a 0xe5c1558388803f 0xa61598155004f 0x1760a1813706cd)) (q (w 0x140a037c6130139 0x3ca038c501071e 0x14fa03bc27302e2 0x2161e383c9010a) (w 0xae204dc49d0231 0x5242ea409d8b92 0x2f60b181188173 0x30e19e84550c91))) (q (q (w 0x30618683030181 0x33e27c85330a01 0x38627683eb09f9 0x4de122856f01b1) (w 0x141a0edc6110b9d 0x13f20f7c4d7063a 0x7bc1a741f1863a 0x7d6110862483e7)) (q (w 0x7e631881690709 0x83e26d831d0a19 0x14220f8c1f109a9 0x86e1a782118676) (w 0x86c0f9833b041d 0x1424038840e8437 0x88e15e8346843f 0x95e05280a70011))))))) (q (q (q (q (q (q (w 0x13f428680c909c9 0x27e04f85068193 0x40412cc0d309f1 0x9ee1b983a284e7) (w 0x8a141c53b0301 0x1a603180690536 0x38a0a2c145053d 0xddc0ed40e381ae)) (q (w 0xa6071802883b7 0x61200ec1ab0039 0x99c00e4185844a 0xa4614b85a6803b) (w 0xfba08ac1150309 0xa1c16d41858356 0xa6e0b48118852f 0xa5214fc1c50011))) (q (q (w 0x163431642b98256 0xb2e2328485046e 0x192216dc4430ce5 0x13e26f84cb009e) (w 0x1a52174c66d0315 0x53408c42ed838a 0xc560e4869485df 0x3a603580e900cd)) (q (w 0xc6612382690471 0x46408f81890bf1 0x92c1328269005e 0x6260e381570d12) (w 0x8e618c81530471 0x92c12281470b29 0xc7617183ca8633 0x11c21a0c0a50891)))) (q (q (q (w 0x42c05f42cb8596 0xd5e0f18638817f 0x20e04080830799 0x8da1c2c4a9068d) (w 0x11dc234827d0a4e 0x64409e82ee871f 0xf7418e418f831e 0x51c346840a863b)) (q (w 0x137423584f28747 0xaa21eac4f709e2 0x34c19742a9856e 0xfa614b822287bb) (w 0x7540fb807308bd 0x145c11b8133033a 0x110c218860504fa 0x95410f84c508f2))) (q (q (w 0x1ce284850301a6 0x4ce35680990a25 0x6761428287068d 0x9540eac3f30a0d) (w 0x18141958472850b 0xcd42e2828487d7 0xd1c25b828487df 0xfbe19a83ef057a)) (q (w 0xe41ac82c10709 0xfde15e8480870b 0x88a1f7c38507dd 0x1422111c5c5096e) (w 0xee403943ef87de 0x1ce1c283ef066a 0x1a9a1f7c07f08f9 0x1b2205c43d08ce))))) (q (q (q (q (w 0xf1a036c2bd0586 0x125a161c3ff06ba 0x1cc18983350656 0x10de1fc83c680e7) (w 0x14c2039c0730a11 0x46421781a50982 0x28c09586a5071e 0x10d426b800d0156)) (q (w 0x141c270856704a6 0x9f221cc0d3066a 0x82c10683c10596 0x1a9409586510572) (w 0x10d426b800d0146 0x141c270856704a6 0x17b420c42cb81a6 0x82c1e086b30a82))) (q (q (w 0x1a9409582b90232 0xae600680ab0146 0xb2e19a84390595 0xb7424d82db0621) (w 0xb6e069855d069e 0x3415c83710b01 0xb8414682db03de 0x1cc16583350ace)) (q (w 0xb042f5834885b7 0x153a01cc03906b2 0x321b8c30d07de 0x8b40b585410316) (w 0xbcc32b81e504e2 0x2141af835d0622 0xb0e1618310810b 0x12841a886b70935)))) (q (q (q (w 0x934138816b00da 0xb0c17983490cae 0x21424a82270212 0x16b41ff833506de) (w 0x15b41b8820d07ae 0x10b41c5406d8466 0x7c03643ef8a56 0x1cc16d83d707fe)) (q (w 0x1b60698236803f 0x16041a7855509d1 0x141c28184d7043a 0x6fc269828085b7) (w 0xf2c1b481350232 0xebc0c9841102de 0x159a216c4c90b12 0x11e414e842d05b6))) (q (q (w 0xc94189834f0936 0xc0c16582e1068a 0xcd4039801f060a 0x1b42c6832e853b) (w 0x121424d843101a6 0x934189834f0922 0xa741eb82f70cae 0xb8419a8073003e)) (q (w 0x7c14e832300e6 0x1b62238508803f 0x13a039c1470505 0x13e27f84df090e) (w 0x138214ec33f09c1 0x156435542cb8c92 0xc8e038840885b7 0x67417b85c50659)))))) (q (q (q (q (q (w 0xcfe0e082ee865b 0x394076847b048e 0x16c41b984f9085b 0x44c13d443187d2) (w 0x1afc0df823084f7 0xf2c13d842d01c2 0xfdc14582f305fa 0x67421881070352)) (q (w 0x10b60be8622833b 0xeca0cec01f0339 0x6be0d783f7098e 0x7c27c861b0acd) (w 0xd2c11180e501da 0xaf42e2819c8863 0x10c41a582f7068e 0x236046845a833b))) (q (q (w 0xec29a828f0035 0x60c0d7811b0492 0x16242d8819306e6 0xcd427c808d09d2) (w 0x16c27483870626 0x41c05d80b1033a 0xbdc1a382bd065a 0x3b4154801f0862)) (q (w 0x6e1a580eb01ca 0x91202dc01f09f1 0x1a6a046c247067e 0x28c00485a502ae) (w 0x4a410585f9014a 0x16c2b381c70256 0x15a058c3e90b8a 0x3540044057825a)))) (q (q (q (w 0xf2a06ac0d70177 0x19dc11e800905ca 0x14dc08c81210c8a 0x354216826704c6) (w 0x10b413385b90ce2 0x2c40d4805701aa 0x1ca058c34b00b6 0x93418c8689018e)) (q (w 0xe1c26681d50332 0x13a42b38509038e 0xcd427c83e90b8a 0x88a039c0b1003e) (w 0x1262075c5c50992 0x29c2d440ed8a6a 0xd405d419d825e 0x18a0d4c6890c36))) (q (q (w 0x12ec33f81ad0282 0x3c4133824b0232 0x6740d480e704c6 0x6c1a58567038e) (w 0x3ac02d80730162 0x5f405d842c8037 0x49418685a880c7 0x14dc08c80738d62)) (q (w 0x6740d4826304ce 0x7c1a584f90ace 0x67c151814a8163 0xa041bf838104ba) (w 0x127c25f81d704fa 0x126c248849308f2 0x13bc26b8213069e 0x142428080710a06))))) (q (q (q (q (w 0xddc17781908177 0x4b418883690026 0x21c00440eb851e 0xf04330830f02ae) (w 0xddc2d6840506d2 0x3bc13381190242 0x1874075806301ce 0x14040388380810f)) (q (w 0x122425180e78a12 0x90c0638147065e 0x462075c355048a 0x16b4075826304ce) (w 0x21c16e83c5077e 0x4842ce4087866a 0x53434480ba81d7 0x1874075811904ce))) (q (q (w 0xc4c1938303060a 0x13e40bc8355010e 0x4b41b54087866a 0x43c08c40bb851e) (w 0x190c05d806304ce 0x6c00f84f9010e 0x122a043c34b0162 0x140c27784d70bde)) (q (w 0x11cc25f81d881df 0x135c077848b0636 0x1424038850309de 0x52e18980ee81e3) (w 0x2a41e283c10586 0x6a406a8641048a 0x140c06680f082fb 0x3361f8850900e2)))) (q (q (q (w 0x7c27c80f1833a 0xcd41dc800d09d2 0x13a40be819d0296 0x2c404384f9001a) (w 0xcd400f801b0696 0x1a7c092820482fb 0x34066419f838e 0x13e40cf84e90772)) (q (w 0x3ba066c335003e 0x13a40668313064e 0x99c1318119033e 0x6c1a584f902fa) (w 0x21c0588335003e 0x3be16d84ce819b 0x4620bec19d0351 0x35407641af81c6))) (q (q (w 0x13e41dc80f083ab 0x6bc0ea84e9066a 0x13e4321800d03b6 0xc1421b836481e3) (w 0x21c06680f10606 0x6c1a5801f0162 0xbcc17e86b08037 0x6e1c2801a810f)) (q (w 0xbf430e85ad0d45 0x84c35b40b185e6 0x195c26a849b049a 0xc4c17b8327069e) (w 0xdc404240cd866a 0x3342b685ad07fe 0x1852042c3d709da 0xd1417080cd8c02))))))))) (q (q (q (q (q (q (q (q (w 0x6c07083d7010a 0x19dc29a401f803e 0xe601c801a810b 0x38628a83830d81) (w 0x16b2058c2f70161 0x3ac27483d70296 0x46418085ad060a 0x10541328269057a)) (q (w 0xcd405886570692 0x5bc32340b187ae 0x464134814d0cca 0xc9c26c800d0b5a) (w 0x159c1eb801f0162 0xc0c2a7401f8036 0xf5c1a280cc8163 0x6c2b3801f05c2))) (q (q (w 0x186c01a8688803f 0xdf43608118819b 0xc5400440f1834a 0x3403e85f50462) (w 0xebc0ce837301e2 0xb0415e81c707ee 0x62412b85a881e3 0x104c039414b8256)) (q (w 0x1ce0e3856f0bea 0x3620c4c1c70b25 0x1cc0768189014a 0x67415c814b00fa) (w 0x3c404383490582 0x16c043801b0692 0x342d24073803e 0x334094868b02ba)))) (q (q (q (w 0x1cc13581a90d12 0x7c00d805b038e 0x48c070823080e7 0x29c34585a900de) (w 0xe413581a90d12 0x7c00d807300b6 0x9a40cf81188073 0x67400480cd04ca)) (q (w 0x16c1eb86b105ca 0x6e00d801f0072 0x464341865f040d 0x47c3308208803f) (w 0x1a4c226401f803e 0x16e22181008073 0x1aa2037c3d90b59 0x11fa039c1010a2e))) (q (q (w 0x8b203ec3170636 0x1184201408783d2 0x11408440a58442 0xad416a40cd80ce) (w 0x38604a842881b3 0x3b6110846107e9 0x16ea035c0cd00d5 0xe22066c30102de)) (q (w 0x1c1a140f1857e 0x78405a808e8247 0xb407c80f705f6 0x35c0038247048a) (w 0x4a612f86aa805b 0x178a0a5c0590959 0x79420d415d80aa 0xaaa0c4c3e30806))))) (q (q (q (q (w 0x69432d419f856e 0x89408f86668353 0xe342ba807083ab 0x13141d180e683af) (w 0x7862848071094e 0x77e0f581df0795 0x14aa0f5c0cb0c31 0x31c046422388e2)) (q (w 0x9fc0fb824d0202 0x23623c84430502 0x21e1ff80870809 0xd42124c49d0351) (w 0x18a40e7424b859e 0xd6431f425d87ea 0x64402a81b484bf 0x6d60ab80558cee))) (q (q (w 0x3aa154c62b0809 0x13ea155c5cb0612 0x26402d42b781a6 0xae604084e280b7) (w 0x9740da816b0c99 0xaac01780130d7e 0x80c0ff81bd038e 0x19407281088027)) (q (w 0x5bc0b68247083a 0x6f4134806b017a 0x6d61bb82a881cb 0xb0613f855907a1) (w 0x3c2053c0a7053d 0xd6c32c40f1856a 0x73a161c203038e 0xe441c482a7096a)))) (q (q (q (w 0x7fc05382c302b6 0x7fc0e381bd04ba 0xb3e17a82e68587 0x13a405382030899) (w 0x55c009858285b7 0xaac11c4013814e 0x4c05382db047e 0xd14016401389d2)) (q (w 0x35c11c85cb0c02 0x195c1fc8368805b 0x35e30083090512 0x6f41cf85cb0231) (w 0x101420183e10376 0x80c053802d01ae 0x3920ddc41d03fe 0x28c0de8119028a))) (q (q (w 0x172c08c81770362 0xbc0158349057a 0x10141f08003048e 0x80c06b84030822) (w 0x4c0bc802d0376 0x29c0de81ff0586 0x6ee2e5823881cb 0xb406b80e50482)) (q (w 0x5da016c0a70406 0xc1c20140d782a6 0x6f40ff81b481cb 0xdaa11cc1c7005a) (w 0x1b42a84241861e 0x10fc2c5838a8557 0x140c284810100e2 0xdb40498247018e)))))) (q (q (q (q (q (w 0x8e408c82a902a6 0xb0c05381bd038e 0x8e6016801303fe 0x162c20483a70a15) (w 0xaf621e843f097e 0x13ac1c383cf01fe 0x514183806b0806 0xddc08c800d0d76)) (q (w 0x139c1b681790126 0xdc1c4838d0756 0x17dc12380c7005e 0xb4154823902b6) (w 0x29c00181bd038e 0xb6161801303fe 0x140c27081290a11 0xbc41678402806f))) (q (q (w 0x13ac1c382aa81ff 0x5ac0b88109001e 0xa2416a85cb0232 0x340dd83e5050e) (w 0xb411f80930806 0x29c161801302f2 0x1382007c1bd03fe 0x24c00783130a42)) (q (w 0x9ac0da8686801f 0x8f411f81bd001e 0x3e0e381ff005a 0x140c284819b0581) (w 0xb614c80d88027 0x29e123846f06cd 0xe001803f00d1 0xfe112837b0551)))) (q (q (q (w 0x91c0e381bd0136 0x29a018c031005e 0x54c0b5816f075a 0xec11f80d68137) (w 0xb5c325839d0086 0xa4404d81090006 0x6bc08c81530062 0xfc12e822703fa)) (q (w 0x46406681bd038e 0xc60e381bd007e 0x55c00f812b0071 0x1a74104401f801e) (w 0x1a5a01dc00f037a 0xee007803b03fa 0x66c284862f09c1 0x3fc18883130a06))) (q (q (w 0x71c00781c509d2 0x71c0fe82a906c2 0x7c01d80e3037a 0xeec14e403f8062) (w 0x1414284806d0026 0x13a410a8471090a 0x38c01f8209041a 0x71c018801f0076)) (q (w 0xecc250401f801e 0x10342844031858e 0x15a414986088077 0xfd4194822c807f) (w 0x45c0c283d9096e 0xd342cf409b8226 0xba2053c50909ce 0xcc206cc119023e))))) (q (q (q (q (w 0x34c298843d0af2 0x3e007820881ff 0x9f4238850f0205 0x3e0078204823f) (w 0xa094c3d7078d 0x99408c40038226 0x42c062415784d2 0x55e0ab841a818b)) (q (w 0x33a0adc02f0005 0x147c08182b70336 0x6dc20040cf8a1e 0x10f423382370a12) (w 0x13e42c280d30a62 0xa8c000417989ce 0x1484198800b012a 0x138416581eb0196))) (q (q (w 0xfc41dc850109ae 0x1244242849b0886 0xc841c44001869e 0x54429c81a50766) (w 0xc74145400b872a 0x57c33b83990a6a 0xec413d828d051e 0xdcc0d3857f0242)) (q (w 0x954205853082bf 0x36c01580fa830b 0x1dc07a40db81be 0x142414284f880ef) (w 0x17ac10885eb08a6 0x6ee0e38566836b 0x6d625881b508a6 0xa3c1b580190621)))) (q (q (q (w 0x18ec09f8084837b 0x14a418840858242 0xe8414583c3051a 0xfe418841c58036) (w 0xf0c20141ff878e 0x8b410ac1ff0606 0x71c05481db06ca 0xaf408140a98396)) (q (w 0x35c1c384eb071a 0x29a06bc0c702b6 0x6c40328501058e 0x91c15c80d70326) (w 0x13a428184e702a6 0x93400940a78212 0xe427480a701af 0xf3c1b6836f06c2))) (q (q (w 0xc2c1e38129010e 0x27402180a9060a 0x8c29a828b035e 0x6ec0ed85e70232) (w 0x2fa021c1c7036a 0xbfc0ae809d8042 0xd9429a830f035e 0x46419385e7001a)) (q (w 0x8406240a783b6 0x340d7815d05fe 0x29c1fd80090232 0xc9c2f381cb078e) (w 0x272010c04303b6 0x14d40d7815d0122 0xc9c08c8021061a 0x340da81db0bce))))))) (q (q (q (q (q (q (w 0x5bc32d40218086 0x3042ee8269083a 0x574048810b045e 0x6d400d81af0072) (w 0x10c29a8119001a 0x10c00680850042 0x159c10682148043 0x3e2021c1b703f6)) (q (w 0x1384063804504ce 0x14f40f58101070e 0x2640218463085e 0x46c1b281c70036) (w 0x135c0e384ef06d6 0x640e581b5011e 0xa3c1b581270232 0x8405d800d09d2))) (q (q (w 0xcbc2b083228033 0xdbc010c5090676 0x31c1e483cf0ae6 0xb7418583650cba) (w 0x1a0420e4043879a 0x55412f408584d2 0x2141f380430b2e 0xdac09d81190cba)) (q (w 0xf341e4830b06ca 0x660da801b0032 0x68c0b782d90589 0x194c0a7802b0bc2) (w 0xae158845101be 0xf3c16e82590041 0xd941b783c90ae6 0x8600c83cd0616)))) (q (q (q (w 0x6841c3852d009d 0x44047806b01f2 0x2400684e9002e 0x51c0a8816302ca) (w 0xf4c15a82bb054e 0x15cc16e802103f2 0xf241fd82070056 0x6d42f3828b061a)) (q (w 0xd9409d811906de 0xf34172830b06d6 0x8c2008c01b0032 0x159c2b48207001a) (w 0xc2c1b2836b0276 0x461e68011061a 0x3ec01780670219 0x139c1f9401781f2))) (q (q (w 0x142400b80c900da 0x6c0b781750756 0x3440644017801a 0xfac27c402189ce) (w 0x5dc015c5090326 0x6c00b80f9006a 0x10d200bc0210082 0x142428384d70676)) (q (w 0xc0c2018017049a 0x240da808f028a 0x49408c812f03fa 0xdac095800d083e) (w 0xc2c1b282e5039a 0x16d400c8011036e 0x7341b581250232 0x6c172830b083e))))) (q (q (q (q (w 0x71200bc0110032 0xe7c1cb82950406 0x10d2010c1130736 0x141c27084d7067a) (w 0x5ac2b18035801a 0x1074126826f02ca 0x8600d83d70042 0xdac1fd830f0411)) (q (w 0xd84202404186ce 0x7fc1b24043860a 0x80c0fe8043009f 0x822020c3c70082) (w 0x46402e81250482 0x6d402083e70042 0x8600b83c70022 0x106069855f0a61))) (q (q (w 0xf1c01083d70acd 0x148c11a405d802e 0x16142a1406789f2 0x52a047c4f901a6) (w 0x12c03b80f9020e 0x4c400d822d011e 0x54412f4091841a 0x10e0488042813b)) (q (w 0x19c048c58509f1 0x1840a380f309ce 0x68c162818b058e 0x19ac21180590092) (w 0x135a024c2ad0036 0x34c1ea808f0426 0x3e2030c4e709f2 0x13a4030804b01ae)))) (q (q (q (w 0x12600d8049001a 0xe1c14180ff0d51 0x8c03584e709d6 0x34274805f01f2) (w 0xaec0a3816302ca 0x97c04e82a1005a 0xd9c1b7804903f2 0x464145804f0086)) (q (w 0x1742ee81db0bce 0x1c041807b00fe 0xf3c010864f000a 0x440db8017078e) (w 0x460da801b0032 0x5e29886a90205 0x173200cc5850081 0xe942814021826a))) (q (q (w 0x8e27c85010a12 0x642016c02f01bd 0xab2017c423029e 0x12fc01d40418066) (w 0x1c02c403b887a 0x2342594005800a 0x14240eb85030752 0x64c0e384a109de)) (q (w 0x196c0d481190346 0x441e081570232 0xd6400840438036 0x12440ec85be8093) (w 0xb2421e850f097e 0x2642f98101059a 0x75c28184d70676 0xfc41dc84ef0a12)))))) (q (q (q (q (q (w 0x12c11683f48097 0x31c0dd8043001a 0xf040ab81c7048e 0x159a021c01b0022) (w 0x474175404b8ce2 0x12ac25e83510b7e 0xcec252849f0aa6 0x1424281807101ce)) (q (w 0x12c2b383f10772 0x51c0aa8169017a 0x71c08c83550086 0x6c00883c102ae) (w 0x62fe80008087 0x13e273822d0ace 0xb1419283ff0acd 0xd7c004815d05b2))) (q (q (w 0x12b40c58041002a 0x71c0e5804f001a 0x5cc0b88279047a 0x99c00d83c102ae) (w 0x12c00881190086 0x55c0b98279038e 0x10c133801b0782 0x441ac80110232)) (q (w 0xe1c2758282802b 0x51c0b380bd00d2 0x9342b7824300be 0x42400083cf0026) (w 0x31c00684e9045a 0x6c04284e70092 0x46400a865d0366 0xf3c01d81028027)))) (q (q (q (w 0x12b4172804d0796 0xa4c1218009049a 0x139c0638013029a 0x19740d9801b010a) (w 0x21a009c119002a 0xa5c00680bd0b7a 0x33404d82490486 0x78201dc49d06de)) (q (w 0xc4404981010886 0xd5420183cf077e 0x124424f80e68083 0x180416282c706a6) (w 0x3411680410626 0x51c0a6816902ce 0x3541568243051e 0xec00980e304ce))) (q (q (w 0x21432e80c706aa 0x12400d8119002a 0x140a009c5670022 0x10d407785070972) (w 0x140428484d700da 0x139c01f800d09d2 0x1974009819d01aa 0x6c08c8015010a)) (q (w 0x26413940138092 0x174a00ac4ef09ae 0x159c01dc5e902e6 0x13e201fc01b0232) (w 0xd4424980418656 0xc601885090676 0x1e407b81230011 0x180a021c107008a))))) (q (q (q (q (w 0x11cc21e85c103ee 0x13bc27c804109c2 0xc402b80430a12 0x10c0bc40318056) (w 0xac018866b025a 0x106026800d0036 0x10f425f840f0a11 0x139c00b84f90b0a)) (q (w 0x2d420285668087 0x10c07c80f70166 0x13402080050bc2 0x5d4335818d06be) (w 0x6c018838d0536 0x4c006803f0056 0x1da002c0110232 0x28405780ad0bc2))) (q (q (w 0x15341ff83bf0622 0x4c008801b064e 0xd7c1b18567001a 0x140b282750316) (w 0x4408c803f0056 0x4ca002c00d0026 0x96427c84d704aa 0x14284803189de)) (q (w 0x1792002c03f0026 0x138201fc6bf0d66 0x10e01a804184a6 0x1d424f821d0445) (w 0x9bc281841d071a 0x14042748043020a 0x16941aa8359007e 0xec283801b0076)))) (q (q (q (w 0xee26b84f90036 0x13a201fc6170a0d 0x64c02680230aee 0xcec01f83eb030a) (w 0xfe284835909f2 0x142427c82550115 0x13e201dc03b007e 0xc4405b80f90032)) (q (w 0x51c0b38165051e 0xac33b818b0012 0x724026802d082e 0x194401783c1078a) (w 0xd64359812b0ad2 0xec051800d0036 0x4408c8013000a 0x4e18f806e800b))) (q (q (w 0x33c02680e9070d 0x934138827d08e2 0xe8420b841b057e 0x7bc1a940198046) (w 0x93413e84770aa6 0x9ec1da841b058e 0x8940a181410032 0xf0406c84e9041a)) (q (w 0x8410585a90412 0x12409281130036 0x6600285c30022 0xfbc26b821d0a0d) (w 0x8c20b838d0a06 0x8142fc84e90782 0xdcc09f81430cee 0x95c2e5836906da)))))))) (q (q (q (q (q (q (q (w 0x49400c8307061e 0x124002801b0b86 0x144424540198022 0x13bc28184d7002a) (w 0xc1420240158032 0xb61bb802181d6 0x13a4017c66f0ace 0x640248005002a)) (q (w 0x54017800c802b 0x5600c8049000a 0x47a017c0190acd 0x83422780c700da) (w 0x63c02683770af6 0xf0400a8121005a 0x1407583050b5a 0x78201dc011005e))) (q (q (w 0x18c126827d08f2 0x15ec10683550076 0xc142d683c1079e 0x1a3c00a802d01d6) (w 0x14090802f06ee 0x39a016c0110092 0xbe2f48247028e 0x9341358211043d)) (q (w 0x40427080c7005e 0x143c24f84bf03d6 0x26423884730ace 0x6c27784d70916) (w 0xb400684e90a06 0x1240088355002a 0x4c2b340118032 0x13340d683b50bfe)))) (q (q (q (w 0x135c04c82130a36 0x57c00684e909de 0x12400c801106e6 0xc341e54005800a) (w 0x6fc1be856903d2 0x2c40c44011800a 0x4e002801b06ae 0x159a00ac3db0acd)) (q (w 0x8a42b340198882 0x1400a80050032 0x1417281c2805b 0x5c07e832e805f) (w 0x11c4287848500e6 0x8340f2827d026e 0xf2c16e83030806 0x139c00283db005e))) (q (q (w 0x16ca00bc5670026 0x77420180010606 0x141ed802d002e 0x62b3801309ce) (w 0x93404881c1026d 0xf6c01780130002 0x19d2000c0050ace 0x64018401387be)) (q (w 0x6c00080130a12 0x140ee81c103c6 0x6606d80f4802f 0x1234277805b09ad) (w 0x84430e82dd065e 0x100c1148245018e 0x159c30e830307b6 0x6c009801704c6))))) (q (q (q (q (w 0x100a016c0050002 0x14242b380310456 0x5c08b83cb0606 0x14000801b0026) (w 0x60028015005a 0xc3410381e502f9 0x4e0028001037e 0x8c2ff802b0769)) (q (w 0x441ac835f09d2 0x79420d820b05c6 0x81c0f483c90036 0x1400081bf061a) (w 0x4c00c810d0026 0x7940f382e50156 0x40df830d040e 0xd2009c01b000a))) (q (q (w 0xc0c24a801100da 0x4c00d81e90836 0x6fc186820703ca 0x1ca008c0050002) (w 0x86c00c849b0886 0x32c0444013821a 0xd3c26881f1041e 0x1cc21e850f0922)) (q (w 0x12440f9401589ce 0x31c10881010a1e 0x4c00a803d01f2 0x81c2ef809304ae) (w 0x7a40f683df062a 0x440ef83cb0bb2 0x1400081bf0156 0x56402a40018036)))) (q (q (q (w 0x46019819e800b 0x6c2009c19f0711 0x16ea00ac16d00ca 0x141200bc671057e) (w 0x61c07840018002 0x661c980170602 0x1f200dc1dd0ad1 0xff4188402381c2)) (q (w 0xce42b5402b86ba 0x1804312402d866e 0xc61dc81d0805f 0x11ba01ac3b906b5) (w 0xee42fd403b8772 0xfe1dc809e807b 0xeda021c3b90d09 0x412022c37905a6))) (q (q (w 0x1161cd804505c2 0x73c2e881e90231 0x11b2024c1a7034a 0x96c219404b812a) (w 0x25c2108633084a 0x92a027c219042e 0xce403e40558a32 0x3b202bc35306a2)) (q (w 0xd1401740598256 0x1742017c26d0c4e 0x73a02dc0170c02 0x16a00bc0170c02) (w 0x8202ec01703d2 0x91a010c13d027e 0xd202fc16302d6 0x18041b483650032)))))) (q (q (q (q (q (w 0xdbc0008049060a 0x90400d86508033 0x1412b401b8256 0x75402c8118800b) (w 0xfb401f84ef0032 0x13ba005c00b0002 0xd41f6803f0a96 0x1682005c0010016)) (q (w 0x9dc20c856304d2 0x66095866b0a82 0x171c27c8039053d 0x64284821100e2) (w 0x19442b4820d07f6 0x152400d82410232 0xd405d85e7021e 0xfb4277812b007e))) (q (q (w 0x83402a40198002 0x107426686510422 0x64c0b581a304ae 0x158c1c480110066) (w 0x4ac0a8866b0b06 0x194401080048023 0x64008869f0d7e 0xfb401f84ef0256)) (q (w 0x1600585030002 0x161c2808147004d 0x1ec05c823b0232 0x6dc0ee80070102) (w 0x13e41058209007a 0x183400380128017 0xbc08c8031072e 0x176a003c00103fa)))) (q (q (q (w 0xe5c3068389066a 0x1c10382210232 0x5fc0a381490a02 0x1194242800b0236) (w 0x86414084710a3e 0x142431b8111022a 0x10412a8251049e 0x9641f684ef007e)) (q (w 0x400684d709f2 0xb2003c00509d2 0xef428183dd059a 0x119408c8237019a) (w 0x9fc29784710442 0x13bc09282c7007e 0x16ec281401187da 0x372009c1930336))) (q (q (w 0x44238820b08ca 0x15c163801304fe 0x1c1c784830aa6 0x25402584270842) (w 0xfb4277803f0126 0x3426b84f904b2 0x13a402880530002 0x8342954011800a)) (q (w 0x1a6405285030d72 0x10f4233800b060e 0x454020850f08e2 0x10bc0bd82550a12) (w 0xfb427780110202 0x3427c8259007e 0x2e000800509d2 0xf841ba82b30515))))) (q (q (q (q (w 0x7d420184050232 0xa9200cc3070402 0xf7419980b90672 0x112c21382df0372) (w 0x4540058019000e 0x5ec02082550a12 0x10f421784670af2 0xfc02880110202)) (q (w 0x13e412c83ed09de 0x1e00284e90002 0x4c21582c700ad 0x1ae2005c197032a) (w 0x104284820d005e 0x9fc30282810236 0x124431a800b0306 0x10fc287845908e2))) (q (q (w 0xfc27780070a62 0x13a400084f907da 0x1e002800d09ae 0x584203804f04c1) (w 0x1a0c012801f012a 0x49400485df0a8e 0x3c176811b025e 0x93410682170432)) (q (w 0x3426b827f0502 0x1427480070466 0x1a1c14780d48023 0x89414d84e10622) (w 0x16c06182f505f2 0x1a6402e80170ce2 0x133428182c70bfe 0x64c0cc819b0026)))) (q (q (q (w 0x3c11286868033 0x604063811b028e 0x147c08182cb0306 0x6400884710a1e) (w 0x1c002800d09d2 0xb74108832e8023 0xd41b7802b0052 0x7f4147836b06d2)) (q (w 0x1a1c12180c701aa 0x6bc12b82670002 0x6611082250232 0xdac1a0828f0011) (w 0x5540bf80350236 0x40d78019028e 0x464242851f09d2 0x8a00dc221044a))) (q (q (w 0xd441988101055e 0x143c19e80cb069e 0x11dc2a98471090a 0x3540a38686803f) (w 0x46c097812502fe 0x147c274801b001e 0x89414d80188037 0x140c0e980170ce2)) (q (w 0x6c0c9819b0016 0x12142a9801f09c2 0x3426b847108ee 0x440288053000e) (w 0x352005c00509d2 0x10c17c8457037a 0x17fc338805b006a 0x4c281801d008a))))))) (q (q (q (w 0xa0429581190326 0x410682250442 0x13a40088387000e 0x11a009c00b000a) (w 0x3c176812f024a 0x52009c0070026 0xec2f381390cd2 0x5bc0d5805f006e)) (q (w 0x13a4000800302d6 0x140068109000e 0x1a5c2cc80e48007 0x4bc09280090006) (w 0x134003800f05da 0x142748011070e 0x140a001c0130016 0x4640c9806d05a2))) (q (w 0x884140827d0a56 0x4c001820d044a 0xfc00284e90016 0xfb427740038002) (w 0x10006 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok1959329 : (runProg 5 (evenMask 217) (s1959329,get4 s1959329 0) p1959329).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H4_R1.H3 := by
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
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
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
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
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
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
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2915 := (m.upC 56 0 [57, 58, 40] (by decide))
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
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h39 h59 h96 h97 h107 h111 h115 h125 h128
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u43 := (R u107 Z2170 107)
  have u47 := (R u111 Z2382 111)
  have u51 := (R u115 Z2594 115)
  have u123 := (R u59 Z3018 59)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u59 Z3233 59) 63)
  have u61 := (R u63 (R u59 Z3237 59) 63)
  have u55 := (R u63 (R u59 Z3241 59) 63)
  have u31 := (R u63 (R u59 Z3243 59) 63)
  have u119 := (R u127 (R u111 Z3260 111) 127)
  have u95 := (R u127 (R u111 Z3262 111) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u112 := (R u127 (R u111 (R u107 Z2414 107) 111) 127)
  have u109 := (R u127 (R u111 (R u107 Z2420 107) 111) 127)
  have u103 := (R u127 (R u111 (R u107 Z2425 107) 111) 127)
  have u79 := (R u127 (R u111 (R u107 Z2427 107) 111) 127)
  have u15 := (R (R (R Z3969 u39 39) u79 79) u103 103)
  have u17 := (R (R Z3993 u39 39) u103 103)
  have u81 := (R (R Z3994 u39 39) u103 103)
  have u32 := (R (R (R Z4067 u39 39) u96 96) u103 103)
  have u33 := (R (R Z4079 u39 39) u103 103)
  have u45 := (R (R (R Z4104 u39 39) u103 103) u109 109)
  have u48 := (R (R (R Z4105 u39 39) u103 103) u112 112)
  have u50 := (R (R Z4106 u39 39) u103 103)
  have u114 := (R (R Z4107 u39 39) u103 103)
  have u16 := (R u48 (R u32 (R u15 Z787 15) 32) 48)
  have good : Claims4 f s1959329 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z1375,(R (R Z3119 u123 123) u128 128),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,⟨(R u65 Z449 65),(R (R u32 (R (R Z1631 u16 16) u31 31) 32) u64 64),Z3668,(R u65 Z449 65)⟩,⟨(R (R (R (R u15 Z747 15) u16 16) u31 31) u47 47),Z2166,(R (R Z4109 u39 39) u103 103),(R (R (R (R u15 Z747 15) u16 16) u31 31) u47 47)⟩,⟨(R (R Z1153 u31 31) u55 55),(R (R Z2722 u55 55) u61 61),(R (R Z1153 u31 31) u55 55),(R (R Z1153 u31 31) u55 55)⟩⟩,⟨⟨(R Z190 u66 66),Z1424,Z3317,(R Z190 u66 66)⟩,⟨(R u107 Z542 107),Z1852,Z3803,(R u107 Z542 107)⟩,⟨(R u115 Z950 115),(R u107 Z2253 107),(R u115 Z950 115),(R u115 Z950 115)⟩,⟨(R u32 Z1202 32),(R Z2802 u114 114),(R u32 Z1202 32),(R u32 Z1202 32)⟩⟩,⟨⟨Z281,Z1490,Z3465,Z281⟩,⟨Z614,(R u98 Z1948 98),Z3875,Z614⟩,⟨(R u82 Z1010 82),(R u48 Z2345 48),(R u82 Z1010 82),(R u82 Z1010 82)⟩,⟨Z1268,Z2947,Z1268,Z1268⟩⟩,⟨⟨Z388,Z1525,Z3560,Z388⟩,⟨(R Z694 u16 16),(R (R Z2088 u33 33) u43 43),(R (R Z3949 u39 39) u103 103),(R Z694 u16 16)⟩,⟨Z1076,(R u115 Z2630 115),Z1076,Z1076⟩,⟨(R u82 Z1322 82),Z3003,(R u82 Z1322 82),(R u82 Z1322 82)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R Z1392 u95 95) u123 123),(R (R Z3198 u61 61) u64 64),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨Z459,(R u98 Z1739 98),Z3738,Z459⟩,⟨(R (R (R Z826 u79 79) u96 96) u112 112),(R u107 Z2205 107),(R (R Z4113 u39 39) u103 103),(R (R (R Z826 u79 79) u96 96) u112 112)⟩,⟨(R Z1176 u95 95),(R (R Z2750 u119 119) u125 125),(R Z1176 u95 95),(R Z1176 u95 95)⟩⟩,⟨⟨(R u1 Z205 1),Z1436,Z3327,(R u1 Z205 1)⟩,⟨(R Z559 u79 79),(R (R (R Z1899 u97 97) u103 103) u109 109),Z3823,(R Z559 u79 79)⟩,⟨Z960,Z2265,Z960,Z960⟩,⟨Z1218,(R (R Z2883 u55 55) u64 64),Z1218,Z1218⟩⟩,⟨⟨Z289,(R Z1498 u125 125),Z3493,Z289⟩,⟨(R u15 Z621 15),(R u48 Z2025 48),Z3900,(R u15 Z621 15)⟩,⟨Z1038,(R (R Z2377 u109 109) u112 112),Z1038,Z1038⟩,⟨Z1277,(R (R Z2960 u123 123) u125 125),Z1277,Z1277⟩⟩,⟨⟨Z403,Z1535,Z3595,Z403⟩,⟨Z711,(R u34 Z2119 34),(R (R Z4022 u39 39) u103 103),Z711⟩,⟨(R u82 Z1109 82),(R (R (R u115 Z2645 115) u119 119) u123 123),(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨(R u82 Z1329 82),(R u63 (R u59 Z3019 59) 63),(R u82 Z1329 82),(R u82 Z1329 82)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u32 Z1399 32),Z3220,(R u65 Z117 65)⟩,⟨(R Z510 u66 66),(R u34 Z1810 34),Z3758,(R Z510 u66 66)⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R (R u107 Z2220 107) u123 123),(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨(R (R Z1181 u95 95) u119 119),Z2781,(R (R Z1181 u95 95) u119 119),(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨(R u65 Z232 65),(R Z1446 u96 96),Z3339,(R u65 Z232 65)⟩,⟨Z598,(R u34 Z1917 34),Z3831,Z598⟩,⟨(R Z964 u81 81),(R (R (R u45 Z2300 45) u47 47) u61 61),(R Z964 u81 81),(R Z964 u81 81)⟩,⟨(R Z1232 u96 96),(R (R Z2907 u119 119) u128 128),(R Z1232 u96 96),(R Z1232 u96 96)⟩⟩,⟨⟨(R u15 Z314 15),(R u32 Z1502 32),Z3505,(R u15 Z314 15)⟩,⟨(R u45 (R u15 Z633 15) 45),Z2053,Z3918,(R u45 (R u15 Z633 15) 45)⟩,⟨Z1053,(R (R u48 (R (R Z2459 u16 16) u47 47) 48) u64 64),Z1053,Z1053⟩,⟨(R Z1286 u81 81),Z2977,(R Z1286 u81 81),(R Z1286 u81 81)⟩⟩,⟨⟨(R u1 Z408 1),(R Z1547 u96 96),Z3614,(R u1 Z408 1)⟩,⟨Z717,(R u98 Z2145 98),Z4045,Z717⟩,⟨(R u82 Z1119 82),(R u115 Z2679 115),(R u82 Z1119 82),(R u82 Z1119 82)⟩,⟨Z1341,Z3071,Z1341,Z1341⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u32 Z1411 32),(R (R Z3225 u125 125) u128 128),(R u65 Z128 65)⟩,⟨(R u15 Z518 15),(R u98 Z1837 98),Z3763,(R u15 Z518 15)⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u48 Z2240 48),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨(R u32 Z1190 32),Z2793,(R u32 Z1190 32),(R u32 Z1190 32)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z1471 u31 31) u61 61),Z3456,(R u65 Z239 65)⟩,⟨Z608,(R u98 Z1937 98),Z3866,Z608⟩,⟨(R u82 Z999 82),(R u48 (R u45 Z2331 45) 48),(R u82 Z999 82),(R u82 Z999 82)⟩,⟨Z1254,Z2912,Z1254,Z1254⟩⟩,⟨⟨(R (R Z348 u79 79) u103 103),(R u32 Z1513 32),Z3540,(R (R Z348 u79 79) u103 103)⟩,⟨(R (R Z666 u79 79) u109 109),(R (R Z2061 u103 103) u112 112),Z3938,(R (R Z666 u79 79) u109 109)⟩,⟨Z1065,(R u115 Z2525 115),Z1065,Z1065⟩,⟨(R u18 Z1306 18),Z2994,(R u18 Z1306 18),(R u18 Z1306 18)⟩⟩,⟨⟨(R u65 Z437 65),(R Z1552 u96 96),Z3619,(R u65 Z437 65)⟩,⟨Z722,(R u98 Z2157 98),(R (R Z4053 u39 39) u103 103),Z722⟩,⟨Z1129,Z2690,Z1129,Z1129⟩,⟨(R u59 Z1357 59),Z3111,(R u59 Z1357 59),(R u59 Z1357 59)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1381,(R (R Z3120 u123 123) u128 128),(R u65 Z24 65)⟩,⟨(R u65 Z450 65),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z3697,(R u65 Z450 65)⟩,⟨(R (R (R (R u15 Z748 15) u16 16) u31 31) u47 47),(R u111 (R u107 Z2197 107) 111),(R (R Z4110 u39 39) u103 103),(R (R (R (R u15 Z748 15) u16 16) u31 31) u47 47)⟩,⟨(R (R Z1154 u31 31) u55 55),Z2733,(R (R Z1154 u31 31) u55 55),(R (R Z1154 u31 31) u55 55)⟩⟩,⟨⟨(R Z191 u66 66),Z1428,Z3318,(R Z191 u66 66)⟩,⟨(R u107 Z548 107),(R u45 Z1872 45),Z3806,(R u107 Z548 107)⟩,⟨Z951,(R u107 Z2257 107),Z951,Z951⟩,⟨Z1211,(R Z2804 u114 114),Z1211,Z1211⟩⟩,⟨⟨Z283,(R (R Z1495 u95 95) u125 125),Z3467,Z283⟩,⟨Z616,(R u98 Z1949 98),Z3878,Z616⟩,⟨(R u82 Z1011 82),Z2374,(R u82 Z1011 82),(R u82 Z1011 82)⟩,⟨Z1271,Z2948,Z1271,Z1271⟩⟩,⟨⟨Z400,Z1532,Z3578,Z400⟩,⟨(R Z695 u16 16),(R u107 Z2093 107),Z3957,(R Z695 u16 16)⟩,⟨(R u82 Z1103 82),(R u115 Z2636 115),(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨(R u82 Z1323 82),Z3004,(R u82 Z1323 82),(R u82 Z1323 82)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z1393 u95 95) u123 123),(R (R Z3199 u61 61) u64 64),(R u1 Z99 1)⟩,⟨(R Z483 u2 2),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z3739,(R Z483 u2 2)⟩,⟨(R (R (R Z827 u79 79) u96 96) u112 112),(R u111 (R u107 Z2207 107) 111),Z4164,(R (R (R Z827 u79 79) u96 96) u112 112)⟩,⟨(R (R Z1177 u95 95) u119 119),(R (R Z2752 u119 119) u125 125),(R (R Z1177 u95 95) u119 119),(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨(R u65 Z225 65),Z1440,Z3328,(R u65 Z225 65)⟩,⟨Z565,(R (R (R Z1900 u97 97) u103 103) u109 109),Z3826,Z565⟩,⟨(R u115 Z961 115),Z2269,(R u115 Z961 115),(R u115 Z961 115)⟩,⟨Z1224,Z2897,Z1224,Z1224⟩⟩,⟨⟨Z293,(R (R Z1499 u95 95) u125 125),Z3495,Z293⟩,⟨(R u45 (R u15 Z622 15) 45),(R u48 Z2026 48),Z3902,(R u45 (R u15 Z622 15) 45)⟩,⟨(R Z1044 u17 17),(R (R Z2378 u109 109) u112 112),(R Z1044 u17 17),(R Z1044 u17 17)⟩,⟨Z1280,(R (R Z2961 u123 123) u125 125),Z1280,Z1280⟩⟩,⟨⟨Z404,Z1536,Z3596,Z404⟩,⟨Z712,(R u34 Z2131 34),Z4030,Z712⟩,⟨(R u82 Z1113 82),(R (R (R u115 Z2646 115) u119 119) u123 123),(R u82 Z1113 82),(R u82 Z1113 82)⟩,⟨(R u82 Z1332 82),(R u63 (R u59 Z3025 59) 63),(R u82 Z1332 82),(R u82 Z1332 82)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u32 Z1400 32),Z3222,(R u65 Z125 65)⟩,⟨Z512,(R u34 Z1813 34),Z3759,Z512⟩,⟨(R u82 Z906 82),Z2223,(R u82 Z906 82),(R u82 Z906 82)⟩,⟨Z1182,Z2782,Z1182,Z1182⟩⟩,⟨⟨(R u65 Z233 65),Z1447,Z3341,(R u65 Z233 65)⟩,⟨Z603,(R u34 Z1918 34),Z3832,Z603⟩,⟨(R u18 Z981 18),(R (R (R u45 Z2302 45) u47 47) u61 61),(R u18 Z981 18),(R u18 Z981 18)⟩,⟨(R Z1233 u96 96),(R (R Z2909 u119 119) u128 128),(R Z1233 u96 96),(R Z1233 u96 96)⟩⟩,⟨⟨(R u15 Z317 15),(R u32 Z1503 32),Z3517,(R u15 Z317 15)⟩,⟨(R u45 (R u15 Z634 15) 45),Z2056,Z3923,(R u45 (R u15 Z634 15) 45)⟩,⟨Z1057,(R (R u48 (R (R Z2460 u16 16) u47 47) 48) u64 64),Z1057,Z1057⟩,⟨Z1288,Z2978,Z1288,Z1288⟩⟩,⟨⟨(R u1 Z420 1),(R Z1548 u96 96),Z3615,(R u1 Z420 1)⟩,⟨Z719,(R u98 Z2148 98),Z4046,Z719⟩,⟨(R u82 Z1120 82),(R u115 Z2680 115),(R u82 Z1120 82),(R u82 Z1120 82)⟩,⟨(R u59 Z1345 59),(R u59 Z3074 59),(R u59 Z1345 59),(R u59 Z1345 59)⟩⟩⟩,⟨⟨⟨Z139,(R u32 Z1412 32),(R (R Z3226 u125 125) u128 128),Z139⟩,⟨(R u15 Z524 15),(R u98 Z1838 98),Z3764,(R u15 Z524 15)⟩,⟨Z917,(R u48 Z2241 48),Z917,Z917⟩,⟨(R u32 Z1191 32),Z2794,(R u32 Z1191 32),(R u32 Z1191 32)⟩⟩,⟨⟨Z244,(R (R Z1473 u31 31) u61 61),Z3460,Z244⟩,⟨Z609,(R u98 Z1938 98),Z3868,Z609⟩,⟨(R u82 Z1000 82),(R u48 (R u45 Z2332 45) 48),(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨(R Z1259 u17 17),(R u59 Z2915 59),(R Z1259 u17 17),(R Z1259 u17 17)⟩⟩,⟨⟨(R (R Z350 u79 79) u103 103),(R u32 Z1514 32),Z3542,(R (R Z350 u79 79) u103 103)⟩,⟨(R (R Z667 u79 79) u109 109),(R (R Z2062 u103 103) u112 112),Z3939,(R (R Z667 u79 79) u109 109)⟩,⟨Z1069,(R (R (R Z2539 u81 81) u97 97) u114 114),Z1069,Z1069⟩,⟨(R u18 Z1308 18),Z2995,(R u18 Z1308 18),(R u18 Z1308 18)⟩⟩,⟨⟨(R u65 Z440 65),(R (R u32 (R Z1628 u31 31) 32) u64 64),Z3632,(R u65 Z440 65)⟩,⟨Z723,(R u98 Z2158 98),Z4061,Z723⟩,⟨Z1132,Z2691,Z1132,Z1132⟩,⟨(R Z1362 u31 31),Z3112,(R Z1362 u31 31),(R Z1362 u31 31)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z1389 u95 95) u123 123),(R (R Z3122 u123 123) u128 128),(R u65 Z25 65)⟩,⟨(R u65 Z452 65),(R u98 Z1735 98),Z3733,(R u65 Z452 65)⟩,⟨(R (R (R (R u15 Z749 15) u16 16) u31 31) u47 47),(R u111 (R u107 Z2201 107) 111),(R (R Z4111 u39 39) u103 103),(R (R (R (R u15 Z749 15) u16 16) u31 31) u47 47)⟩,⟨(R (R Z1155 u31 31) u55 55),(R (R Z2747 u119 119) u125 125),(R (R Z1155 u31 31) u55 55),(R (R Z1155 u31 31) u55 55)⟩⟩,⟨⟨Z194,Z1429,Z3323,Z194⟩,⟨(R u107 Z554 107),(R (R Z1875 u33 33) u39 39),Z3808,(R u107 Z554 107)⟩,⟨(R u115 Z952 115),(R u107 Z2258 107),(R u115 Z952 115),(R u115 Z952 115)⟩,⟨Z1212,(R (R Z2880 u55 55) u64 64),Z1212,Z1212⟩⟩,⟨⟨Z287,(R (R Z1496 u95 95) u125 125),Z3488,Z287⟩,⟨Z617,Z1955,Z3879,Z617⟩,⟨(R u82 Z1012 82),Z2375,(R u82 Z1012 82),(R u82 Z1012 82)⟩,⟨Z1273,Z2958,Z1273,Z1273⟩⟩,⟨⟨Z401,Z1533,Z3589,Z401⟩,⟨Z701,(R u107 Z2106 107),Z3959,Z701⟩,⟨(R u82 Z1107 82),(R (R (R u115 Z2641 115) u119 119) u123 123),(R u82 Z1107 82),(R u82 Z1107 82)⟩,⟨(R u82 Z1325 82),(R Z3016 u114 114),(R u82 Z1325 82),(R u82 Z1325 82)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1394,(R (R Z3200 u61 61) u64 64),(R u1 Z100 1)⟩,⟨Z498,(R u115 (R u107 Z1780 107) 115),Z3741,Z498⟩,⟨(R (R (R Z828 u79 79) u96 96) u112 112),(R u111 (R u107 Z2209 107) 111),Z4167,(R (R (R Z828 u79 79) u96 96) u112 112)⟩,⟨(R (R Z1179 u95 95) u119 119),Z2753,(R (R Z1179 u95 95) u119 119),(R (R Z1179 u95 95) u119 119)⟩⟩,⟨⟨(R u65 Z226 65),(R Z1441 u96 96),Z3335,(R u65 Z226 65)⟩,⟨Z594,(R (R (R Z1904 u97 97) u103 103) u109 109),Z3829,Z594⟩,⟨(R u115 Z962 115),(R Z2275 u112 112),(R u115 Z962 115),(R u115 Z962 115)⟩,⟨Z1227,Z2904,Z1227,Z1227⟩⟩,⟨⟨Z300,Z1500,Z3496,Z300⟩,⟨(R u45 Z628 45),(R u48 Z2028 48),(R (R Z3906 u39 39) u103 103),(R u45 Z628 45)⟩,⟨Z1051,(R (R Z2379 u109 109) u112 112),Z1051,Z1051⟩,⟨(R Z1282 u81 81),(R (R Z2964 u123 123) u125 125),(R Z1282 u81 81),(R Z1282 u81 81)⟩⟩,⟨⟨Z405,Z1545,Z3602,Z405⟩,⟨Z713,(R u34 Z2132 34),Z4034,Z713⟩,⟨(R u82 Z1114 82),Z2647,(R u82 Z1114 82),(R u82 Z1114 82)⟩,⟨(R u82 Z1334 82),(R u63 (R u59 Z3031 59) 63),(R u82 Z1334 82),(R u82 Z1334 82)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u32 Z1401 32),Z3223,(R u65 Z126 65)⟩,⟨(R u15 Z513 15),(R u98 Z1828 98),Z3761,(R u15 Z513 15)⟩,⟨(R u82 Z907 82),(R u48 Z2235 48),(R u82 Z907 82),(R u82 Z907 82)⟩,⟨(R u32 Z1184 32),Z2783,(R u32 Z1184 32),(R u32 Z1184 32)⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z1469 u31 31) u61 61),Z3412,(R u65 Z237 65)⟩,⟨Z604,(R u98 Z1932 98),Z3848,Z604⟩,⟨(R u82 Z997 82),Z2329,(R u82 Z997 82),(R u82 Z997 82)⟩,⟨(R Z1234 u96 96),(R (R Z2910 u119 119) u128 128),(R Z1234 u96 96),(R Z1234 u96 96)⟩⟩,⟨⟨Z329,(R u32 Z1504 32),Z3536,Z329⟩,⟨Z650,(R (R Z2058 u103 103) u112 112),Z3924,Z650⟩,⟨Z1058,Z2488,Z1058,Z1058⟩,⟨(R u18 Z1290 18),(R Z2989 u50 50),(R u18 Z1290 18),(R u18 Z1290 18)⟩⟩,⟨⟨(R u1 Z423 1),(R Z1549 u96 96),Z3617,(R u1 Z423 1)⟩,⟨Z720,(R u98 Z2151 98),Z4048,Z720⟩,⟨(R u82 Z1121 82),(R u115 Z2681 115),(R u82 Z1121 82),(R u82 Z1121 82)⟩,⟨(R u59 Z1350 59),(R u59 Z3075 59),(R u59 Z1350 59),(R u59 Z1350 59)⟩⟩⟩,⟨⟨⟨Z172,(R u32 Z1413 32),(R (R Z3227 u125 125) u128 128),Z172⟩,⟨(R u15 Z529 15),(R u98 Z1839 98),Z3774,(R u15 Z529 15)⟩,⟨(R (R Z941 u17 17) u51 51),(R u48 Z2242 48),(R (R Z941 u17 17) u51 51),(R (R Z941 u17 17) u51 51)⟩,⟨(R u32 Z1197 32),Z2795,(R u32 Z1197 32),(R u32 Z1197 32)⟩⟩,⟨⟨Z275,Z1478,Z3462,Z275⟩,⟨Z610,(R u98 Z1942 98),Z3873,Z610⟩,⟨(R u82 Z1007 82),(R u48 (R u45 Z2333 45) 48),(R u82 Z1007 82),(R u82 Z1007 82)⟩,⟨Z1262,(R u59 Z2928 59),Z1262,Z1262⟩⟩,⟨⟨(R (R Z351 u79 79) u103 103),(R u32 Z1515 32),Z3543,(R (R Z351 u79 79) u103 103)⟩,⟨(R (R Z668 u79 79) u109 109),Z2064,Z3944,(R (R Z668 u79 79) u109 109)⟩,⟨(R Z1072 u81 81),(R u115 Z2623 115),(R Z1072 u81 81),(R Z1072 u81 81)⟩,⟨(R u82 Z1316 82),Z2997,(R u82 Z1316 82),(R u82 Z1316 82)⟩⟩,⟨⟨(R u65 Z443 65),(R (R u32 (R (R Z1629 u16 16) u31 31) 32) u64 64),Z3639,(R u65 Z443 65)⟩,⟨(R u15 Z735 15),(R u98 Z2160 98),Z4063,(R u15 Z735 15)⟩,⟨(R Z1150 u31 31),(R Z2699 u114 114),(R Z1150 u31 31),(R Z1150 u31 31)⟩,⟨Z1369,Z3117,Z1369,Z1369⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z1390 u95 95) u123 123),Z3177,(R u65 Z28 65)⟩,⟨Z455,(R u98 Z1736 98),Z3735,Z455⟩,⟨Z814,(R u111 (R u107 Z2203 107) 111),(R (R Z4112 u39 39) u103 103),Z814⟩,⟨Z1156,(R (R Z2748 u119 119) u125 125),Z1156,Z1156⟩⟩,⟨⟨(R u1 Z195 1),Z1430,Z3325,(R u1 Z195 1)⟩,⟨(R u107 Z558 107),Z1888,Z3809,(R u107 Z558 107)⟩,⟨(R u115 Z953 115),(R u107 Z2259 107),(R u115 Z953 115),(R u115 Z953 115)⟩,⟨Z1215,(R (R Z2881 u55 55) u64 64),Z1215,Z1215⟩⟩,⟨⟨Z288,(R (R Z1497 u95 95) u125 125),Z3489,Z288⟩,⟨Z618,Z2011,Z3881,Z618⟩,⟨Z1023,(R (R Z2376 u109 109) u112 112),Z1023,Z1023⟩,⟨Z1274,(R (R Z2959 u123 123) u125 125),Z1274,Z1274⟩⟩,⟨⟨Z402,Z1534,Z3591,Z402⟩,⟨Z707,(R (R Z2115 u97 97) u109 109),Z3960,Z707⟩,⟨(R u82 Z1108 82),(R (R (R u115 Z2642 115) u119 119) u123 123),(R u82 Z1108 82),(R u82 Z1108 82)⟩,⟨(R u82 Z1328 82),(R Z3017 u114 114),(R u82 Z1328 82),(R u82 Z1328 82)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u32 Z1395 32),(R (R Z3201 u61 61) u64 64),(R u65 Z115 65)⟩,⟨(R Z509 u66 66),(R u115 (R u107 Z1792 107) 115),Z3756,(R Z509 u66 66)⟩,⟨(R u18 Z891 18),(R u111 (R u107 Z2214 107) 111),(R u18 Z891 18),(R u18 Z891 18)⟩,⟨(R (R Z1180 u95 95) u119 119),Z2755,(R (R Z1180 u95 95) u119 119),(R (R Z1180 u95 95) u119 119)⟩⟩,⟨⟨(R u65 Z231 65),(R Z1442 u96 96),Z3337,(R u65 Z231 65)⟩,⟨Z597,(R u34 Z1906 34),Z3830,Z597⟩,⟨(R u115 Z963 115),(R (R (R u45 Z2299 45) u47 47) u61 61),(R u115 Z963 115),(R u115 Z963 115)⟩,⟨(R Z1229 u96 96),(R (R Z2906 u119 119) u128 128),(R Z1229 u96 96),(R Z1229 u96 96)⟩⟩,⟨⟨(R u15 Z308 15),(R u32 Z1501 32),Z3500,(R u15 Z308 15)⟩,⟨(R u45 (R u15 Z631 15) 45),(R u48 Z2031 48),Z3914,(R u45 (R u15 Z631 15) 45)⟩,⟨Z1052,(R (R u48 (R (R Z2458 u16 16) u47 47) 48) u64 64),Z1052,Z1052⟩,⟨(R Z1285 u81 81),Z2965,(R Z1285 u81 81),(R Z1285 u81 81)⟩⟩,⟨⟨Z406,Z1546,Z3613,Z406⟩,⟨Z716,(R u34 Z2137 34),(R (R Z4038 u39 39) u103 103),Z716⟩,⟨(R u82 Z1115 82),(R u115 Z2678 115),(R u82 Z1115 82),(R u82 Z1115 82)⟩,⟨Z1337,(R u59 (R (R Z3042 u43 43) u51 51) 59),Z1337,Z1337⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u32 Z1406 32),(R (R Z3224 u125 125) u128 128),(R u65 Z127 65)⟩,⟨(R u15 Z517 15),(R u98 Z1836 98),Z3762,(R u15 Z517 15)⟩,⟨(R u82 Z910 82),(R u48 Z2236 48),(R u82 Z910 82),(R u82 Z910 82)⟩,⟨(R u32 Z1187 32),Z2788,(R u32 Z1187 32),(R u32 Z1187 32)⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z1470 u31 31) u61 61),Z3452,(R u65 Z238 65)⟩,⟨Z607,(R u98 Z1936 98),Z3855,Z607⟩,⟨(R u82 Z998 82),(R u48 (R u45 Z2330 45) 48),(R u82 Z998 82),(R u82 Z998 82)⟩,⟨Z1235,(R Z2911 u128 128),Z1235,Z1235⟩⟩,⟨⟨Z332,Z1510,Z3538,Z332⟩,⟨Z652,(R (R Z2059 u103 103) u112 112),(R (R Z3928 u39 39) u103 103),Z652⟩,⟨Z1063,(R (R (R (R Z2512 u17 17) u33 33) u50 50) u51 51),Z1063,Z1063⟩,⟨(R u18 Z1303 18),Z2992,(R u18 Z1303 18),(R u18 Z1303 18)⟩⟩,⟨⟨(R u1 Z426 1),(R Z1550 u96 96),Z3618,(R u1 Z426 1)⟩,⟨Z721,(R u98 Z2154 98),Z4049,Z721⟩,⟨Z1126,(R u115 Z2682 115),Z1126,Z1126⟩,⟨(R u59 Z1351 59),(R u59 Z3081 59),(R u59 Z1351 59),(R u59 Z1351 59)⟩⟩⟩,⟨⟨⟨Z184,Z1423,(R Z3229 u128 128),Z184⟩,⟨Z541,(R u98 Z1841 98),Z3801,Z541⟩,⟨Z948,(R u107 Z2252 107),Z948,Z948⟩,⟨(R u32 Z1200 32),Z2799,(R u32 Z1200 32),(R u32 Z1200 32)⟩⟩,⟨⟨Z276,Z1479,Z3464,Z276⟩,⟨Z613,(R u98 Z1943 98),Z3874,Z613⟩,⟨(R u82 Z1009 82),(R u45 Z2339 45),(R u82 Z1009 82),(R u82 Z1009 82)⟩,⟨Z1265,Z2946,Z1265,Z1265⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),(R u32 Z1516 32),Z3553,(R (R Z352 u79 79) u103 103)⟩,⟨(R (R Z670 u79 79) u109 109),(R u45 Z2083 45),Z3945,(R (R Z670 u79 79) u109 109)⟩,⟨(R Z1074 u81 81),(R u115 Z2624 115),(R Z1074 u81 81),(R Z1074 u81 81)⟩,⟨(R u82 Z1319 82),Z2998,(R u82 Z1319 82),(R u82 Z1319 82)⟩⟩,⟨⟨(R u65 Z446 65),(R (R u32 (R (R Z1630 u16 16) u31 31) 32) u64 64),Z3641,(R u65 Z446 65)⟩,⟨(R (R (R u15 Z745 15) u16 16) u31 31),(R u98 Z2163 98),Z4064,(R (R (R u15 Z745 15) u16 16) u31 31)⟩,⟨(R (R Z1151 u31 31) u55 55),(R (R Z2721 u55 55) u61 61),(R (R Z1151 u31 31) u55 55),(R (R Z1151 u31 31) u55 55)⟩,⟨Z1370,(R (R Z3118 u123 123) u128 128),Z1370,Z1370⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p1959329 ok1959329)
