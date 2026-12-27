import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1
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
private def s2568065 : Store4 := (node (node (node (node (node (lf 155655) (lf 133602945179827) (lf 6510321755) (lf 102264782405656)) (node (lf 30238650343447) (lf 103916332548268) (lf 127558852821158) (lf 1687630)) (node (lf 88521357615247) (lf 8707854109071898132620) (lf 1085497268139327664) (lf 88521357615247)) (node (lf 15637749897) (lf 16443416787) (lf 1007727) (lf 15637749897))) (node (node (lf 1663131) (lf 9002857885867424759956) (lf 1008927827197264028) (lf 119857237147676)) (node (lf 84122774184073) (lf 56630687948871) (lf 67627280850987) (lf 119861129461846)) (node (lf 53328528777233) (lf 114363102445710) (lf 7852679221) (lf 53328528777233)) (node (lf 15772115115) (lf 119311441748119) (lf 3326211) (lf 15772115115))) (node (node (lf 25840603750407) (lf 66524279136309) (lf 436900847076180000) (lf 131951999451166)) (node (lf 32437673631771) (lf 14564335817) (lf 7584194637) (lf 133055940280416)) (node (lf 160532187676712) (lf 132506252353743) (lf 7986798647) (lf 160532187676712)) (node (lf 4058562945784431853582) (lf 103972048106303450790821912) (lf 3293509) (lf 4058562945784431853582))) (node (node (lf 97317584773261) (lf 4501284810151336165402) (lf 133606435250403) (lf 123157516910646)) (node (lf 121506840682651) (lf 15772262603) (lf 7449960495) (lf 121506840682651)) (node (lf 126456052383911) (lf 1728595) (lf 1121530463204868280) (lf 126456052383911)) (node (lf 11216124826914660876304) (lf 9150593986187708924056) (lf 86871082516496) (lf 11216124826914660876304)))) (node (node (node (lf 110512261243017) (lf 133053122248883) (lf 6510321741) (lf 119856968712216)) (node (lf 47830836371463) (lf 4228341815) (lf 66528037642343) (lf 1884262)) (node (lf 87971601793166) (lf 61028197556295) (lf 4501537042520552914994) (lf 87971601793166)) (node (lf 58827831894059) (lf 16443482325) (lf 974943) (lf 58827831894059))) (node (node (lf 11611021453) (lf 4353710854812276670486) (lf 6510338135) (lf 131951865233436)) (node (lf 119307817394327) (lf 127008023109831) (lf 4501501008774590709802) (lf 131955757547606)) (node (lf 88521357631633) (lf 53331750412361) (lf 136905641320629) (lf 88521357631633)) (node (lf 11879686315) (lf 118761685926038) (lf 3195173) (lf 11879686315))) (node (node (lf 13892722831) (lf 101717107974297) (lf 123709890961569) (lf 1425454)) (node (lf 10671595675) (lf 14564270217) (lf 132507057873069) (lf 133056342933606)) (node (lf 12081004712) (lf 123709085556881) (lf 66528305946681) (lf 12081004712)) (node (lf 97318524510351) (lf 123709622509769) (lf 3211609) (lf 97318524510351))) (node (node (lf 7674566190327676371080) (lf 102816351084699) (lf 1892455) (lf 133053121708086)) (node (lf 121508719730837) (lf 15772377291) (lf 1974385) (lf 121508719730837)) (node (lf 7046766631) (lf 133605361361107) (lf 1007675) (lf 7046766631)) (node (lf 132503030849705) (lf 4501428942933745877018) (lf 113259361976336) (lf 132503030849705)))) (node (node (node (lf 1171597) (lf 12685058227) (lf 123709890977949) (lf 131951596797976)) (node (lf 118209782161559) (lf 4228309023) (lf 132506789404841) (lf 2031736)) (node (lf 18144022470681) (lf 4058707078016750108686) (lf 134706483585203) (lf 18144022470681)) (node (lf 11745468587) (lf 1761367) (lf 778303) (lf 11745468587))) (node (node (lf 13758734477) (lf 100617327796375) (lf 6376087631) (lf 102265185058846)) (node (lf 119309428072601) (lf 1646665) (lf 129758144512170) (lf 126458467762266)) (node (lf 123705863954577) (lf 53331750395921) (lf 8121147507) (lf 123705863954577)) (node (lf 11879686285) (lf 53332287348821) (lf 3211559) (lf 11879686285))) (node (node (lf 11745353871) (lf 136901614297241) (lf 15101272273) (lf 131953073193006)) (node (lf 14698127515) (lf 58829979639883) (lf 130307833036972) (lf 136355146301546)) (node (lf 56628003266567) (lf 132505178546321) (lf 545000433077911608) (lf 56628003266567)) (node (lf 96768768688294) (lf 119311441666201) (lf 3309929) (lf 96768768688294))) (node (node (lf 7674638256168252833928) (lf 103366643761306) (lf 4353927054535982596134) (lf 117660227125306)) (node (lf 8117414157133615939732) (lf 14027432139) (lf 508967238012370992) (lf 8117414157133615939732)) (node (lf 12416524455) (lf 133055538430163) (lf 8255266907) (lf 12416524455)) (node (lf 1080961229026328744) (lf 121510733439131) (lf 126453501706256) (lf 1080961229026328744)))) (node (node (node (lf 1269903) (lf 12416622741) (lf 123709890863261) (lf 100066027552796)) (node (lf 117659959230615) (lf 1745097) (lf 1080992019110232232) (lf 128656685744206)) (node (lf 53328528793625) (lf 113813078204559) (lf 134156727763122) (lf 53328528793625)) (node (lf 15772000427) (lf 3468384250458863616022) (lf 1974497) (lf 15772000427))) (node (node (lf 1171471) (lf 101167352037526) (lf 6375989279) (lf 119857371365406)) (node (lf 7969822186296669536392) (lf 14027399367) (lf 129207784521898) (lf 136354072559706)) (node (lf 1008894837821505688) (lf 114912858316945) (lf 7986896999) (lf 1008894837821505688)) (node (lf 15906218125) (lf 66526426882073) (lf 3162419) (lf 15906218125))) (node (node (lf 927837191354318991) (lf 1116994424628740264) (lf 1013430876934635680) (lf 1490998)) (node (lf 120409073901723) (lf 129206509478091) (lf 7584211023) (lf 120409073901723)) (node (lf 127005875314855) (lf 8855378520966094717072) (lf 136905641107641) (lf 127005875314855)) (node (lf 1450033) (lf 123709622395033) (lf 3187075) (lf 1450033))) (node (node (lf 117110136316053) (lf 4094124077) (lf 128108608643239) (lf 128655343566906)) (node (lf 1302559) (lf 15906513101) (lf 132507057660081) (lf 1302559)) (node (lf 11879653513) (lf 6241853525) (lf 67077994807356) (lf 11879653513)) (node (lf 1466419) (lf 120960977551514) (lf 136349106503696) (lf 1466419))))) (node (node (node (node (lf 17314234374) (lf 133603213615283) (lf 53332555816989) (lf 1245208)) (node (lf 47830836387863) (lf 103916332548252) (lf 127558852591782) (lf 1753174)) (node (lf 88521357582479) (lf 1695823) (lf 1990771) (lf 88521357582479)) (node (lf 8560118009301034123400) (lf 14295916693) (lf 1007711) (lf 8560118009301034123400))) (node (node (lf 1663147) (lf 1499191) (lf 995415378645057692) (lf 123155772080156)) (node (lf 119307280507029) (lf 118211393167559) (lf 4501501009324950700106) (lf 123159664394326)) (node (lf 53328528744465) (lf 113813011087502) (lf 8121131093) (lf 53328528744465)) (node (lf 1053944579064430763) (lf 119311441649815) (lf 3350935) (lf 1053944579064430763))) (node (node (lf 43433863667727) (lf 31339772715033) (lf 436900847076114464) (lf 133051511095326)) (node (lf 50029859676187) (lf 15638077641) (lf 7584194605) (lf 136354475212896)) (node (lf 1417385) (lf 123709085573265) (lf 7986667575) (lf 1417385)) (node (lf 4058562945784431820814) (lf 123709622509781) (lf 3342661) (lf 4058562945784431820814))) (node (node (lf 114910844559497) (lf 4501284809600976371738) (lf 15705358563) (lf 126456051843126)) (node (lf 121508719730843) (lf 129207314800843) (lf 7449927759) (lf 121508719730843)) (node (lf 126456052433063) (lf 63228026216531) (lf 1007731) (lf 126456052433063)) (node (lf 97318524526737) (lf 1794139) (lf 100065222246416) (lf 97318524526737)))) (node (node (node (lf 109961364504713) (lf 133053390684339) (lf 6510321693) (lf 123155503644696)) (node (lf 47832447049751) (lf 4228341807) (lf 13282196222757367775272) (lf 1917034)) (node (lf 87971601760398) (lf 4058707078566841499718) (lf 4501537041969656250418) (lf 87971601760398)) (node (lf 1342130966160048171) (lf 14832803989) (lf 974911) (lf 1342130966160048171))) (node (node (lf 13758505101) (lf 101717107957927) (lf 6510338127) (lf 136349911810076)) (node (lf 101715094462601) (lf 117661570236615) (lf 130307900334251) (lf 133055269191766)) (node (lf 123705863954589) (lf 62128917192783) (lf 134706483601589) (lf 123705863954589)) (node (lf 12684992683) (lf 118761685827734) (lf 3227941) (lf 12684992683))) (node (node (lf 96217938927759) (lf 136901614297269) (lf 15101305041) (lf 123156980039726)) (node (lf 102815008792731) (lf 15638012041) (lf 132507057627309) (lf 136354877866086)) (node (lf 1368103) (lf 132505178579089) (lf 545000433883349080) (lf 1368103)) (node (lf 97318524477583) (lf 136904298930391) (lf 3318163) (lf 97318524477583))) (node (node (lf 7674638247921714299016) (lf 846779546229620890) (lf 61029942616163) (lf 136351656640566)) (node (lf 121508719730829) (lf 1053962173398221003) (lf 508967238281003088) (lf 121508719730829)) (node (lf 3825606697) (lf 133605361377491) (lf 8255332459) (lf 3825606697)) (node (lf 132503030849681) (lf 4501428942933745811482) (lf 117657408552976) (lf 132503030849681)))) (node (node (node (lf 1269901) (lf 12148170901) (lf 121510733455517) (lf 133051108442136)) (node (lf 118209782210711) (lf 4228243487) (lf 136904835915977) (lf 119860592590926)) (node (lf 18144022470673) (lf 114912858300615) (lf 133605898215603) (lf 18144022470673)) (node (lf 129204361732267) (lf 65426915254355) (lf 549504033107984446) (lf 129204361732267))) (node (node (lf 95118293082253) (lf 101167352135846) (lf 6376087583) (lf 1294366)) (node (lf 6789122479188201341064) (lf 5973286983) (lf 1062978719843958954) (lf 128657491050586)) (node (lf 88521223381137) (lf 62128917192721) (lf 8121147495) (lf 88521223381137)) (node (lf 15906250925) (lf 53332287348809) (lf 3162411) (lf 15906250925))) (node (node (lf 13892837519) (lf 136901614280857) (lf 123709622460577) (lf 133052584837166)) (node (lf 120409073885339) (lf 1486246156383649867) (lf 131957301805228) (lf 133057014022256)) (node (lf 10847144912192706764806) (lf 132506252353681) (lf 16712114409) (lf 10847144912192706764806)) (node (lf 96768768688270) (lf 136903762043033) (lf 3342697) (lf 96768768688270))) (node (node (lf 5570453523) (lf 102816283967642) (lf 4353927054535982366758) (lf 119859250413626)) (node (lf 8117414157133615939724) (lf 14832738507) (lf 132507057856689) (lf 8117414157133615939724)) (node (lf 11342766217) (lf 133055538446547) (lf 8255266875) (lf 11342766217)) (node (lf 1080961229026328720) (lf 120960977617098) (lf 128652524994576) (lf 1080961229026328720)))) (node (node (node (lf 1400975) (lf 16443187381) (lf 1008927827197329612) (lf 102265050841116)) (node (lf 117659959279767) (lf 1745101) (lf 1117024664621220008) (lf 131955220676686)) (node (lf 53328528793617) (lf 114363102478534) (lf 133605831098546) (lf 53328528793617)) (node (lf 12550791339) (lf 4353854988144777773078) (lf 16644964576) (lf 12550791339))) (node (node (lf 25840603766799) (lf 100617260679318) (lf 1843297) (lf 123155906297886)) (node (lf 7969822190145161576584) (lf 14564270279) (lf 1941613) (lf 126458870415456)) (node (lf 1008894837821505680) (lf 123709085573321) (lf 7986896983) (lf 1008894837821505680)) (node (lf 1433647) (lf 53332287332377) (lf 3350935) (lf 1433647))) (node (node (lf 1187857) (lf 1116994424494424216) (lf 1859683) (lf 113261912113206)) (node (lf 14698373275) (lf 13893214411) (lf 7584210991) (lf 14698373275)) (node (lf 127005875364007) (lf 8855446076609906966672) (lf 16712016089) (lf 127005875364007)) (node (lf 62125695688749) (lf 136903761928345) (lf 3219847) (lf 62125695688749))) (node (node (lf 116560313385109) (lf 4094124061) (lf 128108608413863) (lf 131953878499386)) (node (lf 18144022454295) (lf 15906611405) (lf 16175145169) (lf 18144022454295)) (node (lf 15637815465) (lf 7852466261) (lf 67077994676284) (lf 15637815465)) (node (lf 63225878470707) (lf 120410617757850) (lf 85772107743256) (lf 63225878470707))))) (node (node (node (node (lf 92919001391241) (lf 133603213631667) (lf 6241869853) (lf 113259898847256)) (node (lf 47832447000599) (lf 103916332482716) (lf 127008761233574) (lf 1785946)) (node (lf 720663361889681550) (lf 61028331806795) (lf 4501537042520553046098) (lf 720663361889681550)) (node (lf 1400875) (lf 14832836821) (lf 1007679) (lf 1400875))) (node (node (lf 909820593553129612) (lf 4353710855362368126998) (lf 1008927826794610844) (lf 126454307012636)) (node (lf 88520954929289) (lf 127007486189767) (lf 4501501009324950700074) (lf 126458199326806)) (node (lf 10625756950164750401552) (lf 1712209) (lf 8121131061) (lf 10625756950164750401552)) (node (lf 3288703019) (lf 118211661586583) (lf 3178785) (lf 3288703019))) (node (node (lf 10671497359) (lf 66524279136297) (lf 436900846807679008) (lf 136350046027806)) (node (lf 50031738724379) (lf 14027399305) (lf 13429734148749316948012) (lf 128658296356966)) (node (lf 1482921) (lf 132505178595473) (lf 2039929) (lf 1482921)) (node (lf 4058562945234340462606) (lf 136903762043093) (lf 3162443) (lf 4058562945234340462606))) (node (node (lf 114910844690577) (lf 103916399648939) (lf 16242229475) (lf 128655075131446)) (node (lf 121506840682637) (lf 14698537163) (lf 7449927727) (lf 121506840682637)) (node (lf 1384489) (lf 120410953392339) (lf 1007723) (lf 1384489)) (node (lf 132503030849709) (lf 67626206978131) (lf 102264245534736) (lf 132503030849709)))) (node (node (node (lf 109962438246537) (lf 4094074931) (lf 123709890978005) (lf 126454038577176)) (node (lf 100615985504407) (lf 4228341791) (lf 136905372803303) (lf 1966192)) (node (lf 87421510402190) (lf 4058707078566841499662) (lf 134706483716307) (lf 87421510402190)) (node (lf 1342130966965354539) (lf 16443416725) (lf 909407) (lf 1342130966965354539))) (node (node (lf 11611119757) (lf 101717107957911) (lf 6510338079) (lf 95668115193886)) (node (lf 119307280507017) (lf 126457663258823) (lf 130307900137643) (lf 136353804124246)) (node (lf 88521357598865) (lf 53331750412305) (lf 134706416484532) (lf 88521357598865)) (node (lf 15906218155) (lf 118211594469526) (lf 3309861) (lf 15906218155))) (node (node (lf 113810124972175) (lf 101717107875993) (lf 123709890896033) (lf 126455514972206)) (node (lf 120407194837147) (lf 8560262142083443769480) (lf 131957302051020) (lf 131957099724906)) (node (lf 56628003282983) (lf 132506252353737) (lf 545000433883349048) (lf 56628003282983)) (node (lf 96218744414351) (lf 123709622509721) (lf 3162467) (lf 96218744414351))) (node (node (lf 7674638256168252850316) (lf 103366643826858) (lf 65427989127207) (lf 1523770)) (node (lf 6936696433977169445004) (lf 5436448843) (lf 508967238281003056) (lf 6936696433977169445004)) (node (lf 7046832169) (lf 119861130461395) (lf 8255332443) (lf 7046832169)) (node (lf 132503030833297) (lf 4501428942383386017818) (lf 119856431841296) (lf 132503030833297)))) (node (node (node (lf 1400973) (lf 16443154611) (lf 121510733389981) (lf 136349643374616)) (node (lf 100066162573463) (lf 178126521466952) (lf 136904835915945) (lf 123159127523406)) (node (lf 53328528793629) (lf 114912858300559) (lf 134156727894226) (lf 53328528793629)) (node (lf 12550774955) (lf 65426915254343) (lf 2040049) (lf 12550774955))) (node (node (lf 112710479126669) (lf 101167352135830) (lf 6376054863) (lf 113260301500446)) (node (lf 7969714099905612644488) (lf 5973352521) (lf 129758144315562) (lf 131956025983066)) (node (lf 123705863938201) (lf 123709085573325) (lf 8121147479) (lf 123705863938201)) (node (lf 12684992653) (lf 66526963769431) (lf 3244331) (lf 12684992653))) (node (node (lf 13892968591) (lf 136901614182553) (lf 15101272225) (lf 136351119769646)) (node (lf 12550660251) (lf 1486246157188956235) (lf 7584211051) (lf 136355548954736)) (node (lf 100617059377319) (lf 8855446076609906966728) (lf 16712114393) (lf 100617059377319)) (node (lf 96768768655502) (lf 123709622493337) (lf 3309933) (lf 96768768655502))) (node (node (lf 99516339658901) (lf 1548349) (lf 4353927053985891008550) (lf 123157785346106)) (node (lf 8117414155484147122316) (lf 15906480331) (lf 16175177937) (lf 8117414155484147122316)) (node (lf 15637749927) (lf 1744981) (lf 8255135803) (lf 15637749927)) (node (lf 1080961229026295952) (lf 990912328639266970) (lf 131951059927056) (lf 1080961229026295952)))) (node (node (node (lf 1663119) (lf 12685058197) (lf 8265136760400524181660) (lf 1277980)) (node (lf 1253401) (lf 14228750536) (lf 1925227) (lf 133054732320846)) (node (lf 18143888220177) (lf 936862535504150670) (lf 2007157) (lf 18143888220177)) (node (lf 129205167055019) (lf 4353854988144777674774) (lf 3162371) (lf 129205167055019))) (node (node (lf 43432789811215) (lf 1515577) (lf 53332555800657) (lf 126454441230366)) (node (lf 7969822190145161560200) (lf 15638012103) (lf 7584194667) (lf 128657893703776)) (node (lf 1008894837821472912) (lf 132505178595529) (lf 7986896951) (lf 1008894837821472912)) (node (lf 26941189316623) (lf 53332287234073) (lf 3178821) (lf 26941189316623))) (node (node (lf 88520417992841) (lf 1531963) (lf 63229100089443) (lf 117659958689846)) (node (lf 981886983952629915) (lf 129207314784459) (lf 7449960551) (lf 981886983952629915)) (node (lf 100067236446375) (lf 8855446076609906933904) (lf 16712016057) (lf 100067236446375)) (node (lf 62125695688745) (lf 9150593986187843240136) (lf 83572547584016) (lf 62125695688745))) (node (node (lf 116560313417877) (lf 103916399665309) (lf 127008828350631) (lf 133053390143546)) (node (lf 34636696870935) (lf 14832738445) (lf 132506789224625) (lf 34636696870935)) (node (lf 12416524425) (lf 14564368595) (lf 67077457805372) (lf 12416524425)) (node (lf 11289920813158069854226) (lf 1810525) (lf 86871619387416) (lf 11289920813158069854226))))) (node (node (node (node (lf 110511187435657) (lf 102266796671155) (lf 6510321749) (lf 117657945423896)) (node (lf 47830836371475) (lf 103915929829532) (lf 1908841) (lf 1835104)) (node (lf 87971601793174) (lf 61028331806791) (lf 4501537042520553046066) (lf 87971601793174)) (node (lf 32438747504683) (lf 16443449557) (lf 974959) (lf 32438747504683))) (node (node (lf 10537279629) (lf 4353710855362368028694) (lf 6510338139) (lf 128653330300956)) (node (lf 101715631349911) (lf 127008023060679) (lf 4501501009324950503466) (lf 128657222615126)) (node (lf 88521357631641) (lf 53331750412365) (lf 136905641320661) (lf 88521357631641)) (node (lf 4094042157) (lf 118761685926086) (lf 3178789) (lf 4094042157))) (node (node (lf 11745239183) (lf 66524279136281) (lf 15101305049) (lf 100067235512366)) (node (lf 50031738740763) (lf 15638143177) (lf 132507057873101) (lf 131956831289446)) (node (lf 1482925) (lf 132506252353741) (lf 66528440295513) (lf 1482925)) (node (lf 97318524510375) (lf 119311441764505) (lf 3342667) (lf 97318524510375))) (node (node (lf 6493974569610265067656) (lf 103916399648923) (lf 16242262243) (lf 131953610063926)) (node (lf 121508719763613) (lf 15772278987) (lf 7449731119) (lf 121508719763613)) (node (lf 3288670247) (lf 133605092925651) (lf 1007707) (lf 3288670247)) (node (lf 97318524493969) (lf 4501428942933745877066) (lf 1179664) (lf 97318524493969)))) (node (node (node (lf 109962438312073) (lf 12416622771) (lf 123709890977997) (lf 128653061865496)) (node (lf 118208171548823) (lf 4228309039) (lf 132506789404873) (lf 1982578)) (node (lf 1318945) (lf 4058707078566841466894) (lf 134706483716275) (lf 1318945)) (node (lf 102816082665643) (lf 9003002018649834406036) (lf 909375) (lf 102816082665643))) (node (node (lf 13758603405) (lf 101717107859607) (lf 6376087639) (lf 100066161770526)) (node (lf 119307280490633) (lf 126458200129735) (lf 129758144512202) (lf 123159932829786)) (node (lf 123705863954585) (lf 62127843434513) (lf 136355885252788) (lf 123705863954585)) (node (lf 12685025453) (lf 1777753) (lf 3326245) (lf 12685025453))) (node (node (lf 113811198713999) (lf 136901614297257) (lf 15101304993) (lf 128654538260526)) (node (lf 12550643867) (lf 1663051) (lf 131957302050988) (lf 133056611369066)) (node (lf 56628540203047) (lf 123709085524113) (lf 545000433883217976) (lf 56628540203047)) (node (lf 792729753094504590) (lf 136903762043081) (lf 3211625) (lf 792729753094504590))) (node (node (lf 7674638256168252850312) (lf 103366643826842) (lf 4353927054535982596166) (lf 113262180548666)) (node (lf 8117288054694580748428) (lf 6241755211) (lf 508967238280806448) (lf 8117288054694580748428)) (node (lf 11879653543) (lf 133055269994707) (lf 8255332411) (lf 11879653543)) (node (lf 132503030800529) (lf 121510733439179) (lf 123154966773776) (lf 132503030800529)))) (node (node (node (lf 1663117) (lf 12685090997) (lf 123709890928797) (lf 86871887822876)) (node (lf 117658348617879) (lf 1679561) (lf 136904835670185) (lf 126457662455886)) (node (lf 18144022437905) (lf 114912858267791) (lf 134156727894194) (lf 18144022437905)) (node (lf 129205167038635) (lf 4353854988144777773126) (lf 2040033) (lf 129205167038635))) (node (node (lf 918828892453732493) (lf 828762948696850582) (lf 6376054815) (lf 117658348077086)) (node (lf 7969822190145161576596) (lf 7047159881) (lf 1062978719843958954) (lf 133055537627226)) (node (lf 123705863905425) (lf 132505178595533) (lf 8121147447) (lf 123705863905425)) (node (lf 15906349229) (lf 53332287348761) (lf 3244337) (lf 15906349229))) (node (node (lf 113811198828687) (lf 833265998702641304) (lf 15101206689) (lf 102266795671606)) (node (lf 14698143899) (lf 120410416455883) (lf 7584211047) (lf 136355683172466)) (node (lf 127005338443943) (lf 8265082710607389065360) (lf 16712114361) (lf 127005338443943)) (node (lf 96218677297294) (lf 136903762026649) (lf 3252619) (lf 96218677297294))) (node (node (lf 117108525703317) (lf 4094124085) (lf 128108608643271) (lf 126456320278586)) (node (lf 8117414157133615890572) (lf 14832771277) (lf 16175177905) (lf 8117414157133615890572)) (node (lf 12416589993) (lf 5973385299) (lf 67077994807388) (lf 12416589993)) (node (lf 1080961228892078224) (lf 120960977617050) (lf 133050571571216) (lf 1080961228892078224)))) (node (node (node (lf 1400987) (lf 16443220149) (lf 1008927827197329564) (lf 113260167282716)) (node (lf 88520954929301) (lf 1630279) (lf 59930565173323) (lf 136353267253326)) (node (lf 53328528777241) (lf 114363102478478) (lf 8121131123) (lf 53328528777241)) (node (lf 15772016811) (lf 4353854987594686316566) (lf 3293443) (lf 15772016811))) (node (node (lf 43433863553039) (lf 31339772813337) (lf 436900847076180048) (lf 128653464518686)) (node (lf 1269787) (lf 13490512009) (lf 62129722712141) (lf 131956428636256)) (node (lf 1008894837687255184) (lf 114912858284177) (lf 7986798679) (lf 1008894837687255184)) (node (lf 4058562945784431853606) (lf 66526963769369) (lf 3195205) (lf 4058562945784431853606))) (node (node (lf 97317584773263) (lf 4501284810151336230938) (lf 194621209395299) (lf 119858981978166)) (node (lf 1286173) (lf 14698520779) (lf 7449960527) (lf 1286173)) (node (lf 126455515512999) (lf 8855446076609772716176) (lf 136904835801273) (lf 126455515512999)) (node (lf 62125695688721) (lf 8265118743802991411352) (lf 85771570872336) (lf 62125695688721))) (node (node (lf 1237015) (lf 103916399599773) (lf 127558852821190) (lf 136351925076026)) (node (lf 88521357615255) (lf 15906480269) (lf 16174948529) (lf 88521357615255)) (node (lf 15637881001) (lf 14832804051) (lf 1007735) (lf 15637881001)) (node (lf 102816619602099) (lf 53332555817037) (lf 100065759117336) (lf 102816619602099))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x192a36cc36b074d 0x192236dc5ef03be 0xc2a36ec5e703be 0x1b7e19584d90856) (w 0x1b8626b84d90d2d 0xc7a371c2c10539 0x11ba372c3230572 0x136c326446f8a66)) (q (w 0x1394328464d8d8e 0x11d2326c64d09ae 0xefc30646e7829e 0x13c19c831e8c1b) (w 0x1b2c30686ba8dd3 0x1bae05f826e8c1b 0x12d2376c46108fd 0xf4414e46ef8036))) (q (q (w 0x1bce21684448de3 0x17c237ac5750b25 0xfca37bc6c70666 0x5d424d46f985c6) (w 0x1bf617886e28df7 0xcfc14e46ff8642 0xc0414e47018672 0x1c1616d829c8e07)) (q (w 0x1c1e19186e5055d 0x8d2384c19d03ad 0xed42a7470b840a 0x152e243854a8e1b) (w 0x1c3e19981230889 0x18ca388c28b0c91 0x1c5632c87138522 0x180c1d48091011e)))) (q (q (q (w 0xebc1da83bf0d06 0x15c42b986728e2f 0x14cc29a86a48e33 0x135426e86c68e37) (w 0x1b2c29f86ac8e3b 0x150c335471b8e36 0x14dc32e471f8a6a 0xc8a38fc71f0d5a)) (q (w 0x14dc33146ff8dfe 0x150436547218a66 0xfe2390c7210cd6 0x1c8e17283230032) (w 0x564241817f0465 0x1c9e0c481c08e4b 0x1ca635082a90d61 0x42a395c3430641))) (q (q (w 0x17642dc472d8262 0x7f60a081fd0b4e 0x14ba2dcc0930219 0x9dc2bc421b8436) (w 0xae416083aa8e5f 0x1cce00e84b48e63 0x794264873583a6 0x9d437547378326)) (q (w 0x1ce610782068dd7 0x123439dc15b0901 0x1a3432486590d12 0x23c085448d8d22) (w 0x1cfe04781068e7b 0x2d23a0c0570211 0x110a3a1c3cd011e 0x159c3394745885a))))) (q (q (q (q (w 0xa542d185c28e8f 0xcec14e47498b5e 0x1d36154831a8e97 0x1a023a5c40f0e95) (w 0xf1c378474f85ca 0x1d0e09787428de3 0x1d4634384290d05 0x1a043a9c3350539)) (q (w 0x18cc21b86828eab 0x1a7c29b865a8eaf 0x1d6e14686328eb3 0x1d7634185430cb1) (w 0x8ea3afc19103a5 0xed4335476182b6 0x1b0a3b1c6610cba 0x4223b2c6a30a6a))) (q (q (w 0x1da606a876780a6 0x15ea3b5c05703a5 0x16f414a476d8ac6 0x19c429a867e8b7b) (w 0x18bc29b86448edf 0x190426c86348ee3 0x1dd626c86808ee7 0x168c2d747778d1a)) (q (w 0x1540eb45a38282 0x8ac00c81d68b5f 0x1de60c7827104da 0x4223bdc2e507f1) (w 0x354324877d80a2 0x19b43bfc659051e 0x1e0e1d283228f03 0x1e16137801f04d9)))) (q (q (q (w 0x1a023c3c01b04e5 0x6740e8478980a6 0x1e36028810c8f17 0x15c3c7c28f0c91) (w 0x12d23c8c6810cb2 0x15c0864793833a 0x1a44298868e8f2b 0x1e6629b86908f2f)) (q (w 0x14dc361479b8cb2 0x14ec347479d8cc2 0x12c23d0c6830f3f 0xd8c1f447a388c2) (w 0x55c24884828f4b 0xe2c074807c8f4f 0x7418d47a9843a 0x15d435947ab8642))) (q (q (w 0xfca38cc7190cf2 0x135431f47ad85ca 0x56c24147af8c82 0x1ece0ad81d68f63) (w 0xc7c15787b58046 0x164a3dbc0550642 0x66c0eb47b98ac6 0x1a44244868c8f77)) (q (w 0x1a3a3dec5970b32 0x1a023dfc68506c6 0x1f0e32487c189ce 0x1f1631982930c91) (w 0x1f23e3c45d0d79 0x66c0e947c98426 0xa4c0e147cb80aa 0x137426b86cc8f9b)))))) (q (q (q (q (q (w 0x14fc29c86aa8f9f 0x1b3427086508fa3 0x136c26a864e8fa7 0x12d4233464f8fa6) (w 0x138435e47d38042 0x1aba325c64b0fab 0x12d23ebc623080a 0x1f6e0d587d9836e)) (q (w 0xd7a3eec2f909a5 0x153a3efc2990536 0x21411347e18a3e 0x9ec0c482608fc7) (w 0x1f9e0fd825e8fcb 0x1fa600a801b00cd 0x23c3f5c127020d 0x50c0a382588fdb))) (q (q (w 0x1fc607382868fdf 0x153a3f9c3610a09 0x12f42bb47f5877e 0x160c0fd85068fef) (w 0x1fee0fc85068ff3 0x13ba3fec1d90381 0xc823ffc33303be 0x85c1374801864a)) (q (w 0x9ec2be4803841e 0x201e0c481c4900b 0x1672404c5910b1a 0x50400185a70bb2) (w 0x202e28f86448b3b 0x32406c5830a0d 0x9ec3b6480f8592 0x1fd612387f49023)))) (q (q (q (w 0x1422409c4bd0af9 0x91c11348158a3e 0x20661bf8424902f 0x195240dc14b044d) (w 0xa7232ac67f0312 0x53c0e2481d867a 0x20861fe8576903f 0x208e00f80210971)) (q (w 0x12e2412c2e30645 0x13ba413c01b003a 0x77c0e048298976 0x20b606b83fa9057) (w 0x892417c14f0385 0x20ce12388318102 0x74a404c14f1011 0x74a41ac1ab035e))) (q (q (w 0x20e60b0883782de 0xfca41dc01f03ad 0x17642e2483d86d2 0x1d2e206874a8b8b) (w 0x154241fc2e307f5 0x14742a64551890e 0x210e06b83f89083 0x103c14e87890dc9)) (q (w 0x1d4406b83f9081a 0x1a1421a86810eae 0xb943a8c683085e 0x10bc34284350d02) (w 0x91c34848458d06 0x212603f8228908f 0xea415183c30539 0xb94342484b875a))))) (q (q (q (q (w 0x24c426c6330866 0x35c00e810c909f 0x10c431986850126 0x214642286810872) (w 0x109c215874f0d09 0x215615183aa90a7 0x8408348578792 0x8418c85b890b3)) (q (w 0x213442c84550756 0x214c3438851109e 0x113c4214319908a 0xfea426c0d7020e) (w 0x12f4277484f86d6 0x1a1c049884c90a3 0x1a1421c86330856 0x213642283190862))) (q (q (w 0x35c42cc7890219 0x216e4228093109a 0x21760af81710469 0xc7a42fc789063d) (w 0x42c340831908ae 0x2114049884d0f12 0x216c34284270d0e 0x2186154832290b7)) (q (w 0x1d56340833b0ea9 0xa8c14e840f07f1 0xc7a431c31b06ca 0x1d5443188658032) (w 0xa72431c68106ca 0x103c18e88678546 0x21a61fd87ad0032 0xfca435c40f0539)))) (q (q (q (w 0x103c1f9486d881a 0x21a6436886890df 0x218c434886d0ea9 0x10b421986870d0a) (w 0x2134340885b0c66 0x187218cc8450632 0x7c084484d84f6 0x5bc22b885b83a6)) (q (w 0xe9c154816302c2 0xc0c3aa83c30f12 0x10cc31988450632 0xc0c3aa886d0d0a) (w 0x21c61c2829c90d3 0x21ce17b87310752 0x20b6342882d0c65 0x21d63438427085a))) (q (q (w 0x15c18f486990d2 0x21b4437829c90ef 0x18cc15184330d0a 0xc640b188770636) (w 0x2114434874d10ea 0x10e4218882c90d3 0x1a02416c8690d02 0xa8c18d486990ae)) (q (w 0x21be340875510db 0xe9443ac4570215 0x18cc3c4831f0646 0x1a1421884330d02) (w 0x21e6416884506ca 0x1a1443b84330c65 0x1d543a6886302c6 0x20b418c88450d02))))))) (q (q (q (q (q (q (w 0x113c3be486390f2 0x205c348487b81ae 0x158443fc60310fb 0x14b403e874300fe) (w 0x5c40ba81730756 0x58c0ae82a7028a 0x104414e83c910f6 0x16442c48843081e)) (q (w 0x21e418c86590296 0x1a141b584390c66 0x211441688630862 0xc8c1d2810c8e87) (w 0x1a04319878901ae 0x109c215842d0d0a 0x211441687430d0e 0x20b601181d28e87))) (q (q (w 0x58c0b0816f0e86 0x218e18c88450552 0x58a43cc0d70219 0x10341fb48399072) (w 0xb7c41c82a7053a 0x35c43c83a50046 0x10c431986870d0a 0x218c34084390856)) (q (w 0x743a18319108a 0x743a148638e86 0x1a043aa832090f7 0x218c21684390d0e) (w 0x124c43e488190f6 0x16442c4883908fe 0x180c03f86590296 0x119c010810d011e)))) (q (q (q (w 0x220431983a706d6 0xc6443d80230532 0x10ac34383c910c6 0x10c434282e9108a) (w 0x109c343487d8e86 0xc84172833b0d0a 0x218c3a1887d0d02 0x51c0fb487d90f6)) (q (w 0x5d42cb849a9103 0xe9c1b3846708fe 0x1d541a083c31072 0x2114181832105ce) (w 0x8c43d88630632 0x1d0c429868710fa 0xd941e183a68633 0x10c434282df053a))) (q (q (w 0x1a1c43e8863108a 0x1a023a1c74310a6 0xa7218cc7430632 0x19623a1c3c30792) (w 0x20e611e82470472 0x10e4422c10d0c65 0x205a431c74f0042 0x211240bc5910b12)) (q (w 0x8443186850866 0x218e28f8504908b 0x18ca422c01d1089 0x96a43dc42d0f12) (w 0xbcc1fb487d8286 0x22160c4866c9107 0x1f82443c4b50d15 0xf2c30186911072))))) (q (q (q (q (w 0x1a3c1d583af079a 0xeb418c858906d6 0x20e63c483228fc3 0x1a0c3ab84350d02) (w 0x18ca3f0c8450fc2 0x10ac21686811072 0x1f8642287e10d0e 0x10c434088451071)) (q (w 0x1f8434284330c66 0x20e61bf829c8fc3 0x18cc3ab843910d1 0x2226422886490d3) (w 0x18ca445c40d10d5 0x1a0421c888d81ae 0x1a42444c6851112 0x224628f888f8b2e))) (q (q (w 0xa74434844f020d 0x2224342840d081e 0x2114342888907f2 0x10cc42f863290d3) (w 0x211443484310d02 0x21a6137866c90bf 0x7ce0fa814303e5 0x217c3f0831710e9)) (q (w 0x35c34241f58d02 0x1a141fc81f50862 0x7d642281f50862 0x1d5419a83651095) (w 0x10cc21c86850d02 0x217c0fa86330eae 0x18cc18b810a83eb 0x1a1421884330d02)))) (q (q (q (w 0xbdc226829d081a 0x1f8442f82b903ea 0x35c43d810c83eb 0x109c342842d0c66) (w 0x7d60fa86870856 0x18cc42980530f05 0x1a1c2158681085a 0x214c06b83fb03ea)) (q (w 0x1136343842d0c66 0xa8c1d383ef10dd 0x1d0c206829d0606 0x1e0e2268757881e) (w 0x1f8633681f904e5 0x1fe62c487f9101a 0x1a24422c45d0d15 0x1fe422d84850972))) (q (q (w 0x6c2cb86910a3e 0x422429c68f0632 0x7ec284485f889e 0xdac429885e90df) (w 0x196422683a507de 0x10e431980d70126 0x214e0fa87830d02 0x8c17488450ff1)) (q (w 0x35c347889107f6 0x213c00e885e8ff3 0xe9c15386890ff2 0x24c32c80d710a6) (w 0x1e0c34084390c66 0x1034207829d0e86 0xfda3c1c44d03ea 0xdac3fcc3f30042)))))) (q (q (q (q (q (w 0x1e0c1fb48458f06 0x214c01083f290a7 0x1d5418e48538f06 0x6431984390d02) (w 0x4223aac02101ae 0x20243f0487588ae 0x147c01f845d101a 0x121434886490d12)) (q (w 0x4c42f3859703ae 0x18cc04986590212 0x1a0434584670872 0xb94011801d05d2) (w 0xc642c4875507f2 0x21143478783089a 0x214c1b281f5074a 0x12f43de84ec889b))) (q (q (w 0x75c34586890dba 0x1a3401182e70552 0x4c42cc831f0642 0x1a0418c858d08b2) (w 0x10c43c484270d0e 0xc7a2c4c4330c66 0x13b23aac85f0042 0x53c40b44ed8912)) (q (w 0x1a043aa85888f07 0x10c43c484270d0e 0x113434284330c66 0x1d0c16d831c8b13) (w 0x1a1c34085890746 0x18cc2188789084e 0x7d422686850866 0xc8c01088748b13)))) (q (q (q (w 0x162421986330f12 0x109c34384310d02 0x1a1a3aac44d0d0a 0x202621387e18b2e) (w 0x19240ea81d909e1 0x202434884890f06 0x7d403f83190b1a 0x180c21986330f12)) (q (w 0x1a041a0868d064a 0xc6621386870862 0x1a222c6c19f03ad 0x16243aa82a90632) (w 0x18cc049808f0cb2 0x1a1421884330d02 0xfea0fac1f5089a 0x10d43a7431985d2))) (q (q (w 0x7d4341842f0d0a 0x11340fa8750889b 0x113625e84ea83eb 0xc8a2c4c33b0ea5) (w 0xd0418d474f80ae 0x1d4e0b8815e8ea3 0x14ba3aac85d0475 0xd3414e4783843e)) (q (w 0x20260228108869b 0x13c2406c2050475 0x77c0e148178912 0x214e1028272908b) (w 0x15ea3a4c7490281 0x4c408448758a3a 0xaec155487b808a 0x107c14d84209113))))) (q (q (q (q (w 0x10861998444883f 0xea2448c0210645 0xe2428a489386d6 0x225e1b483f7112b) (w 0x1aa44cc2e30635 0xe6a44dc2f705fa 0x11022c1c5830afe 0x227e1f9889d87fa)) (q (w 0x1fd2441c88307f5 0x81428d47f58a6e 0x228e23e84649143 0x120a452c5310b25) (w 0x982453c2c30572 0xbec26848a98182 0xe941d1838e9157 0x135425e84a2915b))) (q (q (w 0xafc00744a38aca 0x22c606383ea915f 0xf561ec83d50539 0xfaa1a3c3470699) (w 0xd362b882d10186 0x9b21ecc2d10951 0x1112254c215043e 0x44c2fd48b3865a)) (q (w 0x3c03845fb8bba 0x22de15483ac916b 0x22e62b3840107d5 0x219241bc83703ad) (w 0x139c2c948658042 0x16842dd85c69177 0x164a45ec00305a6 0x4b408548bf8a66)))) (q (q (q (w 0x230e10285169183 0xe72462c0cd0211 0x1fc1ce48c7810a 0xf4196830c9193) (w 0x2336045839c9197 0x164a467c4030881 0x9c01248d18ace 0x23560d0885291a7)) (q (w 0x235e0ac84910901 0x110246cc3bf0881 0x5bc0af48db8802 0x237e150839c91bb) (w 0x164a470c40b0881 0x170c14a48e389c6 0x23962b485928b87 0x11ba323c2910c8d))) (q (q (w 0xa44418446f8912 0x239e029810c9063 0x110a474c0530645 0x100421f48eb864a) (w 0x23be097809891db 0x97a478c01d0211 0xfaa479c27b018a 0xab41d348f5880a)) (q (w 0x23e628e857691ef 0x8ca47dc3af0881 0x5140af48fd82be 0x31c1f448ff8466) (w 0x240e15083969203 0x24c482c2ad0755 0x24260bb8238920f 0x1202485c32b087d)))))))) (q (q (q (q (q (q (q (w 0x243e24a890d82b2 0x244629482010a2d 0x244e25c801f07f1 0x121248ac2ab08fd) (w 0xc7a37dc47f0df6 0x245e17384b90036 0x110a48cc0bf07d1 0x109c468491b8802)) (q (w 0x15662ac8234923b 0x126248fc0c704c5 0x170414a492182ea 0x159c21985928b83) (w 0x146c10a852e9247 0xf418749258a2a 0x24a606d83fa924f 0xfaa458c5751161))) (q (q (w 0xe3a495c575018a 0xf0c47b438f80ee 0x24be01184ae925b 0x35408349318962) (w 0x18b6323862c9267 0xe9a323c40d0df1 0x118449749358552 0x64085492f8f46)) (q (w 0xa7c1874937820e 0x24ee1c487829273 0x22e22c6c0510b19 0x15a43f248b9884e) (w 0x1e063c087148fcb 0x20ca49ec2890451 0xa4411248338522 0x2506214839c927f)))) (q (q (q (w 0xf9a454c28d1151 0x10ac22249438ace 0x251e21c88b2928b 0xfa24a4c42711b5) (w 0x150c466494b884e 0x249e21c8926919b 0xa463c3b7118d 0x1684001459f8b3e)) (q (w 0x16862d381408007 0x5022d3c5a90281 0x16b40a045a98b56 0xa562df82948283) (w 0x16ca2d5c5d90b99 0x176c2d345ad8bb2 0xa562ed82948b4f 0x167a2d4c5d70b51))) (q (q (w 0x172c2e0459f8b96 0xe2dd80028b67 0x22c22ddc28b0fc9 0x7c3e944338866) (w 0x170608d89468b7f 0x231a2e5c4371199 0x14c18f45cd8a86 0x176611687388baf)) (q (w 0xf9a2edc5710b25 0x1bac1f447d385a2 0xfb23f2c57b0dd7 0x2141cd48b185a2) (w 0x22561bf8894918f 0x233628b83810a35 0x128a49fc08b127d 0x137c2ed44a385a2))))) (q (q (q (q (w 0x251e26f85928bb7 0x1ea4a6c4050699 0x3bc4a7c0f3043a 0x254e102878492a3) (w 0x14124aac3610a31 0x116c282495788ba 0x256e168894292b3 0xc824aec0c507d1)) (q (w 0x13aa4afc01d055e 0x20c1cd496189b2 0x6b426949638772 0x22924b3c4b912cb) (w 0x13642c949698ada 0x13142d985d492d7 0x17561b18902898b 0x8ca478c8f107f1))) (q (q (w 0x3405c49038416 0x1cf6097873c92db 0xc7a4b7c0d70211 0xb44185497185ca) (w 0x1014408497389be 0x130c26087489023 0x130e1b083a88983 0x1f123a4c56d07cd)) (q (w 0xd843e949758256 0x25e604783a892ef 0x15da4bdc36107cd 0xdc41d345778a3e) (w 0xa9c247847e92fb 0x2606087844292ff 0x11fa4c1c45b0a0d 0x11844bf4985854e)))) (q (q (q (w 0x262604783aa930f 0x12ba4c5c4611249 0x2441d5498d88c2 0x264600e83f8931f) (w 0x264e26382dd095d 0xba44cac0d107f1 0x174e2d185d2932f 0x213a4ccc2a7074d)) (q (w 0xba41fc499b81a2 0x12e24cfc0db133b 0xaf424049a18342 0xcac22249a3890a) (w 0x14bc10d88fe934b 0x9c4108820891ff 0x1b7a4d4c273134f 0x33c13846df859e))) (q (q (w 0x22924d6c1a11357 0xa9c4be48a58ac6 0x81411949af8532 0x26ce20584429363) (w 0x26d620a84130539 0x12bc25c82fb12c9 0x16a42da818a92cb 0x16d606b899c8317)) (q (w 0x12024cec32b0885 0x83c10549b782ba 0x11124dcc23b0472 0xf3c1d549bb875e) (w 0xe449c49bd854e 0x1bf249cc10d0756 0x131c25746fd86fa 0xf3c1e2829c937f)))))) (q (q (q (q (q (w 0x270e249847e9383 0xa724c2c4931309 0x1b8a4e2c3db07ae 0x2512371c38505ee) (w 0x87c29649c7875e 0x272e00280ba9393 0x145a2eac5390ba9 0x12f44b045598ab2)) (q (w 0xbd41f949618656 0xbdc14e49cd85f6 0x2746102826e939f 0x274e29482030a31) (w 0x23f24eac36d0a29 0x11844c249d7840a 0x276e154847e93b3 0x1be24eec363072d))) (q (q (w 0x12419149df86fa 0x16f42e282d293c3 0xe241c086f885a7 0x17161db88c68b7b) (w 0xc82463c049063d 0xaa44f1c74d003a 0x279e064810893cb 0xfe24f4c21f04dd)) (q (w 0xa8c4be49eb936a 0xe144ef49ed8532 0x15de2b1857693bf 0x26fa4f7c2e710c1) (w 0x21941fc49bf85b2 0x27ce172874c93e3 0xc6a3b6c51f0ed9 0xe842b049f585ca)))) (q (q (q (w 0x27e6167831e93ef 0xfa24fdc2f310e1 0x36c46a44c38986 0x27fe173831e93fb) (w 0x149c28a4a018092 0xc6a502c3671407 0xcdc40e4a0785b2 0x282619e886c903b)) (q (w 0x422505c2cf1285 0x283e1918a0d8042 0x24d44f283671039 0x284e15187aa9423) (w 0x8441034a15867a 0x20e61798838942f 0xfa250cc29f0739 0xa7c40040fb81f6))) (q (q (w 0x286e1be83709003 0x287623f82c70df5 0x270a50fc0190645 0x5bc0ae49c3854a) (w 0x288e17c829c9443 0x1b92512c3250de5 0xd8c1cd4a2785ca 0x262637889889453)) (q (w 0xe9a515c71b0b25 0xd8c3a44a2d8546 0x28be0fd893c8e93 0x15ea518c3331365) (w 0x2340854a338816 0x28de22d8470946b 0x130251cc04d0215 0x13c2260c5250a46))))) (q (q (q (q (w 0x118437d4523890e 0x14bc0a384d28a4b 0x28f621484409477 0x74a51fc65d0ec6) (w 0xfe2520c4b509ee 0x67c25a4a43913a 0x1c7c1548720948b 0x29260cd8270948f)) (q (w 0xeaa525c04513cd 0xe542224a4d879a 0xe5621a8593061e 0xea2527c4030885) (w 0x9ca4ddc42b1376 0xefc4a44a51833a 0x295623084b894a7 0x214251ec3b71479))) (q (q (w 0x9a428c485189aa 0xedc214844494af 0x296e0d0827294b3 0x204a52ec5690cad) (w 0x15418f48138aca 0x298613e814894bf 0x105c14e4a6384fe 0xb643744a658832)) (q (w 0x9c410882728dd3 0x28860e58a2094cf 0x1452534c4031295 0xc6a535c38706fa) (w 0x116c4314a6d85ce 0x29be0f581d290c7 0x74a538c19d04e1 0x11845354a7389f2)))) (q (q (q (w 0x29d60f281d294d7 0xdb253bc0550645 0x5840eb4a7986fa 0x140c4514a7b906e) (w 0x9ec28e8a3294fb 0x21ae1c2886a94ff 0x422540c1eb03a9 0xc82541c0cb0256)) (q (w 0xa2c2c94a8580ae 0x1b40bc88ae950f 0x5d40b048af80d2 0x263423089669513) (w 0x80c294851692cf 0x2a360ab81d09517 0x16ea514c53b1451 0xb441f54a8f818a))) (q (q (w 0x2a4e152829c9523 0x129254ac1210c2d 0x641fa4a978312 0xb9418d83230dc6) (w 0x2a6e19e831a9533 0x2a7614e82f9122d 0x121254fc8290969 0xbdc432481b9036)) (q (w 0x2a8e19288509543 0xa1a552c2f106ad 0x2aa60d78aa78422 0x273a555c0d50219) (w 0x273e1fd83f906fe 0x1d3c43b8aad8572 0x1f7a557c2e501ae 0x8541034ab189fe))))))) (q (q (q (q (q (q (w 0x29ea559c51b0a2a 0x117423a4ab5803e 0xc8437e83aa956f 0x2ae615d82ac8dfb) (w 0x146a55dc3ad0752 0x85428d4abd86d6 0x146a55fc36b0a2a 0x2b061b58abf040e)) (q (w 0xda561c19b1351 0x1442dc4ac581ca 0x2b260ad8238958f 0x8c0b082a90e9d) (w 0x15c0ea81d302e2 0xaa40118a7a9597 0x7da566c321063e 0x14c5074acf8b2a))) (q (q (w 0x12140ba815c941f 0xcbc4144ad188fe 0x2b5617d84d295a7 0xc7a56bc2a90909) (w 0xa72556c323155a 0xaa45684ad9854e 0x5c4105823495b7 0x2b764dc815f028a)) (q (w 0x7c56fc4f50969 0x5440a6859c95c3 0x54622d8474829b 0xd7a2cec1df0bc9) (w 0x1bf445b4ae385ee 0x120a37ec2a910c2 0xfc0e14ae58552 0x2ba624c856095cf)))) (q (q (q (w 0x2bae0d681b90049 0x152a576c1b709a5 0xa9c1d54aef875e 0x284e3988a1295e3) (w 0xfe2579c2e51559 0x2bd6494836f06fe 0x244a4fcc32513f1 0xdfc1b7491392ca)) (q (w 0x2be60a786ba95ef 0xaba57dc33d055d 0xaec1574afd857a 0x2c0622e850695ff) (w 0x2c0e25882f50971 0x2c1601f80430bc1 0x2c1431a803b0bd1 0x1a544a48692960f))) (q (q (w 0x2c2e19784f09613 0x18ba3c7c78f0cb1 0x1a12586c293051e 0x2be43304b0f9292) (w 0x22c2a1839a95f3 0x18cc08d85e69623 0x150c2e24b138d0e 0x2c5626484b08b8b)) (q (w 0x2c5e32f85430d41 0x2c0c2588aed04e1 0xb04161856095db 0x1a0402186329633) (w 0x2c7606c82729637 0x74a408c51f1021 0xd8c4a54b1f8032 0x18b6586862c9643))))) (q (q (q (q (w 0x9c2586c0d504e1 0x2c7c1394b23963e 0xdc2592c1d10456 0xcbc4284b2786fe) (w 0x2cae20288129653 0x2c7a22fc5ab08bd 0x1de433645ab83ca 0x9340a487c50eb6)) (q (w 0x86a3bcc7150492 0x1a3c10dc517119a 0x1de40d78b24965b 0x934336819b0292) (w 0x1d6c3e287150492 0x2c960b081d08ef3 0x196414487bb0cd9 0x1e3c02887bb8f1e))) (q (q (w 0x11741ec4b2f8ef2 0x2cce2cc86869663 0x2c06347851f1601 0x74259ac08d0475) (w 0x110a59bc1e50322 0x20345804b39865a 0x2c06324828b0cda 0x2342c585850f1a)) (q (w 0x2034284868e9677 0xfa2284c58b0b0a 0x26e41b586850802 0x1a0c4bc83610a12) (w 0x16442c283af076a 0x162c2a780bf011a 0x28c42f345099676 0x43c093812d0c3a)))) (q (q (q (w 0x2cdc028868d0216 0x2034336828b0c92 0x1644284851f0d1e 0x1445804509811a) (w 0x1a1a2a7c58b0b0a 0x153c284810b025e 0x5243488b3503f2 0x924128824d011a)) (q (w 0x1a243bc823d165e 0x1514115821a8a13 0x86a2a7c51f0d1e 0x1a3c2a78259041e) (w 0x5c424e84630a3e 0x5822a7c5450a12 0x11d2518c50902e2 0x11d62c7858b0542))) (q (q (w 0x14162c585850a09 0xd841d68ab912f1 0x117423a86830a0a 0x2cb4181814b0d12) (w 0x8ac3bc808d0a8a 0x118c2a785091462 0x1c343414475893a 0x4bc058868712f2)) (q (w 0x2c63bc823d0b16 0x42c282c05702bd 0x141448c810c9573 0x2c430e8361080a) (w 0x11d43408ab9024e 0x1de404685910b0a 0x153c2848a3102e2 0x11d604688788163)))))) (q (q (q (q (q (w 0x1a1423a805102bd 0x5c43bc8a310162 0x9440b040b18a12 0x14240b880b10d22) (w 0x83c10b88688163 0x11d632c82590512 0x19b413981ab04dd 0x56c0a486490516)) (q (w 0x5c423a82490456 0x83c11582588a0b 0xa243c0450982e2 0xa2c336454f8cb2) (w 0x1e060ad864901aa 0xa24434c0d50cd9 0x1e423c0c7810cb2 0x1a1c086840b1672))) (q (q (w 0x4bc053861d0bce 0x153c0878127025a 0x1de405887810b22 0x153c12885048a9f) (w 0x2c605887790f02 0x2192282c7110cd9 0x1a043c4810d11d6 0x102c59c840b0b22)) (q (w 0x29c30e85e70d0e 0x43c093812d025e 0xaaa053c7790b22 0x29c499454f9346) (w 0x19223c8c66d0ef2 0x23ae145887980a2 0x1e3a3c8c7790f22 0x1e440468a3180a2)))) (q (q (q (w 0x2343dd4ab98ef2 0x22e616888b88f77 0x29c55c87bb0215 0x9ca053c7790162) (w 0x1db2058c22b01aa 0x28cc34347bb880a 0x9d42c28107025e 0x354138827f0c3a)) (q (w 0x1a44406868f0a3e 0x65c3bc80b104a2 0x9240a480a70d16 0xa2c336878f049a) (w 0x1184242428b8c92 0x1a2415086829467 0x20d4138866c9573 0x19640a482890326))) (q (q (w 0x2c06128825304aa 0x432597c4610901 0x19623c8c7790f22 0x19b40a482890492) (w 0x6740c98177166b 0x28da59bc1d703aa 0x6cc34684b10912 0x162c124814903ca)) (q (w 0x52c053868b0b1e 0x1e443c0868902e2 0x28de14581c70ef2 0xa2410b826d0cd9) (w 0x71c51b865904b2 0x142434881710516 0x6740c98b348a13 0x1a1447a861c946f))))) (q (q (q (q (w 0x12d406c80cb059e 0x52414481b30cda 0x142412882530cb2 0x1e4405f85910b0a) (w 0x5c451b81d30ef2 0xa2c053868b166e 0x94e3bc828b00a2 0x5c406a8b0108e9)) (q (w 0x1441448b370cda 0x94c046878f0cb2 0x29e3bc80a70d16 0x742129c21704d9) (w 0x2c82145c17702e2 0xdfc1b644758b0a 0x63c41a82708a13 0x94e10782528ef3))) (q (q (w 0x1e460bb8171039d 0x23d619683330d35 0x42a51bc0d50ce9 0x100c23a4b01825e) (w 0x24c3c0875488eb 0x29a62c28a689643 0xd8453484550d0d 0x11ca22ac6850c3a)) (q (w 0x163c2c58b358f7a 0x2cdc5348686966f 0x1a2422a83ab053e 0x32405f861d0d0a) (w 0x52c00c810b01ae 0x2c840ad8abb06c2 0x4fa22ac0930456 0x219458f806508ae)))) (q (q (q (w 0x7c0538b2108aa 0x24c00c810b0192 0xefc30444558456 0x75c28246098d72) (w 0x115600c801f08aa 0x2b1a459c5911165 0x43222ac50508aa 0xa2432c4a699076)) (q (w 0x186a59bc66d1643 0x2cda59dc6750806 0x85c1354b3d88aa 0x2cfe3c88257041e) (w 0x2cfa5a0c19b1679 0x2d0406a80510b72 0x252a59fc0a7167a 0x404138494b8802))) (q (q (w 0x1e3c0588b3c9683 0x165c09f40b1967e 0x29c127814904fe 0x10043b64b438f1e) (w 0x1a14343868f0d22 0x25d41434b4584ea 0x2d0c12d8143168a 0x41c107880d008a)) (q (w 0x8ec59e8267021a 0x2cfc3c78093014e 0x96c0a182869687 0x8ec10789750b2e) (w 0x26424bac78f014e 0x2d0c4ba813f01ce 0x99c0868045020e 0x2cf405380930476))))))))) (q (q (q (q (q (q (q (q (w 0x2c45a08b3f0f1e 0x1e3c0498933167a 0x16e2058cb3d167e 0x2cf4058893381aa) (w 0x9c2058cb3f0f1e 0x6c086497581b2 0x2c45a1c0931683 0x2cf406a8b3f0f1e)) (q (w 0x100420586208163 0x9c259fc441167b 0x2d1606a81090036 0x213a5a3c2a10cb5) (w 0x163c2784b49803a 0x2d36065877c9697 0x25525a7c3331235 0xa6421149558a3a))) (q (q (w 0x2cf43eb4b51852e 0x1af440986be8faf 0x2d5640986b496a7 0x1c525abc45b0949) (w 0x2541d4477f8efe 0x2d6e244847096b3 0x2d760cd804703a5 0xd3c14e4b5f83ce)) (q (w 0x7940a44b618692 0x2c7a5b2c1e916c7 0x2d9e1368273035e 0x13c25b4c1931629) (w 0xa5c1ae4b6b89b6 0xa6c1ab435b86b6 0xa2c00d81d486bb 0x5225b6c17702e2)))) (q (q (q (w 0x25a25b7c1ed03de 0x15d44ae4b718862 0x2dce1a8829c92bb 0x25f25bac0d307ed) (w 0xb1c24d4b77855a 0x18e22afc55f02fe 0xcdc5034b798802 0xb1c15d86ec96f7)) (q (w 0x2dfe0ac820696fb 0x14025c0c4950901 0x126c4db4b838922 0x2e1e10d8234970b) (w 0x81a5c4c5990c75 0x123c14e4b8b8472 0x6ec5684b8d898e 0x2e46171831e971f))) (q (q (w 0x2e4e1a1804f063d 0xa125cac5690c61 0x126a141c283028e 0xee430542858586) (w 0xedc3614b97876a 0x181a5cbcb970c2a 0x146a351c6a3077e 0x14441054b9986da)) (q (w 0x13f40e94511842a 0xd6224cc2c30932 0x1ab21acc2990536 0x2572351cb970d46) (w 0x144411a4b9b8806 0xaf447b45118752 0x6c0e84b9d874e 0x158415e8920973f))))) (q (q (q (q (w 0xeac11c851102b6 0x1a0c05885950126 0x1a1c1df83b70d22 0x1a22288c3af0c06) (w 0xa7c0a5815b166a 0x24c22a83ab0472 0x180c34883b90d06 0xebc31985110b2e)) (q (w 0xa342c7858b04ba 0x115612e85051642 0x1582288c0510215 0x1c5c2d586911242) (w 0xe0c1c6810d003e 0x1f240a480510532 0x158238bc3af0426 0x1a0c1da869114fe))) (q (q (w 0xa5c16582bf1312 0x187438b80b9001a 0x144409681270d0e 0x8e411a815502b6) (w 0x16141d78659011a 0xa2422a8505014e 0x144580428984ba 0xa242828b37011a)) (q (w 0xa34319845504ba 0xa3602a8acc8513 0x75222ac19f0e69 0x5d40ea4511973e) (w 0x13fc0e9471782f6 0x4fa39ac865003e 0x25024c4c0650de2 0x162c55b4a7f8542)))) (q (q (q (w 0xafc0064ab78b1e 0x2c0617c84b4959b 0x2cd613d80c104bd 0x1c9a5cfc0750179) (w 0xf24435472789c2 0xa5c14d83de90d7 0x27261c489c887bf 0x28a2588c4371621)) (q (w 0x10c41a64a29885e 0x23ce2b388f2869b 0x17524a6c4311299 0x136458545d58862) (w 0x2a5e2b98a969617 0x258a2e6c4290b99 0x10bc1f64437886e 0x2e86213844292c7))) (q (q (w 0xe5a226c4d50899 0x15d45434ba3886a 0x206e29b881a950f 0x1c525d2c4270881) (w 0x10a42e24a319462 0x17161e789ec8853 0x2a5a4cec42b1339 0x10ac4d249ed89c2)) (q (w 0xf6626f83d8934b 0x176a215c42b12d5 0x14d421b45db8862 0x277621789dc886f) (w 0x145a3a4c42f0e91 0x11ba297c8cd0a5e 0xff41fb446f89ae 0x2e9e15586ec952f)))))) (q (q (q (q (q (w 0x2a225d4c2e31559 0xcb430f4bab88f6 0xa0c1104bad8bbe 0xa0e13d876c8443) (w 0x1a025d7c19f03a5 0x4343ad45d58baa 0x2ece4a086869763 0x162c15088c91761)) (q (w 0x56c34482890b22 0x75400f85b90d06 0x14140288b2103a6 0x1d3a5d8c75b04ba) (w 0xe7257dc87715f6 0x8d25dac5910b16 0x6440a44bb78422 0x23ac3ad4bb98402))) (q (q (w 0x1d6c00f810c91d7 0x2ef601187069777 0x2ec43408bbb0126 0x7540ad81d30eb6) (w 0x9742828b2111d6 0x24c46f868291d7 0x7c58f4bb180fe 0x2efe16789629777)) (q (w 0x126a5e0c11f0c39 0x29fa5e1c4811346 0x8c18f4a7f8b16 0x2f1e02889e6978b) (w 0x16e242dc05110b5 0xdf4028837101ae 0x56c0498abb0756 0x2f2e28984649793)))) (q (q (q (w 0x23125e6c08d020d 0x41a462c0cd1322 0x174c24549918032 0x23ac0ec8b4a8ba7) (w 0x2f3e1fe876c9697 0x187417288cf0d09 0x1644506810f0252 0x1d6c340804b0512)) (q (w 0x8bc0eb48cf8e22 0x1a04467887697a3 0xcac388875b0bce 0x1162467c3250666) (w 0x1a400782c916a2 0x1a0419785e703ce 0x324009808d10ee 0x424085802101ae))) (q (q (w 0x1a0a5e9c051064a 0x1e542dc807f176a 0x1a045428865053e 0x2f4c09885e7065e) (w 0x23ac59082890d0e 0x1c4402888cf064a 0x17bc1978694919f 0x233e467875a97a7)) (q (w 0x134a5eac20108cd 0x2d2a5ebc4b11606 0x21443454b4b919e 0x12d4010810c97b3) (w 0x233c0ec88510d16 0x1c440d480510366 0x5dc590824b0292 0x1445e8875b11d6))))) (q (q (q (q (w 0x5240d4875b0e22 0x23ac0bb8b210496 0x153e2a7848497a3 0x221e16782d1110d) (w 0x1c1a5e8cbd10d21 0x23b43434bdb85ce 0x233c14485910b2e 0x2abc34048ed8d0a)) (q (w 0x119c28983fa97bb 0x1a2453f87e097bf 0x1fc3418bdf0a9e 0x7c11c82330b72) (w 0xa240e481c70046 0x1d6c4768bdd0606 0x72659088eb0e22 0x14406b88c90219))) (q (q (w 0x1c4414485910b16 0x1ecc34482a10eb6 0x16e43418bdd0392 0x2c84476805101ae) (w 0x2b120e4c75b0e22 0xfe40d8806105fa 0x724174819f004a 0x23b402880d70212)) (q (w 0x1d6c38888eb0d22 0x205c344406197a2 0x2c842c78ac90363 0x233c38888eb03b2) (w 0x56c34441c980c2 0x2d2c10784890476 0x724053817704b6 0x151438888eb1642)))) (q (q (q (w 0xa7c4a041c980c2 0x21ec3d888178d0e 0x12240fb801f0d12 0x2d2c0a381d7090e) (w 0x162c0bb825b045e 0x1fc27488eb0512 0x14404680610a8a 0x72404986830e22)) (q (w 0x2f0a12dc75b1642 0x1ec2464cbb908ce 0x162c464817b1432 0x13a447582890b22) (w 0x8cc049868300fe 0x1842a281d704b6 0x1d6c0e4858d00a2 0x163c0d887111642))) (q (q (w 0x18446788eb03b2 0x7240ad81b08393 0x1c4447581d90b1e 0x1865908061119e) (w 0x12042a784fd10ed 0x16442c58a188363 0x2c842dc86830512 0x7242a887b08393)) (q (w 0x1a4411e82890b16 0x83c11d807f0496 0x7c0f481e50292 0x1a340ad805103ae) (w 0x2c84475871100c2 0x6c423382010466 0x75c011801f0b72 0x7a40a480510b1a))))))) (q (q (q (q (q (q (w 0x2c840ad868d03ca 0x6c6030871111d6 0x1a0c15082891769 0x6c43448b210b72) (w 0x72403f810c8393 0x1c4457d86810393 0x16e40d880610d1a 0x237c340425b9642)) (q (w 0xa242c8858b05ce 0x1fc59085b90d06 0x15460d88689021a 0xa242c583411765) (w 0x2e62464c0610d1a 0x1a3c46487b70532 0x1a0c3888b21156e 0xd0422286869193))) (q (q (w 0x232414f8a85064a 0x1a041728109021e 0x75c0a582310392 0x1544011868b08c6) (w 0x16e412d810d00fe 0x1a2459082890b22 0x1c44030868d0362 0x1c44010874e8393)) (q (w 0x262405c425b8392 0x42c10980c9027e 0x340588093046a 0xc4c15c833715f6) (w 0x7ac0d88b210682 0x1a340f481e50292 0x724475871100c2 0x2c411a425b84b6)))) (q (q (q (w 0x1a0412d88648aa3 0x162c4ee425b8392 0x166409f48c98512 0x80411a80a70216) (w 0x7940a481eb1642 0x1c44030868d03d2 0xa64156406191d6 0x2c841b983711792)) (q (w 0xa8446448cf8e22 0x237e55d86829193 0x18434788cf1192 0x35c06481d70d0a) (w 0x6c43448711003e 0x2ec412d83030392 0xa242c8858b04b6 0x1440d886891642))) (q (q (w 0x129a030c75b0e22 0xbd426841b185a2 0x96e165800e8393 0x86a144c0910469) (w 0x564231421b840a 0x134610289b10a5e 0x26c2388c4190e85 0x5223adc9d702de)) (q (w 0xe0429648c983fe 0x23ae28f86d2919f 0xe7a476c02104e1 0x14522c8c5910b16) (w 0x102c4ce498986d6 0x286606983f893bb 0x12d253fc2e91251 0x1ecc2324a8595aa))))) (q (q (q (q (w 0x9c413f88c8956f 0x7fc1354ac584e6 0xb3c25a4afb84fa 0x2d2e102826c9643) (w 0x21c25ccc01904e1 0xaee1d483ad0576 0x9ca5d8c4871615 0x7fc2964bb38032)) (q (w 0x33c57d4bb5840a 0x2f26413870895f7 0x2c2a5e8c1ff050d 0x6cc2584b0b83be) (w 0x17825f0cbd717bb 0x56c1194be383be 0x2a5e1b08a9697cb 0x23225e2c01b1789))) (q (q (w 0x2f9e11a823902b2 0x25561f489550af5 0x15ea5f4c2a10c69 0x147c2bc4beb8ace) (w 0x91c3f14bed897a 0x94c14581488fc7 0x92c127814897df 0x27a64f488c297e3)) (q (w 0x2fce00f8023109d 0x1b125fac06104c1 0x18825fbc4e509c2 0x18439346218182) (w 0x2fe601d87cc8e4f 0x15cc0c484e1094d 0x9862b9826097f7 0xa723f3c56f0fcd)))) (q (q (q (w 0x31c3104bfd8696 0x2ffe16884328c43 0x300604283b71451 0x15ae2b7856b0cf1) (w 0x181a601c5410d91 0x1802303c08b0102 0x18060fa867511b2 0x236606280c70c2d)) (q (w 0x181c2ff80830cb9 0xec03081c08bff 0xfda303c4e10312 0x30161b588830576) (w 0xb1e15e82c70db1 0x301e15c82c10db1 0x1b6423b82e51739 0xb1c14e89fb112a))) (q (q (w 0xdac1fb8883109e 0x2e7621c8310858f 0x97a604c08b044d 0x2f2c139425f80c2) (w 0x24a406d81a10972 0x302e2b286bc9797 0x230a606c5670d5d 0x1f8a607c21b0aae)) (q (w 0x13dc5f047e3829e 0xbfc2694be18962 0x11b40b4848a85ff 0x139c02187cc82d3) (w 0xbbe17782d288db 0x3c407680350835 0x304627285928917 0x18ca437c36310dd)))))) (q (q (q (q (q (w 0x150c3554c138526 0x1b743464c158a7a 0x139c2708698982f 0x1a40bc81f09833) (w 0x81428c4c1b80da 0x307e0258a6e983b 0x308615084e3061d 0x1b243ec14710f9)) (q (w 0x3ca611c1b90366 0x1140854c2587fa 0x30a617484b8984f 0x2c8a203c4070b65) (w 0x279a2d9c19d17c2 0x6dc5914c2b8096 0x6742588bd717c2 0x30be0248320985b))) (q (q (w 0x81429781a10951 0x10242034c319186 0x30ce0ad8510880f 0x2d125b3c19b16cd) (w 0x9c0764c358256 0x56c0cf85ae986f 0x30ee02581089873 0x1d7a61ec827175d)) (q (w 0x1540e9475f808e 0x24c2620c19f187f 0xba45e54c4389a6 0x3116069877a9797) (w 0x2fba4b8c04912e1 0x2dd2623c87d0336 0x18447247f38fe6 0x2e060ab8b8091cb)))) (q (q (q (w 0xdb2624c0610b25 0x97a625c51b119a 0x9ec5954c4d84f6 0x15a40308b34989f) (w 0x10b6216891a966b 0x1f9a37ac0610de9 0x2b8c18f47e780c2 0x116c4f64ae38dca)) (q (w 0x9ec06087e693db 0x314e02181c498a3 0x18da020c0410b3d 0x9d43f3459f8bfe) (w 0x20ae01d882a8c6f 0x2ab262ac4610a9d 0x315e25c8827003e 0xf0614a85c90781))) (q (q (w 0x17260d481b30969 0x1b25b9c34b16e5 0x14c435540338066 0x24360bf890c8d57) (w 0x8ca62cc3fd1339 0x240a62dc211042e 0x1d41404c5d82aa 0x318600e85c898bf)) (q (w 0x1c7638e87cf0d89 0x1f3e2b285670d65 0x1b5a35bc5630d6d 0x1ae2631c5350a76) (w 0x252435c4c658802 0x31a60cd89aa98cf 0x2552635c07f1451 0x75432449558ace))))) (q (q (q (q (w 0xe40a581bd18db 0xe4c1f441bd83b2 0xf942c143938882 0x15441b43e58882) (w 0x2fae2008bea8b07 0x1b3a35bc5670d6d 0x1b32637c5650ac6 0x150c49f4c71933a)) (q (w 0x31ce3e18592927f 0x1ad263ac4e70d29 0x135434d4c7789aa 0xcac2fa4c7989be) (w 0x1a5a47ac8f50bd2 0x120a63dc4e709ca 0x6dc5534c7d892a 0xe245da4c7f84e2))) (q (q (w 0x150c29f86629903 0x100419686929907 0x74a642c441088a 0x32260c78c8783c6) (w 0x17f2423c8470c05 0x322e1c885ff010a 0x28a2646c4df0c1d 0x2fdc2c94c8f8116)) (q (w 0x20be272882e9923 0x324e31384031749 0xe4e2c9857f0725 0x325627384db0d35) (w 0x179a64bc2e90969 0x248a64cc681007e 0x176c31f4c9b8a82 0x2e862008ba0993b)))) (q (q (q (w 0x17b264fc9230d09 0x100434245ed8802 0x328e4ce868c9943 0x329631480c30d69) (w 0x246a653c5371245 0x15d41c9491b865a 0x5644814393818e 0x32a6470861a9207)) (q (w 0xca655c1591361 0x654138403383da 0x32b61da894883db 0x1b4435983b51925) (w 0x32be10a81489927 0x32c632684610c9d 0x317e0798c5f01dd 0x3ba659c0210601))) (q (q (w 0x32de2098cb580ee 0x1a7232ac6550da1 0x9344e54cb98a62 0x92410082889397) (w 0x32f601380689977 0x32fe3ed84d30969 0x1ab2659ccb301e5 0x1b32355cc630d56)) (q (w 0x12f434d46ad8aca 0x298430f4c638d32 0x1a942a0865c8c3f 0x14ec364465d9906) (w 0x18f2352c7d10d4a 0x2da3e8c6450a66 0x57a660c3d700ee 0x1004359415f82e6)))))))) (q (q (q (q (q (q (q (w 0xa040da80ee9987 0x331e24b829c998b 0x1a12664c79b0b25 0x14142c94ccb9452) (w 0x30462998c10999b 0x247a667c1150c39 0x36c139491f8312 0xd8c07d8a2899a3)) (q (w 0x334e2b7866c81f7 0x18ba66ac1a90291 0x198a66bc6430a7a 0x19a266cc53d0a72) (w 0x172a601ccd91806 0x164a66dc3b50542 0x6244544cdd8e42 0x1ae429b865e99bf))) (q (q (w 0x45408d85de99c3 0x338e0ae8bc28237 0x1ae25f1cbe30c81 0x19fc368862b151e) (w 0x33962b48678951f 0x2eb622288e11759 0x19921eec37d07b9 0x1b322b9c6570ae6)) (q (w 0x18fa673c67b0312 0x2940c14ce98aca 0x249e196892699d7 0x46e08d8a950bc1) (w 0x19ea54ac32b10a1 0x15bc321459d8b3a 0x1d1e2b487468c87 0x14dc2fc4ced8b26)))) (q (q (q (w 0x15a42b1867c99df 0x33c62b386b08cfb 0x1912679c1130c45 0x180a67ac63d117e) (w 0xedc1f24cf78232 0x1a7a041c0830b26 0x2a421f2c605077e 0xefc2ee4a918ae2)) (q (w 0x110c1f2832d0bf2 0x6b44c64cf98882 0x100467c4cfb94aa 0x1a8429f86b099fb) (w 0x1ae429a86a099ff 0x1aa429a86d48d43 0x340e631857c9a03 0x3b4079838b00f5))) (q (q (w 0x341e46a84629a0b 0x30c2672c56519c9 0x144c4b24c3188c2 0x2142684c3f907f6) (w 0x77c4284d0b8666 0x1f7425a4d0d8666 0x3446200899c9a1f 0x33f42f686091909)) (q (w 0xbcc01245ed99f2 0x321623e83ac8c13 0x19fa67cc2f70835 0x2182689c6770a66) (w 0x14cc3644d158092 0x14e436b4d178a62 0xfd606883f49a33 0xc0268dc5310bf1))))) (q (q (q (q (w 0x2cd43154d1d80ca 0xb9c4f04d1f8cfe 0xa144f989ae9a43 0xaa44ed8a1d0df6) (w 0x1bee0a28902850b 0x240e68b8d190d95 0x14c436a49f38b26 0x32e665c869e9a2f)) (q (w 0x1b4c68cc5390d8d 0x1a5c29c869c9a47 0x349615483aa8d3b 0x19ca693c2a90dfd) (w 0xe8c4444b3b9676 0x2dc1c187c89a53 0x34ae04882890752 0x34b60ac817b0901))) (q (q (w 0x31bc4cf8af714fd 0xedc4594d2f8d6e 0x175e17285d69167 0x34c62ef83330c51) (w 0x41a3b3c0c90ecd 0x14c4ff4d338192 0x25be022896e9a6b 0x133c26682f91845)) (q (w 0x28360228a0c899b 0x1eee30d87bb0ce5 0x308e02280930215 0x19fa69bc0530df9) (w 0x35c60246018c02 0x24de04989369a73 0x19c03682c5001d 0x25761b0895c858b)))) (q (q (q (w 0xbfa12dc18104b5 0x24c2a842ff8372 0x305e0dd8c168aa3 0x322a3afc1e30ebd) (w 0x1841314c8b8446 0x23ce03088f284c7 0x3082130c06104c1 0x10c44b94435886a)) (q (w 0x2e6e2138b9a92e7 0xf62525c1291495 0x150c60443d98ae2 0x27a60ff89e89843) (w 0x20125a7c427169d 0x85c5db48058ad2 0x21be2b6886e976f 0x247a417c28f105d))) (q (q (w 0x139c0e0491f8ae2 0x22ee21c88ba9a77 0x1342213c427149d 0x10e44b544d1828a) (w 0x3ee21780fa8873 0x1cd2217c4610a29 0xa44610473580aa 0x13b626b84ec92d7)) (q (w 0x19f2218c4311521 0x150c4374a4f9a5e 0x247e030891e90df 0x109a45dc2931175) (w 0x15945f64427822a 0x3ee2b680fa9523 0xd725f6c01d15e9 0x404499435d8532)))))) (q (q (q (q (q (w 0x6b60d681488203 0x17ae2f585350bf1 0x1af2610c8f5087d 0x2fa431e4d2f897a) (w 0x19dc150866e97d3 0x34fe0ef8b289a7b 0x350601d81df0f99 0x62467381df0be5)) (q (w 0x350e26d81c299cf 0x1db22efc1170bbd 0x351636186c10fae 0x177a2fdc5fb0bf9) (w 0x10d22efc5fb0222 0x204c33c45fd865e 0x2f5e0db8bd69a8f 0x1b0a3c5c1550f15))) (q (q (w 0xed433a4c6798ce 0x138c34d46718ce2 0x164c370c6e10d8e 0x352e1da8a289a93) (w 0x1b2268fcd1f0c89 0x1a52364c6cf09ba 0x18ea367c6bb09c6 0x46e08d85ef19e6)) (q (w 0x19d2679c05517b5 0x137433b4ca99952 0x13743594d4d8cf2 0x31bc4f94d4f8d62) (w 0x354e02889329aa3 0x17926aacaa3063d 0x51462e4d57969e 0x2b5c0ba828498bb)))) (q (q (q (w 0x147c283428593b6 0x356e1b583f29ab3 0x19224ccc9990539 0x22544924c919922) (w 0x357e1b587f91abb 0x7f42d8800102a5 0x69c10681670b4e 0x1c9c48f8261038a)) (q (w 0x606384e10312 0xc020a9c4df0d2d 0x4742f040318062 0x59e2ef85fb0c2e) (w 0x69e35f84d70d75 0x1afa0fec6430c61 0x83636a86a9076a 0x34ea2d3c6710cfd))) (q (q (w 0x177e2f785b1807e 0x10c2fdc0610001 0x19c60c781488c87 0x23d26b0c1550a21) (w 0x27fa6b1c32513fe 0x1b82687c2e71a1e 0x2d226b2c71d1882 0x359e5f981d3163e)) (q (w 0x10d25d7c047175d 0x33dc3194d698656 0x35b609185e69ad7 0x9aa6b7cb1b0389) (w 0x27a42974d7184fe 0x81446a8d7388c6 0x81442e880c9aeb 0x2cfe0678b3e90bb))))) (q (q (q (q (w 0x12d418f81b30fb9 0x67c173805503a6 0x35e6067861c9aef 0x35ee31981151aea) (w 0x23026bec0cf1ae9 0x1245ed48c18096 0x360606889ea9aff 0x166a6c1c02700d9)) (q (w 0x11d430e4d858876 0x361e11881d688eb 0x1a0c30180a70511 0x4326c4c3b5077e) (w 0x4546bc4d8b808a 0x35e606a81158c66 0x20246c6cd6d0c05 0x1a0a6c7c10f179a))) (q (q (w 0x36461d783b50752 0x1874046811f0c05 0x6408780c90216 0x333e66786329b27) (w 0x227a6cac1f904c5 0x57c035489f86c2 0x67c61448dd91ba 0x365e09980ec9853)) (q (w 0x333a5dfcbbf0e0d 0x84c0878809186e 0xe6a61bc20b0422 0x1a023dfc3b50f7e) (w 0x22c634586851162 0x2ca6ccc8bf0d11 0x7da407c0b7101e 0x1a26cdc8370b92)))) (q (q (q (w 0x19545fa4d9d800e 0x84e10980f48cab 0x1ae26cfc5690cfd 0x31ac0864da18ace) (w 0x2ae45d14da380a6 0x1a0c1b18da30d02 0x1a3c3428683076a 0x368e1c680f49747)) (q (w 0x2e8a6d2c1271799 0x2e8e3198d750e36 0xdc414c837d1209 0x14c42e89059576) (w 0x18cc2dc8ac70126 0x2c545e8485d9746 0x2e8e0d0827304e2 0x3e45e8c7c51921))) (q (q (w 0xcdc01b4c919206 0xc7c0128a6f03ca 0xb4434080550f96 0x30c1f5819b059e) (w 0x2e8c30e868b0806 0x1374345403788ca 0xdc6484da78d12 0x119442e8d851746)) (q (w 0x2e8e648885c806f 0x147c46d87fb1b11 0x1a24347868b08ba 0x29be0238a6e8ff7) (w 0x32463e5858316c5 0x1fee48187fb0b25 0x13742718c910d31 0x324434b4da98336))))))) (q (q (q (q (q (q (w 0x1fec6d486c509be 0x36145d1819b15f6 0x1f144f94037806e 0x209c0d08be103a6) (w 0x217407c803708ca 0x2f840e9864918f6 0x68441384b905ce 0x1a146ba8465006e)) (q (w 0x9cc0ce8d72806f 0x18433647fb840a 0x2e8e272868890bb 0xdc42e864913e6) (w 0x31c45e896293e7 0x138c31f8089010e 0x1545df48bd89ba 0x18f426f80c70d2e))) (q (q (w 0x1fc3c688bd0d8a 0x11041b183ff1a96 0xed42c98d4d0d92 0x21742c943ff8d06) (w 0x22f601b89030d93 0x2e44b1c2490291 0x29bc0e9800d03ca 0xd14124896c8173)) (q (w 0x2e40c88bc50292 0x26e41b8838302aa 0x2e602a8a131b22 0x138c30786990122) (w 0x25b61df83af09ba 0x137c04880b90d2d 0xebc4b686c50c1a 0x10ec1ff88bd1292)))) (q (q (q (w 0x27cc01b885d1206 0xed446d40b99b0a 0x12ca45ec68307ff 0xb9c02a831f14e6) (w 0xefc301496d833e 0x241404888db1427 0x27cc05c88bd12da 0x16e205ccd8508ca)) (q (w 0x333245ec6330f12 0xdc4f9c64917ee 0x2efe299868894e7 0x13743074a7394e6) (w 0x31c2614c918c1a 0x35ce26e863d1a9b 0x2446b98d4d0c7d 0x10ec2008c491922))) (q (q (w 0x236c1df83af158e 0x2efc33683ff0d06 0x33321ffc03714e6 0x14c2dc4a73806e) (w 0x19245d18a72999b 0x13e425a4a73977e 0x67c1738c4114be 0x179448d866e89f3)) (q (w 0x246e27c819f14de 0x30f252fc1e91ac1 0x18125d1c19f17c2 0x1a0c65d860d11c6) (w 0x18446d83b5077e 0x52427c843b1236 0x29cc5df8a5f0e6e 0xdc6c280b907fe))))) (q (q (q (q (w 0x18460886b08173 0x1ac239bc67307ff 0x22fe3398061117e 0x353c271896d0d25) (w 0x192423286b1117e 0x74239bcd850e6e 0x192245fc1e902aa 0x1a4a1ffc67307fe)) (q (w 0x1ac46a784e309f2 0x14cc03083ff0b26 0xdc05c86b10ce6 0x35d43a340379b0a) (w 0x2bd201bc0370d6e 0x236e4ba80b98046 0x110430e83fd0fe5 0x240c345845d11c2))) (q (q (w 0x2bd23f9c68f0d12 0x2f2c3f9491b85d2 0x1fce347851f006e 0x2f2c34489570d15) (w 0x180c04883a906c2 0xebc1da83bf0d06 0xdc347851f0fe6 0x2e413847f39206)) (q (w 0x255e3bc81488173 0x20824b6c2bf0559 0xb8c25783f90976 0x164c6d384e30d02) (w 0x147c33680610d12 0x240c01b84650d1e 0x2ae434047f38fe6 0x35d442e8a2a9043)))) (q (q (q (w 0x28ac1748da69457 0x1fcc1fb83f906d6 0x35d442e4a2b806e 0x1a0c0488c9094e7) (w 0xed41df83191b22 0x227601b843b113a 0x290a0a9c1530d89 0xfbc3418a43876a)) (q (w 0x29cc6cc889d06d6 0x1fce01b87f31456 0x2276637899f0cf9 0x1fcc33e8a7f18dd) (w 0xfbc4d04a2b806e 0x31bc33e889d1456 0x227623280370fe6 0x22743f98d7519c9))) (q (q (w 0xc6601b83190fe7 0x34f2515c81d0635 0xba45214a738ad2 0xdc18c836b0d06) (w 0x2f4201bc7f3113a 0xdc637890301aa 0xc66637890313e6 0x164a3f9cb3f006d)) (q (w 0x23246c4889d9b4e 0x1fcc00f8a5f0b56 0xc646378903006e 0x252439b45ab9b0a) (w 0x17b22d5c5ab18de 0x1a0c39a89050122 0x7c53785ab076a 0xc666c28319006e)))))) (q (q (q (q (q (w 0x32a22d5c40b0c39 0x17b621d8bf71892 0x11145d6832510c9 0x3442f6864914de) (w 0x16ec30e45ed803e 0x369c42e8d508e6f 0xc6601b831901b6 0xda3f9c3631295)) (q (w 0xc6618c84651046 0x54c26e84e30d31 0x1a242ea868e82a7 0x8400c87068bab) (w 0x7c254852e9297 0xc6401b82051186 0x217444e49f388c6 0x22764f98bbf0e32))) (q (q (w 0x17b244fc89f072d 0x339438d8683076a 0x361444e803701b6 0xc64231889d1abe) (w 0x51412989d68bdb 0x33c3c287db050e 0x22761028021003e 0xed43a3894907fd)) (q (w 0x17b401b889d0d06 0x2efc67649f38632 0xc642f6889d0a0a 0x10042614a43806e) (w 0x290c272860d0122 0x1d1c1ff8949075e 0x2274324843b017e 0xdc18c85ed13e6)))) (q (q (q (w 0x6400f8a4087ff 0xdc1ff84c38042 0x227a1ffc5ed1b0a 0xed463d859314e6) (w 0x227e38d868317b6 0xe1447b84f51721 0xdac1f984250532 0x34425a84c7113e)) (q (w 0x19240108019003e 0xdc21d889d0a0a 0xffc18c85ed1b0a 0x361401b85ed0986) (w 0xc666c787c4806f 0xffe03f87bf0d05 0x175634185d50d09 0x1a4012800712bd))) (q (q (w 0x17541a28bc50092 0x35ac5898ccf004e 0x43c21d83ff020e 0x17561da868287ff) (w 0x175448183ff1b09 0x100407d43ff806e 0x3ee319868f0d0a 0x175621d8b6f1625)) (q (w 0x2bec1248c37046d 0x12403688dd0baa 0x24140138345178a 0x333c21d8b13021e) (w 0xffc6c78d6b0122 0xda11bc0371b0a 0x3ea1ffc2371b26 0x219207dc683076a))))) (q (q (q (q (w 0x10ec5898905068a 0xffc07d8d6b0122 0x3ee01b8d85046e 0x8de34487471821) (w 0x8da1ffc3451401 0xc646c786491af6 0x8da07dc0fb006e 0x1f143248037022a)) (q (w 0x3ee01b80fb1b26 0x27d211bcd931b1d 0xc6614f8821068a 0x1a2427288a50d1d) (w 0xdc11b87c50c92 0xba423189248bab 0xc641cb45ed87f6 0xdac34183b50d06))) (q (q (w 0x9c65b85ed06c2 0x10ec5898d6b021e 0x17543448533199e 0xdc07d82371b0a) (w 0x3ec11b8ccf01a2 0x2cc434040fb806e 0xc6634786850d16 0x317c2eac8950835)) (q (w 0xd2c1a281530632 0x66c03684630e32 0x11c5d781850322 0x35ac0878a6f004e) (w 0x2c4c0f58689199e 0x3ec01b8d8f0876 0x4842f343199b0a 0x7ac5dd45ed8c3a)))) (q (q (q (w 0x10ec18c8d931626 0xc666c280fb006e 0x32dc036800717f9 0x29bc01380470fd2) (w 0x43c6c287bf83d6 0x10ec5898d6b01f6 0xdc18c8237199e 0xc6411b8ccf01a2)) (q (w 0x3ee3488037806e 0x25d211bc7471891 0x25c218cc8db1686 0x273c44c489d868a) (w 0x35c473489f85c6 0x23760cd827291b7 0xcd42c483671095 0x257e06d8af49097))) (q (q (w 0xfe24b8c0d70ef5 0x27c24bac2df01b6 0x6dc14349f185ca 0x81406a878693e7) (w 0xd942c449339266 0x1bee48686fa93eb 0x167a520c2e512bd 0x20e44b2459f9916)) (q (w 0x2302521c895124a 0x2b6436c4a73811e 0x23c4c8873c95b3 0x26460cd8a7a8e7b) (w 0x25ba57ac2b9074d 0x11845594b318262 0xba46ad4b3f91ee 0x2dbe0d084b49687)))))))))) (q (q (q (q (q (q (w 0x1f25d6c2ff0969 0x2f4605a80bb0432 0x164a5fec5370cc9 0x211c32c4c1183ea) (w 0x1b442dd862a908f 0x19942dd8618986f 0x310617982ea987b 0x317e63c84d90d99)) (q (w 0x34ea5aacb550d65 0xfa45aa4c8b8312 0x313c3454c9183ea 0x32a6346861d0d0a) (w 0x18fc30b8c4f0c81 0x54c66e4c4f8c72 0x18e464e863499bb 0x24060fa8900993b))) (q (q (w 0x15043444ced86c2 0x1f4a6a6c6591a7b 0xd7467c4d4f83ea 0xf9409184409aa3) (w 0x7d434a85e90c0a 0x18160fa89808bd3 0x18ca4c0c1f50885 0x44630e86030222)) (q (w 0x3122495c1f51255 0x23c6994d5f83ea 0x23ea6bac10f1ae7 0x7d422048fb83ea) (w 0x2ff65fe86d09af7 0x1bd2123c2471035 0x225421146f583ea 0x206e497846105f6)))) (q (q (q (w 0x106a6c4c4310d15 0x35ca6c7c2970532 0x7d459c4d91824e 0x1a1c3cd891c9673) (w 0x49c6b9841e9b27 0x3245e64d73883e 0xefc3018da9824e 0x1a1c0308d930882)) (q (w 0x7d434284df0d22 0x48c6b986029b27 0x1e6c2ed4d738d0e 0x35cc2f38c231b57) (w 0x1a143458d93021e 0x1841fe86810b2a 0xab26b9c599083e 0xdfc20d82fb125e))) (q (q (w 0x363c04983a90756 0x24bc47186889b27 0x2cfc1bf841b05f6 0x1a042ca8d930f36) (w 0x9743a380611ae6 0x238e0fa85991b1e 0x2cfe34084df0d15 0x35ce35984df0d25)) (q (w 0x1a2a664c1f51991 0x1a046c9c63317fe 0x18bc2a08c9c9b5b 0xbec2ea4c9d8c7a) (w 0x23da2eac92f08c2 0x138c344492f99da 0x25ec1d44ced8d02 0x36b61fe8dac92f7))))) (q (q (q (q (w 0x7d4030890119e9 0x36b42ea88f706c2 0x363c12e874707fa 0x33d62ca859911c6) (w 0x18cc59f85d5125d 0x9743a383fd19ea 0x1a142cc88e31b1e 0x24be22d8d5c91c7)) (q (w 0x8de0fa825d046d 0x24da67ac5410cbd 0x256a6aec79b089e 0x357437a495b83ea) (w 0x256c1b089989abb 0x313c31f84170832 0x238c1fe86811aba 0x31c6c48680989f))) (q (q (w 0x241a627c3fd189e 0x4ac6994d5d96a2 0x35760498d5d1a67 0x1f426c4cbbf0d21) (w 0x357c3908d5d1202 0x118c44a892506c2 0x9743a383fd189e 0x317c34c4c4f8d0a)) (q (w 0x313c2cd4c7998f2 0x17ca627c8e318f2 0xd845054d5d9672 0x225449289651417) (w 0x7d41fe86e108c2 0x23dc4ae86249b5b 0x14cc1fe8b511036 0x238c6278dad046e)))) (q (q (q (w 0x282c4b3495d83ea 0x1a240fa83fd1332 0x14cc4ae84170832 0x238c6278dad046e) (w 0x1b84624495d8d22 0x9743a38bbf03ea 0x238c4ae85d50d22 0x77c417495d989e)) (q (w 0x2efe59c85f89417 0x1bd24aec95d0d09 0x1752624c8e318f2 0x31244ec881b14ca) (w 0x1d1c0308d4912ba 0x27660fa88e304ba 0x1a2a624c59712b9 0x174a627c68d1026))) (q (q (w 0x10fc4b0816d056e 0x1a2c343832b10a2 0x9dc13c86810d1a 0x11a4627816d83ea) (w 0xff462485d50a8a 0x196a21fc95d11c6 0x19922e9c6970a82 0x353234bc6c50a82)) (q (w 0x10fc6248d8f120e 0x94414448e393b2 0xd84480863292bb 0x363c21f83fd11ee) (w 0x9743a38c4911c6 0x238e4ce863a887f 0x258636385410ccd 0x1a124ecc5410bc5)))))) (q (q (q (q (w 0x3126223843f887e 0xff43408d911b25 0xe141f085d5083e 0x1a1421f8c491b1e) (w 0x34be69786be9b27 0x1b326d6c8130d19 0x5b43438dad1216 0x364c2a285950d02)) (q (w 0xebc1fe84690baa 0x5b60fa8c49087e 0x3662082c0450209 0x242e34881f500c2) (w 0x5b412e874719da 0x36666118d4c9b27 0x10aa6d7cd6b0881 0x36662ca868d1b32))) (q (q (w 0x10fc6d8c3af161d 0x48c6cc85e69b67 0x1a1c3018db3021e 0x1d1c1e9868100c2) (w 0x10fc624816d1b26 0x36bc343416d84ba 0xff46c983d302da 0x7d421f8c49075e)) (q (w 0x184408c864082db 0x10ae0fa84410856 0x98221fccf50d61 0x7d41f446118312) (w 0x30443e98bfc87d3 0x312666786868fa7 0x33d634a84df0d79 0x1a1a480c5751201)))) (q (q (q (w 0x15043304d8d9b1a 0x36661538ad09b27 0x25dc28a4db388c2 0x7d423186970ba6) (w 0x31ce3cd8c7292ef 0x23fa282c5050bb5 0x18ca47fc8c3040a 0x1a04345861d069a)) (q (w 0x33760fa8cdc9b6b 0x179a6dbc599083d 0x36e660b8b299652 0x36ee49b877f1991) (w 0x313a6dac3fd1b69 0x36ec6da4c4f84ea 0x36dc3368c790f9e 0x36d620f844f02da))) (q (q (w 0x36de1d5847d170d 0x19bc33c84a30cf5 0x7d459b85929b77 0x1d1c0fa86c89b7b) (w 0x24b61bf892c8d93 0x1b840b68d130d91 0x107c6da881b0b32 0x2c1c60b81c09b7f)) (w 0xbcc5b78dbe9b83 0x206c496842305f6 0x1a146da8b51083e 0x1037))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,18943669410329915281890429065996001294),(1,27447672838),(24,8707854109071898132653),(25,72845455256526777952116878),(27,9150620989087667724382),(32,1823983689688825871),(48,516155),(65,19608344243072691544901774122540064793),(83,12416393279),(88,118209916428351),(92,8929210537654179291290),(125,1117019163706794078),(128,7932942225441545248923),(130,720663361889681553),(136,86871888822305),(138,842260002139545633),(141,1008893188419747873),(160,222104838832168),(166,3800263492206267260946),(168,8375353294700218466342),(169,128658297176175),(175,126455515504777),(179,711654513233231905),(180,13282196230454150496295),(182,8966113035201688485947),(197,3910943956098768789544),(211,1080990369439408224),(214,130304208887976),(216,36876296268389995665547306),(222,3288653839),(228,130307833028780),(246,103366643785882),(249,131953275027600),(250,95),(254,1089973375009251358),(262,9150666047630171045977),(265,66497856869826268782346380),(269,9150679559526753444023),(272,73751338014049648795418772),(283,119854687174715),(291,571996609764109536384212213782),(297,102816753819818),(301,15637610633),(303,549472143847866394),(304,481918149437243418),(305,549471593488007194),(321,544998783004925981),(322,74962330121229603585056975),(324,968375087236792473),(325,101716571013289),(326,968388282986971311),(330,216059672625224),(349,995413729243398294),(354,53198934889711963091353740),(355,1094502817254269082),(361,3911088088881178435656),(375,3911128624576493871176),(383,16108069005),(396,73148092607368896418406554),(419,132506252378321),(422,3948017612972643049501),(428,1080981022584717456),(429,1080987069898670224),(430,1008923428546789520),(455,73752592536779443454320793),(457,18278852568534683501660366785822851103),(458,2474726347773807794837030472777742),(480,36271058496239748084465688),(490,123709622419609),(492,481939042305957930),(494,9150593986187843231944),(495,1008925627905581208),(498,9150512885652569923662),(500,549489738181656602),(506,990912328639266973),(511,132506923425937),(515,222657614946376),(527,123160135155868),(528,4169401061505165950993),(531,436899197002965021),(532,436896998114123801),(533,39880044870635501685163546376026054718),(534,436899197002973215),(535,1099011915513651410),(536,481935743771074586),(537,414381198463688735),(538,463918595744325646),(539,544983389170819097),(540,4501537040868869390367),(543,1035947773277429850),(550,62129588469840),(554,129758144102575),(559,213862662881379),(566,355810761995763743),(567,544997684231815238),(570,47152350153006688483401754),(581,4543799557155107736773363735101585),(582,8338468814851498491950),(588,70428415436174596618125454),(593,508965588342366287),(596,134702725243050),(608,4464639049123836264488),(609,132506923163803),(610,33853944816845430664527916),(614,8855504637145870639246),(616,74962366987671961165291689),(630,544997684567400496),(636,132506923425967),(642,6862972486633483100239),(644,121510666354899),(648,11812593830),(657,1049400842966925360),(658,74962367014719950362837190),(663,1117026313418735794),(677,1049405241550602328),(679,1040455773099507878),(680,968374537145278527),(684,75264598406563314047271062),(687,131957033476281),(693,128655343706227),(697,1053944579600900150),(699,66528171884636),(705,113811198918825),(708,123709286916303),(710,129204361674911),(712,391858252256108566),(718,8855274904080005603375),(719,7896026205551489114135),(720,213308745809960),(721,224853617901608),(723,9150593984536695742522),(724,218256548134952),(725,10469777501),(726,3186987),(727,113811198918822),(728,2914864813214439653393),(729,1058470169864003759),(730,129207382007967),(732,968374535870169230),(733,481917598876016666),(734,1103511116020621519),(735,133056746512539),(736,436897547668414481),(737,224306009833544),(738,9187568539678377894089),(740,129206173704365),(741,396364600662482975),(742,436896997308817433),(745,1035941176207663182),(746,8966176092743901356250),(747,120410483581087),(748,102266997989527),(749,531483586009358398),(751,554640662471487170415975325738),(756,74961665885277126497370190),(757,1117010364996706320),(758,85771571437601),(765,2312459644815663473045342135771150),(766,4169428079254035374094),(767,963870386016215063),(768,74961665795205130460020768),(770,88517196349520),(771,3947868970543292342289),(772,8154384211972057055372),(774,9150621011629736509529),(776,481918149437284378),(783,62266653421680964301078556),(784,981870484633411611),(790,100067236364351),(795,851243555451494426),(801,2312459644815663563120083932143647),(803,8670983144970466771151),(805,1053965469784858720),(806,131956831797359),(807,131957100232815),(810,5030616993865470451630607920750618),(814,126458199982199),(824,842272098110234792),(830,16241868923),(843,1053968768856678506),(846,1089997567486255182),(848,1117012568717582426),(849,1117015867252736089),(850,133056343752823),(853,136355683942519),(854,131957099815024),(859,16242131067),(868,119859250643054),(871,1035951073422860384),(876,1094495120471548102),(877,8264925050529462878257),(878,95667176218673),(879,914292853273387078),(880,131956832059503),(881,14832836817),(882,113813011112078),(883,35667370426252419142180911),(884,1058459725644292241),(885,463043376393134016744292761661),(886,1094503917638443206),(887,129758144315535),(888,119311441690777),(889,436897547735531551),(890,64878568759355),(891,8855473062466563088465),(892,1058466873409683663),(893,8929264587446643253417),(894,1040449725315334286),(895,977397681265098894),(896,116562259992721),(897,71334740879533037279838348),(898,116562125742280),(899,1035945575932575886),(900,1058448728514674830),(901,1094477526137757846),(902,4464643554371925893176),(903,4169401061505165893649),(904,1013431426757615773),(905,10603716663),(906,12215107647),(907,128104850071694),(908,128657491705979),(909,136354878636151),(910,131957100691567),(911,136353804632183),(912,136354878374007),(913,120960977592518),(914,1040440377856114857),(915,481917598943272974),(916,8043712770668483002454),(917,1013423728900579470),(918,1013397337400287374),(919,549502933461852213),(920,118211527385238),(921,129758144053391),(922,132505044115611),(923,702620369701691418),(924,102266998014131),(925,1044962122311065775),(926,1013428124397068441),(927,968361891486449817),(928,932341340871843994),(929,123709622509772),(930,436899746758787103),(931,14631256187),(932,517964540790104138),(933,1013431426891784399),(934,1040449725382910154),(935,932356186829086879),(936,1085491219147604166),(937,126456253759655),(938,1035928531555958934),(939,1013431426891833551),(940,1117005969500332110),(941,73450729886136926427553966),(942,14362787959),(943,11745468561),(944,1040432131183337622),(945,9150593984536427307062),(946,1117015867252465760),(947,113810192195741),(948,113812004143263),(949,932341891634380959),(950,66528171753532),(951,1117010367815278650),(952,1116992773750186014),(953,1080977170870689822),(954,13825351791),(955,16107815023),(956,842269349196808334),(957,120960977592474),(958,96218006151322),(959,102816552321087),(960,1040423333815083071),(961,136355885252797),(962,12617998514),(963,102816283836559),(964,10671480910),(965,8670811988390934077609),(966,96217939001494),(967,12215238719),(968,833262149740863630),(969,1062978718233223343),(970,932341340804694166),(971,16644980855),(972,16643973175),(973,16644489335),(974,1117015865104982112),(975,16241320023),(976,16242098295),(977,1094504467595583658),(978,36876480672772091640733722),(979,1085494517078286505),(980,14832607381),(981,13960339654),(982,120960977617103),(983,1080992564033478686),(984,1044962120432017583),(985,1040432130981970062),(986,1040443126635159694),(987,7896143326083057901743),(988,531487985331060798),(989,65893320060420780015976506),(990,15100354663),(991,596753294081258281509414183057),(992,13825335343),(993,13825851503),(994,11678236735),(995,8634085096041432768608),(996,116560246309013),(997,113812004274351),(998,4058499894839288782862),(999,15705260155),(1000,1117019162029252638),(1001,337598991596148303028068138543661087055934),(1002,1053965465556877359),(1003,123159933321309),(1004,1058456975791464618),(1005,129206173802669),(1006,131957301846188),(1007,1080987070167130256),(1008,2039904),(1009,299617156619161784526542594073),(1010,463043376393233097035673722962),(1011,517946946456313882),(1012,792727553399988360),(1013,716158662750707862),(1014,968361341596418201),(1015,136351858475181),(1016,995399433578709153),(1017,4501523521274699767834),(1018,544999333096251417),(1019,549502933797789788),(1020,14765744338),(1021,74962366969657562588635290),(1022,6530642832140206948366),(1023,4169459615997507264529),(1024,113808983597127),(1025,102816753819802),(1026,59379802398749),(1027,33249407921889691792883726),(1028,87971601793169),(1029,1116979576859156510),(1030,1094477526070509718),(1031,55616786528941771532173456),(1032,544998782937817117),(1033,62129588371516),(1034,4501550554418946654258),(1035,8265037626224818184214),(1036,1008927826727501980),(1037,74962366929142210520268956),(1038,132505379938511),(1039,33249260347934903093248014),(1040,126458200178759),(1041,15772434587),(1042,1058466322848465038),(1043,15772434575),(1044,1067415241476407344),(1045,34156212967058508525854737),(1046,111612242813070),(1047,463901001410535438),(1048,4353683833214512390169),(1049,4464643520833666670617),(1050,103915594293390),(1051,96218677321870),(1052,121510196502728),(1053,96218408771726),(1054,1094495670428672202),(1055,1058466323049865370),(1056,1103448437078949944),(1057,120960977551519),(1058,34156212967058508257304590),(1059,136351656902713),(1060,5571448169104866164774),(1061,8966131047950527881366),(1062,10469482555),(1063,1094495120404332698),(1064,62129588273200),(1065,1094477526070542490),(1066,972895730905194646),(1067,1013428127551529110),(1068,87421510402126),(1069,96768768606367),(1070,1523775),(1071,1013431422864801934),(1072,1040449725315760270),(1073,8375371315147048902738),(1074,13960339611),(1075,968390482010407111),(1076,10671579194),(1077,1013431426891849943),(1078,968388282987135177),(1079,4280162589091381600311),(1080,121510599164104),(1081,995413729243439254),(1082,134698362437692),(1083,936862535503962271),(1084,10671480878),(1085,123705729695889),(1086,136351858401432),(1087,74959009157764261116952598),(1088,1080963428250878096),(1089,120410617782426),(1090,102261762416683),(1091,1062942976655351883),(1092,119311374598343),(1093,123709890977992),(1094,14698111006),(1095,1843320),(1096,113812742299790),(1097,1094495120471548054),(1098,133605831188693),(1099,1094498968963555482),(1100,1058466322915647686),(1101,8154384215269987958920),(1102,132505849684113),(1103,8670956116774760267930),(1104,1094498968359362743),(1105,133056142303399),(1106,544998784213172286),(1107,127007620407462),(1108,4501275802401184669725),(1109,130307833176236),(1110,73752592532275843088703636),(1111,62871485144761566481203340),(1112,70730204155680543841337370),(1113,29319661214942590274838545),(1114,515043509127709532471063355532),(1115,1040449725517127830),(1116,481938492550144026),(1117,549504031027224607),(1118,968374535534002206),(1119,1085468127255675049),(1120,788217356233130129),(1121,1099011914909311159),(1122,990912325283471517),(1123,114363102478481),(1124,842273747646120104),(1125,33249039131134402605867025),(1126,133605831123122),(1127,134706416476340),(1128,531485235478224958),(1129,7453250304037310570638),(1130,1094503914618151066),(1131,1085494518957400233),(1132,711654509138894875),(1133,120410416078998),(1134,102816284008602),(1135,1035943376841785430),(1136,436900846807285789),(1137,67705675578503866731462686),(1138,64878568783931),(1139,113810125045910),(1140,113813011087519),(1141,1090003059340124272),(1142,111613048217770),(1143,8301998703555919470743),(1144,990912325283471514),(1145,50031738896413),(1146,1080977169931051089),(1147,8486475169637500305608),(1148,134698362568796),(1149,119303521927200),(1150,8486331036855090659496),(1151,614091710215610409055291891886),(1152,414381199000559647),(1153,136355684073591),(1154,8929260079450915717270),(1155,69521204589668203077492895),(1156,824256049930616982),(1157,1117019159613259835),(1158,1040455771153162409),(1159,1121523315976364201),(1160,1121529913046130869),(1161,1080993118353580234),(1162,8560329705974331457736),(1163,129207784571087),(1164,5719040153687721467986),(1165,8929282597998741119130),(1166,531485235679551550),(1167,3948013091778883608607),(1168,1080992019110232231),(1169,531485235276660767),(1170,1117026313418997970),(1171,4058720588815363465233),(1172,120410617757883),(1173,414381198463688733),(1175,1117026313083437155),(1176,15839617250),(1177,1094492919501873311),(1178,1040450275608510671),(1179,118209782218911),(1180,4381532836666137127547448691654735),(1181,136355885326525),(1182,4353697344013394558998),(1183,391843957598208031),(1184,4353868498943659786262),(1185,423388948615282762),(1186,436897547735916576),(1187,4501537037571341279294),(1188,53332421574688),(1189,126458200187035),(1190,481935193209561117),(1191,544757696257672149703024877708),(1192,66498742218954119836795020),(1193,133603280773303),(1194,73448811005867911578877978),(1195,6899893027718841974926),(1196,8375371313497647243346),(1197,481935743771099215),(1198,1121514516997619865),(1199,1089991520709853371),(1200,1080990366620901488),(1201,833266547921584281),(1202,1080993118353596618),(1203,8966198612941531087050),(1204,4464630040274307604542),(1205,391843957598109727),(1206,126457663250569),(1207,120407261962385),(1208,120960977592479),(1209,481935193277063238),(1210,120960977576123),(1211,40546383076399080700543224929661452379),(1212,972895731106177177),(1213,534855082268661278025188073546),(1214,8929206035155875692742),(1215,1085494518957662409),(1216,53332488618016),(1217,8375371313497647243314),(1218,1121523315976626377),(1219,8966203116541158547657),(1220,1099011914909573335),(1221,9150679564477508780242),(1222,1094504467595583690),(1223,972895730301067417),(1224,1035930730847658126),(1225,1085496717980950733),(1226,120960977551517),(1227,129207382007965),(1228,8523368657785053659340),(1229,1094495120404332701),(1230,508960090381475872),(1231,129207382007995),(1232,129207784521915),(1233,127008761258150),(1234,508960090113040416),(1235,8929066404873313271962),(1236,1089973926376063130),(1237,103366643761309),(1238,129205234262173),(1239,8929264583050610270409),(1240,1094477526137757862),(1241,436900846270414877),(1242,121510733349021),(1243,8560329705972183711912),(1244,1089973376687325334),(1245,64987511112390551941013536),(1246,1121523315238314134),(1247,1085496717980852429),(1248,136903762043084),(1249,1121523315976560841),(1250,136903761952921),(1251,977334450822701088),(1252,134706416558269),(1253,65288746528717261354746001),(1254,130306826453197),(1255,986403230916870298),(1256,1094478076094898330),(1257,1121529911972421813),(1258,9003105606939157643476),(1259,73450729886136926427529384),(1260,819734305005428752),(1261,1044962122311327951),(1262,508960089508675613),(1263,1058466323519676623),(1264,113813011087505),(1265,1040449725382910150),(1266,127008023118031),(1267,87971601817742),(1268,8966135536155247419546),(1269,986399382491603098),(1270,1022376496222134319),(1271,1058472920455176334),(1272,120960977600719),(1273,130304812941468),(1274,8302021239699354034383),(1275,75264635327071961598066839),(1276,113808983597131),(1277,121510599155912),(1278,1094503916765667511),(1279,129206576603278),(1280,129206576603281),(1281,1121529913046376658),(1282,1121529913046393045),(1283,1058460275534569670),(1284,1085485721589465289),(1285,4169428061659701846030),(1286,111611168940177),(1287,113812742340767),(1288,8966203114341128659151),(1289,83571004678233),(1290,132505581248713),(1291,103916332564659),(1292,990912328102273181),(1293,133055538471123),(1294,9150666051479267909830),(1295,113813011087515),(1296,100067437764751),(1297,130306356682952),(1298,941305654340223007),(1299,120410416423054),(1300,517963990832963606),(1301,1085484072322023622),(1302,972895731106570441),(1303,4353949547791886106646),(1304,12214984767),(1305,1094503917571063974),(1306,824246703410585742),(1307,1008893738108059706),(1308,932333094467453073),(1309,9150688574425945243852),(1310,436899747228549145),(1311,614085967227473207596107087904),(1312,1089991520709894331),(1313,74962367014719950027464904),(1314,129758144315567),(1315,1117006520397512823),(1316,103366643802266),(1317,10671595665),(1318,1013428126947156118),(1319,16242098299),(1320,1058448728716075162),(1321,544988887332945945),(1322,1094503917571096746),(1323,9003105598140983894171),(1324,436896997979717657),(1325,129205167079578),(1326,102266796204086),(1327,132503433502889),(1328,851283145454321821),(1329,103916399558813),(1330,123709890822301),(1331,102816485294234),(1332,788221204926480526),(1333,1094503917571219669),(1334,129206576603334),(1335,132502896590993),(1336,1058449279075868826),(1337,968370137823649937),(1338,1085463729074946190),(1339,113813011087535),(1340,119861331804371),(1341,1035927981598785678),(1342,124807925784691),(1343,129207314825403),(1344,1085463728604979342),(1345,1013412731167154318),(1346,8855495622802609111210),(1347,4353927049037618831407),(1348,128108541165735),(1349,1121529913046163637),(1350,1040428282691272873),(1351,74962034874220488720056367),(1352,544998784414605372),(1353,1040448076048335047),(1354,508965588275159088),(1355,120406858768467),(1356,986407629500309702),(1357,1085481323207401670),(1358,8744815161109802246344),(1359,71031845152639309115424816),(1360,121509928083611),(1361,114906549280816),(1362,8265082710607321956496),(1363,103915862720668),(1364,103915862761628),(1365,102815008735374),(1366,986402131404865678),(1367,120410416210079),(1368,1008923428546551952),(1369,1094498968359354550),(1370,1035927981598662798),(1371,8929246549407895470222),(1372,126458199138375),(1373,1035946125889749142),(1374,1094498968963571890),(1375,1094498968963571893),(1376,8966135553749580988598),(1377,1089973926376104090),(1378,6899906535768945041562),(1379,968374536943952026),(1380,1040432681274695830),(1381,64987400589598832329089183),(1382,109412682432649),(1383,1121493625538412688),(1384,1040455772025569454),(1385,8744265658174661853201),(1386,131957301944492),(1387,1040455773166624934),(1388,73450766923757856256327884),(1389,8523413693780991590574),(1390,8929260061856581927062),(1391,1085496716839960746),(1392,1085496716839960731),(1393,72543814313632103021019278),(1394,1044962121573064870),(1395,33248374904215516744040465),(1396,616567892894588971334980010152),(1397,1067464173972308110),(1398,8855495625550381531290),(1399,1049458018310078580),(1400,1040450275608436886),(1401,120410416038030),(1402,972895731106586825),(1403,133055739773139),(1404,8486511180284925698087),(1405,842273747780321437),(1406,128108541427911),(1407,126458401571015),(1408,1058460825156141226),(1409,129207784546474),(1410,711647911263723535),(1411,927828394320977935),(1412,8265123242996249772064),(1413,508963937799495697),(1414,103366643761311),(1415,119853277708320),(1416,396364601467789343),(1417,123155906691105),(1418,1085496717980573866),(1419,981902378725728346),(1420,1121530461661241528),(1421,113260301246479),(1422,986391134678106271),(1423,96768768688283),(1424,129758144053323),(1425,846779546095444138),(1426,8486322025807343861928),(1427,133055739805907),(1428,648580475929616432),(1429,508965587872350237),(1430,1117016964818419826),(1431,1094503917638443174),(1432,123709756268689),(1433,1974368),(1434,32438948716573),(1435,12483739711),(1436,436899746691678225),(1437,8265123232005697019962),(1438,119857237205085),(1439,15705161839),(1440,94018915745942),(1441,1094503916833038551),(1442,103366643679391),(1443,7600878270131204579382),(1444,1094495120403939471),(1445,1094478076094898346),(1446,842269348324434077),(1447,508960090313981969),(1448,121510666248348),(1449,8855491120845134987324),(1450,8855491117546331652156),(1451,8375371309099063795754),(1452,7969961829223346978968),(1453,36574359983911165934452774),(1454,102816149790865),(1455,102816082632849),(1456,123709286916241),(1457,1085466478122492072),(1458,132503232192687),(1459,102816284008621),(1460,1085496717980590253),(1461,508963937866612783),(1462,12416573609),(1463,129758144315579),(1464,4464630040274106179646),(1465,132505379938449),(1466,990912328639144093),(1467,599232500292505206097327014088),(1468,981871586695684126),(1469,1085496716705767622),(1470,1094503917571219657),(1471,8523233530552564129959),(1472,1121523315976298665),(1473,8892393620047616409769),(1474,614090803558139179633424580776),(1475,9150679559526484951190),(1476,132501755133982),(1477,6863017556719449718934),(1478,8892398125847945208020),(1479,1040455772025569327),(1480,1058466322915647630),(1481,1013423729169260689),(1482,102265185591326),(1483,1117015863091470423),(1484,103366643761295),(1485,436899197137412125),(1486,4058639521273291726862),(1487,65288783476248604570755208),(1488,53332421509152),(1489,15772434607),(1490,436899747497443360),(1491,73450914556265487358607560),(1492,1058466322848104590),(1493,128106460790951),(1494,1080993116742566029),(1495,129204428857489),(1496,1049400840886288401),(1497,102816283967631),(1498,1103498469489172659),(1499,103916131229846),(1500,8965941876972687024296),(1501,11812593819),(1502,1035945575932321934),(1503,74958714018885524955717664),(1504,85768416796697),(1505,9150666051479267508390),(1506,13960339627),(1507,96218006151325),(1508,1058470169796796582),(1509,129208053096635),(1510,824246703410593945),(1511,121504155983932),(1512,65289816399338940839149704),(1513,8265069165717538734161),(1514,1053967119656853683),(1515,8855504637700055998634),(1516,128650444406832),(1517,1058472370632253582),(1518,1058470169125691562),(1519,8634098664021563957402),(1520,129207784317098),(1521,8855148803289835233310),(1522,1040432681274720431),(1523,8523238036351483216022),(1524,8486430102296889712670),(1525,63778184716348),(1526,8929210537654111912079),(1527,842274846889312426),(1528,136901614297260),(1529,133605361377451),(1530,549472143847800858),(1531,128658296397871),(1532,4058499894839288782865),(1533,486447588594638895),(1534,1117021362663121002),(1535,3948017612972643278879),(1536,4243188036150669795353),(1537,133056343490679),(1538,1094495120403939478),(1539,1094495120404390089),(1540,35666521691354353029660703),(1541,128657893843040),(1542,123159933050976),(1543,1094498966815842487),(1544,67078129041470),(1545,10603716655),(1546,133055269232695),(1547,131951059410991),(1548,128656685785135),(1549,594274089419844137426158207116),(1550,1099011913835569335),(1551,1085463728873529489),(1552,72543149884007797781921880),(1553,968374535937319057),(1554,6936696433977169379421),(1555,87971601760401),(1556,129207784661167),(1557,788217906391654545),(1558,1080993118353318063),(1559,114363102445713),(1560,9150679564477508575415),(1561,127005875372207),(1562,1013413282802032797),(1563,74962034594961021429211162),(1564,1058472919918108847),(1565,788217906391629969),(1566,70728875764892618084179994),(1567,113811266068650),(1568,1053963823470985419),(1569,1080993118353457324),(1570,990912328437817501),(1571,1116995524341653656),(1572,123155906789409),(1573,1094498968896454834),(1574,549471593487900698),(1575,131957100355676),(1576,517946396431867933),(1577,33248374904214966652682271),(1578,8966176092743230144678),(1579,1058470171944542410),(1580,995357646566055968),(1581,103916131229862),(1582,8929061902373466005673),(1583,1080992567254704207),(1584,129204495949967),(1585,1080992567254687822),(1586,1117012562409168989),(1587,9150593986731289804832),(1588,103366643802269),(1589,680106771759169623),(1590,96768164479022),(1591,16242262139),(1592,72544182730539139542409248),(1593,74961001694416175048147006),(1594,1008919573678522415),(1595,1080983764786307162),(1596,131957100494959),(1597,126457662529583),(1598,1121523314097201318),(1599,8744598962486346219674),(1600,1103503417291497651),(1601,126456051982423),(1602,8523418197380820164758),(1603,788225053955334286),(1604,842269349196734606),(1605,32341680539510592244146190),(1606,1053925883138138136),(1607,4243161012903638130719),(1608,594281949060759893633241939994),(1609,614088989689479108116546773024),(1610,131955220668463),(1611,129758144454826),(1612,113259361722383),(1613,4058747617009660780575),(1614,579425459663894067557100404766),(1615,981849597335289887),(1616,14630527069),(1617,1080917243057528864),(1618,8855419025868774957083),(1619,4464607511828662509599),(1620,1080992568060379195),(1621,8966158054153451397289),(1622,544988887333396512),(1623,134702188298408),(1624,1094506666081501295),(1625,584374197137547170308611612812),(1626,66498779112442267255906444),(1627,66196547657538609962229900),(1628,1117025762320244814),(1629,1094492919233421465),(1630,7674566196924947480712),(1631,8855495613456760414378),(1632,75263491412736369298186390),(1633,1053962166686457949),(1634,544750745893543643508466991252),(1635,1121524414548639913),(1636,1116992771334193214),(1637,981847946591658006),(1638,968387731620356250),(1639,86871888371745),(1640,120409074057386),(1641,12483256435),(1642,98967926169768),(1643,1089971175985963038),(1644,126456051982451),(1645,36573806509518714615291935),(1646,74962034928274681109626942),(1647,36876185371726380062203933),(1648,1117012566570098778),(1649,74962256293718160368320680),(1650,15704998011),(1651,594281947880267333963476230187),(1652,128653464657950),(1653,574459795310133834048288792727),(1654,15436726383),(1655,1116971880411488272),(1656,126458467934310),(1657,1058472370632253615),(1658,1053965471932342368),(1659,83569393541151),(1660,1008927827197329617),(1661,1094503917571096749),(1662,614080524773717539839130951712),(1663,1035947775424913498),(1664,1117024663345487984),(1665,72544183180912846174797884),(1666,56826155070416369027842188),(1667,8966153572544257908890),(1668,73451099037210425460940954),(1669,508965588274905105),(1670,508965588274896913),(1671,8855495615104014434446),(1672,508960090314367008),(1673,1117019163908300858),(1674,1040449725315760273),(1675,1117024656970113136),(1676,1080990362393010288),(1677,1116971880411979792),(1678,584374197026853189020225249420),(1679,9150422816962517073970),(1680,129206509420689),(1681,1090003066655006832),(1682,1040450275608486038),(1683,8523373161384681005198),(1684,119310837670039),(1685,65289927187904618030137497),(1686,1040455771018895529),(1687,1080992568462647392),(1688,8855139796093801996316),(1689,123705729720470),(1690,129206576603295),(1691,1040449725315408022),(1692,1094495120403980438),(1693,2914864813214439653390),(1694,15436013623),(1695,508965587066937361),(1696,4169459582458443063313),(1697,4169243410226689130510),(1698,74962330049164858022953020),(1699,8633913958155342544954),(1700,72544035606960258243346494),(1701,4464630033127280664598),(1702,15436529783),(1703,4501487489728901693519),(1704,8265136760400322871440),(1705,968376736504209567),(1706,7637861851713392959536),(1707,56220363783333575288897568),(1708,4501550554418946785330),(1709,1094495670428688586),(1710,70727473587183928061059104),(1711,67078129041467),(1712,100617126535337),(1713,8855495580467384295505),(1714,1080990366218707055),(1715,1094495120404119727),(1716,4169428084752130891790),(1717,86871619936289),(1718,79171347030041),(1719,62265509376710741741355046),(1720,6899884019420209848474),(1721,1053962173397459034),(1722,968361341596409889),(1723,131957167612079),(1724,102814739865633),(1725,53332488683552),(1726,9150679561725776683165),(1727,1058472370632253585),(1728,120410080870557),(1729,7674638256169058181262),(1730,16644964449),(1731,6752314571529672384654),(1732,16644882551),(1733,87421510402193),(1734,123155504037921),(1735,123160135155913),(1736,118208171581593),(1737,1008906380075917408),(1738,806211407468380186),(1739,56825306493165181198278796),(1740,8523413693780588937390),(1741,594282250702166730546974163086),(1742,62871558931738411075223692),(1743,136351925100664),(1744,136354072584312),(1745,74054823978158554413744268),(1746,824246153520562329),(1747,15705358447),(1748,100615985537177),(1749,9150404774522098671678),(1750,131948576735292),(1751,5829855727768201560152),(1752,119861330845728),(1753,73450914551753090765602990),(1755,5030639290388143004511733804228758),(1756,8855085735856514392111),(1757,72544183180948030949646394),(1758,837769594437288046),(1760,594273484366512391469937319978)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568065,get4 s2568065 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568065 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x179a496c7211a91 0x18ca2d8cc170b62 0x165c40d4d49929a 0x144012481b883e) (w 0x36d40cd86009b6b 0x2ce433a4dbf8b2a 0x2efa2f2c66f0bca 0x17a42c9879d0a6e)) (q (w 0x19643c786491832 0x36fc2f289330b2a 0x16541f0459383ea 0x164a1f0cd8f070a) (w 0x5b41fe81270252 0x3840878c410f9e 0x39640d859901ca 0x19fc32b84df194d))) (q (q (w 0x164e33786790c62 0x2d8a2f4c2030ce1 0x164c6198a5f1976 0x164e09e8c6910ba) (w 0x164c0998c690c01 0x39c087816d07fa 0x164e072881b0b32 0x5b42c98c690ce5)) (q (w 0x164e40d859501ce 0x522338c7fd0c91 0x19c40ca88ab1706 0x9c413781850406) (w 0xff46a88b070bca 0x384073810f02da 0x192460c881b0b32 0x1f4a338c0e50f8a)))) (q (q (q (w 0x8145ac868106c2 0x19c4099860104de 0x43c3e7816d07fa 0x16642ca80e101ce) (w 0x1f143248c191036 0x1a140fa859301ca 0x17944e88cc88c03 0x192460c859507fa)) (q (w 0xf8409985930f8a 0x43c3e7816d0c02 0x206c2cc80e101ce 0x7d446540e181ca) (w 0xf860f58c3281cb 0x17822c9c16d0cd9 0x1c5466445e19672 0x9c42f4826e8c03))) (q (q (w 0x17a413f861e8bd3 0x187e06f8491019e 0x22ac0a481e90a01 0x187c634827d04fe) (w 0x187e40d85991aa2 0x33d430f84df1ab9 0x2d343e783fd0c02 0x206c2cc80e10b26)) (q (w 0x26c40488c468c3f 0x187c102815b0476 0x144230fc5950b26 0x9fc13e814902ae) (w 0x187c338c1eb18d2 0x2c4a30fc81b0b26 0x164c5a6861f0ce2 0x187e40d859901c2))))) (q (q (q (q (w 0x17961fe85990bc9 0x1e3c3248c191991 0x36dc40646719266 0x11041d78cfd0122) (w 0x179a3e9c1f5040a 0x18023fec6811672 0x192460c86870fa6 0x17942cc85950ce2)) (q (w 0x187c3e7816d07fa 0x18060fa897a8bcb 0x292c3e287cf18e5 0x7d430f881b0bca) (w 0x7bc0be80668ce3 0x9cc0a4801b09a2 0x38c13e80eb04fe 0x206c338820512a6))) (q (q (w 0x16542c985e501c2 0x36ac34545e58d0a 0x187c340878f0ce3 0x2c4c0be87e88c3f) (w 0x52449984d102ee 0x38c13e827f04e6 0x19b430f820512a6 0x206c2cc85e501c2)) (q (w 0x3862ca868502da 0x5f65a680e718d1 0x179607087cf19b9 0x179230fc0cf0ff5) (w 0x19b40be861f0e2a 0x1796070816d1036 0x19bc33c8d130a09 0x1c843c78c108a0b)))) (q (q (q (w 0x1f3c231815311fe 0x22540b685e50a0a 0x1562070c0e108c6 0x141648382050126) (w 0x19621f3c1f507cd 0x156658d8689105e 0x1fb2070c59501c1 0x38434245e58196)) (q (w 0x187e6c986ba81c3 0x105c20c87111331 0xd8449784a28fa7 0x19bc33c867b12b6) (w 0x1bac68147fb87fa 0x353c34546eb83ea 0xd841fe85130dd6 0x55c5318c688dd7))) (q (q (w 0x26643758a651346 0x111e20c8417088e 0x2992375c6eb0fa5 0x111e37584471b32) (w 0x111c461893b12a5 0x3843fd859b0dd6 0x111e0b6881b0f9e 0x340a375c32b0d99)) (q (w 0xff43368c6904ea 0x1af425186be8fa7 0x3945af85f48ff7 0x31c22fac99d0c82) (w 0x2f22fac5f505a2 0x2c4c6b58255000a 0x39c0a487fb0bea 0x274c63480e904fe)))))) (q (q (q (q (q (w 0x5f422d859707fa 0x17d607188dc82fb 0x1f4a42ec51318d2 0x19b442e8c7902fa) (w 0x1f4e0658db482fb 0x35ac0f388f51375 0x5243fd8a8d012a 0x31a413f82650fa6)) (q (w 0x155417e85190d02 0x116c0be83d31382 0x165c336885d13a6 0x56c2ab89b082fb) (w 0x19b442e817d183a 0x1a6463184a482fb 0x55c63e455798f2 0x9fc5c0814890bb))) (q (q (w 0x19b40be8a8b18d2 0x38462087cf02da 0x155a0bec81b088e 0x116c0678271030a) (w 0x2d6452585b08aaf 0x1e14287856104aa 0x1e3c32489d30292 0x254c4d58195030a)) (q (w 0x1f3c1d384770aae 0x206c0be845b1b76 0x155e223816d01c2 0x341408784410ff5) (w 0x7d41d7845b019e 0xc3c16886ea8883 0x1a02375c1f50622 0x274c2cb83fd0882)))) (q (q (q (w 0x155c4e082fd07a6 0x206c223845b1b76 0x2462220c16d01c2 0x144c13781f507fa) (w 0x36ec3e7844106c2 0x9be0b680e108b6 0x144c1d3829f0dd5 0x42401c801b04e6)) (q (w 0x110622d87fb18f2 0x9cc0c283d90d15 0x5b46dd8b590a26 0x2c4c3fe455788b6) (w 0x155c12a80bd000a 0x36ec68187fb0882 0xff422d87cf02da 0x2fc40ac82328883))) (q (q (w 0x116c6dd8441040a 0x292c610444182da 0x1fec0fa8daf03ea 0x11041d783d30d02) (w 0x39c07480e304ea 0x9bc13f827d0292 0x206c2cb845b1b76 0x111c1fe816d01c2)) (q (w 0x177c47a860484df 0x4a41388c17030a 0x110632480cb168a 0x305c589846d0bc1) (w 0x52c0b781731136 0x6540a484950902 0xff406782710036 0x11043438a8b0b2e))))) (q (q (q (q (w 0xff42cb866d0d02 0x19b44a9878f0c92 0x225420d83fd189e 0x111c2cb817d04de) (w 0x1a14070881b02da 0x19bc4ad867882fb 0xd84634826f87fa 0x5f42318895124a)) (q (w 0x1b32220c16d1036 0x15f42bd86d10982 0x5242ed82b102ca 0x1c843bf8d0314ca) (w 0x9fc073893b1186 0x1f3c1fe827504fa 0x19c4340416588c6 0x30d422087c511fe))) (q (q (w 0x24941b0826f02ca 0x3840be8463112a 0x166a0b2c81b02da 0x596342816501c2) (w 0x66c3e9426f8b2e 0x23e43e789768563 0x1f3c6088961097a 0x10aa220c71518f2)) (q (w 0xf4c22086bd0d2e 0x10ae38a87cf075e 0x32746a786971245 0x1c5421588f706c2) (w 0x363c63c8c410562 0x225420d868105fa 0x5b4336826f08c6 0x1f3c070817d02ca)))) (q (q (q (w 0x3042158c3fd1036 0x1f3c32c8c791a7a 0x3840be82b10f1e 0x8142fa89528563) (w 0x340c0c285b08857 0x9d4073807104e6 0x1d6c4a9815f019e 0x8141fe8c0f1362)) (q (w 0x118c21587c50c92 0x59433682b10a0a 0x5b440d87cf01c2 0x106c17e82f71b1e) (w 0x5f4231889504de 0x7d401b40e18d0a 0x2d6400480bc806f 0x5245f7842b0a26))) (q (q (w 0x3a413f8aed04e6 0x2d3463480e304fa 0x16643a1829d089e 0x67440d84170832) (w 0xbcc3c9400981c2 0xe1447b40e985f6 0x3a420d815f86fe 0x3840048d8f0baa)) (q (w 0x36cc52140098b26 0x242cc892d08c2 0x243c781f501c2 0x30c46be40098ace) (w 0x164c070881b0012 0xbec1798b6e8013 0x363c2c9815f0836 0x38400480e98baa))))))) (q (q (q (q (q (q (w 0x7d43f240098b2e 0x1b1c0a7866682cb 0x38400480e882db 0xd3434540098d0a) (w 0x328c34040e18c3a 0x179c60b8ae681d3 0x240af8b7682fb 0x14dc29e86d682bf)) (q (w 0x19a4298866a84df 0x137c36842b184de 0x1c444d742fd8d3e 0xc14221434d94ca) (w 0xc160fa83eb03ea 0x11121c2c1f5072d 0x7d4387439783ea 0xfae0fa83ea8857))) (q (q (w 0xe7a1cec1f50739 0x7d41cd439f83ea 0xfb60fa83ec8737 0xc321ccc1f50731) (w 0x7d4187430d83ea 0xc2e0fa830a861f 0x1ee2188c1f50621 0x7d44a1444183ea)) (q (w 0x10860fa84208887 0x25a2222c1f51149 0x7d449c444783ea 0x13060fa89b288db) (w 0x2342282c1f5150d 0x7d44aa455783ea 0x16c60fa88e48b27 0x251a1c9c1f50725)))) (q (q (q (w 0x7d404145d583ea 0x177e0fa87a48107 0x22c22f0c1f511c1 0x7d407d45f583ea) (w 0x17fc2cf862e81f7 0x167e095861c83eb 0xe722ffc4051255 0xb442ff4605810a)) (q (w 0x1b5e150839e8ce3 0x2fd2387c0390869 0x2a240e8475b8c42 0x1ee61b1839e8f4b) (w 0x1d323e9c3250e89 0x7640e947e585ae 0x74011858709e2 0x119c4ed848715a2))) (q (q (w 0xc9413785950da6 0x305415482e70f56 0x22da3fdc2231806 0xf141e98371012a) (w 0x16542cb835e9037 0x12440d897d0536 0x21843a682a900a6 0x17141118c030ff6)) (q (w 0x17da40dcc1504de 0x184c19c86d30856 0xf4c4e086c11456 0x9bc1d783cb078a) (w 0x300c3fd874d0552 0x1f32137cc150446 0x1b4c45381df0296 0xd942338a2b113e))))) (q (q (q (q (w 0x17dc3298adb19ae 0x29dc02980191036 0xe413789351a2a 0xaa43fd874d10c2) (w 0x88c6018c150b0e 0x10ae14f830e84df 0x26022fbc32d061d 0x9c077461387fa)) (q (w 0x78c0f381488ca7 0xd36208834c8da7 0xeee1dd83bd0b85 0x119a1dec4011671) (w 0x23240bb890d0f16 0x56c564823b10fa 0x1fee021830e8b87 0x233a018c4cb0061))) (q (q (w 0x85611a83a9042a 0xd52265c3251301 0xff45ff481b85e2 0x227e0698ac49137) (w 0xe5a452c17718b9 0x4a408348b1864a 0x8542b048cb8196 0x23461d78396842b)) (q (w 0x238607786e30179 0x3042472c05114e9 0x35452d48f989b2 0x241e0248cbc91ff) (w 0x2466180801d00d9 0x134c17f81b701ed 0x3bc05780709257 0x286435b492d806a)))) (q (q (q (w 0x51424d492f8cfa 0x24e60218b9c9267 0x304c041493b859e 0xebc458408389b6) (w 0x304c26d882a9287 0x32c23a482b81f2 0x3f42fa4475817e 0x162c1cf83030b0a)) (q (w 0x1646150859081fb 0x161408680bf0be9 0x251e319807f07c6 0x163c4a380390621) (w 0xb441f180fd0606 0x3f62c882a1093a 0x1a422c8c0d907f1 0x1f861dc83b70fc2))) (q (q (w 0x1a0c4a3c08d0c06 0x246c3428a290126 0x1a0c06a88d50d1e 0x180a4aac07f0126) (w 0x162c1cd4969947a 0x179c01e85fc92ef 0x26661dc839c92f7 0x179a4d5c32f061d)) (q (w 0x11c0ec879315a6 0x163c384878b003a 0x1a342c1868102aa 0x184336819b117e) (w 0x204a3c5c7150f8a 0xfe452483fd04ea 0xcbc18682d10d0a 0xe400c801d0bce)))))) (q (q (q (q (q (w 0x163c0e881d703ce 0x1a342c1868102aa 0x184336819b117e 0x1e2c34587150f8a) (w 0x1e2e595868c8b1f 0x29241188aa903a1 0x66c38a8273158a 0x1e4e3e280610cda)) (q (w 0x1e4c0678d490c39 0x14423c9c0610cda 0x292411889b39552 0x1a1406d889f04e6) (w 0x66c2c787150f26 0x1e4e3e280610cda 0x2bec0678d710291 0x75a514c0610cda))) (q (q (w 0x8c446481d118c2 0x2adc4114a3d8336 0x1a2c51e82730032 0x66c2c787150f26) (w 0x1e4e3e280610cda 0x142c1b0836311bd 0x1a1425c868b08ba 0x162c2c280db0042)) (q (w 0x2b2423286890606 0x1a3c3c9823503f2 0x1f14030866d0336 0x2fb441a48df8e2a) (w 0x1a1428583611576 0x1154345845d1a92 0x292430e8aa9036e 0x162c2c288df158a)))) (q (q (q (w 0x7e456486890606 0x1a3c3c982351192 0x163c38a87c50336 0x164a22ec0610cda) (w 0x18743428593880a 0x28a405f879381b6 0x254c102827304ea 0x184336819b08ba)) (q (w 0x11762c787150f8a 0x1a0c07ec36301f9 0x26664cc869091bf 0x35da521c5950d21) (w 0x1e2c3424a5b89f2 0x9b406d82750e6a 0x1a043e2819b04e6 0x296c34580610cda))) (q (q (w 0x75c1188a290c3a 0x184336819b00aa 0x1a042c787150f8a 0x3554345478b88ba) (w 0x1de434684b10042 0x11944648a750366 0x1540ec870b046a 0x184336819b0f96)) (q (w 0x2b2422e86810b1e 0x117638a87c50f16 0x200c5248411050d 0x241446f458f87f2) (w 0xdc343858f0d0a 0x18433685c30d12 0x1a0400e80190e2a 0x21f434887c500aa))))) (q (q (q (q (w 0x163e347845d014e 0x170c3458465104d 0x11743e280a70b1e 0x29e030866d0e2a) (w 0x2924562822b1365 0x214c053824f04e6 0x1c5422e87c50336 0x29e030866d0032)) (q (w 0x844a68d550d01 0x29d441a868d04d6 0x18740e981d90c66 0x1c540eb822b1452) (w 0x66c22e80a70f22 0x163e3e280610cda 0x163c2e1c2530291 0x117405387910d0a))) (q (q (w 0x1f14030866d0336 0x1c540eb822b19a2 0x184336819b08ba 0x5222c7c0a70f8a) (w 0x1c24129822b16ce 0x29c3c8858f0d16 0x1f14030866d0336 0x19b2053c45d0e2a)) (q (w 0x29c11680611766 0x1f140eb845d0e2a 0x117438a80a7045e 0x94e3b6868e814f) (w 0x184336819b014d 0x67453d40a78f8a 0x1a1c202859e88bb 0x20dc4ab458f8802)))) (q (q (q (w 0x66c13982030b3f 0x1e3c56180610cda 0x19b43bf80ff1462 0x1a1a385c0a700c2) (w 0x66c2cf471594b2 0xa1c07383f88b3f 0x274410284631896 0x26c412789988f17)) (q (w 0x1e2c3928159053e 0x1fc1c8858b0292 0x8144aa808d0c06 0x274442981ab0046) (w 0x18433680a701aa 0x1fc4bb47258e16 0xee42b086908f17 0x30741b0878b075e))) (q (q (w 0x27a410f88fd08f2 0x1c940a28c5b1006 0x81442989d10336 0x180c030866d01aa) (w 0x1c96053870b011a 0x1e2e05389470e15 0xe4407e895f0d09 0x19b438589550d16)) (q (w 0x3f634780a700c2 0xe443c5895f1995 0x1a3c030866d00fe 0x31ac347478b8e4a) (w 0x23430187e10e4a 0xe723c8c0a70e16 0x8c42a788210fc2 0x1e4434282e504e6)))))))) (q (q (q (q (q (q (q (w 0x1c94233878b0046 0x35403f83910b16 0x1c2c4aa808d0c06 0x1c9605380610cda) (w 0x3f4118854f0d11 0x6c429827308ce 0x424029801d0f12 0x19b406a89550722)) (q (w 0x1c94053870b00c2 0x1c2e197830c81fb 0x1c963468db90d01 0x5645db81ab0291) (w 0x1e2e406885313a2 0x4343c5839117d9 0x19b407e80a701b2 0x3645f6479180c2))) (q (q (w 0x36407e810d0722 0x1f1605380610cda 0x203442981cd0ea9 0x4343c887c5040a) (w 0x3f4030866d01b2 0x3640868a31014e 0x29c030866d0d0a 0x7e40b241cd81fa)) (q (w 0x16142c7851f102a 0x7341b180a70b16 0x18720b2c0610cda 0x2fc06583e9080a) (w 0x19b42c28165020e 0xd8c07e80a700c2 0x56c2424165839a 0x1f161db89488f23)))) (q (q (q (w 0xc0c07e8859014d 0x29c030866d01aa 0x18423a866c902b 0x296223ac1cd014e) (w 0x21662f38603065a 0x36942f388b30c05 0x1a04030866d1196 0x1a1c3c78107021e)) (q (w 0x25a243ec0a701fa 0x29c07e8107021e 0x1a1c0e6861d0806 0x22cc09687fc9167) (w 0x43c43e861d0806 0x29c40a8475020e 0x73634381cd01fa 0x29a201c4750d0d))) (q (q (w 0x100c08681cd00a2 0x12d20e6c0fd014e 0x7400d812b18fe 0x18433680d5020e) (w 0x165c0e64403814e 0x1e2a0b2c1650d22 0x81405387550f02 0x184336878f101a)) (q (w 0x3f455541cd81fa 0x144030866d014e 0x59434781cd014e 0x29c030886881fb) (w 0x7360b8814882cb 0x274411a81ab042e 0x11d6102880d10a6 0xd7a3c0c0610cda))))) (q (q (q (q (w 0x1664346478b80ca 0x1dfe49b877e902b 0x11243a184530061 0x161416887250c02) (w 0x163c5f3801d0c92 0x354c0498781120a 0x3e405888bd0606 0x1a140b285b90262)) (q (w 0x19b407e86830efe 0x1a2a018c0a700c2 0x24c2a880310806 0x3f434181650b72) (w 0x113c1fc4031814e 0x5942dc801d0062 0x29c07e86830efe 0x2372018c0610cda))) (q (q (w 0x19b4018878f02ca 0x8442cf40b180c2 0x2c451884039492 0x19b40b280310f1e) (w 0x3fc201403180c2 0x184336877f0206 0x1a0c05380930f1e 0x2aac33640b181fa)) (q (w 0x28c405880a700c2 0x1a1420087fc81ff 0x59630983f88207 0x179c196801d021e) (w 0x40445e810d008a 0x184336877f0162 0x29c07c80fd0d06 0x40c018868701fe)))) (q (q (q (w 0x43445e80450606 0x43c07c80ff0202 0x29c07e86830efe 0xc434380610cda) (w 0x23743c740318162 0x3f434180310aa2 0x354030866d014e 0xc6030866d014e)) (q (w 0x1c2053c56d1821 0x17d2058c1af036a 0x10142ef40fd86c2 0x1af4303863a81ff) (w 0x1545de41018bde 0x300430141038346 0x8c4af44038cb2 0x180c04286588893))) (q (q (w 0x114e38585e6810b 0xc322a8c7e70cb1 0x11240d1456d807a 0x112606383ec8347) (w 0x30422c2cbf71821 0x137435e45df8a7e 0x31e423086e08beb 0x1c2e0c98c868c0f)) (q (w 0x3042392c0311821 0xd644a8477f8d4a 0xb4426f80e48f03 0xd41a5807081cb) (w 0x5140a381f08697 0x1e3e199898083e3 0x13543fec5651821 0xe4215848290d3)))))) (q (q (q (q (q (w 0x55c54681d702f6 0x211626d884490fb 0x2a4a459c4db0f99 0x1c0418f832105ae) (w 0x232e26a8c10917b 0xc8246fc4d71821 0x138460849479442 0x1360268320929b)) (q (w 0x6c626f85710361 0x16722b8c4e51821 0x9cc0e181c519ce 0xcf44538cb10296) (w 0x18b44e78bdf0c92 0x12400c8ad114aa 0xe418d801b00a6 0x11bc344459d8646))) (q (q (w 0x255601183228c5b 0xc324b4c4e31821 0x7da4bbc2d109be 0x266628881d7008e) (w 0x9cc11049b38336 0x8c4146809a8443 0xf52110c0b70442 0xd0c43249d185b6)) (q (w 0x27464e88b929443 0x1a0c3198c090cb1 0x8f41248a47051a 0xa741c4838b0442) (w 0x1a40a5800714ca 0xc845e2801703ae 0xbcc2cb8a210062 0x5245c9834308b2)))) (q (q (q (w 0x79c02781e313a2 0x30da110cb93141a 0x1a843b7853511b2 0xea43418725047b) (w 0x1a0a179c7cf0156 0x30445238d2b047a 0x306c0d788ed05e6 0x165c39586490062)) (q (w 0x116453288390c9e 0xf543e780070b32 0x5c16d82e700d2 0xd0c506801d0046) (w 0x231a110c2e50442 0x3042110c2210686 0x33dc343423d8a6a 0x27461b58c0285e7))) (q (q (w 0x28863ce80930ec9 0x269e47f81a1134d 0x357a455c1b71155 0x7a45464a298a7a) (w 0x18161dc86049463 0x1a3a52dc2c106bd 0xec5054a758a72 0x2a1e1da8d7a9417)) (q (w 0x12e2544c15d0905 0xe7a555c2e7033e 0x20a42574ab78116 0x2b4e1718c569053) (w 0x1c22573c3b51349 0x2cae0ce81d302de 0x2cc05b82c910e1 0x2dcc40e805890e3))))) (q (q (q (q (w 0x2c360d08b0c968b 0xfea5a6c3af1349 0x339240cc3f91032 0x29d43444b5f88aa) (w 0x31bc0188c1116df 0x81423286e11792 0x66c45f80550462 0x2ed414d84d296ef)) (q (w 0x119c6948561096a 0x2ddc5c0885d092a 0x8b41028143117e 0x2dde02a801d0336) (w 0x292428881af1365 0x645bb85950462 0x22fc5b181d09367 0xbcc31d48bf83fe))) (q (q (w 0x1f1c35d42f39ad6 0x2d8e13a8bea8f8f 0xe6a2eec3b70bb9 0x304254bcd7b152e) (w 0x1e7c6084b778d6e 0x2ece66586829707 0x25a580c2f11601 0x2ed25dbc9c1138a)) (q (w 0x1c925decc811b46 0x1a942ca8bbf8e3a 0x2f2610280930d6e 0xb60168029027d) (w 0x4fc0358aa904e1 0x2fae06a825b0212 0x2fac0ca80d51589 0x165c01680250626)))) (q (q (q (w 0x12044878149032a 0x14c0848bc9090a 0x354046823103fe 0x1c92016c20508ce) (w 0x2f263528c790d6e 0xb404984670a9e 0xb610282310b2a 0x19245f5c4db0e49)) (q (w 0x1f725ffc6b70f42 0x34d417384b50fb6 0x19443cf8725192a 0x68435b8bff0d52) (w 0x814016858d161a 0xb604985950462 0x1a0434387e11349 0x25a434d46518c06))) (q (q (w 0x31bc3cf86510d8e 0xc42cb86830a9e 0x43c233808d0462 0x16545208bed0212) (w 0x24c102802d1236 0x75c324402d81aa 0x1b1e1c083708ca3 0x36c05c83a11251)) (q (w 0x1aec53a88ba8173 0x25a664a87249237 0x238c31a4bff8d6e 0x269434346358c82) (w 0x18ec5bc863491c7 0x30064ce86808c6b 0x1a6e34d8d231175 0x30025b7cb6f1175))))))) (q (q (q (q (q (q (w 0x1a4c34a8c038802 0x1adc31a869b16de 0x23dc3528bfe8c6b 0x2c1c188868096df) (w 0x3c09c82cf0162 0xaac23380910fb6 0x2dbc2418481053e 0x8c41028aa70286)) (q (w 0x2de431d40b1992a 0x119c590893896df 0x23dc1d3890f053e 0x1a0445d879f0d06) (w 0x9fc56284d30c66 0x155401682670162 0xa642cb83550aa6 0x2ed414d87f90d6e))) (q (q (w 0x81464081ff119e 0x1a32058c595192a 0x1fec6b18b2197a6 0x120414f88af08ce) (w 0x24447b83a70272 0xc4608879f0d06 0x33c3198681192a 0x2de635b80190026)) (q (w 0x1fe45bc80b104e1 0xa6414d83551902 0x154c0ff88cf176a 0x165401685970aaa) (w 0x1a92058c2050462 0x52448788bb11ee 0x6840ca84670c66 0x155401686810162)))) (q (q (q (w 0x2ed43fc86b70532 0x81464081ff119e 0x2c4c06786528163 0x75a2a9c10f1892) (w 0x1556118819b1366 0x2edc2b084950c69 0x2b124d9c29b158a 0x5225bcc635092a)) (q (w 0x3bc02e805f0306 0x2bb45e4809100f6 0x1584694848308ca 0x19241fc89b316f2) (w 0x176138827f00b2 0x18ea02fc8e30d35 0x17c34e48e39af6 0x34a424188e31822))) (q (q (w 0x1adc5bc8561075e 0x2b124d9cc950062 0x104c1d08561198e 0x26cc20a892912be) (w 0x74324805d07fa 0x22d202ec0110032 0xa5c17b80910272 0x107e20f881912be)) (q (w 0x1a1c4ce86eb0d69 0x18d4242829f1a06 0x1f5c6378467192a 0x50c3ed841f07f2) (w 0x2c402e8aa9154e 0x8c411681ff040a 0xe432485970b2a 0x155402c8011003a))))) (q (q (q (q (w 0x641388275005a 0x28c5da856080bb 0x158220fc22d00ee 0x25c03d838d078a) (w 0xb411681ff083e 0x25f43528724871b 0xab403883550536 0x125c24a818102f6)) (q (w 0x154c1c6855b158a 0x325410283f9125e 0x6400e85950c92 0x43c2aa80590022) (w 0xb42cb805d1892 0x2f40af809680b3 0x125c24a818113d6 0x9c43d4855b158a))) (q (q (w 0x645f68bc8883f 0x121404882f2890b 0x34a4241846515da 0x1644e4841f0ac2) (w 0x9c402e810f1892 0x8b4102801d0032 0x165c01685950462 0x3ac4fd802480b3)) (q (w 0x1a5202ecc490aa6 0x238c34d8c0100be 0x1a54200869281d7 0xff41fb8b6f00be) (w 0x2bb4637805d01d6 0x17623283af04e2 0x1adc3eb8c4901d5 0x1ec02e80db019e)))) (q (q (q (w 0x2441d083cf078a 0x2f2202ec3af0b2e 0x17e23280db1046 0x2f241fb89fb1251) (w 0xf6c1b7805f15da 0x119402e809707ae 0x1763248d290906 0x17e2aa80b10c91)) (q (w 0x9c0c0817b00cd 0x312458980cf158a 0xd943bf40b1821e 0x31bc16f8b75053a) (w 0x12545e589eb136a 0x32545628b79092e 0x165c05880310c92 0xf3e47a8b2081d7))) (q (q (w 0x32545838681061a 0x107e161881a87b7 0x1b403580a50271 0x9416783db083e) (w 0x3ac5548aa7036a 0x19242ca820504e2 0xb42cb80590aaa 0xc94278868c814b)) (q (w 0x3ae033806903b2 0x1a344ce8bd316d5 0x96c09c80eb182e 0x1e7c34186810122) (w 0x33c35b87d71822 0x2c405280db0026 0x32542cb8205090e 0xb401885550c92)))))) (q (q (q (q (q (w 0x1582052c0590b2a 0x81402c80a500ba 0x1654118822d03fe 0x16602f8555005a) (w 0xc43248c951b81 0x2c244d2891a80bb 0x29663786330d36 0x294087848b1891)) (q (w 0x2441e2807b00ba 0x12041d780b91792 0x29623386490ac2 0xd5414d897d0efd) (w 0x6c64a806b139e 0x37041568023002a 0x125c24a818102f6 0x31bc052855b0292))) (q (q (w 0x9a40ca81a10046 0x17c02c818504ca 0xc42aa8649192a 0x8b40ff82050b2e) (w 0x16601685950462 0x17e53a89810d75 0x29663780311822 0x1aea05ccc6f1821)) (q (w 0x2e453a87290802 0x2bf41c88031014a 0x193c1918325092a 0x8c5e28aad0292) (w 0x6c13481950342 0x1642ca81ff040a 0x1a0a05cc5550b2e 0x119c3cf805f15ae)))) (q (q (q (w 0x31bc075cc1100bf 0x2194627827084b7 0x96e018825b064a 0xf6e06d80cf0fad) (w 0xff42d58c450d09 0x193c12d86870802 0x6dc138425b8b2e 0x125419181490032)) (q (w 0x12d44d0846508ee 0x81405c825b05ce 0x1642ca823103fe 0x136c35f40b98aaa) (w 0xc943198c110e8a 0xc4138886507b6 0x33ac077425b8342 0x1241c682fb03e6))) (q (q (w 0x94143814909a6 0x1e7c12d82670fb6 0xaa404b8683149e 0x268417f84650906) (w 0x8140d082e7096a 0x1654118822d03fe 0x1554324859700b2 0xd7a12dc0b9005a)) (q (w 0xc7c012802f004e 0x171400542ff8dca 0x7cc35281830122 0x2b1417f80490e4a) (w 0x1bdc02f400b8b2e 0x94024872514ea 0x2a9c3eb81b516a6 0x165c02c822d0016))))) (q (q (q (q (w 0x31bc2ca85550c9e 0x81412d84670902 0x99c13a82310172 0x257c46789f68017) (w 0x7fc005805f9252 0x2e10280b9045a 0x330c20084bd0d69 0x14742bd85791a5e)) (q (w 0xb9416d8bb70ac2 0x165c11682750016 0x16412d8c6f0172 0x2e1028595005a) (w 0x21941ed832501d5 0x292075cc6f0062 0xe8c2b08bbd0fae 0xc8c383805f064a))) (q (q (w 0x6c00a8023178a 0x120411681ff04e2 0x193c07580b908ce 0x1642cb855504b6) (w 0x17e10282310b2a 0x2e02f82650015 0x154c4e486e30ac1 0x9fc0588c1b071a)) (q (w 0x1654116820504ca 0x164024810f0aaa 0x2c6248b13004e 0x106a02fc02d0b2e) (w 0xbdc048838b0346 0x34140768195178a 0x17c13889ad01e6 0x312458980cf004e)))) (q (q (q (w 0x165c2aa800b021e 0x16401681ff040a 0x218417384668017 0x208c576402d95ae) (w 0x17e01482c480b3 0x19ca052cc190e49 0x1a2a058c67b1aae 0x19b205cc4eb097a)) (q (w 0x118416788c30bfe 0x165434640eb931a 0x1a2c0d1c4bd0307 0x15ec25d851d01d6) (w 0x3ae34884050afa 0x9d413d89530cd9 0x15fc32c868901d6 0x14d429f879f0a86))) (q (q (w 0x1a04072868681d7 0x20741a385e701cb 0x8407a41b596e6 0x10bc4ea838306fe) (w 0xd8422441f388c2 0x146a12dc2cf0c66 0x19b4063825b1b2a 0x24440a4825b832e)) (q (w 0x26342308185121e 0x12ec0d1868b0f46 0x14d4348879f0afe 0x1a2431985430cb2) (w 0x61412d41a38a7e 0x52467d86330afe 0x1a442308911121e 0x1a242a186590a6a))))))))) (q (q (q (q (q (q (q (q (w 0x192212dc79f0a7e 0x1cec340829f1272 0xa7424989c30dda 0x6e40db81f30a4e) (w 0xb3c12d84b11606 0x243c488814919f6 0x1e7c1c8858708c2 0x196429a869107c6)) (q (w 0x14fc34486330a86 0x7ce20083928373 0x1a1c12dc535111d 0x312a133c58703e6) (w 0x161c5a5818516ae 0x1e7c10283910afe 0xbfe1278caa858b 0xb121a3ca610f09))) (q (q (w 0x81417f834704fe 0x6e434582670cda 0x196431986890346 0x150c01886910c3a) (w 0xf8c29a853f0f3e 0x81462540eb81d6 0x6e612681488347 0x99e0b888030291)) (q (w 0x1aea162c15b0a9d 0x162c2c381f30b2e 0xd1e1c8871b0a7e 0x18f21afc5970e35) (w 0x30421a3c53f068e 0x129a1c5c0f90e26 0x67c3d9438d9a5e 0xe4e02b809319e6)))) (q (q (q (w 0xe8e00f87b31295 0x10165dd806510c9 0x52220fc7d71af5 0xd1c67f44859ac2) (w 0xc8c1788320868f 0x1afc36d81008917 0x1b6c459863a8203 0x11ec49044978d7e)) (q (w 0x15e600582388aab 0x9340a48b670ea9 0x185465d82890122 0xa261028a11006e) (w 0x3541ed81150995 0x316c0dc411590ca 0xc8c466847d1362 0x6ac00d8023103a))) (q (q (w 0x254c08a8853178a 0xebc14486a301f6 0x2502144c595040a 0x52412686150a6a) (w 0x20344d88c5b00fe 0x233414f847d0d06 0x8c40e832310c2 0x8145e281ab0036)) (q (w 0x9ca2c5c9530b2a 0xa24102858b022a 0x9ca144c59501f6 0x1a1a2c5cbc510ca) (w 0xdf460e42898512 0x162c508881d070e 0x48c1cb4387840a 0xc941a285e70bff))))) (q (q (q (q (w 0x8141c386a30b16 0x1a1c144809d0b2a 0x45468388cc8513 0x1a1c144858b103a) (w 0xed41cb4115840a 0x166408a86808513 0x166c5418286822b 0x303c2318861012e)) (q (w 0x26c45f8895318b6 0x68400d80230372 0x254c62d89b10356 0x305c5ec868c8373) (w 0x2fc0678792870f 0x9d40dc82730b17 0x162a0dcc20512a6 0x162e102895304ea))) (q (q (w 0x1c1c23183a51141 0x27a40a446158646 0xc8c30a815908fa 0x23540d5801b0046) (w 0x254c0dc858b10a6 0x214c0d582668373 0x5245b387528357 0x641918c0f08fa)) (q (w 0x5c410b81ab0042 0x254c0dc823b046a 0x6ae08a8681040a 0x1a2a0dcc5790465) (w 0xdac04b42338aca 0xdac642846284cf 0x44c2f34579957a 0x317a089c61d0c66)))) (q (q (q (w 0x14f4137458b8606 0x18560cb8b1484df 0x1fea31acd650c99 0x644472469b89ce) (w 0x1bae26c89aa8db7 0x8822bac5750891 0x150c55b4221826e 0x17e0a1805e8def)) (q (w 0x7120e0c2930381 0x15bc12f42938526 0x1ca6272881e8e27 0x322a148c291044d) (w 0x14ec053406180c2 0x1d4e29d839c814f 0xc621d1c0190745 0xc46b7431981aa))) (q (q (w 0x20e07c80828eff 0x24b22cfc0d50b3d 0x4cc3df47938266 0x5f6018817c8f7f) (w 0xda3fdc7cf1921 0xa3c39440378a8a 0x1ca606d8bec851f 0x20a3bfc4db0efd)) (q (w 0x1442cf40838232 0x1efe06887be8b3f 0x5f240dc0311991 0x1594332417d89ce) (w 0x22ce2ca86d0903f 0x23723f5c0cd0fd5 0x288c18f48b581b6 0x15a460848cf8dca)))))) (q (q (q (q (q (w 0x16a42db81e091bb 0x62413a826083c3 0xf9c05f8c2484c3 0x1d1c60845a987da) (w 0xaf615e85548b6f 0x19d22aac03f0bf9 0x76439348e38ad2 0x29d43e384708e4f)) (q (w 0xbc417546c18d82 0x1f1e00c805e85d7 0x239634289490d0d 0x273a360c6c10d75) (w 0x1a1a47ac019003a 0x176428c491b872e 0x24c1b383a8925b 0x1a0459e80e0925f))) (q (q (w 0x3da070c6850d0e 0x3c249cc0dd0026 0x14dc6084941998a 0x305c58381c092bf) (w 0x17c64ec85f08383 0x24224d5c5670d09 0xb34381490982de 0x1c0e1688574859b)) (q (w 0x26ce0a780810521 0x31224e1cd11087d 0x15b24e4c10f01e6 0x1a5435f85ef17a6) (w 0x1a5435e82d10c76 0x150433b456d8d5e 0x20bc31e49d58cae 0x27de216868493b3)))) (q (q (q (w 0x19643428c9b0d11 0xc46c485b69423 0x147628e8b628b6f 0x288e008801901e9) (w 0x1b2a078c93901e1 0xfea49cc69f09c6 0xb4a53ac3f915ee 0x1d2c41e4a8385da)) (q (w 0x20f644c82e30b12 0x6b625781ad0971 0xb9c0d08cbf1359 0x2bf61728d8095ef) (w 0x2f12583c0fb0d0d 0x2e843424b098682 0x15c43082e51643 0xed45214b538c92))) (q (q (w 0x2d4c3418b57872e 0x1c946d384d50d1a 0x1594087849d064a 0x1a3c1378a2e96a7) (w 0x19b453d8a550296 0x354010801f0b1a 0x1fc08483930cb2 0x357a137c0570216)) (q (w 0x43c3b34a2f89c2 0x179c090861d1626 0x135c34441218d0e 0x15c6cd44d78d1a) (w 0x64c48481f696c7 0x15c085806516c6 0xb9c6798a7b0126 0x1c745dd801f1a6a))))) (q (q (q (q (w 0x2d8e32686e100ae 0x2de63ca80a90e81 0x2ed6331808b0c79 0x19a632b856f0cd1) (w 0x19b22f6c5ed0d0d 0xcac3404bb78ad2 0xba44cd4bbd8d1a 0x2f2623088229337)) (q (w 0xe145888b471769 0xe161c28be90736 0x2662588c3cf072d 0x5c0364999833e) (w 0x2ed62728724968f 0x9441d5847b0471 0x135433c4bd38122 0x86405a4bd98cf6))) (q (q (w 0x236430d40b58176 0x30e31086730186 0x2dda30dc7cf1035 0xc241cf46218f3e) (w 0x2edc608430987da 0x23663a189ae8f3f 0x18a24d7c84f0011 0x46c34385e10842)) (q (w 0x304c46e4be980b6 0xcc415a84c491bb 0x15ec4c0818706f6 0x16ec5fa878f100a) (w 0x18cc060827b0816 0x5a442241878afe 0x151c15b84070ba2 0x77c01d878f09e2)))) (q (q (q (w 0x61c3148d310c2e 0x304c46e868717d2 0x5a20c3c05b0236 0xadc27841698a8e) (w 0xd9c1e383a8856b 0xdee1fe878e856f 0x1a44301851f0fe9 0x219447344078cb2)) (q (w 0x30ec00f8c1e898b 0x43c6bc88088a8f 0x2cfc608457b8cda 0xf2c5b886908aff) (w 0x163c59c86010d0e 0x1a3c018868505a2 0x139c637868b021e 0x1a442ca8dac8b1f))) (q (q (w 0xc641fe82750eda 0x1a3c083858f0b22 0x74345809308ea 0x179c02886490f12) (w 0x2a9a2c7c5b9008a 0x164418c827301ce 0x74049810708ea 0x6dc39945918b72)) (q (w 0x16ee464819704e2 0x19243c484e70889 0x93c348803100a2 0x1a3c2dd80930472) (w 0x16e4049823b08ea 0x12d40db8be68473 0x1e24181801d120a 0x2d0413982710456))))))) (q (q (q (q (q (q (w 0x16e411c809308ea 0x16443ec8b0c8457 0x8ac2dc801b003a 0x35c4d7422b8b1e) (w 0x208400d8a548473 0xe418783030472 0x1a1c2f3832d0b02 0xc4211cc045003a)) (q (w 0x1184413430f9572 0x1a2467685de8b1f 0xc0c01886830b1e 0x35c5a445918f12) (w 0x2a9c0db84b68b77 0x19b447f8b0d0a26 0xfe411c84110ad2 0x1e2400d801d07f6))) (q (q (w 0x8e606b85bb0b22 0x30422c8c14f1a85 0xb8c0b245d19b12 0x20f43438899064a) (w 0x33b401c830e82cb 0xfec167883f0d02 0x23543cf430f8032 0x33b441086f70cb2)) (q (w 0x11a41c886330062 0x6ac3cf45df8a7e 0x59414f86f70cb2 0x154589864909ca) (w 0x10442ef83030092 0x641878361132e 0xe4411c86330062 0x19b2187c53f08d2)))) (q (q (q (w 0x1bdc32c81ab100a 0x12d425d8165053e 0x18cc18180490226 0x6c187861d0472) (w 0xfe41fe83fb06c2 0xbb421a4165803a 0xc2e38b9d05aa 0xf8c1cf80870112)) (q (w 0x33b4410853f0c66 0xfec1b081650d02 0x8e424e8039003a 0x19b2001c4690722) (w 0x6400140878b62 0x22629f87248007 0xe001858f0d11 0x640018b490d05))) (q (q (w 0x3ec37386588007 0x59634484e51b12 0x209c34484e502a1 0x1a2432c8541029e) (w 0x154676855682a3 0x1a1401881510c92 0x1a2432c85410006 0x28c0778aa682a3)) (q (w 0x2aec1d380950152 0x29c414f85130fb6 0x4446a815114a2 0x7441380510032) (w 0x54600180550012 0x45c3438b4f0d19 0x24430185970b2a 0x30442a08d890cb2))))) (q (q (q (q (w 0x16da11cc6890062 0xebc2e086870796 0x179c67686810756 0x165c2db42d58c66) (w 0x249c34342ed99da 0x8e416a829f05da 0x18cc2f381510e8e 0x144023868119da)) (q (w 0x546001868500aa 0x1a3460b84ed111d 0x192425d86890b32 0x1ffc346423982a2) (w 0x1a240a8864909ca 0x16542e842d58bce 0x8e434382d50ace 0x6c00e84b50976))) (q (q (w 0x192427280030d0a 0x124344803102a2 0x12ac3ed827082a3 0x8e64b282fb09a6) (w 0xaa416ac2e714ed 0x11fc2ad8a1c85db 0x29ac5be829c861f 0x2a9417b83f287c7)) (q (w 0xd5e603836b06ae 0x16f441f8a570969 0x260223fc36905c6 0x17b426044ab8b56) (w 0xc943d689b50c3a 0x20742cc83690d0e 0xcf6340833d068a 0x13b64c683130dd9)))) (q (q (q (w 0x2184191829f02c9 0x16540cf801b0c92 0x116c25a85990d0e 0x1a3a0b2c4f5095e) (w 0x158c336868508fe 0x1a4223fc5690ace 0xc94589855b8512 0x163e2ca85990d0e)) (q (w 0x1664343832516ad 0x16f6087885a8b6f 0x16da2e0c3b51161 0x163e27f858f0b7a) (w 0x11545af8b3f0479 0x13d427f803116ba 0x163c1a285950d22 0xc942cc891a8b1f))) (q (q (w 0x3624619879a8b8f 0x2cfc4e78c9e8ba3 0x11545dd8a6f0046 0xefc3018a730c66) (w 0xc41a885d10b8e 0x166434384f509fe 0x163c34185950d22 0x18cc563879a8b8f)) (q (w 0x165401881b51822 0x15945dd858f0d06 0x13d427f84550d16 0x359c3cb8c10836b) (w 0x2cfc2b281b50d0a 0x13fc01884550d16 0x163c341859509ea 0x6d62cc85c706ba)))))) (q (q (q (q (q (w 0x158c34283570d1d 0xefc1cb45c78ace 0x21846d38c108bbf 0x1f2c61f8b5f0046) (w 0x6d42e8805508aa 0x13d427f85950062 0x2c4a0dac58f0d06 0x226c342458f8b7a)) (q (w 0x1efc336868b01de 0x2d7422a8bbb004e 0x18cc62482f300ee 0xd145b9868110b6) (w 0x16640da810f0b1e 0x94a0dac4f509fe 0x3b407782750012 0x7c44383ea84a7))) (q (q (w 0x159c2008253017e 0x32da129c6810d0a 0x1dc013825301a2 0xfae2b3823c84a7) (w 0xc3416780d1139d 0x94c34183eb0d0a 0xc458d8c4905e6 0x1a040878687064a)) (q (w 0xf1c1b3897884a7 0x8f43b686830d1e 0x180c2bd856904f6 0x292c30e85ab023e) (w 0xd445b987c304a6 0x166434384f5068a 0x6d432485950d22 0x159411e42538062)))) (q (q (q (w 0x6c34184b50d16 0x3244f387ed003a 0x180c3b387c30062 0x179c58985ed0246) (w 0x1a1c27a810f04a6 0x6d42ca86910b32 0x94e2ef86028247 0x1bf21a8c1230b6d)) (q (w 0x1a2c3448165062a 0x6d432484e109ca 0x115669b8d88862b 0x1a2a18ac3150e49) (w 0xc5223fc56508fe 0x13d423f859508aa 0x180c1df8b0e862b 0xd7418a808f15fa))) (q (q (w 0x1a442cc86870532 0x94a18ac1230b2a 0x256a1aec691011e 0x2634342868b0802) (w 0x1c946c4879706ae 0x26ec3988361154a 0x1a043e185c706ba 0x13d41928315103a)) (q (w 0x6d42ca85990d0e 0xa2434143158246 0x1a1c192831508ab 0x48c2ca86910b32) (w 0xd5c1de8684862b 0x1a0c2e388bb0f2e 0x1a1c19286810512 0x48c2ca86910b32))))) (q (q (q (q (w 0xd5e0da86490bce 0x19b434280010d15 0x14c408a833d09da 0x1e6c29985370f2e) (w 0x1a4427d84f51b12 0xc40da86490b2a 0xb8c65040018606 0x138434581651302)) (q (w 0x11fc34180011822 0xec1ab881d06a2 0x166434384f5064a 0x48c01881b50c92) (w 0xc5425540018bce 0x1a1c19280010c66 0x29fa000c1230b32 0x19b4345868506ca))) (q (q (w 0x15a42b28567022b 0x1e5c4e3892e82cb 0x11540b287250f36 0x94a0b2c6810d22) (w 0x1e5c1b389bb0122 0x45218ac6910f36 0x22ec49185690aca 0x18cc22a8031062a)) (q (w 0x2dcc34087c302ca 0x19240918001068a 0x16543438691036a 0x253a000c3250b32) (w 0xcb42ff4115804e 0x5961248cd48247 0x1c920dac3030355 0x10042bb43158c9a)))) (q (q (q (w 0x12d45158238867b 0x68406d83a506ca 0xb8c5208929133e 0x8e60da8c6f0d6e) (w 0x1545a28af7154d 0x9cc0db82fb0e9a 0x12d423282711752 0x268406d88db06ca)) (q (w 0x2904494899f0342 0x31bc35b823905c6 0x8e633e81b5836a 0x2f6a1a8c1b50e8d) (w 0x7c00c8ce514aa 0xb940da8d5b07f2 0x11560da8ce486af 0xc7c5ed83f110e5))) (q (q (w 0x2b4c23080031752 0x8e4172835708aa 0xb9c522423986a2 0x11840018bda88ff) (w 0x1d1447144ab95a6 0x44443283250e96 0x244427899b172a 0xd5c1fe84ab0126)) (q (w 0xd441718239036a 0x6d622a81b50cfa 0x140211cc0551321 0x111a1a8c2f705f6) (w 0x5243af8649192a 0xadc342868f0d22 0xd3c1a4829d06ca 0x165c4e580310686)))))))) (q (q (q (q (q (q (w 0x9242cc83a90226 0xf3408780911a56 0xea21abc1111892 0x1164048888b164e) (w 0x43c08883cd06ae 0x231c00444559892 0x44c445883908aa 0xd5c04883a908b2)) (q (w 0x31240878111079a 0x115415f8bd088ab 0xf3422c83a906fe 0x43c1ab8091149a) (w 0x921abc1111892 0x219416d802b178a 0x5c18f44558092 0xd0c024822100da))) (q (q (w 0x44c0888c49021e 0x13b627387248957 0x220227dc29f0b99 0x299c2cf44ff828a) (w 0x26a22bdc19b01aa 0xa7c37b458f8a26 0x12040bf8bc28b3f 0xb2c0c0849a8903)) (q (w 0x5cc01b81608597 0x12c65eb84b08b6f 0x16f656883a51565 0x13a41868597079d) (w 0x171e18187990b0e 0x251a2e6c5950f31 0xaa44ed8ad709fa 0x177e245829c8ba3)))) (q (q (q (w 0xa641e2836711ed 0x18a657a88f68bff 0x107a373c4010995 0x1a0c3cc83cb075e) (w 0x14c693441f8a86 0xdac06b88828e67 0x81c50b82128f5b 0x17345258b108427)) (q (w 0x1eb420f83cb075e 0x1e641e287331382 0x1a3c2a186831a7a 0xf2c343441f8a7a) (w 0x107c2a186830f32 0x1eb62308ba2883f 0x1a122efc2a90bbd 0x1a3434087bf9a22))) (q (q (w 0x177c2cb86870b9a 0x1e644c28a0500a2 0x1a0c12e8d3d1582 0x14f434782230a86) (w 0x171e16885c68fb3 0x1fd649a83670bbd 0xd6a3ffc92d0ac1 0xa740a4830103ce)) (q (w 0x133c3ff85270a52 0x64401180150012 0x11dc28881d717e6 0xe9c49a82a708fa) (w 0xe9453448058752 0x32a241ec05108fa 0x5456589af01ea 0xdac0e3801f0046))))) (q (q (q (q (w 0x95c10c82170906 0x2db441e83ab011e 0x165c402850d0ac2 0x9742e687ad00a2) (w 0x1a0c69e87990fb2 0x14f434782230a86 0x292c65441c7883e 0x71c0e9848383ee)) (q (w 0x15845b68257028e 0xeac047850d06d6 0x1442cb8805107a 0x1f6412e85cd0f5a) (w 0x1a3c20f8d3d0f32 0x88c2a186830a7a 0x7dc68e8108838f 0x7c0118015099e))) (q (q (w 0x14440eb80090322 0x124c23c87f5053a 0xd9c41e81c710ba 0x1442cb880506d6) (w 0x173412e87ad0fb2 0x1a3c20f8d3d0f32 0x71e2a186830a7a 0x30ea1dec3bd0bcd)) (q (w 0x4bc5e6441f8262 0x1f661008c4a8f5b 0x29ea402c3af0841 0x13546af483d833e) (w 0xa460a78290908b 0xc34167861307e5 0x48e1df81228c27 0x1d8242dc127178d)))) (q (q (q (w 0x2345644873841e 0x7545d583209103 0x1d3c45184b8910f 0xc1e18385ca911f) (w 0xe5a44dc2a51535 0x281a400c39d1002 0x6bc5f748a3866a 0x8ae06a822a918f)) (q (w 0x28c40f285c317c9 0x170e0ad81d1117e 0x7445f288c704d9 0xb3c22948bf82b6) (w 0x5dc46485c903c6 0x13640e887090072 0x1a340ad85af0d02 0x21f2229c19d0b86))) (q (q (w 0x11c51e85e7065e 0x1a0426c84531592 0x1a340ad87090b5e 0x67445f819d0b86) (w 0x172427b81f688a7 0xa2c0ad81d1096a 0x1ecc00e804717ca 0x6cc3d144f7833e)) (q (w 0x30cc0bd8cd50292 0x13dc0ad8b2f0402 0x7427984b28b87 0x56c39d8bdd1332) (w 0x1ecc22985c3114a 0x1a443cb8d588967 0x7e40ad89990b2a 0x170c33e868f09ee)))))) (q (q (q (q (w 0x51c10544f388a6 0x13dc259845b09e6 0x67c22985c3114a 0x27da229c6491866) (w 0x1a1c17983fb0656 0x2441d286330b2e 0x56c340854f0b72 0x2e0c34144b38f22)) (q (w 0x13542598ad709e7 0xc41118545091a 0x119c637868b08d2 0x12ce324815b08a6) (w 0x13f427bc31f0afd 0x26e42598bc30f2e 0x6c0ea801f0046 0x31bc0ad80310df6))) (q (q (w 0x192422984670e76 0x9941348a488967 0x13da132c6490966 0x144401184fd0036) (w 0x31bc01884810f2e 0x119c1328be50e76 0x9a6324815b08a6 0x56c1258cd50a21)) (q (w 0x119c1328be5121a 0x996134864908a6 0xc402a85d50d01 0x1e5c3d98c6f0d16) (w 0x9a6324826508a6 0x11c34086eb0bcd 0x9a42a2848d00aa 0x1e4414f84690446)))) (q (q (q (w 0x1ecc01c845308ce 0x1922132c64904ca 0x1664070426980aa 0x25c4d7884f1446) (w 0x316c10c82490ec2 0x640f281490402 0x114c52f8511003a 0x56c13280510c66)) (q (w 0x2d9210cc2690c92 0x12365f28c330402 0x86613286490432 0x1a32259cc330c91) (w 0x1baa27bc5e71762 0x13dc3d88545853e 0x864346864903b2 0x12cc2f382690d02))) (q (q (w 0x1a4440285608433 0x1a1c19981210512 0x2a8c5e244f78bce 0x5ec3d885450d02) (w 0x114c345868d03ee 0x7643d981a90bce 0x19240ad821903aa 0x1d3c58488168a8b)) (q (w 0x1a0c04b85350772 0x8c03f860310c2 0x1a040918b328b87 0x165434885e70b86) (w 0x1d8424682490c06 0x15140f481490402 0x8640ea87b30352 0x48e324826502b6))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1974481),(1,133606435152015),(4,1094496220117393614),(5,1121499123834839191),(22,8929264581400738447502),(24,63),(25,72845455256526777952116878),(27,126456119107681),(32,1823983689688825871),(38,936862535235395729),(44,1080993118353318058),(46,8855364992571939094570),(47,6494033124652429222030),(48,3947959048583220944910),(65,292188005004832083848032673817),(66,100065759387671),(67,12483215470),(68,67077592113239),(82,1053955570690605103),(83,517974436394754110),(88,72543592795042589885022240),(90,7969808679346279465096),(92,1053904442594492496),(97,8043618172539943247899),(112,8634085152673194278943),(114,8265069145375096692753),(116,1080977166776893472),(117,711634168174010400),(120,544759510679549847462653173908),(125,136354878382177),(126,8634058127227139080218),(127,4501523517975895973914),(128,4868357728521052536720790210961455),(129,70730646913613845308473515),(130,720663361889681553),(136,86871888822305),(137,86871888756769),(138,544757696257672149703024877713),(141,1008893188419747873),(144,123159195025441),(145,1040432128900579342),(160,222104838832168),(166,3800263492206267260946),(168,8966176092193541447823),(169,128658297176175),(175,69521389070625237620080840),(178,6826119563322598949017),(179,711654513233231905),(180,13282191719156867989543),(182,8855473083357954695207),(190,1080943080708104230),(193,2039920),(195,594278924532754700496550617105),(197,3910943956098768789544),(209,8966135553199758074039),(211,1080990369439408224),(213,133603213631566),(214,1058470170803470504),(216,486447589735653418),(218,13893034107),(220,1121499123901980838),(222,3288653839),(224,594273484366512391468930646047),(227,6457076563563996700704),(228,130307833028780),(230,101716906573991),(240,4132304886632550826000),(246,103366643785882),(248,131953543487662),(249,272376128451608583906833727519),(250,963870386419859479),(254,1089973375009251358),(262,9150666047630171045977),(265,66497783087353573571510412),(266,616567288136468207895427080342),(269,9150679559526753444023),(272,1013423727491358865),(277,118210050842783),(281,1917051),(283,119854687174715),(284,1035941726299537583),(286,549505682375368766),(291,571996609764109536384212213782),(297,684613670324011040),(301,15100469335),(303,549472143847866394),(304,851239157404917786),(305,549471593488007194),(306,133056410607662),(307,8966104024150317400215),(308,13892706350),(311,1058459723630903455),(321,544998783004925981),(322,74962330121229603585056975),(324,544988887064903712),(325,101716571013289),(326,968388282986971311),(327,463901001343385614),(328,35667111960142563678347286),(329,4058495388490882342926),(330,216059672625224),(344,136355683680375),(346,4169459605551006162992),(347,1094492921246458006),(349,995413729243398294),(350,131957033328807),(354,8523413693231168676015),(355,1094502817254269082),(357,136355549880457),(358,39216931939441972540383522010923368584),(361,3911088088881178435656),(362,129206509420719),(373,1053962173599563979),(374,1058472920455176367),(375,3911128624576493871176),(377,123155906756641),(382,1117021364273741935),(383,9187573050422951600297),(386,302090920856209824533436432410),(387,33550938513120635583389727),(388,2474746159045824335052068446486550),(389,495439944778072134),(390,495439944778072078),(391,1080990919330308294),(392,495439394686681102),(394,1080990366084055158),(396,8929210523360460988575),(414,544998784078979163),(419,569518312424362021459212066848),(421,72845344589573134576918664),(422,8929264586899236511901),(424,1085495068377850032),(427,968374535803076641),(428,1080981022584717456),(429,1080987069898670224),(430,74961333632214064328998944),(431,126458938441847),(445,995357646565670929),(450,569514684466311556304588169298),(451,1080992563093700655),(453,549504033107664927),(454,4868357728519133859144001338818602),(455,73752592536779443454320793),(457,8670902060383414247575),(458,2474726347773807794837030472777742),(459,53332220182560),(460,396364601467912214),(461,531473140380483606),(462,531473140380385302),(463,531472590289027094),(465,963884131993116827),(477,1837521980254421017),(478,648571678762852384),(480,36271058496239748084465688),(487,1080987069696835665),(490,123709622419609),(492,481939042305957930),(493,123157852938333),(494,9150593986187843231944),(495,1008925627905581208),(496,1085494516071653521),(497,1094503917571219660),(498,9150512885652569923662),(499,549489738181656650),(500,549489738181656602),(501,544996034158977086),(502,549489187821797402),(506,990912328639266973),(511,132506923425937),(513,6715299453202066006103),(514,932341340938920081),(515,1116992773347500129),(527,1013406134097363089),(528,508960090112655377),(531,436899197002965021),(532,436896998114123801),(533,896276804355612686),(534,436899197002973215),(535,1099011915513651410),(536,481935743771074586),(537,414381198463688735),(538,463918595744325646),(539,544983389170819097),(540,4501537040868869390367),(543,1035947773277429850),(544,64878904459326),(545,50583642456138),(546,66528171900990),(547,544998784213147710),(548,4501415426636164587551),(550,62129588469840),(553,129208119910446),(554,114363102503057),(558,8671005645374336917646),(559,213862662881379),(566,534855082600846817327569305679),(567,544997684231815238),(570,1094477526070411414),(575,129758144356527),(576,9150666051479267647654),(577,594281949061007635598984601659),(578,824257699667894444),(581,113813212414094),(582,8966203114338980913327),(587,4868332954608103725045282488238094),(588,70428415436174596618125454),(593,508965588342366287),(596,134702725243050),(597,113810057953313),(600,1080993118353334442),(601,127005875372078),(608,53331682918429),(609,132506923163803),(610,114363102126230),(613,114905475416096),(614,8855504637145870639246),(616,74962366987671961165291689),(619,16108011631),(630,67078128787503),(633,1089988765756014654),(635,604184865133876913952384753751),(636,132506923425967),(637,896269657999597593),(639,131953543487632),(642,531485235276636207),(644,121510666354899),(648,11812593830),(654,134702858772571),(657,1049400842966925360),(658,74962367014719950362837190),(663,1117026313418735794),(675,1085463728202440849),(677,1049405241550602328),(679,1040455773099507878),(680,819718358127042586),(681,8265132239754842243105),(682,4169428079254035619857),(683,64878568759358),(684,8486430115495793786927),(685,1116946039740956704),(687,131957033476281),(693,128655343706227),(694,4868357728522676066379758568325216),(696,549504032637960239),(697,1053944579600900150),(698,409872651033993247),(699,66528171884636),(700,73450877604221746274427030),(701,12550791327),(703,1053955570690605118),(705,113811198918825),(706,8634112121488494018607),(708,123709286916303),(709,131957099716687),(710,129204361674911),(711,68614325631402508985647258),(712,34155954712645875041427470),(713,8965919310588319866906),(718,601708682639383818907426406574),(719,896264160105914399),(720,213308745809960),(721,224853617901608),(723,9150593984536695742522),(724,465513817596995778698006904906),(725,10469777501),(726,3186987),(727,113811198918822),(728,7919747131),(729,1058470169864003759),(730,129207382007967),(731,1035919732711039073),(732,968374535870169230),(733,1094495120403980431),(734,601708682897674255939212263575),(735,133056746512539),(736,941318849084186656),(737,4888632705346570713540258388099193),(738,9187568539678377894089),(739,356562701026769150240463708174),(740,129206173704365),(741,396364600662482975),(742,16174211127),(744,72846304045475188767637681),(745,1035941176207663182),(747,120410483581087),(748,102266997989527),(749,531483586009358398),(750,5608458770086332391440),(751,8523364152535823220878),(752,53332219789341),(754,968376734893449369),(756,8965964399368870363290),(757,1117010364996706320),(758,123155772473377),(760,1035927979517992976),(762,1053965465556934752),(763,4058720588815363350542),(765,2312459644815663473045342135771150),(766,4169428079254035374094),(767,9187573049875075080398),(768,65289927034748691030958154),(770,4464643538427195088921),(771,1094506666081763439),(772,8154384211972057055372),(774,9150621011629736509529),(776,481918149437284378),(777,542281209871246917803211751438),(778,1085496717980688557),(781,1117021365079556206),(783,1035951071812313184),(784,1089990963973775422),(788,8486475169637500330190),(790,1035894442332799046),(794,131956831813743),(795,851243555451494426),(801,2312459644815663563120083932143647),(803,8670983144970466771151),(805,1053965469784858720),(806,131956831797359),(807,131957100232815),(808,93469629595694),(809,8117288054694580748433),(810,5030616993865470451630607920750618),(814,126458199982199),(820,1089973376619864118),(824,481935193209790493),(843,1053968768856678506),(845,360331405596942367),(846,1089997567486255182),(848,1117012568717582426),(849,1117015867252736089),(850,133056343752823),(853,136355683942519),(854,131957099815024),(859,16242131067),(864,599233709661082649560940806182),(867,134706416533715),(868,119859250643054),(871,1035951073422860384),(873,98967926202513),(875,4353895519991332724758),(876,1094495120471548102),(877,132502896615583),(878,95667176218673),(879,914292853273387078),(880,131956832059503),(881,14832836817),(882,113813011112078),(883,114905475407904),(884,1058459725644292241),(886,1094503917638443206),(887,129758144315535),(888,119311441690777),(889,436897547735531551),(890,64878568759355),(891,391858252256043039),(892,1058466873409683663),(894,1040449725315334286),(895,977397681265098894),(896,116562259992721),(897,3948013104425213583391),(898,116562125742280),(899,1035945575932575886),(901,1058442131310518414),(902,4464643554371925893176),(903,644071377401937999),(904,1013431426757615773),(905,517946946456272922),(906,1008854150655770649),(907,128104850071694),(908,128657491705979),(909,136354878636151),(910,131957100691567),(911,136353804632183),(912,136354878374007),(913,120960977592518),(914,8188248174),(915,797195961876471822),(916,1089991520709730447),(917,1013423728900579470),(918,1013397337400287374),(919,549502933461852213),(920,118211527385238),(921,8523373161384681005215),(922,132505044115611),(923,702620369701691418),(924,102266998014131),(925,1044962122311065775),(926,1013428124397068441),(927,968361891486449817),(928,932341340871843994),(929,123709622509772),(930,436899746758787103),(931,14631256187),(932,517964540790104138),(933,1013431426891784399),(934,1040449725382910154),(935,932356186829086879),(936,1085491219147604166),(937,517962341498273814),(938,1035928531555958934),(939,1013431426891833551),(940,1117005969500332110),(941,65892213102620431249391647),(942,14362787959),(943,11745468561),(944,1040432131183337622),(945,9150593984536427307062),(946,1117015867252465760),(947,113810192195741),(948,113812004143263),(949,932341891634380959),(950,66528171753532),(951,1117010367815278650),(952,1116992773750186014),(953,1080977170870689822),(954,13825351791),(955,16107815023),(956,842269349196808334),(957,120960977592474),(958,96218006151322),(959,7600770189235021234214),(960,39881302521181481559271841915175305356),(961,136355885252797),(962,12617998514),(963,102816283836559),(964,10671480910),(965,72543814259587258091184289),(966,96217939001494),(967,508960090381090833),(968,1040455772025577647),(969,4462667441652123926058495919726737),(970,932341340804694166),(971,16644980855),(972,16643973175),(973,16644489335),(974,1117015865104982112),(975,102262501130302),(976,16242098295),(977,1094504467595583658),(978,8597218666330316988586),(979,1085494517078286505),(980,14832607381),(981,13960339654),(982,1013410532143874201),(983,1080992564033478686),(984,1044962120432017583),(985,1040432130981970062),(986,1040443126635159694),(987,7896143326083057901743),(988,4353949565386219896854),(989,65893320060420780015976506),(990,15100354663),(991,981846847683944480),(992,13825335343),(993,13825851503),(994,436899197472735257),(995,6494033124652630605969),(996,116560246309013),(997,113812004274351),(998,4058499894839288782862),(999,15705260155),(1000,1117019162029252638),(1001,941305654608658463),(1002,1053965465556877359),(1003,123159933321309),(1004,8966135553199758041269),(1005,129206173802669),(1006,131957301846188),(1007,1080987070167130256),(1008,5973401625),(1009,299617156619161784526542594073),(1010,8523382168583667310797),(1011,517946946456313882),(1012,792727553399988360),(1013,986375740105891990),(1014,968361341596418201),(1015,136351858475181),(1016,995399433578709153),(1017,4501523521274699767834),(1018,73450766910246507081433230),(1019,549502933797789788),(1020,14765744338),(1021,72544183234939548357591066),(1022,64878568890430),(1023,616567893005278442977163165847),(1024,512550097484612252087598972950),(1025,102816753819802),(1027,33249407921889691792883726),(1028,87971601793169),(1029,1116979576859156510),(1030,1094477526070509718),(1031,55616786528941771532173456),(1032,544998782937817117),(1033,62129588371516),(1034,1843312),(1036,8265127745504016564378),(1037,136351656657006),(1038,132505379938511),(1039,128655075270710),(1040,126458200178759),(1041,15772434587),(1042,1058466322848465038),(1043,15772434575),(1044,71032730740470035249758256),(1045,508932599234945041),(1046,111612242813070),(1047,463901001410535438),(1048,4353683833214512390169),(1049,4464643520833666670617),(1050,103915594293390),(1051,96218677321870),(1052,121510196502728),(1053,96218408771726),(1054,1058472368484507790),(1055,1058466323049865370),(1056,1103448437078949944),(1057,120960977551519),(1058,549504033309417531),(1059,136351656902713),(1060,5571448169104866164774),(1061,8966131047950527881366),(1062,10469482555),(1063,1094495120404332698),(1064,62129588273200),(1065,1094477526070542490),(1066,972895730905194646),(1067,1013428127551529110),(1068,5608458770086198108192),(1069,96217939026073),(1070,1121523314097250473),(1071,1013431422864801934),(1072,1040449725315760270),(1073,8375371315147048902738),(1074,13960339611),(1075,968390482010407111),(1076,64878770217022),(1077,1013431426891849943),(1078,968388282987135177),(1079,4280162589091381600311),(1080,66800678634040638034854036),(1081,8523229028602338467990),(1082,134698362437692),(1083,936862535503962271),(1084,10671480878),(1085,123705729695889),(1087,74959009157764261116952598),(1088,8523224525002308313241),(1089,120410617782426),(1090,102261762416683),(1091,70427603770432002836521102),(1092,119311374598343),(1093,123709890977992),(1094,14698111006),(1095,599234011043888282374350626975),(1096,113812742299790),(1097,1094495120471548054),(1098,133605831188693),(1099,1094498968963555482),(1100,1058466322915647686),(1101,1085494517682487497),(1102,132505849684113),(1103,8080516178031825715357),(1104,1094498968359362743),(1105,1058469621383405766),(1106,8929061901823307538601),(1107,127007620407462),(1108,4501275802401184669725),(1109,130307833176253),(1110,73752592532275843088703636),(1111,62871485144761566481203340),(1112,114905475383328),(1113,132506855604330),(1114,120409074057391),(1115,1040449725517127830),(1116,481938492550144026),(1117,549504031027224607),(1118,8523382166934332252302),(1120,788217356233130129),(1121,1099011914909311159),(1122,990912325283471517),(1125,549504033309417534),(1126,133605831123122),(1127,1067469673812541582),(1128,119303521828896),(1129,7453250304037310570638),(1130,1094503914618151066),(1131,1085494518957400233),(1132,73148535495876896238436553),(1133,120410416078998),(1135,549504033309384766),(1136,4239479217460481894408915371786376),(1137,123157785567328),(1138,123159932764192),(1139,113810125045910),(1140,113813011087519),(1141,1090003059340124272),(1142,111613048217770),(1143,8301998703555919470743),(1144,990912325283471514),(1145,50031738896413),(1146,120410550632591),(1147,8486475169637500305608),(1148,549504033309188158),(1149,119303521927200),(1150,8486331036855090659496),(1151,129205167079583),(1152,414381199000559647),(1153,136355684073591),(1154,8929260079450915717270),(1155,7674777867757506666632),(1156,100617193595030),(1157,1117019159613259835),(1159,1121523315976364201),(1160,1121529913046130869),(1161,1080993118353580234),(1162,8560329705974331457736),(1163,129207784571087),(1164,584374197137547163711541747852),(1166,531485235679551550),(1167,3948013091778883608607),(1168,1080992019110232231),(1170,1117026313418997970),(1172,120410617757883),(1173,72544293924472767756083348),(1176,15839617250),(1177,1117024664621220021),(1178,1040450275608510671),(1179,118209782218911),(1180,1117019165250486383),(1181,7489873533320496013343),(1182,4353697344013394558998),(1183,391843957598208031),(1184,66497783078335928956305556),(1185,119311038160928),(1186,436897547735916576),(1188,53332421574688),(1189,126458200187035),(1190,549504032906395695),(1192,66498742218954119836795020),(1193,133603280773303),(1194,113812742430862),(1195,6899893027718841974926),(1196,8375371313497647243346),(1197,481935743771099215),(1198,1121514516997619865),(1199,549505682375163959),(1200,1080990366620901488),(1201,833266547921584281),(1202,1080993118353596618),(1203,8966198612941531087050),(1204,1080977168454828079),(1205,391843957598109727),(1206,126457663250569),(1207,120407261962385),(1208,120960977592479),(1209,481935193277063238),(1210,120960977576123),(1211,481935193277063182),(1212,972895731106177177),(1213,5313171256616931680287),(1214,8929206035155875692742),(1215,1085494518957662409),(1216,53332488618016),(1217,8375371313497647243314),(1218,1121523315976626377),(1219,8966203116541158547657),(1220,1099011914909573335),(1221,9150679564477508780242),(1222,1094504467595583690),(1223,972895730301067417),(1225,1085496717980950733),(1226,120960977551517),(1227,129207382007965),(1228,8855495597511828373670),(1229,1094503916765896861),(1230,508960090381475872),(1231,129207382007995),(1232,129207784521915),(1233,127008761258150),(1234,508960090113040416),(1235,8929282580404407361690),(1236,1089973926376063130),(1237,1785979),(1238,129205234262173),(1239,8966113033551817031834),(1240,1094477526137757862),(1241,35667111960142563678347289),(1242,121510733349021),(1243,8560329705972183711912),(1244,1089973376687325334),(1246,1121523315238314134),(1247,1085496717980852429),(1248,136903762043084),(1249,569518311243594757058469683232),(1250,136903761952921),(1252,67707963312575267686416417),(1253,65288746528717261354746001),(1254,130306826453197),(1255,986403230916870298),(1256,8486488680436449329271),(1257,1121529911972421813),(1258,1035930181091385402),(1259,73450729886136926427529384),(1260,69519064046692840702722062),(1261,1044962122311327951),(1262,508960089508675613),(1263,1058466323519676623),(1264,113813011087505),(1265,1040449725382910150),(1266,127008023118031),(1267,87971601817742),(1268,8966135536155247419546),(1269,986399382491603098),(1270,1022376496222134319),(1271,1058472920455176334),(1272,120960977600719),(1273,130304812941468),(1274,8302021239699354034383),(1275,981838050449686559),(1276,113808983597131),(1277,121510599155912),(1278,1094503916765667511),(1279,129206576603278),(1280,129206576603281),(1281,1121529913046376658),(1282,1121529913046393045),(1283,1058460275534569670),(1284,1085485721589465289),(1285,4169428061659701960721),(1286,111611168940177),(1287,113812742340767),(1288,8486484158688101122079),(1289,83571004678233),(1290,132505581248713),(1292,990912328102273181),(1293,133055538471123),(1294,9150666051479267909830),(1295,113813011087515),(1296,9150593954297777414240),(1298,941305654340223007),(1299,120410416423054),(1300,549502383840256055),(1301,1085484072322023622),(1302,972895731106570441),(1303,549504032906371119),(1304,1085494515534741673),(1305,1094503917571063974),(1306,824246703410585742),(1307,1008893738108059706),(1308,932333094467453073),(1309,9150688574425945243852),(1311,614085967227473207596107087904),(1312,1089991520709894331),(1313,1974392),(1315,1117006520397512823),(1316,103366643802266),(1317,10671595665),(1319,16242098299),(1320,1058448728716075162),(1321,544988887332945945),(1322,1094503917571096746),(1324,436896997979717657),(1325,8855446081008154804368),(1326,102266796204086),(1327,132503433502889),(1328,851283145454321821),(1329,103916399558813),(1330,123709890822301),(1331,102816485294234),(1334,129206576603334),(1335,132502896590993),(1338,1089991520709853338),(1339,113813011087535),(1340,119861331804371),(1341,1035927981598785678),(1342,124807925784691),(1343,129207314825403),(1344,1085463728604979342),(1345,3911088090530580095048),(1346,8855495622802609111210),(1347,544988887400505376),(1348,8560329690579020923048),(1349,1121529913046163637),(1350,1040428282691272873),(1351,74962034874220488720056367),(1352,544998784414605372),(1353,1040448076048335047),(1354,508965588275159088),(1355,542264285204920222572702072854),(1356,986407629500309702),(1357,1085481323207401670),(1358,8744815161109802246344),(1359,71031845152639309115424816),(1360,121509928083611),(1364,103915862761628),(1365,129207784562863),(1366,986402131404865678),(1367,120410416210079),(1368,1008923428546551952),(1369,1094498968359354550),(1370,1035927981598662798),(1371,4353823459647710224415),(1373,1035946125889749142),(1374,1094498968963571890),(1375,1094498968963571893),(1376,8966135553749580988598),(1377,1089973926376104090),(1378,6899906535768945041562),(1380,1040432681274695830),(1382,109412682432649),(1383,1121493625538412688),(1384,1040455772025569454),(1385,129207784661199),(1386,131957301944492),(1387,1040455773166624934),(1388,73450766923757856256327884),(1389,8523413693780991590574),(1390,8929260061856581927062),(1391,1085496716839960746),(1392,1085496716839960731),(1393,72543814313632103021019278),(1394,1044962121573064870),(1395,4464621025927757422624),(1396,616567892894588971334980010152),(1397,1067464173972308110),(1398,8855495625550381531290),(1399,1049458018310078580),(1400,1040450275608436886),(1401,120410416038030),(1404,8486511180284925698087),(1405,842273747780321437),(1406,120410416414877),(1407,126458401571015),(1408,129206643695786),(1409,129207784546474),(1410,711647911263723535),(1411,136354878718135),(1413,508963937799495697),(1414,129205234262175),(1415,119853277708320),(1417,123155906691105),(1418,1085496717980573866),(1419,981902378725728346),(1420,1121530461661241528),(1421,113260301246479),(1422,986391134678106271),(1423,96768768688283),(1424,119853277642784),(1425,846779546095444138),(1426,8486322025807343861928),(1428,648580475929616432),(1429,1058448728514699406),(1430,1117016964818419826),(1431,1094503917638443174),(1432,123709756268689),(1433,1974368),(1434,32438948716573),(1435,12483739711),(1436,436899746691678225),(1437,8265123232005697019962),(1438,119857237205085),(1439,15705161839),(1441,1094503916833038551),(1443,7674759862155291533454),(1445,1094478076094898346),(1446,977343248056573984),(1448,121510666248348),(1449,517521504273021740921219981358),(1450,8855491117546331652156),(1452,7969961829223346978968),(1453,36574359983911165934452774),(1456,123709286916241),(1457,1080990365077692527),(1458,132503232192687),(1459,102816284008621),(1460,1085496717980590253),(1461,508963937866612783),(1463,1008926173902381086),(1464,4464630040274106179646),(1465,132505379938449),(1466,990912328639144093),(1467,1089990964510834750),(1468,8006819269330750095513),(1469,1085496716705767622),(1471,8523233530552564129959),(1472,1121523315976298665),(1473,1089938187415642174),(1474,614090803558139179633424580776),(1475,9150679559526484951190),(1476,132501755133982),(1477,6863017556719449718934),(1478,8892398125847945208020),(1479,1040455772025569327),(1480,1058466322915647630),(1481,1013423729169260689),(1483,1117015863091470423),(1484,103366643761295),(1485,436899197137412125),(1487,65288783476248604570755208),(1488,53332421509152),(1489,15772434607),(1490,436899747497443360),(1491,73450914556265487358607560),(1492,1058466322848104590),(1494,1080993116742566029),(1495,129204428857489),(1497,981902374229180438),(1498,67078128984111),(1499,1523835),(1500,8965941876972687024296),(1501,11812593819),(1502,131955220553809),(1503,1080992568865407094),(1504,85768416796697),(1505,9150666051479267508390),(1506,13960339627),(1507,96218006151325),(1508,133606435250331),(1509,129208053096635),(1510,824246703410593945),(1511,121504155983932),(1512,65289816399338940839149704),(1513,75264229494199290384801945),(1514,1053967119656853683),(1516,1080992565912526906),(1517,1058472370632253582),(1519,8634098664021563957402),(1520,129207784317098),(1521,8855148803289835233310),(1522,1040432681274720431),(1525,67078129066031),(1529,133605361377451),(1530,549472143847800858),(1531,128658296397871),(1532,4058499894839288782865),(1533,486447588594638895),(1534,1117021362663121002),(1537,927803652155596832),(1538,1094495120403939478),(1539,1094495120404390089),(1541,128657893843040),(1542,123159933050976),(1543,1094498966815842487),(1544,67078129041470),(1547,131951059410991),(1548,128656685785135),(1553,968374535937319057),(1555,87971601760401),(1556,129207784661167),(1557,788217906391654545),(1558,1080993118353318063),(1559,114363102445713),(1561,127005875372207),(1564,1058472919918108847),(1566,70728875764892618084179994),(1567,113811266068650),(1569,1080993118353457324),(1572,123155906789409),(1573,1094498968896454834),(1574,549471593487900698),(1576,517946396431867933),(1577,33248374904214966652682271),(1578,8966176092743230144678),(1580,995357646566055968),(1581,103916131229862),(1582,8929061902373466005673),(1586,1117012562409168989),(1587,9150593986731289804832),(1588,103366643802269),(1590,96768164479022),(1591,16242262139),(1594,1008919573678522415),(1595,1080983764786307162),(1596,131957100494959),(1597,126457662529583),(1601,126456051982423),(1604,842269349196734606),(1606,1053925883138138136),(1607,4243161012903638130719),(1609,614088989689479108116546773024),(1610,131955220668463),(1611,129758144454826),(1612,113259361722383),(1618,8855419025868774957083),(1620,1080992568060379195),(1622,544988887333396512),(1623,134702188298408),(1624,1094506666081501295),(1625,584374197137547170308611612812),(1626,66498779112442267255906444),(1627,66196547657538609962229900),(1628,1117025762320244814),(1629,1094492919233421465),(1630,7674566196924947480712),(1632,75263491412736369298186390),(1633,1053962166686457949),(1637,981847946591658006),(1638,968387731620356250),(1639,86871888371745),(1641,12483256435),(1642,98967926169768),(1644,126456051982451),(1645,36573806509518714615291935),(1647,36876185371726380062203933),(1648,1117012566570098778),(1649,74962256293718160368320680),(1650,15704998011),(1652,128653464657950),(1654,15436726383),(1655,1116971880411488272),(1656,126458467934310),(1657,1058472370632253615),(1658,1053965471932342368),(1660,1008927827197329617),(1661,1094503917571096749),(1664,1117024663345487984),(1668,73451099037210425460940954),(1669,508965588274905105),(1670,508965588274896913),(1671,8855495615104014434446),(1672,508960090314367008),(1673,1117019163908300858),(1675,1117024656970113136),(1676,1080990362393010288),(1677,1116971880411979792),(1679,9150422816962517073970),(1680,129206509420689),(1682,1040450275608486038),(1686,1040455771018895529),(1689,123705729720470),(1690,129206576603295),(1691,1040449725315408022),(1692,1094495120403980438),(1693,2914864813214439653390),(1694,15436013623),(1695,508965587066937361),(1696,4169459582458443063313),(1698,74962330049164858022953020),(1699,8633913958155342544954),(1701,4464630033127280664598),(1702,15436529783),(1708,4501550554418946785330),(1709,1094495670428688586),(1711,67078129041467),(1715,1094495120404119727),(1716,4169428084752130891790),(1718,79171347030041),(1721,1053962173397459034),(1722,968361341596409889),(1723,131957167612079),(1724,102814739865633),(1725,53332488683552),(1727,1058472370632253585),(1729,7674638256169058181262),(1730,16644964449),(1731,6752314571529672384654),(1732,16644882551),(1733,87421510402193),(1734,123155504037921),(1735,123160135155913),(1736,118208171581593),(1739,56825306493165181198278796),(1742,62871558931738411075223692),(1743,136351925100664),(1744,136354072584312),(1746,824246153520562329),(1747,15705358447),(1748,100615985537177),(1752,119861330845728),(1758,837769594437288046)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568065 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x258a0f4c03d0d01 0x2114346421982ee 0x1a2c04b8219091a 0x339433681d50352) (w 0x1ecc0ad82650336 0x114c32481230072 0x1234465868c8433 0x994229868b0062)) (q (w 0x170c2bf42498c92 0x234124817703ee 0x7540d480310432 0x1ecc0ad819b19ca) (w 0x114c32481230072 0x2ee210cc6830a6a 0x1ecc13287611212 0x926324815b03aa))) (q (q (w 0x165c3ff84f71111 0x1a345f2850f0a26 0x297c0bd817710ba 0x8643488acf1a5a) (w 0x994341819b0492 0xe40ea87b30352 0x866324815b0246 0x1ec431982a903d1)) (q (w 0x754484817b0126 0x18ca0f4c15b0072 0x170c0498681007a 0x80465d86910ec2) (w 0x7a40a481f7159e 0x1ecc0ea81a90432 0x56c2f381230072 0x1a02091c2650c92)))) (q (q (q (w 0x2fcc430868507b2 0x11c3d981850046 0x120422d84530d16 0x8045f2824b02b6) (w 0x78c0f3814904ca 0x6a6091864903d6 0x1a440d4823d0d05 0x8045f282330496)) (q (w 0x79c346814909aa 0x192401881eb03c6 0x48c13284530d16 0x1c92091c6491866) (w 0xc944bb41a98a6a 0x316062861c83d3 0x6ec3e1803109e5 0x135a10ccc6f0246))) (q (q (w 0x92e27484db0246 0xf661c4837f0a31 0x3042229c4bb0aed 0x24c23644f38a7a) (w 0x13de519868e88db 0x1c0414e82a30099 0x104c4e08ad8809b 0x2af43474545882a)) (q (w 0x17bc01d84968aef 0xd0418f449795f2 0x146e28d868e8aff 0x1df22e1c14b1279) (w 0x2cac4ab45d581ae 0x1a320cec19d14ce 0x2d1a33ec68b1522 0x13c5c983430442))))) (q (q (q (q (w 0x1a0a110c10f0226 0x31241ab86eb84b6 0x1c262cb879a8df7 0x1a0237dcc490df6) (w 0x136c26c86490442 0x1a346088c490222 0x15a401885990443 0x2f23b0c6fb1892)) (q (w 0x5fe165849b02fe 0x88637d80310441 0x541748d0904e5 0x222c00380690026) (w 0x1a14001899f0896 0x8842b285670d16 0x44c08787610cda 0x31242cc8c490222))) (q (q (w 0xb2e52886488443 0x1a62307c5650c1d 0x159436246fb8aca 0x32d2150c6fb0542) (w 0x1ec600b8b610042 0x19b23b0c7610cd9 0x18b434648059952 0x262c295842e8c5b)) (q (w 0x14ae02388d2885f 0xfd617289b507e9 0xb944f889f507e5 0x1e8c34747578eae) (w 0xdae1b5868e8f47 0x1a3a105c5030415 0x80c34742018402 0x14a6294868e8407)))) (q (q (q (w 0x1a3a28bc5170d1d 0x146434745158a2a 0x1186230868e8a33 0x119a296c5030a59) (w 0x143c34744678a06 0x144e289868e8a1f 0x822286c50d0d1d 0x140c1b842098a06)) (q (w 0xd9e1b3868e86e3 0xdba1b4c3690d1d 0x140c1b9436f8a06 0x816102868e86e7) (w 0x1e82293c5270d1d 0x140c3cb47a18a06 0x16fe28185be8f2f 0x119240bc84f0d1d))) (q (q (w 0x228434744658a06 0x213e44b868e908b 0x1a3a43ec9250d1d 0x2034347489791aa) (w 0x22864c5868e901b 0x1a3a45fc50312f9 0x1bb434748c7930e 0x225644a868e8ddb)) (q (w 0x1a3a464c8cd0d1d 0x263434748cd940a 0x1b6636c868e91a7 0x1a3a46ac9d70d1d) (w 0x140c2e245258a4a 0x2376560868e8b8b 0x1a3a486c50315b9 0x140c4dc491b957e)))))) (q (q (q (q (q (w 0x24964b3868e9247 0x2b0a493ca8b0d1d 0x86c347492d8a06 0x14be297868e8437) (w 0x1a3a497cba70d1d 0x140c475493d9312 0x230e461868e91d7 0x1a3a4a3cb4b0d1d)) (q (w 0x1344347494f9362 0x255e4e9868e89a3 0x1a3a4b1cab30d1d 0x27a4347496797e6) (w 0x224e449868e92fb 0x1a3a163c2c70d1d 0x30143474987980e 0x262e607868e9313))) (q (q (w 0x1a3a488c9110d1d 0x2954347498d9896 0x26c65c3868e9323 0x1a3a4dcccbb0d1d) (w 0x140c35549bb9962 0x1a9628186a48d57 0x240a4e3ccfb0d1d 0x140c14249038a06)) (q (w 0x1a76281869c850b 0x35124e9c5031971 0x140c52749d78a06 0x27d669c868e93d3) (w 0x1ca2502c50318b9 0x212c34747298a06 0x241628189049097 0x1a3a0fec50303f9)))) (q (q (q (w 0x140c18c4a179ace 0x288e2818a408633 0x1a3a158c5030561 0x356c34740098012) (w 0x254e4a9868e9467 0x1a3a2f4c5e90d1d 0x214c3474a3d95b2 0x229628188a490a7)) (q (w 0x1a3a10ac5030429 0x16743474a41965e 0x269e28189a68b3b 0x1a3a522c5031705) (w 0xbfc34741ab8356 0x164e2c9868e85ff 0x26a223ac4750d1d 0x140c50d49a98a06))) (q (q (w 0x1b0628186c09437 0x1ada2bcc5790d1d 0x140c63746b78a06 0x99e133868e949b) (w 0x1b1a016c5030059 0x280c34746c78a06 0x293e2818a749407 0x1a3a528cb430d1d)) (q (w 0x140c46c49af935e 0x19a6281866891b3 0x1a3a310c5030c41 0x1f64347499b9336) (w 0xf8e1f1868e8fb3 0x1a3a52acbc90d1d 0x16f434740038006 0x1ffe3ff868e8b7b))))) (q (q (q (q (w 0x1a3a3fac7f50d1d 0xadc34749fd93fa 0x17fe2ff868e856f 0x2dda0d1c1a30d1d) (w 0x16ec3474a578a06 0x5460a8868e8b77 0xd32447c503111d 0x140c132434d8a06)) (q (w 0x1236246868e84cb 0x862534cc550d1d 0xf6434742198a06 0x140e2a2868e87b3) (w 0x1a3a110c2210d1d 0x10bc34745458c0e 0x19b448f868a885f 0x1c92303c6850c66))) (q (q (w 0x120c336468f89be 0x120e0a381450af6 0x15ec33685691b79 0xd045a98686923f) (w 0x2cfc14682a9141e 0x1a2c0dd8483123e 0x2cfc2ca881a851b 0x107c3434483955e)) (q (w 0x120c34681f7152a 0xa3406b8aaf0d02 0x71c2b48145028e 0x764345857b0cda) (w 0x1e9c36d8148851b 0x2cfc26a82a90d1a 0x19b40e3828d123e 0x6c2146c68b0af6)))) (q (q (q (w 0x1654342868d097a 0x89c0fd8847102e 0x52c43086810452 0x74c0ea81850046) (w 0x1fc047828d1776 0x15ec33681c7166e 0x1a020d8c0510d16 0x15a40d88d370d1e)) (q (w 0x1a2c2bd866d038e 0x1a14479861c8363 0x7ec3c680d70192 0x7ec424857b0cda) (w 0x52c2bd866d038e 0x11845d1428d8b1a 0x15ec59b81b1051a 0xa36028883c8363))) (q (q (w 0x1e32241cced1821 0x8c3b546db8192 0x1ae23d3c05710c2 0x192241ec6af076a) (w 0x19c430e484989c2 0x247e34586810ce3 0x18ae3618b9b0c55 0x199a535cc770d65)) (q (w 0x3042538c66509aa 0x193c6084a738a72 0x102e205828294eb 0x1162545c0af00d1) (w 0x6bc1404a9596c2 0x96610b82589547 0x2862552cc2d136d 0x11846164a1985ba))))))) (q (q (q (q (q (q (w 0x221c0e48500954f 0x7260278345063e 0x2c92443c191187d 0x1a120c7c143031e) (w 0x2f0434340c5818a 0x13b43244ab38c06 0x1a2454f82189573 0x8ac42986830bfa)) (q (w 0xcbc06a84e70606 0x26a44c882328433 0x1a1254fc01b003a 0x26442dd868b0b8e) (w 0x2a7c55c853d0eba 0x305c10c865901aa 0x6c02285e709d2 0x1e240288649003a))) (q (q (w 0x20bc34445bb8072 0x305c10c86590b76 0x11400e801b0bce 0x13a402887890c92) (w 0x2b6c66c42198072 0x171e38b81488b77 0x1a7a38bc4d90cf5 0x2a7e3498695195a)) (q (w 0x2ae633788f90cf5 0x17ba55ec51f10dd 0x319436145dd8bba 0x2afe33e86908bdf) (w 0x2dd24bcc3cd12f1 0xf4c10a4ac18822 0x2c4a561c09104a2 0x288c1b94ac78092)))) (q (q (q (w 0x1f7a565c3030356 0x20b453b4acf8b2a 0x2b663808c2e905b 0x1c1650a87051455) (w 0xc7602487010639 0x162417989f70d0d 0x27de18d8091064a 0x27da291c52315c9)) (q (w 0x99e319809104ce 0x1a244f288a7139d 0x1f34608814b0a72 0x1a324e7c1b50062) (w 0x22fc4e789f789b6 0x192460b82670032 0x27841d08a2b00aa 0x1a1a133c0390c66))) (q (q (w 0x3bc3eb89cf9302 0x2b761928a15827a 0xc6c56e87510d19 0x2b76324809109b6) (w 0x1d4434685230d11 0x14e432487cd0296 0x640088add1822 0xd941c1837f14ee)) (q (w 0x18cc0da803113c2 0x148e13383670072 0x1a1434384270c39 0xc942918a14884f) (w 0xdfc00c80110122 0x278413383650706 0x3bc08945238636 0x3bc2134a15821e))))) (q (q (q (q (w 0x1d4418d813d064a 0x192450a8523182e 0x24453b80190022 0xe0c1b2863313c2) (w 0x99e191826706fe 0x109e0d581b91205 0x2b3a291c2e717ed 0x6ac45f87970b2e)) (q (w 0x15d44248c110cda 0xc0c01886850d16 0x6ec16781b506c2 0x18cc19082e705ca) (w 0x1fd22bac2670742 0x1622016c02d114e 0x16a407a813d0706 0xfb41f380c307fa))) (q (q (w 0x1a141f6c1b506c2 0x5222d4c27504d6 0x344c41a87519222 0x1c941f686770a72) (w 0xfb61b081b50892 0x3ec57d859913ad 0x20d42b0814903ee 0xfb40d5826b0d8e)) (q (w 0x126400b85a90d0a 0x8bc23183210b06 0x1ecc0e981d70462 0xb9417380230042) (w 0x2442ba86490742 0xc0c3198267059e 0xfb62fa86ba84d7 0xd042ca849981f6)))) (q (q (q (w 0x8c3d9826b0e3a 0xc842ba864905ce 0x9ae133801d04ce 0x15d634284490cd9) (w 0x19b42248a730d61 0xd9c326822d04e6 0x75c3808345005a 0x6d41b080310642)) (q (w 0x8bc16783a10c66 0x84172826b0092 0x8b6133802304ce 0x109c35884490ced) (w 0xb43268c110a72 0xd84181803103ae 0x8be1b383a1036a 0x1afc35d84890d81))) (q (q (w 0x24842b080fb0d86 0x19ea213c14b0e3a 0x9cc05c86b50892 0x1ecc4ed864f090e) (w 0xd841178231084e 0xe0419283a1036a 0xd1419f836708ce 0x18cc19083430e02)) (q (w 0x9ac024822d059e 0x8401182e705ca 0x1614324422d84ce 0x99e0da8bb4845f) (w 0xc8a135c4110e45 0xb94255826b158e 0x9c44880ee867f 0x8840878ac71626)))))) (q (q (q (q (q (w 0x640088a14884f 0x5c01080ee8b0b 0xd0c2c283228b53 0x8842d4842708b2) (w 0xdb41b98383021e 0xcfe19f8a790a12 0x19d2213c2311319 0x15d22c2c6af0892)) (q (w 0x18cc0da8361059e 0x1a122bac22d1596 0x2124608853f0bf6 0x1a2c2fac6490076) (w 0x88c2f3803114ee 0x27843368683036a 0x1a2429f85708cef 0x19dc191801b1322))) (q (q (w 0x29dc3248683036a 0xdcc56585750062 0x1a2a2b8c633045a 0x16244e745759092) (w 0xfe41fe87ab064a 0xcfc1b482e5143e 0x1c8a33bc571045a 0x15c433b836f06fe)) (q (w 0x14d4348422d845a 0x61c336436f8d06 0x222c4da81878bce 0xdbc3448595054a) (w 0x15460886490a7e 0x1a0c0da80310092 0xfc61f882e5155a 0xd841f88587073d)))) (q (q (q (w 0xe1a1f8c683053e 0x26444f88325103a 0xe7c29f8689117a 0xe8c00c801f0c92) (w 0xd841b483f107f2 0xe1e34182e5053e 0x1a0c1c3853b073d 0xa7c1b0807f1596)) (q (w 0x194a1c3c22d074a 0xc0c0d543f18266 0x194e32a876e8ae3 0x1a1c35a81f30cf5) (w 0x9442b084870172 0xd1407882750ca6 0x21944c88133064a 0xe8c010801f01ba))) (q (q (w 0x15c40da8031017e 0x1a1205cc5350b0e 0xfc406187d707d2 0x2e62b881b50172) (w 0x3761a1813708b1 0x7e430340b98172 0x11dc324898d026f 0x16542b089250746)) (q (w 0x1a442d483f104a2 0x14d405c810f0956 0x1a0c1c0838306c2 0xa6415785710536) (w 0x29e4284837306da 0x1a0c1b0829f073e 0x1a44125823c8173 0x16642cb86830d1a))))) (q (q (q (q (w 0x30420f9c1b50062 0x1edc32484db06de 0xe6a11ec1b50062 0x1f7c11e820d1a02) (w 0x836341829906c2 0x11242fa83b305dd 0x1a842f587651202 0xc41cc839f0b4e)) (q (w 0x594246423d8d06 0x1ecc0ad81d514be 0xc0c106823d00aa 0xa7c0da822306c2) (w 0x4dc324416586ea 0x11dc3db898d122e 0x5941288561159e 0xabc05c81f30ae2))) (q (q (w 0xdb41b982990702 0x18cc03f838714f2 0x2e611683a5012e 0x19b209bc55b0d0d) (w 0x53c6a04165909a 0x1b3433285f30d8a 0x83605c809a83e7 0x8341b383a515b1)) (q (w 0x1f34277816c845b 0x190211ec03902db 0x8f4317863d0b22 0x12ec60b80390062) (w 0x12d44dd8649064a 0x1c1402a801b0636 0x8f61b382e7104e 0xbb6176846115a1)))) (q (q (q (w 0x8f2177ca3b0a2d 0x8341d282ed045a 0xb9c191422d8172 0x8b610683a5045a) (w 0x1a1a11ec7450b09 0xbb63d583251742 0xdd64c089010ce9 0x1ae21c3c2d50c91)) (q (w 0x1ac42ca8ad110c6 0x14f43248c1109ca 0xc4176865f05aa 0x29b2176c6b706c2) (w 0x2c4c45f82ed0fbe 0xe841d2822d0172 0x8341d28d21041a 0x5740a187dc845b))) (q (q (w 0x23d423284b5114e 0xb8c56982d50036 0xb8c5158899104a 0x2e4116836b06ca) (w 0x3042116c20d074a 0x28ac53b864f0b76 0xd941d280b90062 0x8341b58467149a)) (q (w 0x195a176c2e5045a 0x20b21b2c65f0892 0x119c56d85d100aa 0x1544aa8a7a8ab7) (w 0x29aa2adc55b02c6 0x14f459d8c110892 0x58a11ec365047a 0x8f20b1c92d15b6)))))))) (q (q (q (q (q (q (q (w 0x841f881631892 0x1f7c0248323059e 0x2543d583250ab6 0x1f3c05c83610062) (w 0xe0c11684670c66 0xe841d288bf06fe 0x31220b1c2ed041a 0x75a11ec10f0b52)) (q (w 0xc4117805512aa 0x336417683a50f9e 0x119c106816315ae 0x5220b1c0b9045a) (w 0x1de4016816f09fe 0x278c117c0550f96 0xd96067871d0c9e 0x8be4f180cf045d))) (q (q (w 0x5c42f1856119dd 0x52c23c815d17f2 0x11e43c3802c88f3 0x2b6c289850d182e) (w 0x1c944f1822f0c92 0xfc41b3870506ca 0x18cc0b18095019e 0xe94176822d0f9e)) (q (w 0x11e605c820d0742 0x12f457c833302d9 0x19240ef803b17f2 0x17c411c89610d2e) (w 0xfc41b2872508f2 0xbb43e783a1019e 0xd9c3828633045a 0x2e404a820d074a)))) (q (q (q (w 0x1e3c57c416d82c6 0xec0ef87cd0fae 0x192460885f112c2 0x11e638e80310472) (w 0x276c2adc51304e5 0xc8c3fa80230586 0x156c56d457193c6 0x156e2b880550036)) (q (w 0x11e42ad80191121 0x1f3c1d0816d15b2 0x1c14319822d05da 0x8341d2816306ce) (w 0x8743c2416d8172 0x11e61b387c900fa 0x144c139801b12a9 0x1c14067822f15b6))) (q (q (w 0xc41b28a1106ce 0x241a117c3670e0a 0x28423c822f0e02 0xe941d0816d013e) (w 0xd9c31982ed045a 0x2e404a820d02c6 0x4cc6ce8838813f 0x1c04024831d004e)) (q (w 0xc44f28a108267 0x4cc1b2836719f2 0xc6a099c3670e0a 0x4cc20e82db05ee) (w 0x8b417683a1013e 0xe940b183670c66 0x27e05c8095041a 0x4ce4ea8901087d))))) (q (q (q (q (w 0xc941ba89810d5d 0x4ce1b0813313c6 0x4020b6c2ed0d09 0xb3c53b86490802) (w 0x100433a41018892 0x404167831c845f 0xd840b6822f0892 0x4cc1b387050f9e)) (q (w 0xbb43198163013e 0x2e410683a5045a 0x29ac2248bd88203 0xc453b82cf1822) (w 0x1f3c1b3870506c2 0xc404f810114ea 0x18cc11682ed0f9e 0xe940b183670e0a))) (q (q (w 0x367414e409f841a 0x12418e82db002e 0x43c58981018e02 0xe9405c8095013e) (w 0x27e106816306ce 0xac41a0803114e9 0xb9c37783228267 0xc540a18a8882c7)) (q (w 0xac409981630fba 0xd9c1c1817f0d6e 0x1eac19d858908ae 0xe843ab85970b32) (w 0x25404f820d074a 0xa1453d41338172 0xd041b384670b2e 0x29dc19080230b12)))) (q (q (q (w 0x27c09982d500aa 0x27e05c820d074a 0x27a05cc97106e5 0xe7a099c457141e) (w 0x4cc32c829f0a86 0xd9c341836100fe 0x23c05c41338b12 0xe9450740b9813e)) (q (w 0x115c05c81638132 0x16241bf809f0266 0x4241d288ee8173 0x27c02988650642) (w 0x6a434840b98172 0x1edc0b6c64f0267 0x1a0c2eb836d0532 0x6d42cb85991a6a))) (q (q (w 0x5fe04f80b90126 0xdcc49283a302d9 0x25c418982af0212 0x115c3418a0f00a6) (w 0xd0419d81b50b2e 0x5b62c4837f066a 0x83604f80930d05 0x754443815b0205)) (q (w 0x24c0b6817e8207 0x1daa05cc09f0172 0xdb2081c0570206 0x1e2c3db416d95e6) (w 0x40c0b682990536 0xe4c56583a30212 0x27c04980b900ae 0x5fe26086868207)))))) (q (q (q (q (q (w 0x292c30e8ab3064a 0x8b604f808d0172 0xe62117c17f0c39 0x35c0b642ed972e) (w 0x2e411687df06da 0x27c029809f0126 0xe641db860282db 0xd8403f8321053e)) (q (w 0x5b4029820d011a 0xb3c1c6422d813e 0x193c02981b5063e 0x24c56586750312) (w 0x8b435e81030c92 0x2e404f816d1a6a 0x36342ee83968207 0xbb20b6c325068a))) (q (q (w 0x5b4190829f0b2a 0x23405c836100fe 0x27c0298103041a 0xb943e2868482db) (w 0x8b4458831e845b 0x16c6c68603076e 0x23405c805302da 0xe6a0b6c20d013e)) (q (w 0x5b42ca8b971442 0x1fc046820d0206 0x40e05c809f06c2 0x1a1a0b6c3ef0a11) (w 0x148c608420d8172 0x16541ae422d8c92 0x8341d28321064a 0xbb604f83030f12)))) (q (q (q (w 0x196417684290d05 0x83408183610c06 0x1c7448e868485db 0x1e2c3be43138062) (w 0x276c56d82c30f4e 0x95c58c887e863b 0x1e9c41b84ff0cb2 0xd7219ac0530062)) (q (w 0xcd40ae81711632 0x14341b387f5009a 0xc940a5831d08ce 0x1fc18989e5005a) (w 0x14c1d081030172 0x2c643cd4313813e 0x1e620aec15d02e2 0x13fc32c82571632))) (q (q (w 0x1340ae87a7106e 0x119c28683670fea 0x14c4f2802d063a 0x10fc2008442805b) (w 0xb6c0118313005a 0xe8417282e70042 0x40c05c809f06c2 0x264176820d059e)) (q (w 0x29ec116402d8206 0x8c02980310cba 0x8a40fc8516809b 0x1eaa0aec14b08fa) (w 0x1dac32c815d1562 0x14c1c0803103ae 0x1654649415d8046 0x574327864b1092))))) (q (q (q (q (w 0x1f3c026875d0e4a 0x1fc084812d024e 0xdcc08186830172 0x23c010805306da) (w 0xb94173809f005a 0x1364e8865c805b 0x27c029802d1559 0xe941cf868282bb)) (q (w 0x5c61b0807f053e 0x57604f80d702b9 0x14c106c4cb063d 0x2c5c2a186610802) (w 0x27c1d2868302e2 0x57401681030172 0xb604f802d11d2 0xb4087810302c5))) (q (q (w 0x43c50740b9813e 0x23c341854302e2 0xb432c809f0172 0x342c2f8402d8206) (w 0x27e30f89610d2e 0xe9a05cc02d1459 0x545d64103805a 0x58e1b8800882bb)) (q (w 0x5c6017860901e5 0x2e92116ccd31821 0x2cb212bc6b31986 0x1d4076420f841e) (w 0x5a42508c10859f 0xa542e781c31056 0xde42778b6b097e 0x10844c081df056a)))) (q (q (q (w 0x24d40168d2482d3 0x24020efc9c10387 0x277c51542958802 0xa741c48a50856b) (w 0x11844638993127a 0x70c15482b485b7 0x22543fc42b585c6 0x2102176c36b10fa)) (q (w 0x11845694313890e 0xcd61e581c2863b 0x2aaa19dc46115b5 0x228c3a1435d88c2) (w 0xdce1fe87d286cb 0x1fe21bac09313e9 0xb9c0d6437987fa 0xe062308911121e))) (q (q (w 0xe364a283af08d9 0x1d321ccc1b50e49 0x1bfa1cfc1c30dc6 0xe8615481c30786) (w 0xf2e14c836d1141 0x10762308ba315a1 0x165c29282991141 0x145428d8caf162a)) (q (w 0x13dc376817508c2 0x165c58a85248853 0xa641b387d90292 0x13dc376817508c2) (w 0xbba21fc41d0852 0x2e341d584930462 0x10a421f836d053a 0x11843d18b0307c6))))))) (q (q (q (q (q (q (w 0xbbe20e86ed09ee 0x2e3424d82971249 0x6b410089111192 0x1184177802311a6) (w 0x107427b86ed02ea 0xdb42cb88a082eb 0x1184581829d054e 0xb9c49742ef82ea)) (q (w 0xdb626981430936 0x26443d183670b32 0x118417782991606 0x2a944b1441d8b2e) (w 0xea45e1849b0462 0x1664269836d0286 0x2c0c1f189910f46 0x118417788c90532))) (q (q (w 0x234a177c41d0b2e 0x24921b6c2ef0046 0x12b414d841d8b32 0x26da214c2ef06da) (w 0x10fe23081450402 0x290421f8b7f0359 0x5145c5443f88c2 0x10fc15e849b0902)) (q (w 0x5145c2444388c2 0x684221852f1362 0x228415583a51746 0x118414e84c70b2e) (w 0xbbc1b684ad02ea 0xa5c20e41758852 0xbbe177836d095a 0xbbc0ba84611539)))) (q (q (q (w 0x1fe20bac42906da 0xc424142ef884a 0x107653085e886db 0xe464c81290215) (w 0x1c0c31980930622 0x127448f82d109ce 0x104422c41298606 0x106c1bf82ba8623)) (q (w 0x110e24a8a408853 0x180c2f381170c65 0x1126370879e822f 0x2c3a236c7d71339) (w 0x14ba23cc687076a 0xc4c28b448188c2 0x52c11984611482 0x14dc112822703f2))) (q (q (w 0xa741f18af0844f 0x81c499843e8627 0x14bc0a28ce28907 0x2c0c17a819f0906) (w 0x258c1b38313052e 0xd9c1d4448388c2 0x120a189c3e30626 0x118426382f51342)) (q (w 0x1ac0e042f58626 0x52421f8d2d0302 0x325423088270a5e 0x1a020c0c6330c92) (w 0x5145e1814b18a6 0x32542dc86330302 0x192401884c705ea 0xbe448b8827002a))))) (q (q (q (q (w 0x67c0cc81a111a6 0x2c0c0c2801f0046 0x1d420c0c4610626 0x18ca17ac461121e) (w 0x5cc086806b0382 0x208c0a4844302de 0x1ae64a8461104e 0x30c3ad83e90ce5)) (q (w 0x84c31987d702ca 0x1ac2948517021a 0xbe417a896306c2 0x26bc2578649098e) (w 0x67c0cc81a10dfa 0x208c413801505c2 0x11841898b03030a 0x1d1a035c18102ea))) (q (q (w 0x2c0c4b3806b0342 0xc52035c4610626 0xc42ed416f8376 0x7060188b708303) (w 0x11c2109c0310aad 0xc41ca42f58a7e 0xe5601887fc8627 0x2802112c0310449)) (q (w 0x1d0c52d443f8e02 0xc8c18d83a70092 0x110e1548a1c8637 0x11c60e183d30509) (w 0x2644230802115d9 0x68402c44838342 0x121e0dd875480b3 0x2cd40fc88750a31)))) (q (q (q (w 0xc4522427b84f6 0x162c27382ca8927 0x12862cf88988937 0x12b632781750c99) (w 0x188225fc0310fc5 0x32541c544c78062 0x6fe01881be89df 0x8a20e2c0310389)) (q (w 0xc422042298062 0x13de018891c8883 0x111a222c0310889 0xc469d44478062) (w 0x10e601884388a1b 0x29a123c031048d 0xc446f40a78062 0x1496018895e8a47))) (q (q (w 0x21a21f5c03107d5 0xc452b45298062 0x156e01888f88aaf 0x2ae22b8c0311299) (w 0xc411645858062 0x162e0188806845b 0x5a22c8c0311195 0xc427941698062)) (q (w 0x1126018844889e7 0x12ba018c031044d 0x214a113c64f1376 0x31e4392459f819e) (w 0x30e07c80c28b77 0x12aa1abc0f906ad 0x58c28444ab81f2 0x142629a860482c7)))))) (q (q (q (q (q (w 0x254a2e7c5350e19 0x14d41cd43198632 0x46608c8a588737 0x1a0a25fc533097d) (w 0x320c1c24347868e 0x6c611181b0870b 0x22da18acd190629 0xfea2e8c1c31436)) (q (w 0xb9406b88db005a 0x1a1c01d81688baf 0x136c2f3868b0c66 0x22f419285890077) (w 0x7c1728991063e 0x344110868d0032 0xe8c32485d706d2 0x5a61b5894b06d6))) (q (q (w 0x640b4881d063d 0x18720b4c36905ca 0x1a2c319866d19be 0x26441528afd02ca) (w 0x175c18181ab036a 0xda4515881d178a 0x2ab402a864907f6 0x139404445db85ca)) (q (w 0x176c32486830d12 0x205c0da8aad00aa 0x92c1cc45db85ca 0x17ae2ed85dd8d1a) (w 0xc2f383330075 0x1a240918aad0092 0x175c34385eb0a7e 0x1a3417288170d06)))) (q (q (q (w 0x96c392403b8bb6 0xb9440b8683036a 0x96e2ed868d0496 0x2bf401382bf00d1) (w 0x88419f8ac70e02 0x96c01d810f1626 0xfec1b488170bae 0xa943d5403b85ca)) (q (w 0xec00c8a2684b7 0x97c6a3867a854b 0x5a455087f884bf 0x17243e3433f8076) (w 0x4e427a8d0f15c6 0x2e4425a82bb0122 0xa7444a846317b6 0xb9400c801f067e))) (q (q (w 0x3443fc82a51116 0x4e62eb803b02d2 0xff405f81b504bd 0x7e400f899102ca) (w 0xbdc14e83890a32 0xb9400c8139063e 0x6ac06887f9054a 0x97e01d81690606)) (q (w 0x1a2c51782890ce9 0x97c2ca8d1f0a6a 0xa741c4851903f2 0x1924341832505ee) (w 0x26443d98861063e 0x884152888b0272 0x34400c81690ff2 0x6ac2eb803b003e))))) (q (q (q (q (w 0xee0da82e50606 0x4e60da88490e49 0x1cec28884fd063d 0xb9409c815b00aa) (w 0x4e601d84670d16 0x70c382837d1531 0x1e8409c41698552 0x2c4a09cc03b02d2)) (q (w 0x369c392425f8b32 0x1a22152c139036a 0xec152833f8a72 0xc9411741398272) (w 0x6443281130afe 0x11940b48a4f01a2 0x227409c8ad30bae 0x357a09cc03b05ca))) (q (q (w 0x1a220b4c24b036a 0x5a429c87a110c2 0xec172868d0cda 0x1c920b4c0190272) (w 0x136c2cb82a58f2e 0x136c0c3803b036a 0x14c02a86490d1a 0x7da0c3c1390092)) (q (w 0x61c57944fd914a 0x124c341416982d2 0x144602a8aac830f 0x17260b480d105ca) (w 0xfd414b82a30635 0xb4486431b85ca 0x1c921fac03b0636 0x6d432683f50d4a)))) (q (q (q (w 0xb9452743f58076 0x175e0b480d10076 0x8d407982110415 0x276c238855f027a) (w 0x265c2c4802d08ce 0x124008805306fa 0x70c1cf874d0636 0x17241fa85d710c2)) (q (w 0xec172816901a2 0x204c18a413d8272 0x6c13882750d16 0x4e41fe81b5155a) (w 0xec511839f1796 0x4f406d82e507f2 0xb9409e80db0a22 0x4e648187248077))) (q (q (w 0x2ad209ec5510cd9 0xec02a82e510c2 0x5a602a82e5155a 0xc7c1928c4902fd) (w 0x154068861d01ae 0x2afc1b4417f85ca 0x222c2c483f302ca 0x11f4569817f0b2e)) (q (w 0x1b9453b81d70e6a 0xb9402a8707063e 0x5a406d80d1003e 0x5fe3d7872482d3) (w 0x82e3d7808b14e1 0xb9402a81691559 0x84637b881e82d3 0x199c330878f0bc5))))))))) (q (q (q (q (q (q (q (q (w 0xc6e5268724862b 0x18ea1beccd90e49 0x189a1fac649092e 0x199433c863f18a2) (w 0x2b1a24bc7251092 0x59a288caf300a6 0x14420b3c10f17a2 0xa6415f81670622)) (q (w 0x12418b82af15fe 0x14c01d809b021e 0x44c288826b15e6 0x59e57980530092) (w 0x96e445874b04b5 0x59c56382e507f2 0x14420b3caf300a6 0x7ca0b3c1670eae))) (q (q (w 0x2f8c4ec41f3872a 0x1bdc32c426b8c5e 0x1eac1358361053e 0xb94341859907f6) (w 0xe40b486490076 0x1dec12d874b0092 0x1d2c4368af300a6 0x96e172877b1116)) (q (w 0x9ae66c8bf70635 0xfe41cf846515a6 0x5a432482e5102e 0x2fdc0f942af8076) (w 0x165437b8a3e83e7 0x1240f98a2b053e 0x1a0c12d816715e6 0xdfc1fe8361055e)))) (q (q (q (w 0xb941fd804d07f2 0x7ce0b486490076 0x2fdc0f98c0b0e49 0x96c0b48649009a) (w 0x13617283fb0076 0x35ec3b185950629 0x167414f86f70cc2 0x2bcc0248169009a)) (q (w 0xec341825b02ce 0xff41b082af149e 0x18cc17283fb07f2 0x19aa026caf300a6) (w 0x20742508595150e 0xdfc02686330d06 0xfec1b083f907fa 0x2bcc0298167055e))) (q (q (w 0x12820f9c2e50076 0x1a0c0f983150996 0xfe41fe804d0c66 0x96c15783fb06c2) (w 0x2bcc024805302ce 0x12820b3c2e50076 0x59c33083f5103a 0xdfc02689910c66)) (q (w 0xfec1fc8a4f06c2 0x14c12d82af0d06 0xb9457980490036 0x8a2026c1690076) (w 0x46c319837315f2 0x1fc0a387dd113a 0x34f415d81f9040e 0x28cc1b5864707b2))))) (q (q (q (q (w 0x119446782f90cb2 0x2b4c25a8b9117b6 0x5a4324803b05ca 0x36c00c80d1003e) (w 0x1c920a3c04d01ae 0x23744a541678ad6 0x13406d803b02ce 0x19240a38bf708c6)) (q (w 0x237432e416782d2 0x51c231816719b2 0x51e01d804d01b6 0xb9444e857f0235) (w 0x13406b801901a2 0x36c669838a8237 0x46c34684db0a86 0x1a0c32c81690c92))) (q (q (w 0x64172814710c2 0x88208dc03b009a 0x59e02680d701a2 0x18c40fe81fb1899) (w 0x19640b3811b0c2e 0x35c06d80d1017e 0x13208dc03b009a 0x89c3924167911a)) (q (w 0xc7c0b488cf103a 0x7ce026801905ca 0x89e517827b0c4d 0x89c2d38d7b0ce9) (w 0xe2428c87390ac2 0x11dc1fe888b0dc6 0x7cc1b489630ff2 0x36c06881690c92)))) (q (q (q (w 0x218418f83230dca 0x59c08d803b0032 0x13400f82e51322 0x30f432b41f3828e) (w 0x2fc0b486490a86 0x218434180db01a2 0xb944c8803b0032 0x89e0a3804d003e)) (q (w 0x26441138ce503e5 0xb940a380db003e 0x15ac24b41f3809a 0x35c06d80d102d2) (w 0x218434181f30a76 0x13400c82e5028e 0x314433a42278076 0x191c1fe87450c46))) (q (q (w 0x34455b83610df2 0xc94191829f01b6 0x14ec0b3811b063e 0x233c430868303e6) (w 0xb94113801f096a 0x59e0a3804d0032 0x19242bf8beb0ccd 0x89c2608660844f)) (q (w 0x14ec0b386690c32 0x1a0c192811b03e6 0x36c0a38861063e 0x5a402680d10032) (w 0xfda01dc2e50076 0x14e4392404d86d6 0x51e29987248237 0x59e0ad804f1501)))))) (q (q (q (q (q (w 0x18ca0b4c71b0e49 0x7ce344868d12f6 0x1a2a113c4e30e49 0x43c615425b910a) (w 0x47e08f861d1ada 0xbca137c26f0d01 0x47e04e843b023e 0x1f0c34683ff0d15)) (q (w 0x47c32484db1092 0x47e21d809d1b1a 0x1364324826f0d15 0x9be34684db09aa) (w 0x17b43b3885b0f85 0x10ec08786031626 0x151c3e1427b823e 0x11844b142af84de))) (q (q (w 0x9ec08782ae8577 0xffc087826e855f 0x18cc157c27b055e 0x1a143dc899085cb) (w 0x67c01d82e70116 0x161c14f82a90d06 0xb94125865905aa 0xffc34684db0c92)) (q (w 0x7ac5d742d584f6 0x192413d84d90d1a 0xb5616a868109ce 0xb9612a89c50179) (w 0x360a18aca290cb1 0x2c4c0238ccf021e 0x10ec5898b730876 0xc7e1958612862f)))) (q (q (q (w 0x22c6a543738086 0x2cc1e6809a87b3 0x325a059c075173e 0x2bac56a43f5833e) (w 0xfd417480d700a2 0x1dcc39240518b6a 0x12862738212892f 0x1ad2260c2130c71)) (q (w 0x2b22265c69309b2 0x7ec41944e390e6 0x146638586488a23 0x154634280c70cd9) (w 0xc5a2afc1e31625 0x14f4116431783d6 0x1c922bfc25d045b 0x28dc404459d8c3e))) (q (q (w 0x15bc39245c984ba 0x176e3cc87248baf 0x178e1e1871112a1 0x13ba2f5c7cf0e49) (w 0x25a432444ef8a7a 0x19c0388339008e 0x1437880350696 0x17ce0a582288be3)) (q (w 0xeb21c5c8490715 0x1c921d6c3ab1436 0x18434545f59a7a 0xe43c4866d0c0b) (w 0x47430e4609982e 0x5dc66a46138bce 0x1c9230bc1d503ae 0x265462446198e32))))) (q (q (q (q (w 0x1a3418b86488c43 0x1a1c39284d909ce 0xec20986811626 0x26f218bcc490c42) (w 0x1a4434486590122 0xc5c29885390a7a 0x26d401d80d1135e 0xc5e3108c4905e6)) (q (w 0xfc407980751545 0xfbc1d34621804e 0x1a403382b90c42 0x32dc378829d000e) (w 0x43c013801d05be 0x3445898c4905e6 0x2afa16fcc49062e 0xfe400b80f304ea))) (q (q (w 0x1664068804d0b2e 0xb7c2088997021e 0x25bc2f340178ec2 0x187439f8603023a) (w 0x1044478411d821e 0x47608780d7023a 0x1964340853d09d9 0xec0478da51312)) (q (w 0xb7e0878bc70c92 0x180c2bf811f18e9 0xec0878bc70c92 0x28f41648068862f) (w 0x10544da8463130e 0x13446e899b0826 0x1140138659062e 0xb7c6c6866d1846)))) (q (q (q (w 0xb2600b811d021e 0x2acc2f6808f0209 0x5c08e810f0592 0x1a2a00bc01701ae) (w 0x309c2f641058ce2 0x4760878ab3011e 0x5e400742c99496 0x3632007c06900da)) (q (w 0x47608e82c91aea 0x25e40bcc6130c05 0x20a2164c42306fe 0x182446c8465065e) (w 0x1b740048681003a 0x2f1c3b389e70c92 0x43c2f3868d04de 0x166422c82c914ca))) (q (q (w 0x178a164c10f0e86 0x11641e680c9005e 0x5e2017c10f0832 0xb7e08781798e7a) (w 0xbe16f802f0591 0x112c3f685990f01 0x3243b389e70022 0x43c0bc802f021e)) (q (w 0x1a42017c11d002e 0x5e6336861d0506 0x4f41b3817511ed 0x5c402866d018a) (w 0x5945b0834f06a6 0x1d0c0878c231496 0xa0e08e802f0692 0x3a164c08f0e59))))))) (q (q (q (q (q (q (w 0x116442f8b510026 0xac00742df808a 0x292c16f83c90e86 0xae08780450592) (w 0xbc01583430505 0x2afa015c017023a 0x3bc13a85bf1262 0xd9c1c180f11256)) (q (w 0x44400b810f16b2 0x12dc55f402f8056 0x3c449582750b7e 0x44408783670706) (w 0x7c01580170042 0x192434d8632823b 0x23dc1d387b3053e 0xac340801f023a))) (q (q (w 0xa04551805e823b 0x47407980ef043a 0xac0888027021e 0x2afc2fd868a80bf) (w 0x11a4319866d0d0a 0xe0c14088f70fb6 0x3bc3248275043a 0x6400e804701e6)) (q (w 0xbc111805f0072 0x44420b8597004e 0xc940158017021e 0x1d0c5b0834f06a6) (w 0x1a6c34c402f8692 0x24455f82b680bf 0x43c03b80f104ea 0x47600b84170056)))) (q (q (q (w 0x8763f384ef0c61 0xa0e31887711abd 0xa0403182170165 0x1dc1f8875f1776) (w 0x15c2059cb61082e 0xe9c14f805f0f36 0x192410e828306ce 0x31e408e86590166)) (q (w 0x9d405f801f096a 0x1ec407883f11256 0x43c20b859700ee 0xd4c192802b002e) (w 0xbc1a4874316c2 0x206a017c02b0ec2 0x1a3426c82230b2e 0x1a2a02fc6810b32))) (q (q (w 0x5d433681230252 0xa7c156836106e2 0x24439883ab0752 0x16641ac805f0cb2) (w 0x45c3428681079a 0xbe0158017005e 0xe9a02fc9730d15 0x73c32440b386ce)) (q (w 0x4a634d8122823b 0x1a1a0e7c7210e49 0xf4c5898b731b0a 0x876015802f05e6) (w 0xc5202fc8d300bd 0x5c1b883a90122 0xbe402f868d09b2 0xae4156829d05e2))))) (q (q (q (q (w 0x19b41798325053e 0x2dcc00b86810d0a 0x874015802f1626 0x1a1414a866c80bf) (w 0xac01786330d0e 0x8741d38361002e 0x33b408d405f80be 0x24409e421d8d12)) (q (w 0xbcc48083610752 0x9d420086330cda 0x1a1c342810f01e2 0x312431980170aa2) (w 0xb54223413d8056 0x165421886910d16 0x1a1c342813d07fa 0xac31980170aa2))) (q (q (w 0xa0616a8b3e827b 0xf1c340813d0439 0xac62482f300ee 0x3c428e838e827b) (w 0xd5409e800906ce 0xa6414d83c700ee 0x3124342868700be 0x5c087802f05e6)) (q (w 0x24415b402f8056 0x17e2a085390cb2 0x1a2402f85230d19 0x1c0437882f30386) (w 0xbcc5898339068a 0x242a02fc02f0056 0x70c2cb866d09ae 0xd0c1a08117079a)))) (q (q (q (w 0xbe015802f00be 0x299402fc0b910ad 0x2c4c08983cd08b2 0x192205cc10f022e) (w 0x51c348413d809e 0x280434541478d12 0xbc05c814709ba 0x3ba10ec02b0d12)) (q (w 0x3c00c8115822a 0xcf43434035806a 0x1a2429982268507 0x87610e86810d22) (w 0x1b4c01c882f0c91 0x284038806903b2 0x1b2113c02700ea 0x3c41f88aa30032))) (q (q (w 0x89c32c4299804e 0x1882113c10f0122 0x9c03880690032 0x3bc11383aa8593) (w 0x1a245638019055a 0xb24003802707a6 0x165c58982f31892 0xac087802f043a)) (q (w 0x75c0f88298844f 0x263c1d581610142 0x1884432801f055a 0x14003822700da) (w 0xbcc1e980170592 0x2c4c62480270b2a 0x43c017821d0b2e 0x2ac57441618056)))))) (q (q (q (q (q (w 0xa7421480050712 0x363c0af8455120e 0x2c4c624801702c2 0xbc2cb82f307a6) (w 0x8742ca802b021e 0xebc2a585008157 0x147c2cd81eb0a62 0x139c223415f8d22)) (q (w 0x241a6876082c3 0xac00b810f08b2 0x75e05581c3005e 0x248a0f8ca6f0c91) (w 0x263c1288215057a 0x19b42cd83150122 0x1a1c14080170012 0x87605581c303ae))) (q (q (w 0x872113c4470d21 0x1a1c14082270b2a 0x75c00b86850012 0x85210ec0ab0386) (w 0x856048825117a6 0x2dc07882170531 0x2441d4837100ee 0x31240178017021e)) (q (w 0x87401581d71626 0x3c405f8636844f 0x284164429981de 0x43c03b83710752) (w 0x75c5898c49005e 0xa6400b821d0056 0x5c08782270cb2 0x2c4c62480270cda)))) (q (q (q (w 0x89e10e802b03ae 0x192214cc8ad0165 0xaf65fd82ad83d6 0xa7418084bb099a) (w 0x87c10b80b70532 0x6bc345814905a2 0x1b44c88005000e 0x3c400c801f00d2)) (q (w 0xbc08780ef047a 0x1a0400b86850cda 0x312401380ab0386 0x87401581d71626) (w 0x264430240f1844e 0xe400e801b0c92 0x1c403481d90da6 0x19b4017810f0142))) (q (q (w 0x9c05581c30d02 0x3c403a82271626 0x28601581d71892 0x1403881770175) (w 0x2a8c0db8918842f 0xa9c14e82170292 0xbc08780a10756 0x87458980270156)) (q (w 0x3124078807700ea 0x32ca050c02b03ae 0x1c0a4829d0366 0x64034806d000a) (w 0x1d403b80a11392 0x2c4c013821d01e2 0xac08781d71892 0x6454540a1805e))))) (q (q (q (q (w 0x312408789c901ee 0x58432440f19626 0xa7417d8b1302be 0x27ec1cf8681078e) (w 0xf341e9869107a2 0x3c44fd839f0012 0x1a141e880ab005e 0x2c4c6248027002e)) (q (w 0x3c601580a1079a 0x43c5e786210f25 0x1a2a07bcb131892 0x244c887930e4e) (w 0x11c00c864901ee 0xe4563801d0036 0x5c33680ab005e 0x1a441e383d1053a))) (q (q (w 0xf345898c4907a6 0x3c413a802b0142 0x12ec15e84ce82bf 0x8f4345830105a2) (w 0x9c342800900d6 0x5863408b131892 0xc020d9c4bb0505 0x2c4c6248027047a)) (q (w 0x85c07180f6842f 0x2bc0d781610366 0x177c034806d015a 0x9c078827502be) (w 0x19b4342829d0d22 0xf441e98c491626 0x43c05083cd078e 0x2ac017802b002e)))) (q (q (q (w 0xf243888034802f 0x45c0eb87430786 0xbc00b82f30222 0x5e5db810f0056) (w 0x1c4c3801d1979 0x34c0268817136a 0x2c4c62482f3021e 0x24079402b802e)) (q (w 0x43c067843f004e 0x1504276402f802e 0x14ac4c886490d12 0x13da01acb131892) (w 0x120c2ce86890a82 0x1a43248b7309ce 0x1401a801d1656 0x9f434081490ace))) (q (q (w 0x43c017843f04fe 0x9c015868505e6 0x225c32c81a11626 0xbe00b8c49019e) (w 0x9fc17383ff1509 0x1dc2a980ed0012 0xbcc08781a1005e 0x9c00b80cf0056)) (q (w 0x1a22017cb131892 0xa7441782cd054e 0xc040ec817b0de2 0x167c32c810f00e2) (w 0x1dc01c852b0c92 0x9f40a480050aa6 0x2b1c00489c904fe 0x9c067802b004a)))))))) (q (q (q (q (q (q (w 0x2c4c17980171892 0x1a2c34284cf03d2 0x9fc3408039005e 0x9456380091392) (w 0x2c4c01380cf0056 0x1c201acc49002e 0x1401a8b7303de 0x9fc13e80770292)) (q (w 0x2b1c00489c90aa6 0xac179810f004a 0x31240138017019e 0x9f407640259626) (w 0x2dbc409403580ea 0x14344e4804304ea 0x1dc38086810012 0x7bc0bb868d11c2))) (q (q (w 0x143f4806903b2 0x66c00d86490292 0x1a2c0158185032a 0x2c4c0138035005e) (w 0x5c1798c49019e 0x1dc470406d821e 0x19c17581770e02 0x402033c00500d2)) (q (w 0x5c4004807710ce 0x52413f80f301da 0x1b4012801d00ce 0x33c013802f006a) (w 0xbcc00b810f0056 0x7b2012cb131892 0x312400b827f019e 0xbe13880168057)))) (q (q (q (w 0x43c04889090be1 0x14c462485631626 0x9417983d30d22 0x1b60f7834a80cf) (w 0x10fc340849b0889 0x1b43468a910d16 0x1bc434880670412 0x9408783c707a6)) (q (w 0xac0a48005019e 0x5c13a8b1305e6 0x26a401240679892 0x9600b8c49019e) (w 0x52401280911395 0x43c1798b130056 0x33c01a802f00ce 0x43c00b82f31892))) (q (q (w 0xc94428868c804b 0x1a2c03481d903de 0x940d0801b0fd2 0x33c01a8149000a) (w 0x31241798017021e 0x2c4c013802b1626 0x1c4408a40259892 0x2d82015c0270786)) (q (w 0xbe22c80ef0706 0x104420b805f02c5 0x1a2a017c02f14ca 0x119448184b90d1e) (w 0x7400d86810012 0x2994457805f054e 0x159c1d385970896 0xac0178ac10d0a))))) (q (q (q (q (w 0x5c08780cf004e 0x9404e8111022e 0x18a40948680806b 0xd422c83250686) (w 0xbc5ac83a7053e 0x45c06780270056 0x5c087809d0222 0x2d82015c633004a)) (q (w 0xd61f8845900ee 0x1a4004801b1351 0x112c532800700be 0x2b041d48091006a) (w 0x43c0678027005e 0x1e01283cd002e 0x1644d484530b7d 0x147c3fb868b0342))) (q (q (w 0x165c2cc86910d1a 0x18cc1ab8563002e 0xac30180070442 0x1c92017c3fd004a) (w 0x17e34680358eea 0x14f4017859901ba 0x8841ab85630cb2 0x180c1e68633000e)) (q (w 0x172003c0250056 0x206a017c1850336 0x1a2c33e85650b3e 0x165c348868d09b2) (w 0x1a04017827104ea 0x44c06780250b32 0xe9a02ec017000e 0x10ac139898f0b1e)))) (q (q (q (w 0x33c1e6805d00b2 0x179c197803d09b2 0x180c340802f0d1a 0x9431985990056) (w 0xbe00b80070226 0x3bc226815d0d15 0x1a2403b87bd0b52 0x70c2c483250896)) (q (w 0x33c346802f0172 0xf3400381130b32 0x5c087802b0c06 0x8643464007804a) (w 0x1c08780d50212 0x41a012c599002e 0x17b404785c91af2 0x5c003810f1566))) (q (q (w 0x292c6c6402b804a 0x9401585e5005f 0x1d4a003c017000e 0xc9421e8321053e) (w 0x9628f85ce802f 0x124a015ca4d0235 0x3ac109403d976e 0x19e0f2864880bb)) (q (w 0x1922034c7790c91 0x1aac392406d90ba 0x286203868680e3 0x2ae23084fb048d) (w 0x17a2056c19d0c91 0x1922057c41d04fe 0xda450140b9954e 0x38e07c80ea81bb)))))) (q (q (q (q (q (w 0x1922076c3630529 0x131c34140ef858a 0x19cc2d3894881e3 0x3de0fe872481e7) (w 0x63a080c3ed0e49 0x185c564411183ca 0x3ce07986748227 0x203a08ac2511101)) (q (w 0x22434441298276 0x5760e986488113 0x44e0ad84e30225 0x48a0afc6b70549) (w 0x2cb20b0c79b0376 0xaac230806b0bb2 0x56c24687911346 0x294c301416388c2))) (q (q (w 0x14d4341806b0122 0x5c63cd86870d22 0x5ee33a88b90cf1 0x5c40bd86430d15) (w 0x17340b086490aa2 0x57e364815f08d2 0x1c34187470265 0x57e2cc868502be)) (q (w 0x31c34384010609 0x5860af85810cda 0xf8432c808b0611 0x97c3368363018e) (w 0x3e40b080070d06 0x139c32485870b02 0x5820b8c59902be 0x26c05b41618b32)))) (q (q (q (w 0x10bc03a820f07ba 0xf2c49784910292 0xbcc345846116d2 0x16641108007021e) (w 0x5c40b0825f07c2 0x192426f830301f2 0x1d6342815f09ce 0x271c0a440b78d02)) (q (w 0x57e23082e70fb2 0x235c4df83e30386 0x25543d9416188c2 0x14d437a405580aa) (w 0x279420087d282e3 0x2de05b85990d0e 0x5ee3488cad0d0d 0x2de05b86830b32))) (q (q (w 0x1a1202ac2a900a9 0x1fcc34340b7816e 0x15442cc80070d06 0x63e05b86850d6e) (w 0x5840cac5710d15 0x63c0da86910a6a 0x1c34181670c92 0x2dc34080f904be)) (q (w 0xcc0e4416780ea 0xe2c1a2804f03d6 0x8843a383ff0d16 0x59c32c871f031e) (w 0x43c003825f0d02 0xce07c8075016e 0x192203ac4d90de9 0x70c34140b79872))))) (q (q (w 0x119a0b3c3af076a 0xaa414287431146 0xd920c7c6ab0386 0xd20cec1c30552) (w 0x92c37a40358d6e 0x72646881c28367 0x7243788325140d 0xf6434181c30552)) (w 0x180c37a84d50d16 0x1a1c0d986590a22 0x72601a866d0d0a 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1974481),(1,129207314276466),(3,1761313),(4,995415378846400626),(5,1121499123834839191),(7,62871522038249713900306572),(11,512550097373931790394121134102),(18,544998783340699704),(21,128650578870375),(22,14161666199),(23,1008893738242736161),(24,69820004526785198222139414),(25,9150670555078358155295),(26,981897976384217201),(27,126456119107681),(29,1794255),(30,102262299803735),(32,1823983689688825871),(38,990912328974418034),(40,1080993117883457695),(42,1040449725315604655),(44,131957167767739),(46,711629220371685408),(47,131955220758646),(48,3947959048583220944910),(51,132503030833198),(52,842268248410013742),(53,1058472920454709362),(54,1121523314097201198),(56,1117010363520278638),(58,531486884544241723),(65,292188005004832083848032673817),(66,100065759387671),(67,12483215470),(68,126452025376855),(79,594281949503941168046447452208),(80,1117015865105252467),(82,1053955570690605103),(83,63229301317719),(85,4766938221730504733202942062174230),(86,1058448727105191982),(87,6899870505871676227698),(88,72543592795042589885022240),(89,972895731307823218),(90,7969808679346279465096),(91,1058472919918108718),(92,8855495628299160141870),(97,981886983817388059),(98,119857236893723),(110,1121520566727778418),(112,8634085152673194278943),(113,535978389274886175),(114,8265069145375096692753),(116,1080977166776893472),(117,711634168174010400),(118,4243188036150669828127),(119,8523413693231168675886),(120,119861129666670),(121,74961665939354409704570912),(123,6862900429039982198814),(125,136354878382177),(126,8634058127227139080218),(127,4501523517975895973914),(128,8634112177563855929440),(129,972895730905170071),(130,1053928080819216443),(136,8892366574258851537069),(137,1040432130981806222),(138,9187518980838338584729),(139,86871620321313),(140,436896997979709465),(141,67077927714919),(142,792727004046802990),(143,61029405171737),(144,123159195025441),(145,15503646766),(148,4543715363933145492492729298616464),(153,136347630026839),(155,1117015858729320480),(156,1117019159613300846),(158,113809185431598),(160,222104838832168),(163,136354877882478),(166,3800263492206267260946),(168,8671005660769177165938),(169,128658297176175),(174,96768432914478),(175,581901641973955774306785230962),(176,72846451641947425848352882),(177,5030634339837465044396727625703538),(178,12483526717),(179,1040445321497026649),(180,1117019165787373678),(182,121510397894859),(183,1080990362594361391),(184,544996034158977083),(186,1058472921126355058),(188,1116994972639191132),(189,1117015858997813280),(190,1080943080708104230),(191,8855491084562996314142),(192,64878367432783),(193,2039920),(195,117655932395630),(197,3910943956098768789544),(199,74962256293717612289777779),(202,128651048697903),(206,1058472921126330575),(209,8338910223695779127410),(211,1080990369439408224),(212,67078330368087),(213,102816619053134),(214,1058470170803470504),(216,8523364132191635693600),(217,824223610578886715),(218,13893034107),(220,1121499123901980838),(222,3288653839),(223,495422350444281894),(224,544998784213147727),(225,127008090284239),(226,495421800352890894),(227,6457076563563996700704),(228,38386002177838740447953826985768386591),(230,101716906573991),(231,1117019163639890030),(239,1121523315238363340),(240,4132304886632550826000),(248,132502560841774),(249,8855473070165962973263),(250,963870386419859479),(254,837756400364838942),(256,100617462112370),(257,102816485367922),(258,102816619585650),(261,72544183072846247602348055),(262,7637861851712319094816),(264,70728875616289225422979103),(265,7919747163),(266,75264155639668449232494707),(268,102815008678001),(269,9150602976892477169778),(272,86871888511009),(274,531455546046693398),(276,531454995955236886),(277,118210050842783),(278,102262299803703),(279,123155771949088),(281,1917051),(283,119854687174715),(284,1035941726299537583),(292,1040432129304018990),(293,12281847919),(297,684613670324011040),(299,8634058069495463477280),(300,1116996623853338792),(301,128655343083563),(303,132501755527201),(304,851239157404917786),(305,549471593488007194),(306,127005874872366),(307,932345736099323951),(308,13892706350),(309,1053968768856645679),(311,131952134053999),(317,79172287078433),(320,1040444771070124065),(322,74962256293718162583183475),(324,544988887064903712),(325,101716571013289),(326,1058472368484507807),(327,463901001343385614),(328,35667111960142563678347286),(329,4058495388490882342926),(336,8634112167668318134343),(338,136347630067822),(342,132503030603822),(343,1058433331056353313),(344,136351656632435),(346,8892389116448727556303),(347,968391028141899890),(349,8671010161618616500338),(355,1049459124130234482),(357,1058448728715903022),(359,56826191963904516446953612),(361,3911088088881178435656),(362,1058472913474953249),(365,8892389116448727556210),(370,75263159303789047847223432),(374,1117016967100424306),(375,8265127749902600339612),(377,123155906756641),(378,4058752127208774098982),(382,1117021364273741935),(383,9187518983037898793074),(387,33550938513120635583389727),(389,495439944778072134),(390,495439944778072078),(391,1080990919330308294),(392,8302021240248908120221),(393,302090618624732396830691950606),(396,986391685038006431),(397,128650780237934),(398,1058472920723611762),(399,542281209981985938386473713678),(410,1121523315909517519),(413,71032915266509249380204658),(415,15436013683),(419,69521278372114504572428320),(424,1085495068377850032),(429,1080987069898670224),(430,1058472919918043250),(431,126458938441847),(436,120410819158130),(437,120410953375858),(438,126457662619766),(439,16644751479),(441,4442367672172428807261993669230623),(442,986406528176349298),(444,14698561629),(445,995357646565670929),(446,1035927978041565294),(448,9187537021627274813554),(450,69520835506141545387188306),(451,129206509420590),(454,4361171198899971012634775036485664),(457,8670902060383414247575),(458,7919747179),(459,53332220182560),(460,113811735363694),(461,544983939262595094),(462,531473140380385302),(464,1040455223410811022),(465,963884131993116827),(470,981902929555538035),(477,1837521980254421017),(478,648571678762852384),(480,36271058496239748084465688),(485,74962071826273027373998194),(487,1080987069696835665),(490,123709622419609),(493,123157852938333),(495,1008925627905581208),(496,1085494516071653521),(497,1058472920589369458),(498,9150512885652569923662),(499,549489738181656650),(500,549489738181656602),(501,66527836201047),(506,129758144454831),(511,132506923425937),(513,6715299453202066006103),(514,932341340938920081),(517,544998783340470301),(527,1013406134097363089),(528,508960090112655377),(531,68312352552513622515048562),(534,436899197002973215),(535,9150643533480057020530),(537,414381198463688735),(538,463918595744325646),(539,544983389170819097),(540,549504033309188127),(544,7919788142),(545,74962256293718162717466831),(548,1080990368232063094),(554,114363102503057),(558,8671005645374336917646),(559,213862662881379),(560,129208120270962),(562,15436898419),(563,15705333875),(566,67707889381459041935024160),(567,544997684231815238),(568,72544072590571531473723507),(570,842273745968218226),(572,1008926171419303968),(575,129758144356527),(576,9150643533478043730034),(577,1080993118688862322),(578,824257699667894444),(579,1035928531555762223),(581,113813212414094),(585,67077927714903),(587,8855364983773429940254),(588,9150639029331613376623),(592,64877293592623),(593,508965588342366287),(596,134702725243050),(597,113809922727967),(598,8855450585155188441199),(600,1080993118353334442),(601,127005875372078),(607,4464575984431777832985),(608,981871588105109534),(609,132506923163803),(610,114363102126230),(611,119854485848151),(613,1080983771161682010),(616,74962034734607802572284018),(619,16108011631),(630,67078128787503),(633,67077927714871),(636,132506923425967),(638,594267440659900176538755268723),(639,131953543487632),(641,75264155662188648540119154),(642,531485235276636207),(644,544983388365709337),(647,134705409581170),(649,124808731189362),(650,134155586912370),(651,134155586650226),(652,1058441029919817774),(653,124258908258418),(657,67078129066087),(658,67078330368055),(659,136905641074802),(660,7919771755),(662,134704402956403),(663,1117016964482875506),(674,1080988718964031599),(675,1085463728202440849),(679,1040455773099507878),(680,119859249930267),(682,4169428079254035619857),(683,119854687215726),(684,8486430115495793786927),(685,67078129066063),(687,8264938578374802260001),(693,128655343706227),(694,4868357728522676066379758568325216),(696,67078129016879),(697,1053944579600900150),(698,15704899695),(699,1017933926738837618),(700,70730241089731879131857010),(701,12550791327),(703,63229301055543),(705,113811198918825),(706,8855364999166592729146),(709,4058765613814977445902),(710,129204361674911),(712,67078129066091),(713,6567554350629926445082),(719,842273747042017394),(720,213308745809960),(721,224853617901608),(725,10469777501),(726,3186987),(727,113811198918822),(728,7919747131),(729,1058470169864003759),(730,129207382007967),(731,1035919732711039073),(732,968374535870169230),(733,1080992567254794358),(734,571996610391591634844800704626),(736,941318849084186656),(737,6161743977814304374806),(738,9187460451637516640371),(739,1049437680969285774),(741,396364600662482975),(744,8523377664983972364403),(745,1035941176207663182),(746,120408268603551),(747,64878904459323),(749,136347630026807),(750,131955288367222),(751,8523364152535823220878),(752,53332219789341),(757,128657491148910),(758,123155772473377),(759,1117015867520909405),(761,752166012648308758),(762,126452025376823),(763,4058720588815363350542),(765,2312459644815663473045342135771150),(766,4169428079254035374094),(767,9187514494833447780466),(768,65289927034748691030958154),(771,8634058113480021917743),(774,9150621011629736509529),(775,128653062004760),(776,481918149437284378),(777,85771570913305),(778,1085496717980688557),(780,1053962172055339118),(781,1117021365079556206),(783,1035951071812313184),(788,8486475169637500330190),(789,74961665660079549385949243),(790,1080990362527088710),(794,131956831813743),(801,2312459644815663563120083932143647),(806,131956831797359),(807,131957100232815),(808,93469629595694),(814,126458199982199),(820,837769594504372278),(824,702620371849437243),(845,360331405596942367),(846,1035941171979771982),(848,1117012568717582426),(849,1117015867252736089),(850,126458199466099),(853,136353804116083),(854,131957099815024),(859,14630740083),(868,119859250643054),(871,1035951073422860384),(873,98967926202513),(875,4353895519991332724758),(876,986407080079966322),(877,96217939026070),(879,914292853273387078),(880,131956832059503),(883,114905475407904),(884,1058459725644292241),(885,15101247607),(886,1058473471284658290),(888,119311441690777),(889,436897547735531551),(890,64878568759355),(891,391858252256043039),(893,128656685883470),(896,116562259992721),(898,1085485721925050566),(900,15100985463),(903,644071377401937999),(905,517946946456272922),(906,1008854150655770649),(907,1080966172600033338),(908,128657491705979),(909,136354878636151),(910,131957100691567),(911,136353804632183),(912,136354878374007),(914,8188248174),(916,986405978688839795),(917,1013423728900579470),(919,549502933461852213),(921,8523373161384681005215),(922,132505044115611),(923,702620369701691418),(928,932341340871843994),(930,436899746758787103),(931,14631256187),(932,517964540790104138),(934,1040449725382910154),(935,932356186829086879),(940,1117005969500332110),(942,14362787959),(944,102265185861665),(945,9150593984536427307062),(946,1117015867252465760),(947,113810192195741),(948,113812004143263),(950,66528171753532),(953,1080977170870689822),(955,16107815023),(959,7600770189235021234214),(961,136355885252797),(962,12617998514),(966,96217939001494),(970,932341340804694166),(971,16643973235),(972,16643973175),(973,16644489335),(974,1117015865104982112),(976,14362271859),(977,1062978720179241074),(978,8597218666330316988586),(980,14832607381),(981,13960339654),(982,1013410532143874201),(985,1040432130981970062),(986,1040443126635159694),(989,65893320060420780015976506),(991,981846847683944480),(992,13825335343),(997,113812004274351),(999,15705260155),(1000,1117019162029252638),(1002,1053965465556877359),(1003,123159933321309),(1004,8338910223695510675570),(1005,129206173802669),(1006,131957301846188),(1007,1080987070167130256),(1008,5973401625),(1010,8523382168583667310797),(1013,986375740105891990),(1015,136351858475181),(1016,995399433578709153),(1020,14765744338),(1021,72544183234939548357591066),(1023,616567892599378012461369319538),(1024,512550097484612252087598972950),(1025,102816753819802),(1029,1116979576859156510),(1030,842273746773524594),(1032,544998782937817117),(1033,62129588371516),(1034,1843312),(1035,986406529451376754),(1036,8265127745504016564378),(1039,128655075270710),(1040,126458200178759),(1041,15772434587),(1043,15772434575),(1047,463901001410535438),(1048,4353683833214512390169),(1051,96218677321870),(1053,96218408771726),(1054,9150593986729276547159),(1055,1058466323049865370),(1057,120960977551519),(1058,1017928977057505394),(1059,136351656902713),(1061,8302003222002040750194),(1063,1017933926604423282),(1064,62129588273200),(1065,842273747041992818),(1066,972895730905194646),(1068,5608458770086198108192),(1069,96217939026073),(1072,1040449725315760270),(1074,13960339611),(1077,1013431426891849943),(1079,4280162589091381600311),(1080,66800678634040638034854036),(1083,936862535503962271),(1084,10671480878),(1085,123705729695889),(1086,1117016966630621298),(1089,120410617782426),(1091,113811266068653),(1092,119311374598343),(1095,581894387828566615445524963443),(1097,986407080079573106),(1101,1085494517682487497),(1103,8080516178031825715357),(1104,9150643533480191475826),(1108,4501275802401184669725),(1109,130307833176253),(1113,132506855604330),(1114,120409074057391),(1116,481938492550144026),(1117,549504031027224607),(1120,788217356233130129),(1121,1099002566443196530),(1122,990912325283471517),(1124,124259109585010),(1126,1121520566459342962),(1127,1067469673812541582),(1130,69520134538887693346340978),(1131,1085494518957400233),(1134,8338914727845095194738),(1137,123157785567328),(1138,123159932764192),(1139,113810125045910),(1141,1080930438875078768),(1142,111613048217770),(1145,50031738896413),(1149,119303521927200),(1150,8486331036855090659496),(1151,129205167079583),(1152,414381199000559647),(1153,136354877857907),(1154,8486484176836486152307),(1159,1121523315976364201),(1160,1121520564311597170),(1161,1080993118353580234),(1162,8560329705974331457736),(1165,1017933926738862194),(1169,837770147146154099),(1171,1121520564580032626),(1172,120410617757883),(1174,842273197621723251),(1175,71032952232058840738758770),(1176,15839617250),(1179,118209782218911),(1180,1117019165250486383),(1181,7489873533320496013343),(1183,391843957598208031),(1184,66497783078335928956305556),(1185,119311038160928),(1187,846779546565165170),(1188,53332421574688),(1191,842274297670320242),(1193,103366643867762),(1195,1121511768487010418),(1196,8375371313497647243346),(1197,481935743771099215),(1198,1121514516997619865),(1200,1080990366620901488),(1202,1080993118353596618),(1203,120410953048178),(1204,1080977168454828079),(1205,391843957598109727),(1206,126457663250569),(1210,120960977576123),(1211,481935193277063182),(1214,8338770595064497520754),(1215,1085494518957662409),(1216,53332488618016),(1217,8375371313497647243314),(1218,1121523315976626377),(1220,986406526230118514),(1221,1017916332539568242),(1222,1017933376915914866),(1225,1085496717980950733),(1226,120960977551517),(1227,129207382007965),(1228,8855495597511828373670),(1229,1058466323385000050),(1230,508960090381475872),(1231,129207382007995),(1232,129207784521915),(1234,508960090113040416),(1235,8670811987840037240947),(1237,1785979),(1238,129205234262173),(1239,8154429267762761384050),(1241,35667111960142563678347289),(1242,121510733349021),(1243,8560329705972183711912),(1244,968374537346556018),(1248,136903762043084),(1249,569518311243594757058469683232),(1250,136903761952921),(1252,67707963312575267686416417),(1254,130306826453197),(1257,1117005965272440910),(1261,1044962122311327951),(1262,508960089508675613),(1266,127008023118031),(1268,14362304627),(1269,986399382491603098),(1270,1022376496222134319),(1271,1058472920455176334),(1273,130304812941468),(1274,986406526565662834),(1275,16107036719),(1276,113808983597131),(1278,1058466321506164850),(1279,129206576603278),(1282,6863017558368448749683),(1283,1058460275534569670),(1284,1085485721589465289),(1285,4169428061659701960721),(1286,111611168940177),(1289,83571004678233),(1291,986406527706718322),(1292,8670960626971792859293),(1298,941305654340223007),(1300,549502383840256055),(1304,1085494515534741673),(1305,990912328974811250),(1306,824246703410585742),(1308,932333094467453073),(1310,69823546729544850863652978),(1312,1058473471284396146),(1313,1974392),(1315,1117006520397512823),(1316,103366643802266),(1317,10671595665),(1318,15704481907),(1319,986405979695562867),(1320,1058466873409724530),(1322,129208119681138),(1324,436896997979717657),(1326,102266796204086),(1327,132503433502889),(1329,103916399558813),(1331,102816485294234),(1332,8671010163818981802098),(1333,1080992568060010586),(1336,1080992565644091446),(1339,113813011087535),(1342,124807925784691),(1343,129207314825403),(1344,1085463728604979342),(1345,3911088090530580095048),(1347,544988887400505376),(1350,1040428282691272873),(1351,74962034874220488720056367),(1353,1040448076048335047),(1354,8302025743848803926161),(1355,542264285204920222572702072854),(1357,1085481323207401670),(1359,74961665939350005014446112),(1361,103916332548273),(1364,103915862761628),(1367,120410416210079),(1369,123155772538913),(1371,4353823459647710224415),(1373,1035946125889749142),(1374,4464630029828477116471),(1377,9187523502030688821363),(1378,6899906535768945041562),(1382,109412682432649),(1385,129207784661199),(1386,131957301944492),(1387,1040455773166624934),(1389,8523413693780991590574),(1391,1085496716839960746),(1392,1085496716839960731),(1393,72543814313632103021019278),(1395,4464621025927757422624),(1399,1049458018310078580),(1408,129206643695786),(1410,711647911263723535),(1411,136354878718135),(1413,508963937799495697),(1414,129205234262175),(1415,119853277708320),(1417,123155906691105),(1418,1085496717980573866),(1419,981902378725728346),(1421,113260301246479),(1422,986391134678106271),(1423,96768768688283),(1424,119853277642784),(1425,846779546095444138),(1428,648580475929616432),(1432,123709756268689),(1433,1974368),(1434,32438948716573),(1436,436899746691678225),(1438,119857237205085),(1439,15705161839),(1446,977343248056573984),(1450,8855491117546331652156),(1453,36574359983911165934452774),(1456,123709286916241),(1457,1080990365077692527),(1458,132503232192687),(1459,102816284008621),(1468,8006819269330750095513),(1469,1085496716705767622),(1472,1121523315976298665),(1476,132501755133982),(1479,1040455772025569327),(1484,103366643761295),(1488,53332421509152),(1489,15772434607),(1490,436899747497443360),(1492,1058466322848104590),(1497,981902374229180438),(1498,67078128984111),(1499,1523835),(1502,131955220553809),(1503,1080992568865407094),(1506,13960339627),(1507,96218006151325),(1509,129208053096635),(1510,824246703410593945),(1512,65289816399338940839149704),(1514,1053967119656853683),(1516,1080992565912526906),(1517,1058472370632253582),(1519,8634098664021563957402),(1520,129207784317098),(1522,1040432681274720431),(1525,67078129066031),(1530,549472143847800858),(1531,128658296397871),(1534,1117021362663121002),(1537,927803652155596832),(1541,128657893843040),(1542,123159933050976),(1547,131951059410991),(1548,128656685785135),(1556,129207784661167),(1558,1080993118353318063),(1569,1080993118353457324),(1572,123155906789409),(1580,995357646566055968),(1581,103916131229862),(1586,1117012562409168989),(1587,9150593986731289804832),(1588,103366643802269),(1590,96768164479022),(1596,131957100494959),(1597,126457662529583),(1604,842269349196734606),(1606,1053925883138138136),(1607,4243161012903638130719),(1610,131955220668463),(1612,113259361722383),(1618,8855419025868774957083),(1622,544988887333396512),(1632,75263491412736369298186390),(1637,981847946591658006),(1638,968387731620356250),(1641,12483256435),(1642,98967926169768),(1644,126456051982451),(1645,36573806509518714615291935),(1648,1117012566570098778),(1650,15704998011),(1652,128653464657950),(1654,15436726383),(1656,126458467934310),(1657,1058472370632253615),(1658,1053965471932342368),(1669,508965588274905105),(1670,508965588274896913),(1671,8855495615104014434446),(1672,508960090314367008),(1675,1117024656970113136),(1676,1080990362393010288),(1677,1116971880411979792),(1689,123705729720470),(1690,129206576603295),(1691,1040449725315408022),(1694,15436013623),(1695,508965587066937361),(1702,15436529783),(1708,4501550554418946785330),(1711,67078129041467),(1716,4169428084752130891790),(1721,1053962173397459034),(1723,131957167612079),(1725,53332488683552),(1727,1058472370632253585),(1730,16644964449),(1731,6752314571529672384654),(1732,16644882551),(1733,87421510402193),(1734,123155504037921),(1736,118208171581593),(1739,56825306493165181198278796),(1743,136351925100664),(1744,136354072584312),(1746,824246153520562329),(1747,15705358447),(1748,100615985537177),(1752,119861330845728)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2568065 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x21ba0d9c1b30cd9 0x1a0c647893f0a92 0x1bd426a868b033a 0x7240d9865903f6) (w 0xd63368685006a 0x1a3435b824b0e49 0x19620d9c7970066 0x1c34181b3157a)) (q (w 0x1a443cb868d006a 0xd601986850cda 0x1bd20d9c4430385 0x24450941c989aa) (w 0x5d40358687134a 0x190c29a868b0d06 0x11a411181230e4a 0x136433687470d0a))) (q (q (w 0x74c3cd86c883a7 0x1a4401a868109b2 0x1a1a0e9c0330d1a 0xe41d08321144a) (w 0xebc230868b0bf6 0x11a40e182a90366 0x1a0a0ebc1230446 0xd412581d702e2)) (q (w 0x1a34348866d0d0a 0x1a0a0b8c1d30066 0x118434381b3195a 0x1a44342803502ea) (w 0x1a2a0d9c1d30066 0x5c43cd81b30392 0xcc342866d0d1a 0x25c62d82ce82e3)))) (q (q (q (w 0x44c369801f004e 0x13c0ad81d50f66 0xd40ba859a8227 0x142430140358066) (w 0xd42c8868a8367 0x1d1c348868d0a6a 0xcc0b880070d06 0xc9c20489808067)) (q (w 0x5c629a84ec806b 0xb1a0b1c1630c91 0x15dc1188a411046 0x19ea0e4c46100d6) (w 0x2a1c34141d397d6 0x75e276868083ab 0x7a63cb81e599a6 0x18744da898312fd))) (q (q (w 0x7ec669851f166a 0x18720f6c66d0cb2 0xcc0f68b35132e 0x19640fd87970d22) (w 0xc1c37941ed8cda 0x7b434183b50926 0x1a440f482650cb2 0x7a666986810d0e)) (q (w 0xa220f6c56903ad 0x48c32c8725060e 0x15a429a83b503da 0xcc0f482db0d06) (w 0x1a0434386910cda 0x136466982a483d3 0x7b634081e90d1a 0x1a0a0f7c14b0efd))))) (q (q (q (q (w 0xcc0e48137826e 0x7b40f48687177a 0x82446e81368413 0x7a45de81ed08c2) (w 0xcc01d86870066 0x25940b688a083d3 0xaea0b6c461081a 0x156c34641ed86d2)) (q (w 0x1e5c66981e90b32 0x15a445d42098d02 0x1a0c29a81230cda 0x1a0434880330392) (w 0x13642d841c98412 0x7243cd85990d1a 0xec33681e90d02 0x10444cb41c98066))) (q (q (w 0x1a0c14081a883d3 0x1a446698687000e 0x826019803b0392 0x14d42b482810e49) (w 0x19b434880070d06 0x118456981c90d0e 0x1d840f480330412 0x72601980f90392)) (q (w 0x1e5c0f4cb3f0e49 0x1c2104c1c9149a 0x1aac18d420f850a 0xcc01d8208842f) (w 0x105447d8a3c843b 0xdac3fc83fd0826 0x8c61f08648844f 0x19620d4c1a90d05)))) (q (q (q (w 0x22a430e423d8a6e 0xcc10e822702ca 0x19b40c4868719ca 0x6a409181c90d16) (w 0x1a2c2708ce50d22 0x6a210ec1230392 0x1a4410e8227800e 0x1a2c09184e119ca)) (q (w 0x33940f4421d8392 0xec10e879b0392 0x166463c421d8066 0x103c4358a3c848f) (w 0x9961b587f9081a 0x91c3488ce50352 0x8740e480330412 0x1a32019c0330076))) (q (q (w 0x87634582098a52 0x2efa123c71d0635 0x334c09c427d9206 0x135c39242818066) (w 0xa7c37b86828507 0x3ec54d8a090cb2 0xb8c30e836113d6 0x2fc2a880c1107e)) (q (w 0x369c67684d70cda 0x62a060c0330502 0x11ac131854d048a 0x1c4c13b82790a0e) (w 0x19b401b865903f6 0x139426e851f19a6 0x1a4448180c10d12 0x135c59980330502)))))) (q (q (q (q (q (w 0x1aea060c2810066 0x1b5c34f418b8b32 0xdac55d42458116 0x26741fe8a5084c7) (w 0xa2601b88e28503 0xa5637888550539 0x192214cc4f90c91 0xdc36742bb99e6)) (q (w 0xb1667686f4857b 0x100421689f90865 0x7540a8c151058f 0x1a143368401058a) (w 0xcc6c486911666 0x36243a382830182 0x212c4ff40c18066 0x3046d386f483ab))) (q (q (w 0xcc6c4866d0d0a 0x15a401981468183 0xec67682838cda 0x5a2060c0c10066) (w 0x16dc34342c5800e 0x7ac540859900de 0x97c1a28649009e 0xa0c26b8ced09ca)) (q (w 0x30408786910d12 0x1a0a019c0f90066 0x2504061404f807a 0xba40d6406f817e) (w 0x306230890f1222 0x1d12061c24f1409 0x361a07cc36b06f2 0x266c231857712ce)))) (q (q (q (w 0xfdc4c48883084a 0x7ae01c836b0bfe 0x13b2141ca170c91 0xf142ef42c98a7e) (w 0x30a432442cd8386 0xb6e38b866e859f 0x192463c85451745 0xbae292867e85bf)) (q (w 0xbc636a84d90d3d 0x11840f689930539 0x1bc4081829483db 0x28ca081c29d0546) (w 0xa563f282d705ee 0x1922028c0510c91 0xba452742a38baa 0x1e6424b42d781ae))) (q (q (w 0xebc0e1860c85ef 0xb362e282cc85f3 0x192217dc8770c91 0xd7432443059746) (w 0xbe617c86a2860f 0x19220aac1550c91 0x64c324419f833e 0x7460e886488327)) (q (w 0x19220cdc19b0c91 0x6ec326415b82b6 0x12e02586488613 0x19220e5c1cb0c91) (w 0x11c324405780ae 0x55e0ab8648808f 0x19220f3c1e70c91 0x64432441e383c6))))) (q (q (q (q (w 0xc563e586488323 0x192218bc1bb0c9d 0x163432443278e9e 0xcf641b86488673) (w 0x23521a0c1bb136d 0x1ba432443438376 0xd2e49686488693 0x19221a6c1bb15b5)) (q (w 0x2c8c324434f951a 0xd5658f864886a7 0x1922145c28b0c91 0x1cd432443578f2a) (w 0xd763d9864886b3 0x23f21b2cb670c91 0x160c32443678376 0xde6644864886e3))) (q (q (w 0x19221bfca770c91 0x1e3432443839aee 0xe2e26186488713 0x19221c7ca5f0c91) (w 0x2e04324439f98d2 0xf263d286488743 0x19221e8c5b30c91 0x28c432443d98e82)) (q (w 0xf8645a864887bb 0x19221f6c4050c91 0x121432443a38746 0xfc65f2864887df) (w 0x1922202c8c10c91 0x2de432443938726 0x10265578648880f 0x1922209c5af0c91)))) (q (q (q (w 0x2d9432444179332 0x107623f86488833 0x1922211c1bb0b79 0x151c32441c7838e) (w 0x8e611c86488853 0x1922215c57b0c91 0x30b43244431978e 0x107e20f86488867)) (q (w 0x192221ec88f0c91 0x171c324443f90b6 0x111636986488887 0x1922088c1110c91) (w 0x29243244447910e 0x6c60d886488897 0x1922146c28d0c91 0x20ec324444d8db6))) (q (q (w 0xcee0dd833a88a7 0x1922057c0af0c91 0x6ec256445d88ba 0x11fe27e864888d7) (w 0x192208ac1150c91 0x157c32443f587ea 0x6ee0dd8574890b 0x1922061c0c30c91)) (q (w 0x154324448d8f6a 0x7ae0f5864880ab 0x1a0a089c1130c91 0x202c4374497800e) (w 0x169422f82f48937 0x117e0298bda85eb 0x12b6184803b0d91 0x1d9a25bc0330c65))))))) (q (q (q (q (q (q (w 0x84c3424127824e 0x12ee69e80868973 0xa32081c2b70205 0x12dc11184bb09ca) (w 0x20840d9428d8d12 0xade26b84ba8367 0x12e2261c4c7092d 0x3b434244cd8612)) (q (w 0x100a076c6330d0e 0xada201c61d024e 0x10a2146c28d0b2a 0x292c2f34429825a) (w 0x1026204863289bb 0x176a1c3c2a9070d 0x5c52c44df8ade 0x2cf40938603010a))) (q (q (w 0x1a1c34283b5174a 0x18cc02b82230d22 0xa340e4803b0d06 0xbda00bc28d070e) (w 0xbde2b7828d0392 0x1a3434080750d09 0x5c33682f700a2 0x2b9c34040178f32)) (q (w 0x1d634886870d1a 0xbde14681c90c65 0xbc2271c12b0861 0x187439284cb1022) (w 0x14435b858509c6 0xa343cc819d05ee 0x126c31c42f1802e 0x1dcc341849b8076)))) (q (q (q (w 0x1e6431881fd0e4a 0x7f6178828d0392 0x332a265c12b0ecd 0x180c042803b0772) (w 0x9bc26c812f0d02 0x1a0c348868d0bae 0x1e640fe866d0446 0x125a00bc2f1002e)) (q (w 0x18c407b87730936 0x5c14681c90f32 0x67c21e833881ef 0xbc61ec81fd8042) (w 0xbc416d8cd305d5 0x137c00b810f01ee 0x5c08780f704de 0x6c40128682802f))) (q (q (w 0x9421f8846804b 0x1872012c6910446 0x1a4434380250816 0x9617b866d051a) (w 0x2aca07bc10f0861 0x3dc0d8c5ed0852 0x9617b8017004a 0x5e0128599002d)) (q (w 0x15bc012cbeb0d19 0x3de33680170f32 0x2c3a137ccd30bb5 0x226c4f542b5856a) (w 0x1a1430e82e3019a 0xad43418cad0816 0x1a1c13787c102ce 0x1a4433680f7002e))))) (q (q (q (q (w 0x166414681c90c66 0xabc343401781ee 0x19b426f826f8c66 0x166414681c9002e) (w 0x4b404c401781ee 0x1184211806a8133 0xe7414f8b8e81ef 0xb6e2308304856b)) (q (w 0x1a1c587831d00e9 0x1a1c07b8683076a 0xa3400b822305b6 0x1fc54b40758d22) (w 0x514103848085d7 0x11840f6848f0682 0x11e434141ed85b6 0x1d40f682db01ee))) (q (q (w 0x1a44111828d002e 0x7b40b685b480eb 0x3dc03a816d82ea 0xa340e4863305b6) (w 0x73203ac0170446 0x2d605d80b50fde 0x1e645db826f0e49 0x5b414680750392)) (q (w 0x5c3198075000e 0x5e14682230392 0x1d600b85951885 0x1d44c982dd1225) (w 0xfd401d8c9480eb 0x5c2ca84d3045a 0x2edc514858482db 0x7ec33641c98a7a)))) (q (q (q (w 0xd8429e8bb70a16 0x1d422d83f5139a 0x32540e4407582da 0x5c2ca80750076) (w 0x5b6269841c80eb 0x5b40e4c7770459 0x736058867482db 0x70c3a689430d0d)) (q (w 0x3b434141ed851a 0xd240e682d903da 0x2fd2103c07502da 0x49c05f826f82ca) (w 0x14b42b083df080e 0x31b40fb84ff02ee 0x12bc0c2847708fa 0xc9c1a48bb71602))) (q (q (w 0x15c46782cd05f6 0x73410382d90536 0x5b41a48075002e 0x5b41a48121051a) (w 0x4863bb84b880eb 0x49e24b8777098d 0x8b203ac0750391 0x27dc279416d93ee)) (q (w 0x29e26d80a682ef 0x5c2ca816d00e9 0x77c16c81ec80eb 0x100a0e6c017051a) (w 0x73434180ed11e6 0x19b4343868503f6 0x17a076c03b0446 0x16545db80ed0a7a)))))) (q (q (q (q (q (w 0xec0e440ed802e 0x5720e4c0170b2a 0x64c5898485027a 0x734157857e839b) (w 0x22c2e1811c839b 0x2c4c242863b027a 0x10c43368193092e 0x73435788f30c46)) (q (w 0x1d429e866d03f6 0x1d60e480ed021e 0x5c03a859502d9 0x72409380ec80eb) (w 0x165c00b859500ea 0x4f42f34075802e 0x1a1421682c70666 0x21a076c6870d1a))) (q (q (w 0x1a0c2a1868d09b6 0xa3403a83070676 0x136c109411d8446 0xa32093c68d0d0a) (w 0x25a20b6c07505b6 0x5b407b86830a86 0xa3403a8bb7023a 0x5e00b85950446)) (q (w 0x1d634684d50d15 0x1c9207bc017045a 0x122c0ef411d862e 0x1ccc0e1416d8552) (w 0x70c14d87328327 0xf4c0e141c983be 0x10240b38b0e839b 0x4720f6c6870d22)))) (q (q (q (w 0x1d439241f799ca 0x1e640fdc01719ca 0x77c14a80ec840f 0x1a142a888b881db) (w 0x3b43408bbd01f2 0x7ec0e3875d0c66 0x19b407b8223056e 0x1a1c00b868b040e)) (q (w 0x71e3ae872481db 0x88c07681fb800e 0x3b600b8ce500ea 0x77c0e182951b61) (w 0x2ef407c8b20845b 0xadc392875d045a 0x339410380750d0e 0x3de11180f7002e))) (q (q (w 0x3e669f84dd045d 0x18cc0e48681177a 0xadc392875d01ee 0x1a341038ce50446) (w 0x1a1c00b80750d16 0x88c03a81fb01da 0x81a076c01719ca 0x176a076c0ed0b2e)) (q (w 0x1b4207bc01719ca 0x5c6d341fb8ae2 0x165407b42078976 0x10a430140f781da) (w 0x18cc343811f04f6 0x7b459f411f8376 0xcc07b8207002e 0xefc64683e483db))))) (q (q (q (q (w 0x6ec0f6420785fa 0x5c08f80f7002e 0x166401980f701da 0x5e076859501da) (w 0x1b0c0d385331abd 0x6d46c286750d76 0x1962076c0170cb2 0x47e09180f7802e)) (q (w 0x1c7404340ed81da 0xfba0f6c33f0706 0x342c2f34223888e 0x1114343868d0d16) (w 0x118c488822303b2 0x3dc07681ed0706 0x8b405b80f6845b 0x1941eb80bc816f))) (q (q (w 0x1c04128807900c6 0x2f1404b8cd508fe 0x9241ae8c6d0322 0x56c2338ad70186) (w 0x8b407b80b704d2 0x19423f406381da 0x31b40c883d9178a 0x3dc0ad835d08a6)) (q (w 0x18e116806300ae 0x1765ec805d0ce5 0x2a403780f504dd 0x2b8c28787ff0146) (w 0x2a8c22183a10c66 0xfc41008149088a 0xe8c00a809704a2 0x123401681850322)))) (q (q (q (w 0x174124835d18da 0xc1c01d80550d06 0x18c11680f702b6 0x15613480ed176e) (w 0x4fc03d8aa301e9 0x1943ef84ff15c6 0x12341ec8bc5002a 0x454229865118da)) (q (w 0x3dc0ad805500ae 0x312200ac0ed045a 0x1c0878b130226 0xf6202ac0170cb2) (w 0x56c02a887908a6 0x540878659045a 0x1562cb8015802e 0x17600a8597096d))) (q (q (w 0x2d8c07b81b50271 0x17407b839306ae 0x75415d405580aa 0x17402b839300aa) (w 0x5fa02ac01501ee 0x6d402a80330fa2 0x17600a859701ee 0x18e049884b0989)) (q (w 0x174031835f0e49 0x5407b81b503da 0x5608f80550e3a 0xcc322803701ed) (w 0x165400a80331712 0x3ec0804055802a 0xd5a02ec903036a 0x3dc02a839303fa)))))))) (q (q (q (q (q (q (q (w 0x18c2cc805c80c7 0x542ca80f7002a 0x524033822280bb 0x4fa031c015071e) (w 0x26e4085844d07da 0x1f6402b80930b72 0x118c2cc803b00c6 0x17402a80150532)) (q (w 0x5607b812301ee 0x3dc0da83090271 0x14cc0b74055802a 0x75202bc6c30d76) (w 0x361402b845f0126 0x3dc00a81b5096e 0x15625b805300aa 0x5c39085730e49))) (q (q (w 0x15602a80150612 0x6d400a8309028d 0x99c31e405580aa 0x5400b862f0fa2) (w 0x13940e740578066 0x17600a80170cc6 0x17602e801714b9 0x2b8447340638732)) (q (w 0x1c6c04982e71a6a 0x1b2c01b818a80cb 0x54032806309ca 0xde02b805d00aa) (w 0x5401b8bf700c5 0xcdc081813e806f 0x3242cc810b068a 0x24c4738053098a)))) (q (q (q (w 0x15401b89030e36 0x34da01bc05700ba 0x12dc01b80558126 0x12dc2e08d3480af) (w 0x1a1c07b80570d06 0xbe46d4862a80bb 0x1b0c6328363174a 0x1a0c079805d0d72)) (q (w 0x12dc234803b00ae 0x58202bc03701ee 0x3dc02b8037063a 0xec2e840578b36) (w 0x47400a405d8126 0x15c40b3825680c7 0xdc0da8057002a 0x1c92032c03b01ee))) (q (q (w 0x1940fd406f8faa 0x6d402b801500de 0x36a4547406581ee 0xdc234801505f2) (w 0x1a844a48535096e 0x15434187650076 0xdc02b80f700ca 0x132c30e4055896e)) (q (w 0x15e25b86851022 0x6d400a803b03a6 0x1542cc80f700aa 0x19418e817480cb) (w 0x18a032c055006e 0x166407b8065036a 0x64a031c69100aa 0x14d434181c30786))))) (q (q (q (q (w 0x18c02a84b7006e 0x28d455940558d22 0x23451c40639496 0x1d9c08785ed1566) (w 0x5943dd4065821e 0x1d9c01d817500ae 0x196425b8065021e 0x15e01b801700aa)) (q (w 0x15c35c80a70da9 0xec0ba8497002a 0x15400b865900ca 0x1942cc8037096e) (w 0x12dc02a80170cb2 0xc5c0da8226806f 0x5c32c8037002a 0x1942cc869100aa))) (q (q (w 0x5c25b80550cb2 0x15608d8688806f 0x15e00a8309176e 0x24c2032c4ad0029) (w 0xb9c4668827119e 0x83402480b080df 0xec339840105ce 0x5441a340798cea)) (q (w 0x18cc34387250d0a 0x15c03c803b176e 0x8da03cc0150612 0x3dc336868d0496) (w 0xaa43738a0680f7 0x1a1403d87a103be 0xec03c80370d0e 0xdc07b80790702)))) (q (q (q (w 0x35fa03cc0370b2e 0x131a03dcb13000e 0x125c01d868d0496 0x57a04bc07901ee) (w 0xec04b8461121e 0x1c01b80f700f6 0x1e601b859700f2 0x52015c02b0d11)) (q (w 0x50203dc07903ee 0x162c0df804103ba 0x1cc3034041829a 0x104342866d1202) (w 0x10042be827904ee 0x96c3438685097a 0x19b434686890d16 0xec00a8317176e))) (q (q (w 0x162a020c63300f2 0x5b456b80390296 0xdc00a84670f42 0x1a0a039c68b0cda) (w 0x17ec01c816d01c6 0x1ec039803b0d0a 0xdc00b866d0d16 0x11a400a8079062e)) (q (w 0x115454940418082 0x18ca039c7010642 0x10601b85970082 0x1ea04bc493092d) (w 0x1ee02084970a76 0x28e24b83170111 0x145401084770645 0x1dc2b0802d1b2e)))))) (q (q (q (q (q (w 0x1cc29383d71982 0x2c4c0878049004e 0xdc02082f304a2 0x1a14063826101ee) (w 0x1a2c03d80a30076 0x1e45db80150cda 0xdc2cb80410956 0x9e01b85950c66)) (q (w 0x12d41d483c5119d 0x14c0378513003e 0x24c24388e705ce 0x9c00a80f708be) (w 0x1cda00fc03700ae 0x179c4738a4b017e 0x14fc3418d0d0126 0x1a3434586870d12))) (q (q (w 0x3dc01380150cda 0x3da00fc065003e 0x174341402d8bba 0x9c00f802d0a76) (w 0xdc07b838101ee 0x314308401f803e 0x34342f38a4b02ca 0x19b4346868b0d0e)) (q (w 0x5400f80270076 0xdc2cb80370b2a 0x265a00fc1d7002b 0x16ac4ce402798b2) (w 0x1a1c3468027005b 0x1a1c5de8ba10d0a 0xde00a80278d02 0x2e84342836b063d)))) (q (q (q (w 0x2c6c5db83130d06 0x1a343408687177a 0x48c0154041992a 0x1cba015c01518f2) (w 0xeea029c5a30a42 0x8543018053006a 0x7740ed89a5075e 0x1e8434484bd10a2)) (q (w 0xcc015801f0a72 0x1a04343868b177a 0x3dc2b5868d0c66 0x7e00a80370cda) (w 0x7aa015c0370439 0xcc1b5831f01a2 0x5409186870d02 0xac29f86830f7e))) (q (q (w 0x2ef40918689045e 0x31e434686810d0e 0x7c07b8015006e 0x54020402b8c66) (w 0x15200fc02b003e 0x1964669824b0246 0xe22015c0170d1a 0xce482809301ae)) (q (w 0xca01bc08d0809 0x54049892302b6 0x16d41bd85e68067 0x10606b85b9008a) (w 0x1a2a029c0151805 0x1a14020805581f2 0xac3408bbd00a6 0x13c07b801f002a))))) (q (q (q (q (w 0x1a3400a802b192a 0x24c226402b8d0e 0x7c11780170cb2 0xdb2020c015177a) (w 0x104341853f176e 0x5c32c81230d12 0x542244041802a 0x15e43c8248809f)) (q (w 0x1a040498b4d1125 0x7c34087bf002a 0x17601580f7002a 0x222032c09304c5) (w 0x1a0c00a8041192a 0x182037cbb700ba 0x19c45258c171932 0x2ef402e813680c3))) (q (q (w 0x30402a405d802a 0x1bc020802b003e 0x2ef400b86590d02 0x19b200fc05d002a) (w 0xae00a868100c2 0x1a34029801f0d09 0x10606b8d8a803f 0x1184060842714d1)) (q (w 0x7e00f868680a7 0x17f427881bd08e5 0x179c4108489065e 0x5434086890d22) (w 0x196202ac6831206 0x17600a801700ca 0x11ba030c0d7083d 0x1a2c275830b093e)))) (q (q (q (w 0x1842f3832f00a2 0x1a2434888210912 0x17400a86e10d02 0x54370861880bb) (w 0x5437086c880c3 0x2cc458585e680df 0x1a0434486910912 0x2312039c0150d1a)) (q (w 0x13a03bc12b0822 0x13e00f85971b12 0x1c9203cc0f70246 0xce463c807b8466) (w 0x5425b80f702b6 0x28e00f8597009e 0x2cc434281750209 0x6451a40a79496))) (q (q (w 0x325404340a98f5a 0x1a2a043c0150146 0xdd434281750056 0x1e5c34885350d06) (w 0x21c03c84b701ee 0x7c2cb801f009e 0x179c69f868a803f 0x18a015c0150d02)) (q (w 0x12dc027c10f008a 0x18e00b801f0cb2 0x1a241e7870f1469 0x43c00a86811b1a) (w 0x5c00f8659092e 0x3a03cc4b700c6 0x12d426987dd052e 0x1464506819f0026))))))) (q (q (q (q (q (q (w 0x3e0258037083e 0x1c6c0078b3100c1 0x43c25b8079000e 0x3e00b801f0cb2) (w 0x1c38d807300dd 0x12dc0078013803e 0x144364400f80f2 0x1c6c00a86e1096e)) (q (w 0x15201bc01f000e 0x7c00380150dc2 0x1c6c02e806080a3 0xdc028801f000e) (w 0x3e0078079096e 0x3a01bc10f0151 0x3e25b80790026 0x107c0ad804b08a5))) (q (q (w 0x125c01e81748027 0x18c0098c951662 0x7c32c84b7001e 0x25a01ec015002e) (w 0x1c6400a8013192a 0x3c0318b31007a 0x12dc00b801f0cb2 0x19b405386808027)) (q (w 0x12dc0318013002a 0x36a46c64013801e 0x7c32c803d8bda 0x12e00984b7002e) (w 0x5c32c84b7006e 0x334c04b4037803e 0x48c00a8c95003e 0x14600b8659001e)))) (q (q (q (w 0x184c015807702e9 0xdc028801f0c06 0x3c009804b0246 0x1a3400b8659096e) (w 0x1b840448496801f 0x4e00f8bb7002a 0xae24b82c90d11 0x7c00785971625)) (q (w 0x52420b8bd4806f 0xfc42a7848503ce 0x1c00a815b0966 0xbcc12880370026) (w 0x3c00b801f0cb2 0x1a0426c80968097 0x7c00a868d176e 0x12c420d89c880a3))) (q (q (w 0xa40cc82e11982 0x5240d680531046 0x30423081591222 0x1c087801514d2) (w 0xbcc624805104a2 0x7c32c80370026 0x1a2a014c00f002e 0x1c2a7866d13da)) (q (w 0x1a2c25e804b002a 0x7c34680130052 0xa4345818903de 0x1a3402580150cda) (w 0xf2009c00f0b2e 0x165c00b8659009e 0x3e00f800f0026 0x165425b40138b32))))) (q (q (q (q (w 0x54676401f801e 0xa666989030e4a 0xde0ad8339003d 0xdc233803301dd) (w 0xa400f801501ee 0xac433484ec8053 0xce00a80170cb6 0x16ac0bc40378052)) (q (w 0x234020403d8d0e 0x13e04980408097 0x13c35185e10d0d 0xdc0258a4b0c3a) (w 0x36941294037803e 0x179c06b803d065a 0xcc00a86810d22 0x1a1c0148037003e))) (q (q (w 0x1e5c28286848067 0xa400a866d0f82 0xfc2fb40338066 0x3c2cc8032806f) (w 0x43c218801e8067 0x7c0d8800e807b 0x36946c6403d807a 0x196452580d70026)) (q (w 0x792009c01f002e 0xcc00386ab002a 0x216434340298052 0xa2019c0150d02) (w 0xca014c00f0b2a 0xaf449c40339496 0xfe00a80f70e4a 0x3dc01f82891b3d)))) (q (q (q (w 0x13c032871a809f 0x7c07b8029002a 0x146525801e809f 0x13c3a38d89007d) (w 0xca01fc00f0b32 0xdd434180cd1b4a 0xce00f802901ee 0x15c046813f0545)) (q (w 0x13e00f800f0462 0x1a4434385ab150d 0x208c174881880a7 0xcc02ac4611326) (w 0x294007803f0052 0xfc019804f002a 0x154672404f81ee 0xfc0148033009e))) (q (q (w 0x81c4a44033801e 0x15c6b98cf5011a 0xa400a86c902c6 0x7c07b800f007e) (w 0x1f640a4404f8066 0x209c49885b90992 0x3c2308a5511ae 0x1b2202ac01f0052)) (q (w 0x15460c40578066 0x54019804f00ae 0xdba019c0f7007e 0x7c07b802906ea) (w 0xef4342404f8066 0x14400a86810d0e 0x24c0354051809e 0x19c429a868b0d06)))))) (q (q (q (q (q (w 0x19b434086910d0a 0x144014801f002a 0xfc07b8033009e 0x4c014c00f0b32) (w 0x17b40258ab28027 0xa432c801f0026 0x4e0078599002e 0x5434881710d01)) (q (w 0xf40098747092e 0x165400785990052 0x4e12e800f801e 0x3a00ac239001d) (w 0x336412380179796 0xa61a5800e803f 0x3a019c1ff001d 0x65c007403d8406))) (q (q (w 0x12e0d0800e807f 0x3a027c0db001d 0x364007405181a6 0x15e06a800e80ab) (w 0x3a02ec0cf001d 0x9b400740618196 0x196138800e80c7 0x632037c273001d)) (q (w 0x81400740138026 0x1de0cd800e80e7 0x3a03cc27f001d 0x21140074087862a) (w 0x25e3c2800e8113 0x3a051c80d001d 0x267c00740a78952 0x2c64d6800e8153)))) (q (q (q (w 0x3a05bc343001d 0x249c00740bd9252 0x30e1a9800e8183 0x3a034c069001d) (w 0x86c00740c59006 0x326562800e818f 0x3a065ca7f001d 0x23b400740cd9186)) (q (w 0x3464a3800e819f 0x3a069c94f001d 0x255c00740d589a2 0x3661b2800e81af) (w 0x3a06dc97d001d 0xde400740e39316 0x3be531800e81db 0x3a079c729001d))) (q (q (w 0xe7c00740f592ea 0x3e64a9800e81ef 0x3a07dc9a1001d 0xf44007410190a6) (w 0x41647f800e8207 0x3a085c2cb001d 0x269c0074113913e 0x46e586800e822b)) (q (w 0x3a08ec1ab001d 0xbfc007411f87c2 0x4de0dc800e8257 0x3a005c00b001d) (w 0xf6c007414188ea 0x53630a800e828f 0x3a0a8cb99001d 0x10ac007415b93fa))))) (q (q (q (q (w 0x586219800e82bf 0x3a0b1c1a3001d 0x299c00741658456 0x5be58e800e82cf) (w 0x3a0b8c319001d 0x112c00741118222 0x5fe3b4800e82f3 0x3a0c4ca19001d)) (q (w 0x2e4007418b8432 0x2be057800e8173 0x3a0c6c59f001d 0x2b4007419388ba) (w 0x65e241800e815b 0x522007c059001d 0x1a60348059867a 0x2efa0ccc721177d))) (q (q (w 0xafc172419b8cba 0x1e407386d90292 0x1ea417789c1053a 0x26240268883012a) (w 0x374027836b00ca 0x5c231891b05da 0x66c06ec077003e 0x1b7c1f9419b802e)) (q (w 0x2adc3a2836107fa 0x1bec67482a10656 0x66c40f86ad1816 0xec06e86830cba) (w 0x159416240dd802e 0x37400b868b0e3a 0x3d44e280ba8337 0x95400283fd0136)))) (q (q (q (w 0x9d403c81491026 0x2c4c346805100ca 0x30403b822105e6 0x43c003868b0336) (w 0x5c231801f01ba 0x7e119827c800b 0x7c039857702d1 0x1411984630e3a)) (q (w 0x55409b40dd802e 0x8cc5df40f5849e 0x27743124155802e 0x1a340aa85390d3a) (w 0x1dc01d80f50226 0x10e20aac00501ba 0x18ec35d86950a72 0x5c119868d02aa))) (q (q (w 0x1cc08f41558076 0x44a0aac00502aa 0x312406e80f500ee 0x1b2a002c00502aa) (w 0x1d8c1da8645048a 0x3763908683070a 0x5c5268da7039d 0xb0405a860a82ab)) (q (w 0x1404073843701ba 0x22ac14e84250c66 0xfe41b0836906a2 0x74341809b017a) (w 0x5cc34880150506 0xd54061815d0792 0xf420c814903a2 0x1dc00b8155023e))))))))) (q (q (q (q (q (q (q (q (w 0x1205ec0050222 0xb3a05ec0bd0b2a 0x13c0cf810108ca 0x240c24c831a8187) (w 0x30c2ca8303023a 0x1ea06ec005017a 0x165448180c302a6 0x1cc06d852e81cf)) (q (w 0x30c23180e70b2a 0x13c05e800501ba 0x2f635b8bbe800b 0x64a061c7cf177d) (w 0x5409040db8032 0x270c2e940dd800a 0x1400a80dd12c2 0x1a1426b821281bb))) (q (q (w 0x1c32e800501cf 0x187c10940dd81ba 0x1406e86af034e 0x54390836c81bb) (w 0x3742ca80051356 0x1a0466d868881bb 0xc12088c6910cb2 0xe2c2cd415588ca)) (q (w 0x3740cf81550202 0x55424c807a82ab 0x3e20aec90301ba 0x1cc06688c90f06) (w 0x3740aa846302ba 0x2f42ca816082ab 0x4f407640bd88ca 0x165419f80bc81db)))) (q (q (q (w 0x11b205ec00502aa 0x1a3408e819f031a 0x1f5c3fd415d8b2a 0x3440c680bf04ea) (w 0x2241b080770202 0x1654002815d08c6 0x57606e8155017a 0x187405f82750b25)) (q (w 0x67c08580d1031a 0x51c4ad40d180e6 0x5241b081910202 0x118c35e80c10112) (w 0x140ae86af01a2 0x55405e811d01ea 0x174057400581ba 0x3d405e80051892))) (q (q (w 0x2aca002c0dd02aa 0x57c002402f805e 0x10341b483f6800b 0x21f406584628113) (w 0x2be002808906d6 0x842034c16700d1 0xd843928ce90542 0x54c05786830e42)) (q (w 0x145401480170076 0x1404481790f06 0x2be014801708c6 0x2f6232859902c1) (w 0x2bc35b8005177e 0x30600285990e42 0x2bc3e7819f0331 0x1e0c28b40d1833e))))) (q (q (q (q (w 0x142cc80d081bb 0x1c945ad8cf081a3 0x1c8431a81d10296 0x584346845b0d22) (w 0x116207ac0d1015e 0x2541e681350c52 0x1a02004c0091576 0x79c004868303e6)) (q (w 0x72c55481490826 0x58428980f5035e 0x59c0578005015a 0x304068806500de) (w 0x166405787210186 0x2f841aa4009800a 0x2be0278008815b 0x18a004c0db0011))) (q (q (w 0x2bc2f5406381ba 0x1c8400a800902a6 0x260af80050b2e 0x47200ac1b30d21) (w 0x240028303017a 0x165c6c484b8815f 0x2bc00286e1002e 0x7c057c0050b32)) (q (w 0x18e4648062803f 0x118c004801f00e6 0x142cc8077015e 0x1ba002c0050b2e) (w 0x20c4307400980ee 0x1c944238ce9103e 0x1f404d844f10e2 0x22440b83f9081e)))) (q (q (q (w 0x2e40fc85eb0b36 0x1e43f78009007a 0x21c16f8069003a 0x1dc03281af000a) (w 0x7e348823d0052 0x1a2c3468b290d01 0x104c0ec81e700fb 0x7c0a48157069e)) (q (w 0xa4004803d0172 0x1a12004c00500ee 0x7e34585e701ca 0x4a40fa86a30735) (w 0x1a0c04d83610f52 0x96414183fb07f2 0x2bc0708632815f 0x1e8c0f88087003a))) (q (q (w 0x106434881b700f2 0x1940b380690292 0xa42cc807707ba 0x29aa004c0050012) (w 0x21e30e872501fe 0xc8a057c3870009 0x544067841314fa 0x6468740bd8206)) (q (w 0x1a12060c355035e 0x1874057868301fe 0x2fc02786b700ba 0x13c00440af8012) (w 0x1adc158805e8187 0x21a02fc0af0186 0x14142868300ba 0x119c1588009017e)))))) (q (q (q (q (q (w 0x16ec061805f149a 0x17e158805f149a 0x2be02f838b0011 0x30e0fc86b71ab1) (w 0x17e02f83590011 0x33e03b83550011 0x17c52682b103d1 0x1cac2cd405f815e)) (q (w 0xf4053851708fa 0x3b409e865100b2 0x82c4238224814f 0x1c9405a81f914e2) (w 0x2b34341809b01b2 0x16422b8451148e 0x21941bf88610ca2 0x166c010801906e2))) (q (q (w 0x13c3e780cf09fe 0x2e403b8009014e 0x186a010c00500be 0x1405c8009009e) (w 0x8602f802105be 0x29e00284610159 0x2b600483590041 0xf4319811f003d)) (q (w 0x33c15680670292 0x84053859907ba 0x2403b805f000a 0x260028123015a) (w 0x199c330899d0cb5 0x17442388094803f 0x1a0c29d80868043 0x30405e40218042)))) (q (q (q (w 0x8202fc02900ee 0x13c35b805f08ce 0xa405f800500ba 0x17e29e86588043) (w 0xa4010804f0242 0xa60758b168043 0x22244e089af0601 0x1254145850f0ac2)) (q (w 0x3bc26783a100da 0x4400e806500f2 0x9a42cb804706b6 0x19e002806900de) (w 0xe9c14e85131309 0x1b64e080050166 0x11f415388cd0539 0x144d7830100da))) (q (q (w 0x2ec0fa822880db 0x342a1830f0aba 0xa5c00f82ab122a 0x2f7c1fc881907fa) (w 0x7a006c68303f2 0x1f3c3eb85bb0a86 0x1b4341809b001a 0x50c0db81d10296)) (q (w 0x19c09d82871552 0x11c00e801106b6 0x2e4004859704d2 0x1dc034806500de) (w 0x162006c021000a 0x1e407b40118032 0xc943a286868033 0x165c43281470c66))))) (q (q (q (q (w 0x15b200fc00d0012 0xf3c02781471302 0x165c008835503c6 0x3400280b90012) (w 0x8400f82df00ee 0x129422d83a0801b 0x19c00c81850292 0x8cc25e805d000a)) (q (w 0x88403a868b0d1a 0x8405c8009001a 0xa4341400d800a 0x3403b81668023) (w 0x51c13a87fa8033 0xf42cb804f012e 0x6406b80bf06c2 0x8405c8009001a))) (q (q (w 0x48c0048595000a 0x2ed4002c15f000a 0x5ac0d281e08013 0x1a22006c82f051e) (w 0x158c66c8005176a 0xba402584b48033 0x16842d68012803f 0x8629e84408027)) (q (w 0x1429e87c10881 0x11e1d786008053 0xec41f38a831301 0x5dc00240598802) (w 0xec35b405d8ac6 0x2dec37880a080cf 0x67415481c30b2a 0x6600c802900ba)))) (q (q (q (w 0x1bdc15980590d0d 0x22c5d9883d06c6 0x165401d85990d06 0x19c24e83030032) (w 0x1a1200cc02900ba 0x14f40ca402982f6 0x18cc0028019149a 0x6dc56a40198cb2)) (q (w 0x13c025801f00ca 0x56409b401f8152 0xfc0a44059849e 0x8ec03780c502b2) (w 0x1e5c0eb403f846a 0x1adc0138597000a 0x14e445d4027803e 0x44a02ec6890d02))) (q (q (w 0x16ac34289950046 0x1a1c4ce8d1107fa 0x17400c868100b2 0x1760138a4d000a) (w 0x293434087971175 0x176013800500ba 0x2b0c048847b0755 0x174346406587a6)) (q (w 0x1464a82a50b2e 0x16543198027149a 0x1762738440804f 0x12033c3290781) (w 0x1a04013879700ba 0x1eac00d8b00804f 0x9c154816d03be 0x641cc802680bb))))))) (q (q (q (q (q (q (w 0x108402485e680d3 0x5b4343868d075e 0x1a2419a85950386 0x9c03485390f42) (w 0x329407780b080db 0x1aa41b181b507d2 0x1afc01d86b50802 0x9c18b805d0b2e)) (q (w 0x164036800509b6 0xc2202ec5950032 0x14036805d0b2a 0x10840248d1a80bb) (w 0x1b0c4f781c3075e 0x14c468b818f0d56 0x12602e802700d2 0x6d40248467041d))) (q (q (w 0x12602e8019004e 0x4e2034c2e701f5 0x6401381b50092 0xebc633404980ba) (w 0x166429886ab0386 0x17400c83990076 0x1a2024c0270092 0x12409c406d88ca)) (q (w 0x6401381b500ba 0x9c0ce859a8093 0x14184831700ba 0x23ac4ac40758092) (w 0xec35a8363001e 0xc5c36a80750d52 0x17400c8027036a 0x1402484db0b0e)))) (q (q (q (w 0x12c56f87aa801f 0x9c00782a905ce 0x2bba00cc02700da 0x1b444ed81c30a3e) (w 0x9c00c846717ee 0x124270858700ba 0xb4c3a44019800a 0xffc2fc8ba10662)) (q (w 0x1ae45d283b10766 0x17418186c30bde 0x3c2cc800509c2 0x12400c803b0d06) (w 0x30c037406d804e 0x12d422d84f510ca 0x1b4173804b00d2 0x3c02485870076))) (q (q (w 0x16643ea406d804e 0x1a9c01d86b3195a 0x3c00c806d0da2 0x1402e804909c2) (w 0x1102007c633004e 0x1a0427384970a76 0x4da00cc005001e 0xec00c402784a2)) (q (w 0x14ec01280048093 0x12435b800f092e 0x130c1ff81ba804b 0x12400c825f000a) (w 0x1962007c00f004a 0x1542ab401989e6 0x8432c40258a76 0x12608a800e8043))))) (q (q (q (q (w 0x11408680990211 0x1b62b1837c80bb 0x1be35b801f1499 0x1c9203ac18b0d19) (w 0x194013406f80de 0x194064813e80cb 0x16e449b80450036 0x3c29d868300b2)) (q (w 0xe3200dc06f0042 0x1a9468c86bb0656 0x1bc29c801b0d3a 0x3c02b8021001e) (w 0x7244f487248037 0x1b402f800f0036 0x33343d083988043 0x15c010801b001e))) (q (q (w 0x15c08a401b801e 0x239c00581048043 0x325418b802100ae 0x6e00780050036) (w 0x43c084800701e5 0x8600d84c3001e 0x84012c025092d 0x1afa010c01b001e)) (q (w 0x136c0dd830905aa 0x6e002801b0042 0xac400781150635 0x6e00d859a8043) (w 0xbe0878bcd005d 0x8402cc5950035 0x16d43ed87f08043 0xfc019817105d2)))) (q (q (q (w 0x3c00b8093020e 0xce00782d70042 0x16540388165001d 0xcc35b80210036) (w 0x274c59c8d1a8067 0x1b0a01fca4d0e4a 0xff42ca803f0eda 0x740b8884304ea)) (q (w 0xfe04985b90082 0x1e843438a970d05 0x1fc046800b0d46 0x3cc011810d02de) (w 0x6c007803f149e 0x346a01fc0330042 0x293439289d3006e 0x1b0c0e086ae806f))) (q (q (w 0x11414f80370d2a 0x16e402c8093075a 0xcc01f800f000a 0x16410b40218042) (w 0xdf2010c0330042 0x119c0108005069a 0x29340c38049149a 0xb9c56f40338092)) (q (w 0x6c007804b1a6a 0x16540da8070806f 0x8400d800f0126 0x8400788e70066) (w 0x1f04010c00f00ae 0x1243454033800a 0xfe002802109c2 0x22ca01bc0370065)))))) (q (q (q (q (q (w 0xec35386b3195a 0xfc66680370faa 0x84270801b001e 0x3a00dc033000a) (w 0x363200dc01b00ae 0x4240248bcd008a 0x86007801b021e 0x140108a4d0329)) (q (w 0x8600d84970a76 0x1401087c10049 0x5fa010c01b001e 0x6c0108025821e) (w 0x166400f401b801e 0x27cc25a401f8036 0x12c08d801d02ce 0x7600780490b72))) (q (q (w 0x1407885991929 0x7600f801d0036 0x2c2cc86ab12d1 0x124049810513d2) (w 0x3c002801d1a66 0x115c69a400b8036 0x6c007800b02fe 0x762cb801a8017)) (q (w 0x2c60c8a4d0031 0x305c03e4019800a 0x21ec03880050b2a 0x640b28c19149a) (w 0x14007801b0016 0x119c1a6826a8033 0x7e00c800b000a 0x1a0c29d800b0635)))) (q (q (q (w 0x2c00281bb003e 0x86666800e803f 0x7c010801d042d 0xc5a00cc00b0032) (w 0x1400580190b32 0x2e00780570036 0x1a242f385550d19 0x1aa007c6830d02)) (q (w 0x118415a4019812a 0x1c7c341800b000a 0x19644d986888037 0x46200ec6030c66) (w 0x7e3438603177a 0x2c00c86830c66 0xc40eb40218b2a 0x2c00286590d22))) (q (q (w 0x84351801a8067 0x86005801903ea 0x62442783e31529 0x88408b80510822) (w 0x2c0ba8461021e 0x211c38f8032806f 0x640fa80210b2e 0x150400e40198016)) (q (w 0x13200ec6590d12 0x694009402180a2 0x8fc0a785590526 0x2c6c344801d0486) (w 0x31ec31986590c06 0x128432f4013800a 0x127400c8012803b 0x12c458a81488027))))) (q (q (q (q (w 0x3e40258159043e 0x118406680e301a6 0x56c34240198016 0x47427387250ace) (w 0x1efa019c0050016 0x1654341868d0502 0x1a240198d890a7e 0x64005811d0d0e)) (q (w 0x632019c2f30026 0x52c14381c5030a 0x34c07c81450286 0x2c08e84e7016e) (w 0x2c0ad403f800a 0x148c2b386850083 0xcc2cc868d0d12 0x3622022c0130032))) (q (q (w 0xcc00c80450b2e 0x1b6434240138026 0xe5c4bb829f075e 0xce00580050d36) (w 0xcc022c5951779 0x1594392879b0eba 0x4c34586871832 0x1434086331636)) (q (w 0x15940eb404985e6 0x16600280130d16 0x82024c0490e12 0x35ec30e868507fa) (w 0x1a441df85e11292 0x1a2c0198bbd0b2a 0x10c00986870c06 0xbcc005811d000a)))) (q (q (q (w 0x290c00f40218092 0x8402c86830a6a 0x128c342401f8c66 0x2c132402188b6) (w 0x116c0c280628067 0xb4425e84a3094e 0x36240198685102a 0x474039868b0b2e)) (q (w 0x3064392801f0016 0x4c0248233000a 0x4cc2cb801e8067 0x8cc0028c190d06) (w 0x65a009c0130066 0x32a00fc00b0b2a 0xff4026403386d6 0x15462c804c8093))) (q (q (w 0x2c34687bf000e 0x165402cc0070d02 0x35ec02a804880bf 0xefc003800b161e) (w 0x180c009805f0d22 0x1c5430140498d0e 0x3634030805c80bf 0x11402f40619566)) (q (w 0x124341801300c2 0x2ac03d40458d0e 0x2140228691002a 0x1a1c02486830eba) (w 0x180c00287c10016 0x1262cb80458cb2 0x17e03a80570211 0x1a240a7817d0262)))))))) (q (q (q (q (q (q (w 0x2c002803302ea 0x1a0c0cb80148067 0x1a04009800b0066 0x166402480450cb2) (w 0x1e6c1044015808a 0x166400a868b0092 0x5940094015808a 0x4140094033802a)) (q (w 0x116005801500e6 0x8c4ce83fd1085 0x1cc02a816f005e 0x840b140238016) (w 0x1a34022868b0046 0x5434080130016 0x862ca86870066 0x8e11981650351))) (q (q (w 0x4c0108691008a 0x8600a80050f82 0x8c00580730209 0x5401085970d22) (w 0x4e00980050f82 0x2a5a00ac00b032d 0xba407d402180aa 0x24ba011c00b08c2)) (q (w 0xf40a484910796 0x11840a68023131a 0xc400402f8016 0x1d7404183b70d0a) (w 0x18cc301868d0d0e 0x4740fa8683000a 0xce00580130606 0x196434484bf0d21)))) (q (q (q (w 0xec3e7403d8c06 0x4743cd80458e4a 0x17d432c40498606 0x2c0098303023a) (w 0x1a2c270804880c3 0x126002800b0026 0x70c14a83af11c9 0x2c009833503be)) (q (w 0x19601d801280c7 0x18c03281750065 0xc5c2f540338016 0x18c03280110066) (w 0x4c181811d000a 0x182019c5950016 0xc2403280331356 0xce2ca8033000a))) (q (q (w 0xcc002833b0091 0x4c0058303023a 0x47401886588093 0x2cca018c00b0606) (w 0x136c345868d0156 0x1a0c018872509c2 0x1a4442380050092 0x196404080330f36)) (q (w 0x2c0098303023a 0x2ea2018c6330c06 0xa4434440498006 0x19643cd80810062) (w 0x211c00286330c06 0x4c181811d0066 0x118403440318016 0x17ac00580130067))))) (q (q (q (q (w 0x13841ca406180ca 0x1401b80638d16 0xc0c08e80070e3e 0xbcc2cb800b0026) (w 0x125c002803d0062 0x2c0098303023a 0x1e01882f30b2e 0x1a1c0428021161d)) (q (w 0x19642a186030fc2 0x1a0c2cb8303023a 0x2c00980070392 0xc600580328043) (w 0x47432c879900c1 0x4c010800b0606 0x4c00280310376 0x2c02a80488043))) (q (q (w 0x1a242a084cd0067 0x15040734037800a 0x47401ec6590d12 0x84032800b0606) (w 0x112024c0130b2a 0x4c181811d0e42 0x1a2427280490016 0x12e2022c0050042)) (q (w 0x11400284e50066 0x12439080070d12 0x4c181811d0042 0x15c47340218016) (w 0x1c01280208067 0x7432d40078026 0x7601686808027 0x1a32010c4150311)))) (q (q (q (w 0xed400d401d803a 0x5e01180168037 0x1a14004c5670011 0x5c25c40258d12) (w 0x5400b803c805b 0x963908024807b 0x5140a1818d050d 0x94407c83670096)) (q (w 0x2c0398007000a 0xf42cd80458032 0x1a146a68212807b 0x1a146a680088093) (w 0x165401e40098d12 0x12442f98a4080c3 0x10bc28d814903f2 0x1ac03f8b8f074a))) (q (q (w 0x2c230814d000a 0x303400d8da080cb 0x6e3418061002e 0x22c00d88bb153d) (w 0x5c00280650d06 0x140098061007a 0x24ec07d4013802e 0x161c3ac8b8f053e)) (q (w 0x118403080050026 0x2c23080690016 0x4c00b80088027 0x165458340098c66) (w 0x26004803d0032 0x5d401240138b2e 0x4c004800b002e 0xf3404888928027)))))) (q (q (q (q (q (w 0x18b439288211356 0x31c22d86911b12 0x16640038043007e 0x2c08e84e70606) (w 0x5e0228019000a 0x5c3e880410981 0x4742738019008a 0x2c00280090026)) (q (w 0x2ef458d84348013 0x4e34384970d02 0xfaa00bc01f0b35 0x1a141ff84970f82) (w 0x7c34880170046 0x5e0048b13000a 0x143408b1b1ad1 0x663448687092e))) (q (q (w 0x2c00180511751 0xc4d585228007 0x125c2a182210032 0x2432c80170d12) (w 0x4a00cc1830016 0x88411389ab0006 0x1400484e50016 0x2408884968007)) (q (w 0x90401c800c8027 0x172c14f896b0642 0xc2748013068a 0x53c00c8691076a) (w 0x1434380170d12 0x125c32c8b1300b6 0x632001c6330012 0xa006c00b0096)))) (q (q (q (w 0x24110800d0b2e 0x10d434440138016 0x2d843768681160a 0xc4416182b9064a) (w 0x2241ea82e3053a 0x10440288021132a 0xc24b810f000a 0x241108007001a)) (q (w 0xbd409240178016 0x1a44505814f0912 0x2c002868d0d12 0x11ac24b8007013a) (w 0x1274002801702ea 0x166421d865901be 0x24110800d0006 0xe31980130016))) (q (q (w 0x159400e81cd038d 0xc34584e1000e 0x132004c595000a 0x36028800b0a06) (w 0x4e002800300c5 0x1a1c004800d0eba 0x246a680128013 0x361b980048013)) (q (w 0x5e00381cd01d1 0x100400b8011024d 0x2400286870d0a 0x2fdc02440118b2a) (w 0xc0048011000a 0x4601d86808013 0x36005836b001a 0x1a0c1da89a50021))))) (q (q (q (q (w 0x1a440028317001a 0x186a006c6870d1a 0xc00283170012 0x360018009001a) (w 0x292008c71f0329 0x8cc3cd80050006 0x1bc200bc0030012 0x2c00b81c3052a)) (q (w 0x141198011000e 0x7a200bc0090006 0x6600180170f9e 0x70c15483c70e09) (w 0x3600680070032 0x319c01a837700cd 0xb4420083e7061a 0x1c04e80050086))) (q (q (w 0x6629b85870722 0x643ac88fb0385 0x1e745fe8ce10802 0x5c3e78009001a) (w 0x2400280110006 0x196400180170f9e 0x343908012801b 0x402004c6330012)) (q (w 0x52c1498185009e 0x10c2738007004e 0x36005811d000a 0x1c04885790145) (w 0xdbc008c00b00e6 0x139c1198725001a 0x36002800b023a 0x1f5c5aa80eb0d05)))) (q (q (w 0x56413a80ef0b2a 0x9c4ae80f9007e 0x10c039800704a2 0x1408e84e70e4a) (w 0x24005800d0466 0x24402340178006 0xdbc4a482d10802 0x8cc343868b0d0a)) (w 0x1c392800d002e 0x47427380030466 0x18cc002800b0012 0x13)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1974481),(1,1925278),(2,46),(3,152),(4,15033679904),(5,115),(7,8855473100956449767471),(8,128657559052471),(9,1294454),(10,16108052711),(20,1117015867520639008),(21,1035894989806493729),(22,15771549806),(23,9150670557278254055630),(24,15772475599),(25,13892837526),(27,8855495627750746873911),(29,1794255),(41,1117015863359889440),(42,14698143899),(43,1302683),(44,1080982121894633569),(46,963870386486984849),(47,16107438239),(49,15704440879),(53,1058472920454709362),(61,15704440942),(62,1080992567254974512),(79,594281949503941168046447452208),(106,9150639004040094359666),(119,12684951709),(124,12617965682),(126,8634058127227139080218),(142,12281856078),(149,1121523313090568306),(160,100615649935474),(191,13892845727),(192,64878367432783),(202,128651048697903),(231,1117019163639890030),(272,86871888511009),(281,1917051),(373,542264286422499911977577144352),(388,131956831281199),(559,1058472370632253599),(587,704545),(767,9187514494833447780466),(885,15101247607),(912,136354878374007),(914,8188248174),(972,16643973175),(973,16644489335),(999,15705260155),(1013,986375740105891990),(1206,126457663250569),(1266,127008023118031),(1274,986406526565662834),(1512,65289816399338940839149704),(1531,128658296397871),(1547,131951059410991),(1597,126457662529583),(1670,508965588274896913),(1736,118208171581593)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2568065 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (w 0x4a006c0030465 0x2424b86590a86 0x4ac12680d48027 0x3e200bc0070016) (w 0x5c01540198016 0x140098233023a 0x5e004800b0006 0x4c00b80ef0031)) (q (w 0x2600580090442 0x1e6c0ca40138b2e 0x4c0068003000a 0x1c943758008801b) (w 0x47427380030466 0x4e002800b001a 0x5041d480bf01f9 0x4c1e680910022))) (q (q (w 0xc1198009000e 0x2c006811d0606 0xbc047806a8007 0x1c00580310b36) (w 0x23c4fa40098006 0x17a006c0070016 0x34342f38011825a 0x14343868b0d1a)) (q (w 0x4e00a8003000e 0x1a0200ac05700b9 0x3434289e50302 0x1a2c00086590f32) (w 0x600185950012 0xed402a82eb0fd5 0x4341802900a6 0x1e6400386870d22)))) (q (q (q (w 0x4c00185950cb2 0x43c02f80028003 0x18a006c5950002 0x19642a1800d0012) (w 0x60028001092e 0x17fc1d5896d17a1 0x2c0478d9107a6 0x5fc00a8007025a)) (q (w 0x260018007025a 0x1a1c01b8059001d 0x2400180050cb2 0x4400340098002) (w 0x242cd400d8006 0x3460b807d0013 0x27c392400f800a 0x2400083090f9e))) (q (q (w 0x26002800d182e 0x26004803b001d 0x242ca87210059 0x36000800518f6) (w 0x1ea007c5950011 0x31ec006800f0e42 0xca006c001000a 0x422f8007011e)) (q (w 0x73a007c003001a 0x2fdc01d87cf0b2a 0x4002800d001e 0x4bc02f40018012) (w 0x16640018001000e 0x15c0a040018002 0x2c0018001011a 0xe))))) (w 0x0 0x0 0x0 0x0))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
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
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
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
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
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
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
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
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1964 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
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
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2178 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2282 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2709 := (m.upC 52 0 [53, 60, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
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
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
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
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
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
  intro h32 h67 h69 h95 h96 h126 h128 h143
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := posOk (f:=f) (i:=69) ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mpr h69)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u143 := posOk (f:=f) (i:=143) ((endpointIff z 14 (by decide)).mpr h143)
  have u1 := Z1
  have u65 := Z2
  have u73 := (R u69 (R u65 Z28 65) 69)
  have u81 := (R u69 (R u65 Z29 65) 69)
  have u97 := (R u69 (R u65 Z30 65) 69)
  have u5 := (R u69 Z194 69)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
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
  have u190 := (R Z3878 u214 214)
  have u191 := (R Z3885 u214 214)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3987 u32 32) u96 96)
  have u33 := (R (R Z4065 u32 32) u96 96)
  have u50 := (R (R Z4071 u32 32) u96 96)
  have u114 := (R (R Z4072 u32 32) u96 96)
  have u62 := (R (R (R Z4078 u32 32) u96 96) u126 126)
  have u151 := (R Z3540 u211 211)
  have u155 := (R Z3575 u209 209)
  have u157 := (R Z3591 u207 207)
  have good : Claims4 f s2568065 := ⟨⟨⟨⟨⟨(R u1 Z9 1),Z1265,(R u62 Z2332 62),Z3924⟩,⟨Z518,(R (R Z1548 u96 96) u126 126),(R (R Z2642 u119 119) u123 123),(R (R Z4067 u32 32) u96 96)⟩,⟨Z752,Z1955,(R Z2908 u119 119),Z752⟩,⟨(R u82 Z1012 82),(R u98 Z2151 98),(R u63 Z3238 63),(R u82 Z1012 82)⟩⟩,⟨⟨(R u69 (R u65 Z238 65) 69),Z1337,(R Z2379 u126 126),Z3951⟩,⟨Z593,Z1763,Z2709,Z4114⟩,⟨Z792,(R (R Z2009 u111 111) u119 119),(R u62 Z2972 62),Z792⟩,⟨(R u69 Z1069 69),Z2200,Z3327,(R u69 Z1069 69)⟩⟩,⟨⟨Z317,Z1398,(R (R Z2458 u64 64) u176 176),Z3977⟩,⟨Z621,(R u98 Z1836 98),(R u62 Z2767 62),Z4138⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z2045,(R u63 Z3036 63),(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨(R Z1153 u151 151),Z2247,Z3639,(R Z1153 u151 151)⟩⟩,⟨⟨Z393,(R Z1471 u157 157),Z2525,Z4041⟩,⟨Z701,(R u69 Z1888 69),(R u63 Z2821 63),Z701⟩,⟨(R (R Z967 u67 67) u81 81),Z2064,(R Z3121 u123 123),(R (R Z967 u67 67) u81 81)⟩,⟨(R Z1208 u32 32),Z2275,Z3897,(R Z1208 u32 32)⟩⟩⟩,⟨⟨⟨Z187,(R (R Z1285 u73 73) u81 81),(R u62 Z2343 62),Z3930⟩,⟨Z530,(R u63 Z1566 63),Z2652,(R (R Z4073 u32 32) u96 96)⟩,⟨(R (R Z774 u95 95) u111 111),Z1970,(R Z2935 u185 185),(R (R Z774 u95 95) u111 111)⟩,⟨Z1038,(R u98 Z2160 98),(R u63 Z3242 63),Z1038⟩⟩,⟨⟨(R u69 Z276 69),(R Z1367 u155 155),(R u63 Z2388 63),Z3957⟩,⟨Z598,Z1789,(R Z2726 u181 181),Z4120⟩,⟨Z805,Z2016,Z2995,Z805⟩,⟨(R u82 Z1103 82),(R (R Z2219 u111 111) u123 123),Z3489,(R u82 Z1103 82)⟩⟩,⟨⟨(R u69 Z330 69),Z1423,Z2474,(R (R Z4019 u32 32) u96 96)⟩,⟨(R u69 Z646 69),(R u98 Z1840 98),Z2783,Z4155⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z2052,Z3087,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨Z1158,Z2254,Z3726,Z1158⟩⟩,⟨⟨Z401,Z1490,Z2594,Z4047⟩,⟨Z716,(R u69 Z1898 69),Z2859,Z716⟩,⟨(R u18 Z974 18),Z2096,(R u63 (R u62 Z3128 62) 63),(R u18 Z974 18)⟩,⟨Z1215,(R Z2299 u173 173),Z3906,Z1215⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z221 65) 69),(R u82 Z1319 82),Z2359,Z3936⟩,⟨Z548,(R u63 Z1572 63),Z2680,(R (R Z4077 u32 32) u96 96)⟩,⟨Z778,(R Z1984 u167 167),Z2948,Z778⟩,⟨(R u69 Z1052 69),Z2170,(R u63 Z3246 63),(R u69 Z1052 69)⟩⟩,⟨⟨(R u69 Z283 69),Z1381,(R u63 Z2396 63),Z3965⟩,⟨Z610,Z1799,(R (R Z2748 u119 119) u125 125),Z4127⟩,⟨Z812,Z2026,(R u63 Z3019 63),Z812⟩,⟨(R u82 Z1114 82),Z2224,Z3500,(R u82 Z1114 82)⟩⟩,⟨⟨(R u69 Z340 69),Z1430,(R u128 Z2478 128),Z4030⟩,⟨(R u69 Z653 69),Z1866,(R (R Z2804 u114 114) u126 126),Z4160⟩,⟨Z936,Z2056,(R (R Z3096 u64 64) u188 188),Z936⟩,⟨(R (R Z1177 u95 95) u119 119),Z2258,Z3799,(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨Z405,(R (R Z1497 u95 95) u125 125),(R Z2616 u179 179),Z4054⟩,⟨Z720,(R u98 Z1932 98),(R (R Z2884 u64 64) u184 184),Z720⟩,⟨(R u82 Z998 82),(R (R Z2115 u73 73) u97 97),(R u63 Z3138 63),(R u82 Z998 82)⟩,⟨(R Z1230 u96 96),Z2309,Z3912,(R Z1230 u96 96)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z231 65) 69),(R u82 Z1328 82),Z2370,Z3944⟩,⟨(R (R Z562 u67 67) u73 73),(R u98 Z1736 98),(R Z2696 u114 114),Z4109⟩,⟨Z784,Z1997,(R (R Z2961 u123 123) u125 125),Z784⟩,⟨(R u69 Z1059 69),(R Z2192 u171 171),(R u128 (R u127 Z3298 127) 128),(R u69 Z1059 69)⟩⟩,⟨⟨Z300,(R (R Z1392 u95 95) u123 123),(R u63 Z2402 63),Z3971⟩,⟨Z615,(R u98 Z1826 98),(R (R Z2752 u119 119) u125 125),Z4131⟩,⟨(R Z826 u96 96),Z2041,(R u63 Z3029 63),(R Z826 u96 96)⟩,⟨(R u82 Z1121 82),Z2233,Z3553,(R u82 Z1121 82)⟩⟩,⟨⟨(R Z351 u67 67),(R Z1442 u96 96),(R Z2483 u111 111),(R (R Z4035 u32 32) u96 96)⟩,⟨Z660,Z1881,(R u63 Z2814 63),Z660⟩,⟨Z952,Z2060,Z3113,Z952⟩,⟨Z1182,Z2267,Z3866,Z1182⟩⟩,⟨⟨Z501,(R u62 Z1509 62),Z2624,Z4060⟩,⟨Z724,(R u98 Z1943 98),Z2901,Z724⟩,⟨(R u82 Z1008 82),(R u34 Z2128 34),(R (R (R u62 Z3199 62) u64 64) u190 190),(R u82 Z1008 82)⟩,⟨Z1235,(R (R Z2326 u111 111) u125 125),Z3916,Z1235⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u5 5) u17 17) u33 33),Z1268,Z2333,(R (R Z3925 u32 32) u96 96)⟩,⟨Z519,(R (R Z1549 u96 96) u126 126),(R (R Z2645 u119 119) u123 123),(R (R Z4068 u32 32) u96 96)⟩,⟨Z755,Z1958,Z2912,Z755⟩,⟨Z1021,(R u98 Z2152 98),(R u63 Z3239 63),Z1021⟩⟩,⟨⟨(R u69 (R u65 Z239 65) 69),Z1341,(R Z2380 u126 126),Z3952⟩,⟨Z595,Z1777,(R Z2721 u181 181),Z4115⟩,⟨Z795,(R (R Z2010 u111 111) u119 119),(R u62 Z2977 62),Z795⟩,⟨(R Z1071 u81 81),Z2205,Z3328,(R Z1071 u81 81)⟩⟩,⟨⟨Z320,Z1402,(R (R Z2459 u64 64) u176 176),Z3978⟩,⟨Z622,(R u98 Z1837 98),(R u62 Z2768 62),Z4139⟩,⟨(R u82 Z906 82),Z2046,(R u63 Z3037 63),(R u82 Z906 82)⟩,⟨(R Z1154 u151 151),Z2250,Z3641,(R Z1154 u151 151)⟩⟩,⟨⟨Z398,(R Z1473 u157 157),(R (R (R Z2537 u81 81) u97 97) u114 114),Z4044⟩,⟨Z707,Z1892,(R u63 Z2823 63),Z707⟩,⟨(R (R Z969 u67 67) u81 81),Z2076,(R u63 (R u62 Z3125 62) 63),(R (R Z969 u67 67) u81 81)⟩,⟨Z1211,Z2276,Z3901,Z1211⟩⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),(R (R Z1286 u73 73) u81 81),(R u62 Z2345 62),Z3931⟩,⟨Z531,(R u63 Z1568 63),(R Z2671 u50 50),(R (R Z4074 u32 32) u96 96)⟩,⟨(R (R Z775 u95 95) u111 111),(R Z1979 u167 167),(R Z2938 u185 185),(R (R Z775 u95 95) u111 111)⟩,⟨(R (R Z1046 u5 5) u17 17),(R u98 Z2161 98),(R u63 Z3243 63),(R (R Z1046 u5 5) u17 17)⟩⟩,⟨⟨(R u69 Z277 69),Z1369,(R u63 Z2390 63),Z3959⟩,⟨Z599,(R (R Z1794 u67 67) u97 97),Z2733,Z4121⟩,⟨Z807,Z2019,Z3001,Z807⟩,⟨(R u82 Z1107 82),(R (R Z2221 u111 111) u123 123),Z3491,(R u82 Z1107 82)⟩⟩,⟨⟨Z334,Z1424,(R u128 Z2475 128),Z4025⟩,⟨Z647,(R u98 Z1841 98),Z2795,Z4156⟩,⟨Z917,Z2053,(R (R Z3092 u64 64) u188 188),Z917⟩,⟨Z1161,Z2255,Z3756,Z1161⟩⟩,⟨⟨Z402,(R Z1494 u95 95),Z2595,Z4048⟩,⟨Z717,(R Z1899 u97 97),(R (R Z2880 u64 64) u184 184),Z717⟩,⟨(R u18 Z981 18),Z2102,(R u63 Z3135 63),(R u18 Z981 18)⟩,⟨Z1218,(R Z2300 u173 173),Z3907,Z1218⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z225 65) 69),(R u82 Z1322 82),Z2362,Z3937⟩,⟨Z557,(R u63 Z1573 63),Z2681,Z4104⟩,⟨Z779,Z1985,Z2958,Z779⟩,⟨Z1053,Z2173,(R (R (R u63 Z3247 63) u64 64) u191 191),Z1053⟩⟩,⟨⟨Z287,(R (R Z1389 u95 95) u123 123),(R u63 Z2398 63),(R (R Z3966 u32 32) u96 96)⟩,⟨Z612,(R u34 Z1801 34),(R Z2749 u119 119),Z4128⟩,⟨Z814,Z2031,(R u63 Z3023 63),Z814⟩,⟨(R u82 Z1115 82),Z2228,Z3517,(R u82 Z1115 82)⟩⟩,⟨⟨(R u69 Z341 69),Z1436,Z2479,Z4031⟩,⟨Z654,(R (R Z1875 u5 5) u33 33),(R (R Z2805 u114 114) u126 126),Z4162⟩,⟨(R Z941 u17 17),Z2057,(R u128 Z3108 128),(R Z941 u17 17)⟩,⟨(R (R Z1179 u95 95) u119 119),Z2259,Z3800,(R (R Z1179 u95 95) u119 119)⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z1499 u95 95) u125 125),(R Z2619 u179 179),Z4055⟩,⟨Z721,(R u98 Z1936 98),Z2898,Z721⟩,⟨(R u82 Z999 82),(R (R Z2116 u73 73) u97 97),(R u63 Z3139 63),(R u82 Z999 82)⟩,⟨(R Z1232 u96 96),(R (R Z2323 u111 111) u125 125),Z3913,(R Z1232 u96 96)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z232 65) 69),(R u82 Z1329 82),(R Z2376 u126 126),Z3945⟩,⟨(R (R Z564 u67 67) u73 73),(R u98 Z1739 98),(R Z2699 u114 114),Z4110⟩,⟨Z786,(R (R Z2005 u111 111) u119 119),(R (R Z2964 u123 123) u125 125),Z786⟩,⟨(R u69 Z1063 69),(R Z2193 u171 171),(R u128 (R (R Z3316 u96 96) u126 126) 128),(R u69 Z1063 69)⟩⟩,⟨⟨Z308,(R (R Z1393 u95 95) u123 123),Z2435,Z3972⟩,⟨Z616,(R u98 Z1827 98),Z2753,Z4135⟩,⟨(R Z827 u96 96),Z2042,(R u63 Z3030 63),(R Z827 u96 96)⟩,⟨Z1129,Z2236,Z3613,Z1129⟩⟩,⟨⟨Z353,(R Z1446 u96 96),Z2488,Z4038⟩,⟨(R u69 Z664 69),(R u69 Z1882 69),(R u63 Z2815 63),(R u69 Z664 69)⟩,⟨Z961,Z2061,(R u128 Z3114 128),Z961⟩,⟨Z1186,Z2269,Z3868,Z1186⟩⟩,⟨⟨(R (R Z509 u66 66) u73 73),(R u62 Z1510 62),Z2630,Z4061⟩,⟨Z725,(R u98 Z1948 98),(R u128 Z2902 128),Z725⟩,⟨(R u82 Z1009 82),(R u34 Z2131 34),(R (R (R u62 Z3200 62) u64 64) u190 190),(R u82 Z1009 82)⟩,⟨Z1248,(R (R Z2328 u111 111) u125 125),Z3918,Z1248⟩⟩⟩⟩,⟨⟨⟨⟨Z184,Z1274,(R u62 Z2339 62),Z3928⟩,⟨Z522,(R (R Z1550 u96 96) u126 126),(R (R Z2646 u119 119) u123 123),(R (R Z4069 u32 32) u96 96)⟩,⟨(R Z772 u111 111),Z1961,(R Z2933 u185 185),(R Z772 u111 111)⟩,⟨Z1023,(R u98 Z2154 98),(R u63 Z3240 63),Z1023⟩⟩,⟨⟨(R u69 Z244 69),(R Z1364 u155 155),(R Z2381 u126 126),Z3955⟩,⟨Z596,Z1778,(R Z2722 u181 181),Z4118⟩,⟨(R Z803 u32 32),Z2011,(R u62 Z2978 62),(R Z803 u32 32)⟩,⟨(R u18 Z1077 18),Z2211,Z3469,(R u18 Z1077 18)⟩⟩,⟨⟨(R u69 Z328 69),Z1403,(R (R Z2460 u64 64) u176 176),Z3979⟩,⟨Z628,(R u98 Z1838 98),(R Z2776 u50 50),Z4153⟩,⟨(R u82 Z907 82),Z2047,Z3071,(R u82 Z907 82)⟩,⟨(R Z1155 u151 151),Z2252,Z3661,(R Z1155 u151 151)⟩⟩,⟨⟨Z399,Z1478,(R (R (R Z2538 u81 81) u97 97) u114 114),Z4045⟩,⟨Z712,(R u69 Z1893 69),(R u63 Z2824 63),Z712⟩,⟨Z970,Z2091,(R u63 (R u62 Z3126 62) 63),Z970⟩,⟨Z1212,Z2282,Z3902,Z1212⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),(R u18 Z1293 18),Z2356,Z3934⟩,⟨Z544,(R u63 Z1569 63),Z2678,(R (R Z4075 u32 32) u96 96)⟩,⟨(R (R Z776 u95 95) u111 111),(R Z1982 u167 167),Z2946,(R (R Z776 u95 95) u111 111)⟩,⟨(R (R Z1048 u5 5) u17 17),(R u98 Z2163 98),(R u63 Z3244 63),(R (R Z1048 u5 5) u17 17)⟩⟩,⟨⟨(R u69 Z281 69),Z1370,(R u63 Z2392 63),Z3963⟩,⟨Z600,(R (R Z1795 u67 67) u97 97),Z2736,Z4122⟩,⟨Z808,Z2020,(R (R Z3016 u114 114) u126 126),Z808⟩,⟨(R u82 Z1109 82),(R (R Z2222 u111 111) u123 123),Z3495,(R u82 Z1109 82)⟩⟩,⟨⟨Z335,Z1428,Z2476,Z4028⟩,⟨Z648,Z1850,(R (R Z2800 u114 114) u126 126),Z4158⟩,⟨Z924,Z2054,(R (R Z3093 u64 64) u188 188),Z924⟩,⟨Z1167,Z2256,Z3765,Z1167⟩⟩,⟨⟨Z403,(R (R Z1495 u95 95) u125 125),Z2603,(R (R Z4050 u32 32) u96 96)⟩,⟨Z718,(R u34 Z1906 34),(R (R Z2881 u64 64) u184 184),Z718⟩,⟨(R u18 Z983 18),(R (R Z2112 u73 73) u97 97),(R u63 Z3136 63),(R u18 Z983 18)⟩,⟨Z1224,(R Z2302 u173 173),Z3908,Z1224⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z226 65) 69),(R u82 Z1323 82),Z2364,Z3938⟩,⟨(R (R Z559 u67 67) u73 73),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2682,Z4105⟩,⟨Z781,Z1988,(R (R Z2959 u123 123) u125 125),Z781⟩,⟨(R u69 Z1057 69),Z2178,(R u128 (R u127 Z3295 127) 128),(R u69 Z1057 69)⟩⟩,⟨⟨Z288,(R (R Z1390 u95 95) u123 123),(R u63 Z2399 63),Z3969⟩,⟨Z613,(R u34 Z1810 34),(R (R Z2750 u119 119) u125 125),Z4129⟩,⟨Z816,Z2039,(R u63 Z3024 63),Z816⟩,⟨(R u82 Z1119 82),Z2229,Z3521,(R u82 Z1119 82)⟩⟩,⟨⟨(R u69 Z342 69),Z1440,(R u128 Z2480 128),Z4032⟩,⟨(R u69 Z658 69),(R (R Z1877 u5 5) u33 33),(R u63 Z2808 63),Z4163⟩,⟨Z948,Z2058,(R u128 Z3109 128),Z948⟩,⟨(R (R Z1180 u95 95) u119 119),Z2262,Z3816,(R (R Z1180 u95 95) u119 119)⟩⟩,⟨⟨Z497,Z1500,(R Z2620 u179 179),Z4056⟩,⟨Z722,(R u98 Z1937 98),(R u128 Z2899 128),Z722⟩,⟨(R u82 Z1000 82),Z2117,(R u63 Z3140 63),(R u82 Z1000 82)⟩,⟨(R Z1233 u96 96),(R Z2324 u111 111),Z3914,(R Z1233 u96 96)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z233 65) 69),(R u82 Z1331 82),Z2377,(R (R Z3946 u32 32) u96 96)⟩,⟨Z565,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2700,Z4111⟩,⟨Z788,(R Z2006 u111 111),Z2965,Z788⟩,⟨Z1064,(R Z2195 u171 171),Z3317,Z1064⟩⟩,⟨⟨Z309,Z1394,Z2446,Z3975⟩,⟨Z617,(R u98 Z1828 98),(R u62 Z2755 62),Z4136⟩,⟨(R Z828 u96 96),Z2043,(R u63 Z3031 63),(R Z828 u96 96)⟩,⟨Z1135,Z2241,Z3632,Z1135⟩⟩,⟨⟨Z384,Z1447,Z2499,Z4039⟩,⟨(R Z667 u73 73),Z1886,(R u63 Z2817 63),(R Z667 u73 73)⟩,⟨(R (R Z964 u67 67) u81 81),Z2062,(R u128 Z3115 128),(R (R Z964 u67 67) u81 81)⟩,⟨Z1189,Z2270,Z3895,Z1189⟩⟩,⟨⟨(R (R Z510 u66 66) u73 73),Z1532,Z2636,Z4062⟩,⟨Z736,(R u98 Z1949 98),Z2904,Z736⟩,⟨(R u82 Z1010 82),(R u98 Z2145 98),(R (R (R u62 Z3201 62) u64 64) u190 190),(R u82 Z1010 82)⟩,⟨(R Z1259 u17 17),Z2329,Z3919,(R Z1259 u17 17)⟩⟩⟩⟩,⟨⟨⟨⟨Z185,(R (R Z1282 u73 73) u81 81),(R u62 Z2341 62),Z3929⟩,⟨Z525,(R (R Z1552 u96 96) u126 126),Z2647,(R (R Z4070 u32 32) u96 96)⟩,⟨(R (R Z773 u95 95) u111 111),Z1964,(R Z2934 u185 185),(R (R Z773 u95 95) u111 111)⟩,⟨Z1025,(R u98 Z2157 98),(R u63 Z3241 63),Z1025⟩⟩,⟨⟨(R u69 Z275 69),(R Z1366 u155 155),(R u63 Z2385 63),Z3956⟩,⟨Z597,Z1780,(R Z2724 u181 181),Z4119⟩,⟨Z804,Z2013,Z2994,Z804⟩,⟨(R u18 Z1087 18),(R (R Z2217 u111 111) u123 123),Z3488,(R u18 Z1087 18)⟩⟩,⟨⟨(R u69 Z329 69),Z1404,(R u128 Z2473 128),Z4017⟩,⟨Z634,(R u98 Z1839 98),Z2782,Z4154⟩,⟨(R u82 Z910 82),Z2051,Z3079,(R u82 Z910 82)⟩,⟨Z1156,Z2253,Z3670,Z1156⟩⟩,⟨⟨Z400,Z1479,(R (R (R Z2539 u81 81) u97 97) u114 114),Z4046⟩,⟨Z713,(R u69 Z1894 69),(R u63 Z2826 63),Z713⟩,⟨(R u18 Z971 18),Z2093,(R u63 (R u62 Z3127 62) 63),(R u18 Z971 18)⟩,⟨Z1214,(R Z2297 u173 173),(R (R Z3903 u32 32) u96 96),Z1214⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),(R u82 Z1316 82),Z2357,Z3935⟩,⟨Z545,(R u63 Z1571 63),Z2679,(R (R Z4076 u32 32) u96 96)⟩,⟨Z777,(R Z1983 u167 167),Z2947,Z777⟩,⟨Z1051,Z2166,(R u63 Z3245 63),Z1051⟩⟩,⟨⟨(R u69 Z282 69),Z1375,(R u63 Z2394 63),Z3964⟩,⟨Z606,(R (R Z1796 u67 67) u97 97),(R (R Z2747 u119 119) u125 125),Z4124⟩,⟨Z810,Z2021,(R (R Z3017 u114 114) u126 126),Z810⟩,⟨(R u82 Z1113 82),Z2223,Z3496,(R u82 Z1113 82)⟩⟩,⟨⟨Z336,Z1429,(R u128 Z2477 128),Z4029⟩,⟨(R u69 Z652 69),Z1852,(R (R Z2801 u114 114) u126 126),Z4159⟩,⟨Z935,Z2055,(R (R Z3094 u64 64) u188 188),Z935⟩,⟨(R Z1176 u95 95),Z2257,Z3794,(R Z1176 u95 95)⟩⟩,⟨⟨Z404,(R (R Z1496 u95 95) u125 125),(R Z2615 u179 179),Z4053⟩,⟨Z719,(R u34 Z1910 34),(R (R Z2883 u64 64) u184 184),Z719⟩,⟨(R u82 Z997 82),(R (R Z2114 u73 73) u97 97),(R u63 Z3137 63),(R u82 Z997 82)⟩,⟨Z1227,Z2307,Z3909,Z1227⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z227 65) 69),(R u82 Z1325 82),Z2368,Z3940⟩,⟨(R (R Z560 u67 67) u73 73),(R u98 Z1735 98),Z2693,Z4108⟩,⟨Z782,Z1991,(R (R Z2960 u123 123) u125 125),Z782⟩,⟨Z1058,(R Z2191 u171 171),(R u128 (R u127 Z3296 127) 128),Z1058⟩⟩,⟨⟨(R Z299 u66 66),(R Z1391 u123 123),(R u63 Z2401 63),Z3970⟩,⟨Z614,(R u34 Z1813 34),(R Z2751 u125 125),Z4130⟩,⟨Z821,Z2040,(R u63 Z3025 63),Z821⟩,⟨(R u82 Z1120 82),Z2230,Z3547,(R u82 Z1120 82)⟩⟩,⟨⟨Z346,(R Z1441 u96 96),(R u128 Z2481 128),Z4034⟩,⟨(R u69 Z659 69),Z1880,(R u63 Z2811 63),Z4165⟩,⟨Z950,Z2059,(R u128 Z3110 128),Z950⟩,⟨(R (R Z1181 u95 95) u119 119),Z2265,Z3854,(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨Z498,(R u62 Z1507 62),Z2623,Z4059⟩,⟨Z723,(R u98 Z1942 98),(R u128 Z2900 128),Z723⟩,⟨(R u82 Z1007 82),(R u34 Z2119 34),(R (R (R u62 Z3198 62) u64 64) u190 190),(R u82 Z1007 82)⟩,⟨(R Z1234 u96 96),(R (R Z2325 u111 111) u125 125),Z3915,(R Z1234 u96 96)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z237 65) 69),(R u82 Z1332 82),(R Z2378 u126 126),Z3949⟩,⟨Z592,Z1746,Z2706,Z4112⟩,⟨Z790,(R (R Z2008 u111 111) u119 119),(R u62 Z2966 62),Z790⟩,⟨(R u69 Z1065 69),(R Z2196 u171 171),Z3325,(R u69 Z1065 69)⟩⟩,⟨⟨Z310,Z1397,(R (R Z2456 u64 64) u176 176),Z3976⟩,⟨Z618,(R u98 Z1829 98),Z2756,Z4137⟩,⟨(R Z829 u96 96),Z2044,(R u63 Z3035 63),(R Z829 u96 96)⟩,⟨(R Z1151 u151 151),Z2242,Z3633,(R Z1151 u151 151)⟩⟩,⟨⟨Z387,(R Z1470 u157 157),(R (R (R Z2513 u17 17) u33 33) u50 50),Z4040⟩,⟨Z671,(R u69 Z1887 69),(R u63 Z2820 63),Z671⟩,⟨(R (R Z966 u67 67) u81 81),Z2063,Z3117,(R (R Z966 u67 67) u81 81)⟩,⟨Z1192,Z2271,Z3896,Z1192⟩⟩,⟨⟨Z512,Z1534,(R (R Z2641 u119 119) u123 123),Z4063⟩,⟨Z751,(R u98 Z1950 98),(R u128 Z2905 128),Z751⟩,⟨(R u82 Z1011 82),(R u98 Z2148 98),(R u63 Z3237 63),(R u82 Z1011 82)⟩,⟨Z1262,Z2331,Z3923,Z1262⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
