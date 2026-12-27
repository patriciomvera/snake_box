import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1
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
private def s1702069 : Store4 := (node (node (node (node (node (lf 1204359) (lf 9664380944) (lf 1204359) (lf 1204359)) (node (lf 127005875364007) (lf 126456722931776) (lf 127005875364007) (lf 127005875364007)) (lf 139101174472891) (lf 53332488618016)) (node (node (lf 13624270987) (lf 105563585773596) (lf 13624270987) (lf 13624270987)) (lf 1548465) (lf 106115557171361) (lf 131957033582792)) (node (node (lf 100615582834835) (lf 100067235512366) (lf 100615582834835) (lf 100615582834835)) (lf 16174817457) (lf 14564270279) (lf 2007157)) (node (node (lf 53328528793625) (lf 12214599734) (lf 53328528793625) (lf 53328528793625)) (lf 136901614297241) (lf 16443416787) (lf 136904768684216))) (node (node (node (lf 106662426919046) (lf 10200793112) (lf 106662426919046) (lf 106662426919046)) (node (lf 12550791339) (lf 138551351017536) (lf 12550791339) (lf 12550791339)) (lf 16980123837) (lf 133056343859394)) (node (node (lf 96216999387275) (lf 12482723870) (lf 96216999387275) (lf 96216999387275)) (lf 96768768688294) (lf 106115489988768) (lf 129758144512170)) (node (node (lf 100065692762246) (lf 11677646894) (lf 100065692762246) (lf 100065692762246)) (lf 133603213631667) (lf 1663051) (lf 138555110105330)) (node (node (lf 35736342732817) (lf 13087752250) (lf 35736342732817) (lf 35736342732817)) (lf 103916399648923) (lf 1777753) (lf 68726725247036))) (node (node (node (lf 11208351879) (lf 105563317338136) (lf 11208351879) (lf 11208351879)) (node (lf 102816082649227) (lf 16107044950) (lf 102816082649227) (lf 102816082649227)) (lf 532511) (lf 127558852821158)) (node (node (lf 7674638256168252850316) (lf 704542) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 1450033) (lf 1728707) (lf 16980484331)) (node (node (lf 12550643867) (lf 133052584837166) (lf 12550643867) (lf 12550643867)) (lf 100617327796375) (lf 43985767284750) (lf 66528238960728)) (node (node (lf 53328528744465) (lf 126456320278586) (lf 53328528744465) (lf 53328528744465)) (lf 103366643826842) (lf 66526963769369) (lf 139104060407996))) (node (node (node (lf 110510650499207) (lf 10469228572) (lf 110510650499207) (lf 110510650499207)) (node (lf 1450155) (lf 136355548954736) (lf 1450155) (lf 1450155)) (lf 450607) (lf 1908841)) (node (node (lf 14161207443) (lf 16107044894) (lf 14161207443) (lf 14161207443)) (lf 16174686383) (lf 116561924391106) (lf 132506990543024)) (node (node (lf 1318945) (lf 105565330604086) (lf 1318945) (lf 1318945)) (lf 100617260679318) (lf 62127843434513) (lf 136905641238745)) (node (node (lf 106113677861009) (lf 13087801408) (lf 106113677861009) (lf 106113677861009)) (lf 68723839311931) (lf 1810525) (lf 95667175669776)))) (node (node (node (node (lf 1597575) (lf 9664462864) (lf 1597575) (lf 1597575)) (node (lf 127005338427527) (lf 131954281152576) (lf 127005338427527) (lf 127005338427527)) (lf 12685107357) (lf 53332220182560)) (node (node (lf 11476885643) (lf 10469769244) (lf 11476885643) (lf 11476885643)) (lf 1941681) (lf 106115288670369) (lf 136355080093896)) (node (node (lf 100615582834823) (lf 102266258800686) (lf 100615582834823) (lf 100615582834823)) (lf 132504104607889) (lf 15638012103) (lf 68727597867123)) (node (node (lf 53328528793617) (lf 131953610063926) (lf 53328528793617) (lf 53328528793617)) (lf 136902151184537) (lf 16443449557) (lf 2072701))) (node (node (node (lf 9597689991) (lf 95667712540696) (lf 9597689991) (lf 9597689991)) (node (lf 15772016811) (lf 704590) (lf 15772016811) (lf 15772016811)) (lf 532539) (lf 133056612294850)) (node (node (lf 96216999387271) (lf 12885426206) (lf 96216999387271) (lf 96216999387271)) (lf 96768768688270) (lf 106115221553312) (lf 129758144315562)) (node (node (lf 1253401) (lf 11677728814) (lf 1253401) (lf 1253401)) (lf 133602945163411) (lf 15772246155) (lf 136355885498580)) (node (node (lf 53328528777233) (lf 12482887738) (lf 53328528777233) (lf 53328528777233)) (lf 102816351084699) (lf 66526963769431) (lf 139104664395965))) (node (node (node (lf 13355835527) (lf 10201251864) (lf 13355835527) (lf 13355835527)) (node (lf 129205167055019) (lf 16643981398) (lf 129205167055019) (lf 129205167055019)) (lf 483383) (lf 1044962122311188646)) (node (node (lf 7674638256168252833928) (lf 786462) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 62126769446929) (lf 1859779) (lf 16980517101)) (node (node (lf 12550627475) (lf 136351119769646) (lf 12550627475) (lf 12550627475)) (lf 101167352135846) (lf 1712209) (lf 66528238960696)) (node (node (lf 53330676293657) (lf 131953878499386) (lf 53330676293657) (lf 53330676293657)) (lf 103366643761306) (lf 1810587) (lf 83572547584016))) (node (node (node (lf 109961364447366) (lf 95667980976156) (lf 109961364447366) (lf 109961364447366)) (lf 1548459) (lf 450591) (lf 66528037642343)) (node (node (lf 12013756563) (lf 16241279006) (lf 12013756563) (lf 12013756563)) (lf 106114751783057) (lf 1630279) (lf 132506722107568)) (node (node (lf 35736342749213) (lf 13087719478) (lf 35736342749213) (lf 35736342749213)) (lf 1515577) (lf 62128917192721) (lf 136905641238713)) (node (node (lf 88521156264080) (lf 12885540928) (lf 88521156264080) (lf 88521156264080)) (lf 68723839311901) (lf 68725987057693) (lf 100065222246416)))) (node (node (node (node (lf 1597579) (lf 131951059927056) (lf 1597579) (lf 1597579)) (node (lf 127005875298439) (lf 133053792796736) (lf 127005875298439) (lf 127005875298439)) (lf 16980091067) (lf 1859683)) (node (node (lf 13624369291) (lf 11677319198) (lf 13624369291) (lf 13624369291)) (lf 1941693) (lf 106115490054320) (lf 136355549880520)) (node (node (lf 100065759912082) (lf 105564793733166) (lf 100065759912082) (lf 100065759912082)) (lf 1466419) (lf 15638077641) (lf 139104933028083)) (node (node (lf 53330676293663) (lf 138550679928886) (lf 53330676293663) (lf 53330676293663)) (lf 136351858475160) (lf 16443482325) (lf 68727262249020))) (node (node (node (lf 11208302727) (lf 100065759117336) (lf 11208302727) (lf 11208302727)) (node (lf 12550758539) (lf 16107044942) (lf 12550758539) (lf 12550758539)) (lf 532535) (lf 57181517660198)) (node (node (lf 79174434898054) (lf 1597470) (lf 79174434898054) (lf 79174434898054)) (lf 96768768655502) (lf 1630403) (lf 1941613)) (node (node (lf 7969822190145161576584) (lf 126455514972206) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 101717107957927) (lf 1053954476615417994) (lf 138554908754132)) (node (node (lf 53330676293661) (lf 12482953274) (lf 53330676293661) (lf 53330676293661)) (lf 846779546229620890) (lf 53332287348761) (lf 139104597409980))) (node (node (node (lf 11208417415) (lf 10201333784) (lf 11208417415) (lf 11208417415)) (node (lf 129205167022219) (lf 16107044960) (lf 129205167022219) (lf 129205167022219)) (lf 483375) (lf 127558852591782)) (node (node (lf 10403111059) (lf 15435874334) (lf 10403111059) (lf 10403111059)) (lf 12953460911) (lf 1745097) (lf 16980484301)) (node (node (lf 12550627467) (lf 138550143057966) (lf 12550627467) (lf 12550627467)) (lf 101167352135830) (lf 62128917192783) (lf 66528238829624)) (node (node (lf 106113677893785) (lf 136351925076026) (lf 106113677893785) (lf 106113677893785)) (lf 102816283967642) (lf 1728667) (lf 85771570872336))) (node (node (node (lf 10403045515) (lf 100066027552796) (lf 10403045515) (lf 10403045515)) (lf 1400973) (lf 385055) (lf 136905372803303)) (node (node (lf 1237015) (lf 16643981342) (lf 1237015) (lf 1237015)) (lf 132504104607919) (lf 56630687948871) (lf 63779392733234)) (node (node (lf 53328528793629) (lf 12214452278) (lf 53328528793629) (lf 53328528793629)) (lf 106115288719513) (lf 16309182611) (lf 136905574121656)) (node (node (lf 1368103) (lf 12885606464) (lf 1368103) (lf 1368103)) (lf 12953559227) (lf 53332488683600) (lf 105562780467216)))) (node (node (node (node (lf 1597587) (lf 85772107743256) (lf 1597587) (lf 1597587)) (node (lf 126456052375686) (lf 136352327729216) (lf 126456052375686) (lf 126456052375686)) (lf 12953559197) (lf 63229100089443)) (node (node (lf 1171471) (lf 12214255646) (lf 1171471) (lf 1171471)) (lf 792729753094504590) (lf 106115490054304) (lf 129758144512202)) (node (node (lf 100065759912070) (lf 11677581358) (lf 100065759912070) (lf 100065759912070)) (lf 102816619585683) (lf 15638143177) (lf 139104933028053)) (node (node (lf 53328528777241) (lf 105565599039546) (lf 53328528777241) (lf 53328528777241)) (lf 1531963) (lf 48384350666774) (lf 68727262117948))) (node (node (node (lf 10134610055) (lf 102264782405656) (lf 10134610055) (lf 10134610055)) (node (lf 15772115115) (lf 786518) (lf 15772115115) (lf 15772115115)) (lf 532527) (lf 57181517430822)) (node (node (lf 114909770817679) (lf 639006) (lf 114909770817679) (lf 114909770817679)) (lf 96218677297294) (lf 1663171) (lf 68727060930667)) (node (node (lf 102814874558603) (lf 131953073193006) (lf 102814874558603) (lf 102814874558603)) (lf 101717107859607) (lf 43985767317518) (lf 138555110105300)) (node (node (lf 35736342700049) (lf 12483035194) (lf 35736342700049) (lf 35736342700049)) (lf 103366643826858) (lf 66526426882073) (lf 139104597278908))) (node (node (node (lf 13355901063) (lf 136349643374616) (lf 13355901063) (lf 13355901063)) (node (lf 1053944579064422538) (lf 16643981408) (lf 1053944579064422538) (lf 1053944579064422538)) (lf 483359) (lf 127008761233574)) (node (node (lf 12013723795) (lf 15704342558) (lf 12013723795) (lf 12013723795)) (lf 11879702673) (lf 1745101) (lf 132506990739632)) (node (node (lf 121506840682651) (lf 102266795671606) (lf 121506840682651) (lf 121506840682651)) (lf 101167352037526) (lf 53331750412305) (lf 66527433523256)) (node (node (lf 106113677893777) (lf 138550948364346) (lf 106113677893777) (lf 106113677893777)) (lf 1548349) (lf 120960373571738) (lf 9663922192))) (node (node (node (lf 11476787339) (lf 102265050841116) (lf 11476787339) (lf 11476787339)) (lf 1941675) (lf 292766964886405152) (lf 136904835915977)) (node (node (lf 47830836387863) (lf 16912449566) (lf 47830836387863) (lf 47830836387863)) (lf 12953460881) (lf 109964519030918) (lf 134156727763122)) (node (node (lf 18144022437905) (lf 12214517814) (lf 18144022437905) (lf 18144022437905)) (lf 136902151184567) (lf 1089987672217763986) (lf 136905573990584)) (node (node (lf 100617059360903) (lf 12885688384) (lf 100617059360903) (lf 100617059360903)) (lf 106115557187741) (lf 53332488683552) (lf 9664315408)))))
set_option maxRecDepth 65536 in
private def p1702069 : Prog := (q (q (q (q (q (q (q (q (w 0x35a14dc093015d 0x75214ec04300fe 0x1c40c1429f82d6 0x46c11542a182b6) (w 0x66c0c7425984b2 0xa8e0cd81d6831f 0xa9604d809f03d9 0x22089c1130451)) (q (w 0x9a400442a784f2 0x49c050812a8553 0xab604080a88557 0xabe08581170455) (w 0x424158c0b50251 0xad600e80ae8567 0x3bc01d80cd0012 0x89a15bc08901e6))) (q (q (w 0x264077410d821a 0x6aa15cc0fd024a 0x2f409242bb8126 0x89408b8242857b) (w 0x47408a82288487 0x2040ca41158486 0x90e04080ae832b 0x43e115810f0449)) (q (w 0x43c088811d0489 0x4b40998196821f 0x8d40c78238848b 0x24415a80f2831f) (w 0x8ec0c38236856b 0x63e0c7823c857f 0x6e40db81450345 0x10406380d4828b)))) (q (q (q (w 0x940d5818a8347 0x5ac12942c1800a 0x70c0ea42498492 0x3c404d80f48587) (w 0x8fc0e1823c858b 0x3f404c8124858f 0x6bc0f44097812e 0x26c05080aa83d3)) (q (w 0x57e0b0815e8593 0x75a165c16503e1 0x66c0e942cd8332 0xb3e0e081d483a7) (w 0x3f407942d1837e 0xb560ad818285a7 0x75a16bc075024d 0xb660cd81d782e2))) (q (q (w 0xcc018800b0035 0x6e0ab81828017 0x5fa018c13d02cd 0x3fc16b42db82f6) (w 0xb7e08d824085bb 0x452170c03f02cd 0x35a171c10f0202 0x46c11242e581be)) (q (w 0xba60d081e085cf 0x742175c19b03a1 0xb7c11241d182de 0x90406f810e85bf) (w 0x37c0ef42e785ce 0x626099818885db 0x532096c12d027d 0x4c40af412f825e))))) (q (q (q (q (w 0x4fe11680088263 0x7c20a6c0230581 0x374105415f8202 0xbbe00880088583) (w 0x4a2178c1af03c9 0xb5a179c0c101fa 0x45412080ff01ba 0x6f216bc11b021e)) (q (w 0x52c0bb4185830a 0x50c0c8414b80aa 0x5540c14143832e 0xbde08281f085eb) (w 0x3ca17cc04f01e5 0x34a047c0fd011e 0x5ec0c042fb8192 0x30e061812a85fb))) (q (q (w 0x49217fc1550301 0x38c095430181be 0xbde0d882f681c7 0x7b2181c0c701b1) (w 0x3f409243058366 0x56c0358180860f 0xc2e03b81268613 0xc360dc80a50251)) (q (w 0x7e2187c1c1037d 0xb0c128431185aa 0xb0e084812484a3 0xbf2189c0a303d9) (w 0x3fc08a431582b6 0xc660b181cc862f 0x5ec0f3431b83ba 0xc7e06f82de863b)))) (q (q (q (w 0xc4602c80770621 0x7e2123c155048d 0xb5c10582a1017e 0xb0412041f9844a) (w 0x86a120c11b00c2 0x5fa160c17b062e 0x91c0c042d780b2 0x7040ef424780b2)) (q (w 0x91c12741e783ce 0x3ca123c24b0556 0x45409280510132 0x91c0bd821b062e) (w 0x5fa123c24b04aa 0x4a2112c2250482 0x5ec160821b03f2 0x6020fcc24f044a))) (q (q (w 0x922112c15b00e2 0xb7a0fcc1f905ce 0xb5c0fc424181ba 0x92612a824b048e) (w 0x9240bd83110435 0x92c12381f9049e 0xc7c12941f984aa 0x90410581f902e2)) (q (w 0x3ca0fcc24b048e 0xac056421b8122 0x3cc01d80ee848f 0x1ae03582188077) (w 0x22124c0b90289 0x20406b4037806e 0x7ae0f581cc8583 0xb5e0088013032d)))))) (q (q (q (q (q (w 0x7fa0c3c1870379 0x51c0d041ff82aa 0x47408c822685cf 0x6a405280f28233) (w 0xc5e08d82608623 0x4fa089c113044d 0x44113c01d00a6 0x22407980ab0152)) (q (w 0x2a400e82ee863f 0x96c04482ef8156 0xc7c07980530236 0xc8606e80fd0112) (w 0xc8406e81190481 0x46c08b82568483 0x904190c11304af 0xb7a120c0b501ba))) (q (q (w 0x37412081198232 0x3cc01d82ee8483 0x964088810c85bf 0x1a6034811e821b) (w 0x61416b81d30469 0x5940e542598386 0x8fc0f8832383da 0x324057823b04b2)) (q (w 0xadc077807f018a 0x8e411e822d01b6 0x26405080a30172 0x1a410c42598452) (w 0x2cc18f80f70206 0x2ce08282b680d3 0x3d20c6c2bf0319 0xa409f832580a6)))) (q (q (q (w 0x1fc055806903ee 0xc7a034c0890152 0x1a411c8145014a 0x9640548081019a) (w 0x8ac114808901b6 0x434070810f055e 0x61416b40698482 0xa0405780b304b3)) (q (w 0x38414380db03a6 0xa1413c80cd018a 0x43c04480ef0192 0x44408682af04ce) (w 0x2a2059c24100d2 0x33405981c10626 0x43c086808901de 0xabc034811104ce))) (q (q (w 0x2e417740b38482 0xec079828305af 0x22413c81050166 0x44408782af04ce) (w 0xada059c24100d2 0x74c14080af04b2 0xa140e182d70506 0x3cc06280c9019a)) (q (w 0xa1c13c80db01de 0xabc133808901c2 0x2cc144810d021e 0x2ce03481110482) (w 0x38605480cd01d9 0x99c044803b0165 0x444120810f055e 0x14c17740b380d2))))) (q (q (q (q (w 0x9e406680f501db 0x2cc05080a90222 0x1a408882670112 0x904157810f021a) (w 0x2ce0ab818080d3 0x9f2096c1430259 0xbda0e1c281027a 0x74e08281b10646)) (q (w 0x3ca0e5c2cb0395 0x722120c0890592 0x56c14641c98396 0x4f40a8415b82ae) (w 0xb540ff81828397 0x9660b6817e83ff 0x8e2140c3170465 0x752131c2630236))) (q (q (w 0x8ec0b88283858e 0x4a40864285847a 0x3c2144c10d01fa 0x2d4144405380a6) (w 0x2b2144c10d0232 0xdc146c00f002a 0xc7a15bc0d701a6 0x3b2165c0a50146)) (q (w 0x32407780f50142 0xb9c0ef40ed845a 0x4d417442e783ba 0xba617381cd02c6) (w 0x43a14fc29f0461 0x20415a42ef8172 0x406080812485ef 0x42408282af0451)))) (q (q (q (w 0xc5e0b582308627 0x8a20dec2bf0379 0x3ec07c821900a2 0xafe06f830681f3) (w 0xc8e13a816f041d 0x782193c0e70641 0x5bc10a432981be 0x5b414b432b82d6)) (q (w 0x84a10bc32b042e 0x85c149828f02e2 0x85e0b682308427 0xa3e08b82090466) (w 0xb0a0b7c16f0461 0x7c0544293816a 0x1a405a812a803f 0xb0e18b823c852f))) (q (q (w 0x3dc149831d047d 0x2d409243178382 0x8f417683170657 0x1d410c823102d6) (w 0x1a40b48233052e 0x45c1158113051e 0x42e07381150216 0x1d40fb83150431)) (q (w 0x2b2089c05900f2 0x224070401f803e 0x4cc0c540e1824a 0x62e0b281ea8267) (w 0x11a0f5c28904ad 0xc1a022c0450002 0x2940dc404781ca 0x95e0a9830c81cb))))))) (q (q (q (q (q (q (w 0x2a2147c10b05b5 0x55c1174297813e 0xa3c10c807703ee 0x45c11f825700b2) (w 0x6e40d981170466 0x51212bc2af02a6 0x2ac04f82c90602 0x72a0a2c0ad0102)) (q (w 0x4540a2802704ae 0x72e19382af01ce 0xb4094802f0371 0x2a400f809b013e) (w 0x8bc0e582350102 0x39c08a8117028a 0x45c1188327055e 0x27c16681b6828b))) (q (q (w 0x51403f81cb8152 0x45c06d823d0216 0x5160738327022a 0x29404d82ad0491) (w 0x29600780d68137 0x29409f8007056d 0x492003c0ad003e 0xabc19381450136)) (q (w 0x8ca0a2c0e7022a 0x45c12b810b0306 0x51406f812b00b2 0x8ca0a2c2af064e) (w 0x7040838219063a 0x454003808105ce 0x49407b814501ce 0x45c157832701be)))) (q (q (q (w 0x20417381c5047e 0x45415780df000e 0xc9c0a2811701ce 0x92600d81fc838b) (w 0x45212bc08105cd 0x42417440e781ce 0xc0407380070102 0x45c0e282af01be)) (q (w 0x8120e2c327028a 0x56e0c181ff02b6 0x50e0c881430349 0x4c0ca82cd0479) (w 0x22c09980cb0012 0x35c06c80db0286 0x7140a2810b022e 0x7c0548327048a))) (q (q (w 0x42c1684183815a 0x4cc0e28117047a 0xe406d81430116 0x3c01b800901a6) (w 0x2b4054801f0306 0x7140a28327048a 0x8f41518234806f 0x51408581170472)) (q (w 0x45c00380db038a 0x8ca003c327006e 0x4f40c7403782aa 0x71403e822f0462) (w 0xc9c0038081046a 0x1e0738117028a 0xabc00380b501cd 0xe60968196800f))))) (q (q (q (q (w 0xc7a073c2cd0329 0x1c11480bd0242 0x22416b80f28217 0xbca000c0030002) (w 0xc1c00382290216 0x42e05e80070452 0x38605e80fd01c1 0x9d406d80cf0395)) (q (w 0x2f40838301057a 0x104107826d02da 0x45e01a80e1000e 0x9ac040803104e1) (w 0xc6003802f015a 0x2f406780e50579 0x1ec01881b9052e 0x2f4137816d022e))) (q (q (w 0xd4070820f04da 0xc60038041007a 0x11403480fd0579 0x26a018c0310642) (w 0x4ac09481eb01be 0x224154403d817a 0x1c06780a9003e 0x9ba020c0bd051a)) (q (w 0x87c02c804585fa 0x39413b8153000e 0x1c07e8293020e 0xc402082bd017a) (w 0xc4024810b007a 0x42c01e80bd051a 0x5ec059825c8063 0x4041328075043a)))) (q (q (q (w 0x1e40fd826100d2 0x46c01e80590642 0x2020c0bd0216 0xc82000c32101fa) (w 0x7407940498112 0x2ac19080fd0642 0x11a04dc0bd0092 0xbc0dd8087033a)) (q (w 0x2a4055809b005a 0x42c01e80bd0092 0x600080410642 0x3f415e80cd01dd) (w 0x22400080bd0152 0x54c0038044805f 0x41c0728277043e 0x2f400382bd0526))) (q (q (w 0xbc085803d00b2 0x4f419182e0807b 0x9c41368007041e 0x1a4003826b000e) (w 0x42c040803d01be 0x9ba020c02f0002 0x27c0db819903ae 0xf406d8069041e)) (q (w 0x2a4017800704ea 0x10417280bd0082 0xafa000c0310002 0x45408c802f8182) (w 0xbcc08a40318002 0x47412a403d8002 0x5ac1194041847e 0x41838114808b)))))) (q (q (q (q (q (w 0xc3c14f40478182 0x32407880c902ea 0xc12024c23d01b6 0xa0c043c1b30392) (w 0x4540b880490476 0x46401e812101b6 0x824018823d0002 0x474119804700d2)) (q (w 0x3c40ba82d08093 0x94c0b880db0192 0x10412880690416 0xf409080db022a) (w 0x94c12581710232 0x4024820b0062 0xc12020c04700d2 0x92c0b88041059e))) (q (q (w 0x94c01e812101b6 0x4024820b0062 0xc1a000c04700d2 0x5840e64031816a) (w 0x86408d821c807b 0x7dc10b82d48083 0x413180590412 0x434140807500ee)) (q (w 0x97a023c3210512 0x7ec10682a102da 0x1d403b800104c6 0xa2408680410502) (w 0x46c02340498642 0xa02020c0410092 0x8ba020c04102f6 0xbfa023c25d0236)))) (q (q (q (w 0x98c190828900b2 0xa04020810d0002 0x38c1614041808e 0x3f40934047817e) (w 0x12602c806d0456 0x7a2023c113008d 0x5fc023822b01f6 0x8a418481f70092)) (q (w 0x6a2023c069000e 0x43c16580810312 0x940a681a680eb 0x1d4183808f0146) (w 0x8a404a80410192 0x82411b8069000e 0x43c089804c804b 0x9409f807f001a))) (q (q (w 0x1a40d1816901a2 0x1c11480410412 0x4c40b2814a801b 0x1c11481df039a) (w 0x4fc118816b047a 0x32400680d70086 0x1040d1816903c6 0x8dc003822900d2)) (q (w 0x361198209008e 0x4fc04a805501e9 0x68c00680d50086 0x11c11b80690082) (w 0x1c11482330412 0x34024817e801b 0x1a411980070452 0x1b40bf400d8412))))) (q (q (q (q (w 0x8f2012c0010456 0x1a4118816b03ce 0x3ec119802502d2 0x4fa012c0010456) (w 0x8e2023c1a3053a 0x36104800d004a 0x8a2012c10301e5 0x126034800705ba)) (q (w 0x13c08780910049 0x82402480070452 0x102024c00d0432 0x1a40038229008e) (w 0x43a023c0490412 0x3410c804705ba 0x1c114820900d2 0x41128238801b))) (q (q (w 0xc2c0fb4047821e 0x8a408780ff008e 0x9641184047800e 0x8cc10c80670093) (w 0x341198047001a 0x36c06f8284808f 0x1040f180c9008e 0x3411980070452)) (q (w 0x3f40774047821e 0x43c02380070452 0x1360e0831c808f 0x13e00380fd0451) (w 0xb6a03ac0c901dd 0x864033823102da 0x1c114810f01fe 0x104063805280ef)))) (q (q (q (w 0x8cc03b80070452 0x640054053801a 0x4fc0be81530066 0x5c40468099013a) (w 0x12c02080df047a 0x8a403881f700b2 0x86407f8127000e 0x1c114805900ce)) (q (w 0x5406a400b821e 0x12200cc0c905f6 0x3402380530016 0x8409f400b8466) (w 0x6241608243001e 0xb2c15d81a901da 0x3600382290126 0x5240cb82bb0265))) (q (q (w 0x9c0a8814f0276 0x22405480af0146 0x401b8238804f 0x2dc04480a88067) (w 0xde040815903ee 0x8e40ce80b90375 0x54c019810f006e 0x1d401380070452)) (q (w 0x22404080a90142 0x9e11780070452 0x7c2019c0f9023d 0x1bc019823f02e6) (w 0x35c06d80690412 0x8ac00e802d001e 0x22405780f303ee 0x16416a82328067)))))))) (q (q (q (q (q (q (q (w 0x2fc09381f7006f 0x1c11480fd057e 0x417681690472 0xde0b48036808f) (w 0x7da024c00105dd 0x43c05f8127006e 0x12411c81a1004e 0x4940ef81470142)) (q (w 0x8a408780fd01be 0x2dc0194037800e 0x8a405880a10146 0x51c05482ed000e) (w 0xdc04480270342 0x43a013c0070452 0xde00382290112 0x8d40cd81d70465))) (q (q (w 0x82406d81330286 0x8f4000823900d2 0x3bc066807501be 0x12e003822901fa) (w 0x754029c16f0411 0x36c02581d3058e 0x8ec06f823d00d2 0x1c11480fd00ea)) (q (w 0x6fc0ba80f08097 0xa94163823b0192 0x7540e080070452 0x8a407e805301b6) (w 0x1a406f823d000e 0x89c114404b8096 0x1c11480f5000e 0x1c114810f0112)))) (q (q (q (w 0xb240548011019a 0x1c11480890142 0xca029c04b021e 0x2c405180b7019a) (w 0x8a4044831f01de 0x14c025810f000e 0x48c18f81188067 0xcc08682890242)) (q (w 0x8fa019c0070452 0x43408c80410526 0x1409f40418066 0x5cc07940038006) (w 0x6f2002c0070452 0x10403a823b0362 0x7bc0e080ef018a 0x1c114800503e2))) (q (q (w 0x44052404b846a 0x2fc16a81f68023 0x49c180823900b2 0x8cc0ca810f0002) (w 0x67c0f081690282 0x6d402080330272 0x7bc0f881c70096 0x8a401d8003000a)) (q (w 0x1c1148105000e 0x86407f82f8800b 0x8a4119800b02f6 0x8fc005c10f000e) (w 0x73201dc13f000a 0x74164404b8192 0xc6403a801d81ea 0x10400281630096))))) (q (q (q (q (w 0x4fc0ee80070452 0x2ba01dc0330076 0x6418d405380fe 0xcc00382290076) (w 0x43a00cc0050082 0x1fc04282e70002 0x43c00080268077 0x10401981d90076)) (q (w 0x29c02481a080df 0x4401d806f0486 0x51c0ec80410066 0x2e4054403b8032) (w 0x640ec80270093 0x1411f800b0082 0x43a013c03b027e 0x7640208033008e))) (q (q (w 0x340c6403b8032 0x1c11480d50192 0x3d2023c0410066 0xc003822905ae) (w 0x20411a804701a2 0xec0ec803304ae 0x10400c819900fa 0x3d41144019804e)) (q (w 0x3440244027800e 0x10400182d7004e 0x354064818c804f 0x124013800d00fa) (w 0x8d40cc80070452 0xcc00c81e1033a 0x4402940278082 0x3ba01dc0410066)))) (q (q (q (w 0x28400f401d803a 0x68404082f7008f 0x8a400e804b026a 0xec09f8005000e) (w 0x640f08041004e 0xcc00c81df0066 0x5c005813e803b 0x2e00e8005047e)) (q (w 0x7040058185032d 0x31417d823b01ae 0x34c02581350342 0x8a400282ed0066) (w 0x640208329000e 0x2e00e810f0002 0x21400cc055027d 0x3f4169807505d2))) (q (q (w 0xcc00382290016 0x43c0008041000a 0xd407a4005803a 0x8a400280c701aa) (w 0x160208033000e 0x8a402080c70649 0x5400c400b800e 0xcc02080d301aa)) (q (w 0x1c11480f50016 0x6bc0d58236803b 0x9e01081e5035a 0xcc0138011027d) (w 0xc4c163823f01ee 0x8e400280c90476 0x8a4020801d0092 0x8da008c00b000e)))))) (q (q (q (q (q (w 0x90c14d8235030e 0xc4c16380c50022 0x10400e80c90476 0x4600280070452) (w 0x20411a800d0379 0xcc18982c70022 0x8ec062800b000a 0x8a4020801d0192)) (q (w 0x614188400d800e 0x8ec16380070452 0xbc411b4011800a 0x8fc16382390022) (w 0x3408782e30002 0x31406480e90476 0x1040038229003a 0xb7a006c0f7000a))) (q (q (w 0xc00382290172 0x2c000810f001a 0xbac02282308007 0xc11c8005047a) (w 0x8240cc81d08007 0x5c02182310326 0x8f4019808501ae 0x1040018235000a)) (q (w 0x8a400580f30032 0x3140c2800d000e 0x3403a823b01de 0xe00382290082) (w 0x3cc0e0817303dd 0x1d411d8003058e 0x8a40028041001a 0xd409f4003800e)))) (q (q (q (w 0x3ac06980d5002a 0xcc00382290046 0xa002c0030082 0x3c4027800b806e) (w 0x160038229000a 0xcc044808f012d 0x1400180eb0016 0xc04680070452)) (q (w 0x5fa001c0070452 0x304092400582d6 0x76c182400b8212 0x424060800b036e) (w 0x184101400b8366 0x444001400d80be 0xe08e80028023 0x2a200ac0bb0251))) (q (q (w 0xada00bc0ef019a 0x1440124019803e 0x2dc055401d8112 0x8e15380910052) (w 0x96183809905a5 0x9e082808d01e5 0x21a014c05d0441 0x18c0fa40338212)) (q (w 0x5cc0af403780ba 0x30a01dc0250146 0x1ac0fb404180f2 0x40fc4037806e) (w 0x404022c0030087 0xec0fc404980d2 0x45402480030002 0x84201dc10f00d2))))) (q (q (q (q (w 0x822024c06500c2 0x81a025c06500e6 0x862027c06100ba 0x13e027820900ce) (w 0x146107817104e9 0x14e03180710411 0x14c0fb806103e5 0x2e005803280a7)) (q (w 0xac2019c0c70011 0xbd4135405d820e 0x186083832a80bf 0xa64148816b0529) (w 0x124025822a80c7 0xce01980f08093 0x862014c0290455 0xa6014806d00ca))) (q (q (w 0x9ea019c21b0065 0x224057404b8386 0x854006823280cb 0x16c119400d80a6) (w 0xa6014827f0446 0x3602c80150019 0x2ba00ac083048d 0x31c0688009001e)) (q (w 0x11e02382b480a7 0x2a401c808b0265 0x99a00ac0b7002a 0xe6087800700ca) (w 0x244004802b0491 0x9ec003826704f2 0x2dc05c815a8057 0x1240b6802b0152)))) (q (q (q (w 0x35c18180690422 0x434087800704ce 0xae01c827d04fe 0x2402980350589) (w 0x99c13c8089008e 0x3c086810f000e 0x7f2007c0390056 0x6c03481a30046)) (q (w 0x1c133803f0422 0x9ec13e827f0456 0x434087800f00fe 0x204025827d02ce) (w 0x6e086810f001e 0x62c010803d02ed 0xcc12080270192 0xa9c048805501ea))) (q (q (w 0xa1c03481a303be 0x5a40b6816b0422 0x9fc003826704f2 0x43c007807f04fa) (w 0x74014400f821a 0x1c133800f0036 0x2b2007c011021e 0x2d416f4011816a)) (q (w 0x5a00dc08901fa 0xc405a808901fa 0x1ec02b81f0802f 0x9408082ab0146) (w 0x7608080bf020a 0xbc001810f03f2 0x8600b803b01be 0x932011c0170089))))))) (q (q (q (q (w 0x92c105824f05b2 0x50c001803b04a6 0x33406f81d30266 0x324005801701b6) (w 0x8c00b803b003a 0x7b200ec2b90017 0x10c1298171059e 0x27c001824b0416)) (q (w 0x37400b80fd01de 0x2c010801d01b6 0x84c006817e8007 0x7c40bc829301ba) (w 0xb64107400b8212 0x9cc028805e801b 0x6cc06e8059000e 0xc00582930566))) (q (q (w 0xc00382748017 0x4ac05d8036802f 0x174027805901ba 0x5c002801d80b2) (w 0x80406e8040800b 0x5540ab821300c6 0x14145818102fe 0x4dc0974005803a)) (q (w 0x6fc01a81cf02ee 0x760ae80cb01b2 0x6406d801301cd 0x52009c081048a) (w 0x4c004802d003a 0x22c122801f02f2 0x20400880b50152 0x2d400c80dd0426)))) (q (q (w 0x9ba004c081048a 0x3740064011800e 0x4030827301b6 0x5ec004821f04e2) (w 0x2c00b8277000a 0x95a002c0070006 0x9dc10f8001009a 0xa4c030801901ee)) (q (w 0x9a400280df0602 0x4405a8003000e 0x600181150006 0x8b2001c00f0642) (w 0x6c000825b0236 0xc00780010232 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok1702069 : (runProg 5 (evenMask 217) (s1702069,get4 s1702069 0) p1702069).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z2 := (m.pinC 0 1 (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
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
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  intro h31 h86 h95 h109 h111 h125 h128 h184
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u184 := posOk (f:=f) (i:=184) ((endpointIff z 55 (by decide)).mpr h184)
  have u65 := Z2
  have u82 := Z884
  have u81 := (R u86 (R u82 Z902 82) 86)
  have u84 := (R u86 (R u82 Z906 82) 86)
  have u90 := (R u86 (R u82 Z910 82) 86)
  have u114 := (R u86 (R u82 Z912 82) 86)
  have u98 := Z1713
  have u47 := (R u111 Z2382 111)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u31 Z3236 31) 63)
  have u61 := (R u63 (R u31 Z3240 31) 63)
  have u59 := (R u63 (R u31 Z3243 31) 63)
  have u55 := (R u63 (R u31 Z3245 31) 63)
  have u123 := (R u127 (R u111 Z3258 111) 127)
  have u119 := (R u127 (R u111 Z3260 111) 127)
  have u206 := (R u184 Z3826 184)
  have u211 := (R u184 Z3829 184)
  have u212 := (R u211 Z3830 211)
  have u185 := (R Z3839 u212 212)
  have u188 := (R Z3862 u212 212)
  have u190 := (R Z3877 u212 212)
  have u205 := (R u206 Z3881 206)
  have u66 := Z3894
  have u112 := (R u127 (R u111 (R u109 Z2411 109) 111) 127)
  have u107 := (R u127 (R u111 (R u109 Z2420 109) 111) 127)
  have u103 := (R u127 (R u111 (R u109 Z2422 109) 111) 127)
  have u79 := (R u127 (R u111 (R u109 Z2424 109) 111) 127)
  have u160 := (R Z3617 u212 212)
  have u167 := (R Z3680 u205 205)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3761 u212 212)
  have u179 := (R Z3784 u205 205)
  have good : Claims4 f s1702069 := ⟨⟨⟨⟨⟨(R u65 Z25 65),(R Z3907 u107 107),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z961,Z4073,Z961,Z961⟩,Z1530,(R (R (R Z2459 u47 47) u64 64) u176 176)⟩,⟨⟨(R u65 Z233 65),Z3946,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u86 (R u82 Z1113 82) 86),Z1644,(R (R Z2696 u84 84) u114 114)⟩,⟨⟨Z541,Z4017,Z541,Z541⟩,(R u86 Z1223 86),(R u98 Z1827 98),Z2965⟩,⟨⟨Z784,(R Z4041 u112 112),Z784,Z784⟩,Z1430,(R u98 Z2151 98),(R (R Z3122 u123 123) u128 128)⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u81 81),(R Z3919 u79 79),(R (R (R u65 Z34 65) u66 66) u81 81),(R (R (R u65 Z34 65) u66 66) u81 81)⟩,⟨(R u86 Z1051 86),Z4078,(R u86 Z1051 86),(R u86 Z1051 86)⟩,(R u86 Z1541 86),(R (R Z2538 u81 81) u114 114)⟩,⟨⟨Z329,(R Z3965 u79 79),Z329,Z329⟩,(R (R Z1177 u95 95) u119 119),(R (R Z1656 u95 95) u128 128),(R (R Z2748 u119 119) u125 125)⟩,⟨⟨(R (R Z564 u79 79) u107 107),(R Z4023 u107 107),(R (R Z564 u79 79) u107 107),(R (R Z564 u79 79) u107 107)⟩,Z1274,Z1852,(R (R Z3013 u90 90) u114 114)⟩,⟨⟨Z791,Z4052,Z791,Z791⟩,Z1479,Z2223,(R (R (R Z3201 u61 61) u64 64) u190 190)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3925,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1063,(R Z4120 u107 107),Z1063,Z1063⟩,(R u63 (R u31 Z1563 31) 63),(R (R Z2642 u119 119) u123 123)⟩,⟨⟨Z403,(R (R Z3970 u79 79) u107 107),Z403,Z403⟩,Z1182,(R u98 (R u65 Z1694 65) 98),(R u86 Z2788 86)⟩,⟨⟨(R u109 Z654 109),Z4031,(R u109 Z654 109),(R u109 Z654 109)⟩,Z1381,(R (R (R Z1983 u47 47) u55 55) u167 167),(R (R (R Z3092 u59 59) u64 64) u188 188)⟩,⟨⟨Z795,Z4059,Z795,Z795⟩,(R (R Z1496 u95 95) u125 125),Z2242,(R (R Z3227 u125 125) u128 128)⟩⟩,⟨⟨⟨Z174,(R Z3940 u79 79),Z174,Z174⟩,⟨(R u86 (R u82 Z1103 82) 86),Z4163,(R u86 (R u82 Z1103 82) 86),(R u86 (R u82 Z1103 82) 86)⟩,(R u63 (R u31 Z1571 31) 63),Z2647⟩,⟨⟨(R u65 Z447 65),(R Z3977 u79 79),(R u65 Z447 65),(R u65 Z447 65)⟩,(R u86 Z1212 86),(R (R u98 (R Z1745 u66 66) 98) u114 114),(R (R Z2909 u119 119) u128 128)⟩,⟨⟨Z777,Z4035,Z777,Z777⟩,(R (R Z1393 u95 95) u123 123),Z2021,Z3111⟩,⟨⟨Z820,Z4066,Z820,Z820⟩,Z1504,Z2329,Z3900⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z3909 u112 112),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z962,Z4075,Z962,Z962⟩,(R u86 Z1534 86),(R (R (R Z2460 u47 47) u64 64) u176 176)⟩,⟨⟨(R u65 Z237 65),(R Z3952 u112 112),(R u65 Z237 65),(R u65 Z237 65)⟩,(R u86 (R u82 Z1115 82) 86),Z1649,(R (R Z2697 u84 84) u114 114)⟩,⟨⟨Z546,Z4018,Z546,Z546⟩,Z1228,(R u98 Z1828 98),Z2966⟩,⟨⟨Z786,Z4046,Z786,Z786⟩,Z1439,(R u98 Z2157 98),Z3177⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3922,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u86 Z1053 86),(R (R Z4103 u103 103) u107 107),(R u86 Z1053 86),(R u86 Z1053 86)⟩,(R u63 (R u31 Z1557 31) 63),(R (R Z2539 u81 81) u114 114)⟩,⟨⟨Z332,(R Z3966 u79 79),Z332,Z332⟩,(R (R Z1179 u95 95) u119 119),(R (R Z1657 u95 95) u128 128),(R (R Z2750 u119 119) u125 125)⟩,⟨⟨Z565,(R Z4025 u112 112),Z565,Z565⟩,Z1277,(R u109 Z1898 109),(R (R Z3015 u90 90) u114 114)⟩,⟨⟨Z792,(R Z4053 u103 103),Z792,Z792⟩,Z1490,Z2229,Z3222⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z3929 u107 107),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1064,(R Z4122 u107 107),Z1064,Z1064⟩,(R u63 (R u31 Z1566 31) 63),(R Z2644 u123 123)⟩,⟨⟨Z405,(R (R Z3972 u79 79) u112 112),Z405,Z405⟩,Z1202,(R u98 (R u65 Z1695 65) 98),(R u86 Z2794 86)⟩,⟨⟨(R u109 Z663 109),Z4032,(R u109 Z663 109),(R u109 Z663 109)⟩,(R (R Z1389 u95 95) u123 123),Z2011,(R (R (R Z3093 u59 59) u64 64) u188 188)⟩,⟨⟨Z796,Z4061,Z796,Z796⟩,(R (R Z1497 u95 95) u125 125),(R u111 (R u109 Z2306 109) 111),Z3895⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u84 84),Z3943,(R (R Z191 u66 66) u84 84),(R (R Z191 u66 66) u84 84)⟩,(R u86 (R u82 Z1107 82) 86),(R u63 (R u31 Z1572 31) 63),Z2652⟩,⟨⟨(R u65 Z449 65),(R Z3978 u79 79),(R u65 Z449 65),(R u65 Z449 65)⟩,Z1216,Z1746,(R (R Z2910 u119 119) u128 128)⟩,⟨⟨Z780,Z4037,Z780,Z780⟩,Z1394,Z2031,Z3112⟩,⟨⟨(R (R Z825 u79 79) u112 112),(R Z4067 u103 103),(R (R Z825 u79 79) u112 112),(R (R Z825 u79 79) u112 112)⟩,Z1516,Z2345,Z3901⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3914,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z963,Z4076,Z963,Z963⟩,(R u86 Z1535 86),Z2488⟩,⟨⟨(R u65 Z238 65),(R Z3963 u79 79),(R u65 Z238 65),(R u65 Z238 65)⟩,(R u86 (R u82 Z1120 82) 86),(R (R Z1654 u95 95) u128 128),(R (R Z2699 u84 84) u114 114)⟩,⟨⟨(R (R Z561 u79 79) u107 107),Z4019,(R (R Z561 u79 79) u107 107),(R (R Z561 u79 79) u107 107)⟩,Z1235,(R u98 Z1837 98),Z2992⟩,⟨⟨Z787,Z4049,Z787,Z787⟩,(R (R Z1444 u84 84) u90 90),(R u98 Z2160 98),(R (R (R Z3199 u61 61) u64 64) u190 190)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3923,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u86 Z1057 86),(R Z4110 u103 103),(R u86 Z1057 86),(R u86 Z1057 86)⟩,(R u63 (R u31 Z1560 31) 63),(R (R (R Z2616 u55 55) u59 59) u179 179)⟩,⟨⟨(R (R Z348 u79 79) u103 103),(R Z3968 u79 79),(R (R Z348 u79 79) u103 103),(R (R Z348 u79 79) u103 103)⟩,(R (R Z1180 u95 95) u119 119),(R u98 (R u65 Z1689 65) 98),Z2753⟩,⟨⟨Z616,Z4028,Z616,Z616⟩,Z1369,(R Z1901 u103 103),(R (R Z3016 u90 90) u114 114)⟩,⟨⟨Z793,(R Z4054 u107 107),Z793,Z793⟩,(R Z1494 u95 95),Z2230,(R (R Z3225 u125 125) u128 128)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z3931 u112 112),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1069,(R Z4137 u112 112),Z1069,Z1069⟩,(R u63 (R u31 Z1568 31) 63),(R (R Z2645 u119 119) u123 123)⟩,⟨⟨(R u65 Z443 65),(R Z3975 u79 79),(R u65 Z443 65),(R u65 Z443 65)⟩,(R u86 Z1210 86),(R u98 Z1736 98),(R u86 Z2799 86)⟩,⟨⟨(R u109 Z664 109),Z4033,(R u109 Z664 109),(R u109 Z664 109)⟩,(R (R Z1390 u95 95) u123 123),Z2019,(R (R (R Z3094 u59 59) u64 64) u188 188)⟩,⟨⟨Z815,Z4063,Z815,Z815⟩,(R (R Z1499 u95 95) u125 125),(R u111 (R u109 Z2315 109) 111),Z3896⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3944,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u86 (R u82 Z1108 82) 86),(R u63 (R u31 Z1573 31) 63),Z2678⟩,⟨⟨Z512,(R Z3979 u79 79),Z512,Z512⟩,Z1217,Z1763,(R (R (R Z2934 u59 59) u61 61) u185 185)⟩,⟨⟨Z781,(R Z4038 u103 103),Z781,Z781⟩,Z1426,(R u109 Z2109 109),(R (R Z3119 u123 123) u128 128)⟩,⟨⟨Z917,(R Z4068 u107 107),Z917,Z917⟩,(R u86 Z1528 86),(R (R (R Z2456 u47 47) u64 64) u176 176),Z3903⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3918,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z967 u81 81) u84 84),Z4077,(R (R Z967 u81 81) u84 84),(R (R Z967 u81 81) u84 84)⟩,(R u86 Z1540 86),Z2499⟩,⟨⟨Z300,(R Z3964 u79 79),Z300,Z300⟩,(R Z1176 u95 95),(R (R Z1655 u95 95) u128 128),(R (R Z2747 u119 119) u125 125)⟩,⟨⟨(R (R Z563 u79 79) u107 107),(R Z4022 u103 103),(R (R Z563 u79 79) u107 107),(R (R Z563 u79 79) u107 107)⟩,Z1273,(R u98 Z1839 98),Z3003⟩,⟨⟨Z790,Z4050,Z790,Z790⟩,Z1447,(R (R (R Z2195 u47 47) u59 59) u171 171),(R (R (R Z3200 u61 61) u64 64) u190 190)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3924,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u86 Z1058 86),(R (R Z4115 u107 107) u112 112),(R u86 Z1058 86),(R u86 Z1058 86)⟩,(R u63 (R u31 Z1562 31) 63),(R (R (R Z2619 u55 55) u59 59) u179 179)⟩,⟨⟨Z388,(R (R Z3969 u79 79) u103 103),Z388,Z388⟩,(R (R Z1181 u95 95) u119 119),(R u98 (R u65 Z1692 65) 98),Z2755⟩,⟨⟨Z652,Z4030,Z652,Z652⟩,Z1375,(R (R (R Z1982 u47 47) u55 55) u167 167),(R (R Z3017 u90 90) u114 114)⟩,⟨⟨Z794,(R Z4056 u112 112),Z794,Z794⟩,(R (R Z1495 u95 95) u125 125),Z2233,(R (R Z3226 u125 125) u128 128)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3938,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1075 u81 81),(R Z4139 u112 112),(R Z1075 u81 81),(R Z1075 u81 81)⟩,(R u63 (R u31 Z1569 31) 63),(R (R Z2646 u119 119) u123 123)⟩,⟨⟨(R u65 Z446 65),(R Z3976 u79 79),(R u65 Z446 65),(R u65 Z446 65)⟩,(R u86 Z1211 86),(R u98 Z1739 98),(R (R Z2907 u119 119) u128 128)⟩,⟨⟨Z701,Z4034,Z701,Z701⟩,(R (R Z1392 u95 95) u123 123),Z2020,(R (R (R Z3096 u59 59) u64 64) u188 188)⟩,⟨⟨Z817,Z4064,Z817,Z817⟩,Z1500,(R (R u109 Z2327 109) u125 125),(R Z3897 u79 79)⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3945,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u86 (R u82 Z1109 82) 86),(R (R Z1632 u64 64) u160 160),Z2681⟩,⟨⟨Z519,(R Z3980 u79 79),Z519,Z519⟩,(R u86 Z1222 86),(R (R Z1794 u103 103) u107 107),(R (R Z2961 u123 123) u125 125)⟩,⟨⟨Z782,(R Z4039 u107 107),Z782,Z782⟩,Z1427,(R Z2114 u107 107),(R (R Z3120 u123 123) u128 128)⟩,⟨⟨Z960,(R Z4070 u112 112),Z960,Z960⟩,Z1529,(R (R (R Z2458 u47 47) u64 64) u176 176),(R Z3906 u103 103)⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p1702069 ok1702069)
