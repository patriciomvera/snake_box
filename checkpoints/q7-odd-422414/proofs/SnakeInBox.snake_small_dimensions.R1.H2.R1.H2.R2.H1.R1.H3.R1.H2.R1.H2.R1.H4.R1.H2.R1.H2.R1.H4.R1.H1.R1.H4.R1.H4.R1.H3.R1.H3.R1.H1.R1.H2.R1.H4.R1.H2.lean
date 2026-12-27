import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H4_R1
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
private def s2400952 : Store4 := (node (node (node (node (node (lf 1138823) (lf 1515577) (lf 63229100089443) (lf 12885450816)) (node (lf 114910844559501) (lf 1663171) (lf 132506722107568) (lf 15435972710)) (node (lf 12953297041) (lf 114912858300615) (lf 3326245) (lf 12953297041)) (node (lf 4058562945234340462606) (lf 118761685926038) (lf 10469916700) (lf 4058562945234340462606))) (node (node (lf 13355901063) (lf 136901614297241) (lf 127558852821158) (lf 14362894422)) (node (lf 10268893331) (lf 118211393167559) (lf 7986896999) (lf 10268893331)) (node (lf 1876137) (lf 132505178595533) (lf 85771570872336) (lf 1876137)) (node (lf 106114751783085) (lf 136904298930391) (lf 16107462768) (lf 106114751783085))) (node (node (lf 13624369291) (lf 68723839311925) (lf 8855486620552901755048) (lf 123159127523406)) (node (lf 48932092846089) (lf 14564270279) (lf 136905574121688) (lf 48932092846089)) (node (lf 8486285992611741450374) (lf 12470386349580669698066) (lf 9664692240) (lf 8486285992611741450374)) (node (lf 8855301943827497320592) (lf 1810643) (lf 131953073193006) (lf 8855301943827497320592))) (node (node (lf 13892722831) (lf 292768064666533936) (lf 7584211023) (lf 15033213024)) (node (lf 8117414155484147122316) (lf 6241787981) (lf 909407) (lf 8117414155484147122316)) (node (lf 96218878664843) (lf 1761367) (lf 10201481240) (lf 96218878664843)) (node (lf 16443154581) (lf 14832738461) (lf 12214747190) (lf 16443154581)))) (node (node (node (lf 1204363) (lf 31339772715033) (lf 1876195) (lf 123158187999296)) (node (lf 12013707411) (lf 1646787) (lf 531488535422451794) (lf 933994)) (node (lf 15101075609) (lf 114363102478534) (lf 3293509) (lf 15101075609)) (node (lf 96218744414351) (lf 66526963769431) (lf 12214255651) (lf 96218744414351))) (node (node (lf 900803498022609030) (lf 7084382990303170461848) (lf 1908841) (lf 15435874371)) (node (lf 14429659287) (lf 127008023109831) (lf 7986798647) (lf 14429659287)) (node (lf 1026919682631073954) (lf 114912858284177) (lf 9664151568) (lf 1026919682631073954)) (node (lf 97318524493969) (lf 136903762043033) (lf 100067235512366) (lf 97318524493969))) (node (node (lf 774704907479523466) (lf 106115557073053) (lf 495455339820105770) (lf 131955220676686)) (node (lf 7969822186296669536392) (lf 15638077641) (lf 68727329366109) (lf 7969822186296669536392)) (node (lf 7046897705) (lf 14430134419) (lf 100065759117336) (lf 7046897705)) (node (lf 63225878470707) (lf 1728667) (lf 12214288438) (lf 63225878470707))) (node (node (lf 113811198697611) (lf 576496490592534576) (lf 7449960495) (lf 131956428636256)) (node (lf 10335993998) (lf 13758980237) (lf 8658067577) (lf 10335993998)) (node (lf 12684992683) (lf 4353854988144777773126) (lf 95667980976156) (lf 12684992683)) (node (lf 4353710855362368127014) (lf 6376054863) (lf 548922) (lf 4353710855362368127014)))) (node (node (node (lf 1597587) (lf 106115288719541) (lf 1892455) (lf 12885770304)) (node (lf 14161240211) (lf 1876169) (lf 2007157) (lf 136355548954736)) (node (lf 1466531) (lf 113813011087502) (lf 3277139) (lf 1466531)) (node (lf 96218677297294) (lf 53332287332377) (lf 1597603) (lf 96218677297294))) (node (node (lf 9597722763) (lf 279256166205636650) (lf 136905372803303) (lf 16107044931)) (node (lf 12282159251) (lf 8486466157489772093634) (lf 66528440393785) (lf 12282159251)) (node (lf 127005338443943) (lf 132506252353741) (lf 117657408552976) (lf 127005338443943)) (node (lf 132503030849681) (lf 136904298930377) (lf 13087653934) (lf 132503030849681))) (node (node (lf 25839664226311) (lf 4362592315) (lf 68727060930667) (lf 123159664394326)) (node (lf 1286299) (lf 1663051) (lf 576529479028670524) (lf 1286299)) (node (lf 15637749927) (lf 14832804051) (lf 13087473688) (lf 15637749927)) (node (lf 12416622771) (lf 68725987057749) (lf 113261912113206) (lf 12416622771))) (node (node (lf 13892968591) (lf 12953526449) (lf 1974385) (lf 15436914790)) (node (lf 1843357) (lf 14832738445) (lf 8658034801) (lf 1843357)) (node (lf 15906250925) (lf 4353854988144777674774) (lf 13087506460) (lf 15906250925)) (node (lf 101717107957927) (lf 576514084926357592) (lf 15033172026) (lf 101717107957927)))) (node (node (node (lf 10134610055) (lf 106115288719513) (lf 4353927054535982366758) (lf 12885917760)) (node (lf 954862087250813074) (lf 1026937276964864194) (lf 8121147507) (lf 16644014200)) (node (lf 1417379) (lf 53331750412305) (lf 3309929) (lf 1417379)) (node (lf 62125695688721) (lf 123709622509781) (lf 15033720928) (lf 62125695688721))) (node (node (lf 10403045515) (lf 1548349) (lf 136904835915945) (lf 16644595832)) (node (lf 14429642887) (lf 8486466157489704943750) (lf 4722911483302723125304) (lf 14429642887)) (node (lf 127005875364007) (lf 8265082710607389065360) (lf 9664544784) (lf 127005875364007)) (node (lf 132503030800529) (lf 8265118743802991411352) (lf 11677769774) (lf 132503030800529))) (node (node (lf 113809185431691) (lf 4228341807) (lf 131957302001836) (lf 131955757547606)) (node (lf 1269899) (lf 13758980235) (lf 1056831) (lf 1269899)) (node (lf 15637881001) (lf 16443449557) (lf 15369175064) (lf 15637881001)) (node (lf 12685090997) (lf 15101305045) (lf 15369420854) (lf 12685090997))) (node (node (lf 11879456911) (lf 614467) (lf 132506789224625) (lf 16644874360)) (node (lf 1581201) (lf 4058707078566841499718) (lf 8657969217) (lf 1581201)) (node (lf 26941189349391) (lf 119311441649815) (lf 15369207836) (lf 26941189349391)) (node (lf 101167352135846) (lf 15101305049) (lf 16107044922) (lf 101167352135846))))) (node (node (node (node (lf 1204359) (lf 31339772813337) (lf 125359560868002) (lf 13087801408)) (node (lf 14027202705) (lf 1728707) (lf 1085497268139327664) (lf 136354877866086)) (node (lf 15101075613) (lf 114912858300559) (lf 3178821) (lf 15101075613)) (node (lf 97318524510375) (lf 118761685827734) (lf 136349911810076) (lf 97318524510375))) (node (node (lf 13356032135) (lf 136902151184565) (lf 1044962122311188646) (lf 15033172035)) (node (lf 118207768879251) (lf 127007486189767) (lf 7986896983) (lf 118207768879251)) (node (lf 1482925) (lf 114912858316945) (lf 10939924496) (lf 1482925)) (node (lf 97318524526737) (lf 123709622509721) (lf 1335410) (lf 97318524526737))) (node (node (lf 13624500363) (lf 68723839311901) (lf 9150634525732254580904) (lf 15369617486)) (node (lf 12416393367) (lf 15638012103) (lf 136905574121656) (lf 12416393367)) (node (lf 8486322021408760414342) (lf 14430150867) (lf 85772107743256) (lf 8486322021408760414342)) (node (lf 8855301943827497287824) (lf 1810635) (lf 11677876270) (lf 8855301943827497287824))) (node (node (lf 113811198713999) (lf 4722659250934311747632) (lf 7584210991) (lf 15369764960)) (node (lf 1269911) (lf 14027432139) (lf 909375) (lf 1269911)) (node (lf 95669055742114) (lf 48934106587207) (lf 136349643374616) (lf 95669055742114)) (node (lf 9002857885867424759956) (lf 1008927826794610844) (lf 136351656640566) (lf 9002857885867424759956)))) (node (node (node (lf 1335435) (lf 66524279136281) (lf 1908965) (lf 12885729344)) (node (lf 12013723795) (lf 1679555) (lf 531488535422451762) (lf 16643981418)) (node (lf 1008911880117485712) (lf 936862535504150670) (lf 3342661) (lf 1008911880117485712)) (node (lf 96768768688294) (lf 53332287348761) (lf 12215148598) (lf 96768768688294))) (node (node (lf 900812294115631238) (lf 9150418326558640242840) (lf 66528037642343) (lf 15436636262)) (node (lf 100615582834823) (lf 118211393151111) (lf 7986667575) (lf 100615582834823)) (node (lf 1368103) (lf 132506252353743) (lf 105562780467216) (lf 1368103)) (node (lf 132503030849705) (lf 136904298930389) (lf 11677417518) (lf 132503030849705))) (node (node (lf 918828892453707914) (lf 105565801316508) (lf 495455339819909162) (lf 13825359950)) (node (lf 1269787) (lf 15638143177) (lf 576529479565672540) (lf 1269787)) (node (lf 11879653543) (lf 963886882651390098) (lf 10201022488) (lf 11879653543)) (node (lf 100617462112403) (lf 1663131) (lf 105565330604086) (lf 100617462112403))) (node (node (lf 11745222791) (lf 576496490458316848) (lf 7449927759) (lf 15033319520)) (node (lf 1286297) (lf 14832771277) (lf 8658067569) (lf 1286297)) (node (lf 15906218155) (lf 3468384250458863616022) (lf 100066027552796) (lf 15906218155)) (node (lf 4353710855362368126998) (lf 1576312652513853518) (lf 1597498) (lf 4353710855362368126998)))) (node (node (node (lf 873787397950750854) (lf 101717107974297) (lf 65427854647335) (lf 131954281152576)) (node (lf 14161436819) (lf 1745101) (lf 68727597867123) (lf 16107143280)) (node (lf 1859747) (lf 1712209) (lf 3318163) (lf 1859747)) (node (lf 1450033) (lf 66526963769417) (lf 13825761358) (lf 1450033))) (node (node (lf 10403029131) (lf 279256166205636634) (lf 132506789404873) (lf 16107724912)) (node (lf 14429642899) (lf 7896134315035445444742) (lf 4722911483303528562776) (lf 14429642899)) (node (lf 100616656707719) (lf 123709085556881) (lf 123154966773776) (lf 100616656707719)) (node (lf 132504104607917) (lf 136904298930329) (lf 113261375242286) (lf 132504104607917))) (node (node (lf 43433863553039) (lf 4362592311) (lf 68727060930637) (lf 15369683030)) (node (lf 10537361555) (lf 12175202411205714526218) (lf 1056887) (lf 10537361555)) (node (lf 12416589993) (lf 16443416787) (lf 113259898847256) (lf 12416589993)) (node (lf 12685058227) (lf 68725987057741) (lf 117659958689846) (lf 12685058227))) (node (node (lf 7600842263877932630150) (lf 106115490054320) (lf 62129856946225) (lf 1876074)) (node (lf 1253521) (lf 8707854109071898132620) (lf 8658034785) (lf 1253521)) (node (lf 15906349229) (lf 4353854987594686316566) (lf 113260167282716) (lf 15906349229)) (node (lf 101717107859607) (lf 576514084926357584) (lf 1876026) (lf 101717107859607)))) (node (node (node (lf 11208351879) (lf 136902151184567) (lf 4353927053985891008550) (lf 13825065027)) (node (lf 954862087519248530) (lf 1630279) (lf 8121147495) (lf 954862087519248530)) (node (lf 1482915) (lf 62127843434513) (lf 3285391) (lf 1482915)) (node (lf 35737416605713) (lf 136903762043093) (lf 1876131) (lf 35737416605713))) (node (node (lf 11476787339) (lf 35738222026781) (lf 136905372803273) (lf 1015875)) (node (lf 14429905047) (lf 7047028807) (lf 136905641238745) (lf 14429905047)) (node (lf 127005338427527) (lf 8855378520966094717072) (lf 131951059927056) (lf 127005338427527)) (node (lf 7084346957107568115856) (lf 9150562459341049888920) (lf 15369355310) (lf 7084346957107568115856))) (node (node (lf 9731956871) (lf 4228309039) (lf 130307430383788) (lf 14362230870)) (node (lf 1286173) (lf 13893197963) (lf 974959) (lf 1286173)) (node (lf 8560118009301034123400) (lf 16443482325) (lf 126454038577176) (lf 8560118009301034123400)) (node (lf 12416622741) (lf 15101305037) (lf 126456051843126) (lf 12416622741))) (node (node (lf 14026940559) (lf 680003) (lf 132506990739664) (lf 1876092)) (node (lf 1843345) (lf 4058644027621966921742) (lf 8657838145) (lf 1843345)) (node (lf 4058562945784431853606) (lf 118211661586583) (lf 126454307012636) (lf 4058562945784431853606)) (node (lf 101167352135830) (lf 15101305041) (lf 933946) (lf 101167352135830))))) (node (node (node (node (lf 1335431) (lf 35737953558553) (lf 860261) (lf 113262583201856)) (node (lf 7674638247921714299016) (lf 1859779) (lf 64329148555347) (lf 15436054630)) (node (lf 12953264273) (lf 114912858267791) (lf 3195205) (lf 12953264273)) (node (lf 97318524510351) (lf 118211594469526) (lf 10469998620) (lf 97318524510351))) (node (node (lf 7305658333200028598407) (lf 136901614280857) (lf 127558852591782) (lf 15033983072)) (node (lf 10268893319) (lf 127008023060679) (lf 7986896951) (lf 10268893319)) (node (lf 1876141) (lf 123709085573321) (lf 95667175669776) (lf 1876141)) (node (lf 132503030849709) (lf 136903762043081) (lf 16644333688) (lf 132503030849709))) (node (node (lf 7453250302387237781643) (lf 68723570745373) (lf 9150666052578913616040) (lf 126457662455886)) (node (lf 14563877015) (lf 13490512009) (lf 136905573990584) (lf 14563877015)) (node (lf 8486322024707295297670) (lf 118211795902611) (lf 10939990040) (lf 8486322024707295297670)) (node (lf 8855301943827363070096) (lf 1728715) (lf 136351119769646) (lf 8855301943827363070096))) (node (node (lf 11745222795) (lf 576496490592567352) (lf 7449960551) (lf 126458870415456)) (node (lf 1269903) (lf 14832738507) (lf 778303) (lf 1269903)) (node (lf 94569476931722) (lf 52232775721031) (lf 10201563160) (lf 94569476931722)) (node (lf 1499191) (lf 6510338135) (lf 12214829110) (lf 1499191)))) (node (node (node (lf 1597579) (lf 66524816023605) (lf 1941733) (lf 15369502784)) (node (lf 14161207443) (lf 1679561) (lf 531488535422320690) (lf 1015914)) (node (lf 1368227) (lf 114363102478478) (lf 3211591) (lf 1368227)) (node (lf 96768768688270) (lf 48934106505241) (lf 1335354) (lf 96768768688270))) (node (node (lf 900812294652502150) (lf 9150449853405299277976) (lf 108807456308923179341512744) (lf 868419)) (node (lf 118207768879239) (lf 127007486173319) (lf 2039929) (lf 118207768879239)) (node (lf 56628540203047) (lf 123709085573265) (lf 13087408144) (lf 56628540203047)) (node (lf 106114751783057) (lf 123709622493337) (lf 105564793733166) (lf 106114751783057))) (node (node (lf 918828892453732493) (lf 105565801250972) (lf 495454789460115498) (lf 136353267253326)) (node (lf 10537361555) (lf 15638012041) (lf 576529479565672508) (lf 10537361555)) (node (lf 12416524455) (lf 1744981) (lf 105563317338136) (lf 12416524455)) (node (lf 98968060313746) (lf 120960373571738) (lf 12214362166) (lf 98968060313746))) (node (node (lf 13892706439) (lf 12953559225) (lf 7449927727) (lf 136354475212896)) (node (lf 1286289) (lf 15906513101) (lf 8658067553) (lf 1286289)) (node (lf 12685025453) (lf 4353854988144777773078) (lf 10469457948) (lf 12685025453)) (node (lf 4353710855362368028694) (lf 1843297) (lf 13825065018) (lf 4353710855362368028694)))) (node (node (node (lf 11208302727) (lf 136901614297269) (lf 4353927054535982596166) (lf 12885835840)) (node (lf 7748434236364146507923) (lf 1876173) (lf 136905641074869) (lf 16643981426)) (node (lf 10773348927599370633250) (lf 53331750412361) (lf 3342687) (lf 10773348927599370633250)) (node (lf 35737416622097) (lf 53332287234073) (lf 14362632278) (lf 35737416622097))) (node (node (lf 11476770955) (lf 279256166205571098) (lf 132506789404841) (lf 1597554)) (node (lf 118209782145171) (lf 8486430125394151096454) (lf 4722911483303528562744) (lf 118209782145171)) (node (lf 127005875314855) (lf 132506252353737) (lf 15369109520) (lf 127005875314855)) (node (lf 132503030833297) (lf 136903761928345) (lf 117659421818926) (lf 132503030833297))) (node (node (lf 9731956875) (lf 4362592303) (lf 68727060930605) (lf 126458199326806)) (node (lf 10537361547) (lf 13893214411) (lf 1056879) (lf 10537361547)) (node (lf 11879653513) (lf 14295916693) (lf 117657945423896) (lf 11879653513)) (node (lf 12148170901) (lf 68725987057693) (lf 123157516910646) (lf 12148170901))) (node (node (lf 1187857) (lf 1597507) (lf 62129856716849) (lf 16108003440)) (node (lf 1581209) (lf 1695823) (lf 8658034753) (lf 1581209)) (node (lf 15906218125) (lf 119311441748167) (lf 117658213859356) (lf 15906218125)) (node (lf 100617327796375) (lf 576514084926324816) (lf 15435874362) (lf 100617327796375)))) (node (node (node (lf 13355835527) (lf 101717107875993) (lf 128108608413863) (lf 13826023502)) (node (lf 1237015) (lf 56630687948871) (lf 8121147479) (lf 1237015)) (node (lf 1417385) (lf 62128917192721) (lf 3219847) (lf 1417385)) (node (lf 35737416572945) (lf 119311441764505) (lf 15436374118) (lf 35737416572945))) (node (node (lf 13624270987) (lf 68723839311931) (lf 136905372803241) (lf 1597564)) (node (lf 118209782145159) (lf 7047094345) (lf 136905641238713) (lf 118209782145159)) (node (lf 127005875298439) (lf 8855446076609772716176) (lf 9664610320) (lf 127005875298439)) (node (lf 8855301943827497320616) (lf 9150593986187708924056) (lf 126455514972206) (lf 8855301943827497320616))) (node (node (lf 113809185431687) (lf 1581121) (lf 7584211051) (lf 136353804124246)) (node (lf 10537361549) (lf 927853687049044106) (lf 974943) (lf 10537361549)) (node (lf 1400875) (lf 14832803989) (lf 10201415704) (lf 1400875)) (node (lf 16443187381) (lf 15101304989) (lf 12214681654) (lf 16443187381))) (node (node (lf 11879456909) (lf 811075) (lf 132506990739632) (lf 15435907174)) (node (lf 1843393) (lf 4058707078566841466894) (lf 3187075) (lf 1843393)) (node (lf 4058562945784431853582) (lf 118761685926086) (lf 10469851164) (lf 4058562945784431853582)) (node (lf 101167352037526) (lf 15101272273) (lf 16643981370) (lf 101167352037526))))) (node (node (node (node (lf 1597575) (lf 66524816023607) (lf 893029) (lf 117660629778496)) (node (lf 5570453523) (lf 11953940565911115726914) (lf 65428660183091) (lf 16107044970)) (node (lf 15100747921) (lf 113813078204559) (lf 3260741) (lf 15100747921)) (node (lf 97318524477583) (lf 1777753) (lf 11678277678) (lf 97318524477583))) (node (node (lf 756688309946753158) (lf 136902151184553) (lf 127008761233574) (lf 1876163)) (node (lf 12282175639) (lf 118210990497927) (lf 7986798679) (lf 12282175639)) (node (lf 1876149) (lf 132505178595529) (lf 100065222246416) (lf 1876149)) (node (lf 106114751783081) (lf 119311441666201) (lf 1335420) (lf 106114751783081))) (node (node (lf 112710479093899) (lf 106115557138589) (lf 495455339820105802) (lf 13825294414)) (node (lf 14564139161) (lf 14564335817) (lf 136904768684216) (lf 14564139161)) (node (lf 7046766631) (lf 14295916691) (lf 95667712540696) (lf 7046766631)) (node (lf 1466419) (lf 14161633435) (lf 11677958190) (lf 1466419))) (node (node (lf 13892706443) (lf 576496490592567344) (lf 7449960527) (lf 15033253984)) (node (lf 1237135) (lf 15906480331) (lf 576525630872207422) (lf 1237135)) (node (lf 11879686315) (lf 52232641470487) (lf 10940022812) (lf 11879686315)) (node (lf 31339772796951) (lf 6510338127) (lf 12885426234) (lf 31339772796951)))) (node (node (node (lf 1335443) (lf 66524816023577) (lf 2007269) (lf 126456722931776)) (node (lf 12013756563) (lf 1745097) (lf 531487984525656114) (lf 16107061360)) (node (lf 1400995) (lf 114363102445710) (lf 3162443) (lf 1400995)) (node (lf 96768768655502) (lf 66526426882073) (lf 12886237248) (lf 96768768655502))) (node (node (lf 1138699) (lf 34638576115755) (lf 108807751488355205353373736) (lf 1597546)) (node (lf 118209782161559) (lf 127008023044231) (lf 66528440393817) (lf 118209782161559)) (node (lf 100617059377319) (lf 132505178595473) (lf 113259361976336) (lf 100617059377319)) (node (lf 132504104607919) (lf 136903762026649) (lf 11677491246) (lf 132504104607919))) (node (node (lf 1171471) (lf 103915929829532) (lf 1941613) (lf 13825441870)) (node (lf 10537361547) (lf 8560262142083443769480) (lf 576529479565541436) (lf 10537361547)) (node (lf 11342766217) (lf 14564368595) (lf 10201096216) (lf 11342766217)) (node (lf 100067571941522) (lf 1810525) (lf 13087719478) (lf 100067571941522))) (node (node (lf 113811198697607) (lf 12953559217) (lf 7449731119) (lf 15033401440)) (node (lf 1581213) (lf 15906611405) (lf 8658067521) (lf 1581213)) (node (lf 11879686285) (lf 4353827965996922093590) (lf 105563585773596) (lf 11879686285)) (node (lf 4353710854812276670486) (lf 4722803383716721393744) (lf 14362001466) (lf 4353710854812276670486)))) (node (node (node (lf 13355786375) (lf 106115288719529) (lf 4353927054535982596134) (lf 136352327729216)) (node (lf 954848893111279762) (lf 1876181) (lf 134705476960436) (lf 1015922)) (node (lf 1384611) (lf 62128917192783) (lf 3211625) (lf 1384611)) (node (lf 62126769446959) (lf 66526963769369) (lf 15033172003) (lf 62126769446959))) (node (node (lf 13624254603) (lf 279255615845777434) (lf 136904835915977) (lf 16643981379)) (node (lf 12282159239) (lf 8486466154191170060422) (lf 4722911483303528431672) (lf 12282159239)) (node (lf 100617059360903) (lf 132506252353681) (lf 126453501706256) (lf 100617059360903)) (node (lf 132504104607913) (lf 9150593986187843240136) (lf 123156980039726) (lf 132504104607913))) (node (node (lf 96216999387275) (lf 4228341815) (lf 132507057627309) (lf 14362165334)) (node (lf 1269907) (lf 113813212455051) (lf 1056863) (lf 1269907)) (node (lf 15637815465) (lf 14832836821) (lf 123155503644696) (lf 15637815465)) (node (lf 16443154611) (lf 68725718491165) (lf 12214640694) (lf 16443154611))) (node (node (lf 360314359609671688) (lf 581699) (lf 132507057856689) (lf 1876082)) (node (lf 1843353) (lf 44535523139655) (lf 8657969249) (lf 1843353)) (node (lf 1433647) (lf 119311441748119) (lf 123155772080156) (lf 1433647)) (node (lf 828762948696850582) (lf 576514084792107088) (lf 868410) (lf 828762948696850582)))) (node (node (node (lf 11208417415) (lf 136901614297257) (lf 127558852821190) (lf 14362001475)) (node (lf 47832447000599) (lf 98530627489893313900199942) (lf 8121147447) (lf 47832447000599)) (node (lf 1482921) (lf 123709085573325) (lf 83572547584016) (lf 1482921)) (node (lf 62126769446929) (lf 123709622509769) (lf 1335402) (lf 62126769446929))) (node (node (lf 11476885643) (lf 68723570860061) (lf 136904835670185) (lf 117661569302606)) (node (lf 7896026202252887867526) (lf 14027399367) (lf 136904835801273) (lf 7896026202252887867526)) (node (lf 6715398561535624495238) (lf 1728595) (lf 136349106503696) (lf 6715398561535624495238)) (node (lf 8855234388183685070992) (lf 14832787659) (lf 11677810734) (lf 8855234388183685070992))) (node (node (lf 11745239183) (lf 35738356260921) (lf 7584211047) (lf 14362312790)) (node (lf 14832345229) (lf 1679437) (lf 974911) (lf 14832345229)) (node (lf 58827831894059) (lf 16443416725) (lf 131951596797976) (lf 58827831894059)) (node (lf 16443220149) (lf 14832803997) (lf 131953610063926) (lf 16443220149))) (node (node (lf 14026940557) (lf 1630403) (lf 132506990543024) (lf 131956831289446)) (node (lf 12953297049) (lf 4058707078016750108686) (lf 3350935) (lf 12953297049)) (node (lf 4058562945784431820814) (lf 972895731106496662) (lf 131951865233436) (lf 4058562945784431820814)) (node (lf 100617260679318) (lf 123709823844560) (lf 1015866) (lf 100617260679318))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1a6e29981990b6d 0x1a760cc819f0b59 0x1a7429281970a55 0x117c23086448d3f) (w 0x1a8e16382988d43 0x1a9618882bf0619 0x16f2353c49b0829 0x1702354c67f08c6)) (q (w 0x1aa6354845f08da 0x106a355c19504d1 0x10ac33646ad825a 0xe5c2ad46af8cca) (w 0x9a2358c6830cca 0x1ad610286b3833e 0xa6235bc2c70779 0x126c25943a7874e))) (q (q (w 0x94c2d446b98856 0x83c13446bb84aa 0x19fc18e85368d7b 0x1b0622f84e68d7f) (w 0x1b0e129820703d1 0x1b160fc812b082d 0xc3a363c1510889 0xb8c35146c98032)) (q (w 0xa62366c30f0d97 0xa62194c3230652 0x4b40bd42d785ae 0x1b460cb82688d9f) (w 0x63a369c31d07e9 0x94c2e446d580e2 0x127432a46d784a2 0x119433f46d98936)))) (q (q (q (w 0x129c32e46db88ba 0x16aa36cc6d90d06 0x1b7612a825100e2 0x1b7e24e84ab0bc5) (w 0x1b7c32e849f0ba5 0x1b3636683108dbf 0x1b8624d849f0bb5 0x1b842f184a90d05)) (q (w 0x1b8e0af817c8dc3 0x1b9612a82510b55 0x110a373c0bb01d1 0x98a374c2c3083a) (w 0xbb423e46eb847a 0x5401646ed8902 0xafc16383828ddf 0x119421584188de3))) (q (q (w 0x10ac25c46f38936 0x1bde24d84e90deb 0xafc15a83210531 0x1bee11e82648df3) (w 0x10c437ec1390841 0x184c2d685cb0c1e 0x165400946ff8c2e 0x1c42e847018c42)) (q (w 0x19400947038b52 0x16a42e7858b0e0b 0x18f438285c68e0f 0x94413347058b4e) (w 0x1c2e277866e8e13 0x1c362d3863d0025 0x1c3e301858f0025 0x16662cc86250025))))) (q (q (q (q (w 0x16362f5858d0025 0xc22388c3250531 0xf6c38847138552 0x1c5616d86048e23) (w 0x19021d3c39d074d 0x194238bc59900ce 0x16da38cc3e707d2 0x7b238dc64100e2)) (q (w 0xf94303471d8402 0x1c42da471f8c12 0x1c8638d83e50c7e 0x19042cc82db0089) (w 0x16d41f285b68e47 0x1c9e18f82988e4b 0x4a394c60d0c0a 0x364009459b8b36))) (q (q (w 0x18842ca872b81ae 0x12ac2e5459587d2 0x162c009472d8c0e 0x5840c6458b8b9e) (w 0x174c103865c8e5f 0x4e40ff47318c0e 0x174c1c485e28e67 0xea426247358baa)) (q (w 0x1824103866c8e6f 0xf6414c47398baa 0x1cf6038818c8e77 0x169e33d85a70251) (w 0x45608a84ff0a01 0x17ba27fc37b0621 0xe02280c5f107ca 0x19c387473f8692)))) (q (q (q (w 0x19c03285b28e83 0x43408881fe8e87 0x1d1e03280e88e8b 0xe123a0c7410c09) (w 0x16b23a4c27f0506 0x94c2ea474b84b6 0x1c4074474d8c12 0x185c24c86148e9f)) (q (w 0x181c25186148ea3 0x1d560d782728ea7 0x63a3abc0d70025 0x185a3acc1af0272) (w 0x1a4a3adc4ef09d2 0x19523aec5c7035e 0x19b23afc6590862 0x18223b0c4ed09d2))) (q (q (w 0x9fc15b426184c2 0x16fc37985bc8ec7 0x10923b2c5c50b82 0x4e40c847678272) (w 0xc3415b80430ed3 0x16123b5c069061e 0x15ea3b6c23d0476 0x17ea3b7c5f50476)) (q (w 0x171a3b8c5810476 0x109a3b9c5690486 0x62a3bac27f050a 0xcac0d2847f02d6) (w 0x161c2d880128eef 0x165406b87408b0f 0x1d243a280128b2b 0x18742c980128e8b)))))) (q (q (q (q (q (w 0x26e0ea809a8b27 0x1bb23bcc6f90901 0xd141c0477b834a 0x50608681408efb) (w 0x11fc23e82c90885 0x119422f86868eff 0x1e0e0eb81cc8f03 0x1e1609781a7031d)) (q (w 0x1e1e25384a10cb5 0x1e26205840f0985 0x1e2e16382cb0901 0xc4416382e30679) (w 0x11a42e0478d861e 0x11742df478f8d0e 0x17123c7c78f08c6 0x199a3c8c5b50712))) (q (q (w 0xcf23c9c5b708d2 0x12da3cac28f0526 0x1abc25c47978926 0x1e6e156830e8f33) (w 0x8d23cec24304c9 0x15dc3cfc23f02be 0x139406580d10be2 0x474091822a8f43)) (q (w 0x139426b86aa8457 0x1e960e482328f47 0x120423e82ed08b5 0x6ea3d3c12102b2) (w 0x90c26747a982a6 0x12da3d5c4d707aa 0x114426547ad872e 0x1ec60e4848a8f5f)))) (q (q (q (w 0x1ece05c80b30025 0x116a3dac47f0d0d 0x135c37a47b7881a 0x1eee11f82348f73) (w 0x6023dec1c903dd 0x139427087bf82be 0x12341b381ea8f83 0x64c23f436789ca)) (q (w 0x1f16095841a8f87 0x1ce407a820b0aad 0x5fa3e3c1e50cda 0x18423e4c2730326) (w 0x99a3e5c68b040e 0x6540be47cd8486 0x133a3e7c4e509c2 0x1f4e1ea87d1847e))) (q (q (w 0x4a3eac2bf0ec5 0xfda3ebc0b70162 0x114426847d9872e 0x1f7624984ce8fb7) (w 0x13323efc021061d 0x82c1b347e18922 0x124c24643678926 0x1f960e482308fc7)) (q (w 0x1fa611f87e782be 0x7b23f5c0d70b31 0x8140f647ed8416 0xc443ea830c8fdf) (w 0x5923f8c2db0fab 0x6440c787f382ce 0x1fde0c982668feb 0x1fe627284d70df5))))) (q (q (q (q (w 0x4ac0f647fb840a 0x1ffe0c982688ffb 0x200610282070ac5 0x1ec2401c4010899) (w 0x93c13948058926 0x47c404c1b7100f 0x57c2e2480b823a 0x81c2d6480d8bfa)) (q (w 0x1eac2b9480f8b52 0x1eae24983e70c0a 0x204633583e70c95 0x204e2ea83e70ba1) (w 0x205633683e70c99 0x205e32783e70cdd 0xa6240cc4010f61 0xf54265481b864e))) (q (q (w 0x207e22784cc903b 0x208632083e50c7d 0xbea411c20704d1 0x209633482fb8636) (w 0x209e095815d0321 0x123a414c1c903d1 0xf9c30e482b8392 0x1c64410482d8c4a)) (q (w 0x20be09687c09043 0x632418c09d03d9 0x632419c16902da 0xf9c2c948358296) (w 0xd4c1a548378b32 0x20ee10b82729073 0x20f627284e102f9 0x20fe2f683e70be1)))) (q (q (q (w 0x1912417c04f105d 0x7aa420c66507ce 0x18e43ab4843813e 0x1c461ec87108eaf) (w 0x161a422c32b07fd 0x12e2423c06d00e2 0x35c2c648498852 0x139426b86b29097)) (q (w 0x213603885ac8d67 0x213e2e081950a75 0x213a428c177032e 0x13743dc484f8d3e) (w 0x214e06c870e8f73 0xf3242ac15f02f5 0xa641ec8857868e 0x16543a08325063e))) (q (q (w 0x180c188830900da 0xfa4302871f0c1a 0xe3c1b745958c0e 0xd4c2a684c10c2e) (w 0x3dc1fe809d067e 0xa6c26e80e9079a 0x8c1478763083a 0xfa43028595060a)) (q (w 0xffa42cc6070e3e 0xf3438f8859069e 0x163c2ca80230e56 0x1efc42648598c06) (w 0x23442dc0e9009e 0x13841e688590696 0xfa4302812b09ca 0x1654011872b0c22))))))) (q (q (q (q (q (q (w 0x181c2f386030b1e 0x13c3e0884c8b2b 0xf6c14c8325061a 0x180c2f3859507b2) (w 0x181438f812b0c1a 0x1656308860707d2 0x1f8242cc20b0c2d 0xd9c30b485d847e)) (q (w 0xa641d683ab0a9a 0x137418082a307fe 0x181416a860d0c06 0x7c074436787d2) (w 0x54420f485f80da 0x1c7c0a2813f06ce 0x18342c784030786 0xf2c42f86190c06))) (q (q (w 0x7241f486050b2a 0x181c2f386150b96 0x218e04e81ee90c3 0x724430807101d2) (w 0x4ac27284dd0b96 0x16541e586150bce 0x218630383e90c0a 0x4c43080b110b5)) (q (w 0xb6c1e585e710be 0xfa430286110b2a 0x180c27284e10c0e 0xa622cac12b0b1e) (w 0x216e1cc839f05aa 0xe0415083990531 0x4c1a48861870a 0x183430182db05aa)))) (q (q (q (w 0xb6c38748658b1e 0x16544328867816a 0xe0416082b490cb 0x1cc1a48139070a) (w 0x3a401e80fb0026 0x163c30180bb0e56 0xc1c1c248698b2a 0x2196432886890d7)) (q (w 0x4c074834910d5 0x181416d88670e56 0x219e2c7860307ce 0x165443388650c11) (w 0xe141e380e890cb 0x219400d801f0046 0xf2407448658b2a 0x21a60118867870a))) (q (q (w 0x165400d886b803e 0x13843df85ac90db 0x3a4027812b09ca 0x21b439580bb0c22) (w 0x21be2ca86030b1e 0x21c61e683f90701 0x1c3c032886f0bcd 0x1cac07488710692)) (q (w 0x180c1f386090176 0x21b443285950b1e 0x18443df85e690cb 0x3a402780710b5a) (w 0x180c27284e10e56 0x1814436812b0b1e 0x21962ca80bb10ca 0x1ca2437c2a90621))))) (q (q (q (q (w 0x1ca63028603064a 0xa62438c37507fd 0x8fc2b7487387b6 0x185404e87bc90eb) (w 0x10ac25a48778bce 0x7c011838490f3 0x21f61ab829890f7 0x21fe17586f10702)) (q (w 0x18542f381c910c6 0x137443d872b079a 0x163c306860309ca 0x21942e585950256) (w 0x1c415481449103 0x163c43d830d0612 0x220644088650b2a 0xe02441c0710619))) (q (q (w 0x139426e839f10c6 0x21942e585950256 0xf6c2f381c90e76 0x21ec39583cd0c2a) (w 0x220430283e70c12 0x16542c7860d0c06 0xc22440c8650b96 0x1942d648858542)) (q (w 0x6c443c70f0f82 0x4ac1bb80e9009e 0x7444348898b2a 0x4ac0748383009e) (w 0x137444488630b2a 0xf241a4812b09ca 0x172c2f381c90c22 0x1654440861510ca)))) (q (q (q (w 0x1814036874090c7 0x220606b80e88e83 0x163c011872b01d1 0x130430b48878c06) (w 0x221a444c4910926 0x4ac27284dd10ee 0xb72432c8650b96 0xf418382b5051a)) (q (w 0xbec29548778046 0xb9c23d80fb0c26 0xe041cc86cb0532 0xd2443b82a5083a) (w 0x4c1f386090f66 0x13c183803d0c0a 0x138414d802310ca 0x16542c7860d0c06))) (q (q (w 0xe1217dc86305a2 0xbec2ca83490166 0x2196301858f0026 0x18241cf83c506f9) (w 0x165443182fb07ce 0x21de43288630e2a 0x712443c3e70e29 0xe641be488b8246)) (q (w 0x180c16c82990686 0x21dc17d85950c1a 0x218c43288870c12 0x165602987c085f7) (w 0x16b217dc86d05f5 0x55c22148638322 0x1eea432c47b08fe 0xe7c14c47bb89ca)))))) (q (q (q (q (q (w 0x7f42e5486d8732 0x218a43bc2010416 0xe12431c15d02be 0xf2c074488d8556) (w 0x139426e87ec911f 0x224e1d882989123 0xdfa44ac4930911 0x200c307437f90da)) (q (w 0x138430a8403084e 0xbec2c7860d0c06 0x1844447830705a2 0x225c0af85e6912f) (w 0x225e4478611109a 0x8b244cc3490e81 0xf141c2489b823a 0x225c30283e90c0e))) (q (q (w 0x227e3cb8618913b 0x153430b88770c2a 0xe041c383a30742 0x7400983491143) (w 0x180c26e84d7113a 0x223c01e82fb0b1e 0xfa430383e70c12 0xdfa447c8970c0a)) (q (w 0xe0a1bfc2e5077e 0x21dc44f489790da 0x185417d84dd09ae 0xe8430b854d070e) (w 0xc4243bc3830746 0x22761e6872b00da 0xc4439483470e81 0x227444fc6050612)))) (q (q (q (w 0x21dc30383e90c0a 0x21de447858f0c06 0xd2430287410621 0x1c7c304838507ce) (w 0xa6243bc88f10ee 0xbac1c286f106a2 0xc2443b860d0c06 0x225a1a8c88f0c0a)) (q (w 0xd441f3860907b6 0xd4643b860d0c06 0x18141ec87290611 0xd44303871f07d2) (w 0x125a1a8c88f10ee 0x21de26084c703ba 0x225e30a8889099d 0x1caa3ddc15f0f75))) (q (q (w 0x163c301830d003a 0x2282451c351111e 0x228617d84dd09ae 0xfa4303835110e2) (w 0x21ca438c8a30c0a 0xa9c43888a587b2 0x18141f486070e56 0x163c30686031146)) (q (w 0x135c44b42a786a2 0xd4416182c1079e 0xf6c14c85e7047e 0x15bc306860307b2) (w 0x172a438c61907ba 0x7fc426823f0fce 0x3a404986050ade 0x181c1a583e901e2))))) (q (q (q (q (w 0x18442f3834f06ea 0xf341ff86150c32 0x180c27282a710e2 0xa9e1a8888f05f6) (w 0x7023f3c7bb0b59 0x56a0e0c1c3023a 0x7a420c82010852 0x7fc2e581c9025a)) (q (w 0x138426e811f039a 0xa6c17d858f09ca 0x56e2f3861506a2 0x10ac20a84010c21) (w 0x56c22084c10c2e 0x138426e80f70052 0x184c15f829b0c1a 0x7042d686150c1e))) (q (q (w 0x163c009803f0322 0xbec1a883050c06 0x3a4153832b065a 0xe64430834506a6) (w 0x183430182a90556 0xc7c1a883050e52 0x1f9a014c2a70c0a 0x180c15b80010fea)) (q (w 0x18442f382fb0b1e 0x56c156872a82b7 0x32c068856f0c32 0x1814182802901d2) (w 0xa9c15f858f0c06 0xf24450402986a2 0x56e01483e90c0e 0x184c2d6869f0dc5)))) (q (q (q (w 0x4c03d833100ca 0x7430885e70532 0x3a41a18349009e 0xfa4303815b079a) (w 0x180c27284e10052 0xafc447858f0c1a 0x1cea014c351054e 0xa9c15f802905d6)) (q (w 0xa61a8860d0c06 0x7f430b88050b95 0xf8408580c70752 0x137430c83570532) (w 0xe0403082a105f6 0x226430884010bce 0x1cac30a860d01d2 0x183c301858f0556))) (q (q (w 0x18241f386050552 0xf34014871f06a2 0xaac39580e91132 0x1c7c30483e70c0a) (w 0x180c44783510052 0x13fc1e640298b1e 0x1ecc06c806702b7 0x58a0e0c58f0c06)) (q (w 0x63c0228441023a 0x20c03f832f1112 0xf7c200810b0f62 0xde415482990c1e) (w 0x18442f382bf05d6 0x70418683110c32 0x19c44380d90c2a 0x2ec3d980a90b96)))))))) (q (q (q (q (q (q (q (w 0x137430483e70c0a 0xbec2c7860d0c06 0x8fc118407f8052 0x20642f341c18392) (w 0x185444484dd0c22 0xb0c152860f0c32 0x2ec2e583c106fa 0xf641ed829910da)) (q (w 0x1fc014860d0c06 0xa9e16a830a8387 0xd462c786030f65 0x7042b744ff8052) (w 0x57c05d80f10b96 0x184430c85e70b5a 0xf34021803d0322 0x1fc01482fb09ca))) (q (q (w 0x1fe27f86150386 0x64430c87e70c21 0xfc01c85e70ade 0x13fc03f80cb01aa) (w 0x20ac2e5407f85f6 0x109c30784010176 0x137430884030bce 0xbec2c7860d0c06)) (q (w 0xa41bd833f0c2a 0x10a420c407f80fe 0x13fe09688908387 0x130426281590881) (w 0x138426e84188f67 0x54c0ab84c68fcf 0x63c0c88161038a 0xbec1b384268feb)))) (q (q (q (w 0x183420183c30e3e 0x179c30a81c90c32 0x181416d87d70b96 0x163c014860707d2) (w 0x11321b3c07f0c06 0xd9c307840110c6 0x138430a85e701ce 0xa430882d105f6)) (q (w 0x143c169844a86cf 0x140c2d684fd02be 0xf5c30b82870fea 0xdbc268838f071a) (w 0xbc309823f08a2 0x4c195856f0a9a 0xc3407880fb01ee 0xd341a7829b0042))) (q (q (w 0x2341a5889f0e82 0x138426e84d7067e 0x27417d860b0c02 0xfa4302871f0052) (w 0x1864301858f06ce 0x1fc30385e70c22 0x2274010872a805f 0x39c18642d3879a)) (q (w 0xbc16983d90e52 0x1c7c1f4860506ce 0x163c014807f0c0e 0xc9439340298c06) (w 0x211c0cc86e2805f 0xc4431785eb009e 0xcb4195852d0c66 0x34008827f0612))))) (q (q (q (q (w 0x1b8a03fc4e509c2 0xc42169c4e509c2 0xcac18442fb80e2 0x7ec0a68140869b) (w 0x1514009436783fe 0x45c009438d8aa2 0xf5e24987d0822f 0x21da225c3350531)) (q (w 0x190a27ec4c1081e 0x1c02281c65307d2 0x12e2287c59307d2 0x195a2a2c4dd09ae) (w 0x14ba2c7c64707d2 0x16d2305c53107d2 0x192238fc5b307d2 0x9a2393c65907d2))) (q (q (w 0x1fa394c4e509ae 0x8142a3407f8502 0xf9c333472b8b52 0xf9c2db47418c8e) (w 0x13ec30c47d18b66 0xb0415947d789da 0x206611d8708900b 0x139a415c1cb03f5)) (q (w 0xe841c0484d8932 0x1e76277879c90c3 0x116a431c4f504c9 0x13e4273445b85de) (w 0x1174228844690e3 0x5c162802c910f 0xb62188480802f 0x112a444c3ab1125)))) (q (q (q (w 0x5c422d444b8662 0xa62447c48108f6 0x224e3c5847d08ae 0x225e21583970971) (w 0x64244cc2a90709 0xe41864835906a 0x184187489d8082 0x228604e8370913f)) (q (w 0x228e09a84350841 0x1052453c39707e1 0xc641fa48a98852 0x22b614e83709157) (w 0xa1a457c3d507e1 0x2bc2a3450b8a16 0x22ce03380e89163 0xe0245ac31307e5))) (q (q (w 0xc2245bc37d0042 0xfba45cc30d003a 0x1dcc43143ef8626 0x22dc15a837c9177) (w 0xc2445c82b6917b 0x22fe1d083fe856f 0x1b94460c0fd0b59 0x7ec00f81409187)) (q (w 0x22a426348c583f2 0x232611e8230918f 0x232e17782ed07fd 0x131a466c08d03f5) (w 0x233e21c8421029a 0x10e4468c1350841 0x108401182b291a7 0xab421348d5883e)))))) (q (q (q (q (q (w 0x107c363842691af 0x236621884c08d8f 0x16aa46dc01b061d 0x54422048dd84ae) (w 0xa1a470c4c711bf 0x13c425945098a12 0x10ba471c42b0936 0x51e20a841b028e)) (q (w 0x11ea217c3a11179 0xe1c1f848e59152 0x23a614e841491cf 0x22c2475c15d0461) (w 0x203e2d6880f041e 0x8c2458c3cf07e5 0xaa41be48ed838e 0x23c6218847a91df))) (q (q (w 0x16b2479c4eb09cd 0x23742d4821b0dca 0x23de107886291eb 0x9a247cc29b05f9) (w 0x86c26248fb840a 0x53e0a786ee91fb 0x732044c0890135 0x43409f409b8222)) (q (w 0x5160868144827f 0x100a0e6c40f092d 0x9fc15c44038226 0xac613f82b08573) (w 0x58a159c27f0565 0x43c0b24163821e 0xd2e141834a82cb 0x73a0a1c10d0285)))) (q (q (q (w 0x102c37441cf8222 0xad613f82b4892f 0x1b2a16ec28105b9 0x102c22046cb8502) (w 0x111620584448883 0x110a22cc40d08b1 0x4443c144438816 0x1bbe12e884e8dd3)) (q (w 0x20e23c1c067108d 0x43c3f948398506 0x201613f88048fe7 0xd02202c4050859) (w 0x9dc14f434184f6 0x10b627b86d2853f 0x1baa37cc27f0df1 0x16943ab46eb84a2))) (q (q (w 0x1ae627a86b88eaf 0x122a423c74910fd 0x343b5484f894a 0x21fe12b81ee8ed7) (w 0xdc23d8c4a50f61 0x13ec1f848ff87ca 0xdfe140837e9203 0x139a3bcc27f0ef1)) (q (w 0x13cc44b490389de 0x9863a68260912f 0xa1a3a6c0650fe9 0x141c14345058a0a) (w 0xfae28a83ea850f 0xa1a282c51d0a09 0x144c28442878a36 0x43608680128a0f))))) (q (q (q (q (w 0x4a08dc11b0025 0x43c00941138226 0x4460888012821f 0x4a08cc1190025) (w 0x168c00945098b3a 0x14562d080128a27 0x4a28dc5670025 0x167c009451d8b4a)) (q (w 0x4e29180128acf 0x4a2002c0050251 0x3c094400b8016 0x4a62c88128801f) (w 0x100a291c6270b35 0x54424b44038812 0x44e1428112892f 0x1c82094c6270251))) (q (q (w 0x18ac28445918e32 0x144e31a85128a13 0x146a28ac6330a29 0x18e428e451b8ae2) (w 0x159e31785668a3b 0x1baa009c52d0025 0x127c361452d89de 0x166e12c879e8ae3)) (q (w 0x225a2cec0010ed5 0x1194273459f8936 0x47422184808b43 0x4422d1c7b702e2) (w 0x11fa2d2c00b000a 0x2341b3462785de 0x8f438446c38006 0x1c862d6869f0dd7)))) (q (q (q (w 0x139a3b5c2d5056d 0x119c273479f8f1e 0x12040b887b68feb 0x1dcc133489788f6) (w 0xcb439049058d3e 0x1ffe3ff847e920f 0x161a484c23d04cd 0x242e005800f000a)) (q (w 0x1202486c431111d 0x7e23fbc4310fee 0x1294273490f8296 0x119447449118b52) (w 0x16c42dd873a91d3 0x244e00d810c8e77 0x161a48ac4990f2d 0x124c4714917807a))) (q (q (w 0x246e19f83689233 0x1aca48ec20104d1 0x1144266491f841e 0x248e24c87f49243) (w 0x248c2d988450f3d 0x126439d85bf1186 0x26a491c5c30b8a 0x35c2c34925801e)) (q (w 0x8f4431492781b2 0x171c07e85ad041e 0xeb42a388c30b56 0x16c42dd82991246) (w 0x241c2e049238b8a 0x24a638f80fd108a 0x15a42d6880f0f39 0xd0c1c080f101fa))))))) (q (q (q (q (q (q (w 0x203e27283ff1252 0x16b4494c24311ed 0x151c07880fd0ad2 0x16ac2e3880f075a) (w 0xa642e2892309ca 0xeb639d85b10b76 0x1312407c4a309cd 0x12842734923923a)) (q (w 0x16fa496c5bd1257 0x10c446a47f58fea 0x24c60f98380925f 0x2422499c4c70842) (w 0x2442484c5ad0d3e 0x3ec19d49118436 0x16ec14c83ab07fe 0x24d61d6873b0b62))) (q (q (w 0x24de46187f50b65 0x16f41a184311265 0x128c25085a90b6a 0x170c49a8937094a) (w 0x16ec14c83ad0756 0x1312499c5b10806 0x40c488856910ba 0x17043c78451120e)) (q (w 0x230c2e38933108a 0x170c1ff85bf0b56 0xa641d683ab0e76 0x108242ec5b10b76) (w 0x10c446780bb027e 0x22f41c088b70806 0x1c7c07d833b0686 0x16ec14c83ab07fe)))) (q (q (q (w 0x8ec13348b78b62 0x24ce10d84c69223 0x16ac2e380fd120d 0xeac42285c107fe) (w 0x1cec1d6885d116e 0xeb62d885bb0532 0x242a361c0930d85 0x524202473b8b76)) (q (w 0x101605483808293 0x21761528433083d 0x11f245bc0af027d 0xe0a483c47f0592) (w 0x64c384490b8152 0x24de17382dc926b 0x5262598149096d 0x16a228bc5050a2e))) (q (q (w 0x12340e381e703f6 0xd020f3c201013a 0x21e2458489010e 0x17143fa84990b85) (w 0x79e0f3836c8683 0x1082246c4930f5d 0xfd23d7c4270586 0xabc1c14939862e)) (q (w 0x2b405185869277 0x2b604781fa8147 0x16b249ec2cb112d 0xcc41d64905920a) (w 0x225a49fc3ff066a 0xfca219c28d0866 0x804132494187aa 0xf841ef82989287))))) (q (q (q (q (w 0x1fde45a87f687bf 0xfca4a2c2c310ed 0x86c1394947862e 0x132626484469293) (w 0x252e43b83750799 0x225c46a829305ce 0x10c420f843308f6 0xa4c4a5494d8806)) (q (w 0x1ec0398339007a 0x12942d480bb01d2 0x253415f88d509ce 0x108420f8023124e) (w 0xd0417a85bb0862 0x119c2d884030b86 0x3b4484494b8b7e 0xc5c4a0856901de))) (q (q (w 0x171c2db894b0b82 0x119c2e1892d0b56 0x8c09f49098b7e 0x26a4a5c421083e) (w 0x25360ff81fd03a2 0x17024a7c0b7027a 0x16ec1898317121a 0x119c49683411162)) (q (w 0xe941c148b18b7e 0x22c4484492d854a 0x23e2458c5b70b86 0x24260748383009e) (w 0xa62365c34f0d95 0xe6c14c49518876 0x10dc20f4953874a 0x24ee05e893a92ab)))) (q (q (q (w 0x255e20f82c111a9 0xed61da83af0531 0x25660fd81d70399 0x23644adc35b10ed) (w 0xbac351495d8862 0x10ec43b46a386ae 0x10dc43b495f851e 0xbdc264808692c3)) (q (w 0x21da043c147053a 0x1c820a3c28f0592 0x16ac1d6833301fa 0x24fc1ff85c1028e) (w 0x171c45883410b76 0x11ac49585c285ef 0xf6c1d689610b7a 0xd0445882f707b2))) (q (q (w 0x128c3fa42f78b76 0x22c417b83a10b6a 0x131a17bc5c30682 0xa4c1d64333843e) (w 0xb9445f4341851e 0x47c0e642e585c6 0x233c4a544c98882 0x1fd611e87f68e43)) (q (w 0x16f23fbc2c70865 0x16fc232878f0862 0x239e47385b69163 0xf3249fc2a9083d) (w 0x223c44b82e7124e 0xada493c5bb08f6 0x10524b0c3090582 0xa6c2de89638802)))))) (q (q (q (q (q (w 0xe0a4b2c3090e26 0x502364c2ab0d92 0xc224b3c43d0862 0xd242c382db116a) (w 0x16a447782a91276 0x128425285b50b7a 0x22d617b85b30946 0x24ee26382210e41)) (q (w 0x16aa4b4c8b509cd 0x1c8410d85ad0fea 0x25a43c788b1098e 0x16dc2d884030b8e) (w 0xfca390c8e70b86 0x16842df48b1863a 0x16dc45a87210b7a 0xc3a390c8e70b86))) (q (q (w 0xaa438986c9122e 0x1b2404683828d93 0xc32364c8ef0552 0x28c2a348b58076) (w 0x28e1c383970706 0x22da473c1c703f5 0x28c1c185470002 0x2262051c387072e)) (q (w 0x161c09f8343016a 0xb5416d801b0532 0x1b24389830f0596 0x54415485bb0b62) (w 0x109c0a880a307de 0x17142db82a9127e 0x16cc2d884030e42 0x1e441f840a385ee)))) (q (q (q (w 0x28e39085b70146 0x14321f7c5a10b79 0x28c1f745058a0a 0x1c842e284990b7e) (w 0xb0c18440a38b86 0x1b26173847a8a1b 0x1c8619084310e26 0x225a3c8c3211035)) (q (w 0x206e14c83270876 0xeda442c3271109 0x168a45bc28d0526 0x1b2444b45a385ce) (w 0x168e2d18864922f 0x24fa4b4c29b06e1 0xc1c1e6496b8862 0x10a44b2496d870a))) (q (q (w 0x2cc1a4896c92cb 0x1cac37d496f8f06 0x3bc07580bb0b5a 0x16ac068896f01d2) (w 0x1e7e251879e8e57 0xcfc0748305124d 0x128c1b88369013a 0xab414d84310b86)) (q (w 0x16c42018431083e 0x1cac2da80d10f3e 0x16cc1e783d50ad2 0x171c05185c305ee) (w 0xc1c07449278b6e 0xcfc04e896f879a 0xaec0f3841f06e2 0x12cc28b84b70852))))) (q (q (q (q (w 0x104425185af0b72 0x100c49385c50926 0x3443cf84710b62 0xf542b4872b0b6a) (w 0x170c17b85b3079e 0x171c05183d107a6 0x128c2df83ef0b6e 0xf542b4872b0b6a)) (q (w 0x170c17b85b3079e 0x79e2db85c70146 0x79c1c580eb0a8d 0x16cc1e7872b0b6a) (w 0x171c1ea856905ee 0x235a051c5b70146 0xab421241e7827a 0xe0c04688ee8577))) (q (q (w 0xb2c36343ef8552 0xa8c4aa4425883e 0x16e606b87828a2f 0x242a395c14b027d) (w 0x3c405143a7874e 0xdd42dc83cc9217 0xf6c16a8309061a 0x28c1a0802f10da)) (q (w 0x16c42dd82f70b66 0x3ec07e89048b73 0x24162e0890b0146 0xd04017893d0759) (w 0x6ea485c5b10b76 0x115c03c814b01fa 0x10c423d84810842 0xf32493c2d5061a)))) (q (q (q (w 0x3dc1dd49558696 0x1dac201892712e3 0x16e4482890b051a 0x16cc0518341005e) (w 0x16e62d885bb05ee 0xc3c18480e706fd 0x16cc1a0802f0542 0xeb42d885bb05ee)) (q (w 0x16d21bfc0a307b6 0xbc1ff837f0f3e 0x16cc2d885bb0682 0x1e7e2dc80a305ee) (w 0x12ca482c5bb12bd 0x1004353848906c6 0x223c2de842908ca 0x171424985bf0866))) (q (q (w 0xdfc2da84a3120a 0xffc1ed83ad0f3e 0x28c1a0802f0b72 0x16c42dd82f70b66) (w 0x7e2051c5c30b8e 0xbbc23d42f7838e 0x72443f43638532 0x28c27685c686ff)) (q (w 0x16e6218841e8b63 0x16dc2e384ef1181 0x2222051c0a30b62 0x89c26345b1863e) (w 0x1e7e18e89408d4f 0x3e407785250ad2 0x171c2e080a309b2 0xd640e6487f8b6e))))))))) (q (q (q (q (q (q (q (q (w 0x130a485c4c3120b 0x13641fa492783be 0x25d6058809a92e7 0x13324bbc3d5099d) (w 0x13643cb497989b2 0x136425c497b89be 0x13643ee497d89be 0x7c046810c92ff)) (q (w 0x260e15583829303 0x26162ee84670ba1 0x1b7e36f82a90dc1 0x24024c3c0cd0b15) (w 0x25042b5498987aa 0x263610785e29317 0x17524c7c0a90a91 0xe5c4c7499187ea))) (q (q (w 0x263e1f685e30e6a 0x223415583c70621 0xe0c1a786cc878f 0x10b24c9c88d0556) (w 0x33c4c34995872e 0x26660cf8266932f 0x9924cdc19704cd 0x162a106c20d0482)) (q (w 0x9062ec800f0016 0x177a4cec3190a4d 0xa342ee845d112e 0x1caa4cfc2c70596) (w 0x1c0a395c01b030e 0x119c2e8830f08d2 0x1412049a18bba 0x268e0d8818c8483)))) (q (q (q (w 0x6324d2c1950dd5 0x28407449a7834a 0x13841fa49a981ae 0x135419585d5070e) (w 0x177c23385d10626 0x26864d085dd08ba 0x172a4d5c0690621 0x17940d783d51202)) (q (w 0xfc06a818d0ad6 0x175414c834f079a 0x13841c3832b0642 0x1a418686a3133e) (w 0x17724d6c5cf0bb2 0x26b44d7c5df08ba 0x20d40a18190935b 0x26b616d89ac9363))) (q (q (w 0x26b42d484690bb9 0x11a444185a8935b 0x177422e85df0656 0x21ce1ab88729367) (w 0x26d60c787f30321 0xb544dbc897083a 0x268419589b3060e 0x177c23485a9135a)) (q (w 0x177423285db08ba 0x11a44db85a89367 0x11942ed845d0bbe 0xc0418389ad0bba) (w 0x1082183c2d51342 0x10c418686ed0e56 0x176414c83b70642 0xaa422e85df133e))))) (q (q (q (q (w 0x176c18384031366 0x173c4d085dd08ca 0x34c457856a936f 0x17944db834f079a) (w 0x138426a8387060e 0x11942ed82ad0b16 0x17544d689a10bba 0x24341db43079366)) (q (w 0x26cc18383570d46 0x177c4cf85d90b9e 0x11942ed82a908ba 0x63a183c9a10bba) (w 0x4c421041b18362 0xc1e1838984876f 0x9024cfc071061d 0x5440a142418bb2))) (q (q (w 0x262e077898a9343 0x17524d6c1310315 0x26724d9c5270632 0x26762d4870300be) (w 0x26de2ef831b0a4d 0x9921ebc3d507ad 0x26ee27289b989ae 0x113c4dec15f0891)) (q (w 0xaac02e830a937f 0x24f649e85a29383 0xc4435180390799 0x13024e1c2db0612) (w 0x13243d9495b92b6 0x22a444744c990ee 0x8fc1ea87da938b 0x27262148416938f)))) (q (q (q (w 0x272e1be89810705 0x109a4e6c403084d 0x57c22649cf8ffa 0x4740d2877e93a3) (w 0x213e249884e93a7 0x275626e84e503d5 0x275e27084e502fd 0x1f6a4ecc15f0f9d)) (q (w 0x8fc3a083cf09ae 0xf7c2bb88170be2 0xe1416080d7079a 0x20dc1a480b30702) (w 0x5dc2c8806b00ca 0x276e312866300e2 0x31c3ff81fd0e71 0x10740d783bd0052))) (q (q (w 0x19a423d847f121a 0xd5c14c82ef13b6 0x139426b83cd108e 0xad4331862501ae) (w 0x2cc1c283810582 0x1c403288370692 0x211e03581770b22 0x10c440a87c70971)) (q (w 0xe1c26e84d70852 0xe041c282c1056a 0x19441b83490166 0x1c40bb859100d6) (w 0x1204376833893b7 0x277e171833893bb 0xef440980c703f9 0x1b24478841d13b6)))))) (q (q (q (q (q (w 0xa4c02f89df056a 0xe1416082dd05ce 0x20dc1a480b30702 0x1c40bb859100d6) (w 0xb44412884700ca 0xd241c2829b108e 0x164441b85330166 0x1c6c02f806b00e2)) (q (w 0x5dc270804f00ca 0x1b2605988808b23 0x20dc412c87b1369 0x164441086c901b2) (w 0x3bc30448478792 0x205c11f823d0aee 0x2786102826493b7 0x6424f1c4e509ae))) (q (q (w 0x13940f7812b11d6 0x204c04e859109ba 0x20440e488210176 0x279641080bb1026) (w 0x7aa4f3c23b13c5 0x276c4f249e9840a 0x17c42c8884701d2 0x27960458110908f)) (q (w 0x3e405f87590f29 0x3cc19e475981ea 0x4e43db847d017e 0x6340c78161083a) (w 0x9824f5c2bf0ec6 0x11e421081390e72 0x64c041879511b2 0x1d64014823d13d6)))) (q (q (q (w 0x1d8c41c8293069e 0x17c42c8837b0696 0x189420182bf0b32 0x73c0f142618cde) (w 0x2c12680a70186 0x6ac0d781a50216 0x19b239cc0830f2a 0x72420084c1109e)) (q (w 0xaa42ea86651342 0x1ce40c789eb0176 0xf7c1f1835b06ba 0x9841e682eb0d46) (w 0xafc333866b0cde 0xb6c06c82fb1106 0x164431286630b32 0x26d2130c5f1108e))) (q (q (w 0x1d660008739803e 0x137427287bd0cd5 0x4ac05885d5013a 0x1d641308009136a) (w 0xbea130c5910be2 0x27b601189eb8796 0x35c2cc89ef936a 0x164413080e901b2)) (q (w 0x100420d4261908e 0x64401f89b48b23 0xc3c3658382908f 0xaac44682fb0d97) (w 0x27ce16082b493e3 0xd244fac3850702 0x26d41e4887a93ef 0x18fc05c80e90002))))) (q (q (q (q (w 0x9841f3806b07ca 0x137427289e893f3 0x19244e3881693d3 0xa407781af0ae6) (w 0x274054855313d2 0x164c01f80e90e82 0x135c364818f0322 0x9841f283e70c7e)) (q (w 0x1f6c3a049fb93f2 0xf5426b81af0c92 0x9841f380ef0ae6 0x1eac1d4881493fb) (w 0xf941f3863f0216 0x27fe0cf86ea8f57 0x218c40a88f10c92 0x81416e82e305ce))) (q (q (w 0x3ac1ef8553079a 0x135c302823d0f56 0x205c297881109ca 0x190e1f38643105a) (w 0x8fc4fe88eb0315 0x205c32180ef0ae6 0xe141c082c1056a 0x39407388370692)) (q (w 0x7244fd806500be 0xf941f3863f09ca 0x17b440889f904c2 0x20da321c26107ce) (w 0x15ca3d5c0d901ae 0x27fc01480ef138e 0x192240ac3e709ae 0x17b43a0881513ba)))) (q (q (q (w 0x14bc15a841d102e 0xe0402f81870582 0x2cc1a486c9070a 0xf941f3863f021a) (w 0x27e4321882d04c2 0x13943de8810902b 0x274321812b09ba 0x1eac40a806501d2)) (q (w 0x9841f385ed13f2 0x205616e83cc8c87 0x20de1de829306ae 0x4e40fe8421097e) (w 0xe141c082c1056a 0x19403587450692 0x190c40980bb01d2 0x9841f283e70c7e))) (q (q (w 0x26d2416c82d0806 0x3943d588eb826e 0x2776321881301b2 0xad44fcc13903f9) (w 0xe141c082c1018e 0x19403587450692 0x2ec4ee80e9105a 0xf9431f86431026)) (q (w 0xf32321c26107ce 0x1e5419e834b05d6 0x100c041842108f2 0xafc3b18139031e) (w 0x1c0416d82fb1106 0x2ec05880b70c42 0x1c4074826107ca 0x11e432c482d8c86))))))) (q (q (q (q (q (q (w 0x100c32f89ff0842 0x14c428080f50052 0xf9426b80bf0ec6 0x3441680e904c2) (w 0x20c17d82bf0012 0x1c416d8883031e 0x7244f449dd8c86 0x19dc2ac85d90be6)) (q (w 0x6bc014810b07be 0xdec1e682eb067a 0x63c04189dd0152 0x20b403880e9013a) (w 0xbec44182bf001a 0x9924eec64305b6 0x27a627284d71002 0x176c2ef820f0f71))) (q (q (w 0x263e2f1898f0a92 0x17dc2fe86f30bf1 0x263c4f4876d0ede 0x11f412782730052) (w 0x53422d83df12b6 0x5840c1811f0242 0x26c44d08143079a 0x2a4154837b06f2)) (q (w 0xa6c006807101d2 0xb6c17d8883057e 0x1db43ee46f38256 0x196c32f83d50cba) (w 0x15d401484c70a02 0x3d406280c3083a 0x1bcc05f876301d6 0xbec44182bf13ba)))) (q (q (q (w 0xf9426b800905b6 0x190c03880e904c2 0x4ac0f746f3905a 0x14044da81c9131f) (w 0x27426e84e50cb6 0x3a4379882d0ba6 0x9841f2864300e2 0x43c086819084c3)) (q (w 0x9fc14082fa905b 0x984364882c93bb 0x190c4ee80710de6 0x190c03880e90eb2) (w 0x35c4f7882c84c3 0x1c413080d913ba 0x2e44f842618c86 0x5ac23e464380e2))) (q (q (w 0x1d660d7810a8de7 0x10c0a182a905f5 0x1c40c7818d029a 0xaa402189b093d3) (w 0x4fa4f7c30f061a 0x4fe20f842702a2 0x199a42ac8550ccd 0xa6c20c49f182be)) (q (w 0x27f60ca881893f7 0xaac446834f0705 0x137427281ec9403 0x2816168844c9407) (w 0x15da3f5c0d90fd5 0x135c06885f11032 0x27c64f885f0940f 0x71c0e481ff1025))))) (q (q (q (q (w 0x7f4108809a9413 0x1f042c64a0b83fe 0x7242c647c1825a 0x283e1548426941b) (w 0x28460ca84d70dd5 0x4fa509c12d1405 0x8fc3864a158552 0x144c0e484e50466)) (q (w 0x146c2c687450b16 0x32c06880d901ae 0x137427085908467 0x26c0fd4a17825a) (w 0x50408f814d1433 0x3e40144a1b929a 0x65c07c8608943b 0x287e13085b70d36))) (q (q (w 0x1c22119c0e30465 0x6642944a21832e 0x38c1e382329447 0x13121e3c0e90467) (w 0xe6c36647e18fc2 0x91422a87e106f2 0x155c1048203022a 0x8043e383c70152)) (q (w 0x1984312866309ae 0xbd41f5866f0b2e 0x274501420386c2 0x8cc096820301d2) (w 0x80e2bb82610b6e 0x8cc3738a130ba9 0x82604e82610b6e 0x81430480ef0405)))) (q (q (q (w 0x175405485570412 0x8cc07482330dce 0x8263c486788407 0x14413b8505053d) (w 0x275c3f3840708a6 0x131c24884290996 0xe1c1ca8391098a 0x8041fb805189ae)) (q (w 0xc7426b812d1426 0x134411f85aa848b 0x91414fc5bf08a2 0x91617a836109ae) (w 0x135c1228199053d 0x23ea122c09d04c2 0x15a407780290d3a 0x14214fc4e509ae))) (q (q (w 0x4b40cc83f70e3a 0x135c18e8245053e 0xd8413084dd09ca 0x14a2028c09d05ea) (w 0x14f4200844902be 0x91607c853908a2 0xa414fc19711f5 0x138427284d7048a)) (q (w 0xa43b989e28723 0xe4429280f901da 0x152a028c26100a2 0x139426b899b047a) (w 0xf1e4e484c6872b 0x284c20083870402 0x91418e855d07ee 0x4b42b083950052)))))) (q (q (q (q (q (w 0x138426b80510a8e 0x2a404e826109ba 0xe440cc88fa80a3 0xa42c384e509ae) (w 0xb6c1c6851b01de 0x1441e783d502b6 0x2a4059820304c2 0x14611980e90172)) (q (w 0xa84122c2eb0679 0x3e41c8c311061a 0xb6c0ad829f0052 0x1c342e3856507d7) (w 0x11c413084e509ae 0x3a405c80a90166 0xfac2e243f78466 0x139426b851d0ac6))) (q (q (w 0x2a4059847104c2 0x14411980e90172 0xe440ad43eb87ee 0x161c27f838c880f) (w 0x98407c840705b6 0x2a4059809d08e2 0xfac11980e90172 0x1156368858688a7)) (q (w 0x139426b829f0729 0x170c24685be872b 0xb6c0ad83cf072a 0x114c014880108aa) (w 0x2e41fb805107d6 0x135c07480b30152 0x146119826109ca 0xe561cb820f0ded)))) (q (q (q (w 0x1f821f5c1970e51 0x172411e831106f2 0xe542f183eb0402 0x179422882db09ae) (w 0xa407c8406872b 0x152416d85dd072a 0x2cc05480b90b16 0x9842d4820308e2)) (q (w 0x3a411986e700a2 0x135c14f40518466 0x24fc338420389ca 0x44a14fc4090816) (w 0xaa4437813f05b6 0x3e41018028872b 0x16f42ed84710722 0xb6c0ad80a90ab6))) (q (q (w 0x98437383950a12 0x14407486c90172 0x1b2c44c40518466 0xa2101c2a910de) (w 0xf7c07c857f13ce 0x19d42af85f90722 0x8cc0ad80a900a2 0x14618882a104fe)) (q (w 0x1a2c34a880d0381 0x1c7426241c18d32 0x8044ea41c18382 0x160c0e48391898a) (w 0x139444881c10b02 0xfae1ad826109ba 0xfde2fd85910bed 0x1be41ef83eb0bea))))) (q (q (q (q (w 0x9fc14d84dd09c2 0xf8c06f804487d7 0x984092829702c6 0x70424987b081bf) (w 0x15942ae85430802 0xfac2ad854b0ac2 0x27426e84e500a2 0x2cc05c83950152)) (q (w 0xf7c1bc82610dce 0xc34175829906b6 0x56c188827f0542 0x16442f040518466) (w 0x138402885db0bba 0x2cc05c839509ba 0xbac06f829b0dce 0x8cc0ad8261061a))) (q (q (w 0x1f642f141c18622 0x100420a842912b6 0x176c2a485dd0bc2 0x137427084d70baa) (w 0xe442e243e3879e 0x171c20081c9109e 0xe4609685bf0b86 0x19f434087e90af5)) (q (w 0x13941c885bd0d0a 0x4b42fa439184c2 0x7041f183910b56 0x37c1ef829906b6) (w 0x2e41ca80a9013a 0xa6c13086e70166 0xc441bc82a104fe 0x56c18682eb0626)))) (q (q (q (w 0x4b402840df8466 0x161c2c585230a12 0x2cc05c839501be 0x14613082330dce) (w 0x1634289815f1005 0xb6c2c385670a12 0x2e41ca805105a2 0x8cc37384e10166)) (q (w 0x14611980e904c2 0x37e16582c30705 0x56e27284d71221 0x7061e4887b1299) (w 0x1eaa119c05302fd 0x70602880e90382 0xa6c1578a171081 0xf243a08811070a))) (q (q (w 0x204c3d582610fa2 0x1b2402880e90382 0x154c1f385568383 0xe560af82308723) (w 0x5d60b581750089 0x276c11f83e70ae5 0xa407784e50462 0x9843e8815f0ff6)) (q (w 0x204c40881c9102e 0x2a41c8883f0e82 0x14602881c10176 0x3bc2b983e70aed) (w 0x70611e823f0052 0x27ca1c8c4e50461 0xf8e1c28381003a 0xfae50d801b1299)))))))) (q (q (q (q (q (q (q (w 0x101e00d801d084d 0x39c2728a090461 0x70641f81c11022 0x57c0e0812b0301) (w 0x139440b883f0e82 0x1f44028804f09c2 0x1f042b341c184c2 0x1d143c1858b0a12)) (q (w 0x1b403380e7009e 0x142229c0510382 0x6643da4455905e 0xa64177817f0326) (w 0x139422a86730a72 0x39c3a4804f09c2 0x4b402881c100c2 0x1374270812d07ee))) (q (q (w 0x17044b2888e87ef 0xf7c2b4823f0fb6 0x16ac2df85c30b8e 0x138426b83f70b76) (w 0x39c3a4826109ba 0xf0c1e780510382 0x20f43e1867e87ef 0xbbc2bd823f0fb6)) (q (w 0x1a1414c83df02be 0xa7c2de85f50cfa 0x13c13084d707ee 0x25b41ab83cf0e92) (w 0xc14150829b01ca 0xd241c081c1070a 0xbbe02880e708a6 0x8fc3ed89c50bbd)))) (q (q (q (w 0x17841ef84010ad6 0x176c2ee85e50b92 0x137427084d70bb2 0x3944b683cf0e92) (w 0xe1418282a10536 0x39c22983490382 0x17ca177c2ef00a2 0x16ec29a867313b2)) (q (w 0x86c014810b07be 0xbbc0fe80c7077a 0xe141c083570542 0x13c130834912da) (w 0x184073874901ca 0xbbe22980510382 0xfde1a283570701 0x226421383490225))) (q (q (w 0x19c07382ef0552 0xbbe02881c100da 0xa4377817f0ec9 0xf7c261824f04e6) (w 0x5440a58779039a 0x72c08e8121029a 0xfdc14d82a106ce 0x25b41c281450282)) (q (w 0x4ac08683491132 0x19c030806d05de 0x39407387490382 0x13842728051009e) (w 0x984392405184c2 0x234074414580a2 0x2c438041c181ae 0x2405f42ef816e))))) (q (q (q (q (w 0x287429843f78002 0x197a229c199032e 0x15d422ac657138e 0xf9428084d701de) (w 0xbbc074448d80a2 0x13fe26b87088997 0x8f432f45058052 0x140424680290a0a)) (q (w 0x51402883e508a6 0x114c11e866e88a7 0x15dc11f866e891b 0x114c246802901de) (w 0x5140af8391091b 0x14140e4866a8a0b 0x114c2ea84530cce 0x114c50f87088a0b))) (q (q (w 0x1c8a291c4d7091a 0x1c641308163009a 0x4ac17b458780a2 0x279217bc17b0462) (w 0x16460fe81f9016e 0x86c336838f0f2d 0x194426e84d70402 0x165e07a855700a2)) (q (w 0x19bc291802905ee 0x123428289f10cd6 0x287c0a284e109ca 0xbde028850108a6) (w 0x14432c83e50cd1 0x90c43142f785ee 0x225c161830e88a7 0x3bc2bb448d864e)))) (q (q (q (w 0x140411e823f0052 0x1082282c0510cde 0xd641dc45238862 0x10c428b84c3098e) (w 0x16ee17b80511042 0xe4428045bf8436 0x1414028814513e2 0x4740a588068723)) (q (w 0x7e405b8141023e 0x9842cb866183f6 0x17540e380ef0cde 0x19ac28083910392) (w 0x165c2ea469d80a2 0x19ac33783910392 0x11f22cbc0510a02 0x125c2c381b302ea))) (q (q (w 0xb6c18683110642 0x39c05b80b10b32 0x1e842cb81fb03f2 0x199c0a2882105ee) (w 0x71c07c80ef0cde 0x14041c881c90baa 0x1a742df80510cd6 0x3d41c881c90baa)) (q (w 0x1894201866b0a02 0xebc4ac417580a2 0x16ec26184c7014e 0x3a21c8c2f70862) (w 0x6543e78a07009e 0x27c407980a70a66 0xebe0ba8029028a 0x140427288ed03f5)))))) (q (q (q (q (q (w 0x144282814513e2 0xc9e19387628b0f 0x166416d830d0622 0x161c07380b70162) (w 0x100c41082f70722 0x1f922c3c0510c4a 0x5144f8850109ca 0x165e28280510cd6)) (q (w 0x14140ba89b90051 0x161c336450589ca 0x155c2828201041e 0xa42cb85d5075e) (w 0xb6c265417582ea 0x184197830d0796 0xebc5088530875f 0xf9432f882105ee))) (q (q (w 0x514028850102ea 0xebe3f285d285ef 0x57c32d84e505ee 0x140411e81450cae) (w 0x1440ba83e50cbe 0x197424987ac85ef 0x1982282c2010436 0x984272839111da)) (q (w 0x195c0af86210806 0x1414280823f028a 0x3d42aa80ef0aea 0x196c32f82f70052) (w 0x1374028817507ca 0x1f7432e426189ae 0x8fc32d84d704c2 0x3bc2ba83d50a02)))) (q (q (q (w 0xf9432f82f70052 0x8fc1d7805102ea 0xbdc01480ef0aea 0x195c32d865f02be) (w 0x514280817507ca 0x5fa028c4e500a2 0x27c3f64145809e 0x986036879a82eb)) (q (w 0x1e8a17bc19504cd 0xb0c3b14391841e 0x14061608762875f 0x141627284d70d79) (w 0xbf22c3c4010915 0x1d2c2e54597853a 0x13dc49c45bb8d76 0x1a7627c86928b7f))) (q (q (w 0x1852084c1090be1 0x144a35dc53d035a 0x1b2e33b800b000a 0x1b460d381a10009) (w 0x16960d381a10b49 0x163237bc5f3001d 0x1c262f9800b000a 0x90412b86f78dee)) (q (w 0x162c12b858c8e33 0x1c8e12d88dc8e3b 0x14087810d0315 0x244a392c1290016) (w 0x1ca60c6818b0072 0x12d2392c00f0e49 0x1c3a3a0c4df09b2 0x136443c474b801e))))) (q (q (q (q (w 0x2c3a5476589be 0x1c3a3a5c60d000a 0xbb43db477380d6 0x18523bcc47d0902) (w 0x95c2f347a18926 0x1eb611087ab8b96 0x1ec6032806b0235 0x43a3b9c0650ee5)) (q (w 0x62c0c7816100d6 0x9642f347b5834a 0x3d43d047c18b5a 0x1f0e26f84888f43) (w 0x1f3e00d80710281 0x18223e8c3890c0d 0x3dc2f3856f0fa6 0x3d426c87a101d6))) (q (q (w 0x1e843d686168f43 0x4e43e047a181ea 0x180c4e647ad8f56 0x1f863d782b28fb3) (w 0x1f96307829d0c0d 0x1f9e0a9814d0315 0x1fa630787e10fb1 0x18623f6c08f03fd)) (q (w 0x1b943d0c0f50f42 0x1d962498764900f 0x17fc27284d91281 0x3a2408c2510632) (w 0x20442f846dd8dba 0x14a407580f70ada 0x1b742f680e900be 0x1b763d08251100e)))) (q (q (q (w 0x1722403c06b01d1 0x94c12886dd014e 0x1b5c3d046dd8f42 0xc6418e86489023) (w 0x204409b81909027 0x208606c884a902f 0x35c12880d90b19 0x94440b8820905f)) (q (w 0x1b7240bc6dd0f42 0x1ac032858d01ae 0x1b943d08251102e 0x94437b48178f42) (w 0x20fe035818e907b 0x20f40b386e5026e 0x1e844088213043a 0x9444254213902e))) (q (q (w 0x205c3d086dd007e 0x1e5444142138426 0x42c1d0822c8dbb 0x204637a86128f43) (w 0x205e05d80d70e89 0x20f62c183970a85 0x205a3e0c6e50f81 0xd241f1481781b2)) (q (w 0x1943a280711083 0x212e40b86e70176 0x120206fc0df0885 0xc6c17e484f8896) (w 0x17b427284e310f3 0x56442748918a52 0x3f41cc822d02a6 0x139426c88aa91bb))))))) (q (q (q (q (q (w 0x237444885f891db 0xa6c47685f10742 0x24c1c08385070e 0x84c09c81ff03a2) (w 0x17cc05d804f0e92 0x17c29480710bda 0x1943a2884b0dce 0x212e05d88170dce)) (q (w 0x1b9c032873f0e89 0xb0441b48918176 0x86c46ec349070a 0x1c402f82130a56) (w 0x2ec37380650e8a 0x205c425889104a2 0x181410d88369227 0x24c1c282c111da))) (q (q (w 0xe1c109813903fe 0x2ec42086e6906f 0x19403880bb106e 0x19a241bc2510dce) (w 0xd1435b84810f32 0x137c26c83e301be 0x19b41c382130402 0x11fa35bc2170436)) (q (w 0x11143ccc2930672 0x100c1608421077a 0x62c049816b070a 0x3c35b813903fe) (w 0x86c108821704e2 0x244c41b86630c12 0x17c3a482131122 0x1b9c032874500e2)))) (q (q (q (w 0x212c12880bb102e 0x54c0b289ac8d6f 0x7fc0e8822d023a 0x213c40848378272) (w 0x7fc0a6818701be 0x20dc1f1860f0126 0xe1c1cc83a10c2e 0x84c10084df09b2)) (q (w 0x1c430680650e92 0x94405d80fd0dce 0x1d1442586b70e7e 0x2ec40b86e700ca) (w 0xf8e1cb88ec8733 0x17b429485fd0be2 0x24c04d46b78a96 0x16dc1f187429023))) (q (q (w 0x9642e285470a4a 0xd9c15480730d6e 0x2ec1c083831022 0x1d0e1a4889887c7) (w 0x16ca420c2590f06 0x9642db852511da 0x12042cf85c08b67 0x16f40498385060a)) (q (w 0x1e0c420836701be 0x17142a385b70b66 0x2ec109820104b2 0xe122d9c2170436) (w 0x120404985bd860a 0x170605d80670e8a 0x1704039800907d5 0x37c2fa859f0bf2))))) (q (q (w 0x167e2fe80bb06ce 0x17e22e0c8990d6d 0xef43c58783885a 0x17c42cf85c1069e) (w 0xe1c2d9854b0a52 0x3f413880f907c6 0x1f0410d8211042e 0x139440b86e70732)) (w 0xe6605d82130402 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,1026919682631073927),(5,1026919682631073931),(7,1026919682631073939),(9,657604719695413264),(11,109412682498185),(20,12885680192),(22,1121528813870252208),(23,8412728724089973891266),(40,1835103),(63,123708951257183),(67,148112384208338605252131698888333815527873684424752051409866317896),(68,116560246309013),(77,12081062034),(81,95663820357678),(86,828762947153215635),(111,9150634525731381903510),(132,106113140523066),(134,873790146729820294),(135,873792345753075846),(136,873796743799586950),(137,124804368777350),(138,15089887040847405711394),(139,873791246241448070),(140,873793445264703622),(141,873797843311214726),(148,107214464712872),(159,8523413684433464967302),(160,1035923583082487942),(161,1035927981128999046),(162,5276264235128024588326),(163,1121521666038046921),(164,7301984406539018407394448899768392),(167,109962371203209),(173,427877702687916061),(177,11678351531),(178,11544125578),(186,36574359866791184122036249),(216,1085463728604979342),(224,14161174670),(225,8596714223584733085734),(230,16443408564),(231,12215279762),(243,1040455772629557383),(257,8523422700980246069390),(260,15369437304),(262,4722929499347882590261),(265,12416393279),(277,1116994424628682904),(281,33248374904215516744040465),(288,819754099772031030),(290,8855446083207178027152),(304,127007553347719),(323,14794739153262386675778),(335,125908511481958),(339,936862535705477262),(344,1035945575865450695),(345,963883583378350214),(346,1035941177416278150),(347,69521130771167260737863874),(348,1035945575865442438),(349,1044962121035858055),(361,3948031106177258872846),(363,68916594069877852527411339),(366,113263389532298),(370,1121520016703463627),(375,963870935705796694),(379,4722659250934311673873),(381,113813011087535),(387,119309226336310),(403,72846267097940547285344390),(404,8412670175645416308881),(409,1121523865061089449),(416,1013427025824710702),(421,117661972979858),(422,1085491219147604166),(424,968379483135492160),(433,596757225045801650684908077250),(435,8486326530506415587462),(447,4353949547791886106646),(454,684627416971264024),(456,4464539943539593912337),(458,3947882487940049682479),(460,968375636992245823),(467,8412683683694915371161),(470,8301953677456122576942),(471,1049465171377447046),(474,9187505488733100589209),(475,1044962122311000233),(483,616559428347311871236395253798),(491,38690238458685344318971933),(495,1026942224498704541),(501,8486326528305781686415),(503,1040450275608486035),(507,963870386017198219),(513,1859778),(514,118761685926041),(515,127008760782983),(530,74962256293719262833090758),(534,508960090515767313),(535,616563661100750440629039333570),(537,132506654998729),(544,1080992019110232232),(545,1117020816129196200),(546,1117024664621220008),(549,8892357587952331268290),(553,4612230989720588845085),(554,64682254224825620470652957),(556,16108069036),(557,130307430523052),(582,1085481323341619342),(587,136355079839911),(612,75264487744119319828267208),(613,7896030706951422820438),(638,136904768684244),(639,427877702755115056),(640,1035947225669755014),(641,125908444364895),(642,544987786076618777),(643,14942313105852063088706),(644,1035908187906162790),(645,15052993570294320398402),(646,1049453076279804105),(647,7896134285344537362527),(649,80273610948722),(650,1080944184179867760),(651,1121523315976560841),(653,702641815480746012),(654,1116972981198831736),(657,1121528813870399654),(662,562985691509096496),(674,544992735892537400),(691,80273610948714),(696,544971292731129894),(707,4353954082181329248306),(709,819735405792378934),(710,80273610948666),(711,117661569466463),(712,873799495061913738),(713,927821796849270862),(714,32342270911882144547913745),(715,33249260492067685570043918),(716,1008886590141939808),(717,4612167936026263920666),(718,64685206127272410331078795),(720,4722897966456460001342),(721,74962293182703809416749256),(722,564559297937638673671957897362),(723,98967590600828),(728,75264044999737504878420162),(732,1121528813870399686),(733,105565331505215),(734,7933045822529712865423),(735,508960090515767375),(773,963883579619401744),(787,1085489020191482032),(801,1026938926433427591),(816,69520355899816578129445020),(845,8264925050529462878257),(846,131950053392449),(847,864786795631353905),(848,126457662546031),(849,1026942225639678146),(850,113813011112078),(851,1121523865061171369),(852,131956831797359),(853,4722659250934043238417),(854,35667370426252419142180911),(855,9150621011627119288416),(856,9150621011629736509529),(857,508958989057720337),(858,38689795484596856279998481),(859,74961665885277126497132602),(860,4464634545523806371905),(861,797233348962942992),(862,4722911454162846089241),(863,8855473062466563088465),(864,4722897969754994884670),(865,1035943925054292115),(866,455617249380839685924370309218),(867,74962256293719262832951494),(868,14429610126),(869,810742502202163314),(870,68916778559838786648817806),(871,33249260347934903160397866),(872,8412584591307564245127),(873,4722875442960160981009),(874,113811266068646),(875,12214345791),(876,136354878636151),(877,131956831281259),(878,72543814277603306002309264),(879,1117006520397512823),(880,136354878374007),(881,33249407921889691860066318),(882,11677474879),(883,118209782169742),(884,16443138194),(885,576529476142719024),(886,132506722082992),(887,1080959577744744497),(888,118211527385238),(889,1085495065357689003),(890,38690090871220856651710520),(891,98967590600762),(892,72846267160992591470190726),(893,4722929468561355661368),(894,1044962122311065775),(895,559606930624056423382736355374),(896,963850593868234838),(897,819733752497750062),(898,657604169671082030),(899,6715272446999947296814),(900,810742502202163258),(901,123153960140865),(902,80273610948732),(903,864771402066083904),(904,8412728729037776216258),(905,1040449725382910154),(906,914336286801248320),(907,8264798949191549976654),(908,819754099772031039),(909,1008884938055467054),(910,819735405792378943),(911,963883581632667694),(912,9187564043225576104141),(913,11677458487),(914,8412526042313250930856),(915,1080981572138434655),(916,7158129430352400441490),(917,100067437764751),(918,963875885588340800),(919,792729753295634571),(920,9150548936445525671993),(921,1040432131183337622),(922,9150593984536427307062),(923,1121530462063755417),(924,788212957448323207),(925,810743601982406702),(926,113811266068650),(927,118761685434515),(928,544999333566079032),(929,1040449725315334291),(930,7932924192900087103622),(931,96217603424395),(932,14430003350),(933,864790096045736000),(934,616566683083154481839636349067),(935,113811198787734),(936,136352327721024),(937,117660630048832),(938,1085473625686343855),(939,1116977929001156728),(940,72846045570359781437407376),(941,136352327803005),(942,869292043183980590),(943,9187528005075795230806),(944,136354475286653),(945,1035945575462789254),(946,37783396492999085888364600),(947,1044962120432017583),(948,1040432130981970062),(949,69521130771167260939190466),(950,85766269542459),(951,1035913683047817277),(952,85769557909565),(953,864787345521631296),(954,15503745190),(955,8892344067255361183910),(956,132506721845420),(957,1085495067303862445),(958,972895731307430035),(959,74962293209726508034556072),(960,16107036775),(961,8854874056227392274449),(962,869295345141883022),(963,14362271847),(964,16711983288),(965,132505715417264),(966,72543814295617704243101838),(967,16107552879),(968,8892357580805304344770),(969,123156980162656),(970,1080987070167130256),(971,38690238458686994794610744),(972,596758433824011280628315455632),(973,1040445877024571527),(974,562985691710423069),(975,38690238422646651493785617),(976,4401815256244570643064535446126736),(977,427877702486581265),(978,4243030393119402549274),(979,1085469226834428073),(980,7084382987553988771984),(981,105565330604095),(982,1040437078246555711),(983,127008761258150),(984,873797845257437327),(985,75264635363109006095352008),(986,8892204438074592379026),(987,15906472108),(988,4464621029226829250616),(989,37782879894063338901184538),(990,35667554709024130031992854),(991,33249407921889691792883726),(992,12886327359),(993,522480785270915135),(994,6161744005855072501830),(995,1117015859333111863),(996,477901681466575922854413778958),(997,1116998267818156087),(998,4722929468561355571229),(999,1035941725024346255),(1000,7896071221203106996288),(1001,4722929496601250979869),(1002,8486466158039661658246),(1003,12885958753),(1004,1040440378459996224),(1005,4722929494952654897212),(1006,4722929499351238279228),(1007,936862532081139847),(1008,69823804974949734867583110),(1009,4612231018861203963954),(1010,8486466149785069477952),(1011,101716571013289),(1012,559613582889264607680499859520),(1013,123155705282656),(1014,824250001677009043),(1015,35665710034614558912618518),(1016,8486466158035635101830),(1017,11879669898),(1018,338961285132181299076296216168329539731515),(1019,132506655072457),(1020,563002184586190904),(1021,4612113896130075877401),(1022,6161743979463638966294),(1023,72846488431803294284234808),(1024,1116976274834137143),(1025,4243246591742992531498),(1026,977398780709625990),(1027,96217603424391),(1028,72844901903755158689751196),(1029,1085473625417785500),(1030,1116988373153439787),(1031,4722884457306241294398),(1032,14161445043),(1033,1080977166776803345),(1034,8117513261617339646090),(1035,118209782177926),(1036,576496490391142429),(1037,75264524628591471295561922),(1038,4722929496601989488669),(1039,1067423488820543548),(1040,10402971706),(1041,4722911454162846146608),(1042,7933045803833653018759),(1043,96216797241383),(1044,35667554709024130099240998),(1045,828762948898046099),(1046,7158124910807975280774),(1047,85221144272959),(1048,5571448169104933314598),(1049,103915594293390),(1050,96218677321870),(1051,5030609568039029571890343912325258),(1052,134704537428114),(1053,869298094457880745),(1054,9150287705671201398812),(1055,96768768655495),(1057,35666521691354353029759001),(1058,1085491220020134095),(1059,96218408771726),(1060,8596759265629327523896),(1062,4722911481653858385982),(1063,72846340947976033335263408),(1064,1080943079768596527),(1065,864776350405279808),(1066,554630386601943883225057583142),(1067,990909029567119507),(1068,9150449786876590481433),(1069,68917073730266362789060802),(1070,1085494518957662409),(1071,113810661916807),(1072,1121520016703504534),(1073,544971293200973880),(1074,74962293209726508034818248),(1075,118210788769934),(1076,968365739173068935),(1077,118208708329607),(1078,8412728726839155589314),(1079,1040449725315760270),(1080,4353940568632795340862),(1081,8412728729038313029826),(1082,7084252354570109820987),(1083,1121523865866666196),(1084,34156213111191290666688526),(1085,118211594215559),(1086,8412710712439907877058),(1087,8855446067811665559598),(1088,10067533966),(1089,114363102478511),(1090,1085485721589465289),(1091,563012083009732682),(1092,9187505493132019597506),(1093,8855301946026721869968),(1094,968389382498336903),(1095,1085495068847743184),(1097,596757225045783636285458874541),(1098,4612231018861204095058),(1099,132506722107596),(1100,1040449725517127830),(1101,9150449853405299318936),(1102,114363102093451),(1103,114363102445713),(1104,5571448186699267104838),(1105,1085494518957400233),(1106,1026944424931295426),(1107,4722911471757179977753),(1108,8596714223584733315142),(1109,4722803383716452884497),(1110,35667112131297494145032214),(1111,4722929486155689426973),(1112,4722875442960161013777),(1113,113809789468811),(1114,936862535503929483),(1115,1117015867454570701),(1116,114363102478471),(1117,52594029082358659680763950),(1118,69521204589670402503540930),(1119,1121520017039089872),(1120,123706735591470),(1121,123706735583278),(1122,8486331036855090659496),(1123,616559428347311871236395253830),(1124,4611978786491987279914),(1125,130307229155533),(1126,950360688727310483),(1127,1121523315976634537),(1128,1044962122311065769),(1129,1121523315976364201),(1130,70126220951341723301773506),(1131,1040455772629418119),(1132,1121530463808970968),(1133,936862535235461255),(1134,41210611666414574447604504961240686730),(1135,8855486620552901755047),(1136,616566683599825468032359530663),(1137,544999334170386520),(1138,596758433233287575521941274694),(1139,101167351906355),(1140,35667259750294327170621519),(1141,824254948606820487),(1142,436897547668676625),(1143,1040450275608510671),(1144,1121528814205984976),(1145,4612217505313207337022),(1146,1121498023718281262),(1147,544971293200973849),(1148,7342299588977828159502),(1149,4722659250933976137753),(1150,1121530462130938039),(1151,4353868498943659786262),(1152,436900847076180033),(1153,4612217503662865915966),(1154,16443449524),(1155,132506990485680),(1156,534855082416361340200658010191),(1157,1121523865128206516),(1158,9187564043226448634064),(1159,828762948696940713),(1160,4722659250934244573213),(1162,4722929499351238246456),(1163,132506722107595),(1164,4612231017211802476632),(1165,7785057475544413298758),(1166,833236304170303536),(1167,4464621024826768957457),(1168,4722929496602325114940),(1169,75264635254966529005436976),(1170,1026919683100868776),(1171,1121523863249158325),(1172,4612230989720588623897),(1173,4722884457306845331518),(1174,1121523315238314134),(1175,616566985868164851538708725954),(1176,7969961829223548510375),(1177,1121523865061171383),(1178,797207507151323195),(1179,130305953980554),(1181,75264192600716640590872729),(1182,614091105752709611690147807435),(1183,1044962122311327951),(1184,4722929486155689361437),(1185,833236304170303548),(1186,9187505488183881703623),(1187,4722875442960161013839),(1188,1121502422705299632),(1189,8560329705972183711912),(1190,100616455241874),(1191,127005875126407),(1192,75264524651118265860980930),(1193,9187505488733838868674),(1194,8117531279314249793682),(1195,70126220951343373106135234),(1197,1121523865866707160),(1198,9187564043226448634072),(1199,1121528813668991177),(1200,69521241478653850850771138),(1201,35667554925223303713710150),(1203,9187564044322335940742),(1204,7342335617775384059926),(1205,9187564043226314367183),(1206,66498853124626031253307535),(1207,8117513262166759915670),(1208,9150598489787470610632),(1209,436900846807679039),(1210,100617395003543),(1211,4722929496601250988061),(1212,563013732343996476),(1213,4612231017210124427320),(1214,544992735422570552),(1215,4612231017210392862780),(1216,950366185211486346),(1217,972895730904776839),(1218,113261912383542),(1219,6715321993193187229750),(1220,4612122919274195460125),(1221,477899866011878737894200442934),(1222,9150404751430072582169),(1223,6161743979463571816470),(1224,67706561089774499316498486),(1225,68916704750337343626526855),(1226,4464621025928226742289),(1227,819741454247182390),(1228,4722875425365827223569),(1229,4722875425365827223599),(1230,6715258910908740976686),(1231,114363102445743),(1232,1049465169229701254),(1233,1085463728873414798),(1234,4722929468561154236433),(1235,1085463729074946190),(1236,10268860558),(1237,932356186829086859),(1238,1040428282691272873),(1239,131953610055734),(1240,8486322025257252274310),(1241,8264961079324334219318),(1242,96218408665226),(1243,8855256889683039871030),(1245,52231164887096),(1246,4058770143806306607151),(1247,8744252145727787458607),(1248,7933036814230610911367),(1249,68916778550831587394076811),(1252,8596714223584733315110),(1253,7969961822627082592394),(1255,571996609764096025585397456918),(1256,4058765635257266298927),(1257,74962293209726508034547885),(1260,32342270848831749764554766),(1262,13893132463),(1263,8265082710607321956496),(1264,4722659250934311739417),(1266,873796744135131270),(1267,3505174140419878133785),(1268,532376785629993634439898423430),(1269,113812742463643),(1270,932341341341573255),(1271,532377088673105276788441964678),(1274,8486470663288824971398),(1275,8486470661086043594886),(1276,1040432681274695830),(1277,7342335626572550955046),(1278,4722659249284171669521),(1279,4722929494949836054545),(1280,968391031765778567),(1282,914291204677189674),(1285,869295344537747602),(1286,5387070839946763231283),(1287,1040455773166624934),(1290,69823804979453883109982342),(1292,828762948830937234),(1293,8486326528305781686406),(1296,4722875425365692997679),(1297,648580472641036335)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2400952,get4 s2400952 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2400952 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x7fa1f1c003129d 0x1f04116813703a2 0x22ac2f6459f8426 0x53441f87c08b67) (w 0x282a2e0c21702a6 0xe642e0859f0006 0x6c434483f8176 0x20fe1cc80bb107e)) (q (w 0x1f04420c1371299 0xe64001883f0436 0x1b5c3d543998176 0x1ac032871c8f57) (w 0x1eac138818e8e3b 0x90241fc3990e3a 0x26d2384c70904ae 0x100c210484b8012))) (q (q (w 0xe044fa84bf10d3 0x1c41a480110006 0x20fe41f80b31096 0xd241c0838711d9) (w 0x1eac07e85d51097 0x149c12b87030166 0x95c0bb818d00be 0x224438e818c9123)) (q (w 0x95c12081a11123 0xe643d58223044e 0x21ae435810e9157 0x22ac0b081890d92) (w 0x89c12b85cf0482 0x20fc1cc87ab0446 0x2cc41080e88483 0x58443548ab8006)))) (q (q (q (w 0x88c4558709031a 0x9c441f85eb044e 0x1c2612083990f56 0x1c74073884b0bd9) (w 0x14a42f8870900e2 0x9043d580f901fa 0x9642e442418732 0xe64120872311ea)) (q (w 0x17941eb85e08483 0x3bc2b5825709b2 0x178c3d580fd0baa 0xf5e1cc82570482) (w 0x139426c80710b65 0x592384c3970e46 0x1c760a681430002 0x8ac38e8709031d))) (q (q (w 0x1c8c2fe82130a96 0x1c435b47098b92 0x5944f485b28d6f 0x1c2435b818f0276) (w 0x1c8c11584e509b2 0xfb403a83990b92 0x152c12085fd072e 0x6322d9c21307ae)) (q (w 0x172439185b30d6e 0x9041f680750732 0x1e0a03ac21307ae 0x1eac2728075035e) (w 0xe5c1cc85c90e46 0xf5c2a582410bfa 0x3f43d540758426 0xf5c03a85f10732))))) (q (q (q (q (w 0x1d407c852880eb 0x1d61cc87ab07ae 0x1d12120c0b9100d 0x16c3a243d78176) (w 0x3a202dc0bb00aa 0xf5445345b380e6 0x1504249853c8d6f 0x1c761cb897a8e13)) (q (w 0x25e2391c4010bb5 0x136435b480788a2 0x4ec0c746b789ca 0x6400f818e907f) (w 0x131416588de9097 0xa3c470486b8986 0x229e43581cd06b2 0x592455c2930671))) (q (q (w 0x1f9c470c18f0076 0x1f9e0a9814d023a 0xa3c144844b0865 0x24e6218847c9227) (w 0x139a4a7c04f0319 0x112c1ff495989f6 0x25ee250841492cb 0xc324dcc3cf099d)) (q (w 0x9324e2c32d00c6 0x1a62125c24b0246 0x9363b0866f09e6 0x1c2e3eb870b0c11) (w 0x152a3b0c21b03f1 0x17923ebc5fd071e 0x6bc2ef831d1316 0x3e429380fd0baa)))) (q (q (q (w 0x13140ef824e9317 0x271e12b85d300ea 0x22424e6c0231395 0x262c13989c702d2) (w 0x17541c585d300ea 0x13641c380ef01fa 0x16a412885cb09ca 0x1112448c25704b2)) (q (w 0x3f42ea498b8592 0x22442f18397138f 0x95c12885cb0a92 0x2dc09b80249123) (w 0xe3c2ab49d580d6 0xe2c33649d78712 0x15524ebc9d70ac6 0x20424edc651072e))) (q (q (w 0x36407449e383ae 0x180c3b9810d13d3 0xa7420c49f184a2 0x3a403884198c0a) (w 0x4dc30789f1011e 0x7ec0fe812b0272 0x27c612884e309be 0xffc4b282c911bd)) (q (w 0x13141ad81cc93e7 0x110423c818c9407 0x280c1ff4a078592 0x25d40fc8139140e) (w 0x1c3c073874b02c2 0x10a44f880b70162 0x25d61288607098e 0x8fc09c89b913e5)))))) (q (q (q (q (q (w 0x75c24a861903f2 0x180c30684d912ea 0x124412880f10ade 0x1ba24bac4c7098a) (w 0x26e60fe81f90162 0x25d62628975025e 0x2dc38787b50e99 0x8543a586030162)) (q (w 0x275442949f1843e 0x1ed422082c3059a 0x27c40ff80e9011e 0x87c10a874b0c06) (w 0x184421489628f6b 0x1c4302829d0c2a 0x138c26f860f0f6a 0x25d412880fb0c0e))) (q (q (w 0x1c415987d88f6b 0x10dc3a689b500d6 0x94407d87b50862 0x94430188688f6b) (w 0x185424887c290a7 0x201c30947c384a2 0x39440a4807834a 0x201c0c7806500e2)) (q (w 0x256c43b823f0526 0x18343e1833f0c32 0x185424886110802 0x15bc26088530c1e) (w 0xcea3e1c25101e2 0x21dc1ff828f0526 0x1f0c304480792b6 0x8543a587b504a2)))) (q (q (q (w 0x9443048975043e 0x1d8c4f580e88f6b 0x21dc403828f00e2 0x11f23e1c2510c1a) (w 0x8fc3e181a5103e 0x124412884d90c32 0xbec30247c3897a 0xb241958440900f)) (q (w 0xebc20c8071061e 0x137c3e184c10852 0x15bc30b860709c6 0x183c09580fb01e2) (w 0x364086441984a2 0x207e07487c381ae 0x4e40f981370831 0x87c10a874b0f6a))) (q (q (w 0xe2c30b860912ea 0x22441c38607071e 0x1b9a3dac2510a9a 0x4dc3b9874501b2) (w 0xe040fd81fd0126 0xe1c3da80bb0732 0x19723dac89104a2 0x18fa429c9d713b6)) (q (w 0x7e2434c5530716 0x278c0fd496383ae 0x1d1438049d58702 0x1d410d865c93b7) (w 0x3644ed813703fa 0xe5c1c580e301ae 0x86c4eb855493d7 0xe3409b81fd00ea))))) (q (q (q (q (w 0x27c607180d701b2 0x1d410d89d70ca1 0x38c3f5813703fa 0x224407e89f113d6) (w 0xb641e649eb8f6a 0x28141e649f187b6 0xdf416188bc93e7 0x1941a4810c9407)) (q (w 0x1b9c120838103fa 0x2ec1cc8a058e92 0x73421d87988733 0x1e6647e8933114e) (w 0x19442ba87d30cbd 0xe2c2ae4a0989b2 0x1f4c2b24a0b8cce 0x27ca508c38b0a86))) (q (q (w 0x122c244822f067e 0xf3c20084e309be 0x19bc335823f099e 0x8be26c8a110aee) (w 0x122e2b0838b0cd5 0x19924f9c4d91421 0x282450589f3045e 0x224442988fd0922)) (q (w 0xe640778139070e 0x3f41c3889113d6 0x214c47e89b90f6a 0x1ed407e89eb0732) (w 0x214c10d83871122 0x22441c380fd0732 0x2812117c9eb0f6a 0x5cc3cc43998176)))) (q (q (q (w 0x4e40eb82730e4a 0x7ec0388187025e 0x23f43c480e903fa 0x1ed6005810c8f33) (w 0x26a4dcc03b0315 0x7f40fc89eb8116 0x281618282b493e7 0x23d447e80bb13a9)) (q (w 0xe5c1c585c50b6a 0x1f042a380fd0b6e 0x9641c38891045e 0x224607a87c0845f) (w 0x185c1c483a70c0d 0xa3416682c5098e 0x7f409781370056 0x29c301860d070e))) (q (q (w 0x13143e886168057 0x2241aa835f080a 0x3cc075802b0192 0x182405381fb070e) (w 0x224407a82130f56 0x8bc07b822f04a2 0x22603489ee8057 0x63a117c9b9031d)) (q (w 0xc3a162c15702a2 0x1232166c3af140e 0x10f43bc4355851a 0x101614e88fe874f) (w 0xa5c20583b90981 0x164a246c291081e 0x12a3e8c10d13ba 0x11a43714037806e))))))) (q (q (q (q (q (q (w 0x1b8e14983b88097 0x2602201c2850805 0x1fc02848918506 0x116e206845a80ff) (w 0xbba46fc40b11bd 0x13bc37542ef8176 0x1f7627487dc8dd7 0x257a3edc4eb0fb5)) (q (w 0x14443f48f58522 0x836274820c90ff 0x132a2dfc3e70b7d 0x13dc4a344cb8dce) (w 0x24562748914928f 0x27fa044c0010111 0x1e24435495f89f2 0xe9e08e83a690d7))) (q (q (w 0x224a274c4e91099 0xa343b5484d824a 0x224e27784ce8ed7 0x5f24bbc4ed12ed) (w 0x94c47d417d84aa 0x260600689c291f7 0x23224c9c0071325 0x117447948c984a2)) (q (w 0x270e27983f49373 0x1ffa3d0c0c70f41 0x127c4e747ff89ea 0x1fd612887f4939f) (w 0x26f21f3c3e7128d 0x13bc4d2494788d2 0x26f609289d2934b 0x16824a0c4ed1281)))) (q (q (q (w 0x13dc22a49d38942 0xb3641a82cc88ab 0x224a3fac4fb0fe9 0x8043ce49d58486) (w 0x136407e899093df 0x264612b802b09ca 0x1ce24ffc4bf08f9 0x1c9239cc0bf07ee)) (q (w 0x8ac1394a0983be 0x26464c887aa9423 0x284e0c880430fe5 0x285e189830d031e) (w 0x63c0d681af136d 0x16a43d58a170ba2 0x26de4c8825704b2 0x1eac07c80fd1365))) (q (q (w 0x26824d9c99104ae 0x28760118a17883a 0x3f4293831d0ba9 0x120450fc5df01f2) (w 0xc4c1878a1d0f56 0x95c4d985d11322 0x6bc50f49b3936e 0x9642d487ab1366)) (q (w 0x271a4d9c99104ae 0x1eac4c889b3133a 0x1cea12bc25704b2 0x11fc20581730e4a) (w 0x136445749918902 0x15a42e389b389ca 0x3f4077802b0b6e 0xc642a049b784b2))))) (q (q (q (q (w 0xc642b949c78c9e 0x271c4d98a1f8a42 0x5ac0b24a258056 0x634514c043144f) (w 0x23f2515c0711106 0xfc22186e70772 0x1edc0b2828d0526 0x9cc0ef8a2d82d6)) (q (w 0x4e40b587250422 0x95c0c7818d058a 0x10043354a2f8816 0x199427184df082e) (w 0x28c612b812b0272 0x199c5188a270315 0x28ac5128a2f00ca 0x120423f8429136e))) (q (q (w 0x3d407c80fd01de 0xac4d949b78626 0x62c1178a26944b 0x28c61088272945f) (w 0x28ce10b82110e49 0x1c3a51ac28d0f6d 0x53a51bc00d0022 0x1edc042828d01e6)) (q (w 0x6340b58165006a 0x78a0a7ca2f00be 0x110c04b84bb0496 0x3dc07881f303ea) (w 0x3a414682931196 0x5ac01f87b70e96 0x4e40048065031a 0x7ea04bca2f025e)))) (q (q (q (w 0xa340e58443042a 0x25d2465c7b70e96 0x12b444489cb0832 0x4e43068443056a) (w 0x1c3c0588a37025e 0x95c12887c1026e 0x28e611f87dc92eb 0x3c41e7856f0c2a)) (q (w 0xb2c21d89650c2e 0x232c22b8975051e 0x182404b870f0162 0x28dc0a7852b0632) (w 0x181409c812f026e 0x120423f8a2b145e 0x1f04306831304ae 0x25e4db82510c32))) (q (q (w 0x27220a7c0b11055 0x11f430784e309be 0x63c09586110802 0x5940b586150c1e) (w 0x9440c7818d0272 0x20ae12b80090f82 0x139427185970c1d 0x1c4302804f012e)) (q (w 0x232e12887c11056 0x1f6415984030f5d 0x20ac03888cb0272 0xc3e0825106c2) (w 0x1c44fa47d984ae 0x24c047813901d2 0x181c03a81fb0b22 0x4400480b10fb2)))))) (q (q (q (q (q (w 0x1f0412b82510006 0x20ae45080e88fb3 0xac27284df053a 0x1b9c30381390c1e) (w 0x63c09b870f007e 0x1f643b98257031a 0xbea465c2510f82 0x1812193c883064e)) (q (w 0x10c37383271196 0x4e409b870f007e 0x1f643b9818f031a 0x1f6612b82510f82) (w 0x232e27284df06e1 0x232c4bac3f50ca1 0x25d24dbc4e509b2 0x139426c89b7053a))) (q (q (w 0xce24bac0970056 0x11fc48384c50dc6 0x77c3bc8a2d0efe 0x3f44ba86710e4a) (w 0x7cc053827301f2 0x4e43ec8785013a 0x6340b08257031e 0x26de0e981fa92eb)) (q (w 0x2726519872504e6 0x95c373897501d1 0x20cc4a4877e92eb 0x1e140c6812502d6) (w 0x1662516c18f0272 0x2c407e8509080a 0x25d407484cb013a 0x137c0c78139026e)))) (q (q (q (w 0x25d63ec82570056 0x3f429288ed0b6d 0xac12c897501f2 0x28942b945258fb2) (w 0x3f4077864f0c82 0x197a292c7d90a4a 0x25d62ba86511282 0x27d251dc03f02c9)) (q (w 0x1d40fd87450126 0x6345168a3a8e8b 0x149629287d904ae 0x25ce01584e512e5) (w 0x96451dc5b7012e 0x14963ec852501fa 0x50251dc0fd1475 0x28f64f9809b0006))) (q (q (w 0x28ec3ec4a3f83a6 0x10c1934a3b84b2 0x27240a780bb105a 0x27745168785031a) (w 0x49c0c781370272 0x9b40778a2d049e 0x102c206847c9393 0x28cc4e482729483)) (q (w 0x149451d8a2d1482 0x26da292c7d904ae 0x95c108827301ce 0x1e624dbc7d90a4a) (w 0x39c19c87450dc6 0x86c07a80fd01ca 0x11f448381390886 0x26440b481730316))))) (q (q (q (q (w 0x1ac038825704b2 0x1c94292805f00ca 0x1b8e3ec8a41136e 0x4e44c8c403084d) (w 0xace48389bd0566 0x2726327829d0d09 0x25cc38d85970cc9 0xacc4ba8a2f0272)) (q (w 0x3f407780750436 0x26dc39286e304e6 0x95c12c84e509c6 0x1f64520804f012e) (w 0x25e292806b00e2 0x85c13980ef049d 0x95c04b811f023a 0x7f204bca3b0fb2))) (q (q (w 0x23840c542b38032 0x1b8e51a84428a4b 0x183c2cbc5970c0d 0x4e443547d980ea) (w 0x25d607381fc91c3 0x21e24dbc8e1031e 0x18142958879853a 0x138c027807100be)) (q (w 0x4e43ec4a2d89ca 0x139427181ff03f6 0x95c3b980b1009e 0x181402f852b0636) (w 0x1f6612887c100e2 0x28b61288a2d0f81 0x1fa630384030fd2 0x1c44db807503e2)))) (q (q (q (w 0x184c3ec825700d6 0x28ce12887c1012e 0x183409c81f1114d 0x184c3ec82570396) (w 0x28d612887c10ee6 0x100c2108a2d0c1d 0x27cc03a84bd0c0e 0x184c3ec82570396)) (q (w 0x9443e08773012e 0x12f604b8a351466 0x95c09b8a37103d 0x22843ecc2510f82) (w 0xac27284df053a 0x12f40c781390c1e 0x207e12887c104ae 0x2ec373803f0e89))) (q (q (w 0x94417a881f0c0e 0x63c09b8139031a 0x207e3e08257097a 0x1c3c450c0430fa9) (w 0x18143ec80b10176 0x4e40c68251103e 0x95c25e818f026e 0x28244db44bd8f82)) (q (w 0x8244a487851066 0x3f443f821b095a 0x12f412b809704b2 0x964461887e8fb3) (w 0x1e640ef8904903f 0x3f407280e7136e 0x207c10d894901f2 0x95c04b84bd0fb2)))))))) (q (q (q (q (q (q (q (w 0x1e6647081fc897b 0x2dc2c885c10b3d 0x35c3878007026e 0x1f0412b825101b2) (w 0x28dc08845c181d2 0x63c0c68137007e 0x183a3ecc08f0ee6 0x7ec3d682010dea)) (q (w 0xac26f84d903fe 0x25c30987d90c2e 0x94412b87c1097a 0x1ca601f87288f5b) (w 0x2dc0588a370e1e 0x9443e082570f5a 0xa6c14e88068f5b 0x4e4021860f1196))) (q (q (w 0x1dcc387818f031a 0x2dc05d80b10c0e 0x1f0412b802b013a 0x1eb407487d984a2) (w 0x56447c8766900f 0x7fc10981d1045a 0x95c27284e303fa 0x17c295831b009e)) (q (w 0x1f643a78605100e 0x25c12886130f5a 0x165a40fc7c1097a 0x1394271860f0e8a) (w 0x1d3c302831b04ae 0x207a2cbc2510f82 0x19429585970272 0x201c027805f00d6)))) (q (q (q (w 0x184c3e087ad0fb2 0x165e04b825704a2 0x111621087af0889 0x1f6610b87ad8806) (w 0x165c25e809703fa 0x1f640fc480784ae 0x8bc403801913ca 0x25c12b8775031e)) (q (w 0x1bd23ecc597097a 0xac37ac4df09b2 0xfd433248078402 0x14dc322831b01fa) (w 0xac27284d9100e 0x21e429f48078b2e 0x201c32686830cba 0x13c25e84e509c6))) (q (q (w 0x23b4334480780ea 0x201c29d864901fa 0x25c015805f00e2 0x25d40c787d90b2e) (w 0x19423ecc18f04ae 0x138c299871b10f2 0x1c6e027825909ca 0x22b2403c02b11d9)) (q (w 0x101240fc4e509be 0xac4be440589be 0x230e0a7800e90f3 0x190447cc9fb133d) (w 0x1abc33285330636 0x4ac25e84e309be 0x3f412b87d90272 0x25d6189859701f2))))) (q (q (q (q (w 0x14fc297842b11f1 0x25d435f8317063a 0x12f404b84e309be 0x95c3ec81390256) (w 0x12f6189859701f2 0x145405880d70e9d 0x1c4441818d0086 0x12f4334853b1026)) (q (w 0x1f6409b80970626 0x165c07c80fd04ae 0x3f41fa8668897b 0x136401580970b2e) (w 0x1d8a47cc4bd09ca 0x25d618886a50dce 0x22024bec043007e 0x6344be810d0162))) (q (q (w 0x4e409b807113ba 0x1d124dbc2570fb2 0x25da4fdc0b10012 0x282611f89778926) (w 0x1d1403287c30dcd 0x4e409b80bb0e92 0x95c3ec89730ca2 0x26dc25e859701fa)) (q (w 0x2743f580e88e8b 0x190438d829d1196 0x1d141b089730cca 0x1f6409b81390056) (w 0x26dc47c84bd04ae 0x12f62cb80fd01f2 0x165a38dc02b11c5 0x12f412c809710fe)))) (q (q (q (w 0x21fa04bc59701fa 0x96412885ad07da 0x3f42db44bd88e2 0x96412885ad097a) (w 0x96412888c0897b 0x165c51285b68b2f 0x9442d680ef0ad2 0x16b425e875d04b2)) (q (w 0x12f612c809704a2 0x4322b4c4310985 0xb6c2cbc591026e 0x277412b814f0b6f) (w 0x6a40d1874b0c0a 0x1d161288097097a 0x1d3c3ecc1f30321 0x1fae441889d0086))) (q (q (w 0x167e12b80b70b3d 0x2c441b86f50c1d 0x95c015859f0e1e 0x185c1098201097a) (w 0x95c10a87eb04a2 0x6a40d1874b00be 0x6a625e8251012e 0x1bd605880b71059)) (q (w 0x181444181a90e89 0x6a625e82510a56 0x68412b88c30b6d 0x14bc4ee8535034e) (w 0x9c425e8097035a 0x6a40d6852f1106 0x12f404b831d062e 0x3f429541a98626)))))) (q (q (q (q (q (w 0x230c2cb45358a66 0x198c32089dd04e2 0x16de0d081a701fa 0x10623a2c8eb0e1d) (w 0x48c160822d095a 0x1d409c81c50ec6 0x23c0fd81ff029a 0x1d3c07b87450006)) (q (w 0x1c44ee899f0dea 0xc6c2db86050c12 0x25c12b82510a6a 0x6a41898471097a) (w 0x6b407d8608829b 0x12f404b8251029a 0x232c303414d8352 0xa6c3a786e7013a))) (q (q (w 0xc6c302899f113a 0xac30480fb0a56 0x6a4189825704a2 0x3f420cc4bd00ca) (w 0x232c3284535829a 0xa6c3a786e7013a 0xc6c320899f113a 0x10640d685350a66)) (q (w 0x95c015814d00ca 0x6a418984bd012e 0x14cc18d8640829b 0x130c0eb81fa8353) (w 0x14d620184208833 0x20b22dbc1390f59 0x1b4400587eb801e 0x20de0d081a70252)))) (q (q (q (w 0xac26f84d90965 0x2c00785089183 0x23e60d381a10da2 0x23e24dbc42d0cc9) (w 0x23e6338860f0422 0x1472512c211001d 0x19e4002800b001e 0x54c0d082110436)) (q (w 0x1dcc3a28256945b 0x3a23a2c251097a 0x36425e82570fb2 0x12f40b387730e8a) (w 0x54c12b82150e96 0x1fa23a2c251012e 0x1f6612884bd00e2 0x26d23f0c7e1084d))) (q (q (w 0xc25e80090fb2 0x22023ecc0750e8a 0x1d1405887d9030e 0x95c1288a2d0c2e) (w 0x2b23a2c4bd012e 0x1bd43a780ad8162 0x1f664ee80710b2e 0x100c0b088d30389)) (q (w 0x1f5444187690106 0x406c82db0dce 0x1fa630280710fb2 0x3ec0e2811f13e5) (w 0x1f8430784050c12 0x1b9c04e86070806 0x1fcc01f81fd0002 0xac0c2818302ce))))) (q (q (q (q (w 0x12f423887e905ea 0x10161288257012e 0x137c03280d91055 0xa7425e802b09ca) (w 0x220605880e89057 0x164408681870f86 0x1c2cb4a2d946e 0x183a516ca2d0006)) (q (w 0x1fa420287691056 0x364373860708e2 0x95c04b8a2d00ca 0x94430b8251097a) (w 0xbc402644058e8a 0x14da178c045079a 0x1fa601584e5136e 0x1394320842d0a5d))) (q (q (w 0x115432849b78056 0xb6c17844558aea 0x20ac41c89b705e3 0x1da40c887e911c2) (w 0x1d140d08009035a 0x3f4077845508e2 0x95c06c86e7080a 0x115604b84bd00ca)) (q (w 0x11041dc86dd0fc1 0x1ba447e84c30596 0x11540c1804303f2 0x2400081ad0806) (w 0x3f407480a70dce 0x19406c8745034e 0x12f42388097080a 0xfd4336445584ae)))) (q (q (q (w 0x139426c80fd08aa 0x1156202814d0056 0x230c2cb80070a39 0x38c3cc46dd8cf2) (w 0x25e41e78491079a 0x159c228823f0fb6 0xa0414184710e1a 0x165c00380ef0a36)) (q (w 0x115436e87891186 0x10140d081a70e8a 0x101612b8097097a 0x1c38082ef0e91) (w 0x2304249866e88ab 0x1014256866b0d5e 0x136410889f907ea 0x53412b802b09ca))) (q (q (w 0x95a36ec4bd01fa 0x9c436e80091432 0x102449246dd812e 0x23e409c81ff0842) (w 0x80443c84290856 0x684202825704a2 0x1d1604b84bd034e 0x165c0c380ad01d1)) (q (w 0x95c094874503fa 0x25c25e81a70342 0x3f44b98598815b 0x8440a781fd026e) (w 0x53412b86dd015a 0x61c2e040ad897a 0x12f404b825703fa 0x53620284ad015a))))))) (q (q (q (q (q (q (w 0x10ac0ff81390c1d 0x54c116887903a2 0x2b40a682010426 0x12f404b825704a2) (w 0x23fa056c405095a 0x25a43b3414d8536 0x139426f87ad02ae 0x27423880970056)) (q (w 0x101425680bb0c0e 0x94425e8257015a 0x25f445686048b83 0x137c0c885c10c1e) (w 0x1dcc04e802b09ca 0x2c405b870f097a 0x95c05680bb0c0e 0x121430a45c184a2))) (q (q (w 0x1c6c215836d082e 0x170409581390c1e 0x139427184df0c0e 0x101425e82510056) (w 0x95c05680bb013a 0x10b407e866a8b83 0x138c20b84850a7a 0x25c09585c1035a)) (q (w 0x27426f836d097a 0x230401584e5015a 0x3f43324417880a 0x6b420b8537085a) (w 0x12f404b81390b82 0x105e01584e504ae 0x14dc21680fd0d5d 0xac27284170856)))) (q (q (q (w 0x17040d68405095a 0x95c25e80970272 0x121607e8650882f 0x139420b8531085a) (w 0x95c05680bb0056 0x25c25e85c1035a 0x196c249865e882f 0x6444be864a8dbb)) (q (w 0x144c3408065053a 0x27244be81908e37 0x1c6c249870d0e0a 0x139426f86dd06e2) (w 0x27425e802b04b2 0x2b405d80b70162 0x1014460841704ae 0x69c25684710f5a))) (q (q (w 0x101404b84bd0b82 0x3f43f440ad882e 0x12f404b85c1035a 0x1eb420280ad0856) (w 0x12b42e081a7082e 0x12f404b8471080a 0x9663ca83b8815b 0x1f8447e88830b62)) (q (w 0x75c20187af088a 0x27e40fc86e7014e 0x6441088043007e 0x1dd400080650016) (w 0x84436844058272 0x6bc33a85150b2e 0x105c5128590882f 0x6840d38675080a))))) (q (q (q (q (w 0x4e43ba81ad035e 0x105e058811a880b 0x74410a81ff0b3e 0x6943a582570b22) (w 0x12f405686130356 0x220a2cfc251012e 0x16c621087e108f2 0x10c01f86e70806)) (q (w 0x167c00080650322 0x4e43ba84050c26 0x12f404b825704a2 0xac4654405815a) (w 0x95c3738607053a 0x170612884050c1e 0x1704368c09d01d1 0x12f419386050b83))) (q (q (w 0x1b9c20280ad0c26 0x1c5238dc25104ae 0x1c6c07486f50b82 0x94451b84bd04ae) (w 0x1c5606b882c8b83 0x12f238dc07503f5 0x17041288a370e2a 0x2522e0c5c101b2)) (q (w 0x76c14e80d71236 0x27ec30281f70c0e 0x1c40c380b10396 0x139426f85c10ee6) (w 0x101430782570056 0x184c0d581a50e96 0x94404b84bd015a 0x1c09b859e8057)))) (q (q (q (w 0x12f412b802b0002 0x84406c87d88057 0x6bc33a8071106e 0x95c04b84bd015a) (w 0x1fc437a41db8056 0x76c37380e9016e 0x101412b807113ba 0x3f433441db897a)) (q (w 0x19240d6853b100e 0x12f401581af03b6 0x1d52015c0ad012e 0x28bc23f40978472) (w 0x6de0db883a815b 0x19ea0edc0af03f5 0x7de33c86770926 0x14005800f0225))) (q (q (w 0x3c08642518812 0x1016094800b04af 0x161a25ec3530399 0x124c2f1458789be) (w 0x89c0d382728b3f 0x1104164850c8b83 0x258413f83088a1b 0xc3a3b3c3fd0e8b)) (q (w 0xf541f347738046 0x139426c88b08f33 0x1f6e12187da8f5b 0xe143a482c110f9) (w 0x6c15947e98702 0xb2416384c68567 0x112c22b847e8593 0x1de2403c8890756)))))) (q (q (q (q (q (w 0xe3c48a46e38dc6 0x20ae05a81fa871f 0x24ca41dc13903f1 0x241426348799216) (w 0x27e2456c4c310fb 0x10c2d848b18176 0x1c43b4818f136a 0x100c1f181390fc2)) (q (w 0x23061e183088b63 0xbda465c2431331 0x147c07e854d0486 0x220c186854700c2) (w 0x150c27284d70786 0xbde028856507ba 0x232e27284d71195 0x15442ac871105ed))) (q (q (w 0x124c4ea42f780a2 0x3f44ea854c8e23 0x23e602885630926 0x157c07e88cb0a99) (w 0x3ec28f88f911ea 0xa641ee85430ac2 0xf6c436856507b2 0x15542a880510ab2)) (q (w 0xf3c17b855307d2 0x2c405b838c85ef 0x3c002810e8aa3 0x8d6015823491f3) (w 0x23fe23684690cf9 0x28c48ac02b0b55 0x128420088e89237 0x2586015804a91d3)))) (q (q (q (w 0x252a4a3c401128d 0xac1ca494b8862 0xac12d85c8872b 0x12a4096882892d3) (w 0x12a4340497384b6 0x72425281ea92fb 0x17240af85dc83d7 0x26de27983f29333)) (q (w 0x2c00780050b31 0xac252882893f7 0x400389cc9053 0x27ee33189fa939b) (w 0x1202365c00f0d95 0xac4794a19865e 0x28960e488c891e7 0x196a516c02b09cd))) (q (q (w 0x1302519c4a50956 0x184a207c40f0816 0x191a428c8510d3e 0x17b251ac46f08d2) (w 0x3dc0284a378056 0x290e11785909477 0xbf2522c05f1345 0x226a523c29d08d6)) (q (w 0xf44283489b8246 0x4ec46b4a4987a6 0x1084162844491af 0x292e22e88f2858b) (w 0x2242526c0690319 0x12c41324a4f85b6 0xb6c18644b1899e 0x1baa529c05914a3))))) (q (q (q (q (w 0xac1324a558326 0x296611e84ef14af 0x296e49c816b0ef1 0x297620886590ebe) (w 0x108252fc4ef1459 0x19543af8a5d0306 0x29861038a5894bb 0x3ac0d287c305e1)) (q (w 0x63441c82ad0fa2 0x15a42dc84211352 0x1d7c32a80711346 0x119452e863f0cb2) (w 0x195c201846708ba 0x3dc02884e70c42 0x80439882050aaa 0x181c277802b14b2))) (q (q (w 0xbc62f785d31466 0x62a398c31f0ed5 0xcac01649a38256 0x1443cf865094bb) (w 0x3bc2ba479f89d6 0x196429880fd0f3e 0x298e17881af035a 0x196431f8a2b08fd)) (q (w 0xfcc3cf83130632 0x14c42ba84ed07aa 0x3e407780510ca2 0xbc653182f101fa) (w 0x1e7e0e981d10ea9 0x24d632884fb1269 0xac32884fb04cd 0x268e0ae89a29457)))) (q (q (q (w 0x2442531c02f07fd 0x10ec427491189f6 0x1e9601587a494cb 0x91635282450619) (w 0x1baa178c2f10cbd 0x11a432b4a67832e 0x29ae015894294d3 0x2132536c23d09de)) (q (w 0x15a43bc84c706b2 0x195431086590ebe 0x213653485b48ebf 0x21345198a5f0cbd) (w 0xbc42e985ef00a2 0x3ec2984a5f8c0e 0x3dc2aa4a69832a 0x297c534852d040a))) (q (q (w 0xbc42da85d30c0e 0x8c2296c5ef0cbe 0x297e0e482318056 0x28b2178c2f11099) (w 0x194427682f11466 0x17bc32f85d300a2 0x29be1ed888885e3 0xbc629680fd05e1)) (q (w 0x1972296c32b0901 0x197c11e802b10c6 0xac4ac4a718bde 0x1954232865692b3) (w 0x1f8423c859c94e7 0x8bc37e87af088a 0x2ac08f89e50806 0x4e44fc89f303f2))))))))) (q (q (q (q (q (q (q (q (w 0x1ebe178862114e6 0x21324acc49912b1 0x194402889590f5e 0x155432d865d0bde) (w 0x19745388201041e 0x120422b89508f5f 0x13ec535484d88fe 0x19424acc23d12a3)) (q (w 0x17bc32f823d12a2 0x197c11e893492a3 0x274c3af49358bde 0x195c49a82650402) (w 0x194427d80510056 0x1ebc2f7865f047a 0x28aa535c4710cb6 0x28ae2f7865f047a))) (q (q (w 0x27924acc9590bdd 0x27e40fc822f1096 0x24ac32a4a718272 0xac310895914e2) (w 0x17bc32884fb00a2 0x117417885b50cb6 0x28ac0c9865f0cae 0x181a4acca6b0cb2)) (q (w 0x11b44954935926a 0xac49a89510ebe 0x17bc32884fb00a2 0x181c4ac865b0f5e) (w 0x8f432884fb1442 0x181c4ac85ef0cbe 0x24ae015892a8f5f 0x24d643581d7114d)))) (q (q (q (w 0x19544a8c02b13a5 0x16862d0865692b3 0x2342510c4990cb5 0xe1c2df48d182b2) (w 0x29ae01586c09457 0x29ce0e981d903f1 0xac32a86d90b41 0x181c2f7865f09de)) (q (w 0x64c1008a708b43 0x13bc01586eb04ca 0x18842d086d9847a 0xbc430385ef0cbe) (w 0x83c51d85548b43 0x8f4277802b04ca 0x197430385ef0cbe 0x83c3fc45a18b42))) (q (q (w 0x16862d085b48ff3 0x155253ac23d0469 0x994298820f020e 0x8f4277802b134a) (w 0x1ebc32f865d0b42 0x1baa083c5ef0c0e 0x1b644ac45a194d2 0x17bc32f84ef0c42)) (q (w 0x16d432d86570c0e 0x10044df46d985e2 0x196419b875f08fe 0x64c0cb85310402) (w 0x196c37589a504ca 0x8f427787af0056 0x41c30385ef0cbe 0x14c636c865708d2))))) (q (q (q (q (w 0xeac36cc34b13e1 0x1d7e31086531112 0x36417788410e01 0x1d32177c2f101ae) (w 0x132c05880fb0ebe 0x16c43f080710e9e 0x100c3d7813907c6 0xf1a4acc2f105de)) (q (w 0xf1e20084dd09c2 0x1d7e310875f0b2d 0x53c4618807114d 0x4ac09783c70ebe) (w 0x9940c982011486 0xbbc4ac86550dd6 0xac31086530cb6 0x197c11e84ef0f5e))) (q (q (w 0xbc408386070bde 0x16d2083c5310cae 0x17bc32f81070b42 0x27ca083c7af0c0e) (w 0x14c0be42ef825e 0x1b6c3c0867c878f 0x1a24233864a8a63 0x127425186948b43)) (q (w 0x188621a8a188b6b 0x1a2a329c469101d 0x9ec1b9475f93a6 0x6540be478184ee) (w 0x1ebe037883e82fb 0x5b60b9816d1271 0x201e233845d0c91 0x204c29783170a75)))) (q (q (q (w 0x11bc23686448a77 0xc741c486909027 0x1eb24acc3f307e2 0x194c33347ad87aa) (w 0x29a62758668937f 0x29de25584a70bb5 0x2636400898d0a91 0x216640088590a99)) (q (w 0x23e6094800b11f1 0xf1a365c6770d95 0x118c32443c7832a 0x10c49b4a7988de) (w 0x29ee08681f8926f 0x29f630280530a55 0x1d7e34a875f0d05 0x1a4a53fc2eb0671))) (q (q (w 0x27ca540c57f0486 0x1bac3274a83826a 0x4ac10081fc950b 0x131a543c17f04d2) (w 0x9fc20f4a898862 0xf542c04a8b850a 0x2a3e0a889f2951b 0x1a2a53dc11114f5)) (q (w 0x8ec290480d901a 0x6e60dc86209523 0x16d62da8a210cb9 0x18862e882070c99) (w 0x29dc32a84a90ba5 0x14007851a9443 0x128c340451b8016 0x99a3c3c7870caa)))))) (q (q (q (q (q (w 0x5cc3bc4a7784aa 0x1f042734a9388fa 0x59e0b388f88f83 0x2a5625284a10bb5) (w 0x25f654a897d0bc1 0x2a5e34a89730bf9 0x2a662fe815f0d15 0xfd44e388af143d)) (q (w 0x13dc2768692938f 0x17e40af8686943f 0x14cc029804a9537 0x48c0df404b8c82) (w 0x288c2fc41bf823e 0x2a76250867c9447 0x19324b4c9691235 0x17f254fc553072e))) (q (q (w 0xe5c28f4aa1872e 0xfcc54f83190a7e 0xe5c34c4aa387e2 0x2a842a54aa58aca) (w 0x2a9e1ea85829543 0x2aa62b2838b0cbd 0x156a553caa70d31 0x29cc4f94aab8716)) (q (w 0x2abe1048924955b 0x27d2558c4690d19 0x2ace0fe83850046 0x12ee1be84bb083d) (w 0xa641c1841d0dd9 0x49442e81b3077a 0x2ade2128382956b 0x1a0255cc2930779)))) (q (q (q (w 0x1a5a55dc4990936 0x128434a4a8d951a 0x292e2508a4a957b 0xf3255fc2d10799) (w 0x106443c40d581aa 0xc6429e4ac18436 0x11a40bd4ac38c96 0x2b162f7865702be)) (q (w 0xb6c3898479127d 0x264a563c13d13b6 0x2b14563814107d6 0x74c0e58a310326) (w 0x100c0958177024e 0x100c50788149463 0x2b1e18083cc958b 0x2b144fa80df0902))) (q (q (w 0xa5c14989250366 0xe0416083bd06ae 0x240478093070a 0x2b164a681ff0006) (w 0x2ade154829f156d 0x1a32564cabb09cd 0x1c4a565c5ff02be 0x10944c588ef149e)) (q (w 0x1044154829f127e 0x292c348498b888a 0x1a6434a86830d16 0x104455b4a4b8bfa) (w 0xfac3b98a1a949f 0x8c50d4773929a 0x2a0a55bc6c3129a 0x2af43414a83823e))))) (q (q (q (q (w 0x102c20f4abb9576 0x2b3655d84e6957b 0x1a42567c2171505 0x128433f4ad18932) (w 0x1914250864a95a7 0x2b5e154838295ab 0x2c094800504ad 0x2aec47f84e68253)) (q (w 0xe1416083bc84af 0xa0436643bd8702 0x2b6e154886f15b3 0x201601083791009) (w 0x15f256ccad90621 0x17dc344868b1412 0x24ca56ec4691562 0x77c4a44adf8862))) (q (q (w 0x229c4f94ae1837e 0x8c0a04ae38f12 0x28f651e88c495cb 0x1082490c4931241) (w 0x146a573c13502ae 0x474404451b8af2 0xd641bc83b89013 0x15a42dc87f71582)) (q (w 0x1fde2018adf0862 0x2ba614082db14f5 0xc24033827f14f5 0x139a574cae9061a) (w 0x3bc56ec5b515ba 0x2a32575c3ed0fee 0x1f22546caa70932 0xd2404d47c983a6)))) (q (q (q (w 0xd8456788991462 0x243e4809a9463 0x13c5188a3500e6 0x1d2409587c301d2) (w 0x2bac05d81fb03fa 0x17f23e4c3e302ee 0x152c2ff856d0d6e 0x1fdc3e486b78056)) (q (w 0x2ba23e4c3ed01de 0x11e44e38773016e 0x53c47e84c3070e 0x28f40e9827303ae) (w 0x5dc07786611016 0x1fdc35b8acc8fef 0x1ade3e488ff01de 0x1f26290831d0afd))) (q (q (w 0x17ba3fbca0b0cad 0x1f224e3c54b0716 0x1a4a3e4c3f5115e 0x14a2369c5410da6) (w 0x1f2436947838f06 0x150c1c585748da7 0xfb442986d29417 0x6fc0e982729463)) (q (w 0x19865668ae30cc2 0x21e643c8ae10985 0x14a42b687ad0bf1 0x282a574c02b0bfe) (w 0x12ec4e38aa90fa6 0x27cc0e6841d06a6 0xe1c262849115c2 0x100c0bb88790da6))))))) (q (q (q (q (q (q (w 0x270a0e6c6b701de 0x150434c8693063a 0xaa455144bb8f92 0x214c1ea80bb0706) (w 0x12ec1c38aa5107a 0x1adc07783ed039a 0x3bc574878f0cc2 0x3d407c81770d6e)) (q (w 0x17ec38e85fc839b 0x12ee015854b0bfe 0x86410d80ef15ba 0x1ca330c1cd0402) (w 0x1fa444c83cd007a 0x1ed235bc2930686 0x1adc1de8ab50692 0x100c56287c301d2))) (q (q (w 0xef605d874907c6 0xfb40bb8a410cc2 0x85c10d82190422 0x2a8a138c1cd04e2) (w 0x1e3c52784e7151a 0x28c405d81770806 0x3bc10084bb04e2 0x95c0e682190436)) (q (w 0x86410d82010976 0x1c6a0e6c0f9039a 0x5dc42842578176 0x1546053855084e3) (w 0x244a11bc02b046d 0x3422a46618522 0x1ade1f48a4688ab 0x106238dc28b0ed5)))) (q (q (q (w 0x94c4f04419842a 0x1dae276881c8e3b 0x1aaa398c28b0e61 0x29043bf46ab84aa) (w 0x51e14881468eff 0x29920bac49f02e9 0x11bc1e347b5851e 0x12de27984b6878f)) (q (w 0x208a131c25504c5 0x49442647c984a6 0xf961f289588fa7 0x12e23dfc4690f7d) (w 0x1e2445347e98936 0x12c626984b0903b 0x12a411c7891269 0x1194401404b8056))) (q (q (w 0x20f627289689007 0x7aa22ac01108a9 0xb1c0a341eb8056 0x1ed614487b4828f) (w 0x1f22426c02b1221 0x137c25847c989ea 0x214614788aa8963 0x23e23b5c4510ed5)) (q (w 0x6644b0487982d6 0x47c10b8a8e914f 0x204455940df81be 0x7344df481183f6) (w 0x19ac32885f10056 0x14e2455c1cd01fa 0x24460af8a9b0332 0xf323ebc7d70bdd))))) (q (q (q (q (w 0xc6c35b4913869e 0x199c1ca85f08d6f 0x17b402986b6872b 0x17bc2fc85290bea) (w 0x24d60d3891a8d6f 0x22ac08f82ef10fd 0x40c1274959842e 0x9cc08e811f12b2)) (q (w 0x93e10b88ab126a 0x19b432e83e50a7d 0x19a448c866487cb 0x1e0a48cc66f0cd6) (w 0x24642988ac90056 0x1b4a3c1c1ad10a6 0x1b4e07f8273035a 0x196432b876b0ae9))) (q (q (w 0x1b4c1c486dd0cbe 0x28b443f85f101fe 0x9cc29885b50f06 0x275a369c8ab10fe) (w 0xf94553842d01fe 0x19b432e86910a7e 0x21fc13981ad0da6 0x12ec56443e59156)) (q (w 0x1b4e10c82010a62 0x124c27486af0e81 0x1b4c337866b0cd2 0x17f2357c2010a62) (w 0x1a5434186d39256 0x14c41f286af0e83 0x1abe09c844487cb 0x21fc127840307ca)))) (q (q (q (w 0x10b42f8424f9156 0xf9601585f90a52 0x17be2f783890be1 0x19221f2c02b07ca) (w 0x1a86350867f08d6 0x15b2127c0fd049d 0x17e42f885290f5a 0x14c4564802b0bfe)) (q (w 0x160c4d98acc8ed7 0x214c3b5866d0d32 0x14c407780f501f2 0x1e0e09c8aac8ed7) (w 0x9b4455887f0ed6 0x1dd4538424f849e 0x3f4127476b8272 0xac25d85f0849f))) (q (q (w 0x1a344e986848977 0x16d427385a10f2e 0x214c3e784bb0ebe 0x1a2423286808977) (w 0x1a3423286848ebf 0x62c25d818c8f2f 0x1dfc520872502d6 0x1d540d782010422)) (q (w 0x93c07a81b71236 0xc143f044bb9156 0x100c203847f084e 0x63c520872502d6) (w 0x4e40d782110316 0x6dc25d891b0eaa 0x1dfa0dbc24f1156 0x11ac32044bb8dc6)))))) (q (q (q (q (q (w 0x5cc25d46e38cca 0x9b4405826f0efe 0x1c923d6c24f036e 0x1eb4123824905de) (w 0x246c3c1826f1482 0x93c0db826d1156 0x14c427341b781fa 0x1a0c53585fc848f)) (q (w 0x544292424f8d22 0x17d2136c7790976 0x15f2137c5f708ca 0x1b123c1c57b08ca) (w 0x124c2008587038e 0x248433341c78856 0x161e33586690cde 0x1dc25a80c10965))) (q (q (w 0x52c51e40778636 0x71c2fa40c193e6 0x17fc2fd85f90bee 0x14c427385310056) (w 0x71e29887411576 0x17ec2fc87650be9 0x14c4273802b0bfe 0x292c0e382011576)) (q (w 0x1b1607e85f0838f 0x152c2f889950a51 0xbbe08f82ee8e83 0x68612481a104e5) (w 0x283c52781511315 0x8fc2c34249927e 0x3f433785770be2 0x2b3c2db891b039a)))) (q (q (q (w 0x199a2c3c0ef038e 0x29c2025c5f10096 0x16dc3b2c217034e 0x19b22dbc1390eea) (w 0x161c2e281cd01fa 0x19ba0e3c1c70b6e 0x2afa2c3c5c7039a 0x122422680cb067e)) (q (w 0x11b4200815f0b36 0x8fc3ee83cf0cce 0x199433585770926 0x3f407785f10b0e) (w 0x122648d81cd1576 0x171434a846d0da5 0xe52244c4890d06 0x2b3c1de821111ce))) (q (q (w 0x6dc05d81c70912 0x8fc48d81cd0cc6 0x3d42f885870aee 0x246c0e680fd01f2) (w 0x198414c439581de 0x20221dec3d907b6 0x2582244c11f042e 0x119c32245878326)) (q (w 0x63401f8a268b37 0x1bc419c874f00e2 0x3e406f84810dda 0x1dfc0d780bb01fa) (w 0x6dc1ca81af0912 0xd0c2de45b7838e 0x120437882990672 0x6340f9874901be))))) (q (q (q (q (w 0x6840b58457145e 0x6bc520826d137a 0x9b610b82ee81bf 0x16dc081810101bd) (w 0x37e0e38395036e 0x86405d80fd1589 0x1dd43b28a710422 0xe540d780df0272)) (q (w 0x231206fc1b7038e 0x4dc3e141b7921e 0x8662f785fc838f 0x1cfa1cac12f045d) (w 0x3b42b645b7816a 0x2aec12345bd915e 0x2a842de8740848f 0xfb401585ff0bf2))) (q (q (w 0x1aa43e045bd848e 0xe622f7cabb01be 0x1ae41f2882f070e 0x17d42fd849301e6) (w 0x84c2f385ff0bf2 0x17bc12383ed0056 0x17ea123c0df0b7a 0x24c4a643e5847a)) (q (w 0x277441645bd83fe 0x198602f810a8bdf 0x139c1fa847504d1 0x1ae6533869888eb) (w 0x93a369c37b0799 0x1943734247848e 0x91e55d8246849f 0x13239fc0b10e9d)))) (q (q (q (w 0x1194308404d8642 0x10c45a47418c1e 0x1dfe0ca89608ecb 0x147a1cac1ab0729) (w 0x21923bfc55d0efe 0x1bd214ac29505ce 0x11ac2f647ad81ce 0x24c46647c18bea)) (q (w 0x20263618a1a8f9f 0x20be3a3874f05b9 0x19f23f2c7e50c09 0x6ec520459b8b36) (w 0x1e441844865824a 0x18641ea856e9157 0x11942358646916b 0xe43ea459b8b36))) (q (q (w 0x251c30a40398082 0x2336308860f0bce 0x2642197c32f14a5 0xc42156c13d055a) (w 0xc4a680230796 0x139426b87cc91cf 0x243e07d80508f9b 0x22223e6c1970f99)) (q (w 0x56c2f6491985aa 0x3c40ca83e90ae6 0x1c7c07e8029020e 0xc028894d026e) (w 0x56e487860b016e 0x13fa487c4d713f9 0x14142ae44ff8eda 0x14142a549218d16)))))))) (q (q (q (q (q (q (w 0x3a24a3c5fd126b 0x2dc0ad806d11ce 0x1a64282856482b7 0x135c40c858291cf) (w 0x147c487854292b3 0x243e4a389590a0a 0x243c2e285050a8d 0xd944bd490f8dde)) (q (w 0x26d21b2c8e309c2 0x2102471c13700de 0x251e05e88418006 0x21ee43d83c90dcd) (w 0x2f4001894d07d6 0x25624b4c15b128e 0x14fc2fe85c5032a 0x193c2ca854092b3))) (q (q (w 0x15b22cac5ff0d1a 0x1654431823d0486 0xabc4c8459589ca 0x56e0ad8969027a) (w 0x17f24b4c6ef1239 0x25ee29f8699134a 0x17ba459c0d91165 0x2a142f645ef80e2)) (q (w 0xf4187498b87d2 0x20dc397800a932b 0x26604c80e08e5f 0x9943598a910a51) (w 0x9fc1408308906f 0xa0c13f837c9367 0x26fe4af8012937b 0x154a4e9c3c11405)))) (q (q (q (w 0x27f61f485058a0a 0x8b2513c3e90c99 0x44453d81ff014e 0x28c608d8117021a) (w 0x124c215840106c9 0x14742b385090a26 0xd9638685150e02 0x3c407d890f0051)) (q (w 0x35c39f80fd01ee 0x19c3f8490f80a2 0x56c4878365147b 0x243e1fc896c86cb) (w 0x3a44ed86c30b6e 0x2ec40b88b30e9e 0x56c028836506c2 0x41c0cf89fc86cb))) (q (q (w 0x3a407e80a70052 0x289c08349fd80a2 0x19324fec0fd13fa 0x1da282c3e90a0a) (w 0x18fc2aa842b0dba 0x67c28286550cba 0x3ec02780290c16 0x35c07480fd01ee)) (q (w 0x14426e84d70162 0x1c9a03bc3650e4e 0x36407d860b13fa 0x56c03b850f00a2) (w 0x25842c7450586ca 0x19438f81990d6e 0x3ec3058505009e 0x14439380770a1e))))) (q (q (q (q (w 0x286a03bc36502b6 0x3f41a48a31049e 0x2ec40b845513ea 0x1441b2807706c2) (w 0x1f34014407782b6 0x3f43d6851b0e76 0x46408d811701e2 0x46e0ad805100fe)) (q (w 0x46c50d87d11299 0xbd40ad870d0a2a 0x2b8a08dc15b147a 0x3ec0e5802912d2) (w 0x35c39f836701fa 0x139426b811b0162 0x46e028807702b6 0xe8445985b713b5))) (q (q (w 0x14408d83610176 0x262a08dc07702b6 0x3f40148107033e 0x1c9c02880fb0c16) (w 0xad21b2c11b0333 0x103c1c18343128a 0xd9405d83a113ea 0x56c02880770236)) (q (w 0x46e3b7886280ef 0xad627284d7106d 0xd96444893d0ecd 0x14162d1840b122d) (w 0x1d1428282cb122d 0xf0c1b288448a37 0x102c1d783090502 0xcac0ad8731112e)))) (q (q (q (w 0xe021b2c07700a2 0x1b9c3a78809121e 0x2ec028815b102e 0x103423d436586ca) (w 0x24a42b943af8816 0xfa4327864d0aa6 0x3c407e8029020e 0x11ee02884e501ee)) (q (w 0x53c46181a50181 0x10f425f850f08fe 0x56c48b82d905ce 0x1dc1b2847b0a06) (w 0x12fc0c384808183 0xf3403987cf0b7a 0x143c05880d701d2 0xa6406080fb02b6))) (q (q (w 0x3f408383e90c3a 0x11ec1d885030756 0x306028807706ca 0x30400480d90db1) (w 0x41c1f4861d0532 0xeac1d8850301fa 0xfe4028836508f6 0xccc01340c180a2)) (q (w 0x143a013c43b059e 0x11ea167c00d0022 0x3dc07d8299004e 0x3041ff83db07b2) (w 0x140c15c805100ee 0x9e0ad8365059e 0x215a060c3fd00a1 0xf6428782dd01ae)))))) (q (q (q (q (q (w 0x7cc26342b980a2 0x1c7c1ca8191140e 0xf402180e9134a 0x193c01483370c16) (w 0x3f408383e90bda 0x30423d82b901b2 0xcc416785030896 0x56c0288077004e)) (q (w 0x27bc262439586ca 0x3641ca83cd06a6 0xfa432785730572 0x3f4014810708f6) (w 0x112c1ec80c101e2 0x140c16780270662 0x14403b815b09ca 0x2d44fb402786ca))) (q (q (w 0xf04501888e80ef 0x276c03283ea8573 0xd8440b80770dce 0xd94013815b0176) (w 0xeec06387ce804f 0xf321b2c34f0696 0x1aba1cac2db113a 0x35c4b7450f91a2)) (q (w 0xd941ca8a310162 0x10921b2c27f0546 0x10961b28395957a 0x1f3a2c7c2811231) (w 0x3941e6834b123a 0x163c441830d0dde 0xa407d84e509ae 0xffc07e84250756)))) (q (q (q (w 0x9c201815b00a2 0x1bf434f84fe884b 0x109420586750be6 0x3c407e80fb0052) (w 0x109601380510806 0x1efc29483910a95 0x14e227fc4e512f6 0x13fc345855d0722)) (q (w 0x109c1a0804f0256 0x135c1b283bb061e 0x16c407d884502b6 0x3dc01384330806) (w 0x14421280fd0052 0x12040b881ba8683 0x228c1a088f10862 0x3ec2d8840301fa))) (q (q (w 0xd060138051084a 0x19cc07e869f05a5 0xa641d686750be6 0x13c030827f0546) (w 0xf0c441830d0612 0xf641ed802709ae 0x9fc1a642a380a2 0xa8c1d783c3077a)) (q (w 0xa8e01380510682 0x259c23d41998332 0x16c41ff87e112ae 0xb3c0cc83bd0806) (w 0x56c02882a30a06 0x44c5074199804e 0xa8e15483ef1396 0xc3c140803d10b6))))) (q (q (q (q (w 0x14414f87130552 0x664013841102b6 0xa941e0837c85a7 0x1cc28788b08683) (w 0xe541ba83cd007a 0x14407d83ff0806 0xb4c0cc88170dce 0xe0201ec15b004e)) (q (w 0x2ec01e83f90782 0x256a01ec19900a2 0xf6c1ec8299086e 0xe8420788bf137a) (w 0x6640138051007a 0x1db40ca8a76807b 0x135c2ff85410b8e 0x15743df854686cb))) (q (q (w 0x13942a2820f0a96 0x4ac20f842912b2 0x27c4032894d06ea 0x3ec45f80bb0012) (w 0x21b41c380f701e2 0x115407e802907fe 0x9c20183af06c2 0x1b9c027803d00a2)) (q (w 0xe460cc815b102e 0x22c40ff81d10f41 0x228c1c880730272 0x3f440b84030dce) (w 0x56c07d83ff01e2 0x9c0cc80bb05a6 0xebc1de803d00a2 0xd8422a803d00a2)))) (q (q (q (w 0x9ca01ec0270332 0xd0c0174199955a 0x1384272817a85a7 0x144432896482f7) (w 0x1bac0bf85aa8723 0xe4437784e109ca 0x2534095813506ca 0xe044ed8343049e)) (q (w 0xfec07880290b6e 0x3f4027807b07fa 0x56c02888170dce 0xd8422a80bb007a) (w 0x30401e407b804e 0x15cc465864e8183 0x41c21883e90e4e 0x51c46a860b0052))) (q (q (w 0x100c07880fb01fa 0xf4013805108f6 0xb3e03d815b059e 0x5ec0af89351019) (w 0xd964688a8282f7 0x2484222812b02f5 0x135c18f83ad004e 0xcb419586ef064a)) (w 0x1bbc491803d00a2 0xcb419584e509ae 0x100c1b28051007a 0xbdc027059e))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,1026919682631073927),(5,1026919682631073931),(7,1026919682631073939),(9,657604719695413264),(11,109412682498185),(19,15436537951),(20,12885680192),(21,516155),(22,1121528813870252208),(23,8412728724089973891266),(27,918845935957803149),(28,8486466158036507517062),(30,13960142943),(37,8265069165716397490223),(38,72845492303143909704466573),(40,1835103),(45,968374534997680271),(58,14429921343),(59,8486470661088258187398),(61,14429904991),(63,13893132383),(67,148112384208338605252131698888333815527873684424752051409866317896),(68,7933036814229268979851),(75,1085473625417834557),(76,4462655056206179551408873255616652),(77,12081062034),(81,95663820357678),(86,1085481871218172070),(96,14564122719),(106,990907380299702411),(111,1116998822741934174),(131,14362869846),(132,106113140523066),(134,873790146729820294),(135,873792345753075846),(136,873796743799586950),(137,124804368777350),(138,15089887040847405711394),(139,873791246241448070),(140,873793445264703622),(141,69518990556983809293140024),(148,1026919682631073959),(159,8523413684433464967302),(160,1035923583082487942),(161,1035927981128999046),(162,5276264235128024588326),(163,16711819465),(164,7301984406539018407394448899768392),(166,7342335619424651501590),(167,101167352160403),(173,12282028127),(177,11678351531),(178,11544125578),(179,1026919682966642856),(182,1121528813870096557),(186,4464503913093844484121),(189,73752444814186621705117761),(190,4058576456033222402062),(204,869295895434625190),(208,869295894897729693),(212,8265069165717538734161),(216,1085463728604979342),(219,8486331036855090684078),(220,1085494517682217105),(223,1080963428250927248),(224,14161174670),(225,8596714223584733085734),(227,873798944769237147),(230,7121267441558950232111),(231,12215279762),(237,968375087236792473),(243,1040455772629557383),(245,517946396499173398),(251,16644874357),(257,8523422700980246069390),(260,15369437304),(262,563016478237376565),(265,12416393279),(268,1117015867252219962),(277,1116994424628682904),(279,96768768655499),(280,32989308665898),(281,33248374904215516744040465),(282,32989308600346),(283,32438948806682),(288,118209245298823),(290,72543814313632103021019278),(291,614090803521052000414520320094),(292,9150666051479267893455),(293,12886450332),(294,16644833409),(295,968374536943911051),(296,124806650757288),(299,118209782366271),(300,594278926709731764407953981584),(304,127007553347719),(305,4722659249834531618863),(310,106115154436265),(311,15435948090),(312,1080969473349263407),(323,14794739153262386675778),(330,74962293182692814099144904),(335,125908511481958),(337,69823436044572409723961478),(339,936862535705477262),(342,127007486042247),(344,1035945575865450695),(345,101167351849095),(346,5756032731472504299576),(347,69521130771167260737863874),(348,4888630235815049998907914709483714),(349,1044962121035858055),(354,74962256293718159898493070),(356,136903225057464),(358,576949579437753854169768378502),(359,13825925215),(361,68917073721256964645314754),(363,68916594069877852527411339),(366,113263389532298),(370,1121520016703463627),(375,101167352111273),(376,14362787926),(379,121506236194840),(381,113813011087535),(387,119309226336310),(403,72846267097939447437975686),(404,8412670175645416308881),(407,132505043869835),(409,1121523865061089449),(416,1040453024454729929),(421,117661972979858),(422,1085491219147604166),(424,968379483135492160),(426,132505044328590),(433,596757225045801650684908077250),(434,127008761110697),(435,8486326530506415587462),(447,4353949547791886106646),(454,684627416971264024),(455,4612231017210057261081),(460,7969961814929763066010),(467,136905372336297),(471,16175112400),(474,9187505488733100589209),(475,1044962122311000233),(478,8892371100401353334978),(483,355820107844632593),(491,968374534997622918),(495,1026942224498704541),(497,15503646855),(498,68727127679037),(499,62128917282895),(501,8486326528305781686415),(507,963870386017198219),(513,227),(514,8412526040113757872262),(515,127008760782983),(519,16711983320),(523,7158160958847051710598),(524,1121523862846480534),(534,508960090515767313),(535,616563661100750440629039333570),(544,1080992019110232232),(545,1117020816129196200),(546,9150666051479267508390),(549,8892357587952331268290),(553,4612230989720588845085),(554,13087727702),(556,16108069036),(557,15906611372),(570,2596440617272418659860446043422776),(573,136353804828767),(578,117660696969302),(580,1085473625350676636),(581,1008889887065841751),(582,1121522216330772632),(587,136355079839911),(600,4612231019409416134716),(603,4464643554371925901368),(605,9150670554525783654568),(606,16443400372),(612,75264487744119319828267208),(613,824243403734728790),(628,4612231017211601076286),(638,136904768684244),(640,1035947225669755014),(642,9150670554527931392200),(643,14942313105852063088706),(644,1035908187906162790),(645,15052993570294320398402),(646,8855486620551492485288),(649,80273610948722),(650,1080944184179867760),(651,1121523315976560841),(653,74962293182697762505490639),(654,1116972981198831736),(657,1121528813870399654),(658,96768768704678),(662,1085495068646301872),(664,16108011631),(666,15571148966),(669,1080977169931051089),(680,100615448510488),(691,80273610948714),(692,1121530463808970936),(696,544971292731129894),(707,797195961876471822),(709,819735405792378934),(710,80273610948666),(711,9187505493132019622091),(712,873799495061913738),(713,927821796849270862),(714,4178562659170295192049092779171878),(715,7158165463547801387146),(716,1008886590141939808),(717,15436726383),(718,64685206127272410331078795),(719,9150404784419448447030),(720,13825359983),(722,564559297937638673671957897362),(723,98967590600828),(728,1085494518152093871),(729,62266099870727869073277062),(730,16644751479),(731,118761685704851),(732,1121528813870399686),(733,105565331505215),(734,116010759012502),(735,62128917250127),(736,1121502422705234089),(759,932341339932147846),(784,9150512902143969075257),(787,1085489020191482032),(801,1026938926433427591),(809,38689869460741929801596975),(816,8265006132368071917711),(845,8264925050529462878257),(846,131950053392449),(848,131956832059503),(849,1026942225639678146),(850,113813011112078),(851,1121523865061171369),(852,131956831797359),(853,576496490189807633),(854,35667370426252419142180911),(855,74962256293718160435437736),(856,9150621011629736509529),(857,508958989057720337),(858,38689795484596856279998481),(860,9150125554641991589935),(861,797233348962942992),(862,4722911454162846089241),(863,8855473062466563088465),(864,4722897969754994884670),(865,1035943925054292115),(866,12952797242),(867,74962256293719262832951494),(868,14429610126),(869,98967590600818),(870,68916778559838786648817806),(871,33249260347934903160397866),(872,10335928343),(873,8117535777416117698711),(874,113811266068646),(875,12214345791),(877,131956831281259),(879,1117006520397512823),(880,136354878374007),(881,1035951073422860384),(882,11677474879),(883,118209782169742),(884,16443138194),(885,68723839295536),(886,132506722082992),(888,118211527385238),(889,1085495065357689003),(890,7158160955548516860042),(891,98967590600762),(892,72846267160992591470190726),(893,4722929468561355661368),(894,1044962122311065775),(895,559606930624056423382736355374),(896,963850593868234838),(897,819733752497750062),(898,657604169671082030),(899,6715272446999947296814),(900,79172958330896),(901,15033958529),(902,80273610948732),(903,864771402066083904),(904,4612231017210392879133),(905,1040449725382910154),(906,7158124915755777605766),(907,8264798949191549976654),(908,819754099772031039),(909,1035945575999725773),(910,576496490458308633),(912,9187564043225576104141),(913,8486321992267675230262),(914,8412526042313250930856),(916,7158129430351393734795),(917,100067437764751),(918,963875885588340800),(919,68915892971990466314748043),(920,1035951623716331725),(921,1040432131183337622),(922,9150593984536427307062),(923,1121530462063755417),(924,64684246752438998931751054),(926,113811266068650),(927,932345739924947091),(928,126456723005504),(929,1040449725315334291),(930,8486479672687237652682),(931,96217603424395),(932,14430003350),(933,864790096045736000),(934,616566683083154481839636349067),(935,113811198787734),(936,136352327721024),(937,117660630048832),(938,1085473625686343855),(939,1116977929001156728),(940,72846045570359781437407376),(941,136352327803005),(942,869292043183980590),(943,15435972719),(944,1121502422369714342),(945,1035945575462789254),(946,114363102224523),(948,1040432130981970062),(949,1040432681274704047),(950,85766269542459),(952,85769557909565),(953,69520909405721580576882834),(954,15503745190),(955,8892344067255361183910),(956,132506721845420),(957,1085495067303862445),(958,972895731307430035),(959,45944494100415551516114958),(960,531476438915244054),(961,126454307086364),(962,869295345141883022),(963,15436791927),(964,16711983288),(965,132505715417264),(966,72543814295617704243101838),(967,16107552879),(968,8892357580805304344770),(969,123156980162656),(970,1080987070167130256),(971,15436054639),(972,563012082338488349),(973,1040445877024571527),(974,562985691710423069),(975,1085473625216540847),(977,427877702486581265),(978,517946946456313882),(979,1085469226834428073),(980,7084382987553988771984),(981,12886392895),(983,1040445325188653191),(984,873797845257437327),(985,75264635363109006095352008),(986,9187564041576979701936),(987,15906472108),(988,4464621029226829250616),(989,37782879894063338901184538),(990,35667554709024130031992854),(991,3947882487389488463886),(992,126457662529594),(993,106663836344454),(994,6161744005855072501830),(995,1117015859333111863),(996,66524816007216),(997,1116998267818156087),(999,116010826260627),(1001,75264524556531677361733805),(1002,8486466158039661658246),(1003,1117010365533331514),(1004,932346290217803914),(1005,4612194984015327404061),(1006,563016481593065532),(1007,936862532081139847),(1008,8523413693231168536710),(1009,4612231018861203963954),(1010,8486466157489234174016),(1011,12416573609),(1012,4722911475606074622008),(1013,4624869764775942602002249773301894),(1014,824250001677009043),(1015,35665710034614558912618518),(1016,8486466158035635101830),(1017,11879669898),(1018,5050916748228279694519476251271227),(1019,1008923974476578905),(1020,4612231006213464612889),(1021,4612113896130075877401),(1022,6161743979463638966294),(1023,72846488431799445993537592),(1024,1116976274834137143),(1025,517972787932512298),(1026,119310837670039),(1027,131955220668523),(1028,8486452634044761030790),(1029,1085473625417785500),(1031,4722884457306241294398),(1032,69521167655635563243274390),(1033,126457662529583),(1034,8117513261617339646090),(1035,118209782177926),(1036,576496490391142429),(1037,75264524628591471295561922),(1038,9187559539074112323751),(1039,3800425643785434161174),(1040,10402971706),(1041,9187559539074112315559),(1042,7933045803833653018759),(1043,96216797241383),(1044,517946396499173414),(1045,968375087236792467),(1046,7158124910807975280774),(1047,918845936159113366),(1048,5571448169104933314598),(1049,103915594293390),(1050,96218677321870),(1052,134704537428114),(1053,1040432681274720431),(1054,12215238719),(1055,1040428282691043463),(1056,100617059221639),(1057,35666521691354353029759001),(1058,1085491220020134095),(1059,96218408771726),(1060,8596759265629327523896),(1061,96768768532615),(1062,436884901942657053),(1063,72846340947976033335263408),(1064,1008923428546789520),(1065,1117015867252736089),(1066,554630386601943883225057583142),(1068,1116998270905163831),(1069,68917073730266362789060802),(1070,1085494518957662409),(1071,113810661916807),(1072,1121520016703504534),(1073,544971293200973880),(1075,118210788769934),(1076,7896134288640320413774),(1077,9187577558973266985127),(1078,8412728726839155589314),(1079,1040449725315760270),(1080,4353940568632795340862),(1081,8412728729038313029826),(1082,7084252354570109820987),(1083,1121523865866666196),(1084,1067478468093370536),(1085,968374536406941831),(1086,1121531012960420020),(1087,1080987068824666158),(1088,100615649910926),(1089,114363102478511),(1090,1085485721589465289),(1091,563012083009732682),(1092,9187505493132019597506),(1093,8855301946026721869968),(1094,968389382498336903),(1095,1085495068847743184),(1096,116009685147786),(1097,563013731270271036),(1098,4612231018861204095058),(1100,1040449725517127830),(1101,1116998273120706712),(1102,114363102093451),(1103,114363102445713),(1104,69521130766643865874161798),(1105,1085494518957400233),(1106,1026944424931295426),(1107,4169446078257234583566),(1108,8596714223584733315142),(1109,72846193301955953345216706),(1110,136904768422068),(1111,4722929486155689426973),(1112,1040449723772100783),(1113,13892763787),(1114,864776896872423488),(1115,1117015867454570701),(1116,114363102478471),(1117,52594029082358659680763950),(1118,69521204589670402503540930),(1119,1121520017039089872),(1120,121509995208902),(1122,8486331036855090659496),(1123,616559428347311871236395253830),(1124,562985691509047338),(1125,4612194977416445403153),(1126,1035933474659762223),(1127,1121523315976634537),(1129,1121523315976364201),(1130,70126220951341723301773506),(1131,1040455772629491847),(1132,1121530463808970968),(1133,936862535235461255),(1134,41210611666414574447604504961240686730),(1135,1080992019110232231),(1136,75264635363083714307678375),(1137,932345739924816007),(1138,596758433233287575521941274694),(1139,9150269675879394713648),(1140,4243233079294843084879),(1141,824254948606820487),(1142,436897547668676625),(1143,1040450275608510671),(1144,1121528814205984976),(1145,4612217505313207337019),(1146,136905372664009),(1147,544971293200973849),(1148,1026919682631098536),(1149,576496490122706969),(1150,1121530462130938039),(1151,15435948079),(1152,436900847076180033),(1153,4612217503662865915966),(1154,16443449524),(1155,132506990485680),(1156,534855082416361340200658010191),(1157,1121523865128206516),(1158,9187564043226448634064),(1160,8855085706165807865899),(1161,990911229328965786),(1162,11677458478),(1163,132506722107595),(1165,11677712430),(1167,4464621024826768957457),(1170,1026919683100868776),(1171,1121523863249158325),(1173,4722884457306845331515),(1174,1121523315238314134),(1175,616566985868164851538708725954),(1176,7969961829223548510375),(1177,1121523865061171383),(1179,130305953980587),(1180,1121528814205984944),(1181,75264192600716640590872729),(1183,1044962122311327951),(1184,563003286044147741),(1185,833236304170303548),(1187,118209782341767),(1188,1121502422705299632),(1189,75264524642109965081100456),(1190,100616455241874),(1191,96768768688143),(1192,4722884455657577889851),(1193,9187505488733838868674),(1194,8117531279314249793682),(1195,70126220951343373106135234),(1197,1121523865866707160),(1198,9187564043226448634072),(1199,563012080190840849),(1200,481917598943272974),(1201,1103483076057931942),(1203,9187564044322335940742),(1205,9187564043226314367183),(1206,66498853124626031253307535),(1208,9150598489787470610632),(1209,4243215040154167599151),(1210,69520872489715433678684294),(1211,4612231017210728382493),(1212,563013732343996476),(1213,1116971880478679087),(1214,15436529783),(1215,4612231017210392862780),(1216,8412692694193309008011),(1217,972895730904776839),(1218,113261912383542),(1219,6715321993193187229750),(1220,4612122919274195460125),(1222,1116992773347090489),(1223,6161743979463571816470),(1224,15503769766),(1225,8412683685340961161351),(1226,936862535571259531),(1227,819741454247182390),(1228,100059182391339),(1229,4722875425365827223599),(1230,6715258910908740976686),(1231,114363102445743),(1232,1049465169229701254),(1233,96768767647783),(1234,562985691509022737),(1235,1085463729074946190),(1236,10268860558),(1237,932356186829086859),(1238,1040428282691272873),(1239,131953610055734),(1240,8486322025257252274310),(1241,13960339651),(1242,96218408665226),(1243,544988887534764112),(1244,4612217505313006010430),(1245,52231164887096),(1246,14497276099),(1247,361522017892742082341798158395),(1248,7933036814230610911367),(1249,544988887534731344),(1250,1013423729169260689),(1251,963853889651286074),(1252,1035941172315086919),(1253,7969961822627082592394),(1254,118761685573767),(1255,571996609764109536384279568406),(1256,4058765635257266298927),(1257,70428415490240335155151042),(1258,563013731270271005),(1259,1117015863091470423),(1260,32342270848831749764554766),(1262,13893132463),(1263,8265082710607321956496),(1264,4722659250934311739417),(1265,16443400371),(1266,873796744135131270),(1267,3505174140419878133785),(1268,10067493003),(1269,12081062039),(1270,932341341341573255),(1273,101167352152230),(1274,8486470663288824971398),(1276,1040432681274695830),(1277,1008905284121591904),(1279,9187564045974489211056),(1280,968391031765778567),(1282,8486443636193032790150),(1283,70428415436174596618125454),(1284,4612231017210728374301),(1285,7895909108658951888924),(1286,5387070839946763231283),(1287,1040455773166624934),(1288,74960522106096258035064984),(1289,914328042880680078),(1290,69823804979453883109982342),(1291,1049448126799470726),(1292,1085495067438088337),(1293,8486326528305781686406),(1294,128106460790951),(1295,16107184225),(1296,126458199982199),(1297,1080943079298834479),(1298,4612203968122623287338),(1300,15906463915),(1301,119304595710031),(1302,576525630872207419),(1303,130303940485286),(1304,74960559017599351705911430),(1305,14362271799),(1306,13825335343),(1307,13825065023),(1308,4612231017210392829981),(1309,1253471),(1311,69520208325863988520140968),(1312,16175112368),(1313,7158165463547868733606),(1314,132502896590993),(1316,122408351372412926619615298),(1318,932341891634380939),(1320,114363101986955),(1322,97315168198715),(1323,576496490458341432),(1324,68723839295544),(1325,9187564043776405405867),(1326,9187564043226247192752),(1327,517946946456313898),(1328,563016478237351991),(1329,68917073743777711762563266),(1331,563012080190840879),(1332,1080987064529297504),(1334,101713214709819),(1335,9187505493132288139458),(1336,8523269561548874842287),(1337,103916131229862),(1338,562985691508981786),(1339,576496490458251311),(1340,131955220668463),(1342,7600923328665922953231),(1343,8265136755452319170704),(1344,1080949679992610877),(1347,3712052378169726105797230275715086),(1348,1121528813870317752),(1349,15571148995),(1353,132506721951920),(1354,126456051982451),(1355,9150125549143829438511),(1356,136347495292971),(1357,131948911910955),(1358,126451824091242),(1359,9150512885652569923662),(1360,1116976276981882938),(1363,1116978477548707933),(1364,963853891463290969),(1365,8486186877131357364311),(1366,103916198355110),(1367,6789212565475876470904),(1368,8322408495),(1371,8486452642841458229398),(1372,9150593986187239162008),(1373,16644882551),(1376,1121523863517585558),(1377,927820695726727249),(1379,8117513263266808783002),(1381,8321884203),(1384,1117024656970113136),(1385,1080990362393010288),(1386,126457662595150),(1387,1040450275608486038),(1388,8412692695292820635790),(1389,69823878775441777262977166),(1391,9187564043225643098295),(1392,616568195125877223662843969680),(1393,9187559539074112348340),(1394,1035937327380496551),(1395,1040455771018895529)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2400952 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x5ec09c874d0d5d 0x36416d83cd1072 0x3dc01e832d0656 0x14406080fd0052) (w 0xb3c201836500f6 0x26fc386407b804e 0x56c03d85150b1a 0xb3c01e832d0656)) (q (w 0x1ee02880fd0052 0xd1c2058011005d 0xc0c18283cd083e 0x1ec05880d701d2) (w 0xb3c01e80510806 0x14401e83fb004e 0xf6140885a804f 0x274a03dc849122d))) (q (q (w 0xfe402840c1886e 0x5ee4f385fe82b7 0xb3e21f83c30a19 0xe32181c3bf0615) (w 0x1634386830b8ff2 0xf3406b80d90eae 0xe4602880fd0052 0x10d40dd86c90231)) (q (w 0xb6448b847f00e6 0x4fc1ba839105ce 0x3f407d83a3004e 0x1ce028886d0806) (w 0x178c2a4820f0ffd 0x219a16cc02709ca 0x1cc15784070172 0x27642e440738806)))) (q (q (q (w 0x1c1c2ee8527072b 0x3f401480fb004e 0x1a0a1d6c04f00a2 0x4b42ca43bf8236) (w 0xa407d80f1152e 0x17121f7c05101fa 0xefc1f783fb9176 0x3a41d683bf90b2)) (q (w 0xe441a483770792 0xa407883a309ca 0x17221d6c05101fa 0x15ac2ee85a90f76) (w 0x32c1df80270bca 0x3f401480f109ca 0xe542d443ef80a2 0x3ec01385dd0a4e))) (q (q (w 0xe5602880fd0052 0xfbc074804f077e 0x1cc28283ad0172 0xa407883a309ca) (w 0x20b2039c05101fa 0x1b2406c83c9104a 0xddc1c843ad81d2 0xefe02883a30172)) (q (w 0x1c142c6830b0a39 0x1ac03283910692 0xa41d183bf075a 0xc2e0bb805101fa) (w 0xb640c9885904d1 0x1cc18582e708fe 0xa41d184e509ae 0x1ce028886d01fa))))) (q (q (q (q (w 0x1e8c2a084530a41 0xa407d80f109ca 0x14fa16cc05101fa 0xa407d82d90f46) (w 0xb661fd805101fa 0x1d24185c0e30799 0x1ca1d6c2830502 0x1722039c3ad075e)) (q (w 0x17941d6c52712be 0x218a1e4c5df077f 0xa407884e51502 0xad41f7c05101fa) (w 0xa407d80f1056b 0x1a421fdc05101fa 0x1a6429f85fd12be 0x9c1e4885907f6))) (q (q (w 0x3f401480fb0746 0x14c45343fb80a2 0xfbe3dc83ee884b 0x122039c07307f5) (w 0xfbc08d40338066 0x19ec22985788237 0x56c03943ef89ca 0x56e07e805080e7)) (q (w 0xfee2bf86b30a41 0x10ce03983ff00a1 0x15e412181f71125 0xf641ee82990cf6) (w 0x10cc0fbc3cf07b6 0x26f40ad802900a2 0x279c2f6407380e6 0x10ce1f4864e87bb)))) (q (q (q (w 0x1e72039c07308f5 0x14427280f7131a 0x1a642c1843f804e 0x15044ea852088a7) (w 0x7dc014447b8e12 0x26cc028815b07fe 0xdd41c841f780e6 0x1441d183091172)) (q (w 0x26cc028803d10e6 0xa201ec1f700e6 0x82c07880fd07de 0xf433c85d90ab2) (w 0x9c02881f70746 0x137426b807a807b 0xa44c681f7070e 0x9c02880f701fa))) (q (q (w 0x263407d80f1056a 0xe4401380fd0052 0xf41dd834f04c2 0x1cc4d988a501ee) (w 0x46a03dc1f700a2 0xe1c272807b0a36 0x26340fb803d01e2 0x9c07b80fd0052)) (q (w 0x17f2039c05100e6 0x178c2b1858313ce 0x3dc07e802900e6 0x1ce013805101e2) (w 0x7dc01e829712e1 0x111201ec07300a2 0xd02039c10d022e 0x17e203dc051073e)))))) (q (q (q (q (q (w 0x2634359411b93ce 0x7de013805101ee 0x46c0fb847b0a7d 0xa2415c83c907f6) (w 0x263407d80f10522 0xf3c013815b0052 0xffc03d80f705ee 0x1ee01e8051073e)) (q (w 0x15ca08dc4330cbd 0x10fc0fbc57507d2 0xa403d811b01e2 0x2a0203dc05101fa) (w 0x3f401480f1123e 0x3c4121852100a2 0x14407e802901f6 0x1a4c0cf88e6852f))) (q (q (w 0x223c16188c0856b 0xae603d803d0522 0x139426b829704c9 0x3dc07e8029131a) (w 0x11ec15a802700a2 0x3f401480fb01e2 0xae4229805101ee 0x3dc07883cf05ee)) (q (w 0xa5e02880fd0052 0xad62a3877f0a95 0xffc160899f05b1 0x1ec01e84e5052e) (w 0x3f4014898d01e2 0xf6013805101ee 0x174203dc24313c1 0xa5e01385d307d2)))) (q (q (q (w 0xae62a983e90aa9 0x1e22160c2050f39 0xb6609381210452 0x256c4de80c11149) (w 0x3dc1fc80fd05b2 0xa5a060c02700a2 0x3040fb811b00f6 0xa407884e509ae)) (q (w 0x14407b80fd05ee 0x10c44ab407b807a 0xbc41f483dc8183 0x7dc15c8297004e) (w 0x3c401e807b117e 0x14407e802901ee 0x7de4d9881a80f7 0x26cc4528437059d))) (q (q (w 0xb640fb83f912b6 0xf6401380f701fa 0xf403d805107b6 0xb3e1d7881a83ef) (w 0x10c4210814b074d 0x27c15a42f79296 0xe541e6833f06de 0xbc414d804f01ca)) (q (w 0x163c4418309061a 0x3dc01384dd05b2 0x1ec07e802901f6 0x7dc1ff8387117e) (w 0x131a01ec051007a 0x233c21884950452 0x90c2a1407b91b2 0x135c3598267040a))))) (q (q (q (q (w 0x26ea0fbc19f09ca 0x3c421f856d0eda 0x14401380f7131a 0x16140bd8564856b) (w 0x179407880f702f7 0xad60138051056a 0xad615a815b0051 0x229216cc0fd0051)) (q (w 0xf4028832500fe 0xdf4180830a8683 0xa6443683430702 0x144192831f00fe) (w 0x229203fc341007a 0x26f4207803d028e 0xa62185c0510742 0xf34172833b00f6))) (q (q (w 0x9c217838101c6 0x103c03f89bd007a 0xc2c07d815b1476 0x157a03fc0510742) (w 0x1a4c2ef857f0582 0x28ec160c02709ca 0x112c078815b0052 0x1fc1a1840f137a)) (q (w 0xe84201803d028e 0x14a2172c051056a 0x150a185c51f0ff6 0xc2c0cf88cb11f6) (w 0x28ec01384d70792 0x3ec078815b0052 0x1fc1a189bd0896 0x103c201803d028e)))) (q (q (q (w 0xb9415a80510742 0x150435a856480ff 0x135c172807f0bca 0xa451d802709ca) (w 0xa602880fb02b6 0xae408d87fb0bd9 0xa417883e9052e 0x3c41604029804e)) (q (w 0x7dc185407f80a2 0x9c1d6805101e2 0x46c0bd85e48237 0xcac01380f100fe) (w 0xf40288029065a 0x14407b805105b2 0x2e403680e8804f 0xf601384e68053))) (q (q (w 0x1a1a028c8590b95 0xe0a03fc80708c2 0x1bea08dc01d0032 0x9c479415b8056) (w 0x7de01383f082f7 0x11fa14bc20b139d 0x119c30842b594aa 0xbac31342b98c0a)) (q (w 0x1814235860e8583 0xb9621e833285b3 0xbae403807f0c8d 0x1772185c0271459) (w 0x76a18fc67d0952 0x103c3d941db8442 0x13ac27786128667 0xd0601383f28677))))))) (q (q (q (q (q (q (w 0xdbe32084670ccd 0x295a1c8c94313f1 0x13d430c43958476 0x266a1cfc75b0d32) (w 0x1f6c2fc43a384aa 0x1904276864e875b 0xabc09d84268777 0xcec34e8618855f)) (q (w 0x287c534866e8677 0xf6e33080e88793 0xf7624f84a50d29 0xf742f084990bc5) (w 0x1934233868a87d3 0x193c233868c87df 0xda6013836887e3 0x10b21f9c02707e9))) (q (q (w 0x9c1b843f5804e 0xdce013837286e3 0xdaa1b6c02706d9 0x9c17e436b804e) (w 0xbe601382f885fb 0x240a17fc02705fd 0x9c27443f9804e 0x10b601387f487f7)) (q (w 0x2502219c0271211 0x9c495443f804e 0x28e01380a288a7 0x26e223dc0271311) (w 0x9c4e144d7804e 0x1386013880e89bb 0x246a272c0271201 0x9c4db44e7804e)))) (q (q (q (w 0x13ae013895089d3 0x1e0227ac0270ca5 0x9c43844ff804e 0x73601381cc8a07) (w 0x22ba282c0270d81 0x9c06f450d804e 0x91e013824681bf 0x21f2013c02708e9)) (q (w 0x1a5a23ac5690862 0x3f430a450f89da 0x147e34b84ef0a37 0xe8445f88f51149) (w 0x148631a86770cb6 0x89c485843d0d4d 0x183a21ec11f087a 0x135426987e5082a))) (q (q (w 0x197c27786068a8b 0x1d141d7858e8a8f 0xca2a4c3a10656 0xbcc03e816f01ba) (w 0x13bc2b2403388fe 0x13bc30740dd8a9a 0x9fc06045558d0a 0x13bc30645598b72)) (q (w 0x13bc30145638cf6 0xcfc1b445758c7a 0x161614d83708af3 0xc3403c88830375) (w 0x193c029854080f3 0x18122caca7d09de 0xdca2d1c64f09de 0x13bc34645c5867e))))) (q (q (q (q (w 0x174e51f88c48b8f 0xffa305c01b0285 0xa741b84627914a 0x152445288448c7b) (w 0x1ed41958a5d1366 0xf9e1f3864a8c7f 0x254c20189cb141d 0xaa431a867705aa)) (q (w 0x25f451983dd05b6 0x46c151465383ca 0x1a3c1fa853c8547 0x254c33588ab0646) (w 0x19dc1c383a10736 0x1c4c15483dd0c6a 0x28cc0f2897d0ca6 0x26ac2018a148647))) (q (q (w 0x21bc191811b0546 0x28cc31a82a90ca6 0x1a5a151c1e512fa 0xc641a0832387aa) (w 0x3cc07b853d0cd6 0x192c26980eb0b02 0xf541a046538546 0x197637585fa8cab)) (q (w 0x236454481dd0979 0x137c26982648cbf 0x198610083e587ca 0x160233cc40300f5) (w 0x134c1f9467b81c2 0x56e0ad85fa8d23 0x56a114c1dd0451 0x194c2b084d3040a)))) (q (q (q (w 0x19ac15183e68d3b 0x1604335832301fa 0x1a5a1f3c0ef01fa 0xf9e1f386150d3a) (w 0x120437680f90671 0x100c4a5885d035e 0x25f4519843d0862 0xf9c34782a303ca)) (q (w 0x1a5a34ec3ed07ba 0x8140adc4d302b6 0x194c2b0869d0c2a 0x21dc07e86788d3b) (w 0x10c434e866b0742 0x25f432983e70d1e 0x19dc0f283dd1466 0x108449888d487bb))) (q (q (w 0x23d44ae88450806 0x18d433b84c70cbe 0xf9e21883dd0bc2 0x170c186812b0289) (w 0x1bf406084210326 0xcc4201884f122e 0xf9c1d088890756 0x136c26f86350cee)) (q (w 0x51621883dd0bc2 0x112c1f3c343085d 0x23d431a86770656 0x14840a287870742) (w 0x5160a28681094e 0x10be10a89630989 0x14f2290c6eb0d2d 0x197434b465381f6)))))) (q (q (q (q (q (w 0x14f40a2868f033e 0x1c920a2c51b01f6 0x14d444d81d1086a 0x4e445880f703fe) (w 0x67c0ca868f0146 0x185455d84df0cee 0x178405d84d301be 0x64c0a285b507ba)) (q (w 0x1af42b0451b8ca6 0x1a5426f851b01ee 0x134c0a280df0c2a 0x20aa0a2c3dd0bc2) (w 0x2d43be451b8396 0x122c1108a888a6b 0xb6c28946538b6a 0x27ca32ec30d0f36))) (q (q (w 0x2f44c14681885e 0x27e441181fa8d3b 0x734051869f83fa 0x137c0a2866b09a6) (w 0x1a9e1ee85e10436 0x1a063c381390d01 0x29c4359c3f50d75 0x134c0e680a30c6a)) (q (w 0x86c26f81450cd6 0x1ad61ee85e10c2a 0x28c0ef86b31291 0x17842698615039a) (w 0x51433584df07ba 0x11042618905070e 0xe1c35a8787074a 0x178430a821b08e2)))) (q (q (q (w 0x2ec35346b387ba 0xf742f0861508e2 0x134c0e680a30d02 0x86c26f81450cd6) (w 0x1a061ee85e10c2a 0x86c34082ef0d65 0x134c30a81cd0146 0x51433583dd0bc2)) (q (w 0x37c30a468189be 0x1a9e1ee85e109a6 0x2ec0fd46818d02 0xc4c1a046b38f3e) (w 0x5cc2c0847f0646 0x1e1c35986cb0342 0x86c21e894914e2 0x1a0434781af0d4e))) (q (q (w 0x18d430a81cd0146 0xf742f084df09a6 0x20420d0c1450cd6 0x1e1c53880710176) (w 0x17840c6863514e2 0x18d43d8468187ba 0x1a0428d8681031a 0xf742f08a710f0e)) (q (w 0xc8c0fb46818c6a 0x254c16080e10b02 0x75c0ea84c5070e 0x134c31a867703a6) (w 0xf32070c1450cd6 0x19dc4a983770582 0xc8c33d41d58c6a 0xa6411e84cf0582))))) (q (q (q (q (w 0x77c0f084950d2e 0x131c262843b0922 0x1e1c269867703aa 0x18d41ee85e114e2) (w 0x51433581a10bf6 0xfc02180e103f6 0x1e1c28d810d006a 0x178409b863514e2)) (q (w 0x1b9a070c68107ba 0x584086882b011e 0x1a040c480e10d96 0x29c43c3812f026e) (w 0x38631a83dd0bc2 0x7f415980b50a25 0x1e1c070818f045e 0x18d41ee85e114e2))) (q (q (w 0x6261bc84c681c3 0x178453880bb0f0d 0x21aa0eac63507ba 0x7f4070809b03ae) (w 0x18d453881d503f6 0x26e00483dd0bc2 0x4340e580e115c5 0x29c40fd81370136)) (q (w 0x17840ea81fd0c6a 0x20c0e2409b87ba 0x20604081c481c3 0x64c2fd85210341) (w 0x1a5c0d086610136 0x7560a982ee8137 0x7f4100815b0341 0x178404d8abb0272)))) (q (q (q (w 0x26c2da80bb07ba 0x15a204dc3dd0bc2 0xfca0adc21512c6 0x197432541e18626) (w 0x14f4189831700aa 0x19ac26983f507e6 0x2dc2898787028a 0x2ec32d848b0162)) (q (w 0xf742f080a7028a 0x160423d86968647 0x196c24581a10cd6 0x178405d80a7028a) (w 0x100c57344cf87ba 0x120447881710376 0x9741ee85e10626 0xfcc218809b0342))) (q (q (w 0x19ac26984cf01da 0x29c0a2865b0916 0x16d43c383230d1e 0xc8e1ee85e10176) (w 0x133e0a286910cd5 0xf742f086530cb5 0x2752325c387028a 0x1584075858107aa)) (q (w 0x197c34a8397095e 0x514335864b0702 0x12be1c383230342 0x1e1c1c18ab70701) (w 0xc8c04d84af0c97 0x1a5c1c383dd0bc2 0x23c40b8802c895f 0x106436581e102e3)))))))) (q (q (q (q (q (q (q (w 0x19ac269843105ca 0xf742f08323028a 0x12bc26742e5895e 0x3b423d8580899f) (w 0xe0c15484cf1586 0x51433582e50b6a 0x1a5c25783230342 0x1784191809b0c96)) (q (w 0x1b0c3b942e587ba 0xf961f281a088f7 0x24142c889670985 0xf9400481cb0402) (w 0x11ec44683670ee6 0x26c31a86770f22 0xe6c1ee85e10646 0xf9655d82e50f0e))) (q (q (w 0x11ee00186c313e9 0x3a4068850d0b01 0x51433584d307d6 0x1e1c1f2847b095e) (w 0xf742f0809b0646 0x64c29043e58d2e 0x19dc21889530dda 0xf9417281a10c6a)) (q (w 0x83c0ca8262899f 0x3ac07685610a7a 0x8f425883d50b02 0x6840a2866b09a6) (w 0x133c34a809b0b86 0x302131c6970bf6 0x16d431a84b18806 0x28640da86ca899f)))) (q (q (q (w 0x16d421884cf0372 0x24143d48568836b 0x6d40f0802d02e2 0x98c2da84310832) (w 0x134c25782e507ca 0x51433583dd0bc2 0xc8c04d81a104ba 0x17ec11e8696828b)) (q (w 0x68426983a30342 0x26c2e181450d1e 0x51616a89c08137 0xf20d0c09b0079) (w 0x37a0dac69709da 0xac2fd41b99266 0x269a0d0c1a103c3 0x135c344426380ca))) (q (q (w 0x78404d82e58d2e 0x1ca21eec68f0647 0x95428143e58012 0xe8e12183a2895f) (w 0x442257c463095d 0xc6c17e411180d2 0xc340268044899f 0x140e14d8372809b)) (q (w 0xb4417f45218622 0x192e09c84268a7b 0x1372329c32b02e1 0x20c19e465d8626) (w 0x19ee01585e68cc3 0xe7a340c0f10e15 0x1a4638585630b1e 0x6ec261811f1209))))) (q (q (q (q (w 0x10c4329802d0f52 0x3ec34882b71106 0x222419883b10742 0x1c2c2b1839f0aea) (w 0x15d453742b78676 0x1a463858563073e 0x1f4024800912a9 0xcc23f82f302de)) (q (w 0x222419883a10756 0xcec2b1839f0aea 0x134c45440338e16 0x147c346840109aa) (w 0xe7c1d085471392 0x12615b86850e16 0x64401281550375 0x594386841b0256))) (q (q (w 0x36407280e301ae 0x100426a84d301f6 0x96385851f0d1a 0x1bb401285790799) (w 0xac401984570092 0xe1c26986851392 0x1a041d085470762 0x15d44448691056e)) (q (w 0x1c2c19d8563073e 0xe8419d85750962 0x9615b870b073e 0x134c346840111c9) (w 0x2724342851f09aa 0xcc401282e711e2 0xcec2b185751112 0x1c2c1cf83a10a8e)))) (q (q (q (w 0x7041a54025856e 0x172c04f837e8093 0x26d4387812b026e 0x179c1e680d901ae) (w 0x151203ec4ef09a6 0x1f448b80e38852 0x13c2ca85ad0092 0x3741d085470756)) (q (w 0xec445280fb0766 0x158c2ba88890662 0x13bc308860f0802 0xe7c19d851f004a) (w 0x135429e40498e16 0x9427788cc80fb 0x27c20c85ca82ab 0x6ac3a58371013a))) (q (q (w 0x5542d684d30dda 0x1f4019844f08ae 0xecc06e80f10b46 0xcec1c388890a8e) (w 0xec42b18575114a 0xe7c1d087e50092 0x38c01284ef0e16 0xe8428f860f0802)) (q (w 0xe7c01284ef0c22 0xe842ba80c10e16 0x1c2c1cf833b0806 0x10840a58078804b) (w 0x15242188653005a 0xcc4201802505aa 0xcec2b185751112 0x2112012c70b073e)))))) (q (q (q (q (q (w 0x941958563111e 0x2292019c70b0676 0x15d442280330876 0x1c2c1cf833b0ac6) (w 0x171c3084033804a 0x223c21488e90093 0x155401985a30a8e 0x147c2b183ff12ba)) (q (w 0xe7c19d80250e16 0x2c00287ea80f3 0xa742dc8554800b 0x151c1cf833b0536) (w 0xbf4005c0330b46 0x16542d184d50806 0xcc385833b066e 0x269a03ec0790626))) (q (q (w 0x13c00281a50de6 0x168c26a87e705fa 0x1f4051800b0626 0x125426c80330806) (w 0x112c1cf80250982 0x158c2ba833b00f2 0x135426988a90e16 0x24bc2aa84010016)) (q (w 0xcc03c83350806 0xcec28f80490aea 0x1004463870b073e 0x134c005892f0aaa) (w 0xcd4019802509aa 0x147c20180790aea 0x124385839f0676 0x1447a83e6800b)))) (q (q (q (w 0x112c195839f004a 0x1c2c2b185750676 0x30c05d86788017 0x2c32f8a890702) (w 0x112c1cf8025000a 0x1c2c19d85630aea 0x158c01288f50c4e 0x1c2c19d839f0aea)) (q (w 0x403488a0800b 0x112005c16302ca 0xb6c44e876500d2 0xce2188a8a804b) (w 0x1bf2024c98d00a1 0x19fc2ef89f9097e 0x10c454588d480a3 0x1f6002803c80f3))) (q (q (w 0x199a060c06714a1 0x16ec05140dd88ca 0xc05b894c81c7 0x556253803c8297) (w 0x70646a82bf083d 0x1812158c4d70c8d 0x12ac2ee42b78c42 0x76449342bf8cae)) (q (w 0x130411484c683b3 0x634305818a8453 0xcd622e803c85e7 0x63c24083050845) (w 0xcee1038862866f 0xf21bfc72b061d 0x11b401e439f88d2 0xec623686ce8757))))) (q (q (q (q (w 0x288a1f3c02b0b91 0x106e0bf81811222 0x179422bc4ed0a19 0x130620387688963) (w 0x13562fe82070bcd 0x6f608c81170379 0x21bc23c80430319 0x19405d8089127e)) (q (w 0x227401f8a0689df 0x2c166453d80e2 0x1f64000853d0dce 0x48c08f8071042a) (w 0xb1e163833c859b 0x9e413e84470c59 0x111e250809a867b 0x47c29ec2cb0881))) (q (q (w 0xc2a2a2cae30986 0x168401e454788d2 0x26c19a86888aab 0x24922b1c5fb0056) (w 0x1aa401e4575834a 0x1656251809a8af3 0x19ea01bc2e9006d 0xff43c642e984aa)) (q (w 0x2a0413345a3861e 0x6a433445bb8c26 0xde43b141a98a76 0x1e24110848c8b8f) (w 0x182e0d78a40891b 0x1412310c319087d 0x14c3df45058936 0x19e62f885330cce)))) (q (q (q (w 0x17c2340c0330c65 0xc4c26c80fd0caa 0x3bc2b685ff1106 0x195601582530cf6) (w 0x1a462c683cb10bd 0x1c4509802b05b6 0x2cc4e383f28d4f 0x3d4359c0d70e9e)) (q (w 0x1a9c07e85f1063a 0x14a40d785f909b2 0xac129867b035a 0x63c01586908d4f) (w 0x1c4353818d0086 0x17e450e84808d23 0x1acc189831d061e 0x17c407c80f50a52))) (q (q (w 0x1a9c0c7869101fa 0x136401580710caa 0x28dc129867b03ca 0x16ae015825b0b56) (w 0xac41e81cd0211 0x1b12084c2e909b2 0xba426c81cd0056 0x16ac01589150b92)) (q (w 0x16ae2d583e685d3 0x1d3c44e81c71369 0x1bd232ac07113ba 0x1c44ee86550182) (w 0x1bd438a874e8cab 0x1a46471807113ba 0x195419583ad0bed 0x19ec17485ab0056))))))) (q (q (q (q (q (q (w 0x41c14d85c4875b 0x93c17d83cd013a 0x137c06c82db1166 0x1a441e785ab05d2) (w 0xeb61d682e90b56 0xeb401580f10ad9 0xac2ff43ad81fa 0x195644484c68b8b)) (q (w 0x1b321d6c3ad0b89 0xd66261850106b2 0x1c44ee82db0de9 0x5360a682fa8b8b) (w 0x41c4e385c509be 0x27405d80a70be2 0xeb417485ab0056 0x1f6400080388b8b))) (q (q (w 0xe63a7821313f2 0x1d3c01c80d10215 0xe44c988168073 0x1c43a7802b0be6) (w 0xeb417485ab0b8a 0x10644fc82cc8073 0xb341ac81b88427 0x43c4807113ba)) (q (w 0xd6606f821b0fb2 0x10bc0ad86a504b1 0x1da409c80430eca 0x84c05d80a706b2) (w 0x86c3c487d90e5e 0xeb401c878501be 0xba403885ab09b2 0x1d94041818e8073)))) (q (q (q (w 0x1bd43f887690272 0x1c44ee80b70176 0xf94041889c82b7 0xeb63f6882c8427) (w 0x1d3c0e3800b0321 0xeb415589dd00e2 0x2774038874f038e 0x1ccc047882c875b)) (q (w 0x20c4cf83ad04c2 0x1d3c03882130346 0x63a109c9dd02b6 0x56c3a78213038e) (w 0xba44ee80710072 0xe601585ed0b56 0x56e06f821b0d3d 0x111c01c82b10c91))) (q (q (w 0x71e09c86450c9e 0x130c16589910881 0x169421781d7100a 0x187410d8789034e) (w 0x66406f87610116 0x56c06f821b038e 0x1c9409785248333 0x23840ef8ae2834f)) (q (w 0x86c3b58273155a 0x2ec1ac41c781be 0x37c10d813915c6 0x1d9407e82588427) (w 0x168c01082a9021e 0x442087c0c50322 0xb2c3ba810f0032 0x10bc0eb84c30a8a))))) (q (q (q (q (w 0x84c3b089f30116 0x71c0d680df0436 0xc42087c15b0332 0xc3a088c27f0502) (w 0x168a0adc31105c6 0x86c47e84c3083a 0x1654242419981be 0xd4c477878f007a)) (q (w 0x10dc20e815b0532 0x7343c481b911fa 0x37c10d81110146 0x3e448281988373) (w 0x54445641b98372 0x37c10d81b9118a 0x2b840cc415183ea 0x47c0a080f901be))) (q (q (w 0x546073801f02a2 0x86c4a481bf13e5 0x2ab40a880f901be 0x5460a880df0436) (w 0x4ac34d81cd10a9 0x37c10d815103fa 0x3f433484630be2 0x54607c80a3039a)) (q (w 0x5440e680fd0c81 0x43e01c810f0146 0x43c0a8c0fd0791 0x39c2e3830e821f) (w 0x29cc4a484790296 0x10ec47e85690297 0x7f404586e90986 0x27cc087821b0ec2)))) (q (q (q (w 0x3f412641998436 0x27aa0ccc1990373 0x23f4261843b0296 0x7f404586e90ad2) (w 0x66406f821b0ec2 0x11e43b9408b821e 0x72c0eb84190ad2 0xee20a5c21b03ea)) (q (w 0x3f407380bb06aa 0x2b7c2b48495018a 0x86c0a581fb036e 0x77c2b488c4818b) (w 0x86c062894903a6 0x7c0b68404818b 0x174a0a5c1fb118a 0x25240a58aaf02da))) (q (q (w 0x52e10d8789095a 0x1e240a581b30251 0x37a062c0c50436 0x22c062814b8372) (w 0x2b9446d408b821e 0x93406f40c58282 0x1224081843d0283 0x732045c10f0116)) (q (w 0x22c07e86410776 0x21a2045c0390146 0x14343e183870732 0x15cc09b864f0c3a) (w 0x187407a80ef1486 0x22c0d7821b0c82 0x3f408783bb01be 0xf0c3c588448333)))))) (q (q (q (q (q (w 0x125c09c834d0886 0x1c9410d852d0eee 0x6bc5208211042e 0x37e10d80df049a) (w 0x1dac3aa82cd03b1 0x5060a081af01be 0x50439281690e79 0x6bc06f87551482)) (q (w 0x47c08e81a68283 0x5060d78a410282 0x5cc244863f0975 0x504195810308fe) (w 0x66406f87550ed6 0x43c04581af1482 0x37e20e88de8117 0x21e2081c0390079))) (q (q (w 0xe1c1b6410f881a 0x6660cb8a9a8283 0xa8a03fc2f500fd 0x3f400241a7894a) (w 0x6fe14887b4836f 0xf9203bc00300ed 0x58413141c7801a 0x84612d83b083a7)) (q (w 0x272a109c461099d 0x23b401c4217937a 0x96e01587be84b3 0xe8a131c4990fc5) (w 0xebc447429189f2 0xac64de88bc8547 0xe2165c40f12b5 0x13dc1f942cd903e)))) (q (q (q (w 0x70654581c085c7 0x18f2174c4a306e1 0x13c425c4359894e 0xe66279850c86db) (w 0x13221d1c0050b75 0x13ec01343ad881e 0xe460158390804f 0x99a12ac255150d)) (q (w 0x4221d8c25d000a 0x13c4282410982ee 0x48e09184748777 0x85a1e4c0b508f5) (w 0x101c154800115b6 0x1d7210bca15141e 0x7e21f2c19312c2 0x12b41048aaf0252))) (q (q (w 0x37a202c14b0436 0xacc4da40df8586 0x14cc34d82328587 0x1944253817a8467) (w 0x2072206c3850be2 0x103e0a5821b023e 0x2b940fa89e30819 0x86c435840f118a)) (q (w 0x19a4045846f0296 0x21fc0e686650cde 0x86c2c8815101fa 0x21fc0e686250296) (w 0x1642206c0fd02a2 0x734312814b0436 0x103e07e815110fe 0xe14328859502f5))))) (q (q (q (q (w 0x7d456085f101be 0x19bc334808b08de 0x3f40a8887f039a 0x5ee0a5821b0f9e) (w 0x16640bd80b103f5 0x734206840f027a 0x5440a5821b10fe 0xb0c4f2417b81fa)) (q (w 0x4e441d89f90eea 0x130a0fac14b0436 0x9b40eb842f0a7a 0x5ec0fa821b15c6) (w 0xeb20ebc14b0ec2 0x4c14483f5070e 0x53c08685990a2a 0x77c24a8273035a))) (q (q (w 0x7d410d886b103a 0x75c09b814b01fa 0x278c435417b82f6 0x2ec0fd81fd13ea) (w 0x52c10d808b05ea 0x282a0ebc17b0002 0x7d61f98aa9087e 0xbd40a8853b01ea)) (q (w 0x552136c1d70116 0x17c433286510056 0x1a8407e815104da 0x3bc0eb808b05ea) (w 0x1a6c025415581f2 0x21fc0e6866901f2 0x3f40a8808b05ea 0x10bc40289908097)))) (q (q (q (w 0x7f4025876b0b4a 0x82404582f50ec2 0x340a5821b095a 0x12e0aa817b0012) (w 0x22c237812b0465 0x7342f8802b0cd2 0x554025813910fe 0x12e07c80fd02a2)) (q (w 0x55602980f90a81 0x17fc0aa825b0d19 0x13b40e6417b8116 0x22c07c8678839b) (w 0x5ec0e685f10056 0x5541f2417b8256 0x22c2388aad04e6 0x73434685ff0436))) (q (q (w 0x5560bd814b0096 0x86c556858704e5 0x3e429980530be2 0x22c0aa817b0296) (w 0xf320aac1550cce 0x11fa0bdc10d0f9e 0xee414988510f6e 0x7ec21d88fd0176)) (q (w 0x23e43cf81d903be 0x22c17a818d1066 0x3e43aa84ad0412 0x6bc077880b01ea) (w 0x52c10d815509ce 0xb040bd41cd8096 0x241c4ef83390516 0x1e7c202817308fe))))))))) (q (q (q (q (q (q (q (q (w 0x39403281fb03fa 0x202c0e682b301ce 0x6bc3aa80f901de 0x22c17a815509ce) (w 0x3f40a5804b0436 0x152c10785fc8097 0xedc0ab89ac8117 0x55626a85c88297)) (q (w 0x1db42b682430bfd 0x5ce0d5857482af 0x5ee06c80d70e1d 0x26aa0e6c67b00f9) (w 0x1b2438782db0da6 0x15341c586070052 0xd042b783cf01d6 0x1c400283f3087e))) (q (q (w 0x19ec05183130e9e 0x75e3de86148053 0x183c3a084a90079 0x26d409b813b0b96) (w 0x766038867b000a 0x75a0efc0711369 0x179c3a7809d0cf6 0x172c39681df0256)) (q (w 0x5ec387873f0d92 0x3640bdc07103b2 0x1d4c37385ca83af 0x11740e641a7834e) (w 0xa4304832b0c26 0x3043088619034e 0x1c40bb81d702f6 0x184c22f860e82f7)))) (q (q (q (w 0xd5c3518362834f 0x41c02582f0839b 0x184c18b8604820f 0x766215836c83af) (w 0xa843c889951109 0x7ee2a4862683bf 0x73621881cd12b9 0x17da104c46b0aa5)) (q (w 0x1f210dc5f908ba 0x12c2b7407d8096 0x150c105820f0ad6 0x24e4176802c8467) (w 0x17dc20085f48487 0x9b639185dc84b7 0xa2e2bd82910d09 0x20fa148c3890cb9))) (q (q (w 0xe5c26e42b380d6 0xc641f942c18a9a 0xbb602587528587 0xe7a18bc45d0c21) (w 0x184400282f50072 0x238c05143578096 0x1c3c17a803906ae 0xda2176c2ed0096)) (q (w 0xbd408143578712 0x12c00285788207 0x1bc00088ea86c7 0x88405581fc80df) (w 0x13141af829886d3 0x12341da80c90592 0x2ac00380c502b6 0x4f400d806f0442))))) (q (q (q (q (w 0xda400a80230266 0x17d45338684802b 0x19a4533866e8037 0xe403e40ab8be2) (w 0x1bc1b1407d85ea 0x1a72062c2f50072 0x165408340c98742 0xab4298807d80fa)) (q (w 0xf6416741338192 0xcac2a488450e62 0xab400380c90266 0x4ce00c87de8193) (w 0x28c15688ff00f9 0x1f617a803900de 0x1a7445c82d512a5 0x1f600383af00fa))) (q (q (w 0xe1c4a983f30cc5 0x12c00280070d3a 0x1f419083130192 0xe2c1d5855a827b) (w 0xeac33242c9820e 0xbd401c87870592 0xeaa167c04b000a 0xbd401c8665094e)) (q (w 0x5405182cf07e6 0xc4c09e810700de 0x1417a803900fa 0x1f606482ad0096) (w 0x1a7408380151555 0xfcc06482ad070e 0x1f435f804b000a 0x1f40628447055a)))) (q (q (q (w 0xca41534015855a 0x40c223867112a6 0x1a7405e82ab1402 0x1aa40258005000e) (w 0x174156807d02ee 0x1e1c0624015802a 0x56156807d002a 0x2f450083290289)) (q (w 0x54331869d12a6 0xbd401c806f0146 0x1e3202ec0070192 0x32434e82ab00fa) (w 0x31202ec06d00ba 0x199402e8651094e 0xe405180c9002a 0xab403e806f05ea))) (q (q (w 0x176276868c802b 0x1de400089a1045d 0xe9c179816902ca 0x222a03ec755035e) (w 0x2bc4fc40bd823e 0x10840ac8444818b 0x40e22e857c8193 0x47e276847309a1)) (q (w 0x148a09ec4a50135 0xdfa094c12904a2 0xaa449f8a0f08f2 0x5660ad8298828b) (w 0x9a4349819f0a81 0x56e26f84d314b2 0x566154829f02b1 0x94609c83e30fc1)))))) (q (q (q (q (q (w 0xbd412880751161 0x1f5a14fc4030072 0x2a841cc42a781ee 0x19aa156c5fd0ada) (w 0x7841cf41b5836a 0x26c0da851f0136 0x170c344846903c2 0x143c28f866a836b)) (q (w 0x68628781a0859f 0xd8e0c781b10eb1 0xcda133c2670c29 0xcde21a81310356) (w 0x1a3a1b4c1830ef1 0x1174099842308f2 0x1a2420185a10ebe 0x6d4425801f0042))) (q (q (w 0xc3420e8916803f 0x26c167803c8267 0x694365436d83c2 0x168422e868f066e) (w 0xcde0da84030d12 0xc3a133c1af04cd 0x19ac195875f0266 0x1c42c0869707aa)) (q (w 0x10fc3354133836a 0x285a1bfc3130656 0x144c24180cb0e7e 0x1d945148023046a) (w 0x17ec0c6818f02ba 0x6d4038830d061e 0x8d40c98266846b 0x6d40f0868f06fe)))) (q (q (q (w 0x17ec2c0823f059e 0x155211ac3230d2e 0x8fe16781e10136 0x29d430a4267846a) (w 0x99e07782668647 0x2a22191c6970646 0x122c1c48695044a 0x702112c3ed070e)) (q (w 0x1cca1bfc1710862 0x29c4fc438583a2 0xebe2188a5a8757 0xed60c78a1d061d) (w 0x196c112813309c9 0x1da40d781450c2a 0x1c419b868f0322 0x1a242d0875f08ba))) (q (q (w 0x6840da80db0806 0x178447d861481b7 0x1c43478769035e 0x1a242d0875f08ba) (w 0x64c0d0850f036a 0x160407581338ac2 0x36e191815d01b6 0x196c11282db0299)) (q (w 0x100c04d851309de 0x1174347875f066e 0x1d3c00f809d0d12 0x17ec06d80cb0b42) (w 0x4ca00fc1a1036a 0x7c00480a10fe6 0x6840da85a10e9e 0x7e2fd80db0196))))) (q (q (q (q (w 0x185206dc3b50901 0x32c36880ef0fde 0x17842fd8323046a 0x63c095875f0272) (w 0x26c39e807102ba 0x7c0d081b503c2 0x7e0d085a10ac2 0x7c07582350b41)) (q (w 0xc1420f401f8342 0x1582099c02d0862 0x81c10785e1018a 0x2a22062c201036a) (w 0x80406286950742 0x1854134801f0cd6 0x6d40f081af000a 0x1a3a062c1930cb6))) (q (q (w 0x31616780c50ac6 0x11fc17387130aa9 0x18d433b886d07fa 0xb3c06281e10136) (w 0x31632d801f0cd6 0x19ac0628845047d 0x18d433b83bd003e 0x1a3a062c01f0cd6)) (q (w 0x26c0f080c505ca 0x974002871c818b 0xb429681c0828b 0x3dc2b0414d8862) (w 0x68600f866b040a 0x27c2b080eb0ee1 0x26c09581ed04ca 0x97400280c503c2)))) (q (q (q (w 0x1c43f0409b8342 0x6d404d818f00d6 0x26e20180c506c2 0x178409c86d504a1) (w 0x3141b081b50136 0x99c30a409b8806 0x6bc1ee409b8136 0x17ea062c1b50136)) (q (w 0x1404d81931032 0x3c42c080c50c2a 0xdb200fc01f0cd6 0x11fa00fc01f0ebe) (w 0x4e4064864b060a 0xae401e409b8ed6 0x100c33d80050136 0x1f8204dc04b0b5a))) (q (q (w 0x12c2d681390b6e 0x12b419a86fe818b 0x19ec00281e50136 0x12c20186110822) (w 0x12fc50780c48137 0x46404d87510ea6 0x101c3b58a2f02ca 0x4e430181850076)) (q (w 0x12c2d684030dfa 0x4e4402842e8137 0x138430340c58c96 0x1bfc22e80c5141e) (w 0x19ec00281e5095a 0x100c00f86110822 0x31602585ad0272 0x11e401286e70fc1))))))) (q (q (q (q (q (q (w 0xd44a680c5088a 0x59c0008009007e 0xd9404d818f136a 0x100c37e81390c1a) (w 0x1da201ac04b0b5a 0x12c2d6803500ca 0x11140d2874b082e 0x52c09c818b0c06)) (q (w 0x16b401a84030982 0x84c295409b8096 0x1c3c03480570c0a 0x26c25686ff0162) (w 0x192c14d841103ca 0x1da402784030982 0x15e02585ad006a 0x14ac10980710c09))) (q (q (w 0x1d2c0b981a30c26 0x15c4fc873303a2 0x1da40c5814b009e 0x100c325829b006a) (w 0x12c2d681390c1a 0x15e24c801e806b 0x6bc5498a110ef1 0xa3c0ef409b8096)) (q (w 0x32622e855c818b 0x72441489a30461 0x59e104855a8297 0x6162ab84ed0ac9) (w 0x17602e81b70ccd 0x57c2f884ed1595 0x13b42d3405d80ba 0x3f402e415f93f6)))) (q (q (q (w 0x13b4342405d800a 0x13b42f241a18cca 0x68e002804b0baa 0xe020dac40305ed) (w 0x13b42ff41d193c6 0x297c00f41df8be2 0x77c11c81a300ba 0x6d602581b483c3)) (q (w 0x5dc0da82110341 0x93411182730326 0x68c02e800503c2 0x8044b981de80bb) (w 0x57c0d081b304e6 0x12c201843d05ee 0x1412681a302ee 0x6dc00f805d03c2))) (q (q (w 0x686195830c80bb 0x9fc140834d0c39 0x1402e81508367 0x7861d082b080bb) (w 0x14113822302bd 0x6e60dc800482bf 0x542104c0f50009 0x1740518211835e)) (q (w 0x12109c00509b2 0x51c19c415182a2 0x8960dc8243005a 0x1cf411283a705e5) (w 0x84c0a881b701f2 0x136402e80a30096 0x77a109c1b9000a 0x8e400f822594be))))) (q (q (q (q (w 0x6dc0d1821302ba 0x6142698842844f 0x77c0e482010412 0x1411387550346) (w 0x6dc26c805d0146 0x74502418582a2 0x2740958383031e 0x61417881eb03d2)) (q (w 0x68c02584d30392 0x24e4483847f0402 0x88c08781b703be 0x1d540d782130b82) (w 0x1740518151044e 0x7c0dc800509b2 0x5ac4ff8754803b 0x174051800502d2))) (q (q (w 0x7410981b909b2 0x9cc11c8224803b 0x740db815f0346 0x84c0ae81b9000a) (w 0x28c1088151003e 0x1600284d900ba 0xf6370801d807a 0x184a02ec05f01d1)) (q (w 0xf7c06a415189ae 0x1418540d585b6 0x6160e184c682bf 0x9aa0d1c00504d1) (w 0x141f941b7800a 0x70e00281f68373 0x12d20efc0050965 0x1426641e9800a)))) (q (q (q (w 0x826002834083ef 0x522108c00504c9 0x142294149800a 0x88e00288fa8427) (w 0x1382112c0051031 0x142754227800a 0x8fe00284f4846b 0x1fa2126c00514ed)) (q (w 0x141234265800a 0x99e0028390848f 0x1aaa12ac00504a9 0x141ca4269800a) (w 0xa06002839e84d7 0x151a0fac00503e9 0x1416442b1800a 0x1600282c28593))) (q (q (w 0x742055c0ab0c11 0x1cdc0ed80af0752 0x84c2f840af8442 0x27e400f86650dc6) (w 0x1942cc80b100e2 0xac2f841d180d6 0x7fc04780e883b7 0x111c00e42c38162)) (q (w 0x19920edc66503b6 0xb0c09c80dd81ba 0xb96250801c859f 0xb3c161813903b5) (w 0xb0e223866483b7 0x12fc4a9877b02b5 0x24c25186510702 0x441618733003e)))))) (q (q (q (q (q (w 0x12c30482010162 0x87c10a800f0be2 0x76c02f81d10cc6 0x24c1b7815e8127) (w 0x24e0ed80710be2 0x19ea0adc0710405 0x4743d341d184a6 0x94e104866e83b7)) (q (w 0x72161c4a50039 0xf5c2c542cf88ce 0x18440a8861885cf 0xc2e3d5801c82a3) (w 0xcac02080290c11 0xc2c15c808910de 0x18643d5817702a2 0x72014c13d00ca))) (q (q (w 0xa41a8815b0572 0xa609e860d0f56 0x432020c0cf0e8d 0x22612087490e8e) (w 0x21bc2f780430e79 0x119c2fb415180e2 0x20c43a342418bda 0x7440d18193038e)) (q (w 0x68a191c12b094a 0x744191822f0326 0xcd61f4801c8647 0x118412e824f0615) (w 0x1d1c05482050abe 0x97419182050aa6 0x152a185c7470152 0x74404e80a90f7a)))) (q (q (q (w 0x81409589e9094a 0x97403283230842 0x283c01f830a866f 0x10c40f7812b0322) (w 0x152c03283370392 0xabc1028049071a 0x97405480b3013a 0x7be25280bb0dae)) (q (w 0x7bc19181eb0b19 0x974059809d055e 0xc2e01c801c83df 0x1f440581af0975) (w 0x1d412787ab01de 0x8bc4d08778849f 0xc8e000804b035e 0xa4c1a5824f0039))) (q (q (w 0x1164004803f079a 0x5940b1845b0f6e 0x121c118424f82d6 0x17d4342823d0892) (w 0x128454a804b0c1e 0x5742cd8937049e 0xa4c1a5424f889e 0x5ac22d87b7079a)) (q (w 0x17da19bc03f0012 0x166c1278a9d02be 0x11dc21786ae849f 0x63c4a68379021e) (w 0x4e437e864b06ca 0x58c01d80090806 0x80404b410f82d6 0x1a2a04bc8290462))))) (q (q (q (q (w 0x1a340d783af04c6 0x232430842318392 0xcfc2ee81c90462 0xfc19b83cd021e) (w 0x17dc22d84590d1a 0x5ac0ae816502c6 0xeba118c24f126e 0x178a1a0c5230306)) (q (w 0xada1a6c5fd144a 0x97636b825d059e 0x7a215bc3690841 0xfa41a6849304ba) (w 0x1a640e4857083d3 0x7a60f485ff0bca 0x179430c81c9012d 0x72413140978bfe))) (q (q (w 0xcd423383ef0ba2 0x974120801c84bb 0x8e44bb425d87d2 0x3f43aa856d0be2) (w 0x1d43d585fd01de 0x7a404b825d0056 0x10a423b822f0256 0x43c19f8341056e)) (q (w 0x116c22c8337079a 0x93c201893702ba 0x5ac0b1803f0462 0x138c23480a2812f) (w 0x5ac04b8164821f 0x1d940b24097803e 0x25c0b587b70642 0x17c204bc16b08b2)))) (q (q (q (w 0x16fc2e841638b7e 0x7a63c7801c82d7 0x7da118c0050a4d 0x2a5400e41f7889e) (w 0xe841f4815e849f 0x2ae212ec5c9060e 0xe1c2584263851a 0x97612e85d50ad6)) (q (w 0x122167c22705e1 0xb3a19bc0fd01ee 0x97618383e704ba 0x9721a6c3e70039) (w 0xfec2f1435181e2 0x11942ee4369860e 0x176c1f3824f06db 0xe463c9801c849f))) (q (q (w 0x29321cac0cb0f49 0x68c30b439f82c2 0x9ae024826a8347 0x176c38980ff0771) (w 0xc1c53382e50b96 0x17942d48293051a 0xb5412e85c906a2 0xbdc38988b681ff)) (q (w 0x261c1e643b58642 0xed438d837501aa 0xc8445588b90806 0xa3414983e105aa) (w 0xd4412e85d90b9e 0x173c4a983688643 0x266440143b58bb2 0x176c1da874505a2)))))))) (q (q (q (q (q (q (w 0xb460bb83210bba 0xaf428385190291 0x6e417083d103be 0x178c1f4859f0386) (w 0x17342eb841105ee 0x177c1a885d5070e 0xc4c0dc41498806 0x177c0a482d103bf)) (q (w 0x5dc1a885d5070e 0xfa44a982f0857b 0x742ec85cf0946 0xda2168c3e7060e) (w 0xb441a882630212 0x5aa084c5e50b52 0x6e418982d101fe 0xd442ea838701ff))) (q (q (w 0x17940a4826c82d7 0x21c2ed426382d6 0x42425685dd0292 0x1444524851904c6) (w 0xaf42e88315050e 0x175c0dc85a902d6 0xc1c1c381c307a2 0xb7c2f283510baa)) (q (w 0x1792043c5cd05a2 0x3fc0438a950292 0x20f41a885d5070e 0x17440768230810f) (w 0x17542ec83870c86 0x3fe12e8351010e 0x17440748379133d 0x6e40028313133a)))) (q (q (q (w 0x17541c380ed0a4e 0x265c1a8808702ee 0xee2043c25d01fe 0xd4412e808701d6) (w 0x21e1688293051a 0x70207fc4610bbd 0x1c4434541098806 0x526346857d0c22)) (q (w 0x6a2029c05304a9 0x4a20b5c313005a 0x69454488d903ba 0x117400e41a98356) (w 0x1e42ac88f48463 0x55c43a861880f3 0x98e0d7802c84bb 0x17ca136c60b0ce9))) (q (q (w 0x8fc05142878056 0xb4637e8670857b 0x290216fc4650039 0x169c3a586eb0326) (w 0x17cc09381250242 0x128416885d885c3 0x135c33942d1894a 0x169c1708675050e)) (q (w 0xc5609381250242 0x7c205840905a1 0x299c05142d1862a 0x1d2c2f985a705a2) (w 0xa1c09281270242 0x1762143c2e10cea 0x74143804b027a 0x484143804b0e32))))) (q (q (q (q (w 0x43a090c127024a 0x19cc090845d04da 0xb5c4554121850e 0xffa062c121018a) (w 0x89c00f41258606 0x9740ab85e6824f 0x1004506848e82af 0x9762b3858b0a12)) (q (w 0x492136c2810a71 0x4841418343005e 0x48414182d2850f 0x1c407b873885a3) (w 0xf2168c08d05a2 0xe405f8a150666 0x100c3c7808d05ea 0xf405c82ce807b))) (q (q (w 0xcac19280f70f1e 0xa0c017834f06a6 0x7c17a803905a2 0x3dc05f403d8242) (w 0x39c14340bf811a 0x492143c37706f6 0x1b40108a210282 0xa1c17880bf04c2)) (q (w 0x8601e833f013a 0xd2a01ec3c107fd 0x2ec046803d069e 0xe4093403d8042) (w 0x41a036c78f05ea 0xcac03640bf8176 0xe7c09c800a80db 0x1fc4416400b831e)))) (q (q (q (w 0x7540e241258506 0x4e40b0818f024f 0x1b441681250ed2 0xcb419580e7017e) (w 0x12c05b80bb007a 0x8604682830042 0x2e038800b0e79 0xa3c14986610b39)) (q (w 0x1c4416800b0696 0x2dc010808d0506 0x10fc30c400b8176 0x2aa01ec56f0c12) (w 0xe400580a303ea 0x3b405d831305ea 0x1b6053804b0042 0xd2a092c9d706d5))) (q (q (w 0x84046806d0f2a 0xe2c171406d8176 0x2342a885990a2a 0x50605f80b70042) (w 0xda0eac06d0181 0xc3400b808501da 0xc740098061061e 0x45c28a81bd0282)) (q (w 0x1b40ea85990232 0x8404682830016 0x2e05b80a70096 0xdaa00bc20103f1) (w 0xe2c19f809d0536 0x4a01bc551017e 0x28c01b889f04d2 0x5c17a80390bde)))))) (q (q (q (q (q (w 0x2ec176828313ca 0x77c04680b71122 0x4e05f85510716 0x23642ad84a70591) (w 0xd3c1a988530716 0xe418987910372 0x304090828305ea 0xde46c8124802f)) (q (w 0x214a036c2db0621 0x1b43b181b911b2 0xd3c1a9859d0626 0x5c051834b051e) (w 0x29c01082f50072 0x19c00580bf016e 0x4e04680bb0026 0x1e441a78353006d))) (q (q (w 0xa0c04e830d0faa 0x1c5c00580bf067e 0x2dc00980a705ea 0x48404680bb0042) (w 0x4c16d85988017 0x2c01080b7011a 0x1c5c2cc806d0536 0x23417a80b70026)) (q (w 0x88c2b2400b8042 0xc4400c813e8027 0xcfc04e85030016 0x5e00582f10806) (w 0xbc400b80710a41 0x2c1e2833f013a 0xdec17d8a14802f 0x2c00b80218172)))) (q (q (q (w 0xbc200bc403078a 0x27414d837b06e6 0x19c12e4037867e 0x5c01b83110032) (w 0xf14005808d067e 0x841784017803e 0x100c00b84a3152a 0x2e1e2800b003e)) (q (w 0x4841bc839d15b1 0x660908298802f 0xba010c1210df1 0x484436402f8242) (w 0x1b609086c6806f 0x2432042c1210895 0x484007408d8242 0x28e0908952801f))) (q (q (w 0xf7a05cc1210d45 0x48432140bf8242 0x4660908980822f 0x1e42092c1210405) (w 0x484427413f8242 0x6f609088f88283 0x22920eac1210b1d 0x48419441df8242)) (q (w 0x80e090821683f3 0x19520fdc12103f5 0x4840b942178242 0x73609081cc82e7) (w 0x298a094c1210251 0x48406a425d8242 0x56e090815a81ab 0xe42090c1210351))))) (q (q (q (q (w 0x175409e802b035e 0xe420d4c5f10096 0x12c2ea813d0056 0x175409e815e84c3) (w 0xebc39e42698096 0x9a4232836f0cca 0x98402586670456 0xec36887fc8457)) (q (w 0xa1e0b281c7045e 0x62c0958829003d 0x80407a822b050e 0x12c2ea813d0056) (w 0x62e0d485f104c2 0x52e11c814b003d 0xe9c3bc843105e5 0x12c2ea814b0f8e))) (q (q (w 0x6a4130818b04e6 0xebc0a1414b8be2 0x7b2115c04b074e 0x1b44095822b0f8e) (w 0x40e3822f0076 0x4f4015814b02ca 0x17c4130804b0baa 0xdbc134403b8352)) (q (w 0x9cc01d81690e7a 0x17c40d482610316 0x175409e801c8077 0xec334845d0096) (w 0x52e2f8802b0cce 0x14020b4c1db0975 0x9f444a418b86ea 0x27420d4c63b04f6)))) (w 0x9f413c84e7021e 0x2398bd2 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,53332220174353),(5,14161666199),(7,98967590600851),(9,684615317443764272),(10,136903090692231),(11,8006855315719552426126),(12,116561924391106),(13,1035890043547820079),(14,7919747134),(15,114),(16,8892366588004559020166),(18,936862533691736203),(19,35667481079689765741641784),(20,69823399047487725704314935),(21,516155),(22,1121528813870252208),(23,1013426478418354370),(25,136905372786883),(26,127005874454574),(27,1013429227600052418),(28,639039),(29,132506185113696),(30,1008911880116895808),(32,96217804750987),(36,1116998272919207993),(37,1581239),(38,40047192331988312521137636160897663115),(40,5050914270840438401461761145094198),(41,453131393155324245531144085521),(43,991351),(45,968374534997680271),(46,96217603424401),(54,9150666051479267770566),(55,113811735830663),(57,614090803558139176332473483398),(58,14429921343),(59,1035946125621125267),(60,9187564043226314358990),(61,5050916748232006472816148891484312),(62,75264524637588223646154927),(63,16107036751),(64,72543260780689007853240461),(66,1085491219483205826),(67,119309226369078),(68,7932888173449453944978),(69,1116976274834145337),(70,1121528813870358736),(73,9187487455640946892896),(75,1941675),(76,4462655056206179551408873255616652),(77,9150670555626436157592),(81,1121515618656944322),(85,1080987068756918319),(86,1085481871218172070),(87,136903627563161),(92,121510599205058),(94,1080969475833340048),(95,121509458231453),(96,13960339595),(98,72845713686610036628406411),(100,83570467921944),(106,7748564866045060554891),(109,72845455409661261185933454),(110,126458870489184),(111,131957033328807),(112,8855378513267701153960),(113,105565331505198),(127,1080963973576777782),(129,85769491177500),(131,1753174),(132,1044962121505972430),(134,873790146729820294),(135,11677851755),(136,13893132430),(137,124804368777350),(138,15089887040847405711394),(139,118211392954503),(140,977396581753471115),(141,118761685377159),(143,37783101327070711194812465),(144,9187564043225642967215),(145,1121528813870055597),(146,1040449725315334286),(147,72542633550858105283510416),(148,9187564043223227007144),(153,75264524642109966758838415),(158,974903),(159,1085484072456282306),(160,8892375602350840627376),(161,1035927981128999046),(162,35738154885145),(163,16711819465),(164,9150449837458018091100),(165,15033966688),(166,75264524642109967967109296),(167,101167352160403),(168,69823399115038421580660870),(170,1116998272918437945),(171,12886179901),(172,571993285735001815661434486886),(173,1040449725315539094),(175,7919747131),(177,1008868444844187706),(178,11544125578),(179,1035941174194331672),(180,9150670554526387667116),(181,75264155675692297979297873),(182,1121528813870096557),(184,1121528813870252205),(185,1085466478256726191),(186,4464503913093844484121),(189,113812339810368),(190,4058576456033222402062),(194,616559428347311871236395024422),(196,9187523502031762817175),(197,1035947225468428422),(204,1080899647985541163),(208,1085491219147604110),(209,9150449817663251611696),(211,1080990367291924544),(212,66528373268547),(216,1085463728604979342),(217,132506252238926),(218,1121528813870129326),(219,35738154893360),(220,6510280784),(222,98967590625448),(223,1121528813467541680),(224,8560329705974331482318),(225,6510313560),(227,96768768565387),(230,9187564043225978699970),(231,12215279762),(232,12885418039),(233,132502896615563),(234,1121520016837697739),(235,8855365002463449587776),(236,4464643552723061112888),(237,132503567728809),(239,123709890822338),(240,75264118786712700272099528),(243,1040455772629557383),(244,131953073242174),(245,517946396499173398),(247,571996610391542078202509271095),(250,963856092365594704),(251,130300517449788),(252,954878033860771985),(253,616566985831266856493194477762),(257,69823804979456633566838958),(260,6510313552),(262,563016478237376565),(264,35738289143864),(265,63229301415995),(267,9187523507529656582328),(268,1117015867252219962),(269,16107036730),(273,35737819283481),(274,35738087718941),(275,63229301284926),(276,75264192533143952200892568),(277,75264524470945690712072326),(279,96768768655499),(280,64878770217022),(281,702645112874147868),(282,63229100089403),(283,32438948806682),(284,11677818947),(287,517972786858672175),(288,13825335354),(289,1121528813870227632),(290,72543814313632103021019278),(291,9150666050926625734753),(292,9150666051479267893455),(293,12886450332),(294,35738154827823),(295,126456051949622),(296,8523413693231168676015),(297,123153624563792),(298,55313890766023093968560142),(299,118209782366271),(300,53332220043281),(301,126451555524666),(302,8302025743848804311234),(305,9187564043225106227375),(306,544992736429408312),(307,69822218379288215059660859),(309,74960485185570012727304221),(310,648583221688524816),(311,15435948090),(312,1080969473349263407),(320,64878367195183),(325,8486204897577516146735),(328,114907086069847),(330,74962293182692814099144904),(331,571996609764109536384212213782),(335,127005875363903),(337,132506722214096),(339,1117016417008033850),(342,9150287705673080512570),(343,1040455773166362759),(344,64878367170607),(345,127005405601927),(346,8892393607397661745211),(347,72846340961487379489980587),(348,113262583472192),(349,1044962121035858055),(350,783689564262424638),(351,117659958960234),(352,7084234337974791831616),(353,63229301080119),(354,74962256293718159898493070),(355,8855446081008154804368),(357,136904768725208),(358,463919145969770518),(364,1035941176878686272),(366,113263389532298),(367,64878367531070),(370,63229301415998),(371,968354193495605302),(372,517962341498273814),(373,16107815023),(375,101167352111273),(376,14362787926),(377,8486322025807343861928),(379,9187564043226314096814),(380,495439944778072134),(382,495439944778039310),(383,495439394686681102),(387,119309226336310),(389,7919747150),(395,105560700477504),(399,126456051982442),(401,8892366577556916633739),(403,72846267097939447437975686),(407,132505043869835),(409,9187577558973267247304),(410,136351656558654),(411,136354542829625),(413,544971293200973879),(414,7382859843),(416,9187564043226314039467),(422,100063477874742),(426,132505044328590),(427,4464643543925894299718),(428,463919145969901590),(433,72846045561347634380341390),(434,127008761110697),(435,8486326530506415587462),(438,100063008055350),(439,123159127646304),(440,531473140380385302),(447,75264524642109967228846253),(450,8523229028602338467990),(454,684627416971264024),(455,4612231017210057261081),(458,698121168188039223),(460,563016480385073181),(463,932341891634405515),(465,8855301932278463578160),(467,136905372336297),(469,1040432681274695833),(470,9187559539076260069576),(472,35738289143856),(477,66528037625918),(479,819734304602464310),(483,355820107844632593),(484,8486470661088258408595),(491,968374534997622918),(493,67706930236359245284180118),(497,15503646855),(500,16644489335),(501,8486326528305781686415),(503,136353267253359),(504,13825441903),(506,62128917250065),(507,963870386017198219),(508,563014831989858366),(509,563016481593212990),(513,227),(524,1121523862846480534),(525,72540862334601025858879502),(530,4169446089253156413457),(534,616566985867709923647262564411),(535,1121515066753458342),(537,65289927052778483911098447),(542,136905372475561),(543,68725986951197),(544,1080992019110232232),(545,1117020816129196200),(546,9150666051479267508390),(547,974951),(554,13087727702),(555,68725987016733),(599,64878769872943),(603,4464643554371925901368),(606,16443400372),(613,824243403734728790),(619,563014832191529022),(622,66526963761232),(627,1425454),(628,66526963794000),(638,136904768684244),(639,64877025058838),(644,1035908187906162790),(645,15052993570294320398402),(650,1080944184179867760),(651,1121523315976560841),(653,968375087236817043),(654,1116972981198831736),(657,1121528813870399654),(664,16108011631),(666,972895731307700371),(676,9187564042676491460815),(684,75264524642109967430238414),(691,80273610948714),(696,544971292731129894),(706,896281202939060246),(710,80273610948666),(713,927821796849270862),(715,7158165463547801387146),(717,15436726383),(728,1085494518152093871),(729,62266099870727869073277062),(730,16644751479),(731,118761685704851),(732,1121528813870399686),(734,116010759012502),(735,62128917250127),(759,932341339932147846),(784,563003285037096977),(805,1040455772025577647),(809,9187564043226247192749),(814,114907086069848),(815,1121528813870317779),(829,12885426239),(832,136904701403248),(848,131956832059503),(850,113813011112078),(854,35667370426252419142180911),(855,74962256293718160435437736),(856,9150621011629736509529),(860,9150125554641991589935),(877,131956831281259),(879,1117006520397512823),(881,1035951073422860384),(882,11677474879),(883,118209782169742),(885,68723839295536),(886,132506722082992),(888,118211527385238),(890,7158160955548516860042),(891,98967590600762),(894,1044962122311065775),(896,963850593868234838),(897,819733752497750062),(912,9187564043225576104141),(917,100067437764751),(920,1035951623716331725),(922,9150593984536427307062),(926,113811266068650),(927,932345739924947091),(928,126456723005504),(929,1040449725315334291),(931,96217603424395),(932,14430003350),(934,616566683083154481839636349067),(935,113811198787734),(936,136352327721024),(937,117660630048832),(939,1116977929001156728),(946,114363102224523),(948,1040432130981970062),(956,132506721845420),(961,126454307086364),(963,15436791927),(967,16107552879),(970,1080987070167130256),(971,15436054639),(972,563012082338488349),(980,7084382987553988771984),(983,1040445325188653191),(992,126457662529594),(993,106663836344454),(994,6161744005855072501830),(996,66524816007216),(997,1116998267818156087),(999,116010826260627),(1001,75264524556531677361733805),(1002,8486466158039661658246),(1003,1117010365533331514),(1006,563016481593065532),(1011,12416573609),(1019,1008923974476578905),(1024,1116976274834137143),(1028,8486452634044761030790),(1029,1085473625417785500),(1032,69521167655635563243274390),(1033,126457662529583),(1034,8117513261617339646090),(1035,118209782177926),(1040,10402971706),(1043,96216797241383),(1046,7158124910807975280774),(1047,918845936159113366),(1050,96218677321870),(1056,100617059221639),(1059,96218408771726),(1062,436884901942657053),(1064,1008923428546789520),(1065,1117015867252736089),(1071,113810661916807),(1072,1121520016703504534),(1073,544971293200973880),(1079,1040449725315760270),(1085,968374536406941831),(1088,100615649910926),(1089,114363102478511),(1090,1085485721589465289),(1091,563012083009732682),(1100,1040449725517127830),(1101,1116998273120706712),(1105,1085494518957400233),(1112,1040449723772100783),(1113,13892763787),(1114,864776896872423488),(1116,114363102478471),(1129,1121523315976364201),(1131,1040455772629491847),(1132,1121530463808970968),(1134,41210611666414574447604504961240686730),(1136,75264635363083714307678375),(1143,1040450275608510671),(1144,1121528814205984976),(1146,136905372664009),(1147,544971293200973849),(1151,15435948079),(1161,990911229328965786),(1163,132506722107595),(1174,1121523315238314134),(1181,75264192600716640590872729),(1187,118209782341767),(1190,100616455241874),(1191,96768768688143),(1194,8117531279314249793682),(1199,563012080190840849),(1205,9187564043226314367183),(1206,66498853124626031253307535),(1210,69520872489715433678684294),(1211,4612231017210728382493),(1212,563013732343996476),(1213,1116971880478679087),(1214,15436529783),(1215,4612231017210392862780),(1218,113261912383542),(1222,1116992773347090489),(1223,6161743979463571816470),(1224,15503769766),(1231,114363102445743),(1234,562985691509022737),(1236,10268860558),(1237,932356186829086859),(1239,131953610055734),(1240,8486322025257252274310),(1241,13960339651),(1242,96218408665226),(1250,1013423729169260689),(1251,963853889651286074),(1254,118761685573767),(1262,13893132463),(1263,8265082710607321956496),(1268,10067493003),(1270,932341341341573255),(1274,8486470663288824971398),(1276,1040432681274695830),(1284,4612231017210728374301),(1287,1040455773166624934),(1293,8486326528305781686406),(1294,128106460790951),(1301,119304595710031),(1304,74960559017599351705911430),(1306,13825335343),(1308,4612231017210392829981),(1314,132502896590993),(1324,68723839295544),(1328,563016478237351991),(1331,563012080190840879),(1334,101713214709819),(1340,131955220668463),(1342,7600923328665922953231),(1343,8265136755452319170704),(1348,1121528813870317752),(1354,126456051982451),(1356,136347495292971),(1359,9150512885652569923662),(1360,1116976276981882938),(1363,1116978477548707933),(1368,8322408495),(1373,16644882551),(1379,8117513263266808783002),(1384,1117024656970113136),(1385,1080990362393010288),(1386,126457662595150),(1387,1040450275608486038),(1393,9187559539074112348340)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2400952 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xcac31b83570c45 0x1cf40c780db0456 0x6bc13d827700e2 0x2b5a130c13d03ca) (w 0x542134c8ef0016 0x187c0a8c15b0166 0x9860d787af04c2 0x11340ae894f05fd)) (q (w 0x98430d846702bb 0x9e413b8239035e 0x9dc0ae426184fa 0x576233827d04f2) (w 0x113c3e488f10c6d 0xbe419e82738626 0x984300827904ee 0x9ee0ae819308ce))) (q (q (w 0xbe419e817904e5 0x9e413b844d05fe 0x38c233860104fa 0x186c130827b03ca) (w 0x1c84051826881c7 0x12ac31b861f02f3 0x1f0a139c275093e 0x2743a788470276)) (q (w 0x38c11c807104ea 0x9ce071827309fe 0x64c05482230a9d 0x187c08b815102b6) (w 0x984300823904e6 0x16ba071c62d01c6 0x6bc0ae415b8d5a 0x74416f415d8c5a)))) (q (q (q (w 0x38c31484a902ba 0x1194254830b0c5a 0x56c07186290c5a 0x18a4254862d08ca) (w 0x38e13e827701c6 0x17a20adc2390c59 0x8c4316415d8056 0x4f40ae80e30c62)) (q (w 0x576443863081c7 0x6a2111c1ab031d 0x6a600f86370932 0x18b4201852302b9) (w 0x56c09c827d04f2 0x6a431d80e30b9a 0x17a411a862c81c7 0x38e00f80e30c52))) (q (q (w 0x17c2098c1310445 0x14cc337866912be 0x2d43a1415b8c12 0xc07685b282bb) (w 0xe05880cd0012 0x1044134839b02b1 0x6a601585f882b3 0x3bc29486210ad9)) (q (w 0x17fc07e85f101f2 0xb32111c0390056 0x2741b842318fae 0x17409b8820846b) (w 0xac2e4805f0362 0x88c33d86e503a2 0x17412c852880bb 0x137c2f88371013a))))) (q (q (q (q (w 0xe401585f5053a 0x17fc0ab897e80bb 0x3a442088208473 0x1b9401581d10b92) (w 0x137c11a82230cf6 0xac01c85f5053a 0x138c26f87c4846b 0x98601c8259853a)) (q (w 0x77c198882f0799 0x8540b981bf015a 0x9840fe81ff0b7a 0x17ac0e885c904b6) (w 0x19ec372802b0bea 0xcc414a40ad8446 0xf320b9c2dd051a 0xf3c11c41bf8b7a))) (q (q (w 0x5a20ffc2230056 0x6fc3e781871136 0xe417a8173079a 0x1942c681d10b92) (w 0x19ec372806b0056 0x2b42fe81ff0446 0x3dc11a80e501ce 0x176015805d01e2)) (q (w 0xac2fe808b03b1 0x22e111867b09be 0x88c33d8157036d 0x88c33d81a9033e) (w 0x8bc24888e0815b 0x53c05e89790b2e 0x97c2ff8ae308a2 0x22c2fb80ad0402)))) (q (q (q (w 0x3c407d80f70a52 0x17d42f5867b0dca 0xac2e4805d0352 0x6a40b1822303a2) (w 0x2b6015803900ba 0x7f417380d90111 0x1d442088110396 0xe417a80bb04ae)) (q (w 0x1b940e8802b0b92 0x86205ec2230cf6 0x2052072c02b054e 0x10a427e82cb0526) (w 0x96c13085bd082a 0xa7417a84e309be 0x1d1c1c380390bea 0x2b407288411042))) (q (q (w 0x19ec37280bd020e 0x88c01581d10b92 0xe412c810681cf 0x1bdc0e9874c8073) (w 0x96c07d8039085e 0x29c2c689c70be2 0x1b9407380b1016e 0x3941c385f50cf6)) (q (w 0x172405e8107015a 0x7c11181d10056 0x74401585c9053e 0xe6111867b0dca) (w 0x1b940e8829f0b91 0x2b601582230cf6 0xe405ec21f05dd 0x19ec37281d10b92)))))) (q (q (q (q (q (w 0x41a072c02b0446 0x27405380bb0462 0x172401c812f03fa 0x88c33d86e503a2) (w 0x39e01585f50056 0x17d402e808b0351 0x7442e4821d0fae 0x41c01580390446)) (q (w 0x39400f80e700ea 0xe600e802b815a 0x214427e405d8b36 0xdc1634075805a) (w 0xc44184837d00b2 0x1660bb8366806f 0x1284045c5310071 0x396569801e815b))) (q (q (w 0x19a400184570afd 0x2264430838700a2 0xd242db84030d26 0x2b442ef86590176) (w 0x104400f84a50946 0x1fc324405181ca 0x760158051003a 0x7a203fc02b03d1)) (q (w 0x26d2072c02b00a2 0x1d3c038809d131e 0x39406b80510012 0xac00f85f90392) (w 0x35c39f80e480a3 0x7600e80510bbe 0xcea028c04f04a9 0xac0bf40e58056)))) (q (q (q (w 0x4be015818081cf 0x7b20a7c02b0761 0xac10841638056 0x5ce01583f882d3) (w 0xfea0bfc02b10c5 0x38c28541818056 0x67e015820c81c7 0x89a0d4c02b09ad)) (q (w 0xac0ba41b78056 0x6fe015823e82eb 0x9a0e5c02b0775 0xac14b40278056) (w 0x74e015841a83a3 0xe8a0ecc02b0501 0xac47b41e98056 0x7f6015833483db))) (q (q (w 0xaf20ffc02b05c9 0xac0d1420d8056 0x846015826c8347 0x1452015c02b0585) (w 0x117c0ff421d803a 0x87e25282b083ff 0xa2111c04b1461 0x12c03e402983ca)) (q (w 0x89e569803880fb 0x17f2118c1b70cb1 0x128c24c810712d6 0x179c0878172846b) (w 0x11e418641738096 0x4e403486fd045e 0x17dc11a81728473 0x7c20182390bfe))))) (q (q (q (q (w 0x43c01c417385b6 0x184211ac2db0472 0x8d4346804b134a 0xb6c201823909ce) (w 0x139c197821102e6 0x5ce16d84030472 0x9a4062834f0231 0x41a062c00d0552)) (q (w 0x7c06281730946 0xd8403387d4818b 0xe208cc2db0002 0x1a4273817391fe) (w 0x64c0e386e68423 0x1e0c27380dd109a 0xe4137874111fe 0xc3409f834301aa))) (q (q (w 0x2214025800d0342 0xb6c0628119020e 0x920d0c0c50422 0x6409f8809008e) (w 0x406a800b0686 0x9616d8885001a 0xc4c195843f0cc9 0x1a14012857b0182)) (q (w 0x46408381a10942 0x6a2012c0c5003e 0x7fc307886f0ea6 0x41a023c6190c22) (w 0x11c25784a30dce 0x71411740478096 0x4e416288d302c2 0x49a062c04b0ed2)))) (q (q (q (w 0x8540c441198096 0x3144ba41278832 0x31620182db0002 0x139c138804703d1) (w 0x9400f82db018a 0x11e06c80670096 0x2ac25788b50411 0x41c189832d0946)) (q (w 0xb6c437830d0462 0x139c023804b003e 0x11e03380250f1e 0x2ae16d80010fa9) (w 0x19c02380c58dce 0x64c0a7404781b2 0x31401a8139045e 0x364033804702ee))) (q (q (w 0x56a023c04b02ae 0x9740fc83ad048e 0x4e4055818b0686 0x35405f800b0b7a) (w 0x1a44d586a5061a 0x12c16d800d0002 0xda062c047004a 0x3406a828d0542)) (q (w 0x2c404403785b6 0x2aa01bc001006e 0x1fa01bc03700ce 0x31400f81070946) (w 0x19c437414f804a 0x11c0628037029e 0xe2012c02505b6 0x4740a140379576))))))) (q (q (q (q (q (q (w 0x401f89b0808f 0x9403482db10de 0x68c3ee8252807f 0xd7416581e30402) (w 0x92c1e780b906b6 0x6f406a83cd02ae 0x6ac23c83230686 0xc3418986a5027e)) (q (w 0x58400f8009039e 0x94006803f1362 0x1a400082db10de 0x7c54a808b0326) (w 0x1a416d802510de 0xbc1a183cc818b 0xc34352800d03be 0x22a08ec2db00d2))) (q (q (w 0x28743bc814f952a 0x58408e80c5045e 0x401f801f1362 0x1a416d886f1356) (w 0xefc2e5403f804a 0x9144aa40c58bbe 0x2618680090f2a 0x36401f82db00d2)) (q (w 0x40408281f4823b 0xc34189814b023a 0x3f401f806905b6 0x56e50e8778820b) (w 0x4140d7822f073e 0x41616d89ab004a 0x1d3a0adc15b045d 0x13406a81898016)))) (q (q (q (w 0x26ac0ad8479056e 0x1f541868403004a 0xcbc00086a5007e 0x3403482db01b2) (w 0x1340d2839e809b 0x5840b78044809b 0x11441a808081ab 0x244a022c06901aa)) (q (w 0x10e407040818172 0x1140c18421058a 0x43ea830d01aa 0x36416d8403007e) (w 0xfe026810500d2 0x80426380f31319 0x3b40ab803d02d2 0xc4c4e281f90102))) (q (q (w 0x9450e8105061a 0x36401f822f1356 0xfe006806905b6 0x4740ef81890799) (w 0x1a9406c804d007e 0xfe16d800d00d2 0xf641e6800b1165 0xbc186404585b6)) (q (w 0xbe00682db008a 0xbc1b082db0011 0x7c54a807e8013 0xb6c00482f110de) (w 0x522004c03f004a 0xbc40558a89041a 0x22cc08580a90186 0x7c017803f004a))))) (q (q (q (q (w 0xf3c186813f0102 0xb6c00486a5017e 0x2984345402f801a 0x1a342ee86110bee) (w 0x2ac32f81bf008b 0xbc1e6834305e2 0xc3409f801f0102 0x139c01282db0012)) (q (w 0xbc2004c00d007e 0x128c36f8a9502b2 0x914104803a805f 0x3f400583cd079e) (w 0x2418683131166 0xbc01c400985b6 0x1e3c01282db0622 0x3401f8009065e))) (q (q (w 0x19c00f82db0d4a 0x960ed880a8013 0xe2004c0d90011 0x104c17e402f88de) (w 0x8040b4404d81ce 0x10c4090807480cf 0x1d60c980e680d3 0xe203fca350071)) (q (w 0x40c2bf40ab8f0e 0x119c0d986328173 0x78431c40bf88ba 0xa24253849b0e02) (w 0x26d206ac5090506 0x1422023c165008e 0x11ac01c40d9888e 0x100c2c281d081c3)))) (q (q (q (w 0xe2081c4a5013e 0xaa425281eb0482 0x40c178820b03a2 0x52a082c4030096) (w 0xfc407e8493096e 0x283c3a1810c823b 0x1d24015811d007e 0x100c1578105013a)) (q (w 0x40c178820b094a 0x126401c403f8096 0x90c05188d88207 0x10c40918778820b) (w 0x90c0518a88823b 0x77408241238066 0x27e2091c1230066 0x209c11b4149870a))) (q (q (w 0x8f40bf414b8ae2 0x596081866c82b7 0x199a0b7c02b003d 0x29e401c418383b2) (w 0x49400b82688313 0x49654a8038802f 0xe20c5c9b509cd 0x34c1e641a185d6)) (q (w 0x7e418640d38692 0x6a652284e68347 0x15bc30b8a390c31 0x18c27341ab8bce) (w 0x38e08a80e280c7 0xe208ac7510071 0xe020dec04b057e 0x26d2059c3490166)))))) (q (q (q (q (q (w 0x46e00089cd0236 0x94034814306c5 0x3e43cc8687035e 0x3bc03286470afa) (w 0x46c05985670012 0x1fdc1cb868b0d1a 0x157402583ed070e 0x1429c406581ea)) (q (w 0x24323806501f2 0x10c4084826280d3 0x16fc1ac86870cfa 0x42632b864700ca) (w 0x6e414d8313133d 0x4cc0c6414385d2 0x4220c6c1af0682 0x195c04f80650286))) (q (q (w 0x12c2ee80f50aba 0xfd429c409f803e 0x4260d781ad0d0e 0x4062be81010a71) (w 0x1a1c0dc8457063a 0xdf20a1c0650d1a 0x46c1a18047060a 0x11f423f84bf027e)) (q (w 0x25ac03e82f3012e 0x10f40d784030096 0x1422b8100808f 0x1a340a180470c8e) (w 0x27c03480650c5e 0x1a1c32e8480808f 0x1a2c084867d0396 0x992034c065008e)))) (q (q (q (w 0x82c33e80690852 0x177407a855d0d16 0xfc03280470096 0x11c3458065003e) (w 0x12c2ee80f50aba 0xe6c2018202807f 0x11e01f804b04d2 0xdf4100829b0309)) (q (w 0x2e04e800b02c6 0xe0c1a482ab0acd 0x2e00580090702 0xf3c45c80d30acd) (w 0x115c0e183130afa 0xe1c05182d50372 0x23fc18f862f0016 0x139c023867d025a))) (q (q (w 0x2402585dd007e 0x23fa005c1bd0d1a 0x139c005878f036a 0xfc273807f007e) (w 0x2e02585dd027a 0x12da01fc0ef0af9 0xf5434640478926 0x1a2c1cb81c3007e)) (q (w 0x2e07a855d0016 0x2a2201fc1a509cd 0x8f40a2406594da 0x1f624e803880d3) (w 0x1a2a03fc3650d5d 0x1a3204bc68308ca 0xe204fc69308ba 0x8841d54101834e))))) (q (q (q (q (w 0x15ac3cc85de8213 0x664073411b8ba2 0x99c27340e7825e 0x4be1078a58825b) (w 0x124c11e81f70569 0xe1c13482188287 0x58e1348106828b 0x15aa0c2c3870712)) (q (w 0x1cd40134199844a 0x55c4bb40278baa 0x193a0d2c5ff0ada 0x1f242f241a7934a) (w 0x69c29741ad8dd6 0x1fe03f84e6834f 0x1742072c15701c9 0x192c27340ff81fe))) (q (q (w 0x6f61bd85bc836b 0x7163b480431369 0x4320e3c1b7020d 0x79c0048a0f02ba) (w 0x6de4d781b682bb 0x91a0e5c36d0bb5 0x1bc27341cf928e 0x746235857280df)) (q (w 0xb454481210f51 0x10c40e0837f0ab2 0x76e11e824c8383 0xe020eec2150a35) (w 0x90c08280a3097a 0x77e0de8426820b 0x17920f0c3a511e9 0xe2032c08700ca)))) (q (q (q (w 0x4440ac41e392fa 0x41c251834c82b3 0x36a0f3c08704d2 0x26bc08781af0522) (w 0x19a20f4c04b0bba 0x1b20fac64108c2 0x1b6142828904fe 0x12c201818d05ed)) (q (w 0x5e60198178831b 0x78a005c00b0ccd 0x87c27341e38a62 0x21c251816283ef) (w 0x12c4be801f02c7 0x7fe0d782b283f3 0x8061c382690d61 0x1452101c88309cd))) (q (q (w 0x74004820b91ae 0x100c3c786db08ba 0x68400584a50072 0x15ea106c01f094a) (w 0x1c41b141d183a2 0x1cf210ac4e70423 0x1c406d4219835e 0x36e0fb804b035e)) (q (w 0x26c01283550885 0x17fa012c1af00e2 0x27b442f409b855a 0x84410c80250456) (w 0x3bc0b7810f035e 0x96005820d01ea 0x14a42f68aa10009 0x4f4012805c800b)))))))) (q (q (q (q (q (q (q (w 0x4f61008852804b 0x6e418980db003d 0x1044005813d0136 0x3bc07a820d004a) (w 0x36e012820d031a 0xfc454f839907dd 0x4f40b5843e827b 0x6bc06d83f10ae6)) (q (w 0x3bc0b78467021e 0x2c01280f501f2 0x96106803b041a 0x7ec1ff843b0545) (w 0x1ca01dc32b0a92 0x4dc27340738226 0x43e09d84e681b7 0x139a035c06b09cd))) (q (q (w 0x6bc2734113831e 0x4ee0bb81ba826f 0x139a09ec19109cd 0x17c27341398272) (w 0x5ae0c384e680bf 0x139a038c07109cd 0x5dc3c7416182c2 0x6360bb893a830f)) (q (w 0x139a0c7c1771435 0x20b42734117822e 0x6be0bb83ea8323 0x139a0ddc9dd09cd) (w 0x271427341f78fce 0x8063a784e683f7 0x139a106c6f509cd 0xc9c2734211933e)))) (q (q (q (w 0x8863b484e6843f 0x139a117c5b109cd 0x22c427342318dfa 0x8de0bb8808846b) (w 0x139a11cc17705ed 0x5dc1e4423f87b6 0x5ee0bd84e68487 0x139a122c25109cd)) (q (w 0x26c427341b18362 0x22604484e68497 0x139a090c12109cd 0x7bc273424d91ae) (w 0x9461a084e683df 0x139a014c02909cd 0x17bc27340938126 0x10602084e684a7))) (q (q (w 0x139a12bc84709cd 0x4c4273415182a2 0xe0bb80028263 0x139a08cc11909cd) (w 0x52427341098212 0x5de0e784e68293 0x139a05ec0bd09cd 0x71427341cf8432)) (q (w 0x82e10584e6838b 0x139a10cc94709cd 0x52c27341ff83fe 0x940fc80388297) (w 0x8ac0f485e283f3 0x73c09b81ff05e2 0x11a41348703042a 0x7e418389af0396))))) (q (q (q (q (w 0x3d407785d505ea 0x2e005804b004a 0x3bc2b5843f0bc9 0x149c00585d10632) (w 0x12c01285d501f2 0x2fc317400b81fa 0x2740658200804b 0x402025c1eb0296)) (q (w 0x47c37540bf8016 0x3be0ab817e8197 0x3dc024838f0a99 0x79430c802905e2) (w 0x3d60c086188053 0xe0207cc0d70401 0x3f61d480a90cbe 0x14da080c4a50115))) (q (q (w 0x24105411f92be 0xc5c3094137803a 0x2e41ea80ca8297 0x1174333855d01d6) (w 0x4dc52c8205047a 0x52c175809f0806 0x404015821b0016 0x3dc06481368173)) (q (w 0x52c52c82050172 0xac175809f0436 0xae08084030016 0xac04fc1870071) (w 0x1572015c01f094a 0x95c100406980d2 0x5ec15c40b980e2 0x26a412682528193)))) (q (q (q (w 0x100c065c0710012 0x81c0e4804a8203 0x298404b404b80e2 0x9bc00587410f2e) (w 0x1d0452c8796812f 0x62a09bc26f0016 0x84448b8a1d0182 0xf5410483130406)) (q (w 0x8142ae80eb0f06 0xac0f2813700e2 0x23fc3cb800b0e82 0xe5410040c18b36) (w 0x92c02185088297 0x2a405280a1043e 0x304232855b0296 0x8f409b820500e2))) (q (q (w 0x1d0447f826f0b36 0x2c0b7879701ba 0x25a021c02b03ca 0x5bc2cd80250076) (w 0x1f4a012c02b0086 0x9400f403f807e 0x1ec0618104804b 0x4740a083a10246)) (q (w 0x10c42388681029a 0xae4234817a8087 0x1ee005816f0c22 0x5542f88145008d) (w 0x79412085ff0bfa 0x2c0b784db004a 0xfc40258698808f 0x200408083ee8097)))))) (q (q (q (q (q (w 0x940258a59040e 0x12e023807b02de 0x1a3434587cb02b5 0x1ec023804b08d2) (w 0x5ba023c16f0016 0x7a025c00b0192 0x64c0094047808e 0x1c408b8151002e)) (q (w 0x2c07580e48027 0x2e41fb818a802f 0x5c2b281750256 0x1a64038801305e2) (w 0x5bc01281e507e2 0x11a402240138096 0x55407880ee802f 0x2c0f285e70bfa))) (q (q (w 0xa430b4045808e 0xa60058025008e 0x4c014833714b1 0x7c02381e5008a) (w 0x5bc00581e5002e 0x5e08782ba8027 0xa609f8347158d 0xb448b872b0619)) (q (w 0xc0404040458862 0x1f0c02282290772 0x100c291841f0196 0x11c434081e50016) (w 0x4c4218801702f2 0x4c0388355004a 0x277c48b40178056 0x6a411f808901a6)))) (q (q (q (w 0x1f0c15281ef01fa 0x107c03c8251021e 0xf3c00f84030a46 0xae41b78241085a) (w 0x5bc005801707e2 0x4c21884710d02 0x8e200bc02b004a 0x79400b80458806)) (q (w 0x5e012802b0026 0xcac21889170405 0x4c012802b002e 0x184403485f6808f) (w 0xecc02384691562 0x2c195808d07fe 0xac012801302de 0x4840214047802e))) (q (q (w 0x28d420180790742 0x5bc0098017008e 0x2c0f2802b004a 0x5e55d808a8027) (w 0xfa401380cb1319 0x1fc12485cb0bbe 0x5c00580130806 0xb540d1811e804b)) (q (w 0x6442db839b0146 0x1a1431580150012 0x9e005860f0bea 0x1a140138063023d) (w 0x1e1c25085f50c1e 0x94005808b15a6 0x3e40c84025829e 0x6ec0388009041a))))) (q (q (q (q (w 0x96012801e804f 0x21c13481b705e1 0x462015c013004a 0x44c0b087650106) (w 0xac09c82210316 0x312012c02500e2 0x7a015c0130016 0xd244304025804a)) (q (w 0x7cc04a4043816a 0xccc10b835f03e2 0xffc12e81470882 0x7541e583c50786) (w 0x64402187d50e62 0x1bc08880090316 0x1c401b8025017a 0x79c01bc1e30a62))) (q (q (w 0x10e00f8013135e 0x462023c40300fd 0x44c0e2816103f6 0x4e4038813d0316) (w 0x9601b80250086 0x7c01bc013049d 0x1794024815a8087 0x172403285e30196)) (q (w 0x4c00580250b96 0x9600f84030086 0x78405185350031 0xee0d9803a8033) (w 0x96012806f004d 0x1b9c02c808f031d 0x5f429f40278176 0x5cc01240499532)))) (q (q (q (w 0x179202ccabb0097 0x6e42ef83130286 0x2c2e58163095e 0x178c02c81850b92) (w 0x175400f80250026 0x1840e940638026 0x4ac3e18881009e 0x61c036844500e6)) (q (w 0x100c1b283e3004a 0x1842034c00900b2 0x1b6012800b03b2 0x83c2be80eb0ab9) (w 0x17dc346815b1412 0x14a40a1854080df 0x13c0308255032a 0x88c05880d71102))) (q (q (w 0x11a40dc83131366 0x614034806d00de 0x18c02c83e3004a 0x184024406f8012) (w 0x14742348881009e 0x1bc30b868b0eae 0xf8c012800b0012 0x940c1806300b2)) (q (w 0x16d431c815c8093 0x16420180490932 0x1772024c01f00c6 0x9400985c90562) (w 0x17da034c06900c7 0x3d2037c02503b2 0x94005861108d2 0x50c0df868c80e3))))))) (q (q (q (q (q (q (w 0x100c012815d020e 0x16417a81b30656 0x18c034806f00e2 0x1a2a024c01f0092) (w 0x126012804903b2 0x5742da405780ae 0x15c2f186390806 0x12602c80130092)) (q (w 0x17242e58a670bc9 0x9400985df0016 0x94022804280af 0x2fa021c0570092) (w 0x15e005860f0942 0x71a02cc4af0049 0x128400d406388c6 0x874012805700b2))) (q (q (w 0x240218049002a 0x5743a9401b803e 0x1b400586030806 0x9202bc01b0086) (w 0x13c0734059813e 0x41c50781590256 0x12420184a30a2e 0x15c02c8025030e)) (q (w 0x49202bc01f0036 0x16600985db08da 0x644b683e10215 0xf5c22a823700c2) (w 0x2ec0578027102e 0x54012800b06c2 0x12a00cc0090092 0x15c02180190f0e)))) (q (q (q (w 0x4cc0b8813a8033 0x734440802900c2 0x16e428b87c3021a 0x64019852311a6) (w 0x9400584030012 0x12402b8043002a 0x12417a803a8013 0x4ea00ac0090036)) (q (w 0x100c02288d301f6 0xb432980250016 0x12400a80090656 0x3fc0fe400980ae) (w 0x5da00ac0090026 0x1ac0c54019808e 0x91c000c00101b6 0x640048403048a))) (q (q (w 0x3b408d4015802a 0x2400985e50056 0x1dc40b80888033 0x27d42de801b8176) (w 0x6405d82190012 0x77c25f8380804b 0x9409c82350462 0x100c00a80190176)) (q (w 0x5600482eb038e 0x2ec4a681390035 0x59200dc0090432 0x4c2ea801b0126) (w 0x2400a81f5038e 0x960048189002b 0xf421280ed0a55 0x179c30281d70c22))))) (q (q (q (q (w 0x9e00480150016 0x25340118a2b0705 0x24121818f15aa 0x14437340238176) (w 0x8c1f18197102e 0x2453c8025004e 0x18c00c80bb002a 0x84c33f4023802a)) (q (w 0x242fc801514f2 0x76c34940258046 0x205c373805b04e2 0x742fc800b0c26) (w 0x8c00a802507c6 0x29e40e340198032 0x6600a80190012 0x190453c80530a65))) (q (q (w 0x15da00ec669032e 0x3b400e4023844a 0x242f880bb0046 0x18240cb80130baa) (w 0x5400c86690016 0x5400c866900c6 0x1544f44015803e 0x24418d84328033)) (q (w 0x2ec07d88610a6e 0xe43c383a10036 0x4c05685db0c8a 0x5c00486a1002a) (w 0x7c00486a1044e 0x760788014802f 0x132011c0fb0029 0x183c2958a7d0636)))) (q (q (q (w 0x2435086130c0a 0xa2a012c00b04e2 0x111c0118025003a 0x111c33f80170116) (w 0x240d040178116 0x2ec11d812c803b 0x12642da85fd0b06 0x740788017006a)) (q (w 0x741f4801f002a 0x740058750802f 0x126435c85fc8047 0x7400b8023003e) (w 0x5c568801e802f 0x3ec0624017803a 0x4c00580b30036 0x41c00a80170742))) (q (q (w 0x1722011c01d0946 0x4c00585cb0332 0xd0c06f84fc804b 0x2ec4308383129a) (w 0x3ec13880f1004a 0x41c1d0800b0166 0x5400b801d0946 0x17200ac01f0046)) (q (w 0xd42e540178012 0x8c200ec0130016 0x1942e440238806 0x8c00e80150026) (w 0x155a011c0150862 0x1824336866f025e 0x5a012c00b0be2 0x3ac00240279576)))))) (q (q (q (q (q (w 0x16004800b034a 0x4e42b5826b0b91 0x17c07981b101da 0x54009801d0016) (w 0xf441c980e28053 0x6740cd83d3033e 0x6b42f284dd09d2 0x17442f185270632)) (q (w 0x17242c485d70baa 0x8b2015c0090026 0x8d40a480b3018e 0x228c12280bb0036) (w 0x2c014802b0806 0x54013801d0012 0x17441f4802e8053 0xae01480090026))) (q (q (w 0x2c30488b50355 0x83c0798564805b 0x5a2017c1691412 0x2ca017c02f0466) (w 0x205c00c822311ba 0x6607980090176 0x26c0e1802f154d 0x3cc00c8853004a)) (q (w 0xf8c0768157005a 0x66013800b0056 0xb418c80eb0581 0x2c30286170a56) (w 0x57c00240258012 0x16012897b0932 0x1423781a70bd9 0xa400c8009004a)))) (q (q (q (w 0x14cc4d2866e800b 0x6400285f10c12 0x3ec002c0290016 0x9600581148033) (w 0x8d40a481f70459 0xe455d85b50176 0x1407b81fd0016 0x9c54c83c6804f)) (q (w 0x94081864d0a7e 0x261200cc0190012 0xb62012c0090026 0x76004800b003a) (w 0x7440b3823b03d9 0x3c407b80090f82 0x9e00c801d000a 0x6f405d83fd0701))) (q (q (w 0x8bc1f882410286 0x2401381391322 0x740128015000a 0x6400483ef0032) (w 0x160048019146a 0x1bb200cc0230249 0x1bc419c8383097e 0x132c0b5803f0042)) (q (w 0x1f3c1a285bd001e 0x1044fa81dd019a 0x241b080bb0036 0x6400080bd0046) (w 0x3b4002801501e2 0x1401180aa8033 0x24011859b0032 0x7602c8019800a))))) (q (q (q (q (w 0x21c21884030319 0xe9a010c0150026 0x2a24010822902a6 0x64005801d0862) (w 0x4c0438015000a 0x214453f8098803b 0xc4094817102da 0x24b409a80e90832)) (q (w 0x63c4a680cf0862 0x5407680bb07ae 0xd62010c0090006 0x164c1c685090716) (w 0x41c2518172804b 0x100c0e040278042 0x3ac010802701da 0x1400a80f10016))) (q (q (w 0x8600c8009003a 0x2dc0d780d101d1 0x74001802107c6 0xda001c0090032) (w 0x1e1c00b40198046 0x1400c8109015e 0x27d4048823e802f 0x2400580bb0036)) (q (w 0x1e1c02e40018002 0x6400483ed0002 0x7600b80050006 0x2400086e30155) (w 0x5c00280030032 0x21401f4001803a 0xe840ee8535001e 0x6405e80150036)))) (q (q (q (w 0x166c00080ab000a 0x600280230012 0x2400088130249 0x5e0b98000801f) (w 0x63c4a681af10f5 0x5c3c380bb0486 0x3e00780010012 0x15ac11d80671511)) (q (w 0x2c2e585c9010e 0x1d2005c0150026 0x2ec3738105009e 0x1e409587c3024e) (w 0x100c51a85230b72 0xf8c21880010012 0x2c00a800f000a 0x7c0028003001e))) (q (q (w 0x18ac06c80e08003 0x9fc0038285036a 0x4c2e78011001a 0xe00080090c3a) (w 0x2404e80a70049 0x3400883d7020e 0x400985cf000e 0x18940088007031e)) (q (w 0x4c00085cf0006 0xcc03e8638800b 0x11bc1eb8107000a 0x3400380150006) (w 0x187400985cf0022 0xe2001c0010012 0x18ac235800301aa 0x4400380090c3a))))))))) (q (w 0x1152001c001001a 0x6d431c846f00fa 0x173c30e80030066 0x54000828504fe) (w 0x130012 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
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
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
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
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z864 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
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
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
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
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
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
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1981 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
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
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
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
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2308 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2319 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2321 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2614 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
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
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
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
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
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
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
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
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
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
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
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
  intro h79 h80 h95 h109 h125 h128 h184
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u184 := posOk (f:=f) (i:=184) ((endpointIff z 55 (by decide)).mpr h184)
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
  have u61 := (R u125 Z3124 125)
  have u63 := Z3230
  have u127 := Z3231
  have u123 := (R u127 (R u125 Z3253 125) 127)
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u206 := (R u184 Z3826 184)
  have u211 := (R u184 Z3829 184)
  have u212 := (R u211 Z3830 211)
  have u214 := (R u184 Z3831 184)
  have u185 := (R Z3839 u212 212)
  have u188 := (R Z3862 u212 212)
  have u190 := (R Z3877 u212 212)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3884 u212 212)
  have u2 := Z3893
  have u66 := Z3894
  have u126 := (R u127 (R u125 (R u109 Z3153 109) 125) 127)
  have u121 := (R u127 (R u125 (R u109 Z3162 109) 125) 127)
  have u117 := (R u127 (R u125 (R u109 Z3164 109) 125) 127)
  have u93 := (R u127 (R u125 (R u109 Z3166 109) 125) 127)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3397 u213 213)
  have u151 := (R Z3536 u205 205)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3617 u212 212)
  have u167 := (R Z3680 u205 205)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3761 u212 212)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have good : Claims4 f s2400952 := ⟨⟨⟨⟨⟨(R u65 Z24 65),Z1394,Z2499,Z4065⟩,⟨Z395,(R u98 (R u65 Z1692 65) 98),(R (R Z2910 u119 119) u128 128),(R Z4155 u121 121)⟩,⟨(R u80 Z817 80),Z1985,Z3496,(R u80 Z817 80)⟩,⟨(R Z1155 u151 151),(R (R Z2219 u111 111) u123 123),(R Z3958 u121 121),(R Z1155 u151 151)⟩⟩,⟨⟨(R u65 Z129 65),Z1430,(R (R Z2642 u119 119) u123 123),Z4082⟩,⟨(R u79 Z539 79),Z1777,(R u63 Z3029 63),(R u79 Z539 79)⟩,⟨(R u82 Z909 82),Z2040,Z3896,(R u82 Z909 82)⟩,⟨Z1210,Z2255,Z4010,Z1210⟩⟩,⟨⟨(R u65 Z238 65),Z1513,Z2696,Z4105⟩,⟨Z585,(R u98 Z1827 98),(R (R Z3118 u123 123) u128 128),Z585⟩,⟨Z966,(R Z2086 u45 45),(R Z3917 u126 126),Z966⟩,⟨Z1232,(R u125 (R u109 Z2308 109) 125),Z4030,Z1232⟩⟩,⟨⟨(R u79 Z335 79),(R (R Z1627 u16 16) u160 160),(R u63 Z2814 63),Z4133⟩,⟨Z722,(R u34 Z1916 34),(R u63 Z3244 63),Z722⟩,⟨Z1052,Z2170,(R Z3937 u121 121),Z1052⟩,⟨(R u82 Z1334 82),(R u109 Z2364 109),(R Z4047 u121 121),(R u82 Z1334 82)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1402,(R u98 (R u82 Z2577 82) 98),Z4070⟩,⟨(R u65 Z440 65),(R u98 Z1730 98),(R (R Z2933 u61 61) u185 185),(R (R Z4159 u117 117) u121 121)⟩,⟨(R u80 Z822 80),(R (R Z2005 u111 111) u119 119),Z3639,(R u80 Z822 80)⟩,⟨Z1167,Z2229,Z3983,Z1167⟩⟩,⟨⟨(R Z189 u66 66),Z1441,Z2647,Z4091⟩,⟨(R u79 Z545 79),Z1789,(R u63 Z3036 63),(R u79 Z545 79)⟩,⟨(R u82 (R Z916 u66 66) 82),Z2044,(R Z3902 u93 93),(R u82 (R Z916 u66 66) 82)⟩,⟨Z1214,Z2259,Z4017,Z1214⟩⟩,⟨⟨(R Z294 u66 66),Z1540,(R (R Z2722 u61 61) u181 181),Z4110⟩,⟨Z615,(R u98 Z1837 98),Z3194,Z615⟩,⟨(R u18 Z985 18),(R u109 Z2103 109),Z3923,(R u18 Z985 18)⟩,⟨Z1248,(R u125 (R u109 Z2321 109) 125),(R Z4034 u93 93),Z1248⟩⟩,⟨⟨Z342,(R (R Z1631 u16 16) u160 160),(R u63 Z2821 63),Z4137⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),(R u98 Z1938 98),(R u63 Z3265 63),(R (R (R u79 Z776 79) u95 95) u111 111)⟩,⟨(R u82 Z1107 82),(R Z2191 u171 171),Z3943,(R u82 Z1107 82)⟩,⟨(R Z1363 u155 155),(R u63 Z2399 63),(R Z4051 u93 93),(R Z1363 u155 155)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1421,Z2594,(R Z4074 u117 117)⟩,⟨(R u65 Z450 65),(R u98 Z1737 98),Z2965,Z4163⟩,⟨(R u82 (R u65 Z864 65) 82),(R (R Z2010 u111 111) u119 119),Z3703,(R u82 (R u65 Z864 65) 82)⟩,⟨(R (R Z1181 u95 95) u119 119),Z2236,Z3992,(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z1469 u61 61) u157 157),Z2678,Z4095⟩,⟨(R u79 Z550 79),Z1793,Z3075,(R u79 Z550 79)⟩,⟨Z950,Z2051,Z3907,Z950⟩,⟨Z1218,Z2266,Z4021,Z1218⟩⟩,⟨⟨Z306,(R u63 Z1557 63),Z2755,Z4115⟩,⟨(R u109 (R u79 Z648 79) 109),Z1852,(R (R Z3201 u61 61) u190 190),(R u109 (R u79 Z648 79) 109)⟩,⟨(R u82 Z1000 82),(R u98 Z2148 98),Z3927,(R u82 Z1000 82)⟩,⟨(R u82 Z1316 82),Z2341,Z4038,(R u82 Z1316 82)⟩⟩,⟨⟨(R u79 Z346 79),(R u80 Z1649 80),Z2859,Z4142⟩,⟨(R u80 (R u79 Z807 79) 80),(R u98 Z1949 98),(R u63 Z3269 63),(R u80 (R u79 Z807 79) 80)⟩,⟨(R u82 Z1115 82),(R Z2195 u171 171),Z3948,(R u82 Z1115 82)⟩,⟨Z1369,(R (R Z2458 u16 16) u176 176),(R Z4056 u93 93),Z1369⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1426,(R Z2619 u179 179),(R Z4078 u126 126)⟩,⟨(R Z509 u66 66),(R u98 (R Z1745 u66 66) 98),(R u63 Z3019 63),(R Z4167 u126 126)⟩,⟨(R u82 Z902 82),Z2020,Z3799,(R u82 Z902 82)⟩,⟨Z1192,Z2250,Z4000,Z1192⟩⟩,⟨⟨(R u65 Z231 65),Z1500,Z2682,Z4100⟩,⟨(R u79 Z556 79),Z1798,(R Z3096 u188 188),(R u79 Z556 79)⟩,⟨Z961,Z2059,(R Z3913 u117 117),Z961⟩,⟨Z1227,Z2271,Z4026,Z1227⟩⟩,⟨⟨Z330,(R u63 Z1568 63),(R (R Z2801 u117 117) u126 126),Z4120⟩,⟨(R u109 (R u79 Z659 79) 109),(R u109 Z1887 109),(R u63 Z3236 63),(R u109 (R u79 Z659 79) 109)⟩,⟨(R u82 Z1011 82),(R u98 Z2157 98),Z3933,(R u82 Z1011 82)⟩,⟨(R u82 Z1325 82),(R u109 Z2356 109),Z4043,(R u82 Z1325 82)⟩⟩,⟨⟨(R u80 Z387 80),(R u34 (R u1 Z1666 1) 34),Z2904,Z4150⟩,⟨(R u80 (R u79 Z811 79) 80),(R Z1979 u167 167),(R u63 Z3273 63),(R u80 (R u79 Z811 79) 80)⟩,⟨Z1132,Z2205,Z3954,Z1132⟩,⟨(R (R Z1389 u95 95) u123 123),(R u80 Z2474 80),(R Z4061 u93 93),(R (R Z1389 u95 95) u123 123)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1397,(R (R Z2539 u117 117) u121 121),Z4066⟩,⟨(R u80 Z399 80),(R u98 (R u65 Z1694 65) 98),(R Z2911 u128 128),Z4156⟩,⟨(R u80 Z819 80),Z1988,Z3632,(R u80 Z819 80)⟩,⟨Z1156,(R (R Z2221 u111 111) u123 123),Z3959,Z1156⟩⟩,⟨⟨(R u65 Z130 65),Z1433,(R Z2643 u119 119),Z4085⟩,⟨Z542,Z1778,(R u63 Z3030 63),Z542⟩,⟨(R u82 Z910 82),Z2041,Z3899,(R u82 Z910 82)⟩,⟨Z1211,Z2256,(R Z4012 u121 121),Z1211⟩⟩,⟨⟨(R u65 Z239 65),Z1516,Z2697,Z4107⟩,⟨(R u80 Z597 80),(R u98 Z1828 98),(R (R Z3119 u123 123) u128 128),(R u80 Z597 80)⟩,⟨Z967,(R u109 Z2091 109),Z3918,Z967⟩,⟨Z1233,(R u125 (R u109 Z2310 109) 125),(R Z4031 u121 121),Z1233⟩⟩,⟨⟨Z336,(R Z1628 u160 160),(R u63 Z2815 63),Z4134⟩,⟨(R u80 (R u79 Z751 79) 80),(R u98 Z1932 98),(R u63 Z3245 63),(R u80 (R u79 Z751 79) 80)⟩,⟨(R (R Z1071 u93 93) u117 117),Z2172,Z3938,(R (R Z1071 u93 93) u117 117)⟩,⟨Z1337,(R Z2381 u126 126),Z4048,Z1337⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1404,(R u98 (R u82 Z2583 82) 98),Z4071⟩,⟨(R u65 Z446 65),(R u98 Z1731 98),(R (R Z2934 u61 61) u185 185),(R Z4160 u117 117)⟩,⟨(R u80 Z829 80),(R Z2006 u111 111),Z3641,(R u80 Z829 80)⟩,⟨(R (R Z1177 u95 95) u119 119),Z2230,Z3984,(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨(R Z190 u66 66),Z1444,Z2652,Z4092⟩,⟨Z546,Z1790,(R u63 Z3037 63),Z546⟩,⟨Z917,Z2045,Z3903,Z917⟩,⟨Z1215,Z2261,(R Z4018 u93 93),Z1215⟩⟩,⟨⟨(R Z298 u66 66),(R (R Z1549 u93 93) u126 126),(R (R Z2724 u61 61) u181 181),(R Z4111 u121 121)⟩,⟨Z618,(R u98 Z1839 98),(R (R Z3198 u61 61) u190 190),Z618⟩,⟨(R u82 Z997 82),(R Z2114 u121 121),(R Z3924 u93 93),(R u82 Z997 82)⟩,⟨Z1264,(R u125 (R u109 Z2322 109) 125),Z4035,Z1264⟩⟩,⟨⟨(R u79 Z343 79),(R (R Z1632 u16 16) u160 160),(R u63 Z2823 63),(R Z4138 u121 121)⟩,⟨(R u80 (R u79 Z804 79) 80),(R u98 Z1942 98),(R u63 Z3266 63),(R u80 (R u79 Z804 79) 80)⟩,⟨(R u82 Z1109 82),(R Z2192 u171 171),Z3944,(R u82 Z1109 82)⟩,⟨(R Z1364 u155 155),(R (R Z2404 u15 15) u45 45),(R Z4052 u93 93),(R Z1364 u155 155)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),Z1423,Z2614,Z4075⟩,⟨(R u65 Z452 65),(R u98 Z1739 98),Z2966,(R Z4164 u126 126)⟩,⟨(R u82 (R u65 Z866 65) 82),Z2011,Z3756,(R u82 (R u65 Z866 65) 82)⟩,⟨Z1182,Z2240,Z3994,Z1182⟩⟩,⟨⟨(R u65 Z225 65),(R (R Z1470 u61 61) u157 157),Z2679,Z4096⟩,⟨(R u79 Z551 79),Z1794,(R Z3092 u188 188),(R u79 Z551 79)⟩,⟨Z951,Z2052,Z3909,Z951⟩,⟨Z1223,Z2268,Z4022,Z1223⟩⟩,⟨⟨Z310,(R u63 Z1560 63),Z2767,Z4117⟩,⟨(R u109 Z651 109),(R Z1874 u45 45),(R u63 Z3233 63),(R u109 Z651 109)⟩,⟨(R u82 Z1007 82),(R u98 Z2151 98),Z3928,(R u82 Z1007 82)⟩,⟨(R u82 Z1319 82),Z2343,Z4039,(R u82 Z1319 82)⟩⟩,⟨⟨Z349,(R (R Z1654 u95 95) u128 128),Z2863,(R Z4144 u117 117)⟩,⟨(R u80 (R u79 Z808 79) 80),Z1955,(R u63 Z3270 63),(R u80 (R u79 Z808 79) 80)⟩,⟨(R u82 Z1120 82),(R Z2196 u171 171),Z3949,(R u82 Z1120 82)⟩,⟨Z1375,(R (R Z2459 u16 16) u176 176),(R Z4058 u93 93),Z1375⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z1427,(R Z2620 u179 179),Z4079⟩,⟨(R Z510 u66 66),Z1746,(R u63 Z3023 63),(R Z510 u66 66)⟩,⟨(R u82 Z903 82),Z2021,Z3823,(R u82 Z903 82)⟩,⟨Z1196,Z2252,Z4004,Z1196⟩⟩,⟨⟨(R u65 Z232 65),Z1503,Z2690,(R Z4101 u126 126)⟩,⟨(R u79 Z557 79),(R u34 Z1802 34),Z3111,(R u79 Z557 79)⟩,⟨Z962,Z2060,Z3914,Z962⟩,⟨Z1229,Z2273,Z4027,Z1229⟩⟩,⟨⟨(R u79 Z331 79),(R u63 Z1571 63),(R (R Z2804 u117 117) u126 126),(R Z4121 u121 121)⟩,⟨Z671,(R u109 Z1893 109),(R u63 Z3241 63),Z671⟩,⟨Z1021,(R u98 Z2160 98),Z3934,Z1021⟩,⟨(R u82 Z1328 82),(R u109 Z2357 109),Z4044,(R u82 Z1328 82)⟩⟩,⟨⟨(R u80 Z388 80),(R u34 (R u1 Z1668 1) 34),(R (R Z2906 u119 119) u128 128),(R Z4152 u126 126)⟩,⟨(R u80 (R u79 Z812 79) 80),(R Z1981 u167 167),(R u63 Z3274 63),(R u80 (R u79 Z812 79) 80)⟩,⟨(R Z1151 u151 151),Z2211,Z3955,(R Z1151 u151 151)⟩,⟨(R (R Z1390 u95 95) u123 123),(R u80 Z2476 80),(R (R Z4062 u93 93) u121 121),(R (R Z1390 u95 95) u123 123)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z1400,(R u34 (R u18 Z2557 18) 34),Z4067⟩,⟨Z402,(R u98 (R u65 Z1695 65) 98),Z2920,(R Z4157 u126 126)⟩,⟨(R u80 Z820 80),Z1991,Z3633,(R u80 Z820 80)⟩,⟨Z1158,(R (R Z2222 u111 111) u123 123),(R Z3960 u126 126),Z1158⟩⟩,⟨⟨Z139,Z1436,(R (R Z2645 u119 119) u123 123),Z4086⟩,⟨(R u79 Z543 79),Z1780,(R u63 Z3031 63),(R u79 Z543 79)⟩,⟨(R u82 Z912 82),Z2042,Z3900,(R u82 Z912 82)⟩,⟨Z1212,Z2257,Z4014,Z1212⟩⟩,⟨⟨Z244,Z1520,Z2699,Z4108⟩,⟨(R u80 Z598 80),(R u98 Z1829 98),(R (R Z3120 u123 123) u128 128),(R u80 Z598 80)⟩,⟨Z969,Z2094,Z3921,Z969⟩,⟨Z1234,(R u125 (R u109 Z2319 109) 125),Z4032,Z1234⟩⟩,⟨⟨(R u79 Z340 79),(R (R Z1629 u16 16) u160 160),(R u63 Z2817 63),Z4135⟩,⟨(R u80 (R u79 Z752 79) 80),(R u98 Z1936 98),(R u63 Z3246 63),(R u80 (R u79 Z752 79) 80)⟩,⟨(R (R Z1074 u93 93) u117 117),Z2175,(R Z3939 u126 126),(R (R Z1074 u93 93) u117 117)⟩,⟨Z1341,(R u63 Z2388 63),(R Z4049 u126 126),Z1341⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z1407,(R u98 (R u82 Z2586 82) 98),Z4072⟩,⟨(R u65 Z447 65),(R u98 Z1735 98),(R (R Z2935 u61 61) u185 185),(R (R Z4161 u117 117) u126 126)⟩,⟨(R u82 (R u65 Z859 65) 82),(R (R Z2008 u111 111) u119 119),Z3644,(R u82 (R u65 Z859 65) 82)⟩,⟨(R (R Z1179 u95 95) u119 119),Z2232,(R Z3986 u93 93),(R (R Z1179 u95 95) u119 119)⟩⟩,⟨⟨(R Z191 u66 66),Z1446,Z2670,(R Z4093 u117 117)⟩,⟨Z547,Z1791,Z3071,Z547⟩,⟨Z935,Z2046,Z3905,Z935⟩,⟨Z1216,Z2262,Z4019,Z1216⟩⟩,⟨⟨(R Z299 u66 66),(R (R Z1550 u93 93) u126 126),(R (R Z2726 u61 61) u181 181),Z4112⟩,⟨(R u79 Z645 79),(R u98 Z1841 98),(R (R Z3199 u61 61) u190 190),(R u79 Z645 79)⟩,⟨(R u82 Z998 82),Z2117,Z3925,(R u82 Z998 82)⟩,⟨(R (R Z1286 u93 93) u121 121),(R (R u109 Z2324 109) u111 111),Z4036,(R (R Z1286 u93 93) u121 121)⟩⟩,⟨⟨(R u79 Z344 79),(R u80 Z1644 80),(R u63 Z2824 63),Z4139⟩,⟨(R u80 (R u79 Z805 79) 80),(R u98 Z1943 98),(R u63 Z3267 63),(R u80 (R u79 Z805 79) 80)⟩,⟨(R u82 Z1113 82),(R Z2193 u171 171),(R Z3945 u93 93),(R u82 Z1113 82)⟩,⟨(R Z1366 u155 155),Z2435,(R Z4053 u93 93),(R Z1366 u155 155)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1424,(R Z2615 u179 179),(R Z4076 u121 121)⟩,⟨Z455,(R u98 Z1740 98),Z3007,(R Z4165 u121 121)⟩,⟨(R u18 (R Z900 u2 2) 18),Z2016,Z3757,(R u18 (R Z900 u2 2) 18)⟩,⟨Z1190,Z2241,Z3996,Z1190⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z1471 u61 61) u157 157),Z2680,(R Z4098 u121 121)⟩,⟨Z554,Z1795,(R Z3093 u188 188),Z554⟩,⟨Z952,Z2054,Z3911,Z952⟩,⟨Z1224,Z2269,Z4023,Z1224⟩⟩,⟨⟨(R u79 Z328 79),(R u63 Z1562 63),Z2768,Z4118⟩,⟨(R u109 Z653 109),(R u109 Z1880 109),(R u63 Z3234 63),(R u109 Z653 109)⟩,⟨(R u82 Z1008 82),(R u98 Z2152 98),Z3929,(R u82 Z1008 82)⟩,⟨(R u82 Z1322 82),Z2345,Z4041,(R u82 Z1322 82)⟩⟩,⟨⟨Z353,Z1659,Z2869,Z4146⟩,⟨(R u80 (R u79 Z809 79) 80),Z1958,(R u63 Z3271 63),(R u80 (R u79 Z809 79) 80)⟩,⟨(R u82 Z1121 82),Z2198,Z3950,(R u82 Z1121 82)⟩,⟨Z1381,(R (R Z2460 u16 16) u176 176),(R Z4059 u93 93),Z1381⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z1428,Z2630,Z4080⟩,⟨Z512,Z1763,(R u63 Z3024 63),Z512⟩,⟨(R u82 Z906 82),Z2031,Z3868,(R u82 Z906 82)⟩,⟨Z1199,Z2253,Z4006,Z1199⟩⟩,⟨⟨(R u65 Z233 65),Z1504,Z2691,(R Z4102 u126 126)⟩,⟨Z558,(R u34 Z1811 34),Z3112,Z558⟩,⟨Z963,Z2063,(R Z3915 u121 121),Z963⟩,⟨Z1230,Z2275,Z4028,Z1230⟩⟩,⟨⟨Z333,Z1606,(R u63 Z2808 63),Z4122⟩,⟨(R u80 Z699 80),(R Z1901 u117 117),(R u63 Z3242 63),(R u80 Z699 80)⟩,⟨Z1023,(R u98 Z2161 98),(R Z3935 u117 117),Z1023⟩,⟨(R u82 Z1329 82),(R u109 Z2359 109),(R Z4045 u117 117),(R u82 Z1329 82)⟩⟩,⟨⟨(R u80 Z393 80),(R u34 (R u1 Z1669 1) 34),(R (R Z2907 u119 119) u128 128),(R Z4153 u117 117)⟩,⟨(R u80 (R u79 Z813 79) 80),(R Z1983 u167 167),Z3318,(R u80 (R u79 Z813 79) 80)⟩,⟨(R Z1153 u151 151),(R (R Z2217 u111 111) u123 123),(R Z3956 u117 117),(R Z1153 u151 151)⟩,⟨(R (R Z1392 u95 95) u123 123),(R u80 Z2479 80),(R Z4063 u93 93),(R (R Z1392 u95 95) u123 123)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z1401,(R u34 (R u18 Z2560 18) 34),Z4068⟩,⟨(R u1 Z426 1),(R u34 (R Z1729 u2 2) 34),Z2927,(R Z4158 u117 117)⟩,⟨(R u80 Z821 80),Z1997,Z3637,(R u80 Z821 80)⟩,⟨Z1161,Z2223,Z3982,Z1161⟩⟩,⟨⟨(R Z188 u66 66),Z1438,(R (R Z2646 u119 119) u123 123),Z4090⟩,⟨(R u79 Z544 79),Z1781,(R u63 Z3035 63),(R u79 Z544 79)⟩,⟨(R u82 Z914 82),Z2043,Z3901,(R u82 Z914 82)⟩,⟨Z1213,Z2258,(R Z4016 u126 126),Z1213⟩⟩,⟨⟨Z282,Z1538,(R (R Z2721 u61 61) u181 181),(R Z4109 u117 117)⟩,⟨(R u80 Z610 80),(R u98 Z1836 98),(R (R Z3122 u123 123) u128 128),(R u80 Z610 80)⟩,⟨(R u18 Z974 18),(R u109 Z2097 109),Z3922,(R u18 Z974 18)⟩,⟨Z1235,(R u109 Z2320 109),(R Z4033 u126 126),Z1235⟩⟩,⟨⟨(R u79 Z341 79),(R (R Z1630 u16 16) u160 160),(R u63 Z2820 63),(R Z4136 u117 117)⟩,⟨(R u80 (R u79 Z755 79) 80),(R u98 Z1937 98),(R (R u63 (R Z3247 u61 61) 63) u191 191),(R u80 (R u79 Z755 79) 80)⟩,⟨(R u82 Z1103 82),Z2183,Z3942,(R u82 Z1103 82)⟩,⟨Z1344,(R u63 Z2390 63),(R Z4050 u93 93),Z1344⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1413,(R u98 (R u82 Z2587 82) 98),Z4073⟩,⟨(R u65 Z449 65),(R u98 Z1736 98),(R (R Z2938 u61 61) u185 185),(R Z4162 u121 121)⟩,⟨(R u82 (R u65 Z862 65) 82),(R (R Z2009 u111 111) u119 119),Z3661,(R u82 (R u65 Z862 65) 82)⟩,⟨(R (R Z1180 u95 95) u119 119),Z2233,Z3988,(R (R Z1180 u95 95) u119 119)⟩⟩,⟨⟨Z194,Z1458,Z2673,(R Z4094 u117 117)⟩,⟨Z548,Z1792,Z3074,Z548⟩,⟨Z948,Z2047,Z3906,Z948⟩,⟨Z1217,Z2265,Z4020,Z1217⟩⟩,⟨⟨Z300,(R (R Z1551 u93 93) u126 126),Z2753,(R Z4113 u126 126)⟩,⟨(R u79 Z646 79),Z1850,(R (R Z3200 u61 61) u190 190),(R u79 Z646 79)⟩,⟨(R u82 Z999 82),(R u98 Z2145 98),Z3926,(R u82 Z999 82)⟩,⟨(R (R Z1287 u93 93) u121 121),Z2329,Z4037,(R (R Z1287 u93 93) u121 121)⟩⟩,⟨⟨Z345,(R u80 Z1646 80),(R u63 Z2826 63),(R Z4140 u126 126)⟩,⟨(R u80 (R u79 Z806 79) 80),(R u98 Z1948 98),(R u63 Z3268 63),(R u80 (R u79 Z806 79) 80)⟩,⟨(R u82 Z1114 82),(R Z2194 u171 171),Z3946,(R u82 Z1114 82)⟩,⟨(R Z1367 u155 155),(R Z2456 u176 176),(R Z4054 u93 93),(R Z1367 u155 155)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z1425,(R Z2616 u179 179),Z4077⟩,⟨(R Z507 u66 66),(R u98 Z1742 98),(R (R Z3016 u121 121) u126 126),(R (R Z4166 u121 121) u126 126)⟩,⟨(R u82 Z901 82),Z2019,Z3794,(R u82 Z901 82)⟩,⟨Z1191,Z2242,Z3999,Z1191⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z1473 u61 61) u157 157),Z2681,Z4099⟩,⟨(R u79 Z555 79),Z1796,(R Z3094 u188 188),(R u79 Z555 79)⟩,⟨Z960,Z2057,Z3912,Z960⟩,⟨Z1226,Z2270,Z4025,Z1226⟩⟩,⟨⟨Z329,(R u63 Z1566 63),Z2795,(R Z4119 u117 117)⟩,⟨(R u109 (R u79 Z657 79) 109),Z1882,(R u63 Z3235 63),(R u109 (R u79 Z657 79) 109)⟩,⟨(R u82 Z1009 82),(R u98 Z2154 98),Z3931,(R u82 Z1009 82)⟩,⟨(R u82 Z1323 82),Z2349,Z4042,(R u82 Z1323 82)⟩⟩,⟨⟨(R (R Z378 u16 16) u136 136),(R u34 (R u1 Z1663 1) 34),Z2898,(R Z4148 u121 121)⟩,⟨(R u80 (R u79 Z810 79) 80),Z1959,(R u63 Z3272 63),(R u80 (R u79 Z810 79) 80)⟩,⟨Z1129,Z2200,Z3952,Z1129⟩,⟨(R Z1388 u95 95),(R (R Z2461 u16 16) u176 176),(R (R Z4060 u93 93) u117 117),(R Z1388 u95 95)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z1429,(R (R Z2641 u119 119) u123 123),Z4081⟩,⟨Z522,Z1768,(R u63 Z3025 63),Z522⟩,⟨(R u82 Z907 82),Z2039,Z3895,(R u82 Z907 82)⟩,⟨Z1202,Z2254,(R Z4008 u117 117),Z1202⟩⟩,⟨⟨(R u65 Z237 65),Z1510,Z2693,Z4103⟩,⟨Z562,(R u98 Z1826 98),Z3117,Z562⟩,⟨Z964,Z2064,Z3916,Z964⟩,⟨Z1231,(R u109 Z2307 109),(R Z4029 u117 117),Z1231⟩⟩,⟨⟨(R u79 Z334 79),Z1607,(R u63 Z2811 63),(R Z4123 u126 126)⟩,⟨(R u80 Z712 80),Z1905,(R u63 Z3243 63),(R u80 Z712 80)⟩,⟨Z1038,(R u98 Z2163 98),Z3936,Z1038⟩,⟨(R u82 Z1332 82),(R u109 Z2362 109),Z4046,(R u82 Z1332 82)⟩⟩,⟨⟨(R u80 Z394 80),(R u98 (R u65 Z1689 65) 98),(R (R Z2909 u119 119) u128 128),Z4154⟩,⟨(R u80 Z815 80),(R Z1984 u167 167),Z3328,(R u80 Z815 80)⟩,⟨(R Z1154 u151 151),(R Z2218 u111 111),Z3957,(R Z1154 u151 151)⟩,⟨(R (R Z1393 u95 95) u123 123),(R (R Z2482 u111 111) u128 128),(R (R Z4064 u93 93) u126 126),(R (R Z1393 u95 95) u123 123)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
