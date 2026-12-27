import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H3_R1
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
private def s2574519 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 105564793733166) (lf 155659) (lf 155659)) (lf 15637749927) (lf 893005) (lf 16711884985)) (node (node (lf 792721505079378060) (lf 16241279043) (lf 792721505079378060) (lf 792721505079378060)) (lf 132503030849705) (lf 972895731106496662) (lf 3326245)) (node (node (lf 85232590957988797898440714) (lf 136355683172466) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (lf 66524279136297) (lf 123709890928797) (lf 3342691)) (node (lf 88521357631641) (lf 1441187618913452080) (lf 130307900334283) (lf 117657945423896))) (node (node (node (lf 11342585993) (lf 12214362166) (lf 11342585993) (lf 11342585993)) (lf 102266259734699) (lf 13893157006) (lf 8389566525)) (node (node (lf 116560313385109) (lf 14362124374) (lf 116560313385109) (lf 116560313385109)) (lf 133602945179827) (lf 66526963769369) (lf 3359031)) (node (lf 121506572230805) (lf 106115288703129) (lf 106993846205060452603936802) (lf 3482023)) (node (lf 106113677861009) (lf 696393) (lf 1080994218402152620) (lf 105563585773596))) (node (node (node (lf 94568470151309) (lf 117660227125306) (lf 94568470151309) (lf 94568470151309)) (lf 12684992653) (lf 133605092925651) (lf 3227907)) (node (node (lf 14429659287) (lf 14630748250) (lf 14429659287) (lf 14429659287)) (lf 12685058227) (lf 9150593986187843240136) (lf 3260741)) (node (lf 1288047087694594070) (lf 3959775259) (lf 1612345848116297798) (lf 3391869)) (node (lf 1482925) (lf 15503794375) (lf 63228563054643) (lf 100066161770526))) (node (node (node (lf 113810124972175) (lf 12885729344) (lf 113810124972175) (lf 113810124972175)) (lf 96218677297294) (lf 16443416787) (lf 3522841)) (node (node (lf 119309428007049) (lf 16643981413) (lf 119309428007049) (lf 119309428007049)) (lf 101717107859607) (lf 53332555817045) (lf 3359063)) (node (lf 18144022437905) (lf 68723839311917) (lf 108807456308923179341512744) (lf 15369109520)) (node (lf 127005875314855) (lf 14564270217) (lf 136905641320629) (lf 11677319203)))) (node (node (node (node (lf 1237129) (lf 119858445107246) (lf 1237129) (lf 1237129)) (lf 12416524425) (lf 13758980237) (lf 1024107)) (node (node (lf 1812111379) (lf 119860592590926) (lf 1812111379) (lf 1812111379)) (lf 106114751766673) (lf 1777753) (lf 3162411)) (node (lf 120409073901723) (lf 35737953443865) (lf 1008927827197264028) (lf 3506535)) (node (lf 88521357598865) (lf 11806208974138999439392) (lf 129758144512202) (lf 15369175064))) (node (node (node (lf 92919001391241) (lf 123157516910646) (lf 92919001391241) (lf 92919001391241)) (lf 3288703019) (lf 6510207049) (lf 68727329235005)) (node (node (lf 30238247673875) (lf 131955757547606) (lf 30238247673875) (lf 30238247673875)) (lf 133053122248883) (lf 123709622509769) (lf 3522871)) (node (lf 103914654638221) (lf 136901614182553) (lf 133056343867619) (lf 3309941)) (node (lf 8265006124671490523280) (lf 1876169) (lf 1657386792527921200) (lf 119857237147676))) (node (node (node (lf 25840603766799) (lf 15369453626) (lf 25840603766799) (lf 25840603766799)) (lf 1433647) (lf 133055269994707) (lf 3326211)) (node (node (lf 118209782210711) (lf 128657893703776) (lf 118209782210711) (lf 118209782210711)) (lf 12416622741) (lf 6241869851) (lf 3211591)) (node (lf 88521357615255) (lf 102816351084699) (lf 128108608643271) (lf 83572547584016)) (node (lf 1368103) (lf 15503909063) (lf 134156727763122) (lf 113260301500446))) (node (node (node (lf 13892968591) (lf 131954281152576) (lf 13892968591) (lf 13892968591)) (lf 35737416622121) (lf 14564368533) (lf 3522845)) (node (node (lf 7969822186296669536392) (lf 128658296356966) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 101167352135830) (lf 68725718605853) (lf 3539287)) (node (lf 53328528793617) (lf 106115557187757) (lf 132506789404873) (lf 133050571571216)) (node (lf 15503581351) (lf 99740291233316286277107722) (lf 66528306077785) (lf 548899)))) (node (node (node (node (lf 1368207) (lf 126455514972206) (lf 1368207) (lf 1368207)) (lf 1400875) (lf 1062970472097464460) (lf 942171)) (node (node (lf 5570224147) (lf 126457662455886) (lf 5570224147) (lf 5570224147)) (lf 132504104607889) (lf 66526963769431) (lf 3359023)) (node (lf 1286173) (lf 101717107974297) (lf 6510321753) (lf 3309929)) (node (lf 123705863954577) (lf 12953526449) (lf 1941613) (lf 133051108442136))) (node (node (node (lf 2885804043) (lf 128655075131446) (lf 2885804043) (lf 2885804043)) (lf 3288702989) (lf 7583948817) (lf 2040001)) (node (node (lf 30238650327059) (lf 123159932829786) (lf 30238650327059) (lf 30238650327059)) (lf 4094074931) (lf 119311441666201) (lf 3408193)) (node (lf 6936696433977169445004) (lf 9150449853405433495704) (lf 893029) (lf 3449251)) (node (lf 811043) (lf 1630279) (lf 16175145137) (lf 126454307012636))) (node (node (node (lf 43432789794827) (lf 133053390143546) (lf 43432789794827) (lf 43432789794827)) (lf 1360113478899417102) (lf 6241820755) (lf 3514795)) (node (node (lf 84628054252200188107210772) (lf 15033401440) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 16443154581) (lf 121510733439131) (lf 3440975)) (node (lf 87971601793166) (lf 102816283967642) (lf 127558852821158) (lf 100065222246416)) (node (lf 56628540203047) (lf 729161) (lf 68727597867123) (lf 10604027934))) (node (node (node (lf 3288604689) (lf 13825065027) (lf 3288604689) (lf 3288604689)) (lf 62125695688721) (lf 1761367) (lf 3473695)) (node (node (lf 17044376608787) (lf 15436054630) (lf 17044376608787) (lf 17044376608787)) (lf 1515577) (lf 53332555702301) (lf 3375457)) (node (lf 53328528777241) (lf 106115557138589) (lf 132506789159081) (lf 86871619387416)) (node (lf 3288670247) (lf 129207314800843) (lf 1693419988130267224) (lf 15033172003)))) (node (node (node (node (lf 1630375) (lf 136351119769646) (lf 1630375) (lf 1630375)) (lf 102816082665643) (lf 1504245711217672206) (lf 745531)) (node (node (lf 29139004497941) (lf 136353267253326) (lf 29139004497941) (lf 29139004497941)) (lf 1466419) (lf 66526963769429) (lf 3522863)) (node (lf 88521223397525) (lf 136902151184567) (lf 15101304993) (lf 3285391)) (node (lf 123705863938201) (lf 581699) (lf 110016824868412175078228012) (lf 10469269532))) (node (node (node (lf 95118293082253) (lf 12214829110) (lf 95118293082253) (lf 95118293082253)) (lf 15906218155) (lf 1728595) (lf 136355549806784)) (node (node (lf 10671562903) (lf 128657491050586) (lf 10671562903) (lf 10671562903)) (lf 7852204085) (lf 136903762026649) (lf 3522881)) (node (lf 8117414157133615890572) (lf 4094124075) (lf 1941733) (lf 3162491)) (node (lf 10773348927599370633250) (lf 127007486189767) (lf 7852679219) (lf 136349911810076))) (node (node (node (lf 10671497359) (lf 113262583201856) (lf 10671497359) (lf 10671497359)) (lf 792729753094504590) (lf 5973385237) (lf 3244303)) (node (node (lf 101715094446217) (lf 15705350250) (lf 101715094446217) (lf 101715094446217)) (lf 1396146674501730326) (lf 120960977617050) (lf 3162451)) (node (lf 18144022470681) (lf 68723570860061) (lf 66528037642343) (lf 113259361976336)) (node (lf 100617059377319) (lf 14564270279) (lf 68727597867061) (lf 131951999451166))) (node (node (node (lf 97316510998665) (lf 827459) (lf 97316510998665) (lf 97316510998665)) (lf 97318524526737) (lf 1540279456911376406) (lf 3195173)) (node (node (lf 32437673615379) (lf 15704490090) (lf 32437673615379) (lf 32437673615379)) (lf 35737953558569) (lf 123709890977997) (lf 3539297)) (node (lf 35736342700049) (lf 864795044384964764) (lf 9150634525732254580904) (lf 102264782405656)) (node (lf 7046832169) (lf 128657491869899) (lf 16712114361) (lf 16643981347))))) (node (node (node (node (node (lf 548875) (lf 11677491246) (lf 548875) (lf 548875)) (lf 12416589993) (lf 630797) (lf 136904835801273)) (node (node (lf 792721505079378056) (lf 16643981379) (lf 792721505079378056) (lf 792721505079378056)) (lf 106114751783057) (lf 118761685926038) (lf 3162407)) (node (node (lf 102815008792731) (lf 16241361010) (lf 102815008792731) (lf 102815008792731)) (lf 66524279136281) (lf 123709890863261) (lf 3359079)) (node (lf 88521357631633) (lf 1441187618913452064) (lf 130307900334251) (lf 119856968712216))) (node (node (node (lf 13490069641) (lf 113261912113206) (lf 13490069641) (lf 13490069641)) (lf 128654538801323) (lf 113813011087502) (lf 8389500989)) (node (node (lf 116560313417877) (lf 15369683030) (lf 116560313417877) (lf 116560313417877)) (lf 133603213615283) (lf 123709622509781) (lf 3424567)) (node (lf 103914386186381) (lf 136901614280857) (lf 106994141370980030466244642) (lf 3539313)) (node (lf 123705863905425) (lf 11953940565911115726914) (lf 1080994217999302828) (lf 10469531676))) (node (node (node (lf 112161730035853) (lf 119859250413626) (lf 112161730035853) (lf 112161730035853)) (lf 15906349229) (lf 133605361361107) (lf 3260675)) (node (node (lf 118209782161559) (lf 15033213024) (lf 118209782161559) (lf 118209782161559)) (lf 12148170901) (lf 9150593986187708924056) (lf 3293509)) (node (lf 1288047087694594062) (lf 103916399648939) (lf 1612345848116297766) (lf 3416479)) (node (lf 1876141) (lf 127008023109831) (lf 133605898215603) (lf 102265185058846))) (node (node (node (lf 113811198713999) (lf 15369502784) (lf 113811198713999) (lf 113811198713999)) (lf 1450033) (lf 14295916693) (lf 3244315)) (node (node (lf 6789122479188201341064) (lf 16644874360) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 100617327796375) (lf 53332555817037) (lf 3424599)) (node (lf 35736342749209) (lf 68723839311901) (lf 108807751456828358694338600) (lf 126453501706256)) (node (lf 15503532199) (lf 15638012041) (lf 134706483601589) (lf 12214255651)))) (node (node (node (node (lf 1368201) (lf 123156980039726) (lf 1368201) (lf 1368201)) (lf 15637881001) (lf 15906611405) (lf 1024091)) (node (node (lf 3422724115) (lf 123159127523406) (lf 3422724115) (lf 3422724115)) (lf 132503030833297) (lf 53332287348821) (lf 3244331)) (node (lf 102265185861787) (lf 66524816023593) (lf 995415378645057692) (lf 3539303)) (node (lf 106113677910169) (lf 12953559225) (lf 129758144512170) (lf 126454038577176))) (node (node (node (lf 110511187435657) (lf 12214640694) (lf 110511187435657) (lf 110511187435657)) (lf 4094009387) (lf 7583948873) (lf 14020088509751603462204)) (node (node (lf 30238650343447) (lf 133055269191766) (lf 30238650343447) (lf 30238650343447)) (lf 133053390684339) (lf 136904298930391) (lf 3277117)) (node (lf 103914386137229) (lf 9150449853405433594024) (lf 133056612303075) (lf 3252619)) (node (lf 319523) (lf 1745101) (lf 16175177961) (lf 123155772080156))) (node (node (node (lf 43432789811215) (lf 126456320278586) (lf 43432789811215) (lf 43432789811215)) (lf 26941189316623) (lf 133055538430163) (lf 3350935)) (node (node (lf 14429905047) (lf 131956428636256) (lf 14429905047) (lf 14429905047)) (lf 16443187381) (lf 6107586587) (lf 3244363)) (node (lf 720663361889681550) (lf 103366643826858) (lf 128108608643239) (lf 85771570872336)) (node (lf 30239724216359) (lf 1646665) (lf 1099011914909499570) (lf 117658348077086))) (node (node (node (lf 113811198828687) (lf 133053792796736) (lf 113811198828687) (lf 113811198828687)) (lf 62125695688745) (lf 16443482325) (lf 3359007)) (node (node (lf 7969822190145161576584) (lf 131956831289446) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 828762948696850582) (lf 68725987057749) (lf 3359067)) (node (lf 53330676293663) (lf 106115557187741) (lf 132506789404841) (lf 136349106503696)) (node (lf 15503646887) (lf 120410416455883) (lf 66528306077753) (lf 13825064995)))) (node (node (node (node (lf 1630351) (lf 128654538260526) (lf 1630351) (lf 1630351)) (lf 25841543503883) (lf 1695823) (lf 942139)) (node (node (lf 3422773267) (lf 128656685744206) (lf 3422773267) (lf 3422773267)) (lf 8855301943827497320616) (lf 53332287348761) (lf 3440943)) (node (lf 51131384569877) (lf 136901614297269) (lf 6510288929) (lf 3342697)) (node (lf 123708011454623) (lf 12953526433) (lf 68727060930637) (lf 136349643374616))) (node (node (node (lf 2885902347) (lf 131953610063926) (lf 2885902347) (lf 2885902347)) (lf 11879686315) (lf 7584096333) (lf 1974497)) (node (node (lf 47830836371475) (lf 14630559834) (lf 47830836371475) (lf 47830836371475)) (lf 7852171315) (lf 136903762043033) (lf 3440961)) (node (lf 8117288054694580748428) (lf 9150449853405299277976) (lf 958565) (lf 3473785)) (node (lf 368681) (lf 56630687948871) (lf 132506990739632) (lf 128653330300956))) (node (node (node (lf 43433863536651) (lf 136351925076026) (lf 43433863536651) (lf 43433863536651)) (lf 1360113478899384334) (lf 7852433491) (lf 3547567)) (node (node (lf 84628054252200188107210760) (lf 15435874405) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 1499191) (lf 121510733373595) (lf 3457359)) (node (lf 87971601760398) (lf 1548349) (lf 127558852591782) (lf 102264245534736)) (node (lf 10846928735012546469922) (lf 860233) (lf 66528306159701) (lf 15369224222))) (node (node (node (lf 82208726765350394861289480) (lf 14362001475) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (lf 62126769446953) (lf 48934106587159) (lf 3490079)) (node (node (lf 17044376608779) (lf 131957099724906) (lf 17044376608779) (lf 17044376608779)) (lf 35737953558581) (lf 68725987057693) (lf 3440993)) (node (lf 35736342732817) (lf 106115557073053) (lf 9150666052579048063176) (lf 10200834072)) (node (lf 3825541159) (lf 119860593524939) (lf 1693419988130267192) (lf 15704342563)))) (node (node (node (node (lf 891803995751956616) (lf 11677958190) (lf 891803995751956616) (lf 891803995751956616)) (lf 129204361732267) (lf 13893189830) (lf 13946297028757492023354)) (node (node (lf 46731190542357) (lf 13825441870) (lf 46731190542357) (lf 46731190542357)) (lf 63225610018867) (lf 53332287332377) (lf 3277107)) (node (lf 103914654638235) (lf 101717107875993) (lf 15101272225) (lf 3375473)) (node (lf 106113677893777) (lf 614467) (lf 132507057873101) (lf 95667980976156))) (node (node (node (lf 112710479126669) (lf 105565599039546) (lf 112710479126669) (lf 112710479126669)) (lf 12685025453) (lf 63227757764691) (lf 3162371)) (node (node (lf 100615985504407) (lf 131956025983066) (lf 100615985504407) (lf 100615985504407)) (lf 4094074901) (lf 136904298930377) (lf 3547567)) (node (lf 1302559) (lf 4094124059) (lf 2007269) (lf 3187075)) (node (lf 1417385) (lf 13893181639) (lf 64329148424243) (lf 10469998620))) (node (node (node (lf 11745239183) (lf 117660629778496) (lf 11745239183) (lf 11745239183)) (lf 96768768688294) (lf 7852499029) (lf 3457297)) (node (node (lf 119307280490633) (lf 16107044965) (lf 119307280490633) (lf 119307280490633)) (lf 1396146124410372118) (lf 120960977551514) (lf 3277139)) (node (lf 18144022470673) (lf 35738221977629) (lf 66527500755017) (lf 117657408552976)) (node (lf 11745435815) (lf 15638012103) (lf 66528305913909) (lf 133051511095326))) (node (node (node (lf 6493974569610265067656) (lf 15435874371) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 132503030849709) (lf 1540278906820018198) (lf 3227941)) (node (node (lf 32437673615371) (lf 133057014022256) (lf 32437673615371) (lf 32437673615371)) (lf 35737953558553) (lf 123709890977949) (lf 3162467)) (node (lf 53328528744465) (lf 1581121) (lf 9150666052578913616040) (lf 105563317338136)) (node (lf 7046897705) (lf 1679437) (lf 136905641238745) (lf 1015843))))) (node (node (node (node (node (lf 1161964990027153418) (lf 113261375242286) (lf 1161964990027153418) (lf 1161964990027153418)) (lf 11879653513) (lf 14832738507) (lf 1121530463204868280)) (node (node (lf 792721505079361672) (lf 1015875) (lf 792721505079361672) (lf 792721505079361672)) (lf 132504104607919) (lf 118761685827734) (lf 3211559)) (node (node (lf 120407194837147) (lf 16644014200) (lf 120407194837147) (lf 120407194837147)) (lf 35737953542169) (lf 1008927827197329612) (lf 3424615)) (node (lf 106113677910173) (lf 1441187618913386528) (lf 130307900137643) (lf 123155503644696))) (node (node (node (lf 11342651529) (lf 117659958689846) (lf 11342651529) (lf 11342651529)) (lf 128655344107691) (lf 6510207053) (lf 8389369917)) (node (node (lf 1237015) (lf 126458199326806) (lf 1237015) (lf 1237015)) (lf 133603213631667) (lf 136903762043093) (lf 3473719)) (node (lf 121506572230797) (lf 106115288604825) (lf 133606435250403) (lf 3178869)) (node (lf 123708011454609) (lf 1679561) (lf 1974385) (lf 113260167282716))) (node (node (node (lf 1171471) (lf 123157785346106) (lf 1171471) (lf 1171471)) (lf 15906218125) (lf 133605361377491) (lf 3285391)) (node (node (lf 12282224791) (lf 15369764960) (lf 12282224791) (lf 12282224791)) (lf 16443154611) (lf 1794139) (lf 3342661)) (node (lf 1288047087694561294) (lf 103916399648923) (lf 1612345848116068390) (lf 3506557)) (node (lf 1876149) (lf 14430101703) (lf 134156727894226) (lf 105563719991326))) (node (node (node (lf 11745353871) (lf 126456722931776) (lf 11745353871) (lf 11745353871)) (lf 35737416622125) (lf 14832836821) (lf 3326235)) (node (node (lf 7969714099905612644488) (lf 1015909) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 828762948696850582) (lf 68725987057755) (lf 3473751)) (node (lf 53328528793625) (lf 95509714816837451367415836) (lf 108807751488355205353373736) (lf 128652524994576)) (node (lf 12282355879) (lf 1044953874296258696) (lf 1117027413064843444) (lf 12482723875)))) (node (node (node (node (lf 1630345) (lf 11677769774) (lf 1630345) (lf 1630345)) (lf 15637749897) (lf 14832738445) (lf 1024059)) (node (node (lf 1812127763) (lf 13825253454) (lf 1812127763) (lf 1812127763)) (lf 106114751733905) (lf 66526426882133) (lf 3309867)) (node (lf 119857371906203) (lf 66524816023577) (lf 1008927826794610844) (lf 3178857)) (node (lf 123705863954585) (lf 12953559217) (lf 129758144315562) (lf 128653061865496))) (node (node (node (lf 110512261177481) (lf 15369420854) (lf 110512261177481) (lf 110512261177481)) (lf 3020251149) (lf 7584096335) (lf 2040049)) (node (node (lf 47830836387863) (lf 136353804124246) (lf 47830836387863) (lf 47830836387863)) (lf 1482805) (lf 123709622509721) (lf 3350935)) (node (lf 121506572181645) (lf 9150449853405433594008) (lf 827491) (lf 3375481)) (node (lf 352291) (lf 1876173) (lf 132507057856689) (lf 10469810204))) (node (node (node (lf 43433863553039) (lf 128655343566906) (lf 43433863553039) (lf 43433863553039)) (lf 11142049619144025096206) (lf 1744981) (lf 3449251)) (node (node (lf 1253401) (lf 133055940280416) (lf 1253401) (lf 1253401)) (lf 12685058197) (lf 12765561280206010400794) (lf 3342667)) (node (lf 720663361889681550) (lf 103366643826842) (lf 128108608413863) (lf 86871082516496)) (node (lf 56628003282983) (lf 598087) (lf 133605831098546) (lf 119857371365406))) (node (node (node (lf 1187857) (lf 136352327729216) (lf 1187857) (lf 1187857)) (lf 35737416622097) (lf 14832803989) (lf 3408159)) (node (node (lf 7969822190145161560200) (lf 133056342933606) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 101167352037526) (lf 53332555767837) (lf 3244381)) (node (lf 18143888220177) (lf 103916399665309) (lf 136904835915977) (lf 9664692240)) (node (lf 1035927981531660455) (lf 129206509478091) (lf 66528305946681) (lf 14362001443)))) (node (node (node (node (lf 1368215) (lf 131953073193006) (lf 1368215) (lf 1368215)) (lf 58827026571307) (lf 5302181903) (lf 876635)) (node (node (lf 5570256915) (lf 131955220676686) (lf 5570256915) (lf 5570256915)) (lf 8855234388183685070992) (lf 66526426882121) (lf 3457327)) (node (lf 85837127663781805736280084) (lf 106115288719529) (lf 1585320401323098144) (lf 3244397)) (node (lf 88521223381137) (lf 12953460897) (lf 68727060930605) (lf 10201563160))) (node (node (node (lf 5033385995) (lf 133053121708086) (lf 5033385995) (lf 5033385995)) (lf 12684992683) (lf 7584096329) (lf 1974465)) (node (node (lf 47832446984211) (lf 15369715802) (lf 47832446984211) (lf 47832446984211)) (lf 4094107701) (lf 136904298930389) (lf 3473729)) (node (lf 8117414157133615939732) (lf 1531963) (lf 1876195) (lf 3506553)) (node (lf 434217) (lf 12027736546106405347394) (lf 1990771) (lf 131951865233436))) (node (node (node (lf 43433863667727) (lf 12483264570) (lf 43433863667727) (lf 43433863667727)) (lf 1360112928808026126) (lf 5704933397) (lf 3383707)) (node (node (lf 84122774184073) (lf 15436914790) (lf 84122774184073) (lf 84122774184073)) (lf 1396146674501828646) (lf 120410684874907) (lf 3490127)) (node (lf 87421510402190) (lf 35738222026781) (lf 127008761233574) (lf 105562780467216)) (node (lf 10847144907794660253730) (lf 7047159881) (lf 66528306159669) (lf 126454441230366))) (node (node (node (lf 97316511015053) (lf 14630469699) (lf 97316511015053) (lf 97316511015053)) (lf 62126769446929) (lf 1540279456911474758) (lf 3522847)) (node (node (lf 32437673631771) (lf 133056611369066) (lf 32437673631771) (lf 32437673631771)) (lf 31339772813337) (lf 105181121517887267174711324) (lf 3490145)) (node (lf 53328528777233) (lf 864795044787683500) (lf 9150666052579048063144) (lf 95667712540696)) (node (lf 3825606697) (lf 128656686547147) (lf 1693419988130136120) (lf 16107044899)))) (node (node (node (node (lf 1188989886728962057) (lf 102266795671606) (lf 1188989886728962057) (lf 1188989886728962057)) (lf 129205167038635) (lf 113813011087502) (lf 8389566573)) (node (node (lf 99516339658901) (lf 119861129461846) (lf 99516339658901) (lf 99516339658901)) (lf 92487031319405306755432466) (lf 66526963769417) (lf 3309875)) (node (lf 86322065875085) (lf 136901614297257) (lf 123709823844512) (lf 3441009)) (node (lf 123705863938193) (lf 680003) (lf 132507057873069) (lf 100066027552796))) (node (node (node (lf 112711552868493) (lf 12482797626) (lf 112711552868493) (lf 112711552868493)) (lf 11879686285) (lf 102158438020455122562727954) (lf 3187075)) (node (node (lf 118208171548823) (lf 133055537627226) (lf 118208171548823) (lf 118208171548823)) (lf 7852236853) (lf 123709622395033) (lf 3178821)) (node (lf 17044242358287) (lf 3959840811) (lf 1892455) (lf 3219847)) (node (lf 1482921) (lf 127008023060679) (lf 7718330419) (lf 10603487262))) (node (node (node (lf 13892722831) (lf 119859653066816) (lf 13892722831) (lf 13892722831)) (lf 96768768688270) (lf 14564368595) (lf 3424537)) (node (node (lf 119309428007061) (lf 16108003440) (lf 119309428007061) (lf 119309428007061)) (lf 101717107957927) (lf 120410617757850) (lf 3293523)) (node (lf 35736342749213) (lf 68723839311925) (lf 66527500754985) (lf 119856431841296)) (node (lf 127005338443943) (lf 13490512009) (lf 112434676543674628493180980) (lf 136350046027806))) (node (node (node (lf 720655664502898824) (lf 15704342595) (lf 720655664502898824) (lf 720655664502898824)) (lf 106114751783081) (lf 118211661586583) (lf 3260709)) (node (node (lf 50029859659787) (lf 136355548954736) (lf 50029859659787) (lf 50029859659787)) (lf 66524816023607) (lf 121510733455517) (lf 3260771)) (node (lf 53330676293657) (lf 35738222010417) (lf 1925227) (lf 10201096216)) (node (lf 11879653543) (lf 630859) (lf 16712016089) (lf 100067235512366))))) (node (node (node (node (node (lf 1171593) (lf 117659421818926) (lf 1171593) (lf 1171593)) (lf 15637815465) (lf 15906480331) (lf 1024115)) (node (node (lf 1543675923) (lf 117661569302606) (lf 1543675923) (lf 1543675923)) (lf 132503030849681) (lf 118211594469526) (lf 3309863)) (node (lf 120409073885339) (lf 66524816023605) (lf 1008927827197329564) (lf 3457383)) (node (lf 123705863954589) (lf 1441187618644951072) (lf 129207851638955) (lf 10201374744))) (node (node (node (lf 13490135177) (lf 119858981978166) (lf 13490135177) (lf 13490135177)) (lf 1417261) (lf 7583948877) (lf 68727329366077)) (node (node (lf 17044108140563) (lf 128657222615126) (lf 17044108140563) (lf 17044108140563)) (lf 102266796671155) (lf 119311441764505) (lf 3506487)) (node (lf 121508719730843) (lf 136902151184537) (lf 128658297356515) (lf 3277173)) (node (lf 8265006124671624773784) (lf 1745097) (lf 7584161841) (lf 117658213859356))) (node (node (node (lf 17043571204107) (lf 12483076154) (lf 17043571204107) (lf 17043571204107)) (lf 8707709976289488486540) (lf 119861130461395) (lf 3293443)) (node (node (lf 14429708439) (lf 126458870415456) (lf 14429708439) (lf 14429708439)) (lf 12685090997) (lf 6241869907) (lf 3162439)) (node (lf 1288046537603203086) (lf 103916399583387) (lf 1612345298024710182) (lf 3383707)) (node (lf 125356406571176) (lf 15503843527) (lf 134156727894194) (lf 10603749406))) (node (node (node (lf 13892837519) (lf 128655746220096) (lf 13892837519) (lf 13892837519)) (lf 62125695688749) (lf 16443449557) (lf 3391773)) (node (node (lf 7969822190145161576596) (lf 1876092) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 101167352135846) (lf 53332555816989) (lf 3490135)) (node (lf 35736342749201) (lf 106115557187765) (lf 136905372803303) (lf 131951059927056)) (node (lf 127005875364007) (lf 1663051) (lf 2039929) (lf 12885426211)))) (node (node (node (node (lf 1237135) (lf 15369355310) (lf 1237135) (lf 1237135)) (lf 8560118009301034123400) (lf 15906480269) (lf 942187)) (node (node (lf 3422740499) (lf 15369617486) (lf 3422740499) (lf 3422740499)) (lf 132503030800529) (lf 53332287348809) (lf 3326251)) (node (lf 119859250970779) (lf 106115288719541) (lf 1843297) (lf 3211625)) (node (lf 106113677910161) (lf 12953559201) (lf 129207784521898) (lf 131951596797976))) (node (node (node (lf 1812062219) (lf 126456051843126) (lf 1812062219) (lf 1812062219)) (lf 4094042157) (lf 6510206993) (lf 2040033)) (node (node (lf 47832447000599) (lf 14362312790) (lf 47832447000599) (lf 47832447000599)) (lf 3825639475) (lf 136903762043081) (lf 3375425)) (node (lf 121508719730837) (lf 9150418326558640242840) (lf 860261) (lf 3424633)) (node (lf 417827) (lf 125358554317000) (lf 16175177905) (lf 15369207836))) (node (node (node (lf 25840603750411) (lf 131953878499386) (lf 25840603750411) (lf 25840603750411)) (lf 1360113478899417126) (lf 5973385299) (lf 3482023)) (node (node (lf 48930482233367) (lf 136354475212896) (lf 48930482233367) (lf 48930482233367)) (lf 16443220149) (lf 121510733439179) (lf 3359055)) (node (lf 87971601793174) (lf 103366643761306) (lf 127558852821190) (lf 95667175669776)) (node (lf 56628540153895) (lf 7047028807) (lf 2007157) (lf 123155906297886))) (node (node (node (lf 2214731791) (lf 12885917760) (lf 2214731791) (lf 2214731791)) (lf 62126769446959) (lf 16443416725) (lf 3440927)) (node (node (lf 1269787) (lf 136354877866086) (lf 1269787) (lf 1269787)) (lf 100617260679318) (lf 68725987057741) (lf 3318163)) (node (lf 35736342732825) (lf 103916399599773) (lf 136904835915945) (lf 85772107743256)) (node (lf 1384489) (lf 129207314784459) (lf 66527500640313) (lf 14630469667)))) (node (node (node (node (lf 1630359) (lf 133052584837166) (lf 1630359) (lf 1630359)) (lf 90068884532266470469812234) (lf 43435743043599) (lf 876603)) (node (node (lf 5570453523) (lf 133054732320846) (lf 5570453523) (lf 5570453523)) (lf 8855301943827363070096) (lf 66526426882073) (lf 3506479)) (node (lf 85837127663781805736280076) (lf 106115288719513) (lf 15101305049) (lf 3309933)) (node (lf 106113677893785) (lf 869298094524989600) (lf 110016382146554406048989228) (lf 86871887822876))) (node (node (node (lf 5033517067) (lf 136351656640566) (lf 5033517067) (lf 5033517067)) (lf 11611234445) (lf 7584096273) (lf 1843393)) (node (node (lf 47832447049751) (lf 126458467762266) (lf 47832447049751) (lf 47832447049751)) (lf 3825639445) (lf 123709622493337) (lf 3506497)) (node (lf 8117414157133615939724) (lf 4094124083) (lf 1908965) (lf 3539321)) (node (lf 434221) (lf 118211393167559) (lf 7852679251) (lf 133051376877596))) (node (node (node (lf 9961593105863934074890) (lf 12885450816) (lf 9961593105863934074890) (lf 9961593105863934074890)) (lf 97318524477583) (lf 7852466261) (lf 3211529)) (node (node (lf 101715094462613) (lf 15704342629) (lf 101715094462613) (lf 101715094462613)) (lf 1396146674501828630) (lf 120960977617098) (lf 3539279)) (node (lf 1318945) (lf 68723839311931) (lf 1908841) (lf 9664225296)) (node (lf 10847144912192706764834) (lf 7047028745) (lf 68727597867093) (lf 128653464518686))) (node (node (node (lf 97316511015049) (lf 15033172035) (lf 97316511015049) (lf 97316511015049)) (lf 106114751783085) (lf 1540279456911474710) (lf 3178789)) (node (node (lf 50029859676187) (lf 136355146301546) (lf 50029859676187) (lf 50029859676187)) (lf 66524279136309) (lf 123709890978005) (lf 3514795)) (node (lf 53330676293661) (lf 851282596235411612) (lf 8855486620552901755048) (lf 100065759117336)) (node (lf 3288670217) (lf 128657491853515) (lf 1693419987324829752) (lf 16241279011)))) (node (node (node (node (lf 10268844169) (lf 105565330604086) (lf 10268844169) (lf 10268844169)) (lf 129205167055019) (lf 13893189774) (lf 8389566557)) (node (node (lf 117108525703317) (lf 123159664394326) (lf 117108525703317) (lf 117108525703317)) (lf 102816619602099) (lf 53332287234073) (lf 3326259)) (node (lf 103914386186389) (lf 136901614297241) (lf 1859683) (lf 3457393)) (node (lf 123708011454621) (lf 811075) (lf 130307900154029) (lf 102265050841116))) (node (node (node (lf 112711552966797) (lf 113262180548666) (lf 112711552966797) (lf 112711552966797)) (lf 15906250925) (lf 120410953392339) (lf 3195139)) (node (node (lf 12282175639) (lf 136354072559706) (lf 12282175639) (lf 12282175639)) (lf 12416622771) (lf 136903761928345) (lf 3227973)) (node (lf 10551681742394114621454) (lf 3959840795) (lf 57731273252903) (lf 3375485)) (node (lf 1876137) (lf 14430052551) (lf 7718199347) (lf 95668115193886))) (node (node (node (lf 96217938927759) (lf 123158187999296) (lf 96217938927759) (lf 96217938927759)) (lf 96768768655502) (lf 14832804051) (lf 3490073)) (node (node (lf 119309428072601) (lf 16242221170) (lf 119309428072601) (lf 119309428072601)) (lf 101717107957911) (lf 1810525) (lf 3342675)) (node (lf 53328528793629) (lf 35738221912093) (lf 66528037642281) (lf 123154966773776)) (node (lf 12282306727) (lf 15638143177) (lf 136905641320661) (lf 10604216350))) (node (node (node (lf 792713258540826760) (lf 16107044931) (lf 792713258540826760) (lf 792713258540826760)) (lf 97318524493969) (lf 118761685926086) (lf 3309861)) (node (node (lf 50031738740763) (lf 16107143280) (lf 50031738740763) (lf 50031738740763)) (lf 31339772715033) (lf 121510733389981) (lf 3309923)) (node (lf 53330676293649) (lf 35737953509409) (lf 7315742763) (lf 113259898847256)) (node (lf 12416524455) (lf 761933) (lf 16712016057) (lf 102266258800686))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x202a483c44508fd 0x1662484c75f04e2 0x20022ccc4010a62 0x1d52485c27104ea) (w 0x242e485874f04de 0x233c486c42d1131 0x124128490f91fa 0x1c0e3a387029223)) (q (w 0x1d1c33549138d5e 0x50448ac6af0cd7 0x24663988692922f 0x1564467491b8e0a) (w 0x1d1c357491d918e 0x3fe07f8140923f 0x1ae2490c063083d 0x1cc433746b98ca6))) (q (q (w 0x194435b49238e0a 0xd32492c673070e 0x1cc4397492781de 0x1c72495c6b31253) (w 0x1082496c72f0e62 0x14942a7492f801e 0x24ce25883ae9263 0x1cb249ac7470d21)) (q (w 0x1cc437949378cd6 0x17c249dc72f1273 0x19ac378493d8ab2 0x25063a3872c927f) (w 0x250e326872f0be9 0x1cb24a2c7470de1 0x10dc3a649478e06 0x1b0c377867e9293)))) (q (q (q (w 0x25361d1894b8372 0xe1a4a7c7310d65 0x1c1a4a8c5f51256 0x247c34849538c9e) (w 0x25064a086a092ab 0x106a4abc3f109ad 0xf0c20d49598762 0x2576100857a92b7)) (q (w 0x107a4afc44509ad 0x194c33a496187da 0x259602e842092c7 0x93a4b3c21f04c1) (w 0x44210496983a2 0x25b6077834e92d7 0xe1a4b7c2a50695 0x139c3da497184de))) (q (q (w 0x1c8433849739176 0x2dc07f49758d2a 0x25de1d8842081ff 0x25e63df821f0f85) (w 0x25da4bdc0610841 0x1864458497d808a 0x2606060848492ff 0x260e30a86171085)) (q (w 0x7842a9820b05cd 0x5ac0b3875e930b 0x26260f48552930f 0x5524c5c19102a5) (w 0xbf416a498d8192 0x26461ab8380931f 0x16a24c9c2cb0bc9 0x26562fb892d925a))))) (q (q (q (q (w 0x249a4cbc9750285 0x19c41c1814306a6 0x1a5432a864f0d5e 0x2ac0a246558d22) (w 0xafc153469182ca 0x26661c98152924f 0x1eca4cdc19302a5 0x26763d487a507e2)) (q (w 0x5124cfc1e70aa1 0x54a4d0c385122a 0x1bdc37a49a3817a 0x1b4a4d3c6b7134b) (w 0x1bdc36a46d38e42 0x193632686a28dab 0x26a63a087430d61 0x2152375c7470dd5))) (q (q (w 0x1b124d5c8430c16 0x26b634083a30c96 0x1a52499c4a71265 0x1ad412986958c9e) (w 0x26c63a386a0935f 0x1aba4d9c92b0be9 0x26de16c89b59362 0xb644dcc6510d4d)) (q (w 0x1cc437149bb8ce6 0x11e44dfc66f137b 0x270e3a386e09383 0x193433749c58e5a) (w 0x19cc4dc82da938f 0x272e34982529393 0x94c329c6530d31 0x27364de86d08d33)))) (q (q (q (w 0x216c41282fd1159 0x27460f382ee939f 0x20a44128491106d 0x27564e186f093a7) (w 0x19ca3a0c7430e81 0x247c37046518ca2 0x217c17e88ce8ce7 0x9dc0e3491f9052)) (q (w 0x2766473881b13af 0x19f414e86450d35 0x276413e881a8c8b 0x276e45181c693b3) (w 0x71a4eec6bd0745 0x192c34049df91ce 0xadc4a5464b8372 0x14ec2e342b78746))) (q (q (w 0xe124a5c5350d03 0x4240aa49e1934e 0x279610f825a93c7 0x5524f3c21f0b19) (w 0x14942c549e980d6 0x27b64d7838493d7 0x4fa367c7470d9d 0x159c47f413f938e)) (q (w 0xf0c210456791e2 0x27c6369867093df 0x27ce0ee856b0aa5 0x1a8a4fac9530dc9) (w 0x4bc05149199232 0x512097c2cd08da 0x186445c446d9382 0x154a4c1c983109a)))))) (q (q (q (q (q (w 0x79c13049f783ce 0x1f6c15287c293f3 0x27ee3ef86070c1a 0x27f61ab83550f75) (w 0x18cc436855910d1 0xd8c40d49ff8c5e 0xd8c47c4a018f36 0x15642a24a038f66)) (q (w 0x281e4928144940b 0x1712504c2c30145 0x512505c5350a76 0xd2a506c25312ea) (w 0x1c7a507c367053e 0x124440c471f8c9e 0x13a44584a11900e 0xf92274c7ab11a2))) (q (q (w 0x90c2c64a138ad2 0xf1c2104a15846a 0xcc40de832c942f 0x6ec0e0832e865b) (w 0xcc61368386865f 0xf9c50cc43909b9 0x28761e284209437 0xf1450fc0690841)) (q (w 0x288e0c0814e9443 0x10fc2404a25817a 0x6ec0e0832a944f 0x209c0e888b69453) (w 0x28b649984809457 0x844517c2990695 0x28ce1e284229463 0x17da51ac20b07c9)))) (q (q (q (w 0x5c2104a378e5a 0xafc163834c9473 0x28f648c82549477 0x1433b873b0c75) (w 0x1643ae4a3f8372 0x12842fa4a418212 0x29164a085f49487 0x219a523c4690145)) (q (w 0xe12524c8f705fa 0x12525c25112aa 0x108231dc63d0c76 0x28e40aa463d8032) (w 0xb644a085f6949b 0x89611982249283 0x1432527c63d04c1 0xd4c1c14a5188be))) (q (q (w 0xbec17e879294a7 0x1ff417e880094ab 0x296608484d894af 0x17d2240c3b10901) (w 0xfc42c44a5b8606 0x290e1818a4294bb 0x14a252fc1d10a8d 0x19c0a945298a6a)) (q (w 0x193e32786a494c3 0x247c181818b0f09 0x108a531c8cf05a6 0x299e4458a6587e2) (w 0x222c534c3f1083d 0x29b621888ca94d7 0xe1a537c4370eb1 0x10dc44a4a7185fa))))) (q (q (q (q (w 0x29d62ac85f694e7 0x1e3a53bc21f04b9 0xbf43e24a79886e 0x29f64da82d694f7) (w 0x4fc16b4a7f8706 0x97209fc3030156 0x972540c2350476 0x193c3834a8383fa)) (q (w 0x2a16146807a8c9f 0x1a8e351894f0705 0x1b624a7c1d105a9 0x2a1e35e86d98e76) (w 0x1372544c5cf0be9 0x155c2fb4a8b87e2 0x2a3e529834c951b 0x9bc40a826d0ecd))) (q (q (w 0xc0c4364a918492 0x2a5600a81549527 0x13721dbc3b70909 0x1cc43824a97888a) (w 0x2a6627c84da8e0b 0x135a54dc4f9075d 0xd643d04a9d89f2 0x2a7e00c848686b3)) (q (w 0x11941d74aa1802a 0x2a9603388589547 0x1d52553c0190909 0xf642414aa98862) (w 0x2ab655488689557 0xeba557c1c1052d 0x121a558c4a30952 0x13542414ab3878a)))) (q (q (q (w 0x2ade48c824e956b 0xcca25dc4bb075d 0x117c1d74ab98376 0x2af627b8a9a9577) (w 0x107255fc29906a1 0x193c16c4ac187d6 0x173c2f94ac38a8a 0x1076007841c958b)) (q (w 0x171a563c2cf0bc9 0xa941774ac98a3e 0x2b3615283509597 0x1e2a567c369069d) (w 0x14d42934ad183a2 0x6fc01683ae8a4f 0x2b4e4f08514805b 0x141e28383ab0a11))) (q (q (w 0x2602284c4450905 0x11ac2e249819266 0x2b5e22184d915ab 0x201456cc3f10835) (w 0xec429288110766 0x3bc27d84d895b7 0x19bc1c181411402 0x124c28a4add8d66)) (q (w 0x2aae555848695bf 0xb5c570c9b5070d 0x200440c8a5715c7 0x19140dc4ae58ffa) (w 0x2b9e15985b90c8b 0x2ba60a089bf08ed 0x2bae26e840509b1 0x1732576c0ad0281))))))) (q (q (q (q (q (q (w 0xfd426b4aef854a 0xb5c4e3814495e3 0x2bd61b1838295e7 0xd324d9c9b30705) (w 0x12dc1d74af78212 0x12d425d44b7897a 0xb14167834a8977 0x2b424989c095f3)) (q (w 0x10fc1f94afb95da 0x1c0404afd875e 0xf0c2434aff810a 0x2a0e54182609603) (w 0x25ea581c63706f1 0xa942e3497b8762 0x60c0818150960b 0x7ec1c34b0780c2))) (q (q (w 0x1abc40082730b52 0x115c4d64b098e36 0x200c58485150372 0x10cc378880d0fc2) (w 0x122c40349ad886a 0xfc408383a3152e 0x205c3ff88090d86 0x182c50086ef1026)) (q (w 0x19fc30486070c1a 0x2c244d681b90c56 0x20343f088031036 0x10d4219873f1002) (w 0x10b440286f10a2a 0x18ac15c8382935b 0x1cfe39f86af06ba 0x26b2584c10502a1)))) (q (q (q (w 0x1cfe400881b0e7e 0x182c40b84451011 0x16742bd49ad8c0e 0x2c2e2f185df038e) (w 0x1b9a586c42d1015 0x10bc3a749b99372 0x2c461a9834e961f 0x1452589c9c705ad)) (q (w 0x11da49cc6e31272 0x19d437081410996 0x1be437886bb0e8e 0x11dc4df81448997) (w 0x2c5621688148ceb 0x2dc4e0c9c10281 0x2c66305881a962f 0x1e6a58dc56b0aa1))) (q (q (w 0x5943ba4b1d82be 0x77c18d82ec963f 0x1b1636283a29643 0x38a591c60d1035) (w 0x2c740a04b25803e 0x1452593c0ef020e 0x2c7626f84fd163a 0x71c2d181e31635)) (q (w 0x2cae00c85509653 0x6ec5858b2d8a9e 0x14942e285e31652 0x147c2c74b0b8756) (w 0x18143168576965f 0x2cc61538927037a 0x15642a089470bed 0x25164a286a09667))))) (q (q (q (q (w 0x295c0b582d70a2a 0x202259ac7fd1002 0x18b458a4b379632 0x2ce4317880a9673) (w 0x2cee37b86e69673 0x202259ec60d0ffd 0x1ae457a4b3f8c16 0x295c3cd8b418df2)) (q (w 0x62c0c085151002 0x20125a1c14f02ae 0x1aec3544b45885a 0x11fc00b84828d53) (w 0x107c009841a968f 0x2d2e0d1851c9693 0x107655983c50839 0x2d12586cb0d1009))) (q (q (w 0x14525a6c8151692 0x5dc1788b419682 0x18c42bb88010c0a 0x1e6c40785a30376) (w 0x202a5a7c62d1036 0x17ac1c14b51969a 0x1c243a285410c56 0xecc37a86f70d6e)) (q (w 0x28040bb88050a2a 0x2d4431a88011692 0x202c40d879b0b22 0x202c4088b4f1032) (w 0x1d1605b87be8bd7 0x1ff459882d70212 0x1d1c178831f0d42 0x5dc2bb873f0c0a)))) (q (q (q (w 0x168c40081bb044e 0x203c3168631102a 0x1dd414c879b0b22 0x147c2f58a110926) (w 0x2d1c2e285c9100e 0x13dc232846b1016 0x137426b84df09fa 0x26ca2bbcb370756)) (q (w 0x41c3df8a0102d6 0x200452b82a70212 0x1a8659187fe8bd7 0x2c5431a85eb054a) (w 0x178c2ef88191422 0x57456e473f8b9e 0x1efc3cd8731016e 0x17cc08481070e5e))) (q (q (w 0x20043fe8a57054e 0x1cbc1528b3c8e5f 0x18cc31b88150ab2 0x206c403873f1016) (w 0x119c2ef8b471032 0x2b5c40285cf0bc6 0x16041f885c50b9a 0x15de4088b370aee)) (q (w 0x552397c0b91685 0xd24110473f802e 0x2c7459384d895bb 0x1d1c39886f10cde) (w 0x2dc23c86e10dc6 0x5c449c84788dc7 0x1cbc3cd8775015e 0x42426c84df09fa)))))) (q (q (q (q (q (w 0x1b8e3fe86e30f7e 0x15de4078b0b0aed 0xb9c49cc01505d1 0x2c6426b88089617) (w 0x15dc1d7840b080e 0x2dc0a04577901e 0x101c2cd8b4c963b 0x2c644048443075e)) (q (w 0x2c9e405880f0aee 0x10c43a74b318c5e 0x1dd25a6c1a31687 0x1cec35e4b4f8346) (w 0x148c35ec3a30df6 0x24f42a0842b0bae 0x1d1c37b872d0e12 0x156423a86e10dce))) (q (q (w 0x2d343ba442b8766 0x10ac24484970a3a 0x26b44038b49100a 0xfec203840b1036) (w 0x16d440687e11006 0x2c9c2bb84390afa 0x20445988819102a 0xebc2218b368857)) (q (w 0x15dc215880f0dcf 0x1ca2215cb270c66 0xe8c2ee86c30dde 0x26b62ac85408fc3) (w 0xbb2593c1a30e9d 0x26f423b4b4d8406 0xc541734b518de6 0x2d56110858e96a7)))) (q (q (q (w 0x167c2c78add09b5 0x110c1d784070816 0x1afc1d14add8a4a 0x2d5e1e385548d7f) (w 0x25762a7895d0aa9 0x17940de857b1655 0x20242218add0b8e 0x203c598895d1632)) (q (w 0x2b7621585250aee 0x2cc61e3896b0aa9 0xfcc5aa4b598a4a 0x2cb42b581c70546) (w 0x11842e38b590a4a 0x16742cd83af0886 0x14942bb880f15ba 0xc64176442b8856))) (q (q (w 0x2b7658f87be8aef 0x2d2258fcb451029 0x62c0a94b5587da 0x2d6e00f807c96b3) (w 0x2c3254ec3ef1539 0x1b0c1d14b5d9692 0x2d7e1f784d68d87 0x17142e682c50bc9)) (q (w 0x135c27c8b5c96c3 0xebc305880907de 0xe0a5aec815101e 0x206a5b1c30d02de) (w 0x295c1c14b5d96ba 0x14525b2c6b71596 0x15e42d94b6782be 0x1ffc37b8b6496d3))))) (q (q (q (q (w 0x1454060860d0dea 0x2d1c55084890986 0xd8c26f862d1032 0x13fc3cd81771036) (w 0x200426b84f91016 0x2c6440483ef0c6a 0x2d965ae880f075e 0x115421e8a870745)) (q (w 0x11d423c855b010e 0x19a43708541022a 0x1bdc35d87470e12 0xecc37a86f90de2) (w 0x2d2450888050a2a 0xd8c0bb8b65100e 0x18d43cd880b1002 0x137c27f84f91036))) (q (q (w 0x200c57584d701de 0x147c1fd85b5101a 0x18b440c83ef0b12 0xebc5ae8b191012) (w 0x21e408842b101e 0x13741fdc3491679 0xfc45a244558b1a 0x177c2e4881b08aa)) (q (w 0x18bc316880b102a 0x21c2158b191012 0x1b8605b82d68cd3 0x18343ff82a50ffa) (w 0x128c5a346f58532 0x2a1e1f985888e8f 0x2cf640889ad1029 0x2d162fb892b0705)))) (q (q (q (w 0x1a9452b86f50f7d 0x1ffc39082a50212 0xecc59e860d0e0e 0x206c26c8957100a) (w 0x2044319863709ee 0x1bd62e2851f0b92 0x2014383c3f11691 0x1ffc15286e296bb)) (q (w 0x1b8e40483b30c1a 0x202c508881b16ba 0x206404385c90dea 0x2c6440488110cd2) (w 0x2c9c28e4b5d900e 0x28044d94b278862 0x55c0ce8497061a 0x2c9c28e874f0eea))) (q (q (w 0x18dc40a88010862 0x8ec5b44b278c66 0xd2c08383790376 0x173430685870ffe) (w 0x21c215880f0dc6 0x204440d86691032 0x205458c88090c6a 0x2c9c4058a11085a)) (q (w 0x135c26c8957100a 0x2d742e785e308d6 0x20243348819010e 0x206a593c8071632) (w 0x255c40588050dc6 0x119c23285c90dea 0x20444038b270912 0x20243348819010e)))))))) (q (q (q (q (q (q (q (w 0x1d1c58646e39632 0x1bd640a80870dc6 0x1bd41f884551035 0x172458c88090856) (w 0x2ac30f8b3488ab 0x4243fe85eb0f7e 0x18343ff82a3054a 0x119449984d90eea)) (q (w 0xeac4078b470912 0x2d1a2f5c81b0532 0x18d42f546f588ca 0x19a440c85c908aa) (w 0x202437187471016 0x2d1a22ac0871632 0x1b8c22a85eb88ce 0x19c2104087810e))) (q (q (w 0x19a61b5834c88ab 0x8840dd857b1659 0xf1c1f984d90692 0xeac23585df12ba) (w 0x203c31985cd0b8a 0x1b8c3178b608dc7 0x27ac2928589101e 0x2b5a371c42b010e)) (q (w 0xfcc40d85cd07f6 0xfc459f43fb8756 0x27ac40d83fb161b 0x21c21585250b12) (w 0x2c7c3168b6087f7 0x202c1fd83af07da 0x14942c4880f0dc6 0x50a043c42b010e)))) (q (q (q (w 0xbec1c343fb8096 0x264e29d89928dc7 0x15d22f2c53b0bc9 0x14dc2b945758a6e) (w 0x15ee29b857a8ae7 0x16822d1c5390b45 0x14dc2bc45a18a72 0x27fe31b89fe8af3)) (q (w 0x1582563c46b158d 0x14cc2ee45618a5e 0xfa61cd83e88bbb 0x158a10bc1ad042d) (w 0x14bc2b245638a5e 0xa760d7829c8acb 0x165a0e9c1ab03a5 0xe7421e45978a62))) (q (q (w 0x75e0d581d6887b 0xed20eac1ab03a9 0x6c429043b58732 0x148e0d885228a43) (w 0x2b9a58cc0bf1641 0x191c00245338a66 0x192632480048c8f 0x1231fc63f0009)) (q (w 0x190c00246418c82 0x190e33b81b8800b 0x6e233bc6790371 0x19f40dc46798cf6) (w 0x6e633f81b88cf7 0x186a1d1c6c10745 0x1d0c333461b8e72 0x1976398865c8ccf))))) (q (q (q (q (w 0x197a32dc7210cb5 0x1aec330465f8dee 0x19f639d86fa8cc3 0x1a0a33fc73b0d8d) (w 0x1cec34446838e76 0x186e39d861a8d13 0x19da31fc73d0c7d 0x1cac32046778e7a)) (q (w 0x19e639586788c83 0x1bf235dc72b0d7d 0x1c6400246bf8e32 0x19ee38c867a800b) (w 0x1b721d1c7190745 0x1bbc32346c18dde 0x1b0e37786c28c8f 0x1a3a332c6ad0cc9))) (q (q (w 0x1ab434f468f8d5a 0x192635686488d3f 0x148a290c39f0a41 0x14b42904523873e) (w 0x148e29685228a43 0x2b1a295c5350a55 0x6bc299452d8a76 0x1ab60b28afa8a67)) (q (w 0x1502363c5391651 0x1b9c04346dd93ea 0x123436146e7901e 0x1bfc29146ef892a) (w 0x1dd40d180408def 0x122424b84110a3a 0x2cec083821d08ea 0x2cf430687090ffe)))) (q (q (q (w 0x136c319862f1032 0x162428f858d09f2 0x162456d881b07de 0x2cdc22283ef100e) (w 0x1b9c04384390856 0xf1c317895c8083 0xebc22183f30c66 0x1bee0f582a68dcf)) (q (w 0x257437ec3c9088d 0xeac1f786330c5e 0x1624043880f0dce 0x106020842b0a4a) (w 0xbba373c6091035 0xd541c147198022 0x1c86186838686ab 0x1cae2ad855d1299))) (q (q (w 0xd441a682350445 0x1ce6323869c8e63 0x1cee2fa89c508ed 0x204a39ec3eb1691) (w 0x10602086e78dce 0x11e43a1c9cd0831 0x2b524fac0a5008a 0x11842e64ac788be)) (q (w 0x27c40a14ad58b8e 0x2cc3244adb8832 0xd843254ae7828a 0x242c500838495f7) (w 0x6960d28b42963f 0x17da590c5cf1609 0x2b22593c3871256 0x2b45744ac98532)))))) (q (q (q (q (q (w 0x2d0e1e484869653 0x168a39dc0af0e75 0x2d962c78b5d8472 0x2942424b698b12) (w 0x26a64d4862a96d7 0x1cea5b6c0af08ed 0x1b0c388473b8606 0x2b40b0867496df)) (q (w 0x1b0c38b4b71892e 0x1c3c2b045978b2e 0x1640a947178cee 0x2dd6303881a96e7) (w 0x25324d1c18d1345 0x136a5bbc5950b26 0x2da25bcc3e701de 0x1c843ba4b7b87e2))) (q (q (w 0x67c0cc88011216 0x4e2390c19d02ae 0x4c2434b7d8142 0x2e060fd856096ff) (w 0xe0a5c1c0bd0905 0x1b0437f4b8582fa 0x2e1e18882e88d83 0x16225c4c52516c1)) (q (w 0xae42ee4b8b8a4a 0x121215cc5f10bee 0xef42a94b8d8186 0x74e0e98546971f) (w 0x11d423c80910879 0x10ac2b489308123 0x2e4e20383f49723 0x1b6c04383cb0745)))) (q (q (q (w 0x203423a80910872 0x21a5cac8171006 0x2e5e40783af0886 0x17d25ccc3c11261) (w 0x13d25c0c5f11702 0x162227ac6bb0dda 0x1f235dc59b07de 0x30456e46ed8812)) (q (w 0x32c5a14add818e 0x2e762228b469737 0x2e5a5cfc64b0e25 0x2e442b48b8b07de) (w 0x269c28a4b919262 0x205a5d1c3831743 0xa41074b7596ea 0x2e2c1e0842a974b))) (q (q (w 0xfbc1e08b96974f 0x168a5c8cb91174e 0x163c2158239074a 0x1552215c5251716) (w 0x2ea60f58ba78782 0xf042aa80111529 0x14941f784d5172e 0x2dd45c88b149757)) (q (w 0x2d4428a4b918dce 0x21c1d385e496a3 0x1724293858715f2 0x1ff25d6c2a515de) (w 0x1efc0af8bad162e 0x3bc08381090f36 0x20441d984d909ae 0x28445ba8b910d42))))) (q (q (q (q (w 0x264c58546a1900e 0x14b4083834c975b 0xe941d385c90a1a 0x204c3ff8087054a) (w 0x2ebe40d86090c1a 0x27d40a74bb18a1e 0x60c58749f582a2 0xa6459a49f593ea)) (q (w 0x161c3df8351016e 0xf9c31a8b6113ea 0xe9c286810709ba 0x204c3ff8087074a) (w 0x203c40d86090c1a 0x2ec43fe83b30a1e 0x204426f842d102a 0x2e443508819100e))) (q (q (w 0x1792350ca1116ea 0x161c2e389f5859e 0xa9426d834d06a2 0x1efc2798b66961f) (w 0x2cd608381090f36 0xe040ab82630105 0x295c2fa86210706 0x1cb437486b91002)) (q (w 0x1d3c01186351386 0x2e5c40a8045085e 0xf9c1f7842d0832 0x110c40c84db161e) (w 0x204c37286d316ea 0x18343ff8b350c12 0x11d44de86f31036 0x20441d986a10872)))) (q (q (q (w 0x2d9e50888071722 0x5ac3df80c5029d 0x2e5e0ab86351002 0x5f43df872f0ee9) (w 0x2e5c31a880102d6 0x1bcc26f85151036 0x13442168815137a 0x1a8421c847516ce)) (q (w 0x20645c888110766 0x1a8659b8a11100e 0x14945c58405150d 0x28461e484848e5f) (w 0xd441a782c10551 0x19ac3788b3496cf 0x121c05281411036 0x2e74244808707b2))) (q (q (w 0x41c3cd815f01de 0x111426c81090f7e 0x2dd459187ff0dce 0x16e416b46e78d42) (w 0x18d455f8ae4966b 0x29456e85b304c6 0xefc23f848707be 0x41c54b85870b02)) (q (w 0xe941d38b610a1a 0x2ebc3048813010e 0x1114287880f1036 0x2c8c3ff8b75162a) (w 0x21e59b86a10dce 0x1a861d584491539 0x1b9e04386331015 0x200255fc43908e9))))))) (q (q (q (q (q (q (w 0x28045b14add963e 0x5cc56e4ae58f36 0x1d3e3a7879b1002 0x20043a78ae5169d) (w 0x2c5610e85a295bb 0x2e22390c72115b9 0x2b76407842b099e 0x1dd439b86b915c9)) (q (w 0x2c7e24484bd0bee 0x2afa591c3df0a39 0x41c39684d91386 0x1dd41868b1f0bee) (w 0x156428e8489097a 0x2c8c5cc88110766 0x18343ff88071032 0x1b9c40088150082))) (q (q (w 0x181c40b86091026 0x202c40d860b1012 0x2fc0754b1f810e 0x20a591c2f114ae) (w 0x57413187bf00b2 0xac5918af50702 0x206c572874f0eea 0x28043cd85170082)) (q (w 0x16223a7c80109f6 0x133c3bac58f162a 0x1c0c59e851f16c2 0x20441d9874f0d5e) (w 0x20644078b1f15ba 0x204c3058809100e 0xe9430687ff0c12 0x181c40b8041074e)))) (q (q (q (w 0x2054043880b1036 0x8741a7474f8dce 0x18dc3a74a0186d2 0xb623a7c0871016) (w 0x1ff452b8bab0e8a 0x2e9c26a81c9161e 0x203c2158b890a4a 0x1bba215c3a71032)) (q (w 0x1bfc21c8475084e 0x2cf428f852316c2 0x203c21588110766 0x204c4038803101a) (w 0x202430687ff0c12 0x205c02083a70c16 0x270c4d8881b0c0e 0x1d3c39086af0e06))) (q (q (w 0x21c40586e7102a 0x175c49e442b9032 0x1bfc21386ef172a 0x20441d98b3d0a46) (w 0x1c0c494842b15ba 0x1c8435786b31386 0x201c40c8803101a 0x1824409860b1012)) (q (w 0x181c40b8041074e 0x2054043880b1036 0x1d3c0d2874f0dce 0x21c40586e7102a) (w 0x206c5ce8b3e834b 0x6945ba80410952 0xb9a043c0871016 0x28c07641a5854a))))) (q (q (q (q (w 0x13fc27e83ae8857 0x163c2058b5c8dcf 0x31c50847218b12 0x1d3e1df84848e8b) (w 0xaaa3ffc0190a9d 0x203617782ed057e 0xeba407c59b0b11 0x882252c4af094a)) (q (w 0x20462c4858f0b3e 0x284240ac56d0a9d 0x12e41d748198196 0x112426b44b9897e) (w 0x24f61ab8382897f 0xd2a52bc04300fd 0x12c5034add8552 0x21e59c808695cb))) (q (q (w 0x2c3e152821d0695 0x135a58ac0ab0281 0x121a58fc40b080e 0xa941a64b23814a) (w 0x178415185c8966f 0x1af635e85229673 0x2c2a59ec03900f5 0x19f43214b3f854a)) (q (w 0x106a5aec523169f 0xeac25f4b6387da 0x153a5bacb7b0e42 0xfac4ad4b918786) (w 0x2e5611c822092b7 0x2e5e1e2892f0909 0x2b9a5b6c49316d9 0x2dd2573c14301e6)))) (q (q (q (w 0x1b9c26d4b7587e2 0x203e1f6880e9733 0x150a49dc93b0a29 0xb5a0e7c55d039e) (w 0x2dc0a245bb8b76 0x204e30488129757 0x10725d7c4051545 0x154a20ec44507e2)) (q (w 0xfc44ac4bb18aae 0x2ece2ef85c492b3 0x17420f4bb58882 0x13025dcc3f1176f) (w 0x16ca260c3a50756 0x2c344024bbb8b22 0x2d24409881b010e 0x21e40d8087100a))) (q (q (w 0x1082402c2c1054d 0x101455d48138776 0x2c361e385529577 0x25725dec45d0895) (w 0x20525dfc54f07be 0xdc409848158772 0x2f0e1dc85289783 0x12fa5e2c0af05b1)) (q (w 0x12ee25d84ab09f2 0x54a25fc0ab15e5 0x81c2bd4bc78176 0x175c5bb4bc987be) (w 0x14944ae4b778bb2 0x97c0f485269797 0x31c0aa4bcd843e 0x2f462178822979f)))))) (q (q (q (q (q (w 0x20c25e9c3c50909 0x182c304882707e2 0x190c344821697ab 0x9bc12f87fc97af) (w 0x18644134bd984c6 0x13cc41c4bdb903a 0x10bc3a881830f3a 0x2f7e304883897bb)) (q (w 0x1d425f0c6071071 0x182c41c4be3886e 0x208a5f3c82717cb 0x116415b4be9885a) (w 0x4540fa82310806 0x2e40a94115822e 0x1d443e0877700b2 0x55c0bf816b02fa))) (q (q (w 0x18cc2188832822f 0x207408488268463 0x121215bc60d0c16 0x10c43a84403895a) (w 0x116603380591046 0x2fae419842d1051 0x2b4a5a0c4f31681 0x20da5f6c36309e6)) (q (w 0x2bd43168bef861a 0x1be413786b91066 0xd8c279851515a6 0x63c3bb879d103e) (w 0x20ca5f8c1890306 0x208a22cc63308b2 0x19c5e84bf38862 0x1643a884591052)))) (q (q (q (w 0x2f4610f835088b3 0x20e25fac5250b1d 0x108441142b7856e 0x20dc2508bf097ef) (w 0x1ff4419862d1072 0x55c22c825f17b2 0x6243bb818f103e 0x2fa44194bd984c6)) (q (w 0x29d653a882e97e3 0x63c4148be31065 0xadc0a886370c6a 0x10bc5fb4be388b2) (w 0x116415b8155002e 0xd8c186838897ef 0x1be441c88370d72 0x2f7441985150c5a))) (q (q (w 0x55c2108823085a 0x124c00b8be3103e 0x20945ec80b90eee 0x1e740aa8015018e) (w 0x5445fb87510306 0x2fca1c4c459056e 0x64441987510842 0x5c1c488290c66)) (q (w 0x116415b815102aa 0xe26306881c856f 0x1166250830d1745 0x19225d1c95504a1) (w 0xe0a5ecc0f901f6 0x190a5eec30706ba 0xeba5f1c26504d2 0x6e25f9c5030a02))))) (q (q (q (q (w 0x24820dcc26504d2 0xb041a84bf787da 0x18cc4194bf9869e 0x2ff6083834e97f7) (w 0x2ffe233845d0b89 0x20a2600c05b04bd 0x87c1a74c038c66 0x301e294858e980b)) (q (w 0x982604c52517fd 0x119454d4c0b8032 0x97c11282609537 0x11b6056846c844b) (w 0x3036081818702a1 0x28da607c06b0841 0xa8c1a54a379386 0x162c20383f29823))) (q (q (w 0x150a60ac58f1827 0x20b40e349139226 0x9bc2ac8b26982f 0x17dc4a38544964f) (w 0x2e2c2928b64928f 0x2cb41ef83ae96cb 0x171a604c5251812 0x121260cc2a30bc2)) (q (w 0x96a60dc1530026 0x4412d4c1d83ba 0xc9460b4c1f84ba 0xa944664c218642) (w 0x308e3068607108a 0xbec48f84b30f09 0x309e0ba8796984b 0x1212614c3c512c9)))) (q (q (q (w 0x7244a04c2b802a 0x30b62a785550aae 0xde2617c63510bd 0x30ce11d8c318582) (w 0x12124dbc9b7070d 0xb141534c35977a 0x17ca61bc5cd0b8a 0x10c43af4c399252)) (q (w 0x30f622285cc9877 0x11142e282c50b99 0x31061158a3e987f 0x111461f82a70b99) (w 0x31160f382ec9887 0xd4c1ab834d1081 0x31260358a1c988f 0x54a4dbc2fb136d))) (q (q (w 0x30944144c4b818e 0x2acc22e8484984b 0x19c50b4c4d878a 0xd441b382a8989f) (w 0x2e542c44c51869e 0xf7c2a94b958b1e 0x31561de83ae98a7 0x26da62bc6890c85)) (q (w 0x2e4446a4c5984de 0x1b8a5c8c5350a6e 0x255412746e384de 0xf7c1ed848498b7) (w 0x1abc4d882d498bb 0x318639084da98bf 0x1552631c2430b45 0x292a632c0110026))))))))) (q (q (q (q (q (q (q (q (w 0x12242424c6786a6 0x31ae00b855498d3 0xbb2636c0c502a9 0x117c2244c6f818a) (w 0x31c60e888c68893 0x31ce130834905dd 0x101e2c584070b1d 0x31d641f84310ea5)) (q (w 0x217c63bc42d10b1 0x13402a874c98f3 0x1f24024875898f7 0x10b442f4c7b98f6) (w 0x31c6638882898fb 0x2dc4d04c7f885a 0x320e05b84769903 0x21a2642c03b0109))) (q (q (w 0x5a43aa4c8798f2 0x1f3a644c85f0f8a 0x32363e48c8b885a 0x223a54cc3ef1531) (w 0x10b444f4c8f885a 0x324e4a780869923 0x208a64ac103029d 0x10b44754c9797d6)) (q (w 0x326e27985149933 0x162a64ec0ab140d 0x32343ec4c9f8b3a 0x328e05b8af29943) (w 0x1f64652c42d0f91 0x32a62168886994f 0x9bc42c4cab9152 0x162c631834e995b)))) (q (q (q (w 0x1543e24c63880e 0x237c0e34caf90b2 0x275e13e89d69963 0xd42424c849038d) (w 0x1940a94cb38212 0x307a65bc0b9196b 0x1f4c0e38cb98432 0x32f63e981c69977)) (q (w 0x71a65fc4310e99 0x2b544c94cc190c6 0x18cc42f4cc38b8e 0x217c2178858998b) (w 0x37c0a94cc78eaa 0x24ec2fa4b839706 0xafc16e832a9993 0x14942aa4ccb83fe))) (q (q (w 0x21941d9885a999b 0x33462928550999f 0x96a669c2c70695 0x2dca66ac20303fe) (w 0x117c2234cd78312 0x336e01380e499b3 0x3376130821b0449 0x55266fc42f1135)) (q (w 0x2a041a74ce180ca 0xafc6694ce38432 0x80c0ff825899a7 0x29ce2178a7299cb) (w 0x339e3da84370e95 0x139e27284e70f75 0x54a674c1e504c1 0x10dc3a94ceb831a))))) (q (q (q (q (w 0x2ec5c14ced909e 0xf601e80849707 0x22ea677c42d0f49 0x33ce4448cf1885a) (w 0x33d63dc84a10edd 0x33de45f84a10f05 0x29b267ccc5d0af1 0xafc1774a6d8c6a)) (q (w 0x31de63b886899f7 0xfd267ec42d0ecd 0x338267fc4dd15d6 0x340e0848d01818e) (w 0xbba682c43711e5 0x4241a74d0783ca 0x342e54c8ab09a13 0x3436063801302a9))) (q (q (w 0x2302687c42d0efd 0x139e27387a909e6 0x208a688c42f1111 0x291c0714d138766) (w 0x291e05c802501d6 0x20a68ac4310efd 0x87c60a4d178052 0x346610f858e982b)) (q (w 0x30ee4458c3b1195 0x29ce5398cfd0eb1 0xe9c2854c3b9876 0x139c2744cfd874a) (w 0x346e0f4825e89d3 0x76c6004d1d98ca 0x348610c8cbd1a3f 0x3486690805b04b9)))) (q (q (q (w 0x76c691c05b04b1 0x317c1c04d2584fe 0x3c00a825e9a4f 0x6ec0e08cba9a53) (w 0x2af43e64cbb847e 0x34ae3e987df0c16 0x9bc696c5590b51 0xa2c1478cbc9a5f)) (q (w 0x34ce08384d89a63 0x180c10583df0af5 0x34d627287cc8c07 0x34de1ef83d91261) (w 0x1f3269cc56f0aa1 0x182c3ef4d3b8c16 0x82c1764d3d8f9a 0xeac37e8b609a7f))) (q (q (w 0xf1c3e98d4187e6 0x27ec1534d438a4a 0xebc22185c50bc6 0x1f4c1e08d4307de) (w 0x2b5c1d74d438a4a 0x350429287d307de 0x1f4c6a183490782 0x111a6a0c3c70a4a)) (q (w 0xf241e083af07de 0x1f4c6a085cd15aa 0x327c2bd4d418a4a 0x178c3638b2d0376) (w 0xebc2c584430b8a 0x1f4c6a084070782 0x15426a0cd3d0a4a 0x111c5b04d3f9a7e)))))) (q (q (q (q (q (w 0x97c1104d438a4a 0x2d9436385ad0546 0x31942c78b8b0472 0x350c2928ad50756) (w 0x1f4c1e48b2d0a9a 0x1b1a2a6cd410a4a 0xeac22185c50bc6 0x81c03f8cbe8b5b)) (q (w 0x1aec20787d90af6 0x319400685ad075e 0xf1c3e487d3165a 0x35042c78b8b0472) (w 0x1f7a2a6c54d0a4a 0x1cea2d6c7c30c1a 0xf042a646c7892e 0x1f243178c8a8a9b))) (q (q (w 0x15341e3862d0fb2 0x166c2b483ae8a9b 0x15ec1d28b648e77 0x7a4110473b8e76) (w 0x322a6a0cc191917 0x1cea645c5c70546 0x32f46a08c8b0bc6 0x8043e982390b0a)) (q (w 0x153449885250aaa 0xd3426a8d3a8473 0xb3c11c8b8b0442 0x1f4c2f18b610fbe) (w 0x7046a08c8b058a 0xb16292854d0aaa 0xb14124860d12f1 0x118422342c58fbe)))) (q (q (q (w 0x17ec1d783ef1856 0x171c56a85e50ada 0x8e45c587d30df6 0x8041628cbd043a) (w 0x153449885250aaa 0x118637d85548473 0x87423082390b99 0x155410082c5197a)) (q (w 0x8e62a689310a4a 0x7040f38cbb054d 0x14942a68460858b 0xbdc1808c5688c3) (w 0x94c16a8031042e 0x1c8c32986a9049e 0x1fc3a682710b52 0xcd415287c118ca))) (q (q (w 0xa6416287bf08c2 0xe9c1f185e50b8e 0x1f443de87dd0af6 0x8040e485570afa) (w 0x16442a689310aaa 0x8fc11381c10fb2 0x162c20385a3048a 0x34ea162c5250472)) (q (w 0xebc2ef85c50886 0x101c2a689310ada 0xb143e985250472 0x153449885ab0fbe) (w 0x8e629282390b16 0xb1624884970f09 0xb143c98493119d 0x227c2508780858b))))) (q (q (q (q (w 0x221a230c2c5115a 0x1e322a6c77f0926 0x25222efc8c90926 0x1f622fdc7d90506) (w 0xaac17346fb885a 0x1efe11c87da8e77 0x2526103820104bd 0xfde1d283f7083d)) (q (w 0x1d9258ac1591629 0x29e43a44c8b9a0a 0x149c0ee81c694f3 0x13642744cbb8a6a) (w 0x3c0a74d0589be 0x1f3a6a0c1511a77 0x261e4c3874d02fe 0x4da57cc21f15f1))) (q (q (w 0xa3460b4d438812 0x2740764d458512 0x352602a88229a8f 0x352e25c83231a8d) (w 0x308254dc4a91535 0x261c6444c21862e 0x335e05c8cd69913 0x3092683c0cb1a0d)) (q (w 0x282c5b04c2586f6 0x2fb60bb8bec96c3 0x352a523c1bd148d 0x14c45bb4d4b838a) (w 0x1cae297872a96ef 0x116225ac4b50975 0x196402b445982fa 0x57c3dd40578c82)))) (q (q (q (w 0x17942e344bb91a2 0x3c5bf465995aa 0x353e319884e9a9b 0x13626a8c3f11241) (w 0x14945954d5389be 0x10bc3b64b2b9262 0x1e926abc89b1aab 0x71a6acc74b085e)) (q (w 0x15126adc315061e 0x14e45434d5d8766 0x226c1d988f09abf 0x358e00782ec9ac3) (w 0x15ea6b2c1710f41 0x1daa6b3c551174e 0x10bc44c4d698862 0x224421688c69ad7))) (q (q (w 0x35be31b87ce9adb 0x35c647885591209 0x162a6b9c0bb029d 0x2e7c2b142218442) (w 0x35d60f28c6e973f 0x28e26bbc05f1315 0x101c2d14d7980d2 0x238c0e34d7b8b16)) (q (w 0x22ac2e888ae9afb 0x360610d825a9aff 0x283a6c1c40f0085 0xba2507c1c10446) (w 0xa946614d858186 0x36262818ab09b0f 0x225a6adc5351ab5 0x71a6c5c7690862))))))) (q (q (q (q (q (q (w 0x8441a54d8d8a6a 0x364614f81c69b1f 0x17ca355c67b0d55 0x87c60f4d938ab2) (w 0x365e0348a4e9b2b 0x19226ccc4450b89 0x136a6cdc0f301e2 0x2cec23d4d9d820e)) (q (w 0xa1c12e4d9f8766 0xd3c1b78d909b43 0x16c1304da386a2 0x369e00b82ec9b4b) (w 0xba249cc9390349 0x36a600a81df1b22 0x120c24383d91545 0xa641a9834a9547))) (q (q (w 0x36b61e485529b57 0x358a6d7c3b308f5 0x8ec12d4d638022 0x35ec11f858a9b63) (w 0x36d60f382e69b67 0x36426a9c4391aa5 0x36de17482ed03c2 0x1f6a6dcc5590a85)) (q (w 0x9f460e4dbb8c0e 0x36fe1d987c89b7b 0x182c3eb87070f99 0x32946e0c7df0c12) (w 0x329631a87d90f9e 0x18243ed82390fad 0x2bc4a04dc38c0e 0x36324a0c303092e)))) (q (q (q (w 0x36326e2ccd319aa 0x36da6e3c313063a 0x15442aa820b002e 0xd8c4f64dc983c2) (w 0x37363c481c69b97 0x19626e7c8d9038d 0x374618c83151b1a 0x208a6e9c88f038d)) (q (w 0x94a6eac89103a2 0x246c2a14dd79236 0x2dbe5b785649bb3 0x376e309860f1099) (w 0x377605b80ab0f01 0x1d22561c1d11585 0x21026efc17502e2 0x37863bc87c3015a))) (q (q (w 0x37743bb80ad1049 0x5840b2875e9bc7 0x379e46281c69bcb 0x283246ac8d5038d) (w 0x7444774de983a2 0x2a8c26c4deb906e 0x241a6f6c44515d6 0x2e721edc3db07be)) (q (w 0x136454b83db175e 0x15420c4def888a 0xb626f9c3b31be3 0xc46204df5816e) (w 0x23426fbc253049e 0x2adc16a4df98c1a 0x232430488d0956f 0x22c430588d09bf7))))) (q (q (q (q (w 0x338c0fe8de69bfb 0xd3c160825d04c2 0x7446934dff86a2 0x380642f8829123e) (w 0xe02489c9130701 0x380e13781d118b6 0x263c2a185cf1591 0x24a432687050be6)) (q (w 0x381614c898e9593 0x2c12703c445113d 0x281a704cd870bf2 0x232c42f826f02c6) (w 0x232a705c62d0c62 0x11b45998163185e 0xecc70588cf08c2 0x2994405888b00aa))) (q (q (w 0x227c3e7878512ce 0x2fc0078015002e 0xbc405280cb018a 0x232459f8e090a3e) (w 0x233430588b10c12 0x37e442288d10c0e 0xc3c5878dd09667 0x11845944c2f8716)) (q (w 0x10e4222815d113e 0x1e142e487ab0f9e 0xb2c07781070212 0x2b6a705ca3b0622) (w 0x227c0ae80550766 0x4244c087ab0f9e 0xf9c1f7836f01de 0x8742c6834b06a2)))) (q (q (q (w 0x382c1998de70b3a 0x202c0ef88c50c72 0x44532888b03ca 0x217c59982ef0032) (w 0x182c4588b3f185e 0x233430488c91846 0x37e442288d10c0e 0xd4426a8a149667)) (q (w 0x371c2e4821d0696 0x2cfc7048b330bf2 0x22c46fc88451846 0x232430388cd0c16) (w 0x1722599c8d10c12 0x285451484d50bf2 0x8741a583510716 0x285648a8b1c8bf3))) (q (q (w 0x1eac3e7815d15ea 0x308e07781070212 0x84440583531c05 0x308c1a88bd1069a) (w 0x232c42f8b9d113e 0x211431686310c02 0x233430588b11bf2 0x234430488c90c0e)) (q (w 0x371e1788b331052 0x18e4101820b0b65 0x28ec2c1838b1bce 0x2ccc2fc8351069a) (w 0x182c45886091192 0x23346618df9108a 0x264a2fcc8d10c0e 0x11145ce85c908ce)))))) (q (q (q (q (q (w 0x193e327854288cf 0x87c40581d11bea 0xe2c465834b0ab2 0x227c611885f0c6a) (w 0x17e408487cf08ce 0x371c4678cc30a3e 0x182c4588df9108a 0x18244648607119a)) (q (w 0xbc4599882911a2 0xecc0228a6688cf 0x194456181470762 0x307c35385591016) (w 0x18d41c882d71196 0x308c3e7885f016e 0x211407783490212 0x232430588b11bf2))) (q (q (w 0x2ccc41488d10c12 0x25022fcc29905e2 0xc94405878503a2 0x232c6f3821f0ab2) (w 0x18d41c58a01069e 0x18244648df9108a 0x299e599882911a2 0x1f3c535c05514d5)) (q (w 0x9b4022875f19ae 0x1a9434a824f04aa 0x87c40581d105aa 0x22c46fc88450422) (w 0x234430488c90c16 0xa641788b331052 0x2ee43af4dc788ce 0xf9c5974e0384da)))) (q (q (q (w 0xecc6f98547165f 0x254c3e78e031116 0x1d7c3528cd70da6 0x38040e8826d05aa) (w 0xd3c66a83531016 0x217c196832b1b8e 0x182c45885f914ce 0x2ccc41486091192)) (q (w 0x119c151829905e2 0x181c4668df9108a 0x6a2fcc8cf11a2 0x151c06080e10762) (w 0x171431a851f065a 0x17d42ac85cf1196 0x26c44a9872d0bee 0x202c64981d10d4a))) (q (q (w 0x3534550848912ce 0x17e444f8445173a 0x22c46fc8845119e 0x232430388cd0c16) (w 0x2ccc41488d10c12 0x6e233829905e2 0x1a541a78211049d 0xb5469386a506a6)) (q (w 0x3712196c1d104de 0x318c00885f99b62 0x202c10f8dff069e 0x2e7444f8c23065a) (w 0x18c430088cb10be 0x119c14c801b0c5a 0x22c46fc884505e2 0x232430388cd0c16))))) (q (q (q (q (w 0x2ccc41488d10c12 0x261c1318c808037 0x1941a9825b0f9e 0xd3c022801100b6) (w 0x28541c2432d9bfe 0x1f3c131836302ba 0x41c0848c1f0f56 0x259a196c32d01de)) (q (w 0x119e2228d4d1542 0xcb610f832d113e 0x1540528ab31115 0x1abc33581430282) (w 0x1f3c1b1815d0706 0x3bc08381090f56 0x320613185b294cf 0x1540b18a070b02))) (q (q (w 0x1e143e78b610c72 0x31c23284a51116 0x2bac1f880a50182 0x2a5c6f68def09b2) (w 0x11145ce8c2514ce 0x217c196880b118a 0xb62533c8d11052 0x1aa41298bab06fe)) (q (w 0x37cc36b865312c6 0x324e0e880b700aa 0x18b459d82c508f1 0x316416c88cb0d4e) (w 0x29405c878505f6 0x1b5c1368698858b 0x11402c84190ebe 0x35040ab82c502aa)))) (q (q (q (w 0x222c1d98c930f9e 0x74426e83e707e2 0x20a442f832d1016 0x23245998a67113e) (w 0x22c430388cd0c12 0x37e442288d10c16 0x316613783848d33 0x18b433588cb0d5e)) (q (w 0xd8c0ae80b70282 0x308c3d587cf123e 0x20a407781070212 0x1145354c2390be) (w 0x26f46d7888a94d7 0x514506866f1c06 0x2dc34c843903a2 0x299c44f8c2314d6))) (q (q (w 0x20a442f832d1016 0x211430388cd1666 0x22c430488c91bf2 0x1a9a649c8d10c16) (w 0x380c6fa888b1b3e 0x1a6421c81d106fe 0x217c196880b1846 0x299c44f8829016e)) (q (w 0x233430488c91666 0x234430588b10c0e 0xdfe6498df9108a 0x3ac445800f14c9) (w 0x11ec24483b10766 0x94c34989bd08ee 0x32243c2801f06fe 0x29ac649815702c6)))))))) (q (q (q (q (q (q (q (w 0x74400d87cf016e 0x227c61186990872 0x217c196880b14ce 0x233430488c91052) (w 0x182c4588b330c0e 0xdfe6fc884511a2 0x5543d580451b95 0x35040ab80b90302)) (q (w 0x324e05789b68d33 0x35040ab86990f0a 0xecc16281548d33 0x380c3af888b00b2) (w 0x35040ab869904da 0x299c44f8c2306fe 0x217c196880b03a2 0x182c4588df9108a))) (q (q (w 0x18244648607119a 0xb16599882911a2 0x202c48481d1156d 0xd3c14c8211043e) (w 0xe3c531818f069a 0x37e442281091a82 0x1824464860b1162 0x18c4599882911a2)) (q (w 0xcb616286351196 0x17c45b086ef1c0d 0x100430e8ad70dfe 0x150c2d4851f0a46) (w 0x24d449487050e36 0x21dc53582530d26 0x233430588b11186 0x234430488c90c0e)))) (q (q (q (w 0x233c31a88cb0ab2 0xcb43e782c50c62 0xdfe599882903a2 0x1bbc1a48c3d113d) (w 0x187437f858b0be2 0x147c29184010b22 0x1c1438d85430b52 0x21dc34989351252)) (q (w 0x22c46fc88451186 0x232430388cd0c16 0x232c2ac88d10c12 0x1a6631888cf0c6a) (w 0xdfc34c8a6b04a5 0x1824464860b1162 0xcb43e782c511a2 0xdfe599882903a2))) (q (q (w 0x103c34cc3ef0b19 0xd1c1b480850086 0x41c0d0801f072e 0xc0c4dd8b1494c7) (w 0x1eac53187850156 0x298e46780ef020e 0x150c108851f18c5 0x299e34a895304aa)) (q (w 0xb6416a80b10a65 0x2945514ab78be6 0x136457580b7113e 0x318c01985c3028e) (w 0x954108821706a2 0x148c2a1870b0ca6 0x192c32187010d12 0x19c43528ab705ee))))) (q (q (q (q (w 0x298c5358a670e66 0x98c133890904d6 0x231412481d106fe 0x37e442287f11186) (w 0x181c466860b1162 0x20a446886091192 0x232c2ac801b1666 0xb1431888cf0c6a)) (q (w 0x307a00dc32d0f9e 0xcb610f834b071a 0xcb415189d7183d 0xb1400d880b043e) (w 0x23346fc8845118a 0x234430488c90c0e 0xbec0b183828037 0x162c2d78db2858b))) (q (q (w 0x5541c98d62865b 0x26621bfc0c51a82 0x31417482ef0022 0x1cce6d482ec871b) (w 0x222a207c40f0b45 0x15450647f180aa 0x4c401d85049017 0x12450348c3826a)) (q (w 0x242c434490984da 0x80c149490b9522 0x1f410282929333 0x58c3ea4a638102) (w 0xb7412d4a678f16 0xa942e44a6b8696 0xbec53e86e29523 0x2ade0e08ab894fb)))) (q (q (q (w 0x2ae6122823f0101 0x50a599c1db04bd 0x34bc42d4c238092 0x367e31986371152) (w 0x2dea6d8ccc31615 0x22a4216888716aa 0x182c4538b55913a 0x18b444f88af0c12)) (q (w 0x263a6e3c51f0c5e 0x372e14c87370d52 0xab42ec86590be6 0x16d429187010c96) (w 0x181c4554df98a3e 0x1fb44508df91bff 0x18d442d88af115a 0xd744d48bdc9bf3))) (q (q (w 0x181c29187010c96 0x335c3e5816b1776 0x18cc44f87ed1142 0x26a631a885b115e) (w 0x277433e86070a45 0x26a424c855b09de 0x228443985e908c2 0x22bc319889f115a)) (q (w 0x372c2fa45e98aae 0x192c15685d90cb2 0x181c45585230e02 0x273c0e88df90bd2) (w 0x147c3f688a1104a 0x18d442d88af115a 0x26a61528db08bd3 0x181c30688ab1082)))))) (q (q (q (q (q (w 0x17a46d8c8af1777 0x9a4132826d0eb6 0x98c31a885b0a3e 0x17442ec8b5c8bd3) (w 0x372e6ca884096bb 0x18d442d88af06ae 0x22bc3068dca9bf3 0x17a4700c8071b97)) (q (w 0x17a645488a704c6 0x2e12701c4eb0d85 0x372c4534e07861a 0x382e30688409b97) (w 0x147c6e5832d043e 0x38364578dcb914e 0xa744d8808f05b1 0x383e1c08d270d5e))) (q (q (w 0x41c3548e05188d 0xd8c2f987a70e6e 0x1c0434f8e0f0c42 0x148c44e8841104a) (w 0x181c305860d1b62 0x6d40e6855d0616 0x216c45788ad0a3e 0x201c2f488a90c6a)) (q (w 0xab432c41b59c1a 0x7366938e0f0532 0x73457dc35d15f5 0x273c38081d10d3e) (w 0x36c44558523104a 0x1fb445086070c1a 0x18d442d88af0a3e 0x383440385e91152)))) (q (q (q (w 0x164c35e41b5836a 0x16a42e885d707a2 0x1ad4494871f0be6 0xe022c9c3810d66) (w 0x307a2ebc5f71256 0x21042f4c21f065a 0x24aa693c3571257 0x40c6a0492b8c1a)) (q (w 0x164e2c985d69c0b 0x22844398db1139e 0x22bc1bd88ad0a3e 0x175e45681b50ab2) (w 0x188c496c92d0be5 0x15644578e118c42 0x175e2eb88ad036a 0x147c2eb8db1139d))) (q (q (w 0x9bc70045d786f6 0x229c2eb8db184c6 0x174435e45d7836a 0x17dc2f98499093a) (w 0x24ae49588ae8d7b 0x22bc5aac60b16a9 0x175c42d8637113e 0x6d42d288a70a3e)) (q (w 0x173c5828d7e836b 0x384e30488ae8baf 0x38143d341b5836a 0x55c0b581770f96) (w 0x264442083871c0b 0x385e01882169c2b 0x6d270cc60d115d 0x13ac36241b59b8e))))) (q (q (q (q (w 0x8446bd44eb89de 0x273c2f94dc7844e 0x15446b385571b92 0x84410e824f0392) (w 0x229428f88a30b16 0x18cc31788ad036a 0x1acc49486af126a 0xd842ab85929b93)) (q (w 0x72c0e48b5d0aa2 0x20944e7829905aa 0x173c6bf85d70b8e 0x22943f688a110e6) (w 0x18bc456837b036a 0x229c70585e9100e 0x164e31988a90a3e 0x35fe2a880191261))) (q (q (w 0x181c2d488ab0aae 0x1c7c2c98dc90b22 0x229435786b51362 0x17a4403837b036a) (w 0x22a428f88a71c16 0x2fc6db4dc98c66 0xc1c3c0864b044e 0xbc418589cf061a)) (q (w 0x22943f688a31142 0x6d4290870106f6 0x94a70dc62f115a 0x17ca70bc24f1c2e) (w 0x1a4c494864d0b26 0x157c6b381c91c2e 0xd741b0864b03de 0x201c6e48e1b0702)))) (q (q (q (w 0x228470583350bd2 0x229c452851f0fda 0x6d429087010d1e 0x18bc45686331152) (w 0x164e00a81a48abf 0x2cb2277c4ef1c05 0x380e2d48dc98aae 0x34e44ed4e1b8c3a)) (q (w 0x162c70b821d0392 0x229428f85910b2a 0x1484380868f114e 0x18b44548335036a) (w 0x18ac21a84ee9c3b 0x30644548e1b1c3a 0x147c45088730c5a 0x6d429086ff114a))) (q (q (w 0x1ac43a086af126a 0x22ac40386b50e3e 0x7245d344358c0e 0x273c2218e0f075e) (w 0x17642eb85c5104a 0x229428f88a30b9e 0x22ac19a837b036a 0x72c2b045d7915a)) (q (w 0x17d42f981cd093a 0x175c4d48825139e 0x22b431c85a50d76 0x182c455889d086a) (w 0x147c6e588070c0e 0x1c0434f88a706f6 0x6d4290867d0e1a 0x382c19a855f113e))))))) (q (q (q (q (q (q (w 0x20920e6c6b31252 0x22740e58107166e 0x181c3058e171156 0xd8440387a70c96) (w 0xd4c693835d06c6 0x22843578935039a 0x1a3c453851f0fda 0xcd40da85210e02)) (q (w 0x2fc17641cd9c16 0x20943c0843583d6 0xd8432582f90612 0x3854178838506ba) (w 0x73470287ed1142 0x22942af889f1c16 0x7360da85210e02 0x22a42f4826f100d))) (q (q (w 0x157e70088a68613 0x26cc2f9849d0ac1 0x9945f18b5d060e 0x1fb4450855f04d2) (w 0x6d4290867d0e1a 0x1694359892904c6 0x227c702862d115a 0x229c0e683090c66)) (q (w 0x127630688410a3e 0x37e41ae8be3100d 0x18344208309093a 0x229c28f87ed1142) (w 0x98c0da85210cfa 0x79c4e7449d839a 0x87c6fc825b0706 0x38145ee8be3100e)))) (q (q (q (w 0x18cc316889f115a 0x127430688410612 0x229428f87ed1142 0x148433e88a706f6) (w 0x18240e68263036a 0x10cc35e41cd915e 0x15444a48d668613 0xc0417b864a893b)) (q (w 0xc066d3855485ef 0x94444380550f95 0x319400b83c702aa 0x19646bd83490422) (w 0x15546b381bd0376 0x201c31881b5114a 0x216c31a851f0bd2 0x23c14e455f839a))) (q (q (w 0x385c16a82d9036e 0x26a4412855f0392 0x24d44d886071156 0x1a7c34788af0c62) (w 0x201c0da85210e02 0x386442088a70bd2 0x6de0e6885b0a3e 0x6dc3968dc90611)) (q (w 0x229428f88a110e6 0x22bc31b889f036a 0x18c445686351152 0x93a0dbc1cd10b6) (w 0x20940e482f71b8e 0x181c45589a90abe 0x22bc3f688a1126a 0x1c040db8631115a))))) (q (q (q (q (w 0x17a440381b50a42 0x38644208e13114e 0x73442d86350a3e 0x16a42ca82f68abf) (w 0x15441808557104a 0x229428f87ed1142 0x18d445488af036a 0xc061788631115a)) (q (w 0x16542d485570ffd 0x22ac4d4882505ee 0x157c38d83010c0e 0x384c29081b70e02) (w 0x1fb44508e191082 0x22bc0da88a50a3e 0x18c445686351152 0x32a20dbc1cd10b6))) (q (q (w 0xb540e48555078e 0x192c15686590532 0x201c412826b04ce 0x22ac2f487011352) (w 0x181c42088a70a42 0x1fb44508e190c12 0x227c0da88a50a3e 0x18d445488af0c6e)) (q (w 0x6dc0e6885b0c62 0x99c17b426b9362 0x26a43808807104a 0x229c29088ab0bd2) (w 0x9ac30486071082 0x147c3f688a11c32 0x18d445488af036a 0x73442d8631115a)))) (q (q (q (w 0x169c184426b836e 0x18dc44f88a110e6 0x22b431a88a9115e 0x6dc0e6885b0c62) (w 0x9ae709826b0e5a 0x99c17b8bbb1049 0x14843808e0d100e 0x6d428f87ed1142)) (q (w 0x22b431a88a9115e 0x9ac0e6885b0c62 0x6d64578609036e 0x24ac0dbc609114d) (w 0x4c4a441cd915e 0x267c0f385551ace 0x22ac7048b3e84cf 0x9ae30688410c0e))) (q (q (w 0xbde08181871a81 0x18bc44f85a516a9 0xf445bb4301914e 0x2cb42ab85f30bee) (w 0x93c0e881cb114a 0x21cc2c8858b0422 0x24a441288070fda 0x372445243098d66)) (q (w 0x1c7c1848d9f0b52 0x2292184c8070d6a 0x14862ab8559165a 0x24d418483811c22) (w 0x17cc31385a88613 0x1cb41c085210abf 0x18e418486af0e36 0x9ac18088ad139e)))))) (q (q (q (w 0x73442d85a5114e 0x11453441cd8c12 0x7360e688ae84d7 0x2cfa180c587083d) (w 0x25bc60f823b1b8a 0x210410f86071156 0x201c45388af1c32 0x221c6a8875a8613)) (q (w 0x1e9a290c42d086e 0x148444e4595820e 0x16a2290c89f0c16 0x24a438f85f30c3a) (w 0x38441c086b30d6a 0x22ac29288a50ab2 0x18bc45689cf0c0e 0x73442d88af0a42))) (q (q (w 0x229c0e688070612 0x221c5dc875a8613 0x311a290c42d086e 0x22722cac3630b2a) (w 0x692290c60b0a42 0x18740e485f305e2 0x22b42ac8d9f0a86 0x1c7c290889f0c5e)) (q (w 0x6d435986b51252 0x1494452860d1082 0x2cfa2d3c6071156 0x169c1c085d785e2) (w 0x227442082a50b2a 0x181c305860d1156 0x2d3c8af0e06 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,1805979736741134346),(13,15033229408),(22,954875282531164297),(30,7563957798873827778696),(32,1094498417932353582),(43,193138595101796551330933891082),(67,1425454),(72,846853145309220565352855535686),(127,86441553801713007995387935),(138,25942769225122153478127861994331950864809295323162),(139,819708462857895969),(151,14832607381),(159,299598114081900267279946555406),(210,1094477526137757862),(218,14362107990),(219,128657222770774),(220,122105197422654854925770786),(230,8338892197197674889264),(231,13208413748962376736809),(233,886453927976544622506295017512),(234,1324114368627277863),(235,1324114369164148775),(267,10994736881380184383498),(272,8707921672960638042284),(274,1053944579131490446),(280,1013409977018531857),(284,1094503917570736158),(307,9150666051479267631279),(309,129207314800655),(334,11289920815357093109778),(347,12215115830),(348,931043344219167655751412547668),(354,11806208974138932191257),(379,123707608785053),(384,1058470720894754958),(388,64684615408072003095494702),(406,129207784317098),(407,1116994424628682904),(408,11806208971939372072977),(426,11806208973589243494429),(428,7084252354570109820987),(447,106115154305178),(452,102266796220470),(454,106115154460831),(465,14794739153262386675778),(474,1468229558850879559),(475,972895730905194646),(493,1094502817254269129),(500,12175328519691929477130),(507,1053962173465305230),(509,10551893412126692425745),(513,1013428126947156118),(515,129207784546474),(519,131957301543053),(526,1094503916765896911),(533,534854176828936409132123234440),(538,127005942538393),(542,12470512453668838203410),(548,133055739773139),(554,13893157023),(556,4464548965583463874585),(560,1117015867252736089),(563,8966176086146227331247),(566,26599578080260235488075790),(576,972895731106103367),(590,74962256293718159898493070),(594,1121521666105204940),(602,75264561522086766345658570),(603,1026944424662892697),(604,1121521666105114777),(605,1008892086759727135),(607,16926990841650492131713038),(608,1117015867454570701),(613,106691061284777037918363670),(627,119857237205085),(628,123159933321309),(629,123315045737123898500644930),(631,122408351372412926619615298),(634,2515266406971510306941989988876316),(643,123160135155868),(644,1094495120471548054),(656,8670933553690807378006),(657,194621209395299),(659,15705358563),(660,16242229475),(661,16242262243),(662,136355885326525),(665,4316799350066922192914),(678,7896134288640320413774),(687,7627097172625338603273428251639856),(688,13282160193960348811304),(689,13282196222757367775272),(690,13282196226605859799080),(691,1121524408642306150),(697,1117024664621465800),(698,1117024664621465768),(699,1121502422369616022),(700,1117020816129196200),(701,1117024664621220008),(713,1094477526137757847),(714,542282421638229936092956074045),(715,2271899778577775247328590166507564),(716,1639378441399517228),(720,131957302050988),(721,131957301805228),(723,68626162210742602200137979575025401903),(726,12483543070),(733,93696068076206599713513494),(747,133603213631545),(750,13724936101522781667380),(751,8634085116382599127127),(754,136355885252788),(757,134704604553426),(764,68613513974664914764382374),(765,72542670417323554285297694),(769,131957033476281),(781,14352125398379102158906),(797,1751936541212688394),(798,13892903054),(799,1769950939722170378),(800,1787965338231652362),(801,14315123789751604543522),(802,2312442300355490579888528234397714),(803,1823994135250616330),(804,1842008533760098314),(805,15089887040847405711394),(806,3449143),(807,1400676665629884454),(808,3514655),(809,3547439),(810,750248187656341085507639566350),(812,1117026313418735794),(813,3481873),(814,3449113),(815,3514649),(816,3547417),(818,3350811),(819,3416349),(820,869297544366366874),(821,3383583),(825,2810177),(826,26599578134303431016497166),(827,14499591230488700059682),(828,14647165183078376472610),(829,14794739135668052885538),(830,3187043),(831,3187015),(832,133606032556210),(833,3186983),(836,3186987),(840,10551974489564368805902),(842,3481903),(844,1062978719374221482),(848,8929282601297611768013),(849,1400655222267117600),(852,3547447),(853,11695686131284848214050),(854,3579060201952221806617),(860,3547457),(861,1085496717980950733),(863,3285347),(864,2908499),(865,14942313105852063088706),(866,15052993570294320398402),(867,4464634531228745654297),(871,3383631),(873,3481935),(874,3514703),(876,3187027),(878,1544791853705740358),(880,11437373169657520209951),(881,96718234826095207838384153),(883,1026942225773822109),(885,3383643),(886,7564079388915934544008),(887,122408203798455938494070850),(890,121510465020114),(891,222109000089699),(893,1080950778497720350),(894,1040451374918820039),(897,3383655),(898,3449191),(899,15772377295),(907,2271889873848535090615370251567138),(908,100617260548239),(911,3481969),(912,1080993118353596618),(917,2454431560583041301546289728946210),(919,73450951463264434129682638),(920,1053945129088696474),(921,8412557571909225906326),(924,1382641371768307722),(925,8929061902373466046630),(926,14698537165),(927,109412078534798),(928,3416445),(929,1544778107864006670),(930,127008090284191),(931,123709488275666),(935,118761685852310),(954,8855495625551522644155),(991,1058472916629209118),(1008,2515308503280075497729613917339700),(1016,8265069139324829949967),(1026,103916332564659),(1029,23878056036510077672480790),(1030,1089973376687325334),(1031,1085496717980852429),(1032,8670987640872774353070),(1033,13893181582),(1034,1121523315976560841),(1036,127008090284215),(1060,837768498281513018),(1121,4543799557155107736773363735101585),(1130,1035926881885814886),(1155,1094495120471548102),(1156,19647110815760756311769105),(1157,8855301942176215605295),(1158,1117005965339533409),(1159,1117024664017289336),(1160,11142049619144025038865),(1161,257522661627068779292225044518),(1162,2629919),(1163,1445673074652561430),(1164,2548015),(1165,2941231),(1166,9150621011627119288416),(1167,9150593972441799458873),(1168,113813010899089),(1169,2941215),(1170,1292568830941724704),(1171,102266998014131),(1172,3449209),(1174,36574286196933771651383344),(1175,13893157015),(1176,1094503917638443206),(1177,1026940026482163865),(1178,3383599),(1179,3088671),(1180,1094477526137757874),(1181,1697910392007360544),(1182,11806479192865622130720),(1183,2892063),(1184,4464580488031405129753),(1185,1896081971361808440),(1186,2892087),(1187,36573843430029008950460454),(1188,128104850071694),(1189,16309330098),(1190,2028448957264014187371642338213922),(1191,11437445227251558137903),(1192,36574286084320138245832736),(1193,3481959),(1194,2629935),(1195,1058466873409683663),(1196,129207314800711),(1197,1040451924875927757),(1198,74962256293719262832951494),(1199,1094495670428688586),(1200,129206509478030),(1201,3547423),(1202,13893157009),(1203,1058448728514674830),(1204,11142297321521979711530),(1205,13893157031),(1206,103366643761179),(1207,1094478076094898346),(1208,11806425149669892284448),(1209,8855419025868775497821),(1210,2482463),(1211,13892698183),(1212,8670739917045080899614),(1213,113810124972103),(1214,13892116495),(1215,123159932829755),(1216,1026938926232289433),(1217,15705260218),(1218,1040440377856114857),(1219,1008893187613794337),(1220,127558852591791),(1221,1013397337400287374),(1222,968374535870169230),(1223,11437526296992653131814),(1224,11806479192865622130736),(1225,136355885252793),(1226,36574175493949131160223792),(1227,1364608281359892494),(1228,8855301948225745174700),(1229,1013416029701980302),(1230,7490080713748104462364),(1232,19647258394216945615552526),(1233,1013428124329910414),(1234,3514721),(1235,2892097),(1236,1117026313418793143),(1237,14631256122),(1238,13208413754460270772294),(1239,1445681871819423758),(1240,3383607),(1241,36574286084320138514333728),(1242,2629943),(1243,19647073926779507122053142),(1244,2810167),(1245,1292563883072208918),(1246,3449175),(1247,2810143),(1248,26599578080260235488083990),(1249,3383639),(1250,3088727),(1251,2547999),(1252,1292563332980850710),(1253,1891538234929102862),(1254,2810191),(1255,9150548936445525671993),(1256,1040432131183337622),(1257,9150593984536427307062),(1258,2892119),(1259,1026926829993599151),(1260,869293696008290350),(1261,963869287847886934),(1262,14315123807345938333762),(1263,98967590600828),(1264,1589806406616612896),(1265,986391133402873998),(1266,1058448728581857446),(1267,1062978718233223343),(1268,932341340804694166),(1269,1094504467595583658),(1270,19647258394225192422604814),(1271,127008023109774),(1272,2744607),(1273,1085494517078286505),(1274,136355885252797),(1275,1044962120432017583),(1276,1040432130981970062),(1277,100617327722526),(1278,85766269542459),(1279,123702105399360),(1280,1058452027854921882),(1281,1053928081825734717),(1282,13208413754460270542886),(1283,19647110820264355939139598),(1284,116560246309013),(1285,16309330130),(1286,14508844000472858901004302),(1287,8633945524040772264110),(1288,127008090284182),(1289,8892371093802672767112),(1290,11843201538727830872090),(1291,15503843470),(1292,120410080493651),(1293,120406858686539),(1294,14430101646),(1295,13893157039),(1296,14430101679),(1297,716158662750707862),(1298,968361341596418201),(1299,8080646800016091431062),(1300,1116998273120780461),(1301,8486484158686758821927),(1302,68916704763853643288092822),(1303,103366643761203),(1304,103366642786347),(1305,118211393175694),(1306,7969898772231695442056),(1307,1544801199621603384),(1308,13892771982),(1309,102816753819802),(1310,1400645325454360590),(1311,247607957051759260403119570954),(1312,6899798441129872670736),(1313,13872496542762679066649),(1314,1400686012351053880),(1315,6789163015433742418073),(1316,9150639008432972570679),(1317,19647258394225192691040270),(1318,113810125045902),(1319,113811198918798),(1320,1008927826727501980),(1321,1441255788969918496),(1322,1116976274834137143),(1323,61661710828964941218824328),(1324,990912328639144095),(1325,13872496542762075086873),(1326,1062978719844098255),(1327,13208332681418425950255),(1328,113810192195734),(1329,594269253716565678909459382412),(1330,1058466322848465038),(1331,8486213926217247629345),(1332,129207314800782),(1333,56826413437437686773571754),(1334,1008912425846169617),(1335,927820695659618382),(1336,11806461178466844147744),(1337,131955220938849),(1338,931000429492393648415188647990),(1339,1058448728581857422),(1340,1080947483117101080),(1341,7084261359569871495198),(1342,279794095952431733781381193750),(1343,19647258430258388293386262),(1344,103915594293390),(1345,96218677321870),(1346,58336906516558436010918024),(1347,8707921672962785788108),(1348,1693488158186602552),(1349,1058466323049865370),(1350,1693481561116835896),(1351,96720965453179301778620448),(1352,1099011913835569335),(1353,9150449786876590481433),(1354,91819892490382),(1355,1094495120404332698),(1356,1058469622188712090),(1357,8412728729038447386839),(1358,1058469622188753101),(1359,118211594215574),(1360,14430126247),(1361,8412710711340798935190),(1362,864778549226750016),(1363,118761685573782),(1364,864770300876283968),(1365,118211594494102),(1366,1080969473349509184),(1367,8855301946026721869968),(1368,1026944424662982860),(1369,118211594543254),(1370,8080646800015419990166),(1371,1116998273120706712),(1372,1067448230181216398),(1373,1026942225236975816),(1374,1026944424931451080),(1375,1540347076943732806),(1376,986402131606552718),(1377,31435871654542306642878486),(1378,1693488158186733624),(1379,133605831188693),(1380,8539496118570289373311757392994342),(1381,1094477526070509718),(1382,1094477526070542490),(1383,869297544030929050),(1384,8486186851289478258712),(1385,29319845722916825407553568),(1386,133605831123122),(1387,1094498968963555482),(1388,129207314800838),(1389,23879015370781403396653070),(1390,8929070911221921120426),(1391,12986944727638752886809),(1392,1400655221998616608),(1393,19647110851799450076315670),(1394,195614173317910347790000766993),(1395,8296213655892576140887563882962958),(1396,26599578134303431016529942),(1397,120410617782426),(1398,10551929440923711389721),(1399,1094498968359362743),(1400,8634067138824709456076),(1401,16926990841650492131688462),(1402,11806479192865420607517),(1403,986391685037965471),(1404,1103511113872875695),(1405,123617277192009961460531234),(1406,68916704768358342830153928),(1407,96767761850508),(1408,1040449725517127830),(1409,1013413832088191132),(1410,1099011914909311159),(1411,932347937874485393),(1412,986376289995956366),(1413,12349530290),(1414,127558852665510),(1415,8966176069101918019757),(1416,102815746965565),(1417,1292563883072307222),(1418,10551785325185745502233),(1419,26599578080272879938953242),(1420,12282306713),(1421,1085494518957285542),(1422,10551929453568162258970),(1423,130306826453197),(1424,1094498966815826037),(1425,118211594469399),(1426,6789122479188201341073),(1427,299615645461891771489036132384),(1428,26599578134303431016529945),(1429,133606435258599),(1430,15571149026),(1431,129204025581643),(1432,15503999183),(1433,96768768680078),(1434,11437508310082001494038),(1435,1094478076094898330),(1436,1121529911972421813),(1437,3514711),(1438,53199119357155448965939336),(1439,133603213639863),(1440,37782510927659966457446429),(1441,127008023134358),(1442,36573843362462369485094944),(1443,14497276114),(1444,1695946),(1445,1013430876934185105),(1446,824256049930616982),(1447,13097638680886774136866),(1448,29319845722928921511723030),(1449,869295345343209638),(1451,127008761307302),(1452,869282149525799054),(1453,720660062750752908),(1455,1058466873409683661),(1456,1117026313418997970),(1457,129206509478086),(1458,8966198612941531087050),(1459,1089973926376063130),(1460,1080993118353457354),(1461,118761685827607),(1462,12618009843415447429145),(1463,2434166482744992868098160277864488),(1464,36573216146123571549315086),(1465,87971601760401),(1466,73148867582310617599099087),(1467,2535600817311215543840439949131810),(1468,120960976511003),(1469,8855495625552529318092),(1470,544757697290793403921059741836),(1471,118211594076303),(1472,931039717331005828323848421448),(1473,64987511270063823201181838),(1474,11806353092076122865689),(1475,824258249557745814),(1476,74962366992199753001500882),(1477,1094504467595583690),(1478,972895730301067417),(1479,1044962121573015718),(1480,125908511481958),(1481,130307833053387),(1482,1058470170803519662),(1483,14497276111),(1484,8412701696994047139994),(1485,127008023134391),(1486,133605361385687),(1487,2434149150677748454006948261855266),(1488,1445708812874612768),(1489,1445681871819456526),(1490,70124486732194071539032209),(1491,127008761258150),(1492,127008761258167),(1493,10551929453568162258958),(1494,1117027411990864050),(1495,1026942225639629000),(1496,127006881923177),(1497,1121529913046376658),(1498,1121529913046393045),(1499,13893189777),(1500,129207314800785),(1502,133055538471123),(1503,74962256293719262833090758),(1504,58337349238422802915295372),(1505,1089995918286594247),(1506,11437373169657520111641),(1507,824246703410585742),(1508,1117024664621359281),(1509,614091710584585833374241325254),(1510,8375664079363223412878),(1511,118208171557006),(1512,1058448728716075162),(1513,118761685901462),(1514,932356735510749238),(1515,2150183023526277184971203076702218),(1516,15089733922307694649371),(1517,119859251167286),(1518,11806479223652350337056),(1519,12214689846),(1520,12214755382),(1521,117269494144196338226946082),(1522,12214558774),(1523,14631223350),(1524,927841586380546102),(1525,1080987068085690422),(1526,4612122915974116933661),(1527,9150404751430072582169),(1528,1080977172481187894),(1529,1026944424931295389),(1530,1094503917571096746),(1531,1058459725644292241),(1532,102816485294234),(1533,123707272855606),(1534,986391685037899933),(1535,133605831155925),(1536,96768768655505),(1537,132503365746742),(1538,1058449279075868826),(1539,1090000317876617386),(1540,8966176092744169758924),(1541,109413152407694),(1542,1013412731167154318),(1543,113812742463647),(1544,1094478076094881962),(1545,8670987648019868508330),(1546,8670987648019868377263),(1547,819754099772031030),(1548,1121529913046163637),(1549,972895727750733974),(1550,1040428282691272873),(1551,11812593834),(1552,869296444452053046),(1553,10551749296938616569873),(1554,67707852753721205614714937),(1555,5829873742162616893457),(1556,14430101649),(1557,118761685827751),(1558,571996609764109550677930729494),(1559,73450914380600910689001650),(1560,864795044317855900),(1561,864795044317896860),(1562,8929206034605851328662),(1563,1094498968359354550),(1564,1896081971361939512),(1565,131956429406352),(1566,1094498968963571890),(1567,1094498968963571893),(1568,2028404386888390116774549011972106),(1569,8966135553749580988598),(1570,1040432681274695830),(1572,118211392954527),(1573,118208238706830),(1574,118211795869846),(1575,15503843487),(1576,8929093429220057890970),(1577,1040450824424702118),(1578,8523422700980582056135),(1579,11031603344631304355874),(1580,11806425149670160719904),(1581,1445681871819456550),(1582,128107534688406),(1583,1445686270402904102),(1584,8855495625552529277082),(1585,8855495625550381531290),(1586,15503999119),(1587,57124143269719434202447886),(1588,118210788769881),(1589,127008760971415),(1590,100615985512590),(1591,101167352037535),(1592,8486511180284925698087),(1593,56524034363536096271450254),(1594,927843787484307514),(1595,1080977173152276544),(1596,1008919579114479680),(1597,927828394320977935),(1598,1008911877231206464),(1599,69521499588903459315114023),(1600,132506990739505),(1601,12617969311018801094687),(1602,7563957791726800871560),(1603,1080987069697228864),(1604,1008911880251637793),(1605,1080992563093913697),(1606,1008919576832778270),(1607,125907906732129),(1608,1008923971859169359),(1609,26296534901072137126412313),(1610,842261101920100502),(1611,1080987069697146934),(1612,1080990361252012111),(1613,12987070831177165439005),(1614,160949132097932079029763121166),(1615,1085496717980573866),(1616,1080987069696950302),(1617,26296202859679909463449614),(1618,123158255616030),(1619,1080977170870575134),(1621,1080981572138311766),(1622,7600923311624432263215),(1623,7600923336362504347663),(1624,1089970077414260850),(1625,986391134678106271),(1626,96218006151318),(1627,96218006151321),(1628,102816149790893),(1629,8634098642579275219111),(1630,810742502202261534),(1631,711647913545687070),(1632,864790096045736000),(1633,1117026313418776754),(1634,132504036835392),(1635,1008919579114733632),(1636,36574286124867380446691360),(1637,1116998273120755879),(1638,1094503917571063974),(1639,8486466149785069477952),(1640,1094503917638443174),(1641,102816753819818),(1642,101716571013289),(1643,10671562897),(1644,121510666354899),(1645,7969898751338826875028),(1646,837765749569536142),(1647,113258019954705),(1648,96217939001494),(1649,842269349196808334),(1650,833262149740863630),(1651,1080949682140356636),(1652,100617059385486),(1653,1013397337601654926),(1654,1080966174814773306),(1655,927827292729384988),(1656,1080983763846643791),(1657,1080983771161567322),(1658,9150287705671201398812),(1659,9150566928848098377817),(1660,9150634525731381903510),(1661,833266548525547670),(1662,121510666248348),(1663,1053962723422486682),(1664,118209245339802),(1665,986406528444915871),(1666,1008921775722152029),(1667,118209782366383),(1668,986391685037899935),(1669,71032804631087402815512730),(1670,118210855952538),(1671,927825093706129432),(1672,981897974974726161),(1673,7600878270131204579382),(1674,927825093705531409),(1675,6494015110253986848910),(1676,1058470170803527855),(1677,127005405601934),(1678,127008761053359),(1679,96768768680081),(1680,56523923687580201645121566),(1681,792729753094504593),(1682,96218677321873),(1684,11812593815),(1685,1013431425616298014),(1686,13577348635934797389872),(1687,111225640025577860217970735),(1688,8892141388778314014750),(1689,990912328639144093),(1690,8043492053604476100638),(1691,1094503917571219657),(1692,1121523315976249510),(1693,87971601793167),(1694,14631026718),(1695,8523413676186255278230),(1696,10738720922),(1697,66498484158208914712928410),(1698,7121262966551994310710),(1699,65288783476248604570755208),(1700,7600878243190485016591),(1701,75263159357832243644145800),(1702,14430126223),(1703,123707541291066),(1705,120406858768467),(1706,79173159493711),(1707,113259362353249),(1708,927827294809759772),(1709,1022423230701822124),(1710,13208337187767973437478),(1711,8671001163217602461900),(1712,1035941172315086919),(1713,12349530255),(1714,7084252339176946802713),(1715,9150666051479267508390),(1716,1116971880479072335),(1717,1117005965339402257),(1718,1035951073422876774),(1719,106113476067358),(1720,1117019159747502185),(1721,824246703410593945),(1722,101167352111263),(1723,1013406134097330321),(1724,13892968599),(1725,1080993118353195178),(1726,1116991675178483832),(1727,1094503917638443234),(1728,1058442681200779430),(1729,130303671894157),(1730,968375087236792473),(1731,9150679559526753444023),(1732,8412728729038313152669),(1733,1089984369185931377),(1734,124806650757288),(1735,103366643826731),(1736,8412557571359201657000),(1737,13872496542763753201720),(1738,129205167063215),(1739,13892968618),(1740,1099011914909573335),(1741,15089733908563597959195),(1742,990912328102273181),(1744,1085463728873414798),(1745,68915671624569631903293594),(1746,96218677297297),(1747,109413756493990),(1748,8412557571909225906343),(1749,102815746203699),(1750,127558852731046),(1751,12618036865013211848726),(1752,8670933547091925409841),(1753,1080993118353236138),(1754,1040432681274720431),(1755,69823878640316744065187990),(1756,13208413754460270772262),(1757,133051511185438),(1758,1040437628540108969),(1759,7600770183740147687454),(1760,13892829214),(1761,127004197232670),(1762,8375664084311025746090),(1764,15503999081),(1766,810742502202212376),(1767,1053941280395296874),(1768,73449364818067722708861100),(1769,927840490828922958),(1770,8486430115490425069607),(1771,1616818657659502606),(1772,1364647868610920486),(1773,15704998003),(1774,963853886832238615),(1775,684626314707345437),(1776,7896044219949998620695),(1777,963870386016215063),(1778,1008885483583037465),(1779,1008905284121591904),(1780,255032272593907155633241767950),(1781,9150620988537844391975),(1782,8966144560948835467414),(1783,8966167083895043580058),(1784,12322780866295170981919),(1785,100949106358957323512569887),(1786,11437373169657520111647),(1787,411077715929231053555777641852316439298066),(1788,72846451565363140290592829),(1789,15705309280),(1790,15034171488),(1791,133055269281878),(1793,13577844094016550699056),(1794,7896048690010092216353),(1795,11806461196059701379097),(1796,1094498966815842487),(1797,117660227444822),(1801,14362173526),(1802,792346307286115673470891655216),(1803,747805852612901954708832616486),(1804,14362001467)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2574519,get4 s2574519 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2574519 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x18bc2f4cc91110d 0xec402288ad14ca 0x150c2a382530ab2 0x227429288a503a2) (w 0x2094303860b1156 0x216c0da88af0b4e 0xc243818935039a 0x175c1c34309914e)) (q (w 0xc2630483088b4f 0x22ba2ebc05d142d 0x14946ff43098612 0x189e45388af039a) (w 0x14863178521113d 0x216c1c385a7139d 0xbc459f89ce8b4f 0x16a431183810d1f))) (q (q (w 0x14a429088ad0ab2 0x38644208627114a 0x1abc0e6885b115e 0x384c45383090e36) (w 0xc2670588ae839b 0x229c42d8db10399 0x18dc2f441cd9c26 0x384c4538707039a)) (q (w 0x736457860b113a 0x2be42e484d517a1 0x9ec4ed858d0546 0x307c10f82810b5e) (w 0x22a4457860b113a 0x3864420821f039a 0x17a64578dff0a43 0x1f2c412810918d9)))) (q (q (q (w 0x93c022805503a2 0x151a313c21104a2 0x20940e88253082a 0x6d62f48807036a) (w 0x4243e580550285 0x6d4152835101de 0x227438388870c4e 0x19ac49a87030c16)) (q (w 0x210470285a70d5e 0x18b429288a51c32 0x216c4578633113e 0x201c0e688a90c6a) (w 0x1c1c44e44158bd2 0x6d444385a78c16 0x1abc3818935114a 0x21044d489cf1c2a))) (q (q (w 0x216c31684151c32 0x22bc319889f0c6a 0x285a0dac1cd1152 0x7241268627808a) (w 0x2cb2126c21116ae 0x201c126858b0b56 0x385435789350bd2 0x386442089a9139e)) (q (w 0x18d442d862d082a 0x22a44578633113e 0x1cfa126c1b5039a 0x7243e585550212) (w 0x944127804500aa 0x16ac6bf469f8422 0x182c44e869f0b16 0x24d40da824d110e))))) (q (q (q (q (w 0x26a44e78e150d5e 0x18b420a8e191082 0x216c4578633113e 0x201c0e688a90c6a) (w 0x6dc4578dff0bd2 0x79412f41b5915e 0x14840db424d9ac6 0x169c45741b7915e)) (q (w 0x192c2ec862a882b 0x109424c86c50b2e 0x10a435887410a2a 0x26ca290c6b7134a) (w 0x13ac32583070a22 0x221c21485210c3e 0x201c1348265082a 0x22b470281b5036e))) (q (q (w 0x227c31a885b0c5a 0x21cc45087ed0c66 0x229c0e688a9115e 0x1a3c1c141b78612) (w 0xc24702862d036e 0x18d442d8633113e 0x22bc30481cd1152 0x22942928b1a836f)) (q (w 0x158220ac1c903a2 0x17cc21284990e56 0x269439685150852 0x10544c786a71362) (w 0x8744ed8707110e 0xa94151834f104a 0x22742ca81070532 0x1c4c30586210c4a)))) (q (q (q (w 0x37e440382690c96 0x1fb44508873114e 0x3814131862d115a 0xd4c319889f0612) (w 0x6d41be836106ba 0x216c0db83630f4e 0x73445488af0c6a 0x22bc6ff88af0c12)) (q (w 0x40c0c28d40836b 0x6de07d863a830b 0x1a620e6c1dd1a71 0x1ac53443098b36) (w 0xdf600c8c0e86bb 0x10562e68ad5088d 0x2e52288c1c9131d 0xf3c2b2452187e2))) (q (q (w 0x6da2b2c5430a8e 0x2c431d41b781f2 0x165634a82548163 0x17722b2c5230ac9) (w 0x378c3e545978e4e 0x16ae4ba82508b4f 0x17a6119823f0b19 0x107a347cd291889)) (q (w 0x115c2ee406180c2 0x22e222bc5f30bee 0x21722eec6090c16 0x1a7e43786998c16) (w 0x35aa358c2fd0f39 0x181c45e46bd8922 0x1ce639c829c8dff 0x1cfe48284e5117d)))))) (q (q (q (q (q (w 0x1cb41c186290be9 0x207a3c0c6af0eb7 0x9b453847ed9756 0x201e21b88fe8fff) (w 0xde235ec6bd0a29 0x20961a68351046a 0x198e32086630201 0x227e0a2897504a9)) (q (w 0x1b7a450c06904bd 0x25421e81010cca 0xe641ce847a8203 0x228e12f80868ccb) (w 0x98c02281c90496 0x6bc04987388497 0x22b60348d1a8e73 0x24ae05b8b131639))) (q (q (w 0x2ba21b2c6ab06c9 0x1244d044c7898e 0x167e2cf858c8d57 0x23ea4bac2f30371) (w 0x182c37f499f885a 0x182430388f48dff 0x29c61b187a4939f 0x297a57cc42d11e5)) (q (w 0x15543d84b1b8766 0x2d5e10f8da496ab 0x9822cfc21d0b3d 0x9b43554b5d80d2) (w 0x2eee2b385528d57 0x1af428a84910ed5 0x35642798d568d7b 0x184448146bd8d7a)))) (q (q (q (w 0x1da237fc6ff1182 0x154a623c897085e 0x251416b4c918ade 0xd3c1218c309953) (w 0x34462728d109a37 0x349e17d80af14fd 0x972688cd110a29 0x354610c8d3984f2)) (q (w 0x23fc6b5c42d1135 0x35266a487c09aff 0x2fbe52a8bef0eed 0x2a4e52a8a930ef5) (w 0x11c46f180af0ee1 0x369602a81449b3f 0x76412f4db1815a 0x78c5d34dc784fe))) (q (q (w 0xa2c14781c69b97 0x37fe15987389bf3 0x952700ca0b11bd 0xbf43a84e058caa) (w 0x16145c94e0b8ed6 0x383630788fa9727 0x383e3b684e50eb9 0x23fa69acd350fbd)) (q (w 0x1b12708c7b506c6 0x263a709c4f109da 0x151270ac2551232 0x245457a4dd79bae) (w 0x14ce04b85329c33 0x1cea70dc60d1181 0xbc4176473b83c2 0xe1c70fc1c91c3b))))) (q (q (q (q (w 0x2dc4134e2184a6 0x26d46fa4e23913a 0x131e26484c69c4b 0x389e0b58e25070d) (w 0x38a6312861f1365 0x131e26584c70a29 0x1ea265c039026d 0x25c47084e2b8052)) (q (w 0x3640424e2d8706 0x38c61a982469c5f 0x23fc719c60d109d 0x38de01d81329c6b) (w 0x386a71cc09d01c5 0x246c12a4e1b8c32 0x25d64ba83829237 0x38ee18882a11b09))) (q (q (w 0xb6a71ec42909d5 0x16741234a3d947a 0x1f2123c039043a 0x5fc3a54e3f881a) (w 0x267c44b4e4182ee 0x390e216884e933f 0x263a722c1eb0a4d 0x187c2fa4a319462)) (q (w 0x35760e88d5c9c8f 0x392647f860911e5 0x1774460861511f1 0xbf424885f68bbb) (w 0x3936151834c9c97 0x393e47f860b1175 0x52e05c80590295 0x2262358c6b10f71)))) (q (q (q (w 0x35f2728c82305fa 0x20fa729cc1705fa 0x21d44a64e559c86 0x225a3f7c8b30fde) (w 0x57c3d048b3885a 0x395e63e8868929b 0x23d272cc233038d 0x376e6ed88510c2e)) (q (w 0x1eca72dc60f11f1 0x364c4294e5d86d6 0x23da72fc84b109e 0x1d2a730c8530c2e) (w 0x2132731c15f02d2 0x182442a4e658c1a 0x12ec3ef4e678c2e 0x207430b88309cd3))) (q (q (w 0x1f5c30487de9cd7 0x398c613874c9cdb 0x20fc02a87c2984f 0x26ae70d89aa9cc7) (w 0x1652737c539038d 0x277a2cac67103a2 0x240a738c8490c1a 0x39d63098e738c1a)) (q (w 0x39d442a860710a1 0x39e6218876c9cef 0x1d7273dc89b11fe 0x182c45b4e7d8c16) (w 0x39f673e876c9cff 0x39f2740c15b0f55 0x18644284e83886e 0x5943bd4e858c22))))))) (q (q (q (q (q (q (w 0x184c45e4e8782d6 0x1dc245ece851086 0x131a742c16b02fa 0x1dba263c0ad0926) (w 0x1e5a744c16502be 0x3a26744877102e2 0x23aa745c8dd038d 0x10b42368e8d8766)) (q (w 0x128444c4e8f80aa 0x12844294e918efe 0x1dac25087489d27 0x3a4628a8e91085e) (w 0x377c3b7817b0e95 0x1e5425089049bbf 0x3a4e74987789d2b 0x3a5e28a84e51aad))) (q (q (w 0x3a6647f84f30f69 0x3a6e74884e51d29 0x3a763ca8493115d 0x1dc274bce9b1d2d) (w 0x1d2274dc16902f6 0x3a6e74d874d02ca 0x3a7e444804d0eb9 0x1d7474f827104a5)) (q (w 0x181c6584e9f9176 0x1e3c0b887b49d43 0x37340b887ae9d47 0x183441f4ea5838e) (w 0x10b431a8e329d4f 0xa241cb4e339d4e 0x32c2754c19b1d4f 0x399c7324eab86e2)))) (q (q (q (w 0x3ab671987071ccb 0x2cf2757c60d0f3d 0x25dc23c4eb18512 0x3ad631a88fe9d67) (w 0x23e275bc89b085a 0x3ab475b8e670e0e 0x326664c88909d5b 0x11b2756cead1355)) (q (w 0x5947474eb98766 0x14944d44e8f8926 0x374c1b48b0e9d77 0x3aec59f8e8f061e) (w 0x10b47244e8f8c6a 0x3adc3048e8f1126 0x30bc59f4e8f8c6a 0x3c5654c2f854a))) (q (q (w 0x149c0f58a171d7b 0x3a3c6178a0f0cb2 0x9247568631054a 0x267e303899e9d1f) (w 0x267a756c0551d71 0x240a4cfceb70c6a 0x1c1c4e7c9cf1cb6 0x1bfc747899f1cb7)) (q (w 0x38cc75b4e8f9d1e 0x2d4e0ef8b529c67 0x136c26e85c30e41 0x3bc4ac86ac9d6f) (w 0x18d41f88b531d6e 0x399c73288f88d5b 0x3a3c71986ad16a7 0x1cec29446ad9356))))) (q (q (q (q (w 0x2dd46ed473b837a 0x1cec238899f0c6a 0x26ac74783150d5a 0x3a3c18a8b3e8d5b) (w 0x358c53246ad8d5a 0x273c5ba8529078e 0x1bfc18a84710c6a 0x1ab674786ad133e)) (q (w 0x32c39dca9f05d9 0x1ab40da8445153f 0x38ce2228b9a9bb7 0x2d82733cbff16c1) (w 0x38cc2938d990bd6 0x17ae2f589929c67 0x11a409c803914e5 0x42c1df84c30dce))) (q (q (w 0xb7c2848ded090e 0x17ac2e285c91b1a 0xe2c2228a0b0a1e 0xc3c18c81b50726) (w 0x1ab406686351bb6 0x1ab431a8caa8727 0x111418a8a9e88d3 0x38ca1c9c39308d2)) (q (w 0x6d4222841d0c62 0x34421c9c6ad0726 0x3a5c70788c119ee 0xe4c4d5441d9d22) (w 0x11a61b98ea88727 0x28722f5cbbf0909 0xeac26149938022 0x28761878dd09417)))) (q (q (q (w 0x2a7e06581eb1595 0x6d431886590a4e 0xe4c1528c2f141e 0x277a1c9c6ad0492) (w 0x18344824a0f9d42 0x23ea655c853185f 0x226a688c8ff0c0e 0x376e44b8dd18c0e)) (q (w 0x14f41e18b910bd5 0x2e461c98e768bd7 0x383e48286071201 0x153a719c60713bd) (w 0xe4c4cf4e8f8a6e 0x3a4606581b4933f 0x14ac22e8ad90895 0xf0c2f58b01090a))) (q (q (w 0x18c44cf8e91036a 0x17ae31a83930d5a 0x3a4650084d50ee9 0xbb274bc29f141d) (w 0x112a4c9c0cb1326 0x3134559858f07e2 0x283c06589cf043a 0x267c0da8993061e)) (q (w 0xe4c35685eb0a52 0x66c1cb43939722 0x32c39945eb86d6 0x6ec0df8315036a) (w 0xe4e5c886ad0726 0x130a356c3c30909 0x264e241848707b2 0x1bea0cdc19b0269)))))) (q (q (q (q (q (w 0x329237dc7c90c6a 0x1f7a1c9c3930a1e 0x370c3ef499f8c0e 0x2c3c2938d869723) (w 0x3a8621b876c989b 0x3aa63bc860d0f29 0x10dc3b04eb98726 0xddc1cb4761838e)) (q (w 0x3634737822086ef 0x3afe1b883731cdf 0x29e61c9863514f1 0x120c07384631411) (w 0x1e3a760c0c31b0a 0x30c39d4ec38c6a 0x39543068d7e9d8b 0x17a44d583f11aff))) (q (q (w 0x92475f8397052a 0x1d4a75fcb19032e 0x3afa763c76d0c1a 0x3ada53cca790c6a) (w 0x2c2c4d583f10216 0x39dc31a8a7914e6 0x2c2c1508e6e94f3 0x9242348b191cdf)) (q (w 0x6ec14683769d7f 0x358c0404377837a 0x39bc14483970482 0x6841248ebf06ee) (w 0x2d4c73b8a791d72 0xddc18b8ea886ef 0x10b444943778726 0xe4c318879294f3)))) (q (q (q (w 0x2cfc3188e0e9cdf 0x383e737831706ee 0x1e32737c6070f21 0xddc75d8eb98c12) (w 0xe4c3ca8e0f0bce 0x3afe1c987951cde 0x1e541bb8b3f1cdd 0x31347374ec98726)) (q (w 0xc546e683691d7e 0x179c1bb8ec9061e 0xe4e1c987951c1e 0x37360f082070aa1) (w 0x3afe1c983170869 0x71a4cbc99704a1 0x294426e4ec98f5e 0x225c1f88a5189b6))) (q (q (w 0x258c0a1842f01de 0x13cc02485150df2 0x143c30387b70ed2 0x12446ab89cf0dfe) (w 0x3b3630388ae9d97 0xa52767c317167d 0xe5a768c32d043a 0x6d2769c36b032e)) (q (w 0x2dec7488ecb1d8a 0x3b4c507821d080e 0xc5c5858ed1053e 0x273c37f85290c6a) (w 0x383c1c98ebf1d9e 0x3a9a707c24906ee 0x6845078e9186d2 0x2c645858e0f053e))))) (q (q (q (q (w 0xe4c18b83771d9e 0x1db43038768941f 0xe4c5078ecf02d2 0x3a5c5854e0f86ee) (w 0x2c641bb81571d22 0xc5c5078ecf1c1e 0x143c65283770726 0x1e3c24988a8862f)) (q (w 0xe4e403876c86ef 0x229a403c42114e5 0x183467645df8bbe 0x283e31a83938726) (w 0x1682585c1eb18dd 0x3145b945a19572 0xc5c507818f1573 0x31be2228d4c941f))) (q (q (w 0x103a676c2451b05 0x9244854245848a 0x242e29b8dee881f 0x91a6c1c2d31b3d) (w 0x14bc5cf42478516 0x1aae0b386aa973f 0x1712484c1671211 0xdbc1234d9f8a4a)) (q (w 0x2d060bb8b40848f 0x1bfa1bfc37f062d 0x35021bfc37f0212 0xdfc5074def8212) (w 0xa941c6437f862e 0xc5e507831706fe 0xdfe6a680131869 0x88a1c6cd2d1175)))) (q (q (q (w 0x181c4664a0f8466 0x383e18b8c3591a2 0x358274bc60d1089 0x383a753c3b115b2) (w 0x41c3344e0f8c6e 0x3b1600d88c69d7f 0x183446488451d76 0xc5c70788d10c12)) (q (w 0x36fe6df87d4862f 0x383e42583b3107d 0x1db475dc6090ec9 0xc5e31b83169d97) (w 0x1d72767c6130ea5 0xc5a768c7530c32 0x181c46843178c62 0x1f7c0ac87ba9dab))) (q (q (w 0x2ff61b58bfc9daf 0x1d2276cc371072d 0x19944394d159a2a 0x3b6e1b48a1c8ccb) (w 0x3b7645384970f19 0x359a76fc1d913c9 0x12444224ee183ce 0x87c6bd48419082)) (q (w 0x3a043e74ee386d2 0x22ba613cc270ebe 0x23fa740c8d10922 0x181c4824ee58c0e) (w 0x3ba60ac87aa9dcf 0x1eaa775c60b1161 0x2ac45a34eed99ea 0x2342777c445153a)))))))) (q (q (q (q (q (q (q (w 0xe3445f4e979d2e 0x35f42488de6871b 0x371c4244ef193b6 0x3bd621687849de7) (w 0x3bde42286131199 0x23f445484911195 0x3bee42088529df3 0x3bf642286171191)) (q (w 0xe5a18bc317010d 0x36544e74eff851a 0xe5a1cac3951e03 0x273c771821f1b66) (w 0x18d418b8529072a 0x3b8e10c81c6872b 0xc5c1ca83911e01 0xe2c6268a1c872b))) (q (q (w 0xe561ca82a5167e 0xb9c347829f13ad 0x8645354a1d83ce 0x28741c8838b1ab6) (w 0x18d41ca82670a6a 0x287673b8395862e 0x9dc15087611d15 0xb9a3b0c27d0506)) (q (w 0x18d450e876103ca 0x3a5c18b824d062e 0x212126c3950c6e 0x1a453947618072) (w 0xe440f2825f00b6 0x3a5c1268635062e 0x2c9a126c637072a 0x3a143e24317861a)))) (q (q (q (w 0x5ec3aa43959d0e 0x20c094807e943b 0x29ae1088c668253 0x23ca539c351069a) (w 0x316c1c24c678c1e 0x10e426f8b5098b7 0x21725a8c4dd09b6 0x1dea6adc83b0c32)) (q (w 0x120c0da4a1d943a 0x1f12781c4890922 0x184c41f494d929a 0x5dc0b587969e0b) (w 0x5ac3e4494d929a 0x5ac3ea4f0790b2 0xac03e4f0990ca 0x22fc30589049e17))) (q (q (w 0x23dc30489049e1b 0x35ce0c08d729e1f 0x96a788c4911155 0x2162789c28103b2) (w 0xb41f24f15999e 0x1834707402d8ae2 0x137c26b45719ac2 0x183444d4e0f8872)) (q (w 0x16b473180551e2f 0x5fc0be87489e33 0x3c76305886e9e37 0x3c7e41d861310d5) (w 0x20ec790c60d10dd 0x3c9656385049e47 0x1d52793c5790b65 0x5d672087a102ea))))) (q (q (q (q (w 0x1dfa794c2c705c9 0x80c7714f2b82c6 0x2042796c25f04c2 0x36dc1554f2f87de) (w 0x180c0de81bb05d6 0xe02155c5370af6 0x1ae438d872d0abe 0x392175c70b0e06)) (q (w 0x9bc4d7460388c6 0x3a3c5df4db792e2 0x3a3e13785a8977f 0x1c822d3cd830b4d) (w 0x2aee5638b611576 0x2dca6c1c1730e91 0x5e43a54f31818e 0x360c3b74f3382de))) (q (q (w 0x3cd605c8a609b07 0x10a526c0671499 0x3cde03e8083047a 0x306a62acc55120d) (w 0x2e46754c1b818e 0x3ac16480a29e73 0x3ccc6c14f3b81ca 0x3cce549881e9b07)) (q (w 0x32bc4328de9103d 0x3c2424de98f8a 0x5743a54f3d8026 0x32fc3ec4f3f82ce) (w 0x3d06025876c997f 0x9d405582fb15c9 0x67441d87790ea6 0x67e0ab819f0332)))) (q (q (q (w 0x1f3a572cd5711a1 0x379674d87851bca 0x219a783cf071115 0x21727a1c8c902d6) (w 0x5fc3b24f4582d6 0x3d167a287cc9e8f 0x23fa7a4cf430fad 0x5743d44f4b885a)) (q (w 0x5643e24f4d8f9a 0x1dba7a7c7a10ef6 0x5f43c64f5182c6 0xa340424f5390ce) (w 0x10b44224f558052 0x3d661818c2c9eaf 0x14942058ac70a15 0x2ac48b4f5b8e5e))) (q (q (w 0x14d46af4f5d858a 0xe941d385049abf 0x3d1e7a388c89ebf 0x3c6c3c281790ebd) (w 0x14942058f249e37 0x14d432c472f8e5e 0x10b44444f25838a 0x3d8e21688d09ec3)) (q (w 0x22c27a8c15d1ea1 0x1d62678c62d19e2 0x1d6642c87c902ce 0x2cb27b2c3bf1301) (w 0x23227b3c5350a6e 0x10b43d54f539ea6 0x1eac0ae87ce9ed3 0x97a4a6c94d10be)))))) (q (q (q (q (q (w 0x26ec0a04f6b850e 0x1d3e065874e9edb 0xe027b7c1730eb9 0x287442f4f7184de) (w 0x30ac5d34a1d9e36 0x3dce29283bd1e37 0xe1a7bac9ad0fa9 0xa945d64f7797de)) (q (w 0x5bc3cb4bad960a 0x1646c14f798ee2 0x3de26c1c0c702a6 0x226a7a7cf4f1ea2) (w 0x14642834a7194e2 0x1d1e22f87469ea3 0x39f2553caa71595 0xc5c3ca4f798862))) (q (q (w 0x265a7bdc489095a 0x3dc02a8f7d8422 0x3dec60d8d2b0b1a 0x241443788f104de) (w 0x182c727889b0f76 0x26ac4f380410c66 0x1d1c285840b080a 0x33f428385dd1eb6)) (q (w 0x360c78e40f79ea2 0x21ba60dcc1b095a 0x34ac7bdc7bb02ba 0x3d4407b8c1b0c16) (w 0x53a07bc50719fa 0x1e0c4d180bd1482 0x5740b781730f9a 0x68c18687829347)))) (q (q (q (w 0x10c430e875d0be6 0x1ad4494871f1a5a 0x15640ab8c590d66 0x3b043c14a4184de) (w 0xbc417e830d104e 0x18742f885f30912 0x1ad4494871f1a5a 0x29044d18c590d66)) (q (w 0x10144f3804104de 0x22ec28585590816 0x3d6c3198747116e 0x1ea442e83630bba) (w 0x22244608843117e 0x141c67e8e1b01ee 0x20ca020c5070c6e 0x1d4207bc78f05f6))) (q (q (w 0x102285c76303a2 0x3b8a020c5070c5e 0x141e1a7834d0546 0x88a3a3c1e91801) (w 0x40c51247638072 0x28961e489889347 0x1552520c1dd1921 0x1b8a600c3c903d2)) (q (w 0x1dfc0be8ba19742 0x222c42c88951046 0x2d6e02d8b5a9837 0x3402648c103179d) (w 0xc947694cfd8206 0x1bd622f86f49a57 0x3052760c263183d 0x87c1a58b470b86))))) (q (q (q (q (w 0xd442e18b469dc7 0x2ac4771812718c6 0x10428186331abe 0x279a093c5dd043e) (w 0x14126afc40b080a 0x17740938d5f0dea 0x36247b94ee39356 0x3d462928f671576)) (q (w 0x1f7a564c2fd1591 0x1a4c129805505ee 0x35c413781d11592 0x21bc4788839120a) (w 0x21c3058e4f1136 0x3b8c3198f511356 0xbde31b80410bba 0x3d466c4874f17e5))) (q (q (w 0x10417b82a51e4a 0x5ac70242f79356 0x3cf464887df00aa 0x3c9644d8b470b86) (w 0x95470a82990ca9 0x1f7c02a816b1eb7 0xbf479284c31346 0x234441c890503a2)) (q (w 0x182c44d886f11e2 0x10142c685890422 0x10437a85050816 0x3b8c0438f5f1356) (w 0x18d42ee82f70e5e 0x3c967b1889a9dc7 0x37627bfc60b1c9e 0x3b8c7bf4dd98a3e)))) (q (q (q (w 0x38ec6c64ee385ee 0x2a9c56584c303be 0x2eb4202859f0196 0x17747af86f50a0a) (w 0x26ac17b8ee3154f 0x20ca5d6c62f05ef 0x3dfa71dc8eb03a2 0xbde5d682f70c5a)) (q (w 0x1c741c086230719 0x9bc2ac8ac90d66 0x202445d88b703a2 0x2fcc09386331ee6) (w 0x22d42ee80411b12 0xbf44608e1b1086 0xbdc45f882710ba 0x32442618f3c824f))) (q (q (w 0x3d6a1c6c6f51346 0xe343e68f4500aa 0x1634404821103a2 0x141420584051abe) (w 0x1cbc45888b70dea 0x217417e81271ebe 0x210c44485dd0082 0xbdc45f88271c36)) (q (w 0x15448d8542824f 0x1634404821103a2 0x141420584051abe 0x22dc37a85590a3e) (w 0x1cbc45d8abb0f9a 0x18dc31a81851ebe 0x177402088bf024e 0x386c4218889116a))))))) (q (q (q (q (q (q (w 0x18bc093c2f7104e 0x10b431688ba871b 0x22241c68cf08987 0x3d42093c12705ee) (w 0x130c553438d916a 0x1041c688891162 0xbdc70d8843024e 0x49e06b81308083)) (q (w 0x281a17bc9bb1b49 0x1d321c6c04b04ea 0xe1a261c79702e6 0x5ac3ee45059d82) (w 0x5ac3e0472f919e 0x245462c48099052 0x130e79f84c29087 0xb8e171800f04c1))) (q (q (w 0x233248dc00f19d1 0x80c65849bb8c5e 0x2aee12e8086954f 0x169e6f185a70f81) (w 0x369a36ec6dd08e9 0x1343b64bad8032 0x33a602a846c9923 0x11ea678c1610ea9)) (q (w 0x7444054d5f937e 0xdfe007837e9b4f 0x268270dc42d1199 0x1b12760c04b04ea) (w 0x23ea24dc49b093e 0x50a24fcd8b0c66 0x41c6d14ee3922a 0x2a9e1198aa69e7f)))) (q (q (q (w 0x1242d5c5ab0289 0x3d4631689009e8b 0x23401981f31881 0x5140a1825304a2) (w 0x310615a89630ca6 0x94404680330c91 0x19ac49a8da50286 0xc6c5d24f5b80aa)) (q (w 0x2e7a0f0c1e10ad6 0x31041c24b9f83f6 0x5025d2c6b9070e 0x22605380d10112) (w 0x3882053ce1f04a5 0x1da2620c6b90ca6 0x5f43c8817f19ae 0x22f270fc16b0fb6))) (q (q (w 0x22f60a881031612 0xdc40918a851961 0x16445e4a8586e6 0x1e440bd876902ae) (w 0x39cc42848bd8172 0x5c405c87909c43 0x32c245ec8bd0f6e 0x27403d8469051a)) (q (w 0x32c206ac0d501ae 0x108445940d78642 0x3d7e14888fb1ce7 0xe5c06bc32501ad) (w 0x2a1403e80391ebe 0x21ac0078009002e 0x2a163db87690f22 0xe5c1b88d171961))))) (q (q (q (q (w 0x39ca68bc03901ae 0x66c23283af07b2 0x32c404e83711a8e 0xa44146807911f6) (w 0xe401d80d71a2e 0x38aa68bc7b711be 0xdcc1b88cb1051a 0x1edc68b80d50262)) (q (w 0x35c2f58e2081ab 0x32c404e8bc09a2f 0x1d668b8075051a 0xe41b9812708d1) (w 0x1edc54280d500ea 0x5a40af87910ed2 0x55c45e87db02ca 0x4c203ace1f10d6))) (q (q (w 0xe41b984691c5e 0x3d5465840d58512 0x3aaa093c0d5013a 0x49c07181310052) (w 0x32c2093c0d501ae 0x27409581319dfe 0x3b6465848bd81ae 0x22f4071802900f2)) (q (w 0x1edc06a80d7024e 0x1f6c0b4815f0ed2 0x387c4358157029e 0x1e407140d580ea) (w 0x1e6091811d072e 0x1dc5d7841f1165 0x32c41b883970272 0x38c07380290056)))) (q (q (q (w 0x35c31a88fb11be 0x47c04e813080ef 0x1de06b807900ee 0x21401586e70dfd) (w 0xdcc2348e2f0272 0x237c03b82890072 0x5a40af87690f6e 0x1d470f886b02ae)) (q (w 0x19c623407781aa 0x1dc3ed815319ae 0x1da203bc07502ae 0x5940bd87db16e6) (w 0x55c03a80770f22 0x1d431b88cc80eb 0x1e679a8d8a80ef 0x59c3ed863311f6))) (q (q (w 0x1d446681570ed2 0x35666b807710d6 0x5743db84fb0dfd 0x1d446680d50fb6) (w 0x1bfa06ac07710d6 0x12dc06bc9cf0d42 0x55c28e80e7895a 0x1d446688df01aa)) (q (w 0x4cc06d808481ab 0x39dc02c8c0c81b7 0x5e43b481630fb6 0x3543c8816f0f6e) (w 0x1d4466807710d6 0x1b141e982b880eb 0x3561b18c5880ef 0x37d2093c4a10a29)))))) (q (q (q (q (q (w 0x2442098c66f0c9a 0x7c457d413384e2 0x32520bdc3870706 0x42426d48b3830e) (w 0x2a441658f2c917b 0x11da542cb3f1223 0x9e45544b739386 0x3256316886c9783)) (q (w 0x26b268bc1e505d9 0x33144344e1f92a6 0x1552662c431085e 0x33143aa4e2b83ce) (w 0x346e68d858c998b 0x51a554c0591551 0x26e423c4e2f9abe 0x3aae69481549ce7))) (q (q (w 0xc8e1948323038d 0xca63bd80af103d 0x36c276ccbef1e65 0x58c4db4eff82c6) (w 0x58c7ae4f338156 0x39fe73f88f09eab 0x15d27aec21f0a09 0x394442c4575840e)) (q (w 0x34e610d8d389ca3 0x51a7afc16315d9 0x7c0414f7380aa 0x140c71b4f7f80b6) (w 0x3e0627285149c6f 0x50a7c1c12d0109 0x80c0424925924a 0x1abc4ba89a09f0b)))) (q (q (q (w 0xa4a4bac1450cd6 0x307a7c3c1bd0382 0x2e8a7c4c21904ee 0x2e8e137897100aa) (w 0x301a7c5c26f1e65 0xac43224c078b6a 0x3e3e0f48b5c9f1b 0x14420fcc1f90e2d)) (q (w 0x88c1a545118532 0x148c35f869a8e2f 0xb642a1808f053a 0x1f0235fc1d105aa) (w 0x26b44324f9182d2 0x122c24786c49f27 0x29d653a88369f2b 0x312a7cbcd7913d1))) (q (q (w 0xaec51f4c4b80ca 0x22406881f7045e 0x2eba0fbc0d3070e 0xaee20f842107b2) (w 0x136251fc5230a81 0x8ec7454f998216 0x3e6e163825b19aa 0x93218cc3190499)) (q (w 0x15dc1264f9d8c62 0x25b41fd424d83ca 0x98c1c386af0cd6 0x2254178825b1f36) (w 0x1943ec816700d2 0x794796805b0ece 0x21a446e8d17053e 0x87c633424d849a))))) (q (q (q (q (w 0x79456588fb049a 0x15de48a83fa849b 0x25b6188831b1d15 0x9360f2824d05dd) (w 0x34a20fbc1f70705 0x319e745824d0406 0x2ca27cfc00f0499 0x3bc5428fa18872)) (q (w 0x58c3078a3b11f6 0x31445487d9092e 0x3e7c4b388f31a0e 0x23f4633830f10d2) (w 0x93416f82e111ba 0x3a2a4b6c96d0f1e 0x25b64b68313063a 0xd2a48bc9170705))) (q (q (w 0xb7c4b682191f36 0xb9c4b6c24d05c2 0x2a1612682e303ca 0x9344b685931c19) (w 0x936542821f11e6 0xac6a38a3b1355 0xac021807c92db 0x342104a85880a)) (q (w 0x3d3442e4c6780c6 0x38361f685dc9a8f 0x3a2e3d9815d10cd 0xfac7a6c4b70a39) (w 0xbf441d4f9b89a6 0x383425b4f9f90a6 0x4947858bf29c1b 0x3834031851d021a)))) (q (q (q (w 0x383449041259242 0x10c633807c9e17 0x2fca633c40500c6 0x14740e38c6712da) (w 0x9e449081251e16 0x2a1455e412584fe 0xfac25b851d09f6 0x25b466b812492db)) (q (w 0x496490806304f2 0xeec11e8bf30085 0x17400f842100fa 0x2486706851d080a) (w 0x266411d834f16a5 0x2af47c3802b0856 0x147431b84fb09ee 0x3e6c50784b70c66))) (q (q (w 0x49449083f107d6 0x5743dc41259692 0x1d45d5442b90da 0x217a490c8350fb6) (w 0x92c16d496d9d0e 0x319e137824e950b 0x10f2706c2811839 0x3a1e23c847b089e)) (q (w 0x10e41d88d5f0281 0x136c26b842301de 0x265c19d8a4a9e17 0x3b8e77183849f37) (w 0x1547cd83390682 0x201a7cdc26f0683 0xbec64e43bb8776 0x3e8e0358920993b))))))))) (q (q (q (q (q (q (q (q (w 0x259a18bc497062d 0x3e9610f825d03fa 0x2b8617e8ae1131d 0x3e9e17d8163097d) (w 0x3df27d4c0af14f9 0x3df6539834b01de 0x3bc1a988430285 0x210e1378a731efa)) (q (w 0x1b1e2dc85bf0d8d 0x2b0a7bec93f0281 0xdc1f44fab8ab2 0x37c42138ba30d9a) (w 0xbec16c4f5b9eb6 0xcc27d7c0ab1f5b 0x3ec61368049135e 0xe1c35786cf1eb5))) (q (q (w 0xa7c1744f5b84de 0x9bc4514fb38622 0x68404248a384c6 0x2dc6af8baa9f6b) (w 0x9b4042876c9abf 0x9d41c24fb784c6 0x59c7604fb986a6 0x3eee13d81c69d83)) (q (w 0xa7e14f8f1304b6 0x1f5446381650f15 0x1f3c0b1896c9f7b 0x33a21cac3950f0a) (w 0x3a7445787951ac2 0x25b620988d10fbe 0x229446384c70f15 0x1e52452c8b70faa)))) (q (q (q (w 0x10b46ed4ce99cde 0x18b44e78d1114ca 0x5c16f8d63054a 0xb7c1528c3485bf) (w 0xb7e31782a50dfe 0x232a61acdf900fd 0x38441c2437786ee 0x1abc2d48d1190d2)) (q (w 0x376e338866b0e3e 0x39be47f826f10dd 0x1f3a656ccad1129 0x27c46f84d359a6a) (w 0x182c44449f19b4a 0x162a7e0c89b1f7f 0x1834478458b843e 0x25fc4224fc39096))) (q (q (w 0x16a41e98b9e92ff 0x7fc51d81c687a7 0x3f160578478973f 0x644b54fc78926) (w 0xb7e16f82ec92d7 0x7ac3d2836f1899 0xc441778b411b1a 0x2c6459f80bf05e2)) (q (w 0x3e7442c82a51352 0x222c44384911136 0x3f2631688990c66 0x41c566858716a1) (w 0x1f2429384c71112 0x29400b80c50aa6 0x5f40ef820b1596 0x3f2e59f8f9d10b2))))) (q (q (q (q (w 0xccc51d81071f7d 0x1e9459f89a91f96 0x3f243bf830d1682 0x18cc44588870922) (w 0x226444d8f9d10b2 0x11147df4fc98c5a 0xa9406582ef1542 0x2b2a7e4cfc91136)) (q (w 0x24bc7e5c019002e 0x24bc4b582ee925f 0x25ae7e4892f854a 0x2ba275ec0111d79) (w 0x28ec54880ef0872 0x226419984970596 0x149c4c285530bfe 0x2b2c05282a51c12))) (q (q (w 0x3e7442c8163110e 0xc5c44c4ae98efe 0x374c4c2831d1122 0x2b3459b8a3b046a) (w 0x1abc3358f5f01de 0x2ba44b3808712e2 0x1dfc44387c902c6 0x2b2c05f80cb018a)) (q (w 0x2cfc1788fcb054a 0x3e7442c88951d7a 0x2c146ec8c66862f 0x261666982cb0422) (w 0x38241a9851f1225 0x15644c28dd3189a 0x9bc44882f11132 0x1e92489cf9d10b2)))) (q (q (q (w 0x15345a08b0f06de 0x222c6e98c2b1136 0x18bc1898601063e 0x2cfc1788fcb1226) (w 0x77c0e48859112a 0xc5c0f581e5010e 0x18064b58f9d125e 0x1804489c5271c11)) (q (w 0x2cfc497831703d6 0x182444d431792d6 0x3cac3e446019126 0x1a066c68680925f) (w 0xa945668235173e 0xbbc59b82c703fe 0x307a4b5c2a505d2 0x1544214985868e))) (q (q (w 0x313662f897095d3 0x2e9262fc4910a29 0xb7c1734dd380aa 0x3766033815485bf) (w 0x31b255fc3b3157d 0x201a636c10900ca 0xc6c172480784fe 0x1d3a795c0bf03be)) (q (w 0xb7a7e4c3af094a 0x2ca27e6c1df063a 0x3b7406287d702c6 0x10e454f89d1036a) (w 0x1e345828a910a4e 0xc44165886711ee 0x3bc49c830f0626 0x7044e78b370e2e)))))) (q (q (q (q (q (w 0xc3c1638b3e861f 0x3b7423b430f939e 0xd1c3984b29914e 0x50c02a83169f9f) (w 0x5741c186af0cd6 0x3b6c4334fd1939e 0x1f5c59f82f11fa2 0xd4c08381090f66)) (q (w 0x3f3c56680ef010e 0x273a7e7c5dd139e 0x8ec6e74fd1967e 0x3af40f28ce504b2) (w 0xc3c4e783471fa2 0x10e459442599f9e 0x1abc2e789c31522 0x58c76e83831366))) (q (q (w 0x341c43388f70f1a 0xc5418e831b0fae 0x164c6e780c505e2 0x25ac56680a50432) (w 0x273c1a98fcf04b2 0x3e844884259861e 0x3b743eb8ebd02c6 0x23dc3c680c5114e)) (q (w 0xc6c4338acb1a0e 0x373c18a81d9063a 0xc3c46c82191272 0x96459b80ef12de) (w 0x2bd43d9430f939e 0x23e42ee86af020e 0x219c7af81630cd6 0x3e743c682f101de)))) (q (q (q (w 0x1f5c06580bf114e 0xc564e78b37018a 0x1ecc1a3c1070bb9 0x15412a865502ba) (w 0x2cdc7ce8867062e 0x2b2c0e482f10422 0xc3c043896f062a 0x1772187c9cf04b2)) (q (w 0x2cdc18787d70212 0x273c59f89cf04b2 0xe0c76d886e84b3 0x564576866b0d5e) (w 0x39b43dd88af0f2a 0xbc412c8609139e 0x3141a383531fa2 0x2b3407780cb017e))) (q (q (w 0x277a0acc9cf12de 0xc3e75e82231666 0x21c484807f0ed9 0x98c18782370432) (w 0x3af4178886f070e 0x1e5476b8e6d139e 0x98c12f8222861f 0x21bc18783870382)) (q (w 0x2bb433586af0632 0x22bc3ca81071dae 0x96430485dd1cda 0x3f4417080a505e2) (w 0x32c4e78ebd02b2 0x3bc0628009017e 0x80c3408f2c84b3 0x28ec398823504be))))) (q (q (q (q (w 0x273c75e8259166e 0x5660ac8fd105c2 0x244a12ccb730d5d 0x5645658fd103d6) (w 0x1547024159939e 0x20ec30b886685c3 0xc565bc8418861f 0xe5a0acc15916a5)) (q (w 0x1d5218cc28d064a 0x130c3d087c502b6 0x9f43048dce868f 0x2322261c24913b2) (w 0x39a430487b302be 0xd346f781071cda 0x18dc5a985dd02ae 0x1e345238e6c8b27))) (q (q (w 0x1ecc464817102be 0x37bc734468182ae 0x19646c686810c12 0xd9c1b4836b0716) (w 0x273c31b86310b26 0xe2e2ee8b5302ae 0x1f7c3ca8cd70ed9 0x164e0ae816f02e6)) (q (w 0x1d1a340cd3b1611 0x1964398852704fe 0x23443b689118c5e 0x1a04736816b02ce) (w 0x41c1b6836f13be 0x273c43785930f76 0xe2c2ee8b5302ae 0x59c48887648b27)))) (q (q (q (w 0x373c3408e6d1e86 0x273c083836d06de 0x219c2ee8b5302ae 0x1a061c585930c12) (w 0x39b43c68cd70ec9 0x1ecc0ae816f02e6 0x164c30488670d02 0x5ac46845938716)) (q (w 0x1a067a1860910de 0xc62488c21d193d 0xa3c0f043198342 0x244e0ce8e3683c3) (w 0x49249cc3a51ec9 0x58c64e41258346 0x291e0b38fb093b3 0x7e2576c1571b05))) (q (q (w 0xd2417141f98a5e 0x131e0b284c685c7 0x5ea016c3a70059 0x3ef4452417b8356) (w 0xea61d48938914b 0xaaa1c6c1670719 0x164c1a642ab87be 0x1824745493996a6)) (q (w 0x39b449c81071ef6 0xe2c2c985dd15ee 0x12b45ce438b96a6 0x1241368ee28b27) (w 0x121c1e485269273 0x6d40528445187a 0xe2c4e78b1d0282 0x2de62598b9c96e7))))))) (q (q (q (q (q (q (w 0x9d404387470ec9 0x98c3168e4904de 0x327e0348f0a993b 0xec41d9841b1125) (w 0x173421c84d508f6 0x2dc64e852711d2 0xbf447b8b79036a 0x26f435783850706)) (q (w 0x1e345b9866f0cd6 0x1ecc41883631eaa 0x5644e7886711f2 0x2d4c08380ef0716) (w 0x106c6b04c9d8bba 0x10e426a847b0762 0x26f44e785270b9a 0x17740778b730cde))) (q (q (w 0x32743048839016e 0x4c5dd441b82b2 0x1d1c3b6825f04ea 0x2eee29e826303d2) (w 0x2eec043862d1cdd 0x3274304886f0836 0x15450b889a8837 0x376c2bf8997008a)) (q (w 0xf540484bbb8c12 0x158e2b183a1079e 0x3e54672c62f11a1 0xb6c14e80971906) (w 0x376c5dd840103aa 0x16d429e862d0ac6 0x3bc2628335139e 0x19bc4de864d110a)))) (q (q (q (w 0x1a6c32580b70bce 0x1c3c342867b0db6 0xe141af835b0cee 0x17745a981070f76) (w 0xe1c17c87fb11ca 0x1824437866b0d5e 0x21c6c789688803 0x134423d8d61193e)) (q (w 0x23c42e6843909aa 0x26f41c589cf0a4e 0x2dcc33886950cde 0x2dc2ee80ef16a6) (w 0xd4c20081591072 0x2de40da841b070a 0x19ac357886f0716 0x3274304883916e6))) (q (q (w 0x273c2ee80ef02b2 0x122404580d08803 0x6d434d8b9d053a 0xd6c0f8841b0cf6) (w 0x2ac16b8387045e 0x1e5417d82c51f5e 0xe2c4e785b50802 0x41c3dd886f066a)) (q (w 0x193432e88e50ff6 0x2dcc33586af0cde 0x56464e86091072 0x22e2ee80ef16a6) (w 0x2e742e484891511 0x9bc0ea4401888a 0x11ec24a853f03f2 0xa7422b80971906))))) (q (q (q (q (w 0x19dc34d87270d0a 0x37d449581f10cf6 0xd6c20081b5016e 0xbf41c38383045e) (w 0x26f4357808b120a 0x19bc33589290c9a 0x20e43fd88e516e6 0x3274304886f0f76)) (q (w 0xe2c4e785b502b2 0x2d4c08380ef066a 0x18dc740408b8bba 0xed20f8c90508e2) (w 0xb6c29f8561085a 0x1b6c33f843d012e 0x1b0c1d189dd0e22 0xf3c28a84f108a2))) (q (q (w 0x8be31b88d0812f 0x17c42fa81fb012e 0x270421c85c90b9e 0x16d448281f108ee) (w 0x22c262838b139e 0x19ac378864d1252 0x2dcc33789bd0cca 0x1eec23880b701de)) (q (w 0x23942ee8b53020e 0x22a04bc08b0c62 0x14cc2fa41f18c62 0x18dc464440188ee) (w 0x71a22bc4910837 0x23da299c3250642 0x326c20d445788ae 0x1ecc0f884570837)))) (q (q (q (w 0x19ac37880970c12 0x41c077838b16e6 0x25e5a9808b0bba 0x13620f8cbdf1061) (w 0x273c2e4834d0a5a 0x209222bc5dd16a6 0x198c39c8111055a 0x2c745d58093005e)) (q (w 0xe0c53f86af0cd6 0x21bc17e834d06a6 0x1fec44280b7066a 0x320c74084c50c6e) (w 0xbf4547456388e2 0x3a0433dc63710de 0x1ae433d467f88e2 0x115c21c85630dd2))) (q (q (w 0x16d45a98097120a 0xe2c0ac81f1139e 0x37fc2fa467b8bba 0x1da342c02f0dc2) (w 0x13b432386490e52 0x21bc33487bb01e2 0x14541ff868505fa 0xbc33f867b11a2)) (q (w 0x1bc43968b1d1756 0x270c35c89630d52 0x115c21c85630dd2 0xe2c4e785b5120a) (w 0x25c5a983350bba 0x1fec442815903e2 0x1ce4542407791ca 0x115e437838505e6)))))) (q (q (q (q (q (w 0x115a2b1c63110dd 0x2dc19a85b50c62 0x2c745d5802f110a 0xe2c354834d06a6) (w 0x25c4e7860900ee 0x115e5a9815903e2 0x18b47378b331035 0xd441a6823513be)) (q (w 0x39bc043467b84c6 0x149c2a5862d04be 0x19ec2f08c190c0a 0x18c4437838504c6) (w 0x115c3748c830912 0x114304807705e2 0x273c21c838b1756 0x7c404b834d06a6))) (q (q (w 0x158a22bcb5302b2 0x182403b84570706 0x25c1a683530716 0x115e5a9815903e2) (w 0x19ac331802f1755 0xe0c53f86af0126 0x10846b04093816e 0x11ec0e483b10aa6)) (q (w 0x2dc4d889c305b6 0xe122b1cbab008a 0x1ce42b186af0cf6 0x2eac022802f0202) (w 0x221426283350b6a 0x2094088848b06a6 0x239c19186050bc2 0xbcc1a8834d046a)))) (q (q (q (w 0x11c474e863110de 0x34a407545638912 0x206c3b681950052 0xe1462c8fb904c6) (w 0x158c049467b86a6 0x19ec357866b163a 0x39244ef88250222 0x1814437862d0bc2)) (q (w 0xe2c74e83230c62 0x11c42ee84c5066a 0x1dc3fd88e7110a 0x8d41a98489139e) (w 0x7c404b8351069a 0x1dc6728b5302b2 0x2d4c3a387308647 0x5640f8809708e3))) (q (q (w 0x2904009825e8ac7 0x3ad20e6c1cd1976 0x1aac7a2886f04e2 0x8444ef81cd010e) (w 0x206c456889a839b 0x21bc72486ab1d82 0x1db40e683670c5a 0x1dc05b838b0ac6)) (q (w 0xd441a6823506a6 0x2d4c0ac81f1012e 0x3c42168056839b 0x23443358b1d005e) (w 0x92403686af0c5e 0x3e1c14b83851342 0x18b443787bb1c92 0x2d4c0de836706da))))) (q (q (q (q (w 0xd4c3fd8885016e 0x226a02bc263046a 0x1db41e38e491d82 0x9fc520828110de) (w 0x25c398406d84fa 0x9c65a9815903e2 0x2dc02b806d13bd 0x290202bc23506a6)) (q (w 0x15c138406d8772 0xd3403b838b039a 0x5640f8809706a2 0x1cc45a9405796a6) (w 0x1ae44b18456839b 0xc8c03489488773 0x1ba423d8c831ac2 0x10e44ef82710772))) (q (q (w 0x15c29385cd1832 0x273c03b88f9016e 0x25c1a8834d046a 0x15e5a9815903e2) (w 0x9c203bc26d1e89 0x18b447b42718492 0x1abc724838305fa 0x5144d0866b04ea)) (q (w 0x1ce43358b1c8647 0xbf457a8a7f0d5e 0x30641b688f70f66 0xcd44e785b5055a) (w 0xd4c304887d016e 0x6c21b8e488773 0xbf447b862d0c5e 0x1fcc26283350126)))) (q (q (q (w 0xe2c1a985dd10fa 0x5640f88097069a 0x6e02b860916a6 0x9d447b862d1c91) (w 0x1abc1c1838505fa 0x44400d8b1d0cd6 0x149c47483b9104a 0xd4c4338323008e)) (q (w 0x2dc5a98097069a 0x18241c5815903e2 0x12c4498a1700ae 0x2dc1c58323008a) (w 0x7c404b834d06a6 0x18244338b5302b2 0xbe40ea401b80ae 0x191c53f82db0d0e))) (q (q (w 0x2c7401780f10e72 0xe14357866b1362 0x1ecc23882631342 0xe2c2da82ad06da) (w 0x21f43f980b7066a 0x7c404b834d06a6 0x219c1388b5302b2 0x15c304801b0eca)) (q (w 0x11c2023c9cf0a7a 0x236402381c704fe 0x25c1a8834d046a 0x21c5a9815903e2) (w 0x182400d876504e2 0x84094404780ae 0xd340de827f104a 0x3862049cb5300b6)))))))) (q (q (q (q (q (q (q (w 0x3cc47b8b1d05fa 0xdb41dc8c190f66 0x11c29380931b9e 0x273c433801b0eca) (w 0x8d402b86090716 0x7c404b8351069a 0x9c40438b5302b2 0x11e2618d1e8037)) (q (w 0x24e1d9804b1abd 0x1d92094c0691665 0x4a44498093008e 0x149c47485cd0872) (w 0x23640e3838b139e 0xd9c26180570c12 0x25c1a8834d046a 0x21c5a9815903e2))) (q (q (w 0x23da023c01b04e2 0x326c0eac4910c62 0x19ac37886371192 0x77412f8045028a) (w 0x1ecc0e384c3008e 0x8d400d866906ce 0x9c4043834d06a2 0x2dc02b860911b2)) (q (w 0x7c45a9838b012e 0x2f2412f401b82b2 0x7a46a68b9d144a 0x149c22286350c62) (w 0x7344e785dd187a 0x19ac378841a808f 0x1ecc5ce8b730912 0xe2c02380ef020e)))) (q (q (q (w 0x6d42ee81f116a6 0x23e44e781590036 0x2a4c66488c880af 0x24cc2528ab111ee) (w 0x137c2358c550912 0x15c0458aeb09b2 0x149c4a581f10716 0x11142e485cf187a)) (q (w 0x56400d81b50bba 0x33244684057939e 0x129455889051526 0x11ac62a84891266) (w 0x22c57584d909be 0x149c4a581f10716 0x11142e485cf187a 0x56400d81b50bba))) (q (q (w 0x22e02b8609139e 0x1e5452d86311209 0x121c33780c11252 0x2e741e48b730912) (w 0x1824045804701de 0x172429385cf00ae 0x6c0da8445187a 0x5640f885dd139e)) (q (w 0x42468187308037 0x2d4c2ee801b1cda 0xbec12c8382808f 0x15e3ca80af10de) (w 0x424045c0b919c1 0x1cc404bcb530bba 0x177400d8e6d0212 0x1b40e341cd96a6))))) (q (q (q (q (w 0x33fc2358527075e 0x17342e48aeb1672 0x88c4e7894b14b2 0x4241a88af7046a) (w 0x2d4c2ee801b1cda 0x96674e805680db 0x1ecc2ef82fb1681 0x964304878d10ce)) (q (w 0x18bc0e3836d1bf6 0xd4c2938a410c62 0x1940aa8017046a 0x39b42ee8b530212) (w 0x34a4316880684b3 0x4240328155002e 0x37ec73685dd16a6 0x10e412c8c19038e))) (q (q (w 0x6d40e6822300da 0xe2c0ac81f1008e 0x4241a88af7046a 0x2d4c2ee801b1cda) (w 0x2092138c9cf1296 0x30641388193181a 0x10e4032815104b2 0x252c0e6822300da)) (q (w 0x8d40f8838b139e 0x39b4084835115ee 0x6d45a985dd0036 0x2412036c159008e) (w 0x15e3ca8057092e 0x2bc1c186731651 0x18243c6886711ee 0x172202bca9300ae)))) (q (q (q (w 0x2bdc4e78a590a5a 0x177400d8e6d16a6 0x42439841cd80da 0x2d4c2ee801b1cda) (w 0xd9c2618eaa84b3 0x96404b805700ca 0x6d403681cd0872 0xd441a98235008e)) (q (w 0x6c736810915ee 0x5645a985dd03e2 0x414511401b8716 0x15e0828d40808f) (w 0x21f4036c6171079 0x7362488cc8812f 0x1f0212cc3c7143d 0x9940fc427194f6))) (q (q (w 0x317a1c5c3070647 0x2dc6d743b9934e 0x115e4be84788837 0x1bc44b189c31756) (w 0xbc39c446b8df2 0x2eac58e86e106b6 0x1ae44b186a90706 0x92e1258df488e3)) (q (w 0x3a2261c4451685 0xc0c66441198232 0x158e63289ee8a5b 0x5660ac82a51305) (w 0x1f643ea8dbf1409 0x1f7a2efc7cb0fba 0xecc4f845e19e82 0x3a2477487848c0b)))))) (q (q (q (q (q (w 0x1f3c09387dc8ce7 0x19ee2d18a86824f 0x209a12ecdb304b9 0x307a33fc7830156) (w 0x7f45a646858436 0x1aae15787388d37 0x1f72393c72f10d9 0x3e7c40e472984e2)) (q (w 0x21a417e88fc8e5f 0x364c3ee48079066 0x103c4cb481b8faa 0x80c0d248ad98f6) (w 0xbda0d2c1d91dbe 0x294c1a549498156 0x1fc43e749838d5e 0x287e272889a8fe3))) (q (q (w 0x288e3ec80551129 0x27f43cf836310a9 0x7445f28a2a93fb 0x43c09a4a259cfe) (w 0x287e50f88889457 0x11d2529c2811f75 0xbf453f4a7b8766 0x2a260c18ab8950b)) (q (w 0x112626d844909b9 0x424035863d0449 0x2a3e0358a691f2e 0x2a4e16d89b908f5) (w 0x2252594c01912cd 0x2dc3ea4b399d1a 0xe2441c4b43905e 0x3f0c2b886dc8713)))) (q (q (q (w 0x20bc057878a8dbb 0x1d7a5a6ca7b08ee 0x5d43d5885f02e6 0x144e289847882eb) (w 0x211a50cca1908f5 0x20fa5b9c8e50c1a 0x3d2c74b4bbb9e2e 0x2f7c3068e4297bf)) (q (w 0x1c1c5dd862d1d2e 0x2f7e5a989ab0c5e 0x2d4c606c7071355 0x31ee383889a98ab) (w 0x70c7384c9d885a 0x3ab264fc1c5037e 0x10c47634cbb82ca 0x1e7c30687ba99c3))) (q (q (w 0x46608c80ea99cb 0x11d46418d131685 0x2d0e23a8dbf08ee 0x1f72681ce3d0a29) (w 0x324689c771061a 0x34ee17882e91b0a 0x6d208ac3d10229 0x360e2448491173a)) (q (w 0x361613c827f1979 0x18dc6524d219a42 0xe541b58e88994b 0xdb46904d8f8f9e) (w 0x34866c786371e9e 0x41c1a582a30dfd 0x25e46ca8c051b0a 0x348419a82491cda))))) (q (q (q (q (w 0x3d3c7448d6e9a43 0x18cc3ec4d219a42 0x55c7bf8d209adf 0xd2c1518dba9b1f) (w 0x9243ef8e6d12f2 0x9824bccd85066a 0x9145ad4daf83d2 0x17243e684d513ce)) (q (w 0x1f7c30387db0c16 0xb041678e6d17a2 0x363c1438d8512f2 0x163a122c1571a42) (w 0x2dc56142c18422 0xb2407242cf8766 0xa6400d497981d6 0x2d6e24b8eac93cf))) (q (q (w 0x22dc45f83b31359 0x207c0b387509a43 0x21740b3875c9b0b 0xec45e58f148ebb) (w 0x36ee7d280869b1f 0x1f643ee8dbf1ee9 0x1f640ae87b49bb7 0x1ac40ae87289bff)) (q (w 0x1f7424b87709c0b 0x1e747ce87a09c33 0x216271bc303061a 0x8dc4b7492f925e) (w 0x2a5c0204e3d8482 0x38de71b876e9d17 0x3a364e782a30035 0x359a74ec6331911)))) (q (q (q (w 0x129c2414d3f9a7e 0x34dc78d44a78882 0x1dea1dec525077a 0x34de3b7878502ee) (w 0x293a755c16f0f55 0x181c4374a4f80d6 0x2a9402c8cc49d83 0x1a7c0098ad8998b)) (q (w 0x137c62f8c949db7 0x2b2c5ef4c9589ae 0x357c248881f10da 0xf9c64a843914f6) (w 0x1d5402d80871be6 0x1b4c3788c77085e 0x19bc338866b137a 0x1f1400780450286))) (q (q (w 0x2164432885b198a 0x333434f8c6f1e2a 0x325676d80110026 0x3e541f4874314f5) (w 0x2f6407d84250d9a 0x357c40f8acb1076 0x1b363f3885710c2 0x1bc40a284730a29)) (q (w 0x106436b86cf12c6 0x137426c83e709be 0x3bc36687438872 0x3c2be8045192a) (w 0x216c2628cc50f8a 0x31bc78a885910ca 0x440098ccd0d3e 0x3af43f646cd9db6))))))) (q (q (q (q (q (w 0x183436b883b12c6 0x13741f3886f0832 0x1fb6637885b008a 0x207c64acacb1e45) (w 0x42a76fcd5f1dbb 0x207c26b8acb09f6 0x3bc56d8b1707ce 0x11476f84390fda)) (q (w 0x216c3e28011001e 0x28fa771c85f18de 0xf944ee85570cfa 0x135c1fe83d1157a) (w 0x19bc56d870507ce 0x113c3f6814501de 0x16d4022843908e6 0x215c43088630afa))) (q (q (w 0x219442d87c5000e 0x1b34771848910be 0x3b6c42c8c6f1e2a 0x4c6668cc50d3e) (w 0x3b6c78a8edf0022 0x33143e2800f008a 0x333434f8c6f10b6 0x3cea1e8c0110026)) (q (w 0x13ec55e8f4f097a 0x113e0ab886309ee 0x258c3698315028d 0xc5623c86e90dca) (w 0x122418a80b71db9 0x216478a844f0a3a 0x333442d87c515b2 0xd4355431582ae)))) (q (q (q (w 0x10e40a38df51526 0x207c26e80b703a2 0xf9c41d8ebd020e 0x1aa436984190c1a) (w 0x11437486e512c6 0x31bc42d88570b6a 0x207c05b8512889f 0x21c437844f192a)) (q (w 0x17402d88591e2a 0xc5442f8c89129a 0x1a7c637885b07a2 0x33344328cc50f8a) (w 0x3c00880070026 0xd9c7264315808a 0x113e1b38c1087a3 0x21a43b381670fb1))) (q (q (w 0x144e6c287c088e7 0x1aae2a785fd177d 0x35447468d1f038d 0xb3409b46cd94ee) (w 0x28fe7ce830e8fdb 0x28fc7ce83f11ab5 0xc5c37f4a3f9692 0x1c1c51f8a938826)) (q (w 0x104c18b89ce9823 0x28fe6088a3f192b 0x304613680491749 0x39264ac7071929) (w 0x17fc16f445d88ba 0x2a4e64a8a92998b 0x1f3264ac49108e9 0x3c51c475d8eba))))) (q (q (q (w 0x5660ac86fe8f9b 0xbb4177820b1b21 0x58c3ee4a398a6e 0xc441724d518f26) (w 0x39362028b489b0b 0x1152549ca9317bd 0x98c7184455878a 0x38e2718c3870706)) (q (w 0x118c22e4e398622 0x273c18b8b5288bb 0xc5c4d54edb8826 0x3b6c20987070dfe) (w 0x6c1528b529db7 0x2a0c0434edd939e 0x3b7e0658ab29507 0x1e52771c2a50829))) (q (q (w 0x3c2e3c18ee98c16 0x3c5e38489a518bd 0x16ca78dc70b0a8d 0x9ec12d4f2d8816) (w 0x1eba7a0c1e50432 0x1f4e43187d302ba 0x147455e860b1a8d 0x3d3c2568f7b0fa6)) (w 0x3d0e7ce894d02ae 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,1805979736741134346),(13,1917106),(22,72845750544066088493457553),(30,7563957798873827778696),(32,1094496220117393614),(35,986375740105891990),(43,120407261962397),(48,113813010768017),(54,12483125315),(58,16241279009),(59,19646778751849431402987537),(60,73145915760945115182284913),(67,1425454),(68,708186330525489717430808944659),(69,96217939001497),(72,846853145309220565352855535686),(73,255041945254986797511415685137),(75,15704997955),(83,91280651564806763794784270),(88,117570471175457090184601610),(106,96718677764131256539545629),(107,133056008208589),(109,4462667431979057076604786407776396),(115,1089996469250498713),(123,8855256894083166642233),(127,86441553801713007995387935),(128,282277532887434866873424109578),(138,3166841946426044110890936057734487742502641690),(139,819708462857895969),(140,65288783368159464466333832),(146,8412728721339046895761),(147,871584749322576784880501506073),(148,113811266068649),(151,14832607381),(152,10588822942266880737311),(153,11142342353119804121105),(159,299598114081900267279946555406),(165,720663361889706129),(172,15705260215),(186,1008911880117420065),(189,1012731670813146649329471381536),(194,106115422740637),(205,66498041368780108440174737),(207,4564002723181297032928555589623839),(210,8966176068551893704873),(218,1753174),(219,14351864159359312584731),(220,122105197422654854925770786),(230,36574286124867380379582496),(231,13208413748962376736809),(233,886453927976544622506295017512),(234,8633945479504779223127),(235,1324114369164148775),(240,8892371075658583056529),(248,15704965174),(251,239478555724302879372056982676053456799775627191435274),(252,277330306866150144393750085666),(267,10994736881380184383498),(272,8707921672960638042284),(274,1053944579131490446),(279,12953026656),(280,1013409977018531857),(284,1094503917570736158),(290,6899870500373311791134),(291,8892389092256384262289),(293,93694961005834405492809743),(294,1080966727188471920),(300,15503843503),(302,8855495625549576224910),(307,9150666051479267631279),(309,129207314800655),(312,7084369466306188484638),(334,11289920815357093109778),(335,596756014607177867081553363110),(341,5030636817228774789258891844960406),(347,12215115830),(348,931043344219167655751412547668),(349,1026942225639661710),(352,129207784521771),(354,11806208974138932191257),(359,257522661221303457866307723295),(367,1121499123901980838),(368,31074314865996031844367802333183344671),(369,6899906540717217112215),(373,888878731603387024313852297264),(379,195611453197918226425913270294),(384,1058470720894754958),(388,1085496717511073962),(391,128655746875456),(394,1094503914953367616),(395,133603213631566),(396,869298093518168209),(401,2271889873847502041422045460684834),(404,7084369463005371957271),(406,129207784317098),(407,1116994424628682904),(408,11806208971939372072977),(416,23878683279857277890461727),(419,864778000343892001),(426,11806208973589243494429),(428,7084252354570109820987),(430,1058466322848276639),(434,2515266397298923014271456770277404),(443,8855446079355061403737),(446,113811198894239),(447,133055538454671),(452,12483739702),(453,20106845326120700079711506580979965986),(454,34155069282441684479819793),(457,131953878761569),(458,1008911880251703329),(465,14794739153262386675778),(468,14430052505),(474,1468229558850879559),(475,972895730905194646),(476,11843354684208932642848),(477,8855369511014033899617),(478,1094503917571203273),(488,1094480824873951386),(489,61146921975065661993044060364001869858),(493,1094502817254269129),(500,12175328519691929477130),(507,1053962173465305230),(509,10551893412126692425745),(512,511841506800300719987525046715560516452374),(513,1013428126947156118),(515,129207784546474),(519,1080969473349263407),(522,1094498968896454834),(525,103366957998188231465033759),(526,871584749101432061770966245408),(533,9150449837458353037343),(538,127005942538393),(542,12470512453668838203410),(548,1089991520709853338),(551,1094480824873951402),(554,14430101663),(555,12618505239924549271567),(556,4464548965583463874585),(558,7859263322892843270280),(560,1117015867252736089),(563,8966176086146227331247),(564,869295894763380881),(565,874048232893662331517752565782),(566,26599578080260235488075790),(568,589388002770738417019819339684221330645021),(569,8855301933380123099169),(576,972895731106103367),(589,123314123386405014953541657),(590,74962256293718159898493070),(591,1089994818707390578),(594,1121521666105204940),(595,1094492921246458006),(602,75264561522086766345658570),(603,1026944424662892697),(604,1121521666105114777),(605,1008892086759727135),(607,16926990841650492131713038),(608,1117015867454570701),(609,1094501717742641302),(611,436899197472727065),(613,66497856833787026402918545),(627,119857237205085),(628,123159933321309),(629,123315045737123898500644930),(631,122408351372412926619615298),(634,2515266406971510306941989988876316),(642,11806704430571753766944),(643,73450656103665879947215002),(644,1094495120471548054),(645,8486322008206566809616),(648,11437787561850562945079),(649,7084369466307731963937),(656,8670987648569691291822),(657,194621209395299),(659,15705358563),(660,16242229475),(661,16242262243),(662,299616551934913580619228512281),(665,1026926830329102489),(678,7896134288640320413774),(687,7627097172625338603273428251639856),(688,13282160193960348811304),(689,127008761372879),(690,59822521789457141373682874577469112358),(691,1121524408642306150),(696,1035941176475836487),(697,1117024664621465800),(698,1117024664621465777),(699,11843165497286361038865),(700,1117020816129196200),(701,1117024664621220008),(709,1062978719843836079),(713,1094498419207757977),(714,10588894999310626013198),(715,14757953769650516557876),(716,1639378441399517228),(719,1058458625931436205),(720,8855504637145870639246),(721,131957301805228),(723,963870386419859479),(725,14508844018487257410486286),(726,12483543070),(733,93696068076206599713513494),(747,15503843473),(750,1917146),(751,7261716728910819203424703360581662),(752,711647914283884559),(754,136355885252788),(756,129206173704365),(757,7121285486749087408273),(764,68613513974664914764382374),(765,72542670417323554285297694),(768,15705161806),(769,65289853522512868277403784),(770,255041945144283810672975011862),(781,14352125398379102158906),(787,15503843343),(797,1751936541212688394),(798,13892903054),(799,1769950939722170378),(800,1787965338231652362),(801,14315123789751604543522),(802,2312442300355490579888528234397714),(803,1823994135250616330),(804,1842008533760098314),(805,15089887040847405711394),(806,3449143),(807,1400676665629884454),(808,3514655),(809,3547439),(810,750248187656341085507639566350),(812,1117026313418735794),(813,3481873),(814,3449113),(815,3514649),(816,3547417),(817,222849156487367541195838472202),(818,188030850195478),(819,3416349),(820,869297544366366874),(821,3383583),(825,8264852999535111446559),(826,26599578134303431016497166),(827,14499591230488700059682),(828,14647165183078376472610),(829,72544220164525770350887084),(830,3187043),(831,8043600154838469697559),(832,1053965470992179231),(833,3186983),(834,129204428857517),(836,3186987),(839,1040432681274704047),(840,10551974489564368805902),(842,3481903),(844,119859653353536),(845,100617193595030),(847,14631305280),(848,8929282601297611768013),(849,1400655222267117600),(852,3547447),(853,1080990919330308294),(854,1040450275608486038),(856,9150404801458388541468),(860,3547457),(861,1085496717980950733),(862,871584748658485019619367772192),(863,487335859328077714710117989813254317572143),(864,2908499),(865,14942313105852063088706),(866,15052993570294320398402),(867,4464630027627306311705),(870,8412557567510642303118),(871,3383631),(873,3481935),(874,3514703),(876,3187027),(878,569514684613642303519270297682),(880,11437373169657520209951),(881,96718234826095207838384153),(883,1026942225773822109),(885,3383643),(886,7564079388915934544008),(887,122408203798455938494070850),(890,14832820437),(891,222109000089699),(893,927847636714397726),(894,1040451374918820039),(895,1982682),(897,3383655),(898,3449191),(899,15772377295),(907,8633923006042299809964),(908,100617260548239),(911,3481969),(912,1080993118353596618),(915,9150593972440189042721),(916,9150449851754554531870),(917,2454431560583041301546289728946210),(919,9150449853955188408377),(920,1053945129088696474),(921,8412557571909225906326),(924,34456821090472030252523530),(925,968389380955103382),(926,14698537165),(927,1117012562409168989),(928,3416445),(929,36390740115877699198442736758254985230),(930,127008090284191),(931,127005405601937),(935,118761685852343),(940,7600923336367873310753),(941,8357145076113027251948350610014240),(942,8043645194136902647841),(944,6494033124652764766344),(945,8633859946850014077069),(954,8855495625551522644155),(960,1020100375767547252664519032864),(991,1058472916629209118),(998,1695895),(1001,1031429878388588577),(1008,2515308503280075497729613917339700),(1014,66497598520821549844570252),(1015,539769061058762446553242501160),(1016,8265069173412978876431),(1023,96718529974000387191210001),(1026,103916332564659),(1027,9150666030035837517881),(1028,8264961087019841667105),(1029,23878056036510077672480790),(1030,1089973376687325334),(1031,1085496717980852429),(1032,8670987640872774353070),(1033,13893181582),(1034,1121523315976560841),(1036,127008090284215),(1037,931005871429635980159749652510),(1042,7084391996402779259034),(1056,8265105217604838694970),(1057,463043376060961994285355622414),(1060,837768498281513018),(1103,14206428078128464511811598),(1104,113811266068646),(1105,747675611052908593),(1106,69521499751088576540115046),(1110,39881018525342561399556333858569052186),(1113,1013412731167154326),(1118,990912328102273183),(1121,4543799557155107736773363735101585),(1130,1035926881885814886),(1155,1094495120471548102),(1156,2398328957001978265617),(1157,1094502817254269082),(1158,1117005965339533409),(1159,1117024664017289336),(1160,1085496717980688557),(1161,8301958157414907936913),(1162,2629919),(1163,19647258430245742634549270),(1164,2548015),(1165,100617059385495),(1166,9150621011627119288416),(1167,9150593972441799458873),(1168,86447125146319662665621518),(1169,2941215),(1170,19647110820264355939172366),(1171,102266998014131),(1172,3449209),(1173,26296202859679909463449626),(1174,36574286196933771651383344),(1175,7600923336368410181665),(1176,1094503917638443206),(1177,1026940026482163865),(1178,3383599),(1179,3088671),(1180,19647258389713345988214801),(1181,1697910392007360544),(1182,11806479192865622130720),(1183,2892063),(1184,4464580488031405129753),(1185,1896081971361808440),(1186,2892087),(1187,36573843430029008950460454),(1188,195611453197918226425913270297),(1189,16309330098),(1190,1008911880251736097),(1191,11437445227251558137903),(1192,36574286084320138245832736),(1193,3481959),(1194,2629935),(1195,1058466873409683663),(1196,129207314800711),(1197,1040451924875927757),(1198,74962256293719262832951494),(1199,1094495670428688586),(1200,129206509478030),(1201,3547423),(1202,13893157009),(1203,1058448728514674830),(1204,11142297321521979711530),(1205,1094477526070411414),(1206,4665508870660845252996294051749920),(1207,1094478076094898346),(1208,11806425149669892284448),(1209,8855419025868775497821),(1210,549912921612689062071761653171611609776142),(1211,13892698183),(1212,7969808679346279465096),(1213,113810124972103),(1214,13892116495),(1215,123159933567072),(1216,1026938926232289433),(1217,124526259304324568889884704),(1218,851283145722814619),(1219,1008893187613794337),(1220,127558852591791),(1221,1013397337400287374),(1222,968374535870169230),(1223,11437526296992653131814),(1224,11806479192865622130736),(1225,74961665925842512922214550),(1226,36574175493949131160223792),(1227,14508844018487257410519054),(1228,8855301948225745174700),(1229,1013416029701980302),(1230,7490080713748104462364),(1231,10604142622),(1232,19647258394216945615552526),(1233,968376734893449369),(1234,3514721),(1235,2892097),(1236,1117026313418793143),(1237,1786042),(1238,13208413754460270772294),(1239,1445681871819423758),(1240,3383607),(1241,36574286084320138514333728),(1242,2629943),(1243,19647073926779507122053142),(1244,2810167),(1245,136905438937184),(1246,3449175),(1247,2810143),(1248,26599578080260235488083990),(1249,3383639),(1250,3088727),(1251,2547999),(1252,1292563332980850710),(1253,1891538234929102862),(1254,2810191),(1255,1982698),(1256,1040432131183337622),(1257,9150593984536427307062),(1258,2892119),(1259,1026926829993599151),(1260,2398324453952106733582),(1261,963869287847886934),(1262,14315123807345938333762),(1263,98967590600828),(1264,1589806406616612896),(1265,986391133402873998),(1266,1058448728581857446),(1267,1916979),(1268,932341340804694166),(1269,1094504467595583658),(1270,19647258394225192422604814),(1271,127008023109774),(1272,23879015370789649801011222),(1273,1085494517078286505),(1274,136355885252797),(1275,1044962120432017583),(1276,1040432130981970062),(1277,100617327722526),(1278,102265050898493),(1279,123702105399360),(1280,1058452027854921882),(1281,1053928081825734717),(1282,13208413754460270542886),(1283,19647110820264355939139598),(1284,116560246309013),(1285,9150593986187239162008),(1286,14508844000472858901004302),(1287,128654740144299),(1288,127008090284182),(1289,8892371093802672767112),(1290,11843201538727830872090),(1291,15503843470),(1292,103371238160766872184209430),(1293,120406858686539),(1294,1008911879848984609),(1295,981897974974750798),(1296,14430101679),(1297,8855364983772758269967),(1298,1035947773276839975),(1299,8080646800016091431062),(1300,1116998273120780461),(1301,544759510679549847462653173908),(1302,68916704763853643288092822),(1303,103366643761203),(1304,767579650770084912868771586086),(1305,118211393175694),(1306,7969898772231695442056),(1307,1544801199621603384),(1308,8597025012095827361942),(1309,102816753819802),(1310,16624574905800796888285198),(1311,13893034048),(1312,1121523314097250473),(1313,13872496542762679066649),(1314,1400686012351053880),(1315,2398328957002448101393),(1316,9150639008432972570679),(1317,19647258394225192691040270),(1318,13892837530),(1319,113811198918815),(1320,8265127745504016564378),(1321,1085492866602901679),(1322,1116976274834137143),(1323,61661710828964941218824328),(1324,990912328639144095),(1325,13872496542762075086873),(1326,1062978719844098255),(1327,13208332681418425950255),(1328,113810192195734),(1329,594269253716565678909459382412),(1330,1058466322848465038),(1331,8486213926217247629345),(1332,129207314800782),(1333,57128054056024804384047118),(1334,1008912425846169617),(1335,927820695659618382),(1336,927827290380312637),(1337,463043377573595008880301309966),(1338,931005871429744064899861381174),(1339,1058448728581857422),(1340,1053955570086527073),(1341,12618036865563303231567),(1342,279794095952431733781381193750),(1343,19647258430258388293386262),(1344,103915594293390),(1345,93469830922286),(1346,36572404390318332344270870),(1347,8707921672962785788108),(1348,100615985537169),(1349,1058466323049865370),(1350,1693481561116835896),(1351,120410416210079),(1352,1099011913835569335),(1353,16711803063),(1354,91819892490382),(1355,1094495120404332698),(1356,1058469622188712090),(1357,8412728729038447386839),(1358,1058469622188753101),(1359,1094501717473976503),(1360,14430126247),(1361,8412710711340798935190),(1362,864778549226750016),(1363,8929057396574412693618),(1364,7084265875267885064256),(1365,118211594494102),(1366,1080969473349509184),(1367,8855301946026721869968),(1368,1026944424662982860),(1369,118211594543254),(1370,8080646800015419990166),(1371,1116998273120706712),(1372,100616052662417),(1373,96768432914478),(1374,1026944424931451080),(1375,12618523262569463603279),(1376,986402131606552718),(1377,31435871654542306642878486),(1378,1693488158186733624),(1379,133605831188693),(1380,1042418959786412277015595376678),(1381,1094477526070509718),(1382,1094477526070542490),(1383,869297544030929050),(1384,8486186851289478258712),(1385,29319845722916825407553568),(1386,133605831123122),(1387,1094498968963555482),(1388,129207314800838),(1389,23879015370781403396653070),(1390,8929070911221921120426),(1391,12986944727638752886809),(1392,36572404367797585294180384),(1393,19647110851799450076315670),(1394,123159127916668),(1395,8296213655892576140887563882962958),(1396,463043376061025054576750100511),(1397,120410617782426),(1398,7932816109807967150113),(1399,1094498968359362743),(1400,8634067138824709456076),(1401,16926990841650492131688462),(1402,11806479192865420607517),(1403,986391685037965471),(1404,1080992560543703119),(1405,123617277192009961460531234),(1406,68916704768358342830153928),(1407,96767761850508),(1408,1040449725517127830),(1409,1013413832088191132),(1410,1099011914909311159),(1411,932347937874485393),(1412,986376289995956366),(1413,127005942538399),(1414,127558852665510),(1415,8966176069101918019757),(1416,102815746965565),(1417,1292563883072307222),(1418,10551785325185745502233),(1419,26599578080272879938953242),(1420,12282306713),(1421,108202661326189092844003375),(1422,10551929453568162258970),(1423,130306826453197),(1424,1094498966815826037),(1425,118211594469399),(1426,6789122479188201341073),(1427,299615645461891771489036132384),(1428,1058455326389821582),(1429,133606435258599),(1430,15571149026),(1431,129204025581643),(1432,15503999183),(1433,96768768680078),(1434,11437508310082001494038),(1435,1094478076094898330),(1436,8855473096552094556231),(1437,3514711),(1438,53199119357155448965939336),(1439,133603213639863),(1440,4612122915974116999197),(1441,846820507706706249576388157522),(1442,36573843362462369485094944),(1443,14497276114),(1444,1695946),(1445,1013430876934185105),(1446,846820506821127387566534443087),(1447,13097638680886774136866),(1448,542278793642921171429886263318),(1449,1917114),(1450,8338820125312871612444),(1451,1058448728514674833),(1452,869282149525799054),(1453,299612622557006382263531986969),(1454,113811198918822),(1455,1058466873409683661),(1456,1117026313418997970),(1457,129206509478086),(1458,8966198612941531087050),(1459,1089973926376063130),(1460,1080993118353457354),(1461,118761685827607),(1462,12618009843415447429145),(1463,2434166482744992868098160277864488),(1464,36573216146123571549315086),(1465,1523813),(1466,73148867582310617599099087),(1467,2535600817311215543840439949131810),(1468,1121529912576630937),(1469,8855495625552529318092),(1470,544757697290793403921059741836),(1471,118211594076303),(1472,931039717331005828323848421448),(1473,64987511270063823201181838),(1474,11806353092076122865689),(1475,824258249557745814),(1476,74962366992199753001500882),(1477,1094504467595583690),(1478,972895730301067417),(1479,1044962121573015718),(1480,15503441950),(1481,130305953980587),(1482,1058470170803519662),(1483,14497276111),(1484,8412701696994047139994),(1485,127008023134391),(1486,133605361385687),(1487,8412557572458243481754),(1488,2292152473388800892537029227970585),(1489,279798327561762288056119066655),(1490,71946493676246668789299004826024402958),(1491,127008761258150),(1492,127008761258167),(1493,10551929453568162258958),(1494,13356171447),(1495,1026942225639629000),(1496,127006881923177),(1497,1121529913046376658),(1498,1121529913046393045),(1499,13893189777),(1500,129207314800785),(1501,13825949774),(1502,133055538471123),(1503,9150666051479267909830),(1504,58034970277129343696756800),(1505,1089995918286594247),(1506,11437373169657520111641),(1507,824246703410585742),(1508,1117024664621359281),(1509,614091710584585833374241325254),(1510,8375664079363223412878),(1511,118208171557006),(1512,1058448728716075162),(1513,118761685901462),(1514,932356735510749238),(1515,2150183023526277184971203076702218),(1516,15089733922307694649371),(1517,119859251167286),(1518,11806479223652350337056),(1519,2039994),(1520,12214755382),(1521,117269494144196338226946082),(1522,12214558774),(1523,14631223350),(1524,927841586380546102),(1525,1080987068085690422),(1526,4612122915974116933661),(1527,1116992773347090489),(1528,1080977172481187894),(1529,1026944424931295389),(1530,1094503917571096746),(1531,1058459725644292241),(1532,102816485294234),(1533,123707272855606),(1534,986394433816969373),(1535,133605831155925),(1536,127008761372847),(1537,132503365746742),(1538,1058449279075868826),(1539,1058472369826644083),(1540,8966176092744169758924),(1541,109413152407694),(1542,15772278970),(1543,113812742463647),(1544,8782530966338704681682979587874833),(1545,8670987648019868508330),(1546,8670987648019868377263),(1547,819754099772031030),(1548,1121529913046163637),(1549,39881383643388025501506792008601681967),(1550,1040428282691272873),(1551,11812593834),(1552,869296444452053046),(1553,10551749296938616569873),(1554,67707852753721205614714937),(1555,1008893188419747873),(1556,14430101649),(1557,118761685827751),(1558,571996609764109550677930729494),(1559,16643981371),(1560,864795044317855900),(1561,864795044317896860),(1562,72846193157806676381892744),(1563,1094498968359354550),(1564,1896081971361939512),(1565,131956429406352),(1566,1094498968963571890),(1567,1094498968963571893),(1568,1072111387911702669827462397966),(1569,8966135553749580988598),(1570,1040432681274695830),(1571,1089984369185931361),(1572,118211392954527),(1573,118209245347999),(1574,279794095989347741577211330592),(1575,15503843487),(1576,8929093429220057890970),(1577,1040450824424702118),(1578,1695930),(1579,11031603344631304355874),(1580,11806425149670160719904),(1581,19647258394225192691089440),(1582,128107534688406),(1583,12987052816778924843040),(1584,8855495625552529277082),(1585,8855495625550381531290),(1586,15503999119),(1587,11142342363015744405542),(1588,118210788769881),(1589,127008760971415),(1590,986391135013691551),(1591,133605361377423),(1592,8486511180284925698087),(1593,56524034363536096271450254),(1594,927843787484307514),(1595,1080977173152276544),(1596,1008919579114479680),(1597,129207314120782),(1598,1008911877231206464),(1599,69521499588903459315114023),(1600,132506990739505),(1601,12617969311018801094687),(1602,7563957791726800871560),(1603,1080987069697228864),(1604,1008911880251637793),(1605,1080992563093913697),(1606,1008919576832778270),(1607,125907906732129),(1608,648586521364258831),(1609,26296534901072137126412313),(1610,12618117935304398225478),(1611,1080987069697146934),(1612,1080990368231374945),(1613,12987070831177165439005),(1614,1058466317277732961),(1615,1876154),(1616,1080987069696950302),(1617,26296202859679909463449614),(1618,12953305118),(1619,1080977170870575134),(1620,1589801458478759958),(1621,16644522104),(1622,8855365002462174257199),(1623,7600923336362504347663),(1624,1089970077414260850),(1625,986391134678106271),(1626,96218006151318),(1627,96218006151321),(1628,102816149790893),(1629,255044967790932804961032200217),(1630,810742502202261534),(1631,1080950781651836958),(1632,864790096045736000),(1633,1117026313418776754),(1634,1121524412870746278),(1635,1008919579114733632),(1636,36574286124867380446691360),(1637,1116998273120755879),(1638,1094503917571063974),(1639,8486466149785069477952),(1640,1094503917638443174),(1641,102816753819818),(1642,101716571013289),(1643,10671562897),(1644,121510666354899),(1645,7969898751338826875028),(1646,837765749569536142),(1647,113258019954705),(1648,102264245985359),(1649,842269349196808334),(1650,12483526684),(1651,1080949682140356636),(1652,16241590296),(1653,1013397337601654926),(1654,15906078861),(1655,927827292729384988),(1656,7084198277837396107289),(1657,1080983771161567322),(1658,9150287705671201398812),(1659,9150566928848098377817),(1660,9150634525731381903510),(1661,833266548525547670),(1662,968376735967207581),(1663,1053962723422486682),(1664,118209245339802),(1665,8276094665860160089353458796740640),(1666,1008921775722152029),(1667,118209782366383),(1668,986391685037899935),(1669,71032804631087402815512730),(1670,118210855952538),(1671,927825093706129432),(1672,96722920871102612439957536),(1673,9150296712868308394014),(1674,927825095786635288),(1675,101167352111254),(1676,1058470170803527855),(1677,581892876302411263828397621402),(1678,127008761053359),(1679,96768768680081),(1680,7261716725888061477607420839256143),(1681,792729753094504593),(1682,96218677321873),(1683,26296534923593984359268377),(1684,11812593815),(1685,7121285482350571135129),(1686,13577348635934797389872),(1687,111225640025577860217970735),(1688,8892141388778314014750),(1689,990912328639144093),(1690,1008926173902381086),(1691,8265006121922442043416),(1692,1058442131310518414),(1693,74961333740315296645193758),(1694,14631026718),(1695,74962256293718160435363990),(1696,10738720922),(1697,66498484158208914712928410),(1698,7121262966551994310710),(1699,8043645194137707954209),(1700,7600878300365559554063),(1701,75263159357832243644145800),(1702,14430126223),(1703,123707541291066),(1704,9150296712871999447073),(1705,120406858768467),(1706,79173159493711),(1707,113259362353249),(1708,927827294809759772),(1709,119859653853248),(1710,108202698242195238399959087),(1711,26297162157928485549760526),(1712,1035941172315086919),(1713,12349530255),(1714,7084252339176946802713),(1715,9150666051479267508390),(1716,1116971880479072335),(1717,113258020085857),(1718,1035951073422876774),(1719,123705662242846),(1720,1117019159747502185),(1721,824246153520562329),(1722,101167352111263),(1723,1013406134097330321),(1724,13892968599),(1725,1080993118353195178),(1726,1116991675178483832),(1727,131955221282913),(1728,1058442681200779430),(1729,1094495114095239257),(1730,6752323580377926148246),(1731,9150679559526753444023),(1732,8412728729038313152669),(1733,1089984369185931377),(1734,124806650757288),(1735,337600488154303128186839946537210911187008),(1736,8412557571359201657000),(1737,13872496542763753201720),(1738,129205167063215),(1739,13892968618),(1740,1099011914909573335),(1741,15089733908563597959195),(1742,990912328102273181),(1743,1099011915513651410),(1744,1085463728873414798),(1745,68915671624569631903293594),(1746,10551893420373096783894),(1747,255039526407083772286255489046),(1748,8412557571909225906343),(1749,102815746203699),(1750,127558852731046),(1751,127005338452110),(1752,86441406191725022686732313),(1753,1080993118353236138),(1754,1040432681274720431),(1755,34154552733070276633559054),(1756,13208413754460270772262),(1757,1058448728111824942),(1758,1040437628540108969),(1759,8486430102296889712670),(1760,13892829214),(1761,127004197232670),(1762,8375664084311025746090),(1763,824254950418817166),(1764,15503999081),(1765,127008761258153),(1766,1040455771018895529),(1767,1053941280395296874),(1768,13825368142),(1769,71946493708433412669367604883407241247),(1770,8486430115490425069607),(1771,31435871654537908059422734),(1772,113810125045910),(1773,7261716728910819167369514036420638),(1774,963853886832238615),(1775,702645114417979425),(1776,7896044219949998620695),(1777,963870386016215063),(1778,1008893188151312417),(1779,1008905284121591904),(1780,38219483530618670629929661365341126678),(1781,9150620988537844391975),(1782,8966144560948835467414),(1783,120409073909919),(1784,12322780866295170981919),(1785,100949106358957323512569887),(1786,11437373169657520111647),(1787,411077715929231053555777641852316439298066),(1788,1085492866602901649),(1789,15705309280),(1790,15034171488),(1791,8855148809891133005857),(1792,15369650290),(1793,13577844094016550699056),(1794,614076294640216615888022347809),(1795,11806461196059701379097),(1796,1094498966815842487),(1797,9150404794861318774800),(1798,1085494515534741673),(1799,120410079993939),(1800,1080949679992610877),(1801,123314123386407213708361757),(1802,299601136580997818180438376462),(1803,747805852612901954708832616486),(1804,9150296712869919252510),(1805,1089994262777307215),(1806,100616455241785),(1807,15680277460337350688838),(1808,16241868914),(1809,8043744286519219970071),(1810,11843201539279130247199),(1811,240186664156269352916145717279),(1812,37783396393906147640672288),(1813,1040455772025577647),(1814,96722920708922994317451296),(1815,26297162157915291007500302),(1816,792352958149339777467081490464),(1817,98967590600819),(1818,16107651184),(1819,702645112874147868),(1820,55315034689386229911437448),(1821,8855473083357954695207),(1822,1094477526070567053),(1823,8154384206473894936712),(1824,702640713217089569),(1825,1080966171660509242),(1826,128658095661223),(1827,13872514559909699452984),(1828,16108044400),(1829,113643491624268673533354039),(1830,14832754893),(1831,16107913328),(1832,9150512907648506642489),(1833,74960116241692341310070841),(1834,1080977172749623354),(1835,1080987068756779072),(1836,1026919682966642856),(1837,16242139343),(1838,8633945525140551712796),(1839,931005871798895159290219675704),(1840,136355146842232),(1841,7600896314764337471503),(1842,15704998013),(1843,1117026313419038930),(1844,1008893188419584033),(1845,128655344189494),(1846,15704768542),(1847,1080969472007086127),(1848,102266662387880),(1849,1400667868462891030),(1850,1982523),(1851,1982650),(1852,79173159624783),(1853,131955220938876),(1854,14630912016),(1855,15436824678),(1856,1008923972597653593),(1857,119856432029793),(1858,711652310518341665),(1859,846853145309220564801958363154),(1860,711654513232846881),(1861,8966113033551817031834),(1862,15705006261),(1863,13577312604388730609711),(1864,7121285486748886106257),(1865,9150422813660022513722),(1866,1116976278793887833),(1867,15033909344),(1868,1080949679992873053),(1869,711652313672720417),(1870,1085473073916936225),(1871,747788327321254800621033611302),(1872,79173159624801),(1873,8855139800492855271457),(1874,54408008319310178454085665),(1875,8671005662962629926983),(1876,12483493912),(1877,8264843959344669401113),(1878,255042247670909137507758366745),(1879,102265051389980),(1880,58337054090517622958440584),(1881,12618505269611430862870),(1882,12953026672),(1883,73451099037210425460940954),(1884,128653062021144),(1885,128652525150224),(1886,133603213631631),(1887,986394433817034909),(1888,12885844032),(1889,106113073545240),(1890,15436873824),(1891,12483428368),(1892,810742502202245148),(1893,15704653840),(1894,14362239062),(1895,102264246001680),(1896,119859250855952),(1897,7121285486749087408281),(1898,15033327712),(1899,711654511353274393),(1900,1116998272919207993),(1901,1695927),(1902,1917111),(1903,118211594543287),(1904,74962256293718160435437736),(1905,8966135553199758074039),(1906,16107069552),(1907,16643981427),(1908,10201292824),(1909,123159933067360),(1910,9150593952648576835612),(1911,8966176091094701007063),(1912,74961665921321318558793817),(1913,460569009612024922585177374778),(1914,1008889886998650904),(1915,133055940870240),(1916,9150666047630171045977),(1917,9150593984536695742522),(1918,128657894359136),(1919,86441406191734919298015257),(1920,133053457760431),(1921,945838393240854617),(1922,113262180851790),(1923,8265069192108837552161),(1924,8486367051903113371681),(1925,14630977560),(1926,16644784248),(1927,16644915320),(1928,8929187968523784953945),(1929,1085468127255675049),(1930,8486466157489234174016),(1931,13245307233810858565664),(1932,927843788423290895),(1933,1945611670450126886),(1934,12885647424),(1935,133053793386560),(1936,12885426235),(1937,12886425664),(1938,123159127752817),(1939,74962293209726506155507880),(1940,6973693518111768363158),(1941,100617260703897),(1942,1085495068377850032),(1943,8670987648569557074094),(1944,118208238706833),(1945,2398324453952576544793),(1946,113810192195737),(1947,7526992243785515253896),(1948,123705729687694),(1949,65289816399338940839149704),(1950,14497276047),(1951,68916852234211894783967389),(1952,1085470326815842477),(1953,64987142326161405657751583),(1955,8634085111984552419361),(1956,8634085138376321482785),(1958,8412728728487684472985),(1959,864778000343957537),(1960,133057081180274),(1961,8634085138375918829601),(1962,2398346975798534291481),(1963,1008908578696323130),(1964,571996609764109550677863374870),(1965,1260136398395972121675823779675341625254739999),(1966,96722736381154319414001696),(1967,10551929459065653248025),(1968,981897976048525402),(1969,123153624735823),(1971,1892581),(1972,1008892086021906460),(1973,1085463728604979342),(1974,16926990787607296603275286),(1975,8043428983966091452445),(1976,11806425149670160793647),(1977,10551893420373029634070),(1979,96723215973969593341706272),(1980,119856432029775),(1981,864776898683871263),(1982,1589788262728417302),(1984,12987070831177367224352),(1985,66799645508284469707153544),(1986,6826056503580221866120),(1987,1080969475833340078),(1988,106115422871725),(1989,34154552728566677006180377),(1990,2312442301262406305528384630046738),(1991,127007485976746),(1992,6715326464901339422737),(1993,886434588447054839993682411584),(1994,123314123386405015691821122),(1996,8117553796211801309340),(1997,34155069282443334821085215),(1998,1581239),(2001,5801368372192018433410412634103822),(2002,1058448728514699406),(2003,2398324455051618361358),(2004,279800745413397015364444094489),(2005,299615645461810701747874029590),(2006,11437274089914821189654),(2009,842273747780182166),(2010,7121235930108675588232),(2011,48362198485483529068486703),(2014,8486511167094544711713),(2015,119860592877646),(2016,14631419982),(2017,15436562534),(2018,12617969311017995788313),(2019,12618009843414642122777),(2020,9187505487634125914295),(2021,133604018970807),(2022,136901748514985)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2574519 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x117c7a183dd1e75 0x100c256851d0906 0x3d3c4a681570186 0x49404143dd9f3a) (w 0x38127a1c05d003e 0x253431782f1167e 0x3d1630587a89c0b 0x18b43178ce70f55)) (q (w 0x1ed43178f689e97 0x10843d24f658c5a 0x2f446188c049ed3 0x33be2108cee9eeb) (w 0x10b46738c290f49 0x175c3d24f7f8f6a 0x3e5e3da842d19ce 0x25340be8cd71a6d))) (q (q (w 0x3e867cb87aa9f3f 0x3d943d289651e95 0x107c305899c9e97 0x18bc3d5842d0f4a) (w 0x18243dd862d0f6a 0x3d2e7a580130f76 0x1e927b2cf9f02e9 0x25962168ce712ca)) (q (w 0x2672673cb1d0f2d 0x2aea4cec60b0c12 0x1eca55dc26304de 0x3dfc0da4f9f8c12) (w 0x2abe0de8aae9eff 0x3ebe1a9834f13f9 0x15427d8cb470369 0x319412f8fb98b62)))) (q (q (q (w 0x53c4a64fbb83d2 0x3f3e28781cd02ae 0x3f463d4860b0f75 0x263c1e6817b09d5) (w 0xd3421c829908ea 0x1eec3d187ad1a0a 0x3d2c3dc87ab0922 0x3bc0848ce682f7)) (q (w 0x258c35489c302f6 0x1cdc39683530d72 0x1ac40e685f51366 0x1e847b289a90f3a) (w 0x18cc3d584910c6a 0x3abc7e88f4b0f72 0xec45aa417b8f76 0x11d472581c90a7e))) (q (q (w 0x26c44e18929131e 0x18d43d086af0d66 0x1ee431987ab0922 0xf3c0fc44eb9e96) (w 0x263c23a8e4b0a7e 0x1bcc35489c31252 0x18a428a86f90de2 0x13ac1c1838706c2)) (q (w 0x33944d4879d0d62 0x171c2e282990872 0x12440bd85cf0bb2 0x16947a587b90f32) (w 0x1e843d58f650f76 0x2d1a0bdc6330c6a 0x11147a243cf9cce 0x6d47a583cf09d7))))) (q (q (q (q (w 0x34ba0bdc7bb02f6 0x1c0c38d860d0b32 0x19f438a85230a86 0x185c11386430cf2) (w 0x156415080871d92 0x1ec417481c903ca 0x2fc58c82ed0f3e 0xc2c3588b3f086a)) (q (w 0x1eb41788e37060e 0x16d47a587b90f32 0x1ea221ac17b0f6a 0x15642fb86191b06) (w 0x5ec3da8f4b0f72 0x3d941c186b31252 0x1e7c21a837b0f56 0x1ec46c98b210a7f))) (q (q (w 0x1ed47a587b91f42 0xe0c359892902f6 0x10d41bd87ab1eca 0x19f64b385dc8c53) (w 0x6d46cc879b1e7a 0x173c0e481d10912 0x14fc56485f71c96 0x1ed43dc85591b26)) (q (w 0xe0c359892902f6 0x10d41bd87ab1eca 0x14fe7a586290f3a 0x1eac29f8f970f61) (w 0x542aa453f82f6 0x31aa314ca110792 0x2ddc2d44b21802a 0x228c2ab81ef0be6)))) (q (q (q (w 0x1e8c3cc85511ace 0x31943da8f4b0f72 0x1ad438f86b31252 0x7ac6fa879c83df) (w 0x33ac3cb81ef0392 0x1e9c24b84950ede 0x3d2c3dc84890c52 0x2c8463287bb02f6)) (q (w 0x153a0f7c6af1362 0x3d2c3dc8019151a 0x18a454685508c53 0x1ee4359892903de) (w 0x7a43cd41ef9e96 0x7bc1c088a304de 0x10d40bd87b518ca 0x20c3a5453f8a7e))) (q (q (w 0x55c13182750c53 0x1e723ccc3830702 0x1acc5648ce51352 0x724008800b0f32) (w 0x5ec3da8559086a 0x3d2c3dc853f0f62 0x279613189e4951b 0x1e7435f8d2d0f36)) (q (w 0x1ecc4d485d90c3a 0x18343048ce51b26 0x26c438189290e3e 0x16d435786b30d6a) (w 0x5ec3da85590f76 0x1e6a35fcf4b0f72 0x9d4137874b00b6 0x2a3435f83811146)))))) (q (q (q (q (q (w 0x5ec3da853f0f62 0x26a44fe4435886a 0x127229fc4351e96 0x3e7a24ecc6503d2) (w 0x98c6ca46bf92ce 0x182431187b31a5a 0x1ed47a587b90e3a 0x1b843cb4a8d8f76)) (q (w 0x3cf403282990f4e 0x173c24486bf0b8e 0x2b246c985f70392 0x156454689290c9a) (w 0x1eec4fe849d0f62 0x1ee429f879d0d62 0x10d40bd87b51e96 0x1c743118d2c8a7f))) (q (q (w 0x26a43ce81d11592 0x9bc21a87bb13fa 0x1ed42ac853f010e 0x10d67a587b902f6) (w 0x359a35fc1eb1a7d 0x330a370c5510416 0x171a38ec6e11996 0x3a40518a0905a2)) (q (w 0x155c3d389410ede 0x2efc2a783a71422 0x724005801912ba 0x1c743ce87b90f5e) (w 0x10d43d88b210d7e 0x153e7a5817b06f6 0x25c421881570c51 0x25c2314c7370d72)))) (q (q (q (w 0x1dbc0f780eb02ae 0x392c24484970f56 0x1e943d386290bee 0xf1c1e48557040e) (w 0x15542a88d67001a 0x1e74358871d0a9e 0x1ec46328b210d7e 0xdec29f8087086a)) (q (w 0x5ec3da8f4b0f72 0x5ec31b8fa083df 0x1e6a21ac1ef0f42 0x1ecc67281d112ce) (w 0x1b944a986090a8a 0x2d643cb453f8f76 0x11e47e380b70ede 0x3e743ce87b90922))) (q (q (w 0x3dfc31b87ab1e96 0x1eac7ce879d0a7e 0x15640f787a10c6e 0x5ec3da84350f62) (w 0x641d88f4b0f72 0x1ed221ac013002e 0x18dc3d5817b12ca 0x5ee21a81ef0f42)) (q (w 0x7be006800719dd 0x8361f1820d0af5 0x3400484eb090d 0x10d62928f9e87c7) (w 0x3da21f1c3e30f75 0x228c17589ad0766 0x18dc3d080070d62 0x154c3d885590f76))))) (q (q (q (q (w 0x1ed4006800b041a 0x14fe7a587b90c66 0x14fc2a2cacb19c9 0xf8c3d3817b0a3e) (w 0x1ac229fc0090016 0x153e7a582f105da 0x18a600580090a89 0x317a35fc96719c9)) (q (w 0x1c0c4d2872d1c8e 0x29943d28b1b0e12 0x1afc3cd860b0f52 0x14f429386290f3a) (w 0x1e9c2488007001a 0x3d943dd8f4b0f72 0x1ed431a87a10a9e 0xf8c29f87ab03de))) (q (q (w 0x2c004817b0a3e 0x7bc21a87b083df 0x2eaa0f7c17b0f76 0x258c35483870496) (w 0x26745a4424b8d72 0x2ac21f1c42d0f4a 0x6d42228907153a 0xec456c87a50766)) (q (w 0x5ec29287b10f5e 0x1e6c13782ea886b 0x1e8475e805b0d62 0x10d44d685590c6e) (w 0x1ee429287b10a3e 0x18243d9860b0f52 0x5ec1f187ab19ca 0x18843cc453f9e96)))) (q (q (q (w 0x153e7a587b91b26 0x18a61788b3f0d61 0x153c13a853f0e95 0x1ae4396862905d6) (w 0x10d44d6870b0e06 0x1ea429287b10ab2 0x3394304860b0f66 0xf8c3d586370f42)) (q (w 0x5ec28f8f4b0f72 0x339213ac7bb03de 0x19ac4c143e3854a 0x15417081430422) (w 0x182c3d481090f2e 0x339418b896b01de 0x1e6c1f182e905e2 0x1eec2a281c903ca))) (q (q (w 0x1e8431987ab1eca 0xb8613a87b50c6a 0x259c3d88cbb0f35 0x182418b87b30a4a) (w 0x3bb43cb87bb19ca 0x2fc06287a70ede 0xb840658015001e 0x18cc3d5817b1e96)) (q (w 0x1eaa170c2750f6a 0x18d43d086331eca 0x26ca1f1c2750f6a 0x1eac3dc8cc90c4a) (w 0xb8435887bb0c66 0x1ed431a87a11e96 0x10d62e485cf04ea 0x14fe24484911f61))))))) (q (q (q (q (q (q (w 0x18cc3d587b9086a 0x151613a87b51e96 0x92c2a7c6e91905 0x42422287970f4e) (w 0xb84358879d1fa2 0x1ed431a87a11e96 0x6d2314c43904ea 0x18a4275c49109d6)) (q (w 0x1eac3dc854519ca 0x9d43da87bb0c66 0x1ee235fc3e31e96 0x1eec31987ab09d6) (w 0x13ae13a87b51e96 0x1adc4d2861f0a29 0xd341a983831366 0x1eec31987ab0f72))) (q (q (w 0x1e847a582e10d62 0x339413a87b50c6a 0x151435f83e309d6 0x18841c144eb87c6) (w 0x14542a2c6f90d72 0x1ac43dd8d051f9e 0xf8c31a87a105c2 0x5ec27585c31e06)) (q (w 0x9d43da86330f56 0x332235fcf4b0f72 0x339238ec5150a8a 0x1e5c38e84e90212) (w 0x1eec35f80ef1256 0x1e8417086b10f3a 0x3c0c14c83e30c6a 0x1eac0bd84eb0b86)))) (q (q (q (w 0x1ee413a87b50c66 0x37e404146bf9e96 0xa8c0848d59034e 0x149c1f78ce51266) (w 0x135c6a68ab30792 0x1ebc26f84e91a0a 0x18cc3d5863503de 0x121c24182750f6a)) (q (w 0x13ac2e186bf036a 0x170c781871d02f6 0x5ec3dc83e309d6 0x1ac43dd86330f56) (w 0x18d43d08f4b05c2 0x1c720bdc2750f6a 0xb5c7b289b10f02 0x18cc3d587b90532))) (q (q (w 0xb84358879d0f76 0x1ed431a87a11e96 0x7be0bd80a504ea 0x1ba44e186b90eb5) (w 0xd34314843489d7 0x18d43d0835313fa 0x10d60f782750f6a 0x13ac22284770f4d)) (q (w 0x2943dd863309d2 0x173c2e4843902f6 0x1ac43dc84351366 0x18d43d08f4b05c2) (w 0x14540f782750f6a 0x10d41c186b7134a 0xb8435886330f56 0x1ed431a87a11e96))))) (q (q (q (q (w 0x3040da41ef84ea 0xf8c0f7849119ea 0x1ed431987ab02f6 0x5ee7a587b904ea) (w 0x5ec3db86070f75 0x794639815482f7 0x19c4f741ef80ca 0xb862d0841084eb)) (q (w 0x275c12e844f0a51 0x97610f8a77050a 0x20a43c28941119d 0x1046181894887c7) (w 0x10d61818299097d 0x168610f8db31b29 0x225c3b485770709 0x7a45ab815d06c6))) (q (q (w 0x41c3ed87b71f1e 0x14a448186ff1a12 0x15de10f834f01de 0xa0c10f8f8f1b15) (w 0x168429488fb1b2a 0x7be06281ee8c53 0x326a358c06714d1 0x2f242a946bf8922)) (q (w 0x2c541818b128e97 0x1c1c44b475b8156 0x23d421686ff0f03 0x233447d89030c12) (w 0x308a3ccc6370c6a 0x38a4481415b82b6 0x1e8631089028f37 0x12843cd8cc908b2)))) (q (q (q (w 0x21ac3c8817d061a 0x2ac6d2479b8f32 0x23ec21687808f4b 0x1e6c48089cf0c5a) (w 0x18cc46647818dfe 0x1bfa3d3c7810f37 0x1e04466849f0e0e 0x3bc6858b6a893f)) (q (w 0x3d6c0a188ab0762 0x1fdc02a8eff1b4a 0x13142be88df1102 0x25c4357866b0dfe) (w 0x1d440b87a711f6 0x21ac3c88781119a 0x2479b47af8f32 0x1a8402c8b0902a6))) (q (q (w 0x1ebc3ed81911e62 0x1e0446686ff093e 0x1144ec87da8d43 0xfc4534883500c2) (w 0x1bfc35088971db6 0x205c3d388fb04de 0x127c3cc886b0f22 0x24043c089ba893f)) (q (w 0x21ac3c8849f061a 0x1ca24fc9cf0f32 0x85c0d9822d003a 0x190431f868b0cae) (w 0x268449c808d01e6 0x7613780490266 0x18cc47d87071b15 0x39c5a586ff139e)))))) (q (q (q (q (q (w 0x1e2039c8df093e 0x1cc28c849f19ae 0x1da203cc63311f6 0x33444087f7003a) (w 0x39d44e7857d093e 0xd8c46f8abd0796 0x1ad432d86af126a 0x1cc27d87b701aa)) (q (w 0x18cc47d88171206 0x1bfc03a879910d6 0x39200ec0790fb6 0x2ba46d28a09014a) (w 0x2b645e18b7a8267 0x740158133112e 0x1abc33580790fb6 0x13ec27c87b701aa))) (q (q (w 0x1cc28c8abd09ee 0x18cc4818e7711f6 0x273c37f807501ce 0x1e64435881711be) (w 0x1ce70d801d893e 0x1bfa03cc01714c9 0x1cc44b81339cb6 0x8b609680ec80e7)) (q (w 0x32c206dc19501b5 0xebc0098039005a 0x7c6428083010a 0x25e4553819511be) (w 0x117c0ca893301d6 0x137452884db0892 0x127c00f801d11be 0xe0c2f68514805b)))) (q (q (q (w 0x1d0435786f10c56 0x19b433584f306c6 0x3bc08381430f6e 0x163c2c48591005a) (w 0x21ac00e8075119a 0x4cc44b80550f32 0x273c29486bb102e 0x240c03988fb0dfe)) (q (w 0x28b4455402d9cee 0x135456d83b10766 0x127c03a88df01de 0x1aec476881700aa) (w 0x23ec37f89cf0a52 0x260228cc3e700e6 0x2d1a2f6c49f11be 0x24cc2f683bf15fa))) (q (q (w 0x29ea2f6c49f11be 0x12443a18df3139a 0x22aa315c0550766 0xf9c28c862b0bda) (w 0x7403a88cd005a 0x23b440b8133112e 0x1bfc4e785290d76 0x11e2016c07311f6)) (q (w 0x22aa28cc3b30922 0x19bc4de85190182 0x23b401680a51b4a 0x7403a88cd093e) (w 0xb640b8133112e 0xac413281f90be5 0x2bcc1c183870f42 0x15403987f705fa))))) (q (q (q (q (w 0x19bc494802d0a7a 0x369433584290d5e 0x4cc44b88cd102e 0x1e64435801d00ea) (w 0xac405f88348563 0x2bd22f6c49f014a 0x16cc3db854b1c3a 0x167414582471222)) (q (w 0x240c73b8fb31962 0x19ac41a86af03c2 0x1d440b8da50562 0x273c24f879910d6) (w 0x4cc44b807311f6 0x3c42099c5ed005a 0xbb41788b411302 0x1edc2a583090a92))) (q (q (w 0x91c488821d0b66 0x3ecc658859d0516 0x237c0f089031cee 0x74466879910d6) (w 0xac64e786ff093e 0x152617e8e290e39 0x240c2a484891421 0x21ac00e8075119a)) (q (w 0x20d405b88ab0f32 0x1cc47d85ed0562 0x23ec7a8802d0266 0x1c1c623402d80e6) (w 0xb400e88cd00e7 0x127a016c6ff139e 0xb601687db19ae 0x273a099c0b9029d)))) (q (q (q (w 0x74466802d00e6 0x17bc5b7401d8dfe 0x23ea016c1fb07aa 0x1ce623842d050e) (w 0x7ee00a800f12cd 0xb62158c01d139e 0x125c7e243d58606 0x152618f82e8893f)) (q (w 0x21422f6c2bf13a1 0x1d400e8f5d127a 0x1147d1407585fa 0x365473b45ef803a) (w 0x1a8a315c01d139e 0x7232bc98f05fa 0x1cc00e465b9e02 0x14a2039c62b0826))) (q (q (w 0x225c1f88d191f1e 0x273c10f86ff00e6 0x2f22039ce21003a 0x26f475945fd8bfa) (w 0x1cc3cd462b8cde 0x81c0fe85528d43 0x1c760f48b568d47 0x23ec4e78d8b003a)) (q (w 0x1d2a3a0c6a11c42 0x27bc35682570956 0x388415887410786 0x22ac00e8073119a) (w 0x35dc6c546a18d42 0x39dc350865a8d5b 0x17bc35689208cb7 0x1cc466801d008a)))))))) (q (q (q (q (q (q (q (w 0x35dc3ed45ef8562 0x2a040e482971bea 0x17bc53b89671f4a 0xbf4357866b1362) (w 0x20d4317890100ea 0x23ec32d8073119a 0x18a443589030562 0x371203ace77003a)) (q (w 0x17e462245ef8476 0x87c158807503ce 0x1d600e8e770b42 0x1d46ca82630aed) (w 0x39dc31485a110d6 0x1cc4668633003a 0x168473b4075939e 0x39dc31985a08563))) (q (q (w 0x1cc466801d139e 0x330200ec0750a52 0x383413d8db519a6 0x96c7ce8863053e) (w 0x17bc1a5407383ce 0x1d60f3825b1b6a 0x218c1018bc11b21 0x79c5ae885904b6)) (q (w 0x3e7410f807310d2 0x1ce0f389671ac6 0x87c039891b13a1 0x5c6668f1e80e7) (w 0x1cc0f38f9d13a2 0x330411f89ea8aef 0xa8468e82071cb2 0x3e744318cd10a4a)))) (q (q (q (w 0x1cc78f857703ce 0x273c039cf9d1002 0x3c565830e8aef 0x20040f3857700e6) (w 0xa84529430f9f3a 0x27da2f7cdb50d1e 0xa5c1038203175a 0xc3c12f89f90466)) (q (w 0x17e67ce880103ce 0x1f1442d843916e1 0x8940628d071522 0xc444e8886d0ef6) (w 0x3304150862d0596 0x8cc2fc85ef0502 0x218c18789f904be 0x15dc039880103ce))) (q (q (w 0x2162119cf9d0eaa 0x3143e28a3f0096 0x1147ce82251596 0x8cc0f385770eaa) (w 0x8ce7ce80731002 0x9fc66082a10035 0x3e74039880104f2 0x8cc3a382330aee)) (q (w 0x1e52039cf9d1002 0x3bbc78542339d72 0xc3e119878919d2 0x3cc22bbc6070f29) (w 0x7ec04345f98322 0x196e2258b468c53 0x2772350cccd0039 0x3cc2356c4e109c6))))) (q (q (q (q (w 0x15c3c1474182ae 0xdec69b81571dd2 0x3b0a3a1c7851d0a 0x30f400e474b885a) (w 0x1e066048b9c8ed3 0x18d43c78c291a1d 0x1e263c287430ef6 0x55c3c480571bc9)) (q (w 0x1e467988dde8f13 0x1e140ab87891d12 0x1d4402588228f13 0x232c2ac83e28f33) (w 0xf8e4678c71118e 0x1e6e3c780af1065 0x72c6fa81f504a5 0x19c434a866f0c9a))) (q (q (w 0x1e86055830e83eb 0x2dfc0aa47a78b4e 0x17042e6801c8f5f 0x2af22e0c4390a3e) (w 0x37721edc04107b6 0x29dc78745cd8f42 0x35a23d0c25b0022 0x8ec47e8d7d1a4a)) (q (w 0x226447187a114a6 0x1e865fc834f1b2e 0x182443347b1843e 0x18bc4a647b790de) (w 0x2b2c0f58cce8f73 0x11dc40f80a5062e 0x14742448c8308ea 0x55c21c8445036a)))) (q (q (q (w 0x2af40158f368fb7 0x147c70f47f789f2 0x2e2c2c486e510ca 0x2a741f78ced0fb6) (w 0x12f425b8d8f00fa 0x1fdc00f85930a3a 0x219c6a3831514d2 0x21a441d86090c16)) (q (w 0x10ac0ae8f7b1e42 0x3d3c1a387d302ae 0x10ae3dc894d02f6 0x1c7c40d861d1a5d) (w 0xe0435986b51252 0x914702808704de 0x39b411c87d50b5a 0x1ee43ee87d9068e))) (q (q (w 0x10ac3ef87c506c6 0x8e64a6863302f6 0x3924215c42d0c01 0x23a23dccdfb0b13) (w 0xecc6b087d38c12 0x1d0c3bd47db8c02 0x1f7c4c887c28fef 0x2b41c648018f8a)) (q (w 0x8f411d8b7c902f 0x1d340b18748847b 0x5e40b387708e9b 0x6ac51e474d8e9a) (w 0x22720d7c1ad035e 0x35844d6481b9a42 0x206c30588af120a 0x3e4c434481b9cfe)))))) (q (q (q (q (q (w 0x213c4d6884a906b 0x2e242f18d9e90a3 0x218e13d8d808bc7 0x72435c9eb0039) (w 0xa8400e4445888a 0xa8e151801c8543 0x722e3c5c70039 0x172400e45c58b8a)) (q (w 0x172e2e5801c8b93 0x14aa292c5250039 0x170c00e452b8b6a 0xaa62da82a88b87) (w 0x72225c5b50895 0x110c00e44418882 0xa96152801c8887 0x14a2440ca970039))) (q (q (w 0x2bbc00e45298b6a 0x228e56b801c912f 0x72455cb610039 0x2e2400e48cd9596) (w 0x23a6498801c91bf 0x72476cac70039 0x2ed400e48f595aa 0x24065c5801c91f7)) (q (w 0x72481c9070039 0x2f2c00e4907967e 0x24865ff801c9237 0x2dd225ac5b50969) (w 0x310c00e49318b6a 0x24f661f801c9273 0x72406c5b51019 0x306400e494996ca)))) (q (q (q (w 0x25962da8c5092bb 0x724c1cc090039 0x361c00e49919986 0x196632c801c933b) (w 0x724ddcb2b0039 0x366400e49cd973a 0x27ae582801c93a3 0x724b7c96f0039)) (q (w 0x30dc00e49f99522 0x119e233801c945b 0x7251fcb0f0039 0x242c00e45098a12) (w 0x2a366f6801c9217 0x72548ce090039 0x2fd400e4415882a 0x2a9e6cf801c952f))) (q (q (w 0x72563c5b51ced 0x3adc00e4acb9dde 0x2b5e2da8ef695ab 0xaaa1bfc5b506fd) (w 0x26a400e42ab8b6a 0x106020801c9353 0x7254fca9f0039 0x141c00e495f92be)) (q (w 0x2b26564801c8a0f 0x7206bc5b501ad 0x16d456e4acd959a 0x2bbe668801c95bb) (w 0x72582cb370039 0x25ac00e4317862e 0x2c3e2da8b6692d7 0x1bfa589c5b51779))))) (q (q (q (q (w 0x16d44e746ff8b6a 0x2cae5bc801c939f 0x7259bcebd0039 0x3f2c00e494b9296) (w 0x2d265d9801c967f 0x72224c5b50891 0x360c00e4b4b9d16 0x2d6671e801c96ab)) (q (w 0x725b0cd8f0039 0xef400e41a5834a 0xf461e8801c877b 0x72227c44f0039) (w 0xc5400e44c38986 0x164e2c9801c862b 0x72073c5b501cd 0xf3c00e44a7894e))) (q (q (w 0x2d96771801c879f 0xac25b3cc6f0039 0x17bc00e42b18b6a 0x16d62da865a8bdf) (w 0x7232dc7810039 0x8e400e43db87b6 0x762f1801c8473 0x30522f1ce0b0ea9)) (q (w 0xd4c1a58d970b86 0x98c34f821f15a6 0x55c76285dd14ee 0x54c28d848903d2) (w 0x2a845898065018e 0x646158d010212 0x64615851b09d2 0x54c680810919fa)))) (q (q (q (w 0x2f223c0c065018e 0x1e0433e4b6b8b62 0x19f60328d010212 0x31240c78c3b0c6a) (w 0x31c0a9867d1336 0x3a54468467d80ca 0x2dbe2228cfe8f03 0x1e3a5b8c42f11a1)) (q (w 0x27240a34b759dea 0x1ecc0af87d69393 0x2de615b87c096ef 0x282a5c4c637103d) (w 0x63476c4a0b874a 0x5945bc41938326 0x9fc02f825e9717 0x2e40a64b9d83ba))) (q (q (w 0x20a40af87c0829b 0x2125d9c637056e 0x2ecc3ce4bb59a8a 0x207c0ae8b789767) (w 0x14725bcc79d1766 0x2fa2116c4b7045a 0x207c14888330f9a 0x55c07180b91012)) (q (w 0x202440f4bb39052 0x27408e8d45029a 0x20c01d822d1766 0x2de40ab882d00fa) (w 0x207c0a58808829b 0x55c095811d072e 0x3c0714bb396f2 0x5325dec14d02ae))))))) (q (q (q (q (q (q (w 0x182c4134bbf801e 0x2f9c54c81f09783 0x351440f8809096e 0x8b45d94bc3905a) (w 0x55c41680850076 0xe22116cbbd16f2 0x2745e18be7020e 0x2efc075822d16f2)) (q (w 0x55c0a68bbd00b2 0x55c1908bb4829b 0x80c1638c16845b 0x140c51480850272) (w 0x140e5bc81570c5e 0x2ece404805900f9 0x53406e81570a06 0x12dc5d94503903e))) (q (q (w 0x207c0ab882d0a06 0x12dc08b88288a07 0x20b440f85030076 0xe4116411796f2) (w 0x5345bc81171842 0x39408e814a822f 0x2de408b81570172 0x8b6096851c823b)) (q (w 0x20e428e84fb1781 0x1472281c15716f2 0x140c4044bb38a02 0xe4610881f023a) (w 0x47608b814d16f2 0x4740ab800f00f9 0x55c08e807c8a07 0x18bc7c2832a96f3)))) (q (q (q (w 0xdec5bc80591012 0x140c4bc811d029a 0x207a0a6c11702ae 0x140c4bc814d176a) (w 0x7c0ab8117023a 0x476163832a822f 0xac5f9803b1e99 0xadc7c88828829b)) (q (w 0xb1e08b87510c6e 0x45c16382b70a25 0x12dc11680e4822f 0x58c5c4422d8076) (w 0x45c3bb82b70f82 0xb1c5c58828858f 0x7da08bc1170eee 0x257a163c81f1db2))) (q (q (w 0x13ec5f3450387de 0x2f546ce88268a27 0xfbc6ce48098c16 0x2e2629285a096f3) (w 0x8c441188091071 0x29d2118c3890a26 0x260c76c8b4d138a 0xebc28e8489097a)) (q (w 0x11142218823036a 0x34cc1f78bd50872 0x182c0f888271b3a 0x8c43a8819d0a26) (w 0x18cc31788391066 0x20b45f083890c6e 0x144e14585b28463 0x356c4bf817f1da1))))) (q (q (q (q (w 0x1d8614587609013 0x3b6299801f01d9 0x3aaa1ecc3d918a5 0x359442f497f82fa) (w 0x1f3a4bfc7f712fe 0x2aa455249c59d12 0xd242c185c694eb 0x20cc61a87508b07)) (q (w 0x2a96416842d085e 0x248422284ab1155 0x20e47be8c9a9553 0x29643ce80ef0f82) (w 0x29408b8d3309b2 0x20a42448445090e 0x2e2e49c89031552 0x111457584a51399))) (q (q (w 0x35140d34bb5905a 0x343cc807d00fe 0x29402284871566 0x1f0408b81410286) (w 0x145437881090cd6 0x10344e68b2b0912 0x2ed407781070a1a 0x24f422281171156)) (q (w 0x23b426f850f1272 0x10364e68aa91052 0x208c41484091549 0x344908aa9075e) (w 0x2d9c4e683bf078a 0x24f4206895f1716 0xfbc0f8440d905a 0x285c578450d92be)))) (q (q (q (w 0x326c41c48ed8a4a 0x1ff46d2866b0de2 0x149c1f881fb1046 0x103408b80a511da) (w 0x1e742448b6712be 0x111452c87c11a66 0x20b42868ab11052 0x352456d440d939a)) (q (w 0x208c57889670ffa 0x10342438ab30762 0x45c52c87c10a1a 0x1364077895f07ce) (w 0xe242228aa116ce 0x103454d8bea881b 0xb1a286c823105a 0x5040a2802f0c6a))) (q (q (w 0x129449980a50eee 0x20ac2698405151a 0x258c35c88210fc6 0x20a428a86f90cc2) (w 0x122408b882d1536 0xadc3e0840d09be 0x3dac3fe42c78a1a 0x2d9c55087511a92)) (q (w 0x2d2c077842f0286 0x143415b87c1058e 0x1be44b184451046 0x20b454d88290a2a) (w 0x103426f8489022e 0x20b45b382ba858f 0xaee4e682c7081a 0xaa2163c7111701)))))) (q (q (q (q (q (w 0x10161a681350586 0x38a206c94518bd 0x1946d74025804a 0x14362a6888a89a7) (w 0xe0a2a6c73f119d 0x87c269471185fa 0x21ba39fc087139e 0x21a1acc9fd06b2)) (q (w 0xee438847fd8cfa 0x14e429b8c808773 0x394a476c26f11ba 0x70c0df81c50c5e) (w 0x6fc30589de9243 0x251645a81c50386 0x147250bc4fb1a65 0xbac6ae4a5989f6))) (q (q (w 0x223c4dd88d50ab2 0x23b431988dd16f6 0x18bc2c588e3010e 0x23644ed882d1242) (w 0x327c30489d113d6 0x14d44a289df1c66 0x14e429b83ad0a76 0x70c0e281bf1982)) (q (w 0x14e429a8a5c875b 0x2314476cc8f0a6f 0x24864a288dd075a 0x248446c860911cd) (w 0x6fc0e28e3291cf 0x26e423a49218386 0xecc4718ef1131e 0x21c447862d03a2)))) (q (q (q (w 0x27442c5853713b6 0x27ac45a88d9105a 0x277c64f860b0c12 0x252c70082990872) (w 0x239c7b388d51242 0x330429c853b0a6a 0xeb40e181c5037e 0x22d447688d8875b)) (q (w 0x6fc4ef860b0c12 0x18d446e81c50386 0x18dc46241bf875a 0x35da0dfc3ad037e) (w 0x28dc23b41c3814a 0x1d34678830e838b 0x5ac43443ad9912 0x14de23d81b48a6b))) (q (q (w 0x20ea29cce811209 0x33621acc35913fa 0x7444db453b899e 0xec423e8536905b) (w 0x10223ec439014a 0x174429c45378896 0x2d1a2e8c5f30bee 0x14da447c1bf094a)) (q (w 0x1bfa29bc3ab09fe 0x2d4a45ac9cf0d76 0x6fc1d748c59d1a 0x23560df8932875f) (w 0x2ac246cc1bf1301 0x6fc57e48dd837e 0x12de0df84b691c7 0x71a46fc1bf11bd))))) (q (q (q (q (w 0x6fc25241c7837e 0x1b9e0df86e6894b 0x246a25cc1bf0971 0x6fc25a48e7837e) (w 0x23b60df89d6896b 0x2eba48dc1bf1305 0x6fc6c84921837e 0x25160df8da29267)) (q (w 0x2a8a4a5c1bf1b51 0x6fc3994981837e 0x260e0df8a8c8e67 0x2e624e8c1bf1595) (w 0x6fc28349d7837e 0x276e0df8df88a0f 0x36224f5c1bf1579 0x6fc5f949fd837e))) (q (q (w 0x2a360df8f3e94bb 0x3962092c1bf0249 0x6fc14f4aa3837e 0x2a960df8b9e853f) (w 0x3f22299c1bf0a65 0x6fc5294ab1837e 0x2af60df8b6094a7 0x3d0a073c1bf01cd)) (q (w 0x6fc12e4acb837e 0x1b360df86cc84bb 0x196a1edc1bf07b5 0x6fc00e465b837e) (w 0x17be0df85ee803b 0x8b20a6c1bf0299 0x6fc076422d837e 0x6fe0df8a9a81db)))) (q (q (q (w 0x17121eac0af07a9 0x18b43ee4a9b8b9e 0x2bf657d838295e3 0x17ee3e782850bf5) (w 0xb7a4c3c245130d 0x2d2e0e083131296 0x19925b0c6091109 0x2e5a5c5c873016e)) (q (w 0x10bc3ab4b99894a 0x149435d865a973f 0x21d430588848cb7 0x22125dac65b175f) (w 0x2e9c1d74bbd8c0e 0x2bbc28885c6977f 0x392c2fa85570b9e 0x1ba44e186a90e5a))) (q (q (w 0x21dc17e849108ea 0x18b431988571106 0x14941ce83990c6a 0x2ed44398b6110fa) (w 0x14465de8b6110fa 0x21d25dac60d1079 0x2214244860b139a 0x16cc4ed8b9e9787)) (q (w 0x161c2c0887117f2 0x242c4408a8b1156 0x1114699810709fa 0x1e8c3058875176a) (w 0x18b45e188851682 0x18cc43b863510ae 0xf3e22283ce89fb 0x13f4293860b10ea))))))))) (q (q (q (q (q (q (q (q (w 0x200a2c0c8850c5a 0x74441e838113ca 0x151c30686210392 0x182443e839f0732) (w 0x1ae44a9872d0bea 0x11d437486e51386 0x181c2c088730922 0x220c43b888505fa)) (q (w 0x18d4316863310ae 0x144443d839d0732 0x20f407f88748a23 0x357c022896714d2) (w 0x21d22c0c39d0732 0x1834442488194d2 0x1144b3890b907a 0x254c20c85470392))) (q (q (w 0xe6c1cc86e50da6 0x155c56249e5873e 0x220630588809517 0x2b161cf839914bd) (w 0x21da517ca2f131d 0x215c3e3816b0c5e 0x2ed62168870973f 0x10b4442888110e1)) (q (w 0x94c022862f10ee 0x744562870b0ca6 0x2206288887f1006 0x4246328b2102a9) (w 0x1494442860b10ea 0x2ed2440c88110f6 0x18bc43b887f14d2 0x21f42928c650a22)))) (q (q (q (w 0x182c43a8bbd16c2 0x8ac5eb4bb5910a 0xe1c1c282f305f2 0x1ae43298969173e) (w 0x2ed443d8ac50e16 0xc3f488791102 0x21fc42b826f066a 0x200c5b0887d0a22)) (q (w 0xd4c5184881977a 0x194c3548f7112d2 0x7444d6870b0d72 0x21fc137839f0732) (w 0x24b2518c2fd0a22 0x2bbc3218557057a 0x1fa443c81c90396 0x380a3f4c51110fe))) (q (q (w 0x9bc51786a50e3e 0x1644292851110fe 0x200c518887b10d6 0x85c2c886890fd2) (w 0xc108822b10d6 0x144443f826f066a 0x21f4518887b05fa 0x17ca001c3531006)) (q (w 0xa642e385cf1b92 0x1934494852505aa 0x155c2af88848d13 0x1c6c34481c915de) (w 0x21fc34989351252 0x33c3be455f8a22 0x11f414c80eb05ae 0x173c2448aa70b8e))))) (q (q (q (q (w 0x19344de85f30bee 0x33e0ab85251252 0x81c03780830ead 0x1145778d67041a) (w 0x157c12782510392 0x144443f826f0006 0x28c443d852505fa 0x55c43e88031106)) (q (w 0x155c10680ce8007 0x7243508aef0dc2 0xc1c086b30d12 0xbf4288887f04de) (w 0x220c518887b0a4a 0x2212001c87d1006 0x21fc2f985a90c3a 0x1c7c6e488830a22))) (q (q (w 0xe1c35986b51252 0x28c443d85250006 0x9bc440888305fa 0x21f4288887f10ae) (w 0xe5de880316c2 0x21f2067c42d10ed 0x182c43a86090e0e 0x18dc43b447d910a)) (q (w 0x21fc23e8871085a 0x101a001c0030a22 0xc485447d8422 0x157e29285208007) (w 0x158a2d4c4ab172d 0xe6464a461d8a4a 0x2884001439d873a 0x21f41be89668d13)))) (q (q (q (w 0x21d430c883d0c2a 0x21f21bec00300d6 0x1ac534861996c2 0x21f21bec37d0006) (w 0x22142c086b58c12 0x1f1c0018631173e 0x26b42a388830392 0x1ba4372896312a6)) (q (w 0x21cc1be87c71716 0x21ec1cf83990d12 0x1f1a1bec51110fe 0xc5c586650386) (w 0x1ae411c8f5c8387 0x21d43858445142e 0x220c30582fd135a 0x18dc317888510ae))) (q (q (w 0x144443f839f0732 0x21ec30c80030cfa 0x14a42d089ce8b03 0xc28885810ccb) (w 0x21c4288887f019e 0x1d5a067c90b06fa 0x10b443b84310386 0x21c4288887f1676)) (q (w 0x1f1a0e1c0cf06fa 0x1b444de8b8b00ca 0xe6c4b380450832 0x242c1be88710006) (w 0x1c242a381c9019e 0x21ec1cc839f0386 0x33e442860910fa 0xc2888b891215)))))) (q (q (q (q (q (w 0xe0678bbd0c32 0x208429288971215 0x3cbc1d740cf8006 0x1a845d38b3f0387) (w 0xc410852503d6 0x220a067c0cf0886 0x33c30c437d8c5e 0x1446319887e819f)) (q (w 0x1b42c0c2a50035 0x1b643e80031042 0x221413385250d69 0x208406786330c5e) (w 0x8e41c240cf8006 0x2a34659835304c6 0xa940d2896f183e 0x1ae4306883d043e))) (q (q (w 0x220c44289ad0e16 0x18cc43f86190c5e 0x3e7442b839f0732 0x33c43d80031042) (w 0x18660c88ab8834b 0x10c46f887570f8e 0x1c2436a8edb10e2 0xe7c1cd8399135a)) (q (w 0x200c001882110f6 0x144406781a506fa 0x10b476d8870819f 0x33c43b80031042) (w 0xc3427e41a590fe 0x129446a88830efa 0x215c0d289cd07de 0x257c00188211f3a)))) (q (q (q (w 0x1d5c4ed807e86fb 0x24f4217800d0812 0x149c243887107ea 0x2d9c5cd80cb1dbe) (w 0x33c43b80031042 0xdf4222895f034a 0x260427f810a86fb 0x2a840658983119a)) (q (w 0xdf422280031042 0xbc45a0888486fb 0x4142448bad0f46 0x3244c18509090e) (w 0x3e7442b844506fa 0x33c43b80031042 0xe7e084896a86fb 0x11c72086bf0f45))) (q (q (w 0xd5c703877d19ae 0x1bc4062839f107a 0xe7437489c30d72 0x215c3168883110a) (w 0x208406788771f3a 0x6941be88730006 0xe744ea8c5e86af 0x144631681a489fb)) (q (w 0x3e7442b84eb1109 0x13f424880031042 0x1c1c43844eb873a 0x19f643d89e509fb) (w 0x17bc33e8581012d 0x5ac0d284eb05e2 0x1f1c1be8873073a 0x215c067887706ae))))) (q (q (q (q (w 0xe00188211f3a 0x200c0368df109f9 0xe7437286d30006 0xdf4439839b0732) (w 0x33c43b83570f8e 0xc28888828007 0x1b6140825e8007 0x2eba04bcdc51339)) (q (w 0x149413340038006 0x6960228b08819f 0x3b3a001cbbd0005 0x3f340e342678862) (w 0x14721becb4b06af 0x181c27d879501ce 0x55c0bd86ff01cf 0x237a1ccc16302ba))) (q (q (w 0x30ac1d3839b888e 0x18cc31786ab11ce 0x359a1cec6a10a4a 0x14942d181bb0032) (w 0x101c435863309d7 0x13f63178525073a 0xe7431786fd11bd 0xeac1e38a868a23)) (q (w 0xe761ce85250a22 0x16141d586331291 0xe7628884fd073a 0x14602880fd0285) (w 0x3e02036c1dd00d9 0x8ec14940fd927e 0x276469e41dd95fe 0x2f242a98527062a)))) (q (q (q (w 0x2cdc042823104c6 0x4400380130cb2 0x41c1a2804506fe 0x6ec1ba8a630206) (w 0xec12481dd037a 0x18cc0ce830f0956 0x2df47c38afe83bb 0x9240ce863303ba)) (q (w 0x306a0eec03b0756 0x32c2424375943e 0x87459f837d08c2 0x270469e44fd8912) (w 0x2cec55f85c88a23 0x151c0e387090596 0x29417781c903be 0x22940da83b30a22))) (q (q (w 0xa945b2851f0a4a 0xe540ac821d120e 0x144637f83171f3a 0x16cc02a8263132d) (w 0xb2c2c186391a7a 0xbbc0ef81c719f2 0x13f428880cb153e 0xa940778395062e)) (q (w 0x1bfc1be89070422 0x56410f8087043a 0xeb445644fd9f3a 0x2c28d8d3d0106) (w 0x18cc17784851332 0x8441528edb0196 0x1bfc59f8907166e 0x56410f8087043a))))))) (q (q (q (q (q (q (w 0x248c0a343ad9f3a 0x3c2c02a881b015a 0xc5c0da8d3d1c9e 0x5641ce8edb0c66) (w 0xeb437f8b650a3e 0x8741be80ef09fa 0xeb60ac821f010e 0xeb458c8311038d)) (q (w 0x1bfc0ac821d120e 0x294484869e875b 0xbc446680871cfa 0x3e94101820900f6) (w 0x71c59b890703be 0x48c1b6836f1a7a 0x5641d6896f0236 0x3e7408181070dfe))) (q (q (w 0x1dfc7af88868237 0x82613c8d228247 0x2c42126c24d109d 0xb9c176838505c6) (w 0x249433582f10d5e 0x96c02282630286 0x924039821f12ce 0x99c782407383ce)) (q (w 0x184c0398c7484cf 0x99a171c9cf1db6 0x93417186651db6 0x3ca41a542678c26) (w 0x3c4c0fd89df05c7 0x8fc3038267053e 0x79410f825b0b16 0xa1c158423f939e)))) (q (q (q (w 0x79410f825b047e 0x8fe2948ac7139e 0x273c11f8073158d 0x17d42ea81f8847f) (w 0xfbc2cf42678bee 0x32c5d688d90e66 0xbf418688390f2a 0x15a42a942b185e2)) (q (w 0xf24508801511c6 0x16e461c43ad968e 0x3b5c0a1813f0cde 0x13e454c8b7901de) (w 0x1bfc77387810606 0x181c3ef8ac7139e 0x18bc7b144f98aee 0x226c29e84f90ace))) (q (q (w 0x155c3038489172e 0x193459a85f289f3 0x296476b44fd9252 0x13f4337814502ae) (w 0x15b477387810606 0x155c02a84f9075e 0x3042a980870aee 0x1f7c41c80a503f6)) (q (w 0x2064508843f002a 0x1bfc5a383c90e8a 0x2e5c44d89cf158e 0x3d8a27cc6070912) (w 0x10fc288c3af1532 0x146e30389cf0dfe 0x5c56c889b08fe 0x3b9424486070dfe))))) (q (q (q (q (w 0x5944684567939e 0x84444f856d8c6e 0x1547c5886f12ca 0x31c06087df0aee) (w 0x3b943038839158e 0xe945bd889b014a 0x21c0e886ff0ace 0x2b1c4e785290b42)) (q (w 0x181c41c84f911e2 0x160e24484828acf 0x122424283bf0a21 0x273c2c1843f1dca) (w 0x226a288c6ff0c0e 0x12242b3851117a6 0x7c79d45118c0e 0x56c3ca81570eda))) (q (q (w 0x56e3dd8b150286 0x19c434a847d04a9 0x12244e783ab02b6 0x13e447881d10a52) (w 0x226c02a87750c0e 0x21c30386ff0e0e 0x273c27c85290b42 0x3bc2448ab5158e)) (q (w 0x2b1c08487df020e 0x35c223ec6070dfe 0x1c142a1886f0c62 0x15dc33785bd1f16) (w 0x29406081471392 0x1c1c44d805508fa 0x144407781090fbe 0x3b942d0808703a2)))) (q (q (q (w 0x14a456389cf0dfe 0x181c41c84f911e2 0x10443168ee6828f 0x15dc0e8889b1dae) (w 0x3c060808714ca 0x23c44e781fb002e 0x4243ef810709f2 0x104630386ff158e)) (q (w 0xf9c26a848115b5 0x1a5412a82110b1e 0x74402a81430ce2 0x2ad468c447d81de) (w 0x144631984ba8903 0x226c2b3c3c515b1 0x1204043851108fa 0x41c08487df0822))) (q (q (w 0x20e44788489158e 0x14a437f89cf0c0e 0x10fc241441189f2 0x1aec63483bf075e) (w 0x273c24484f90a52 0x87c587447d8dfe 0xbec17b4481939e 0x18d4437451182c6)) (q (w 0x1f7c44d85110b07 0x3040638a690aee 0x74423e80a5001e 0x2b1c2088481010e) (w 0x51c303883911e2 0x51e27c86ff139e 0x71c1ab831b0f01 0x28ec1f78a990b3e)))))) (q (q (q (q (q (w 0x121421f8bad075e 0x273c065874f168e 0x12240a38ac70c0e 0x39bc49243578dfe) (w 0xebc02a82f1116a 0x121421f8087175a 0x32c3a78b47047e 0x4243dd87df02ba)) (q (w 0x226c1ab80ef0236 0x51c7ce8edb10de 0x1bfc24484f90a52 0x38b20a3c607158e) (w 0x3e744378e6f014e 0xd5e134864a814f 0x17d449285d504ca 0xac40a1866f1252))) (q (q (w 0x3b9c21485151c26 0x29c319862d11a2 0x19ac34a86af0de2 0x21c02a81430ce2) (w 0x1f7c0ae80cb047e 0x3bc08d81090f76 0x23943fd89cf0dfe 0x3e744378ac7028e)) (q (w 0xc3038edb1136 0x8fe10e894a814f 0x39bc31682b11dcd 0x21bc37f8faf13da) (w 0xbb411f81c91f3a 0x273c30382f10196 0x2a32158cac7014e 0x8fc15881df83be)))) (q (q (q (w 0x1bfc17880cb05da 0xeba158cac7139e 0xf6421f89d707de 0x104640c8b9b03d6) (w 0x11642e9842509e9 0x2e4c1a783531366 0x3b94468869b0b66 0x2c9c25485770666)) (q (w 0xf2c3a783a918ba 0xfbc55883af1dce 0x3e7443788e50c22 0x23c406581111136) (w 0x51c1588edb0822 0x28ec30386ff139e 0x104600180a7158e 0xd9477382bd1991))) (q (q (w 0x994558838304d2 0x145437c86b91882 0x137c29b84fb11a2 0x21bc47287fb0c26) (w 0x3b6c06581111f3a 0x10fc30381470562 0x8fc0ef447d8dfe 0x1bd426c41df85da)) (q (w 0x11f426d4481887e 0x77c240841109ba 0x2b1c4e786ff0196 0x346c4e741df814e) (w 0x18cc5284411958e 0x28e434d8ee51e5a 0x84410e81c71746 0x28ec41282dd0822))))) (q (q (q (q (w 0x3e744378ac7139e 0x136c3038edb1136 0x8fc20842dd8dfe 0x273c16e82e905da) (w 0x16ca11fcac71f3a 0x2a940e38a390d36 0x2e8c77287331476 0x2b1c108821d1726)) (q (w 0x32c11f8f9d10de 0x226c02a82b103be 0x273c05386071db6 0xf847db8a4a85bb) (w 0x237447181a7042e 0x121424388d90d1a 0x23407983b10c8e 0x1b3c0a18da51be2))) (q (q (w 0x89c12086af0cd6 0xd3c7d78c310706 0xf9c1f782dd06a2 0x273c37f80cb047e) (w 0x2b1c3fd86130c1e 0x4ec0538f9d10de 0x1540ef87bb0562 0xc3038edb1136)) (q (w 0x23442568a5881e7 0xf740b1816b0f2a 0x1bfc09d80f302ae 0x3ce3038f9d10de) (w 0x18cc0c88e791dc9 0x3240a78edb1136 0x29c30380f30fbe 0x234476d8d56834f)))) (q (q (q (w 0x26340d3805903bf 0x29c30380f30fbe 0x335411d829681e7 0x2d5c68b829f04b6) (w 0x2f4460280cb03ca 0x29c0798087043e 0x29e56389cf1f3a 0x29c079cb0f158d)) (q (w 0x1e9448a82c4834f 0xe64468422782c6 0x21ba11fc60702d6 0x160c77242418c6e) (w 0x23442bb842d1eaa 0x20e45a388dd11aa 0xfc444d83ef014e 0x181c3ef89cf0dfe))) (q (q (w 0x69c077810909aa 0x69e37f8ac706a6 0x19bc2dc892914b5 0x1543d2813f0563) (w 0x21c73485771dce 0x259c46e88d5094a 0x13545508d4d168e 0x20e40a380ef020e)) (q (w 0xfc444d83ef014e 0x69c68487df139e 0x4fe30386ff158e 0xb165a383a911c5) (w 0x2b1c0d3813f069d 0x89c6d58fa6827f 0xda456e41a780aa 0x21bc31a85a30382)))))))) (q (q (q (q (q (w 0x31c04387df034e 0x12142bb889b03f6 0xebc1df83a914d2 0x20e45a38f3d087e) (w 0x273c2c68607014e 0x69e37f8ac7027e 0x1f7c58a82b10eb5 0x3bc08381090f76)) (q (w 0x7ee56386070dfe 0x12942bb8ee7161e 0x20e40a381a711aa 0x69e5638607014e) (w 0x12b40608a11180d 0x18bc77381fb0f2a 0x136c383889b1ec6 0x51c184840b1dca))) (q (q (w 0x163430380a71072 0x69c37f813f139e 0x145c02c8ae4827f 0x31c24281551bb2) (w 0x1bfc08488bd1a1a 0x32a20d3cac70c0e 0x59466485150b72 0x2bca113c3030156)) (q (w 0x226c02a87a50562 0x13ec79e8ed70846 0xc0c11388d111ba 0x137c10f8087028e) (w 0x15dc05583bf09b6 0x137421f83af0752 0x4fc4e78ac70dfe 0x69c3ef80a71072)))) (q (q (q (w 0x3d8c77242278c0e 0x18b420f862f1836 0x3b9c25786311e7a 0x137c1d783a9044e) (w 0x51c26e84db087e 0x1bfc10f8087014e 0x181c09f89cf158e 0x2ba45cb889a844f)) (q (w 0x18b44378f7b1dca 0x87c04384a50c62 0x181c0d387df139e 0x89c1a486ff020e) (w 0xeba0d3c13f158e 0x23541d48b47087e 0x69c77381fb0f2a 0x29c41c8147044e))) (q (q (w 0x21ba0d3c6070dfe 0x2ba421681fb845e 0x21c06085771dae 0x4fc4e78ac7043e) (w 0x89e77286070fbe 0x28440ad859511e1 0x29c41c8055044e 0x2b1c10f80870422)) (q (w 0x69c1d5813f139e 0xd2431686070fbe 0x28cc44d80ef020e 0x4fc56386ff1e7a) (w 0x1bfc26d88bd0c0e 0x146c772415b958e 0x3cf4519889b074a 0x181c37f8b4709a2))))) (q (q (q (q (w 0x56e31681a702b6 0x23443168c9d1dc9 0x181c37f815b096a 0x30a4750415b939e) (w 0x3b944688d6b11a2 0x89e30386350c6e 0x11466485b91c29 0x55426f88d102ae)) (q (w 0x22f40638a99029e 0x21c10881470212 0x273c56386ff043e 0x21bc17e81a7027e) (w 0x181c0538839044e 0x250a0d3c15b1dce 0x95470a86930b72 0x69c3ef42b185fa))) (q (q (w 0x20e40a382b100aa 0x87c0438211014e 0x3b9c4e78ac7027e 0x181c113886f02b6) (w 0xac60848bce834f 0xb7602280550fbe 0x31c1ccc05902a9 0x384c1b243dd8212)) (q (w 0x8fc28a84290e22 0x18cc46883dd0fbe 0x1db46c682ad0c96 0x39bc13682650ad6) (w 0x194c4d282dd04a2 0x17dc39b87350d72 0xf242a985550aae 0x7240e581d111e2)))) (q (q (q (w 0x23943fd8613034e 0x21c10e8211028e 0x273c56386ff043e 0x89c43782fd027e) (w 0x3b9c30380a71072 0x1bfc63d800302b6 0x100a0a3c9cf0c0e 0x355c20c88d10762)) (q (w 0x29405586d70f2a 0x21bc0b380771822 0x29c41c88e50ff6 0x21c02a83e70422) (w 0x226c563813f043e 0x273c37f814707e2 0x18dc00186070eda 0xfc444d876d16e2))) (q (q (w 0x181c4e786ff028e 0x23c446a83ac80ef 0x9543d281d10f2a 0x226c02a865312c6) (w 0x7442aa88f082b7 0x23643ca41a78392 0xec40d3889f0156 0x3b940ad86d70832)) (q (w 0x8440538839085a 0x1542c383ef07ce 0x2b1c09f821f010e 0x1bfc0a383f11136) (w 0xadc607139e 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,67),(2,1805979736741134346),(13,1917106),(14,9150643533480057020530),(18,6789163015433339715732),(22,277330306792439746886575341625),(30,7563957798873827778696),(32,995415378846400626),(35,986375740105891990),(40,10551947481160811274251),(43,120407261962397),(48,113813010768017),(54,1085494515534733454),(57,581901640830118012546023940122),(58,69823841746828046554751146),(59,118207164604447),(60,1058466322848080014),(67,1425454),(68,708186330525489717430808944659),(69,96217939001497),(72,846853145309220565352855535686),(73,255041945254986797511415685137),(75,614074783593735162487037575282),(83,14429905011),(88,117570471175457090184601610),(103,74962256311735307723989106),(106,96718677764131256539545629),(107,123709421101171),(109,544759208005242478348265988236),(115,8302021209459159621656),(118,65289115477109534427873425),(121,100066967896179),(123,8855256894083166642233),(126,10588994101595125514272),(127,86441553801713007995387935),(128,282277532887434866873424109578),(138,3166841946426044110890936057734487742502641690),(139,12214255649),(140,65288783368159464466333832),(141,102816619405467),(142,9150449855604658192552),(145,708166387603330048300157231130),(146,1013423727491358865),(147,871584749322576784880501506073),(148,113811266068649),(151,14832607381),(152,10588822942266880737311),(153,87971601793177),(159,14429798515),(163,14430060659),(165,720663361889706129),(166,68007981018575742002372745),(172,15705260215),(173,968337148313075743),(186,1008911880117420065),(189,1277980),(194,106115422740637),(201,9150598470542459920441),(205,66498041368780108440174737),(207,4564002723181297032928555589623839),(210,986376289995956239),(211,8338820102216348983335),(215,247723820377620494),(218,1753174),(219,14351864159359312584731),(220,122105197422654854925770786),(223,1013431426891849943),(225,71032730817085660781297838),(226,36573843362474465589395478),(227,12081004712),(230,36574286124867380379582496),(231,13208413748962376736809),(233,886453927976544622506295017512),(234,8633945479504779223127),(235,1324114369164148775),(238,306290688400543962477379709021922773835823),(239,123157584412796),(240,8892371075658583056529),(247,102816619552927),(248,15704965174),(250,86743637538542289527496718),(251,239478555724302879372056982676053456799775627191435274),(252,277330306866150144393750085666),(253,8322285632),(260,788225053955506321),(262,136355549880457),(267,10994736881380184383498),(272,8707921672960638042284),(274,1053944579131490446),(278,557121380504172481232485064840),(279,12953026656),(280,123707273224246),(281,15704719384),(284,864778000343646241),(286,544757696995631995089851752600),(288,15100510272),(290,6899870500373311791134),(291,8892389092256384262289),(293,130869429999517199419834399),(294,1080964527627829306),(300,15503843503),(302,8671005648673207345294),(307,511804786755282129721090455014657052999714),(309,129207314800655),(312,7084369466306188484638),(314,127008023109791),(334,11289920815357093109778),(335,72844680538322124993282214),(336,100617462112370),(337,102816485367922),(338,102816619585650),(340,100067639189619),(341,5030631863352923613366808732680307),(344,986406528444784782),(347,12215115830),(348,931043344219167655751412547668),(349,986406528108871734),(352,129207784521771),(354,7969961827025800487065),(355,1000369195234265582234898202696),(359,257522661221303457866307723295),(367,1121499123901980838),(368,4868357727313270613405914014793868),(369,56524034390564292112203926),(373,888878731603387024313852297264),(379,195611453197918226425913270294),(384,1058470720894754958),(388,1085496717511073962),(391,123709487775768),(394,1058451475145834560),(395,102816619053134),(396,869298093518168209),(401,2271889873847502041422045460684834),(404,7084369463005371957271),(406,129207784317098),(407,1116994424628682904),(408,11806208971939372072977),(416,23878683279857277890461727),(419,864778000343892001),(426,11806208973589243494429),(427,1012665177679242374300905603106),(428,105565599793213),(430,1058466322848276639),(434,2515266397298923014271456770277404),(442,326708295050058285496685299771450795343919),(443,8855446079355061403737),(446,136901748514988),(447,119861197004915),(452,12483739702),(453,20106845326120700079711506580979965986),(454,34155069282441684479819793),(457,131953878761569),(458,1008911880251703329),(460,87421510402193),(461,74962071826273027374088306),(462,1058472921126355058),(463,8080516178031087370354),(465,14794739153262386675778),(468,14430052505),(471,14228750536),(474,1468229558850879559),(475,972895730905194646),(476,299610809352780439751368302624),(477,8855369511014033899617),(478,1058472920455127154),(487,1117016967100424306),(488,869297544567668850),(489,61146921975065661993044060364001869858),(490,11437526309087280939033),(492,127008157278374),(493,8597196169775274377330),(497,5030631862445970836595770831593519),(500,12175328519691929477130),(507,1053962173465305230),(509,10551893412126692425745),(512,511841506800300719987525046715560516452374),(513,1013428126947156118),(514,544750443698991235197847158899),(515,129207784546474),(518,11474419802734741610528),(519,1080969473349263407),(522,1017933376915914866),(525,103366957998188231465033759),(526,871584749101432061770966245408),(533,128656685801569),(538,54103894787536067051593742),(542,12470512453668838203410),(544,118211795902578),(545,120410819158130),(546,120410953375858),(548,986405979695562867),(549,119860996235379),(551,869297544567799922),(554,14430101663),(555,12618505239924549271567),(556,4464548965583463874585),(558,7859263322892843270280),(560,1117015867252736089),(563,8670956121171934175346),(564,869295894763380881),(565,874048232893662331517752565782),(566,26599578080260235488075790),(568,589388002770738417019819339684221330645021),(569,8855301933380123099169),(589,123314123386405014953541657),(590,1117024664487215279),(591,12618117929805699014681),(594,136903762043084),(595,968391028141899890),(603,123709622419609),(604,136903761952921),(605,1008892086759727135),(607,16926990841650492131713038),(608,1117015867454570701),(609,1040451924875460722),(611,436899197472727065),(613,66497856833787026402918545),(617,127005338452127),(627,119857237205085),(628,123159933321309),(629,614090803779540657958492364914),(631,122408351372412926619615298),(634,2515266406971510306941989988876316),(638,127243907144476693860114454),(641,8670960626972464095346),(642,11806704430571753766944),(643,6936818041063652671602),(644,986407080079573106),(645,8486322008206566809616),(646,8265105228602035347534),(649,1085497268139040913),(652,103367622153040725921095702),(656,8670987648569691291822),(657,194621209395299),(658,129208120270962),(659,15705358563),(660,15436898419),(661,15705333875),(662,299616551934913580619228512281),(665,106115288629401),(666,8855301908088200896543),(667,8154429270511809306781),(668,1117015867252506713),(669,121510397894859),(671,115456841883737),(674,13023964330318157512736),(676,1121496924475826326),(678,1117015867520909405),(679,15938383244286520385567),(687,71032915284523648158122098),(688,13282160193960348811304),(689,127008761372879),(690,59822521789457141373682874577469112358),(691,129207314866383),(694,869262900018274329),(696,1035941176475836487),(697,1117024664621465800),(698,1117024664621465777),(699,10201489432),(700,1117020816129196200),(701,1117024664621220008),(704,128655411306610),(708,131957100494945),(709,1062978719843836079),(713,1013430327111262322),(715,14757953769650516557876),(716,1639378441399517228),(720,1080993118353318063),(723,963870386419859479),(724,136904298913999),(725,14508844018487257410486286),(726,12483543070),(730,981903480452710515),(733,93696068076206599713513494),(736,97863179329587),(737,124808731189362),(738,134155586912370),(739,134155586650226),(740,134154512908402),(741,1099002567986659442),(742,1013393482733314071),(744,931005871208527255603281461304),(747,15503843473),(750,1917146),(751,7261716728910819203424703360581662),(752,711647914283884559),(753,9150449851753615007760),(754,136355885252788),(756,129206173704365),(757,7121285486749087408273),(758,8523229028602338467990),(764,123709487833233),(765,8265010637068486033438),(766,131957033476273),(768,15705161806),(769,65289853522512868277403784),(770,255041945144283810672975011862),(780,123707340349585),(781,14352125398379102158906),(782,1058472920455176306),(787,15503843343),(788,129205166858286),(789,10589363421503380185110),(797,1751936541212688394),(798,13892903054),(799,1769950939722170378),(800,1787965338231652362),(801,14315123789751604543522),(802,2312442300355490579888528234397714),(803,1823994135250616330),(804,1842008533760098314),(805,15089887040847405711394),(806,3449143),(807,1400676665629884454),(808,3514655),(809,3547439),(810,750248187656341085507639566350),(811,36572404390318332344320032),(812,1117016964482875506),(813,8892389116448727556210),(814,3449113),(815,3514649),(816,3547417),(817,222849156487367541195838472202),(819,3416349),(820,869297544366366874),(821,3383583),(825,8264852999535111446559),(826,26599578134303431016497166),(827,14499591230488700059682),(828,14647165183078376472610),(829,72544220164525770350887084),(831,8043600154838469697559),(832,1053965470992179231),(833,3186983),(834,129204428857517),(839,1040432681274704047),(840,10551974489564368805902),(842,3481903),(844,119859653353536),(845,100617193595030),(847,14631305280),(848,1058472919313989746),(849,127006882013353),(852,3547447),(854,117269494288334069109948482),(856,129207314800799),(860,3547457),(861,1085496717980950733),(862,871584748658485019619367772192),(863,106390084357094681826557981),(864,2908499),(865,14942313105852063088706),(866,15052993570294320398402),(867,4464630027627306311705),(870,842269899086766222),(871,3383631),(873,3481935),(876,3187027),(878,569514684613642303519270297682),(880,9150666051479267647654),(881,96718234826095207838384153),(883,121510733349021),(885,3383643),(886,7564079388915934544008),(887,122408203798455938494070850),(891,222109000089699),(893,927847636714397726),(895,1785971),(897,3383655),(898,3449191),(899,15772377295),(904,11806461178467179749408),(907,8633923006042299809964),(908,100617260548239),(910,1058472918575866001),(911,3481969),(912,1080993118353596618),(915,9150593972440189042721),(916,9150449851754554531870),(917,2454431560583041301546289728946210),(919,9150449853955188408377),(920,1053945129088696474),(924,34456821090472030252523530),(925,968389380955103382),(926,14698537165),(927,1040434328931033134),(928,118208171483169),(929,1008889883777048600),(931,127005405601937),(933,869278297476423704),(934,711652313672458273),(940,7600923336367873310753),(942,8043645194136902647841),(944,8892109854235006476424),(945,8633859946850014077069),(948,1017933926738837618),(960,1117015863091757145),(964,8265127751547974066200),(968,64985666478548018057191457),(972,7600878292668978028559),(973,8855256894083166822423),(976,9150427329908933083256),(978,86441110935733452277014553),(979,68008792679818029053501463),(983,968389379277144214),(984,9150643509288452178040),(987,15705047104),(988,131957100642510),(991,1058472916629209118),(998,1695895),(1001,128658296512614),(1005,1053968770467029063),(1008,2515308503280075497729613917339700),(1014,66497598520821549844570252),(1015,539769061058762446553242501160),(1016,8265069173412978876431),(1019,1008911879848075288),(1022,118210050646062),(1023,96718529974000387191210001),(1024,96721149956651034312310814),(1026,103916332564659),(1027,9150666030035837517881),(1028,8265123235306245586977),(1029,23878056036510077672480790),(1030,837770147146154099),(1031,1085496717980852429),(1032,8670987640872774353070),(1033,13893181582),(1034,1121523315976560841),(1035,279800745929950888722046328849),(1036,127008090284215),(1046,255035295166715121084143968278),(1050,886437612163876186140134916160),(1056,8265105217604838694970),(1057,463043376060961994285355622414),(1060,837768498281513018),(1064,886437612163849164542370693178),(1073,1085496714558021798),(1077,1062978720179241074),(1095,136903627784396),(1103,14206428078128464511811598),(1104,113811266068646),(1105,1017933926604423282),(1109,1117016966630621298),(1113,1013412731167154326),(1114,132506319429747),(1121,4543799557155107736773363735101585),(1122,1917109),(1126,842273746773524594),(1130,119311441690777),(1134,123709622509772),(1135,9150643533480191475826),(1139,74962256311735308865028210),(1140,1058473471284658290),(1142,106114953126063),(1146,124259109585010),(1149,1121520566459342962),(1152,1062978720179503218),(1153,986407080079966322),(1155,102816686727282),(1156,2398328957001978265617),(1158,1117005965339533409),(1159,1117024664017289336),(1160,1085496717980688557),(1161,8301958157414907936913),(1162,2629919),(1163,19647258430245742634549270),(1164,2548015),(1165,1058472920589369458),(1166,9150621011627119288416),(1167,9150593972441799458873),(1168,121510599155912),(1169,2941215),(1170,19647110820264355939172366),(1171,102266998014131),(1172,3449209),(1173,26296202859679909463449626),(1175,7600923336368410181665),(1176,72544220164526320643596403),(1177,842273747646120104),(1178,3383599),(1179,3088671),(1180,8338914727845095194738),(1181,1697910392007360544),(1184,4464580488031405129753),(1186,6899906535768945041562),(1187,36573843430029008950460454),(1190,1008911880251736097),(1191,11437445227251558137903),(1192,36574286084320138245832736),(1193,3481959),(1194,2629935),(1195,1058466873409683663),(1196,129207314800711),(1197,1040451924875927757),(1198,1121520564580032626),(1199,990912328974811250),(1200,129206509478030),(1201,3547423),(1203,1058448728514674830),(1204,11142297321521979711530),(1205,842273745968218226),(1206,4665508870660845252996294051749920),(1207,846779546565165170),(1208,11806425149669892284448),(1209,8855419025868775497821),(1210,549912921612689062071761653171611609776142),(1211,13892698183),(1212,7969808679346279465096),(1213,113810124972103),(1214,13892116495),(1215,1008911880117485601),(1217,986406526230118514),(1218,851283145722814619),(1219,67706745768919601726627870),(1220,127558852591791),(1221,1013397337400287374),(1223,11437526296992653131814),(1224,1117016964818419826),(1225,74961665925842512922214550),(1226,36574175493949131160223792),(1227,14508844018487257410519054),(1229,1013416029701980302),(1230,9150602976892477169778),(1231,10604142622),(1232,19647258394216945615552526),(1233,968376734893449369),(1234,3514721),(1235,2892097),(1236,1117016964952678514),(1237,1786042),(1239,1445681871819423758),(1240,3383607),(1241,36574286084320138514333728),(1242,2629943),(1243,19647073926779507122053142),(1244,2810167),(1245,129208187412594),(1246,3449175),(1247,2810143),(1248,26599578080260235488083990),(1249,3383639),(1250,8264852999535111446558),(1251,2547999),(1252,16624574865262352122691598),(1253,1891538234929102862),(1254,120411020517490),(1255,1917043),(1256,1058469622188793970),(1257,9150593984536427307062),(1260,2398324453952106733582),(1262,14315123807345938333762),(1263,98967590600828),(1264,1589806406616612896),(1265,986391133402873998),(1267,1916979),(1268,932341340804694166),(1269,123709890977992),(1270,19647258394225192422604814),(1271,127008023109774),(1272,23879015370789649801011222),(1273,1085494517078286505),(1274,136355885252797),(1275,1044962120432017583),(1276,1098993770350174322),(1277,100617327722526),(1278,1013431426757615773),(1279,123702105399360),(1280,1058452027854921882),(1281,1053928081825734717),(1282,13208413754460270542886),(1283,19647110820264355939139598),(1284,116560246309013),(1285,1117015867454496920),(1286,14508844000472858901004302),(1287,128654740144299),(1288,127008090284182),(1289,8892371093802672767112),(1290,11843201538727830872090),(1291,1013430326775996573),(1292,103371238160766872184209430),(1293,120406858686539),(1294,1008911879848984609),(1296,14430101679),(1297,8855364983772758269967),(1298,1035947773276839975),(1299,8080646800016091431062),(1300,1116998273120780461),(1301,544759510679549847462653173908),(1302,1017928976990388338),(1306,7969898772231695442056),(1307,1544801199621603384),(1308,8597025012095827361942),(1310,16624574905800796888285198),(1311,8670816494190054449266),(1312,1121523314097250473),(1313,13872496542762679066649),(1314,1400686012351053880),(1315,2398328957002448101393),(1316,9150639008432972570679),(1317,19647258394225192691040270),(1318,13892837530),(1319,113811198918815),(1321,132503232192687),(1322,1116976274834137143),(1323,61661710828964941218824328),(1324,1013430327178428573),(1325,13872496542762075086873),(1326,123709890822301),(1327,13208332681418425950255),(1328,113810192195734),(1330,1058466322848465038),(1331,8486213926217247629345),(1332,129207314800782),(1333,57128054056024804384047118),(1334,1008912425846169617),(1335,927820695659618382),(1336,927827290380312637),(1337,463043377573595008880301309966),(1338,864778549227036736),(1339,1058448728581857422),(1340,1053955570086527073),(1341,12618036865563303231567),(1342,279794095952431733781381193750),(1343,19647258430258388293386262),(1344,103915594293390),(1345,93469830922286),(1346,36572404390318332344270870),(1348,100615985537169),(1349,1693488165703065656),(1350,8080516178031825715357),(1351,120410416210079),(1352,1017916332539568242),(1353,16711803063),(1354,91819892490382),(1355,1058472919582457970),(1356,1058469622188712090),(1357,124258907758706),(1358,1058469622188753101),(1359,1040449723973427314),(1360,14430126247),(1361,98967926169768),(1364,8338941751643963318386),(1365,118211594494102),(1366,1080969473349509184),(1367,1080969475833340048),(1369,118211594543254),(1371,1116998273120706712),(1372,100616052662417),(1373,765690009562390577),(1374,41210936229533772057357261927011115072),(1376,986402131606552718),(1377,31435871654542306642878486),(1379,1523827),(1380,1042382087290659613793833115686),(1381,1013423726350508177),(1382,842273747041992818),(1383,869297544030929050),(1384,8486186851289478258712),(1385,29319845722916825407553568),(1386,72544220132991775053922418),(1387,123157785501792),(1389,23879015370781403396653070),(1390,6936818044912748806259),(1391,12986944727638752886809),(1392,36572404367797585294180384),(1393,19647110851799450076315670),(1394,123159127916668),(1395,8296213655892576140887563882962958),(1397,120410617782426),(1398,7932816109807967150113),(1399,1058473471284396146),(1400,132501755330590),(1401,16926990841650492131688462),(1402,11806479192865420607517),(1403,986391685037965471),(1404,1080992560543703119),(1405,123617277192009961460531234),(1406,8296297847301297351307029624668192),(1407,96767761850508),(1408,1040449725517127830),(1409,1013413832088191132),(1410,846779546565034098),(1411,932347937874485393),(1413,127005942538399),(1414,127558852665510),(1417,119861331779699),(1418,10551785325185745502233),(1419,26599578080272879938953242),(1420,12282306713),(1421,108202661326189092844003375),(1422,10551929453568162258970),(1423,130306826453197),(1424,15503999127),(1425,118211594469399),(1426,6789122479188201341073),(1427,299615645461891771489036132384),(1428,1058455326389821582),(1429,1121516718168154226),(1430,15571149026),(1431,129204025581643),(1432,15503999183),(1433,96768768680078),(1435,102816619290738),(1436,8855473096552094556231),(1437,3514711),(1438,53199119357155448965939336),(1439,109413957820530),(1440,4612122915974116999197),(1441,846820507706706249576388157522),(1442,36573843362462369485094944),(1443,14497276114),(1444,1121520566325100658),(1446,846820506821127387566534443087),(1447,13097638680886774136866),(1448,542278793642921171429886263318),(1449,1917114),(1450,986354846498824281),(1451,1058448728514674833),(1452,842273747243212914),(1453,299612622557006382263531986969),(1454,113811198918822),(1455,1058466873409683661),(1457,129206509478086),(1458,8338910223695779127410),(1459,120410952818802),(1460,1080993118353457354),(1461,136355079987377),(1462,12618009843415447429145),(1463,8634062633025789968498),(1465,1523813),(1466,1080987066072424472),(1467,8633787881006215995425),(1468,8670960626971792859293),(1471,118211594076303),(1472,931039717331005828323848421448),(1473,64987511270063823201181838),(1474,11806353092076122865689),(1475,824258249557745814),(1476,8855495628299160641650),(1478,972895730301067417),(1479,1044962121573015718),(1480,15503441950),(1482,1058470170803519662),(1483,14497276111),(1484,136903627759820),(1485,127008023134391),(1486,1040427732532715665),(1488,2292152473388800892537029227970585),(1489,279798327561762288056119066655),(1490,71946493676246668789299004826024402958),(1491,127008761258150),(1492,127008761258167),(1493,10551929453568162258958),(1496,127006881923177),(1497,1013428677709660317),(1499,13893189777),(1500,129207314800785),(1501,13825949774),(1503,1040455772965273766),(1504,119858982264886),(1506,11437373169657520111641),(1507,824246703410585742),(1510,8375664079363223412878),(1512,1058448728716075162),(1513,118761685901462),(1516,15089733922307694649371),(1517,119859251167286),(1518,11806479223652350337056),(1519,2039994),(1520,12214755382),(1521,117269494144196338226946082),(1522,12214558774),(1523,14631223350),(1526,4612122915974116933661),(1527,1116992773347090489),(1528,1080977172481187894),(1531,1058459725644292241),(1532,102816485294234),(1533,123707272855606),(1534,986394433816969373),(1536,127008761372847),(1537,132503365746742),(1538,1058449279075868826),(1541,109413152407694),(1542,15772278970),(1543,113812742463647),(1545,8670987648019868508330),(1546,8670987648019868377263),(1550,1040428282691272873),(1551,11812593834),(1554,67707852753721205614714937),(1555,1008893188419747873),(1556,14430101649),(1557,118761685827751),(1558,571996609764109550677930729494),(1559,16643981371),(1561,864795044317896860),(1565,131956429406352),(1568,1072111387911702669827462397966),(1570,1040432681274695830),(1573,118209245347999),(1574,279794095989347741577211330592),(1575,15503843487),(1578,1695930),(1579,11031603344631304355874),(1580,11806425149670160719904),(1581,19647258394225192691089440),(1582,128107534688406),(1583,12987052816778924843040),(1584,8855495625552529277082),(1585,8855495625550381531290),(1586,15503999119),(1587,11142342363015744405542),(1590,986391135013691551),(1592,8486511180284925698087),(1594,927843787484307514),(1595,1080977173152276544),(1596,1008919579114479680),(1598,1008911877231206464),(1599,69521499588903459315114023),(1601,12617969311018801094687),(1602,7563957791726800871560),(1603,1080987069697228864),(1604,1008911880251637793),(1605,1080992563093913697),(1606,1008919576832778270),(1608,648586521364258831),(1609,26296534901072137126412313),(1611,1080987069697146934),(1612,1080990368231374945),(1613,12987070831177165439005),(1614,1058466317277732961),(1616,1080987069696950302),(1617,26296202859679909463449614),(1618,12953305118),(1619,1080977170870575134),(1621,16644522104),(1622,8855365002462174257199),(1623,7600923336362504347663),(1625,986391134678106271),(1626,96218006151318),(1627,96218006151321),(1628,102816149790893),(1629,255044967790932804961032200217),(1630,810742502202261534),(1631,1080950781651836958),(1634,1121524412870746278),(1635,1008919579114733632),(1636,36574286124867380446691360),(1641,102816753819818),(1642,101716571013289),(1643,10671562897),(1645,7969898751338826875028),(1646,837765749569536142),(1647,113258019954705),(1648,102264245985359),(1649,842269349196808334),(1650,12483526684),(1653,1013397337601654926),(1654,15906078861),(1657,1080983771161567322),(1659,9150566928848098377817),(1660,9150634525731381903510),(1661,833266548525547670),(1663,1053962723422486682),(1664,118209245339802),(1665,8276094665860160089353458796740640),(1667,118209782366383),(1668,986391685037899935),(1672,96722920871102612439957536),(1673,9150296712868308394014),(1674,927825095786635288),(1675,101167352111254),(1679,96768768680081),(1682,96218677321873),(1683,26296534923593984359268377),(1684,11812593815),(1685,7121285482350571135129),(1687,111225640025577860217970735),(1688,8892141388778314014750),(1689,990912328639144093),(1690,1008926173902381086),(1692,1058442131310518414),(1693,74961333740315296645193758),(1694,14631026718),(1696,10738720922),(1697,66498484158208914712928410),(1700,7600878300365559554063),(1701,75263159357832243644145800),(1702,14430126223),(1703,123707541291066),(1704,9150296712871999447073),(1705,120406858768467),(1706,79173159493711),(1707,113259362353249),(1710,108202698242195238399959087),(1711,26297162157928485549760526),(1712,1035941172315086919),(1713,12349530255),(1715,9150666051479267508390),(1717,113258020085857),(1718,1035951073422876774),(1719,123705662242846),(1720,1117019159747502185),(1721,824246153520562329),(1722,101167352111263),(1723,1013406134097330321),(1724,13892968599),(1725,1080993118353195178),(1727,131955221282913),(1730,6752323580377926148246),(1734,124806650757288),(1738,129205167063215),(1739,13892968618),(1741,15089733908563597959195),(1742,990912328102273181),(1744,1085463728873414798),(1746,10551893420373096783894),(1747,255039526407083772286255489046),(1750,127558852731046),(1752,86441406191725022686732313),(1753,1080993118353236138),(1754,1040432681274720431),(1755,34154552733070276633559054),(1756,13208413754460270772262),(1757,1058448728111824942),(1758,1040437628540108969),(1759,8486430102296889712670),(1760,13892829214),(1761,127004197232670),(1762,8375664084311025746090),(1763,824254950418817166),(1765,127008761258153),(1766,1040455771018895529),(1767,1053941280395296874),(1768,13825368142),(1769,71946493708433412669367604883407241247),(1770,8486430115490425069607),(1771,31435871654537908059422734),(1772,113810125045910),(1773,7261716728910819167369514036420638),(1775,702645114417979425),(1776,7896044219949998620695),(1777,963870386016215063),(1778,1008893188151312417),(1779,1008905284121591904),(1780,38219483530618670629929661365341126678),(1781,9150620988537844391975),(1783,120409073909919),(1784,12322780866295170981919),(1785,100949106358957323512569887),(1786,11437373169657520111647),(1787,411077715929231053555777641852316439298066),(1789,15705309280),(1790,15034171488),(1791,8855148809891133005857),(1795,11806461196059701379097),(1799,120410079993939),(1800,1080949679992610877),(1802,299601136580997818180438376462),(1803,747805852612901954708832616486),(1804,9150296712869919252510),(1806,100616455241785),(1809,8043744286519219970071),(1810,11843201539279130247199),(1811,240186664156269352916145717279),(1812,37783396393906147640672288),(1813,1040455772025577647),(1814,96722920708922994317451296),(1815,26297162157915291007500302),(1816,792352958149339777467081490464),(1817,98967590600819),(1818,16107651184),(1820,55315034689386229911437448),(1821,8855473083357954695207),(1823,8154384206473894936712),(1825,1080966171660509242),(1826,128658095661223),(1828,16108044400),(1829,113643491624268673533354039),(1830,14832754893),(1831,16107913328),(1832,9150512907648506642489),(1834,1080977172749623354),(1835,1080987068756779072),(1838,8633945525140551712796),(1839,931005871798895159290219675704),(1840,136355146842232),(1841,7600896314764337471503),(1842,15704998013),(1844,1008893188419584033),(1845,128655344189494),(1846,15704768542),(1847,1080969472007086127),(1848,102266662387880),(1849,1400667868462891030),(1853,131955220938876),(1854,14630912016),(1855,15436824678),(1856,1008923972597653593),(1857,119856432029793),(1859,846853145309220564801958363154),(1862,15705006261),(1863,13577312604388730609711),(1864,7121285486748886106257),(1865,9150422813660022513722),(1866,1116976278793887833),(1867,15033909344),(1868,1080949679992873053),(1869,711652313672720417),(1870,1085473073916936225),(1871,747788327321254800621033611302),(1873,8855139800492855271457),(1874,54408008319310178454085665),(1875,8671005662962629926983),(1876,12483493912),(1878,255042247670909137507758366745),(1880,58337054090517622958440584),(1882,12953026672),(1885,128652525150224),(1887,986394433817034909),(1888,12885844032),(1890,15436873824),(1891,12483428368),(1892,810742502202245148),(1893,15704653840),(1894,14362239062),(1897,7121285486749087408281),(1898,15033327712),(1900,1116998272919207993),(1901,1695927),(1902,1917111),(1903,118211594543287),(1904,74962256293718160435437736),(1906,16107069552),(1907,16643981427),(1909,123159933067360),(1913,460569009612024922585177374778),(1916,9150666047630171045977),(1917,9150593984536695742522),(1918,128657894359136),(1921,945838393240854617),(1923,8265069192108837552161),(1924,8486367051903113371681),(1925,14630977560),(1926,16644784248),(1927,16644915320),(1929,1085468127255675049),(1930,8486466157489234174016),(1931,13245307233810858565664),(1932,927843788423290895),(1933,1945611670450126886),(1934,12885647424),(1937,12886425664),(1938,123159127752817),(1939,74962293209726506155507880),(1941,100617260703897),(1943,8670987648569557074094),(1944,118208238706833),(1945,2398324453952576544793),(1946,113810192195737),(1948,123705729687694),(1949,65289816399338940839149704),(1950,14497276047),(1952,1085470326815842477),(1955,8634085111984552419361),(1956,8634085138376321482785),(1959,864778000343957537),(1961,8634085138375918829601),(1962,2398346975798534291481),(1963,1008908578696323130),(1964,571996609764109550677863374870),(1966,96722736381154319414001696),(1967,10551929459065653248025),(1968,981897976048525402),(1973,1085463728604979342),(1974,16926990787607296603275286),(1975,8043428983966091452445),(1976,11806425149670160793647),(1977,10551893420373029634070),(1978,71031476294353117611524250),(1979,96723215973969593341706272),(1980,119856432029775),(1981,864776898683871263),(1984,12987070831177367224352),(1985,66799645508284469707153544),(1987,1080969475833340078),(1988,106115422871725),(1989,34154552728566677006180377),(1990,2312442301262406305528384630046738),(1994,123314123386405015691821122),(1996,8117553796211801309340),(1997,34155069282443334821085215),(1998,1581239),(2002,1058448728514699406),(2003,2398324455051618361358),(2004,279800745413397015364444094489),(2005,299615645461810701747874029590),(2006,11437274089914821189654),(2009,842273747780182166),(2010,7121235930108675588232),(2012,1085494518957351078),(2013,132506655146159),(2014,8486511167094544711713),(2015,119860592877646),(2016,14631419982),(2017,15436562534),(2019,12618009843414642122777)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2574519 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x30400f89790551 0x21bc083866911aa 0x5940b584bb0f2a 0x2b1c287815b02ae) (w 0x51c1f780a70c0e 0x1de03b89cf0dfe 0x9020adc8dd0589 0xec40d341cb82c6)) (q (w 0x1e9c0e5889f13e2 0x1dc468815b0aee 0xf9c10880a71072 0x15409d858707de) (w 0x2b1c09f821f010e 0x1bfc0a383f11136 0x234203bc607139e 0x355a053c1650396))) (q (q (w 0x273c0a383f100b2 0x1bfc563810902aa 0x4fe30380770fbe 0x4fc46888dd1e79) (w 0x1f7c08483ef02aa 0x181c563814700ee 0x1f7c06386ff139e 0x136a03bc60700ee)) (q (w 0x2fe40e3413f8216 0x51e10f8fa519c6 0x264a0adc0c71bb1 0x1f120d3c48308ca) (w 0x1d343bd875502c2 0x3c2c26388d082c3 0x2f1441c42278c16 0x8fe3058f0b144a)))) (q (q (q (w 0xc27184e10fc1 0x5c40b781fa855b 0x31c0a741fb8f76 0xb164d581570206) (w 0x7ec16280a70fbd 0x98c1c0886e814f 0x23fc12d83530c6a 0x21c6b8821f0696)) (q (w 0x8fc2fb81c90532 0x1aa439683d505ae 0x2bc37489c30d72 0x22bc6b08497093e) (w 0x23044d585dd014e 0x241418180cd05a6 0x1eec02b87de83f7 0x8fe0ab816f02c6))) (q (q (w 0x55c02b856d0fbd 0x8ba162c23f10de 0x21bc16287bb02e2 0x2c1c0fd422f847e) (w 0x5e43dd8e7d0c5e 0xe7431b886f02de 0x8bc2ee89ab0dfe 0x1eec0c2886e83f7)) (q (w 0x7ec468817102fa 0x89a0fdc22f1356 0x22bc0fd87df0396 0x33411788c1014e) (w 0x5e60bc8330819b 0x171a0fdc39d0bb9 0x6c2928aef1516 0xb5c16c82990392))))) (q (q (q (q (w 0x1772113c64d1252 0x153428a422f8986 0x1a5c49489a50be2 0x9b473e423f8d26) (w 0x8fc127826300fe 0x55c2048dfd0d3e 0x173c16880e31202 0x171c4c8859b0c6a)) (q (w 0x25741518a0b11ce 0x21c4d5821d038e 0x319424483bd1802 0x2c0e488e90aae) (w 0x101c10886a103c6 0xe742928a111236 0x8fe1e48487088a 0x2d9446685251c89))) (q (q (w 0x173c2e342c5817e 0x3bc0a342dd8532 0xe065d58b1d008a 0xeb616b89c70281) (w 0x1a821decc5d171d 0xf7611f80150792 0xf86465863710d1 0x9940fcc2bd03f1)) (q (w 0xdbc10e8adc857b 0x37fc0af83e0880f 0x33221f0c7b50fb2 0x23f4465830302ca) (w 0x137c24484af037e 0x59427d88ca8813 0x6a205c7d907c2 0x63c0a744118a4a)))) (q (q (q (w 0x8b60a6822c887f 0x11964b98ea30a29 0x11920bcc2fb02f1 0xf521bbc8cb06ee) (w 0x24545d5446583a2 0x534040447d8e22 0xab2040c1250106 0x17d428a8f810566)) (q (w 0x19ac1e689290de2 0x2c7458b892b0cde 0x236c434880702d6 0x1bba092c8fd1066) (w 0xc320414d8006 0x1600180048903 0x1922254c0030c8d 0xc27a44af8006))) (q (q (w 0xe8e00183a2896b 0x2772268c0030d85 0xc36244e18006 0x13d6001863a89c7) (w 0x2f6227cc0030c7d 0xc39545118006 0x15360018d9a8a37 0x37da277c00309dd)) (q (w 0xc05845558006 0x6de00181b68163 0x1ce22b6c0030cc5 0xc57345838006) (w 0x16560018ba48b0b 0x7da24dc0030935 0xc7ca41f78006 0x11c600184708b3f)))))) (q (q (q (q (q (w 0x4522d1c0031ba5 0xc68141158006 0xb6001802c8b7b 0x2b32001c0030d59) (w 0x38fc4af45d38236 0x10bc3b381a10dda 0x2d9c2c988d51196 0x345598895139a)) (q (w 0x23fa2eac445090e 0x273424485ef9936 0x27442938aa88c1f 0x1bc430788cb0c77) (w 0x17543c78b150cd6 0x3e7441984870792 0x232a2eac9cd088a 0x19ac37886370bde))) (q (q (w 0x12242ea80a50282 0x1ed408689cd07c2 0x393a1f0c13b01de 0x393a1f0c3e1020e) (w 0xf861f087d90212 0x1724354829905ad 0x102428a85cf0df2 0x232c47e840b0606)) (q (w 0x6fc447878f0fb2 0x30406384df1242 0x13645758489014a 0x11144e684dd1306) (w 0x3e7441983e11c9e 0x1a44017814087c3 0x1ae44b1866103ee 0x1e3c28a8a550df2)))) (q (q (q (w 0x30426f888f1066 0x136457580a50196 0x11143fa88db1306 0x10260b589cd0912) (w 0x1bc406881130a29 0x2c54337866b0cba 0x5ac17d80ab1eaa 0xa9406582ee8227)) (q (w 0x201c5a088fe8817 0x1ed4089878f1656 0x21a420480ef020e 0x273424488cb07c2) (w 0x1114550840b1066 0x44c15887d88227 0x6fc4e6411396ce 0x111408982b189b2))) (q (q (w 0x295411385268813 0x12ac41989d111fa 0x164c065866f1552 0x10240778141139a) (w 0x1ed41f0886902ba 0x2942228113142e 0xf8406387d887c3 0xf244e8852687c3)) (q (w 0xf8428484871552 0x21a089c4450226 0x44c72743c99442 0x271409d86728227) (w 0xb6297802c87c3 0x8f2204c13b0f4d 0x704203423d8382 0x102e2498cba880f))))) (q (q (q (q (w 0x3b1c2d681691d2d 0x137605281448957 0x1bb22eac44509b1 0x194c12a45ef803e) (w 0x151c2c6870b0422 0x902307c51f0a4e 0x2ecc7bd463f82ce 0x12dc31b87df02ae)) (q (w 0x1f7c31f876c8c83 0xcac4a289aa8c7f 0x48404282031546 0x3944bc80eb045a) (w 0x3dec52c862f0a3a 0xebc31f86370056 0x190425b87df02ae 0x4840e587948243))) (q (q (w 0x89404341218fbe 0x9b402682508397 0x29cc0778924844b 0xd6c30d8be2845b) (w 0x1eec0868383098a 0x50c335811b0d5e 0x21543fd88e501de 0x1547ce886f0276)) (q (w 0x32c05f896c86b7 0x149c2be835b12d6 0x215418b813b0a7a 0x1044478435b8a1e) (w 0xbc4548822d06b6 0x1547ce886f054a 0x21544838855062e 0x18cc42188fe845b)))) (q (q (q (w 0x21bc152822d11a2 0x215418b80551f3a 0x41c54f82c4845b 0x87411a8527160a) (w 0xc4418d865913be 0x1e542e98907063e 0xa9409d81630472 0x21a11acf9d10de)) (q (w 0x2154669821f045a 0x21c02a8316858b 0xc7e0a1804514ee 0x8ec1c186af0cd6) (w 0xb144ef8a3f06a6 0x7fc1788f9d10de 0x21544b580ef119a 0x2adc66b81de858b))) (q (q (w 0x105c2a341df9f3a 0x1bac3818255099a 0x1be4378889b0ca6 0x172428a84391db6) (w 0xc4416582111d2a 0x21c0ef89df19a6 0x40c46084e903ca 0x23c416287df073e)) (q (w 0x267428f82a50a4a 0x3bc46681ff0392 0x77e287885512d6 0x2612162c58110a9) (w 0xd2c5e880970476 0xa941168087043e 0x36da04bc2c510aa 0x54c47f81911922))))))) (q (q (q (q (q (q (w 0x2cdc18b8633010e 0x77c0e488d103ca 0x25c3ef80c5119a 0x3e744378855058a) (w 0x1344f6409785e2 0x72403f876d04da 0x29dc46680870016 0x2a4c59b80c51136)) (q (w 0x1f7a0efcf9d10de 0x1abc33581df063e 0xd4c11d80ef0706 0x21bc10e8a3f159a) (w 0x277c00d8b591f3a 0xbc404b8313063a 0x25e1528335120e 0x8d43ef80c512d5))) (q (q (w 0x33ac46841df812e 0x5dc59b80c50f2a 0x77c08187bb02de 0x21bc04b82350fbe) (w 0x16ec2fa40979f3a 0x98c129416f85fa 0x8b602d8f6a83bf 0x17a42bd83a507e5)) (q (w 0x18cc34d8a390c5e 0x2cdc12d85290aa6 0x4c0f28c15043e 0x8d64d58069001e) (w 0x1d4c1268de10719 0x205c3ca424d907e 0x183444d876d11fe 0x93617881b5049a)))) (q (q (q (w 0x2eec35786cf0831 0x17a41c383e70ae2 0xb1610d825b04c6 0x71c58c824d13f5) (w 0xbc40da81e5058a 0xb1625b851c849b 0x86c12d85e907de 0xd1c58c84fb038e)) (q (w 0xa84126815702c2 0x1a843198d6305de 0x7947ce8b67062a 0x16c0078013008a) (w 0x203411a806900ca 0x71a10dc00f03ca 0x3d04789829f05c6 0x1cc4fd424d83ca))) (q (q (w 0xbbc1a7852901de 0x2a3411d83470b42 0x2cdc0328cd5038e 0x3c11a824d155e) (w 0x87c12d805b1f3a 0x1ce6b181e50436 0x97c1768203038d 0xbb40f28cdd19f6)) (q (w 0x86e0f2807312ce 0x7940398967158d 0x2eec6708e34846b 0x79466e81c71b8e) (w 0x2644173424d8c66 0x18bc0f2824d0542 0x1b747af89fe849b 0x258c4008fc31d52))))) (q (q (q (q (w 0x122423b86e90d72 0x10e426d80ef0a3a 0xb2c4d585c909f6 0xa840ce82e705e2) (w 0x6761318f9d155e 0x170c4d584fb09ad 0x79412f820305ce 0xb8c0ce81c685c7)) (q (w 0x1084126851f0b0e 0x29466e825f04c2 0x259c0da80bf018a 0x8d4350863300e6) (w 0x86c06581e5002e 0x145c1f289ea833b 0x9342c389ab027e 0x15d4004826112ce))) (q (q (w 0x18bc039825f0c66 0x6740f280170d42 0x3b6c11a821b018a 0x11dc6a985148013) (w 0x1abc35b89c3134a 0x4fe044856c80e7 0x1d2c3fb419d805e 0x19474d421b8a1e)) (q (w 0x149451642359a3e 0xb8e29a87d8849b 0xb9e41d816b0f85 0xc7e3ef816b10dd) (w 0xd6e1d9849308d9 0xe363c78b39093d 0xe7e18180ab0759 0xa1d2c5ed1889)))) (q (q (q (w 0x194402884290162 0xe27287fb11ca 0x214c749852d0ef1 0x1046347808687e7) (w 0x1be220bc2630372 0x27dc04344cd8b2a 0x139624c84e089af 0x145e060801f12f1)) (q (w 0x1e42296c1650df5 0x1ea229ac15700ae 0x29c4d5860b030a 0x29e29681710a6a) (w 0x55c296c0c714c1 0x143c6148de48a6b 0x2b1a053c0a70a6a 0xcbc2344535866a))) (q (q (w 0x1e24785432f9f3a 0x1722053c50f014e 0x1dfa165c2cb057e 0x964043421b8436) (w 0x11a6187878484b3 0x222c7988a6d0ebd 0x14b605381570a5a 0x5b63b3816d0f69)) (q (w 0x347a296c6370a59 0x43c46145818506 0xb2c22084450b77 0x379c1b883970592) (w 0xa0c6ca8631065e 0x21142c085351bf6 0xf846fd82831b2a 0x29c0ab86371bca)))))) (q (q (q (q (q (w 0x3afc77542c98a5a 0x379c15f88d11d2e 0xdc41cb80a7065e 0x55c318832f1bce) (w 0x29c6fd42bf814e 0x29c2f58e968b03 0x17ae5778ec48bd3 0x181c2f545ed8a6a)) (q (w 0x82c0ff88d10bd7 0x29c15f85810bd2 0x246416c420b8c6e 0x231c6388969057f) (w 0x113c108822307ba 0x18c4467830300ee 0x1f3c05582631f3a 0x11a404386371bce))) (q (q (w 0x3bf22c0c289051a 0x3e742ba81ed0bda 0xf7477e41ed908a 0x18c4422853503da) (w 0x18dc2c0828d0522 0x29c29682c90416 0xf82053cf9d022e 0x29e29680a70c6e)) (q (w 0x39b40f6c9d11a79 0x18dc6f2420b80ee 0x36a053c52d014e 0x47c075812f0256) (w 0xa419280c101c6 0x55c053828d0632 0x4e406e8f3c81b7 0x2b1c49c412b8072)))) (q (q (q (w 0x39c2097cf9d1b1a 0xa4606d837106e6 0xe5c19080db025d 0x4be05381570522) (w 0xea459e86e70255 0x29c09782c9803e 0x4be0ab8291072e 0x28ac241845f0b75)) (q (w 0x23540708c848523 0x132c6c640e18522 0x112c7c18659021e 0x27c06e80d90906) (w 0xc84493832701c2 0x18dc0608f9d072e 0x4bc06d8157014e 0x184c318865881b3))) (q (q (w 0xdcc40288491b1a 0x36c7ce80d906e2 0x3e7420389ce81b3 0x2cf4020812a81c3) (w 0x3b4c070801f1852 0xc840e382c906d6 0x29c06c8ed306d6 0x71a020c0db02ae)) (q (w 0x30459240d98512 0x364190809d01c3 0x29c02080db02ae 0x32f40af8de68083) (w 0x180c24140d99d92 0xf446a40db9e76 0x55c060801f01b6 0xc6406c8289014e))))) (q (q (q (q (w 0xf631b80a70082 0x5ea095cb771191 0x18dc74b412f82be 0x4be6528041025e) (w 0x30425380a301c5 0x55c05383250052 0x104097836901b2 0xa603b803d0c6e)) (q (w 0x11142e482d101c1 0xc8403b8d3d0546 0x29c014812f02ae 0x30411f8ec4807b) (w 0x57c03b82a30e2e 0xe5c141817b007a 0x704190812f06ce 0x29c0ab80410052))) (q (q (w 0x18d414a40298c6e 0xdc41cb81c1037a 0x18dc0148c270642 0x30ea01ec157014e) (w 0xa401e86351442 0x940e3403d8c6e 0x1212012c0c10a66 0x23540728041801a)) (q (w 0x4e40608025007e 0xa461380a702ae 0x26aa051c03d0c6e 0xa461380a306d6) (w 0xdcc01240a38c6e 0xa461380a702ae 0xeba06cc03d0c6e 0x394013800d144e)))) (q (q (q (w 0x304012803f11aa 0x55c05180d90272 0x18dc0148c27014e 0x30466d4025807a) (w 0x235424240278962 0x30ec06083c51c9a 0x18dc01480a7004a 0x5a43ef40258c6a)) (q (w 0x29a01fc8d10eda 0x10407540a38182 0x10605180a702ae 0xa431a83c51875) (w 0x36cc2ee40d98c6e 0x2b741a581070b86 0xdcc7ce8635069e 0xf461381c71546))) (q (q (w 0x121c25586370052 0x55c1cb80a301b2 0x309c01e81c706e6 0x12aa01ec6370052) (w 0x140a097c6370052 0x39b469e81c18dce 0x7043b2429180ee 0x182414881691cfa)) (q (w 0x10446a84b100ee 0x18dc0148c27014e 0x1042f58dfa8083 0x4bc769820703fa) (w 0x18dc01480a7184e 0x364242403d807a 0x29c012803d01ba 0x18dc014803f0146)))))))) (q (q (q (q (q (q (q (w 0xa646a8508804b 0x14242228b1f11a9 0x18d45308c3a807b 0x55c05e8f310c6e) (w 0x2342012c0a7004a 0xfe437876d02fe 0x5d402389a31011 0x16406380250806)) (q (w 0x2c4c24340418026 0x8fc1174047890a 0x55c02081528147 0x29d40b64041818e) (w 0x40c187863315da 0x3cc40a9814f143a 0x104063802502ae 0x31c03b80a2814f))) (q (q (w 0x29e05389aa81b3 0x2874053863b0a11 0x10406c80770e82 0x72a020c025018e) (w 0x23744e8816103ba 0x2a845b389cd095a 0x9411c8d330baa 0x2352053c4450082)) (q (w 0x29c1ca8c890bde 0x104012815712be 0xe52053cb67139a 0x29c4fe86e70962) (w 0x1040128239139a 0xec3f68912814f 0x29e03b80a681b3 0x4dc101823b038d)))) (q (q (q (w 0xefc51a40dd810a 0xec01c83af038e 0x4be79e807c8073 0x29720b6c157003e) (w 0x5b4644851d0752 0x5b6020802502ae 0x147452e8023025d 0x55c0b6839502c2)) (q (w 0xf6a097c041004a 0x8c1f28b970b6a 0x14742808a5d077e 0x940ab839502c2) (w 0x9a0b6c0a70082 0x9e28e8a5d025a 0x3ac072809f0071 0x9c644801f0a2e))) (q (q (w 0x55c097816d0182 0x36a013c041004a 0x3d3c1a380c1003e 0x1040128157004e) (w 0xe678488c6804f 0x2b2404fc5591c9d 0x94c0b586931a62 0xe40e88ec50d3e)) (q (w 0x16c0438263008a 0xdfc02080251912 0x38408e813881b7 0xa3c0e3809d1c72) (w 0x21425980c10ec2 0x235401d8157003e 0x9c2568c89129a 0x372070c0250082))))) (q (q (q (q (w 0x45c59b82ed021e 0x3045b5855301b6 0x4c00884b30e4e 0x3847c380a706fe) (w 0x21402e8d4d0a6e 0x55c00f807d00b6 0x32244a688d50076 0x940208027095a)) (q (w 0x376173884481b7 0x3e1c0ee80a11225 0x1f4042805b010e 0x58401d89fd0946) (w 0xe5401388dd0c66 0x9406d8f4f02ae 0xfe417040858082 0x71c06c810f12ce))) (q (q (w 0x1c57f823d0526 0x30a404280210016 0x23744fe803b0c66 0xe547a781610946) (w 0x55c053802701b6 0x2a8a010c041004a 0x9612f82610406 0x1f7a013c31f11a1)) (q (w 0xb8c46540419ef6 0x29e220847e810b 0x21b2031c063010d 0x18b465340d99aa2) (w 0x3863168c7681b7 0x21a2072c287010d 0x60c798410f94ea 0x2ddc1a2808a823b)))) (q (q (q (w 0x373c4768d2b072e 0x2d4c746801b1f12 0x5c472e412d82ae 0x4b4476878d072e) (w 0x4b60ab8b531d1a 0x373c19282351665 0x2d4c46283911f12 0x32dc7a9412d825a)) (q (w 0x55c287812d1e92 0x3d4c66b8f46825b 0x4be28788671e92 0x1d8c00f8a0f1f69) (w 0xdac0838765069e 0x143c3eb812b02d2 0x4bc5a985dd025a 0x17745a981571bde))) (q (q (w 0x1f5c0c287b28257 0x4ac3c6816502e2 0x111a095c12f16a6 0x4b6010815708ba) (w 0x2be2097c4211125 0x322a09cc8930c6a 0xfa20b6c63519ae 0x2aca0e0c4810d96)) (q (w 0x29e40e5c4450182 0x18d447989cf0bba 0x23e42358f8083bb 0x229c05b88b90256) (w 0x1f5c7ce883103ba 0x77445381d502da 0x9f469541398272 0x4dc11b8dcf0446)))))) (q (q (q (q (q (w 0xdac08382a3069e 0x1ecc5a981971d7e 0x137c4e7813909e6 0xecc097419791f2) (w 0x104c67f412f8762 0x3bc022812f076a 0xe8427c86c90872 0xbc00286db087a)) (q (w 0x273c23c8bab0fe6 0x1be44b18b1d012a 0x270c23b8139098a 0x65c09585150de2) (w 0x1f5c7ce8831016e 0x7540ee88a702da 0x23e2002c1dd114e 0x1aa416b412f8c16))) (q (q (w 0x5b619a8b528273 0xbc32f8651027d 0xe7c16b84bf0d4e 0x5b44268ebf0532) (w 0x4ac3f987d70156 0x12847ce88310606 0x143c6863111ee 0x4be09788b90f66)) (q (w 0x1ecc097818516a5 0x149c0848a2c825f 0x17740518983088a 0x2ac45387d7139e) (w 0x3e7441880a5015e 0x165a09fc0050f1a 0x2641eb83ff0746 0x326c52d85f70136)))) (q (q (q (w 0x1cb406880d30a2a 0x1a9c4d8865f134a 0x6c4e7829905ae 0x4fc04cc4a10606) (w 0x1e3431888f7025e 0x4ac7ce8831000a 0x2fb4458400591ae 0x26e3d4885d1182)) (q (w 0x21a068c27b010d 0x86404340d39f12 0x4fe6718086825f 0x17020b6ca41010d) (w 0x74458d82db0532 0x7566d28086832f 0x7320eec49d010d 0xc3471484590c42))) (q (q (w 0x4e609c86e883fb 0x21a101c381010d 0x51c04342078a0a 0x7561c081d4828f) (w 0x19344de816f08ed 0x2e24043416f9252 0x8be2218b488433 0x138211acf5d010d)) (q (w 0x1a12048c0910db2 0x24547ae423d84ee 0x9ec65c425f8702 0x20e407f885484ef) (w 0x3fe41c83811182 0x9ee0d681ab04a9 0x317a143c0251889 0x9e434242918de6))))) (q (q (q (q (w 0xa5605b83888527 0x1c02098c1311755 0x21ba164c523095e 0xb4673e860b02ce) (w 0xa1e0f383a5050d 0x2342170c5251f75 0x18cc78342e38c66 0x2e5c77d42e78276)) (q (w 0x92c374431f8912 0xa1c043432188f6 0xc9624f877a850f 0x192c193c49b0b79) (w 0xb1a182c425060a 0x10a462f861f09de 0x952163c6f90e6e 0x1a0c27a81d70066))) (q (q (w 0x50c1348be30166 0x258c2d18bdd1b4a 0x398c16386b90ca6 0x4ec16982e1010e) (w 0x214c3f288470a7a 0xa42163c8550b4a 0x1cbc14a8e29044e 0x3bec42a82c7103a)) (q (w 0x2b1c4d5865b036a 0x2114721884510a6 0x2e0422d8c5e8523 0x109449486f109a2) (w 0x50c337866b0852 0x2f8c33b870f036e 0x14f41788307082e 0x994134849100aa)))) (q (q (q (w 0x24a42b082b8858f 0xebc35985db0796 0x26cc38687250c86 0xcec0db88a30706) (w 0x1fec292853d01de 0x7e41c141b78c1a 0x24a435785f50bee 0x50c337866b0852)) (q (w 0x9a413282c7036e 0x2dcc30683410ff6 0xb8404380550922 0x1694148853d185e) (w 0x196c0da85250d76 0x2c720dbcac71356 0x1acc33787110676 0xe2415cc2fd044e))) (q (q (w 0x6d40db8295185e 0xa4456389ab0cb6 0x30345dd8e970c72 0x5be05b816e836f) (w 0x18cc0dbc1b71e45 0x1c8429d88de8523 0x882163c52509ee 0x1a846b384eb0376)) (q (w 0x14945ca83ef03d6 0x2b1c4d58291019e 0x886221824c819f 0x1c44126c2270d65) (w 0x92c244854e8523 0xa441ac819f0a3a 0x214c427881d0e5e 0xbf4148419f907e))))))) (q (q (q (q (q (q (w 0xa4661783590712 0x30bc14882b90461 0x237c21c82c7033e 0x6d414a82210c66) (w 0x2b1c06785251272 0x26ac38381b71356 0x183401340cf9e46 0xebc1e08a12833f)) (q (w 0x4ec0cf80dc836f 0x13ec16240dd819e 0x246c24e8f2e833f 0x13ec31981570a3a) (w 0x33c0ae80dd02f6 0x3c8c56385251356 0x214c62f8844819f 0xa46715808681bb))) (q (q (w 0x10a427184990b79 0x137c06e4295884a 0x19ac21c86f11f32 0xae609d81450cea) (w 0x1d92162c9830369 0x319c3fa42c78bae 0x33c5a942e18356 0xd1e3788c5e8683)) (q (w 0x277a1b8c0cb1305 0xbc42ab81c9041e 0x15042a387611c72 0x1c0c05f81950706) (w 0x1bc413187950d72 0x2b4c22c80230df2 0x8e26f86e718be 0x1b4c4a98df303a5)))) (q (q (q (w 0x29ec36e86e50aba 0x136426d843907ce 0x1c0434385230046 0x144425485711d8e) (w 0xdc45aa81b5085e 0x3e407d861701de 0x1fec47882d30676 0x3b6c5dd80f50f76)) (q (w 0x18e2011c90505c6 0x3d67cd80870012 0x8c47f8b531776 0x26ac56383411db6) (w 0x2dc162402390aa 0xe2417e8a7f014a 0xcfc19d8023120a 0x2b1c07789ab10aa))) (q (q (w 0x3e656486b28047 0x341c17682a10049 0xeba07dc0cb03ca 0x794012419592c2) (w 0xa8417741d39a2e 0x2e1a0e9c1e503a6 0xcdc1d642a18542 0x111476f42c5922e)) (q (w 0x257c1f38ada85df 0x2aac24386e70762 0x4ec1b880cb0216 0x3b6c5dd810b888a) (w 0x317c7078a7a8677 0xf9c171833f96aa 0xcec0da83b315b6 0x19bc33589bd0de2))))) (q (q (q (q (w 0x3b6c5dd88f10286 0x21c0f28f6a85c7 0xb8c02285e11e32 0xb8e76d8bbb0276) (w 0x2eec17180f511fd 0x3b6c42a890516a6 0x26ac0118ac70682 0xb8e05b851881eb)) (q (w 0xa6417e892b0369 0x398400d8e6b1272 0x1ae41aa433b8a4e 0x13fc28a8ce50df2) (w 0x23441f7895f09be 0x142424484ad11aa 0x2dc05581b50f2a 0x20e417e82c5014a))) (q (q (w 0x3d419d8855120a 0x2b1c1a080231356 0x3d602d80868047 0xbbc73180fb010d) (w 0x1140e940fb808a 0x1b4c6f98419010e 0x14645a886e507ce 0x2c644318e70858b)) (q (w 0xbbe05f81e50542 0x1bc420c83e7067d 0x19c433589bd0da6 0x6e41c2433b8cde) (w 0x374214862509de 0x211c35786f117ba 0x6e674b88530fca 0x270c20c8a1b14f5)))) (q (q (q (w 0xbbc04381b90d9e 0x3aa405f82c5027a 0x3bec21681fd109e 0x20fc42588531d2e) (w 0x3bc1b881b50ae2 0x1bda0dccedb1cca 0x11e44288427029a 0x211c33789bd0e0a)) (q (w 0xb160048e64829b 0x19bc1f389bd1431 0xb140438da50c0a 0x6d42b8883f1096) (w 0xb1676d80ef06e2 0x10641fe80350381 0x168c1378d4e806b 0x2404380350dae))) (q (q (w 0x6e4162808d027a 0x3bc1b881b50ae2 0x39943f28847098a 0x4f676d883f0c12) (w 0x20fc09d80fb0215 0x8c4d5813d1db6 0x50a07dc341158e 0x74c043410b8676)) (q (w 0x29408580451e32 0x4ec74b8efb1382 0x15c441f884b10a6 0x38d2085cedb036a) (w 0x18240a08633029a 0x53676d8571107e 0x38d462c86231a5d 0x1abc00480870c66)))))) (q (q (q (q (q (w 0x212c338866b0e3e 0x34e477941b99cca 0x3c6476380870542 0x6e40a183fb008a) (w 0x42c0a680a51bc2 0x20fc09e80fb036a 0xd044298e651db6 0x4ec4d58ac70046)) (q (w 0x116207dc0230c1a 0x30475483f30c42 0x137c40e8853108a 0x1c0c31988508217) (w 0x240c38883b10d5e 0x42c27d81bf06b2 0x24e44c185d50a3e 0x2b1c4d580230682))) (q (q (w 0x3bc07d881d10a6 0x332431083b88217 0x211477d813d9c52 0xc820a6c1b510a6) (w 0x136c21c83f10ae2 0x6e605b84fb09b2 0x15c4743854d0dbd 0x11c402286e914d2)) (q (w 0xd643cf847d01e2 0x2dc0a68e650372 0x8c077810b036a 0x1f9456389ab098a) (w 0x1cbc40e834110a6 0x12244e6410b81f6 0x19bc31089290bea 0x214c0118141122e)))) (q (q (q (w 0x3ec563810b0e5e 0x13fc3cf41b99356 0x21141f78b4112be 0x1de424484ad11aa) (w 0x6e405280ab0a12 0x2b1c1a089390a4e 0x1cbc40e89ab0046 0x18cc72f41b981f6)) (q (w 0x245c33786211252 0x6d40a680b7163a 0x2074397810b0372 0x18341a080fb0046) (w 0xedc1d740238046 0x3bc5a840fb91aa 0x9ac5d5410b8282 0x8e0118f22829b))) (q (q (w 0x29620dcc31514d1 0x70623c81bf8912 0xd04011816b1d89 0x16c28f881083a7) (w 0xec21c807d0dba 0x122425b8a9d07de 0x156400f8b5314b2 0x3b1c7548e351956)) (q (w 0x18cc01081b502ae 0x74c7e18ac70472 0x59c0b1813b1356 0x3b1a01dc3410046) (w 0x74c01d8ea91596 0x8c0b1816702ae 0x9ec2ca40239e46 0x9cc1c3403b8ca6))))) (q (q (q (q (w 0x7ac6d6405b85f2 0x20a431a8bf080fb 0x2b5a0e9c6371f3a 0x18d472a426b8c6e) (w 0x9ae135861304e7 0x29405b80a30369 0x149424e42c584d6 0xc8631a8dfb05df)) (q (w 0xbbe31a82ef16a5 0xb6a19dc0051df9 0x70a19fc255067a 0x88419f81c9174e) (w 0x3e7430b833b0a4a 0x9cc42241c3810e 0x19c432686950386 0x21c6d280550cde))) (q (q (w 0x26ac135863705de 0x74c3188bbb058a 0x39ac177855e83a7 0x2b1c0e98f9d17b6) (w 0x185c002426b8c62 0x185c2af833a84e7 0xb162878ac703a6 0xa9a19dcac705dd)) (q (w 0x42c1f8801b118a 0x12d2153c0b71f3a 0x11441e683ff1cca 0x320c23c80dd0e0e) (w 0x19bc33589bd0de2 0x2dc2628111054e 0x376423850f036a 0x2dc31580450571)))) (q (q (q (w 0xfc45a942a78a1e 0xc7c06e82a70216 0x74c287833b058a 0x37613581b5016e) (w 0x74c190855f1df9 0x37631b80dd158e 0x2c02085c2731df9 0x74c06e84450f9a)) (q (w 0x37631889ab158e 0x23220e9c4c11235 0x157c5a9412b8256 0x26ac563863105de) (w 0x194c35481c284d7 0x22ac21c8c830dd2 0x2dc09d8f190a72 0x840da8f9d022e))) (q (q (w 0x2f7c0438ac701ba 0x149413582210c1a 0x26ac7ce8ac70216 0x1494318849c8387) (w 0x70e56381c30216 0x149411086bb075d 0x70e31a81c284d7 0x2d4c2af883f1eae)) (q (w 0x26ac0e1884f158e 0xa0c3a342738c6a 0x21140b4875304e6 0x37631b80dd0386) (w 0x108a002c0051191 0x327447f41c39816 0x42e306810b1356 0x37608580dd1d89))))))))) (q (q (q (q (q (q (q (q (w 0x3752085c1b10591 0x18d406e41b1885a 0xb64157858281bb 0xbe01781d105b6) (w 0x3744228c0d1ca9 0x111455940dd96a6 0x3ee3e680fa84e7 0x1aa40a0802f0289)) (q (w 0xc2401442a792c6 0x18dc31a80dc8053 0x22fc6dc88ba81bb 0x19c03c42af916e) (w 0x16b44d58b5314c2 0x374650806781ba 0x1aa423240798c6a 0x19c6bf42b98dd2))) (q (q (w 0x31940a940679d8a 0x19c162c5251642 0x127a033c079158e 0x19a03cc4651372) (w 0x2e5a033cb530c6a 0x3742d642c98912 0x3740c7839281bb 0x262033ce9700ce)) (q (w 0x2d343bf40dd815e 0xb24230418f96da 0x19e31a80668593 0xbbe23285590f1d) (w 0x21a141c283010d 0x87c04341d983b2 0x7960f28086843f 0x21a034c069010d)))) (q (q (q (w 0x76c04341e983d2 0xc7e4c4808683b7 0x21a032c065010d 0xa04043425b84b6) (w 0xa1614280868503 0x21a111c2490445 0x79c043426184c2 0x9f613e808683cf)) (q (w 0x21a02fc05f010d 0x1ac043425784ae 0x9fe13f808680d7 0x21a13cc279010d) (w 0x27cc04343219502 0xcfe5fb80868677 0x2e521a0cbcd010d 0x303c04343558492))) (q (q (w 0xdce476808686e3 0x21a1bfcc1d010d 0x34940434381996e 0xe4e60f80868713) (w 0x21a1cfcc15010d 0x27a404343a192ce 0xe966ba80868747 0x21a1dacda1010d)) (q (w 0x35e404343b79a52 0xf066bb8086877f 0x21a1e5cb33010d 0x371404343d788ce) (w 0xf965ae808687b7 0x21a1f4cb57010d 0x92429043f39dc2 0xfee789808687f3))))) (q (q (q (q (w 0x1cc21fec507010d 0x301404343ff8492 0x105e5e880868807 0x21a124c2490e2d) (w 0x365404344278b16 0x111e63680868883 0x21a225c985010d 0xa7c04344519b6a)) (q (w 0x22e0458086853f 0x21a094c129010d 0x2a3c0434245848a 0x117e529808688bb) (w 0x21a233cd1f010d 0x293c043446b9652 0x11fe7b5808688e3 0x21a240c5a1010d))) (q (q (w 0x3dd4043425d84ba 0x7be0f780868907 0x21a24ccfbb010d 0x2284043449b8d9a) (w 0x128e6808086893b 0x21a255c71d010d 0x1d404344b18f62 0x12d63d0808680eb)) (q (w 0x21a25bcd97010d 0x9dc04344c1973a 0x132e269808684ef 0x21a269c5fb010d) (w 0x1b404344df930e 0x826104808680db 0x21a012c025010d 0x3fc04344e19b7a)))) (q (q (q (w 0x8b6116808681ff 0x21a275ccb5010d 0x8f404340098012 0x97e12f8086847b) (w 0x21a279cc4b010d 0x70c043435d86ba 0x21e14980868387 0x94a149c0210369)) (q (w 0x377a037c07100de 0x3502038c1570702 0x18dc03344f582ae 0x8e01185ac80cf) (w 0x26e41c644f980ce 0x2c8a177c8eb05de 0x19c31c438d8762 0x140e25380fa8a03))) (q (q (w 0x4f2282c0671e45 0x3392283c1b51082 0x5240828f031682 0x2b1c27984450946) (w 0x141a0a4c8551356 0xe3452f44a385fa 0x7444d8870305b2 0xa541b08356871b)) (q (w 0x1bc4388838717ba 0x147c0a4838d0d5e 0x21542518939088a 0xbf427c82d30fca) (w 0x2eec5b98ac70a0a 0x5264d58fc3181a 0x641168cdf1d8d 0x2b1c0638445090e)))))) (q (q (q (q (q (w 0x33b42d9422d9356 0x20c03f85570306 0x11fc0e4800b128e 0x358476380e500be) (w 0x8b40da8539085e 0x8b63068fc31776 0xcc41ac811d1d8d 0x147c1c686af0e22)) (q (w 0xb4c0338939088a 0xd5e4d58ac705fa 0x116c048c9c30121 0x1c441dc89b30d5e) (w 0x69470a43b985fa 0xd6419b83390306 0x3b1c21284290772 0x6d429c842f1ac2))) (q (q (w 0x183411681d106ae 0x3f0c4d584c50292 0x30345638b731776 0xbf428084f900ce) (w 0x10f20a4ce970a0a 0x148c05a84530d82 0x2c6c23c84750bea 0x26c44a98b3b0e5a)) (q (w 0x52a05ac6a50d4e 0x26ac6728ec7020a 0x5dc0bf817d0e86 0x5240ab84f90a0a) (w 0xe020a4ccab1d2e 0x3c54192414b831a 0x127c24b8a3682ef 0x213c0858db882ff)))) (q (q (q (w 0xb6419e8031011e 0x7444b48ae104a6 0x1abc38189b1126a 0x26aa0d2c2fd070e) (w 0xecc0bf422d86ba 0x5fc4e881b482ff 0x1564754822d1776 0x26ac5638e350296)) (q (w 0x52e319850505fa 0x2b1c71a826f0349 0x3f0c0a586330a0a 0x52e27c81490afa) (w 0x3aa41ae817f1775 0x38d41c082fd0ab2 0x55c7e189ab0a0a 0x18cc27c814b0526))) (q (q (w 0x194c03741a58292 0x1842a18ec70e16 0x26ac1fc83f10a3e 0x294022898a80c3) (w 0x10c47d58dd71d8e 0x15640308bbb0ae2 0x38d40e882fd04de 0x13e40a48fc30a0a)) (q (w 0x18cc0d2814b0526 0x1865ef8cab0292 0xb2037c01f1a95 0x5cc3b6402d8916) (w 0x3dbc3d441498f76 0x5ce6098a968297 0x14940ee85250931 0x8b66bf8e96834b))))) (q (q (q (q (w 0x149411683f91355 0x8b60308ac7034a 0x149413585691659 0x184563822d1356) (w 0x2a545d3422d85a6 0x13541f78c65075e 0xe7411088df06aa 0x33c3df81a5045a)) (q (w 0xb4c030852500ce 0xb742fa4061958e 0x1bcc354892905aa 0x155c57740cf8df2) (w 0x83459642218392 0x7fc0e3420d8a4a 0x3ac4bc8a2903ff 0x1865ef8060845b))) (q (q (w 0x3c1a135c59107a5 0x1845a942dd9cae 0xc962598b9680c3 0x1f7c210804513b1) (w 0xc9413a83c30f2a 0xcde0f48b0c84eb 0x3a2030c061056d 0x2f7c31c43398972)) (q (w 0x194143433d80ce 0xd5e2228b9a850f 0x8a1aecc5518e9 0x184011c06717be) (w 0x61e0c3805680c3 0xcf403086190045 0x183462a8e7a867b 0xcf619e8e3506ba)))) (q (q (q (w 0x3c1a0a5c60b0295 0x1094193435d98fa 0x8c0ab8056864f 0x55c55c8a1c80af) (w 0xf0e06489828773 0x3aa40fe8a891aa9 0x14145dd8cab1d2e 0xf0c23081b518aa)) (q (w 0x1840828d73158e 0x1a6c52b43c38046 0xccc0d48a0b156e 0xb2c00681531706) (w 0x111439d848716fe 0x18403380c90a12 0x361e18ac70046 0x13c4276855b0121))) (q (q (w 0x381c22c8b450d5e 0x3b1c66b8ea9061a 0x3a5c7e18491085e 0x15c45b98cab19ca) (w 0x6d41ac85051776 0x8c5638067001a 0x26ac1e184c518aa 0xeba006c33d0c66)) (q (w 0x149435d88a31752 0x18419e810516a6 0x2460118ac7001a 0x41601180c5050d) (w 0x5544d984d51535 0xd540628c6505e2 0x32ac29284911616 0x4142828e9716a6))))))) (q (q (q (q (q (q (w 0xd5c0da809106b2 0x1840068ac700ce 0xcf431989ab0046 0x25fa02bc057001b) (w 0x19c02b817519ae 0xcf4319800d0046 0x3619e862d1356 0x14a42404023866a)) (q (w 0x76c12d4057801a 0x19e6c6827d00c3 0x120410f80d3089e 0x299463b4091801a) (w 0x217c18a82610032 0x3410f80570122 0xfc403481c28033 0x22a2082c00d043e))) (q (q (w 0x44c3ec880704be 0x6a6006837b1066 0x6600c837b0c71 0x29ba0e1c105190d) (w 0x76e006814701ea 0xf5c1c28a150369 0xe4c083826314e2 0x1f2444581db01de)) (q (w 0x70c10f8823112a 0x15c08280190c62 0x3d461d41c3801a 0x34082814703b7) (w 0x1f6450a8d10850f 0x6d4762842d1066 0xe4c083826307ae 0x87c0e1828701de)))) (q (q (q (w 0x3402b80190c62 0x41c07a81468387 0x18c40e182391912 0x15e006801900ae) (w 0x2b34225823b06f9 0x15c240852912de 0x66006821f0032 0x3202bcbfd0019)) (q (w 0xd9c00641c38546 0xa8e1b6800c850f 0x3210ec21d0019 0x41c006421f843e) (w 0x426084800c820f 0x32165c3490019 0x40c0064333868a 0xcd61b5800c8207))) (q (q (w 0x3219ec34b0019 0xd340064345869e 0xd2e1a8800c8693 0xa7210bc023042d) (w 0xa94006429d8046 0x4be097800c854b 0x321a6c3690019 0xdbc00643438686)) (q (w 0xd4632a800c869f 0x321aac8cd0019 0x28040064357920e 0xd061a0800c86b3) (w 0x321b3cc630019 0x3424006436992ba 0xdb6567800c86d7 0x321b7c39f0019))))) (q (q (q (q (w 0x4fc006439f8742 0xe86669800c827f 0x321e1c99d0019 0x25bc00643f99266) (w 0x114e0118e16887b 0x3222dc9f90019 0x28fc00643d787ae 0x1266548800c88ff)) (q (w 0xd921edc3db0019 0x8c2b643658046 0x40601181008947 0x321f4c3e90019) (w 0x3a440064247848e 0x13b64d4800c8973 0x321fec3fd0019 0xffc0064185830a))) (q (q (w 0x13c66ce800c87ff 0x32279cacd0019 0x100c00644f995ba 0x105e20b800c8807) (w 0x32280ca8d0019 0x19a400645059bde 0x926124800c8a0f 0x32213c4270019)) (q (w 0x2c1400644418882 0x14466dd800c8a1f 0x1002069c0d30019 0xc5c00644018046) (w 0x111e223800c862f 0x32225c44b0019 0xa7c00642df85be 0x145e4b5800c853f)))) (q (q (q (w 0x32290c0230c89 0x3ecc006452d9222 0x14de57b800c8a6b 0x3229cc8430019) (w 0x2cfc006453b966e 0x916122800c8a83 0x3211ac2350019 0x11ac006454796b2)) (q (w 0xf461e8800c88d7 0x32227c44f0019 0x1204006454d9472 0x97612e800c8903) (w 0x322a7cebf0019 0x331400644838906 0x7be0f7800c8abb 0x3224dc49b0019))) (q (q (w 0x12ac006455f8c52 0x12c6258800c8957 0x3203ac0750019 0x2fe400644b5896a) (w 0x15b6659800c8ac3 0x32202c4050019 0x285c006427784ee 0x15d63fe800c8ae3)) (q (w 0x322c0c73f0019 0x22cc006458396f2 0x137e26f800c8b17 0x3210cc2190019) (w 0x46c006437d86fa 0x16462e9800c8237 0x322cbc9e30019 0x80c0064147828e)))))) (q (q (q (q (q (w 0x101e203800c8407 0x3204bc0970019 0x8c0ce41138226 0x7560ea800c833b) (w 0xba006c25f0019 0x8c7c6402f8046 0x8e01182a684bf 0x4fc153ca83038d)) (q (w 0x273a2d0c561027f 0x9f409445ad8032 0x9f609783d1038e 0x16d630482fd10dd) (w 0x6c165827d0c71 0xeba13ec5ad0032 0x37ec20f83eb0776 0x71c034812904fe))) (q (q (w 0x149c13e8369045e 0x8be09785ad0032 0x9f63b482cb16dd 0x30ec1ddc27f08cd) (w 0x4bc46281c707d7 0x1ee425b8019045e 0x41c0bd40198032 0x107e3048e68845f)) (q (w 0xb7a0edc1db04c1 0x4a20ecc31d03b2 0x106c44c41298502 0x274c24887dd11de) (w 0xeba140c1b51686 0xc7603488130e7a 0x273a20dc21f0035 0x2eac7364467843e)))) (q (q (q (w 0x16b6374896303e2 0x231c44580930ebd 0x16b414088290f9e 0x9f40228439036a) (w 0xeec09483cb19fe 0x119c0e183fd08be 0x149c20d82cb0686 0xe4a049c019043e)) (q (w 0x6429484270b5e 0x2c743e241298126 0x1ae44b18385103e 0x247c006885e84fb) (w 0x1be435e88290f9e 0x3941eb81b504fa 0x41c2258263050a 0xcf41a5835301de))) (q (q (w 0x70c22f83928503 0x6408281290502 0x4a64e781058126 0x70c22f8061038d) (w 0x24c08281290036 0xed2030c01904ee 0x416644809381ea 0x322407280f50935)) (q (w 0x18600c80610c6a 0x186030862d0031 0xe842af81e505c9 0x3441fc833d06f2) (w 0x87c1fd85010726 0x18400c8edd1f3a 0x1a431e849c8033 0x39600c86fe80c3))))) (q (q (q (q (w 0x4fa094c1a910d1 0x6a09fc56100d2 0x18c74141a98596 0x177412e8e4f03cb) (w 0x6a13bc0190c72 0x8f403342818666 0x18e41b7821f089e 0x177407282770032)) (q (w 0x38a033cec50032 0x39610f855f0742 0x10cc1c283610fdd 0x18ac55d848f0916) (w 0xbe417986af03ca 0x217458e800d0cd6 0x87c41388c11c46 0x46211ec1b501de))) (q (q (w 0x18ac086800b0912 0x3417881e5073e 0x3fc4378f0b016e 0x8f430584c71072) (w 0x393c69e83c9036a 0x6410f813f0abe 0x642ee80670c62 0x3cf4235848481ff)) (q (w 0x7966b581128233 0x7960f2860b19e5 0x393c7b0860b1ad5 0x51a07fc0ff0032) (w 0x5040a280ef008a 0xcfc03782a68283 0xb74043821f00c6 0x5ac1ca894d1912)))) (q (q (q (w 0x3fc0ab80670c62 0x137c31887c480c7 0x1bc03185dc80df 0x37f4033801901fe) (w 0x87c25b40638032 0x2c4272851480cf 0x14421484250006 0x1adc33589a50282)) (q (w 0x21bc17e82350d5e 0x2304472889b120a 0x1452001c8390ff6 0x29408c84891c52) (w 0x6d433589a50282 0x8d400686af0d6e 0x209c45f885d05fa 0x18d469e80030c16))) (q (q (w 0x37f400c806300ce 0x41403180190c5a 0x1774031821f0c6a 0xb8c43240038032) (w 0x36436881f10b2 0x642948edb06dd 0x164408640518006 0x87c028806389e6)) (q (w 0x640ac80030032 0x4bc1be40038006 0x14623583708033 0x1940a3406f80d6) (w 0x3fe22e80028163 0x4242ba808b08c1 0x63c0528138820b 0x19404585971db2)))))))) (q (q (q (q (q (q (w 0x15d40da8cff0872 0x18d414c81090162 0x18040f8842d1c92 0x424058801b020a) (w 0x2c46fd80ff0006 0x542045c0030212 0x5660ab810580ca 0x1be417e86b9040d)) (q (w 0x87c7868c5f0d3e 0x194274825d1bfa 0x6d415b80b10206 0x81e04580030aea) (w 0x177211ec2cb0829 0x564103c08b040e 0x157c2ee41598006 0x40c038805f02a6))) (q (q (w 0x81c0ab808b02b2 0x22e0458dfd0006 0x22e04581ef0005 0x2c20acc3bf0745) (w 0x16220f7c0030212 0x22c07f81ef0c5a 0x3fc0f78dfa81ff 0xc05885dc81ff)) (q (w 0x1442ee40b181fe 0x14600180ff00d6 0x3a0c66b8c931e15 0x194131839f0392) (w 0x87c318839318ee 0x18b42ee8e4f17e2 0x15d40da808b00a2 0x14676280ff0006)))) (q (q (q (w 0xe0400a82091d49 0xda420a82cb0712 0x17c0a9855f0a4e 0x1bfc0ab857500e2) (w 0x40c045805101fe 0x3fc6fe80030162 0x17e11d839280a3 0xc4c37f843d038e)) (q (w 0x111c0ec83a50032 0xe001808b00a2 0x136200cc46701e5 0xc74028c4f70886) (w 0x1114158406b8006 0x170c2b840718006 0x8ec22f84830902 0x1584008825b06e6))) (q (q (w 0x87c0a384170806 0x27d42e3408b8006 0x149c02883490163 0x3fe00c80030116) (w 0x357c0258ebb0bc1 0x39b430087db03e2 0x3fc0e181c70776 0x22c0978cff0872)) (q (w 0x640358071036a 0x3fe24b846c8097 0x7c405b8a850f6d 0xa641a986371cda) (w 0x12c25a834b068a 0x6403881b50116 0x18cc240404b8006 0x18dc00140718a52))))) (q (q (q (q (w 0x7be02586fe83b3 0x1e7441c83630709 0x2c2103c81f0462 0x66450440b18686) (w 0x12c2ee40e981d2 0x4412d4199843e 0x3942104c199028e 0x34f4651847d155a)) (q (w 0x8c413f8d4d036a 0x95c61981c707ca 0x170c31b82090476 0xc0a380450902) (w 0xa642b084b50096 0x6641a283530696 0x18cc02585dd03de 0xcb41c9404b8006))) (q (q (w 0x51e23389cf0a52 0xde2038c0710005 0x6a40254199955e 0x207a0f7c4b700ce) (w 0x169c76c89171eda 0x8240d180e48413 0xb341f481c90016 0xd4c11d8379155e)) (q (w 0x21c13f81c68413 0x394421885e2810f 0x50c58e879884af 0x21b478a883484bb) (w 0x6d413e870b070a 0x81c12b892a84ef 0x21c12e866b0d5e 0x82419e82990386)))) (q (q (q (w 0x6d40948263043e 0x1564175420787ae 0x9c43e287df0413 0x95e3ea87dd1bb6) (w 0xf5c09481b5040e 0x98c24080910a3e 0x3bc00181070726 0x7bc10f81470096)) (q (w 0xe7c7bb83148123 0x3db433581c90d5e 0x34f476c85cd0282 0x157c08c8231095a) (w 0x18dc2208263021a 0x51c02580ef0006 0x10c472841198122 0x70c043892b1cfa))) (q (q (w 0x9dc1a9833d0532 0x87c101866b0d5e 0x34f41318129036a 0x4640ec844117ce) (w 0x3bc048836f0a3e 0x2460f781470096 0x2e003800b073d 0x24600186330121)) (q (w 0x292208cc04b0352 0x7c449581298b6a 0xa0419e82991e1e 0x4640ec81b501de) (w 0x51c0488527079e 0x17740488e6d0096 0x113c1b9404b8122 0x22c08383930472)))))) (q (q (q (q (q (w 0x24610f804b00e2 0x1d6208cc64f05b5 0x72412d80871ef2 0x39fc72785590232) (w 0x46614c821f022e 0x2dc3e48245197d 0x147c31b86330232 0x105c2b0813f06de)) (q (w 0x45c14980030962 0x466048821f0096 0x3634071827f02c1 0xa8c08f834f07b6) (w 0xb4412b411f82ae 0xdbc28f829308e6 0x70c043845f0eba 0xe4c131811f067a))) (q (q (w 0x18dc11c855f0016 0x1c408c806706de 0x12c001821f0122 0x22aa038c9cf00cf) (w 0x4b409a85c508de 0x9fc00b8a5d02c2 0x71c21083f7040a 0x70c1a1806900c2)) (q (w 0x4bc31b8239082a 0x840ab813f00d6 0xc02580670a4e 0xb2c25b406180e2) (w 0x76411c8107082a 0x12c010807100c2 0xfd2030c0670a4e 0x1062034c0b11a86)))) (q (q (q (w 0x2d0c37286d30fb6 0x3d43ac851d0912 0xf9c03485a1008a 0x13ec2b884f10872) (w 0xa4c0ab800300a2 0x1840ec82390a4e 0x186025807100ce 0x1a609783bb038d)) (q (w 0x18603380610bb9 0x76411c81070bb9 0x12c033807100c2 0xd4c10883448097) (w 0xc317804a80c3 0x19e08481048097 0x1c605280650b2d 0x8cc14c8139093d))) (q (q (w 0x1c400d8f0f0fb6 0xadc033818d0326 0xc084806b0116 0x51c0258575036a) (w 0x149c11e847080cf 0x12c2ba815900de 0x3c72035c067028e 0x254c35782af046a)) (q (w 0xa6416a86a51362 0x87c14b8321067a 0x18cc1cf81c90a22 0xf044cd8ceb1db2) (w 0x147c1c980650abe 0xc10f82b706de 0x1ae03580670096 0x19e03580670bb9))))) (q (q (q (q (w 0x6a035c17710d9 0x414025406f882e 0x13aa038c06702ae 0x1c408485dd0abe) (w 0x18bc025806702ae 0x24001404b8006 0xe0258edd0096 0x12e13f827907f1)) (q (w 0x30ea033c1090dfd 0x170c67f800303f6 0x70c12c81dd00d2 0x1bc001821f08ce) (w 0xd12038c0f300d3 0x1a8a02fc06900be 0x17c0e3837f0026 0x1c42d0806f0386))) (q (q (w 0xe0a02fc00300d2 0xbf409840699c4a 0x1b4009833a80df 0xc1a183fd00db) (w 0x17c00c821f0036 0x117c0f4825a8033 0xc02f80190ac2 0x17e10f81a90033)) (q (w 0x1a8c2bd4071896e 0x157c0f483bd063e 0x6641438372810f 0x1af476a408b8476) (w 0x134c12e866b0de2 0x22c27c8aaf0c6e 0x9840098087036a 0x41c1c984ab03d2)))) (q (q (q (w 0x17c00c80ef0006 0xa1c6c6408780e2 0x21c37f408b81a6 0x16c418f4087939e) (w 0x7a413080130123 0x17c04381058726 0x2c07240878006 0xa0c16186371bca)) (q (w 0xf6c0458397067a 0x138406984811b1a 0x13e2045c1570006 0x157c0058aaf023e) (w 0x41c1b783930956 0x102005c08b0006 0x64045800b0c0e 0x273c038808700be))) (q (w 0x18d40498e9c8017 0x2e02f80870016 0x138422780d3038d 0x2bcc0f840198006) (w 0x11476c85a71cda 0x83 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(1,1884206),(2,128657894416490),(4,129207717257262),(5,1116992773750153262),(6,56829527426901544016257403370200367135),(12,106114281521198),(13,1917106),(14,9150643533480057020530),(16,1761313),(17,1072090532207275337998464704534),(18,833264898251276334),(19,1008911880251473953),(20,596758131408097923638817374322),(22,33853797202363193859080249),(23,767557282543071790372944527375),(26,6774587278111732264380130509602830),(28,8486511185786645037089),(29,1072086299564922611997035716622),(30,8744743097464490475634),(31,1008911879311949857),(32,41210814483076018519707977526584688672),(35,981902929555538035),(37,824257149978943534),(40,1013430326977052786),(43,120409476645021),(45,11806425149669825126432),(47,136351657058350),(48,10335264811),(49,981885335490510962),(50,10671480878),(51,10671579251),(52,215421214094086426219935694879),(53,56829527426903962384450532925260693559),(54,132506654679086),(55,299607786041963093164753674254),(57,794823699591872109683300106262),(58,8523418179786486661166),(59,1761395),(60,36573806464473370882072601),(62,127558852731063),(64,68009715026031669142495374),(66,8855446067260836151329),(68,708186330525489717430808944659),(72,1085494517078302766),(75,12281938034),(76,4746383458970722347661785047441430),(77,67707889543612267550670896),(79,1080983765457379431),(81,127008022642802),(83,972895731307823218),(88,9150602990636640854130),(90,28409287425890310251487321304264585782441577734191),(102,68173412179993),(103,874053976508912225204654497830),(104,132503030833198),(106,96718677764131256539545629),(107,123709421101171),(108,9150449838560012861473),(109,1121509567516909598),(110,4746383458970722491789617708376089),(112,1121509569798611008),(115,8302021209459159621656),(116,4564077014998454777294213589680264),(118,65289115477109534427873425),(121,100066967896179),(122,9731956782),(123,8855256894083166642233),(124,794794079433583558814008270886),(125,968390482010407065),(126,10588994101595125514272),(127,36573216092080926179401742),(128,34457706651298199509360650),(129,10671595675),(130,132506654687278),(131,14698127515),(132,14698143899),(133,513468638280433674),(135,1080969474356666432),(137,131955824672880),(138,386577386038335460941741772061737450971162),(139,12214255649),(141,12282208411),(142,118208171581585),(144,8301953654364767748129),(145,708166387603330048300157231130),(146,2765619107595204950145381918234197714673066010),(147,871584749322576784880501506073),(148,9150639008433979203639),(149,128657893703713),(151,11611234350),(152,26296202859673312393682958),(153,87971601793177),(158,2535600811265664009480567834206240),(164,702640715029028897),(165,8043483056852460642337),(166,708172734943746073946409402399),(173,118211392823450),(176,864778000075456545),(182,1121523314097201198),(183,1042382087327481035551121268767),(185,71032915316054894205812850),(186,1008911880117420065),(188,11806208971389616201745),(189,1277980),(191,299612925378793142670347132953),(194,12953313437),(195,123709756268701),(199,56829162284100301369451494536578220087),(202,1058462474557784206),(203,7261870192064704909931283600498710),(205,66498041368780108440174737),(206,3189387694596430503603673059874738899540713487),(207,8302021233648617103513),(210,1117021915707228206),(211,74961665952865759953879190),(212,15704875163),(215,247723820377620494),(216,69520835506116806979215399),(218,1753174),(219,8892371093803411013768),(220,8670956116774222708800),(223,1013430323420307545),(224,846818997028947997464742903830),(225,12148170866),(226,36573843362474465589395478),(227,12081004712),(229,986406529786912882),(230,36574286124867380379582496),(231,13208413748962376736809),(233,74962071826276326110314610),(234,708172730073229160141054795798),(235,1324114369164148775),(237,8855446074958223294510),(238,1117024664487215150),(239,1360184397399375886),(240,8892371075658583056529),(242,8855419058310676889697),(243,127005875298350),(244,15503515694),(246,8670983142767751741470),(248,15704965174),(250,86743637538542289527496718),(251,29233222134314316329594321042099601097795785900042),(252,2373319253934111589751169952874530),(253,127008694288498),(254,309521583406453126157295681561),(255,101716906573991),(260,888878731603387023764096483376),(261,123709487824926),(262,9150666053678626054258),(267,1342130966025822218),(268,1080993118688264238),(269,927825092631863320),(270,15772000427),(271,15771983918),(272,1058472913676345383),(273,128654404575279),(274,11142189240628413808657),(275,127247965455200005283831830),(278,5030572429837740257951814373261448),(279,14698111004),(280,123707273224246),(281,15704719384),(284,864778000343646241),(287,1058472920454709362),(288,15100510272),(291,1085496714423672977),(292,1053945678844493871),(293,130869429999517199419834399),(294,97024819964834275916177430),(301,96768433111086),(303,282280554353289553171869614098),(304,93469629595694),(307,511804786755282129721090455014657052999714),(309,61149295034321960945753504327458455586),(313,986406529786888306),(314,616563962963234386726659481648),(317,166029410197518),(323,12953559221),(328,1040455772025577518),(329,704545),(330,1010265462141227400649450840096),(334,1378164161628233746),(335,8892154900677513232430),(336,824258247879999602),(338,12282388594),(340,100067639189619),(341,5030631863352923613366808732680307),(342,2515308503280075556285756197109812),(343,886440030384621486984829550630),(347,12215115830),(348,103669853607938883508887577),(349,986406528108871734),(350,19442231328228242143259605249863049250),(351,1364621477110136854),(352,129207784521771),(354,1058472916763795570),(355,1053969320290107408),(356,1117015866782974041),(357,12013887643),(359,257522661221303457866307723295),(367,136901547188390),(368,11142914320168420458531),(371,8892258490609593229343),(373,888878731603387024313852297264),(375,39881505337833555902650275569460502575),(379,195611453197918226425913270294),(384,1058470720894754958),(386,3925101312742167678799194081404364583195639833),(388,1085496717511073962),(391,123709487775768),(394,1058451475145834560),(395,12281856078),(396,869298093518168209),(401,2271889873847502041422045460684834),(402,136903627759769),(403,1010265462141132823406800273433),(404,7084369463005371957271),(407,9150454350406313246865),(408,11806208971939372072977),(410,12953559197),(411,127558852665390),(412,75263159371339193765757064),(414,12617924778),(416,1022413883913125934),(418,12617859226),(419,15200662105624071036960),(420,12617924762),(421,11946770586),(422,12953559213),(424,91582698169463164836765710),(426,100616455241842),(427,12349530226),(428,129205569691802),(429,255044967754003262176997089294),(430,67707446821755599576367137),(434,307039355139001662269479469084),(435,1080993118353178778),(436,136904365744242),(437,120409141100703),(438,106114483306650),(442,326708295050058285496685299771450795343919),(443,871582331471207838678326116464),(453,20106845326120700079711506580979965986),(454,1022603459960624828984276213807),(457,11812552750),(458,1008911880251703329),(460,87421510402193),(461,74962071826273027374088306),(462,1058472921126355058),(468,14430052505),(470,16926990841650492131721238),(471,14228750536),(475,11812397102),(476,8265006136766319755297),(481,1117016964818460786),(487,1117016967100424306),(488,106115020046450),(489,61146921975065661993044060364001869858),(490,11437526309087280939033),(492,127008157278374),(493,1022418831782789166),(494,129208120172658),(496,1008893188419813409),(497,5030631862445970836595770831593519),(498,113810863341614),(501,1080987069697040430),(505,74962256293718160435380270),(511,128654807089199),(512,62480652685583583982843168605641965590),(514,66497856874319423049252979),(515,1058445979601313907),(516,8301854571868054609943),(517,31133418915283602346598425),(518,11474419802734741610528),(519,1080969473349263407),(520,1040432681274703918),(522,1017933376915914866),(526,871584749101432061770966245408),(527,1008893188419444769),(533,128656685801569),(538,54103894787536067051593742),(543,869282149592907921),(545,120410819158130),(546,120410953375858),(548,986405979695562867),(551,106115020177522),(552,1040432681274720302),(553,91284894117780385517895718),(554,14430101663),(555,12618505239924549271567),(556,4464548965583463874585),(557,134154512949362),(560,1117015867252736089),(562,93696215596118192817561625),(563,11476557870),(564,118207701319704),(566,26599578080260235488075790),(574,299607786041985620508739362830),(575,1058449278807416946),(588,124257230577778),(591,12618117929805699014681),(593,3320567071050024763402),(594,136903762043084),(595,968391028141899890),(596,222653386473482),(599,224852409729034),(603,13892927534),(604,869295894763405457),(605,1008892086759727135),(607,16926990841650492131713038),(608,1040424433326628910),(609,1040451924875460722),(611,436899197472727065),(613,127005002817582),(614,7159938197743712403565036066562062),(616,1824012830304206920),(619,1044962120432017454),(622,1288112508703596558),(625,1837523629186318408),(627,119857237205085),(628,123159933321309),(630,136354609946738),(631,14942425704640249831496),(634,10671570977),(636,846776797584769139),(638,127243907144476693860114454),(641,7933032308978427805810),(642,14698152095),(643,106114818744474),(644,986407080079573106),(645,8486322008206566809616),(646,8265105228602035347534),(647,103366375194738),(649,1085497268139040913),(651,100615649935474),(652,103367622153040725921095702),(653,299613227610234533879222730786),(656,282280554021248159845097685010),(657,194621209395299),(658,129208120270962),(659,15705358563),(660,15436898419),(661,15705333875),(662,132506923581613),(665,106115288629401),(666,100617461899414),(667,120409141166239),(668,53801368229771473083162638),(669,12282093682),(671,115456841883737),(672,13356163186),(674,13023964330318157512736),(675,100616924930162),(676,1121496924475826326),(678,1049439330035351702),(679,120409476710557),(682,50180385232885341968731617219062284306),(686,136904835522726),(688,12148097178),(689,127008761372879),(690,59822521789457141373682874577469112358),(691,129207314866383),(694,120408470012063),(696,123709756686493),(697,1117024664621465800),(699,10201489432),(700,1117020816129196200),(701,1117024664621220008),(704,127004264259630),(705,1058466873409642653),(706,1012721393541430119660534341646),(708,131957100494945),(709,123705729720470),(712,100616723734642),(713,1013430327111262322),(714,8782530966035846037480816169443342),(715,120407194779790),(716,1639378441399517228),(719,15052993577442018517068),(721,8782530970267713599941270992846879),(723,963870386419859479),(724,136904298913999),(725,14508844018487257410486286),(737,124808731189362),(740,134154512908402),(741,1099002567986659442),(744,931005871208527255603281461304),(747,15503843473),(750,1917146),(751,7261716728910819203424703360581662),(753,9150449851753615007760),(754,136355885252788),(764,123709487833233),(766,131957033476273),(768,15705161806),(775,4787218187493858706623236904632334),(782,1058472920455176306),(787,15503843343),(789,10589363421503380185110),(801,14315123789751604543522),(805,15089887040847405711394),(806,3449143),(808,3514655),(809,3547439),(811,36572404390318332344320032),(812,1117016964482875506),(814,3449113),(815,3514649),(816,3547417),(819,3416349),(821,3383583),(826,26599578134303431016497166),(828,14647165183078376472610),(829,72544220164525770350887084),(831,8043600154838469697559),(832,1053965470992179231),(833,3186983),(840,10551974489564368805902),(842,3481903),(844,119859653353536),(847,14631305280),(848,1058472919313989746),(849,127006882013353),(852,3547447),(856,129207314800799),(860,3547457),(861,1085496717980950733),(862,871584748658485019619367772192),(863,106390084357094681826557981),(867,4464630027627306311705),(871,3383631),(873,3481935),(880,9150666051479267647654),(881,96718234826095207838384153),(883,121510733349021),(895,1785971),(897,3383655),(898,3449191),(899,15772377295),(904,11806461178467179749408),(908,100617260548239),(911,3481969),(915,9150593972440189042721),(916,9150449851754554531870),(948,1017933926738837618),(960,1117015863091757145),(973,8855256894083166822423),(978,86441110935733452277014553),(983,968389379277144214),(987,15705047104),(988,131957100642510),(991,1058472916629209118),(998,1695895),(1001,128658296512614),(1016,8265069173412978876431),(1019,1008911879848075288),(1023,96718529974000387191210001),(1027,9150666030035837517881),(1029,23878056036510077672480790),(1031,1085496717980852429),(1034,1121523315976560841),(1036,127008090284215),(1046,255035295166715121084143968278),(1050,886437612163876186140134916160),(1077,1062978720179241074),(1103,14206428078128464511811598),(1105,1017933926604423282),(1109,1117016966630621298),(1114,132506319429747),(1122,1917109),(1130,119311441690777),(1134,123709622509772),(1140,1058473471284658290),(1146,124259109585010),(1149,1121520566459342962),(1156,2398328957001978265617),(1158,1117005965339533409),(1159,1117024664017289336),(1165,1058472920589369458),(1166,9150621011627119288416),(1167,9150593972441799458873),(1169,2941215),(1170,19647110820264355939172366),(1172,3449209),(1173,26296202859679909463449626),(1175,7600923336368410181665),(1176,72544220164526320643596403),(1178,3383599),(1179,3088671),(1181,1697910392007360544),(1184,4464580488031405129753),(1191,11437445227251558137903),(1192,36574286084320138245832736),(1193,3481959),(1194,2629935),(1195,1058466873409683663),(1196,129207314800711),(1197,1040451924875927757),(1200,129206509478030),(1201,3547423),(1204,11142297321521979711530),(1208,11806425149669892284448),(1210,549912921612689062071761653171611609776142),(1211,13892698183),(1213,113810124972103),(1214,13892116495),(1215,1008911880117485601),(1217,986406526230118514),(1223,11437526296992653131814),(1226,36574175493949131160223792),(1227,14508844018487257410519054),(1231,10604142622),(1232,19647258394216945615552526),(1234,3514721),(1235,2892097),(1239,1445681871819423758),(1240,3383607),(1241,36574286084320138514333728),(1242,2629943),(1243,19647073926779507122053142),(1244,2810167),(1245,129208187412594),(1246,3449175),(1247,2810143),(1249,3383639),(1252,16624574865262352122691598),(1253,1891538234929102862),(1254,120411020517490),(1255,1917043),(1256,1058469622188793970),(1260,2398324453952106733582),(1263,98967590600828),(1264,1589806406616612896),(1267,1916979),(1270,19647258394225192422604814),(1271,127008023109774),(1274,136355885252797),(1281,1053928081825734717),(1282,13208413754460270542886),(1283,19647110820264355939139598),(1286,14508844000472858901004302),(1297,8855364983772758269967),(1298,1035947773276839975),(1310,16624574905800796888285198),(1313,13872496542762679066649),(1314,1400686012351053880),(1315,2398328957002448101393),(1317,19647258394225192691040270),(1318,13892837530),(1327,13208332681418425950255),(1331,8486213926217247629345),(1332,129207314800782),(1333,57128054056024804384047118),(1341,12618036865563303231567),(1342,279794095952431733781381193750),(1343,19647258430258388293386262),(1356,1058469622188712090),(1361,98967926169768),(1366,1080969473349509184),(1367,1080969475833340048),(1374,41210936229533772057357261927011115072),(1376,986402131606552718),(1377,31435871654542306642878486),(1380,1042382087290659613793833115686),(1381,1013423726350508177),(1384,8486186851289478258712),(1386,72544220132991775053922418),(1391,12986944727638752886809),(1392,36572404367797585294180384),(1393,19647110851799450076315670),(1394,123159127916668),(1400,132501755330590),(1402,11806479192865420607517),(1405,123617277192009961460531234),(1406,8296297847301297351307029624668192),(1409,1013413832088191132),(1420,12282306713),(1421,108202661326189092844003375),(1422,10551929453568162258970),(1424,15503999127),(1427,299615645461891771489036132384),(1429,1121516718168154226),(1431,129204025581643),(1432,15503999183),(1436,8855473096552094556231),(1437,3514711),(1438,53199119357155448965939336),(1440,4612122915974116999197),(1441,846820507706706249576388157522),(1442,36573843362462369485094944),(1443,14497276114),(1444,1121520566325100658),(1447,13097638680886774136866),(1448,542278793642921171429886263318),(1453,299612622557006382263531986969),(1455,1058466873409683661),(1457,129206509478086),(1459,120410952818802),(1460,1080993118353457354),(1462,12618009843415447429145),(1463,8634062633025789968498),(1466,1080987066072424472),(1474,11806353092076122865689),(1478,972895730301067417),(1480,15503441950),(1483,14497276111),(1484,136903627759820),(1488,2292152473388800892537029227970585),(1489,279798327561762288056119066655),(1491,127008761258150),(1493,10551929453568162258958),(1496,127006881923177),(1499,13893189777),(1500,129207314800785),(1503,1040455772965273766),(1504,119858982264886),(1507,824246703410585742),(1513,118761685901462),(1520,12214755382),(1522,12214558774),(1523,14631223350),(1526,4612122915974116933661),(1527,1116992773347090489),(1528,1080977172481187894),(1533,123707272855606),(1537,132503365746742),(1554,67707852753721205614714937),(1556,14430101649),(1557,118761685827751),(1558,571996609764109550677930729494),(1565,131956429406352),(1568,1072111387911702669827462397966),(1574,279794095989347741577211330592),(1575,15503843487),(1579,11031603344631304355874),(1580,11806425149670160719904),(1581,19647258394225192691089440),(1583,12987052816778924843040),(1584,8855495625552529277082),(1586,15503999119),(1587,11142342363015744405542),(1592,8486511180284925698087),(1595,1080977173152276544),(1596,1008919579114479680),(1599,69521499588903459315114023),(1603,1080987069697228864),(1604,1008911880251637793),(1606,1008919576832778270),(1609,26296534901072137126412313),(1611,1080987069697146934),(1612,1080990368231374945),(1613,12987070831177165439005),(1616,1080987069696950302),(1617,26296202859679909463449614),(1619,1080977170870575134),(1622,8855365002462174257199),(1623,7600923336362504347663),(1635,1008919579114733632),(1636,36574286124867380446691360),(1643,10671562897),(1653,1013397337601654926),(1659,9150566928848098377817),(1660,9150634525731381903510),(1672,96722920871102612439957536),(1673,9150296712868308394014),(1674,927825095786635288),(1683,26296534923593984359268377),(1690,1008926173902381086),(1693,74961333740315296645193758),(1694,14631026718),(1696,10738720922),(1700,7600878300365559554063),(1707,113259362353249),(1710,108202698242195238399959087),(1712,1035941172315086919),(1715,9150666051479267508390),(1717,113258020085857),(1718,1035951073422876774),(1719,123705662242846),(1720,1117019159747502185),(1725,1080993118353195178),(1730,6752323580377926148246),(1734,124806650757288),(1746,10551893420373096783894),(1747,255039526407083772286255489046),(1752,86441406191725022686732313),(1755,34154552733070276633559054),(1759,8486430102296889712670),(1760,13892829214),(1761,127004197232670),(1765,127008761258153),(1766,1040455771018895529),(1768,13825368142),(1770,8486430115490425069607),(1772,113810125045910),(1777,963870386016215063),(1778,1008893188151312417),(1780,38219483530618670629929661365341126678),(1781,9150620988537844391975),(1784,12322780866295170981919),(1785,100949106358957323512569887),(1786,11437373169657520111647),(1789,15705309280),(1790,15034171488),(1800,1080949679992610877),(1804,9150296712869919252510),(1806,100616455241785),(1811,240186664156269352916145717279),(1812,37783396393906147640672288),(1814,96722920708922994317451296),(1815,26297162157915291007500302),(1816,792352958149339777467081490464),(1817,98967590600819),(1821,8855473083357954695207),(1823,8154384206473894936712),(1828,16108044400),(1829,113643491624268673533354039),(1831,16107913328),(1832,9150512907648506642489),(1846,15704768542),(1847,1080969472007086127),(1849,1400667868462891030),(1854,14630912016),(1855,15436824678),(1856,1008923972597653593),(1857,119856432029793),(1863,13577312604388730609711),(1868,1080949679992873053),(1871,747788327321254800621033611302),(1875,8671005662962629926983),(1878,255042247670909137507758366745),(1880,58337054090517622958440584),(1882,12953026672),(1888,12885844032),(1890,15436873824),(1893,15704653840),(1894,14362239062),(1898,15033327712),(1900,1116998272919207993),(1901,1695927),(1902,1917111),(1906,16107069552),(1907,16643981427),(1909,123159933067360),(1916,9150666047630171045977),(1923,8265069192108837552161),(1925,14630977560),(1926,16644784248),(1927,16644915320),(1930,8486466157489234174016),(1931,13245307233810858565664),(1933,1945611670450126886),(1938,123159127752817),(1939,74962293209726506155507880),(1941,100617260703897),(1945,2398324453952576544793),(1946,113810192195737),(1948,123705729687694),(1950,14497276047),(1964,571996609764109550677863374870),(1974,16926990787607296603275286),(1976,11806425149670160793647),(1977,10551893420373029634070),(1979,96723215973969593341706272),(1984,12987070831177367224352),(1989,34154552728566677006180377),(1998,1581239),(2003,2398324455051618361358),(2004,279800745413397015364444094489),(2005,299615645461810701747874029590),(2006,11437274089914821189654),(2012,1085494518957351078),(2014,8486511167094544711713),(2015,119860592877646),(2016,14631419982),(2019,12618009843414642122777)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2574519 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x18e402080e901d5 0x3cf41d3833d0532 0xcac2fe857b0476 0x2abc35185531b1a) (w 0x3d40078013000e 0x7a40ee839304c2 0x2c10c805f0032 0x17f407540418006)) (q (w 0x2abc35185530656 0x3c009800702c2 0xe4c0f4826101ea 0x64001804102ae) (w 0xa003c05f0016 0x1e02f8007020a 0xfcc3708dcd0821 0x2461d400b83ce))) (q (q (w 0x96c03a804b07ca 0x2c0f3852b043e 0x3b72004c003000e 0x1c00580090a4a) (w 0x5c2a640098006 0x4bc29585510522 0xc00381e7043e 0x11441ed8fb88017)) (q (w 0x2c12d829f01a2 0xc003800903ce 0x150404883b68017 0x79c004800b06aa) (w 0x13e2003c003000e 0x18c414b8aaf0476 0x96c07a801302da 0x1c23381e904c2)))) (q (q (q (w 0xf1c1f540098006 0x18bc09781c702da 0x12dc005c003000e 0x640f481da8033) (w 0xc003862f0016 0xc0048219118a 0x135a004c0070c5a 0xc4c01280130aba)) (q (w 0x240f3800705be 0x5c35140078006 0x1940ee81550682 0x1c001812f038e) (w 0x2600380030996 0x242c082191189 0x132a004c0070006 0x242c082190352))) (q (q (w 0x1a004c0070006 0xa005c0030b02 0x13042b78c3b066e 0xc004862f038e) (w 0x864462812f000e 0xc26580030016 0x1b40e34009800e 0x132c0048003025e)) (q (w 0x6944628003000e 0xc004800b0c5a 0x1e38386fe8007 0x1c1a4834d0445) (w 0x3b92004c0030552 0x2c0c005c6071e4a 0xd24283821d0012 0xd9a004c9cf0552))))) (q (q (q (q (w 0x264e780090a52 0x6641c894f11e1 0x35c444d82fd059d 0x20e43ef88f110de) (w 0x3b9c76686071dca 0x1bfc4e7870700ee 0x1060048003004b 0x12e1158c5708a5)) (q (w 0x23c444d80b71b4d 0x1c1c41c8e6f0fbe 0x1bfc03b8ecd0c0e 0x17e0048003139e) (w 0x9a032c2110695 0x17c303806d8c5e 0x3b9a004c0090082 0x1dc766886f00de))) (q (q (w 0x29a444d40418c0e 0x10402fc04500aa 0x181c4e786ff0006 0xc0e886350c5a) (w 0x2f843ef860711e2 0x9a020c0090c0e 0x1c631a86070c66 0x1582004c0090082)) (q (w 0x2dc001889f0422 0xc02f80771d9a 0x74430389cf0dfe 0xc004860711e2) (w 0x181c41c86070fbe 0x35aa020c0710013 0x181c7728ec51262 0x17e29486370dfe)))) (q (q (q (w 0x17c303806d0049 0xc02080090042 0x16fc4e44009939e 0x1060cb847a804b) (w 0xb6c2df8ea708f5 0x2c74337864d137a 0x1f7c41c80b703a2 0x181c03b8ecd11e2)) (q (w 0x2407780030dfe 0x319c0258c5880bf 0x1f9a025c26f00b6 0x273a02dc1ad05c2) (w 0x1254191405f80be 0xa6c47e85f50be6 0x328c50389710b72 0x1abc3378929016e))) (q (q (w 0x11a2036cbab0cd6 0x1a0c0eb4071885a 0x7cc183822b0c86 0x202c50389a10b56) (w 0x75c0d9821680eb 0xcc25486870d1a 0x9bc5d18db7124a 0x18c43178c868067)) (q (w 0xf4c38a8598810f 0x944179822b0cf2 0x2394737897118b2 0x3b9438f86950d5e) (w 0x19c433581f50c0e 0xdec05b8bab035e 0x22c03b81b48117 0x15f429e85e7010e)))))) (q (q (q (q (q (w 0x10b476a40878006 0x3b9443786371136 0xbf4036408b8c0e 0x1dc77387fb115e) (w 0xc043808b0c0e 0x17c5c8805f0a7a 0x1b431a8ec080db 0x125414d8322810f)) (q (w 0x5bc6518a0709fa 0x6bc3378ee705fa 0x1dc0da80b71756 0x18b42d2853d0006) (w 0x2e44036805f010e 0xc0c522406d80be 0x3742043c3d5092e 0x2e44001806d00aa))) (q (q (w 0x273a02fc9cf00be 0x1e5f0805f000e 0x32c40c82ab00f9 0xbc4019405f83d6) (w 0x7ac05280b305da 0x18bc02f403380ea 0x1b67ce8ec080bf 0x154019407d800e)) (q (w 0x3b9c3fd88e51136 0x9bc29e82d30c0e 0x1f4772857d0006 0x2c317805f036a) (w 0x2da2019cb91000e 0x168c36b8df307ce 0x239444d886f1cde 0x3b3406b88f10ff6)))) (q (q (q (w 0x2c29480030c0e 0xcc0038f9d00ee 0x13746204033933e 0xcc4e7405f92c6) (w 0x9a41828afc8067 0x1bc4045c32704ca 0x18b401940918d5e 0x17c41c585f48127)) (q (w 0x19d433785b71252 0x34602a8429028a 0x138c2e889370b09 0xebc176844d05e2) (w 0x16cc2ab85690a96 0xc243dd8429084a 0x874296859d048e 0x15dc0f0853513be))) (q (q (w 0x1db406880a5015a 0x15429e826304da 0x1bfc0da85a500da 0x3a0446888e50ff6) (w 0x3b9c00180770c0e 0x152c70e85d081a3 0x167414585b30aae 0x78429a89df0a5a)) (q (w 0x29405685771aae 0x34402f80750e6e 0x3b9c3fd88e511a2 0x15429e82d30c0e) (w 0xc03b81b500da 0x1c0198093139e 0x17e6e880330c66 0x1d66d289bf0a31))))) (q (q (q (q (w 0x29ec183843b0a35 0x24a44de85f50be2 0x2b66f986d1084a 0x1fc0e380111b09) (w 0x46c16580431e56 0x2fc37f84490b1e 0x26f453d4043803e 0x37cc05686d10b6e)) (q (w 0x98c132804307ce 0xf9c16089968087 0x168c36b8df1006a 0x15dc03a80b30086) (w 0x3a0457283b306b6 0x1fec47280771d9a 0x15f430888b511e2 0xc02a85290a5a))) (q (q (w 0x226c31988d1120a 0x17c0498033000e 0xd2019c9cf00fa 0xca01ac08d0766) (w 0x236a019c99f0c0e 0x10e29785311d1e 0x1e0038edb0065 0x2740e483d901d9)) (q (w 0x10147198a3d0dce 0xc6420382990422 0x15c19a810700aa 0x226c3b687950a9e) (w 0x57c0b4886f02f6 0x2dc0ab88d102ca 0xc0038293022e 0x1bfc30382410c0e)))) (q (q (q (w 0x181c07380268067 0xdec0bd800702ae 0x1c019816302ba 0x38ba019c9cf0dfe) (w 0x219478a81d1004a 0x12ea012c0b7195e 0x2408386370c0e 0x17e37f80070066)) (q (w 0x940ae822f0dfd 0x1c14981170042 0xcc00480ef0006 0x96036800980be) (w 0xce7ce8607004d 0x15dc06b80bf0241 0x58c01980210c0e 0x1e0048007004a))) (q (q (w 0x1bfc0038707139d 0x6c46384007933e 0x29ac1a4400998b6 0x9bc00440258ada) (w 0xce52680068013 0x17e00380670016 0x3eb43bf406d8c5a 0x1cb4133407d9baa)) (q (w 0xb5c7bb89b104ca 0x2bc363842900e6 0x21bc41c889b0ff6 0x3b643038ee70aee) (w 0x1fc6b0807880ff 0xadc3038ee70aee 0x1fa03cc5a50dfe 0x1fe0da8cd708c2))))))) (q (q (q (q (q (q (w 0x1fc046c6071aad 0x6d4230807880ff 0x1e466b808c80f3 0xc03b807f0a7a) (w 0x1b402f85a5000e 0x23202fced50dfe 0x17c00380c50732 0x10202fc0331daa)) (q (w 0x19c02f406d8766 0x19c00384f5000e 0x18d4005405f800e 0x1640a8400b80be) (w 0x19c019800a80b3 0x62c79a400b800e 0x1660c880588067 0x1db40bc89550449))) (q (q (w 0x181c2bb889b1072 0x164001860710de 0x1c07982110016 0x237202fc007149a) (w 0x2c79e80471532 0x3582023c00702aa 0x24a423a85f71762 0x1abc35985b71386)) (q (w 0x125c136833112a2 0x15dc437876d061a 0x11c3038ee71d9a 0x440098dd900b2) (w 0x17c31780c502aa 0x273c00180070016 0x2c0c681328027 0x2a009c013000e)))) (q (q (q (w 0x13d4009400b8c6e 0x1c03380070016 0x2ac0e882f6800f 0x1f1440f885910ca) (w 0x1e946ea8f8a8017 0x2e005877a8027 0x26c46a4805500f9 0x25c413786af140e)) (q (w 0x2940778516808f 0xc5c0018da50286 0xc5c0018055000e 0x3fc42d405f800e) (w 0x1dec78a886d195e 0x2d6c47540678f8a 0x14e447e878f1152 0x1c18b82a500aa))) (q (q (w 0x2d0425140778006 0x226c26381230112 0x19743f5877f0a1a 0x13c02a87f10cd6) (w 0x25c450386af0d66 0x1e62d381b504de 0x2eac503866b0121 0x236c3fa88ff1066)) (q (w 0x288c46588950f1e 0x1e62d381b500f2 0xad438f826b10d5 0x19c40d582110456) (w 0x369440585ab1342 0x9bc29e800700aa 0xbec411407f8006 0x1fc07b40898efe))))) (q (q (q (q (w 0xc64380790112 0x1c1ee85a70f7e 0x2362f3862d072a 0x1e61ca8079190d) (w 0x754049c2270cdd 0x1efc40f885910da 0x15ac4dd40ad800e 0x14b400e80d1838e)) (q (w 0x7dc3bf401d8a4a 0x258c330888d0fd6 0x1ba402780550d72 0x7421c84770cea) (w 0x3b642308079015a 0x1efc0018395011a 0x1c1ee85a7036a 0x23f4113883280f3))) (q (q (w 0x3694503866f04de 0x236003800300aa 0x2264069c24d12e1 0x2b404688951046) (w 0x23600387bf0006 0x13ec2c1891b0a39 0x1c1ce81570472 0x2b4319808c815b)) (q (w 0x169c03c862f1db2 0x1e600383dd036a 0x2b602a8c7f1b6d 0x2b43bf80131045) (w 0x32844b886af0cd6 0xe5400180790016 0x44a009c0070226 0x202a056c00718f2)))) (q (q (q (w 0x309206bc00318fe 0x2f92072c509085a 0x394785867f05f6 0x9bc00380d7014a) (w 0x22400381130006 0x1dc417d87c081af 0x4c05680d701cb 0xc9a009c39500f2)) (q (w 0x227c37882290c96 0x2ac0e8866b1bd2 0x2c34882ff05ea 0x1dec4378caf10ca) (w 0x218442f881f10b2 0x2b61ca87c50fce 0x1e2c469808b11e1 0x281c17b8c7103a2))) (q (q (w 0x19ac37886af00aa 0x22c41c40d79b4a 0x35c41588290eee 0x1a5435786f104f6) (w 0x281c6d286710cd6 0x2d043b7408b80aa 0x14244c18489020e 0x2ac3c287951e16)) (q (w 0x19fa06bc0a5000e 0x35c41c82bb0c16 0x35e001808b000e 0x1c043898a430ac9) (w 0x1abc1c18afb0c42 0x26c4134870b0e6e 0x2ac16c8f330046 0x208c6ea88911136)))))) (q (q (q (q (q (w 0x22343f5888b0efe 0xc2be800701ae 0x26c404840d78b4a 0x1da2073c9b705b2) (w 0x111414c838d0a3e 0x2444d88d3d05aa 0x1f7c3e887bd000e 0x12ba074c00303a2)) (q (w 0x2694129832700a6 0xe1c35786b7126a 0x74407380a901d2 0x1f3c3e087d50fbe) (w 0x1ef43e887710f92 0x2fba06bc00301ae 0xe5400980d70c5a 0x4e0018079015a))) (q (q (w 0x1a437c862515bd 0x3754448889b0046 0x22c445877f1046 0x39a034c003000e) (w 0x1f043ea87df03a2 0x1f443b887c90f9e 0x1a600180690f7a 0xc17d806d0f15)) (q (w 0x1b638289bd0c9a 0x20a43bb840b105d 0xc6d2866f00da 0x169c034808901ca) (w 0xe540568013036a 0x85a009c0790006 0xb6c34585210002 0x227c114864d0cf2)))) (q (q (q (w 0x1e940e88de90cde 0x2c17f840905ea 0x21643bd8caf10ca 0x1f143f38861103e) (w 0x1e72000c003000e 0x2e41c823115ea 0x2c17b86331c75 0x3694023866b0d5e)) (q (w 0x20e415d8bc08017 0xc00584091bc6 0x18cc656400b800e 0x1dfc4118dd51e66) (w 0x4c00080030016 0x35ba005c57d00f2 0x11e00189b704de 0x74402381ed0b4d))) (q (q (w 0x2c3b887c10faa 0x4c0008003000e 0x2fba005c57d00f2 0x1e4000800b0c5e) (w 0x1aa000c0130afa 0x2e3bd88650572 0x2b0c7d5863305dd 0x3640058a670766)) (q (w 0x24bc2d3862f1db2 0x40108293022e 0x600180790026 0x1c292849906ad) (w 0x32c2a084868027 0x182c42e8069888a 0x1c18b835b10b6 0x217c3bd8caf10ca))))) (q (q (q (q (w 0x1c04b80030f8a 0x1ae1ca80010026 0x1eac3b787ad0121 0xe1c1a9850f0236) (w 0x19ac3578af50706 0x17c338869504f6 0xc003831700aa 0x1e6003835680db)) (q (w 0x25c03c82f100d9 0x1a469e406d800e 0x2bc43ec4069800e 0xc5c249842d03fa) (w 0x1a43e54089800e 0x1dc400380970112 0xe54035806d0f9e 0x1c4e840698002))) (q (q (w 0x1ac317806680d7 0x1a404b860b10ba 0x40098003000e 0x44c317807680cf) (w 0x1abc03c82f112e2 0x1c001805f0cd6 0x1f7470c8b2680d7 0xc10587cb0c5e)) (q (w 0x18cc3ec80130faa 0x1b43178d1280db 0x18cc009806700d6 0x2c2033c00100d2) (w 0x143c02884db0b0e 0x164434f811b09f6 0x1c11c862f0002 0x702035c06700d2)))) (q (q (q (w 0x3c2c4de8517014a 0x9bc12886930236 0xc5c02a81630f1e 0x84414981570006) (w 0x3dc2036c0070b22 0x265439b86230d72 0x386413785590bee 0xecc03687d91a26)) (q (w 0x18bc06c806b14ce 0x18cc03382930472 0xc5c04b801300d2 0x600380030002) (w 0x279c53e40678f6e 0x8cc14c8fa680d3 0x180402a81f10036 0x19e03380010006))) (q (q (w 0x3b7403380011cd9 0x31c4c140018002 0x434f80678212 0x38442f406b800e) (w 0x1de08184f480db 0x8842fb408992fe 0x270c354872d05b2 0x3d641d88fc70dd2)) (q (w 0x1edc045c4930a4a 0x1b476c886d0016 0x217c03581b50652 0x207c3bd8003000e) (w 0x2ab2036c62f00d7 0x2c842cb40918bf2 0x2c1ce8525062a 0x1c0018091036a)))))))) (q (q (q (q (q (q (q (w 0x1ac40f88590002 0x1ac319806d10da 0x31428b400b8f6e 0x1a7c035c0070212) (w 0x29aa005c00b0002 0x5541a4834b008a 0x10b46fe406d8006 0x403381130123)) (q (w 0x40338fc1000e 0x372c0e340ad800e 0x228c1f7821d075e 0x1494630836706d2) (w 0x2400140b1800e 0x31e0be87f68013 0x15b4108800b0012 0x26000853706a6))) (q (q (w 0x31c417d82bf18cd 0x84400487851052 0x2c00080030ada 0x1e1453e88288013) (w 0x2414c84f5085a 0x408480030016 0xbec0734009814a 0x38ec47f84f50197)) (q (w 0x232c3c788db0fea 0xc05280091066 0x2600081090016 0x10b43c28fa91051) (w 0xc137806d0532 0x4240a78157036a 0x38ec06588fe80db 0x1e3c46d87f50f36)))) (q (q (q (w 0x55c03688331196 0x2c0018009029e 0x260008109036a 0x2bc0be80730dc5) (w 0x1dfc411850d112a 0x42405880091116 0x2b40da800b0006 0x15bc4dd40098002)) (q (w 0x14941b4821d038e 0x393a036c52502e6 0x14341ba40918122 0x2b400480911116) (w 0x263dc86390006 0x1c1ee40ad8c5a 0x35e08e84e88197 0x9b44d28e7d0a2a))) (q (q (w 0x8416c89b70d4e 0xacc2ad82ac81c3 0x26cc32b8459168a 0x1ebc2e1834881cb) (w 0x640e7825e81cf 0x1be437886a90e06 0x139c0bd851506be 0xc28f80e70206)) (q (w 0x239415b8021000e 0x107200cc3530ff6 0x64067851501ae 0x38405280a901ca) (w 0x241447288c10f02 0x39fc15b80070042 0x667858003144a 0x38a422c86211991))))) (q (q (q (q (w 0x6430588bf19ee 0x19c06580211e16 0x1c0338dfd000e 0x17740848b6e8033) (w 0x40038019019f 0x660568ed90016 0x1aec1d785691375 0x1c29281091146)) (q (w 0x38673982d681af 0x35c20a81c301a1 0x34600385250a5a 0x35e3ca813d0f25) (w 0x1a9c21c8b3b031d 0xa6445182d71156 0xd4c1b585370b0e 0x2bc0398b51170a))) (q (q (w 0x2d2039c10901ae 0x233c46384650766 0x1c00187851116 0x35c063807281af) (w 0x6d476c800b000e 0x64068857d08c2 0x13140008009015a 0x20dc0fe883880e7)) (q (w 0x1cc08b87771052 0x6423081b50016 0xecc7df4073815a 0x1a9c59d84791ac2) (w 0x39fc78580af05b2 0x6d476c8003144a 0x2b400c80d108c2 0xadc03980010012)))) (q (q (q (w 0x60c57240098002 0x239404c85050f76 0x3c3c11981fd015e 0x2c0da84611bf6) (w 0x640048089015a 0x177400082b70002 0x13401240098012 0x1f416c82990a16)) (q (w 0x66084800305ae 0x963cd80af1a29 0x2894785826f1925 0x18bc00440739c9e) (w 0x54008859680fb 0x2a641d78525174e 0x146003810900a2 0x947bb89b50031))) (q (q (w 0x476c800b081e 0x6d408480590006 0x1f4028800700ce 0x2431980010012) (w 0x150c3058d708033 0x2a4018810b055e 0x39fc4db824f1b6e 0x1abc49a8703144a)) (q (w 0x15f4089826f12e2 0x18cc0038003073a 0x3b64004800b061e 0xa012c01900fa) (w 0x940da863300e6 0x2c0038019073a 0x55c28240198012 0x22fc2ac817e804b)))))) (q (q (q (q (q (w 0x393c73f860b1112 0x3b647858293019a 0xc431980088063 0x1c00c8025073a) (w 0xadc03e80090002 0x1a5411240198002 0x182435282110eda 0xd4c50182d706d6)) (q (w 0x18041198d27015e 0x3b6427a800b13ce 0x1640c381b500fa 0xc00080190212) (w 0xc600c81f10012 0x44c4c180a500d1 0x1c018830f0576 0x6427a80090016))) (q (q (w 0x18cc00081090006 0x642ee40098012 0x1ac00040098012 0x10b477540198012) (w 0x25c18b81130063 0xc41bb4051800e 0xbc471686b7134a 0xc28b82e90206)) (q (w 0x1c04b8317054a 0x2c004801900a2 0x2400080c50002 0x6600480010772) (w 0x1224018cb411dd5 0x40c2a0817b1856 0x32469d83550a2e 0x1c04b82a50276)))) (q (q (q (w 0xc40bd405180d6 0x145c174810305e2 0x1ac0288461018a 0x1c04b82a50c5a) (w 0x2400c800b0002 0x24d43058e9e8033 0x54c71681910d5e 0xba438c81c905e2)) (q (w 0x1ac06283550b16 0x1c04b8003054a 0x64004800b0002 0x6631980188017) (w 0x1c062853b02a5 0x2400c800b02ae 0x18ac0a640018002 0x131c249885d062a))) (q (q (w 0x1f143bd881f10be 0x104c18b85a7036a 0x512004c0070002 0x217443780ab01fa) (w 0x1f143bd881f10be 0x662668f808017 0x1e143c387730f06 0x16a4001827513b2)) (q (w 0x27bc0228b9912b6 0x20e2018cb970912 0x20ac41388290032 0xc5c00180310fc6) (w 0x2e644ad85a90826 0x12244f78045000e 0x2e843e74019972e 0x643b887c11a6a))))) (q (q (q (q (w 0x114244800b04de 0x27bc5cb811312b6 0xc5c00185a91732 0x2e00380010826) (w 0x8cc00180691c91 0xc5c0f887070033 0x1edc00387070826 0x104c18b800b0b4e)) (q (w 0xc600380010e0e 0xa6402288f50329 0x393c1378a7d13b2 0x14678580070006) (w 0x1ddc41384c71051 0xe7440a800900a2 0x169c0da87bf0a4a 0x104c18b800b0062))) (q (q (w 0xc42ee80070002 0x1c1c00040098c5a 0xf145b38ac08017 0x1c2228b47094a) (w 0x1edc00c81f08063 0xc5c00580310b4e 0x18b400380010826 0x3cca00cc69f0017)) (q (w 0xc785826f144a 0x104c18b803197ce 0x2ac7854051800e 0x14202cc67f17ca) (w 0x1c08980010016 0x2c69e80090032 0x1f0441687d480a3 0x393c13780310ee2)))) (q (q (q (w 0x144018c0030b4e 0x420983170032 0x18b40058009000e 0x21740dc88668013) (w 0x21bc003860b0c12 0x3194534400b8002 0x3e9a00cc0070a4a 0x8cc00d82990c4e)) (q (w 0x104c18b801903e2 0x6600580070002 0x146003861d0bb9 0x1a6003839d0c71) (w 0x1a840e18201038d 0x1ae1e3841511d2 0x429280690a5a 0x6402885dd000e))) (q (q (w 0x39b200cc0010012 0x6600380190f7e 0x39f2028c5670001 0x1a600189091852) (w 0x240058ed900a2 0x1c0008413062e 0x10240d3895680a3 0x104c18b82bb088a)) (q (w 0x240288059014a 0x1c0008413062e 0x149c1e785dc80a3 0x2400c805100b3) (w 0x125c2004051800e 0x37ac1328929137a 0x4c4503866f03ea 0x2b4403ecbab1946))))))) (q (q (q (q (q (q (w 0xc53480450262 0x104c18b81b51db2 0x1d42054c0070002 0x24241f880a9176e) (w 0x420983171db2 0x42a054c003000e 0xec423d8a5f012a 0x13c374870b0842)) (q (w 0x1f40118f6d008a 0xc5c7858e7f144a 0x13e00180070826 0x1ddc41384c71805) (w 0x15f40548031009e 0x1442d381b50032 0x104c18b80091db2 0xc600580070002))) (q (q (w 0xa64022897701c1 0x8cc00d807d092e 0x104c18b80031e1e 0x169c01881f1000e) (w 0x2c76c8051036a 0x104c18b80090032 0x49a018c0070002 0x1a9c25089a51c52)) (q (w 0x1f7402382d90f9e 0x9cc69e40478fbe 0x74402380a50b4e 0xc43b887c10faa) (w 0x2476c800b0032 0x420983170006 0x1c1c1194009800e 0x400481631e16)))) (q (q (q (w 0x256469e40198016 0x1a9c59d849f1cda 0x1f7c6e18a6708ca 0x36400580190ee2) (w 0xa4c1ca81170c5e 0x104c18b80030012 0x313c004c0070002 0x1c0dc40198002)) (q (w 0x11e43786990063 0xc03984550369 0x104c18b82b70032 0x40048707000e) (w 0x13e000862d008e 0x29f472440518f6e 0xa6405281f10466 0xc5c08483ff1bb2))) (q (q (w 0x1c31680030826 0x4004804f00a2 0x56a027c04f0bba 0x22028c5dd0212) (w 0x127a039c00108aa 0x9b459d8e7d12f6 0x2bc23289b70d4e 0x39fc7858a251e1a)) (q (w 0xc03981b50d62 0xc5c00c804f0012 0x2c00380010826 0x104c18b8009056e) (w 0x2932005c0070002 0x1ce2ee804f8212 0x2e00580010012 0x24005862f0111))))) (q (q (q (q (w 0x18cc04f894080fb 0x3c3473f8f0b144a 0x45c14980030d62 0x2240038413062e) (w 0x6400080090016 0x942ee400180fa 0x600580090002 0x1dfa004c0710efd)) (q (w 0x1fc4236400b96ea 0x3d6418183b10116 0x1c29287bf0006 0x1184487800b192e) (w 0xf7431b81b50b4e 0x3e7400386310c6a 0x18c4000400b8002 0x1564486891c8033))) (q (q (w 0x2ac011870b0a86 0x2400181d1000e 0x2c6b683cf0a3e 0x1c00086350226) (w 0xc0c17b40098032 0x2ac5128fc11e1a 0x640048f0b0006 0x32340008f9d0016)) (q (w 0x1c00086350226 0x47ce8635192e 0x20bc1ad88288013 0x1c66a488230eee) (w 0x1bc462f861f1485 0x23c446388ef1252 0x36c4756866f0cd6 0x187c37c8c5e80fb)))) (q (q (q (w 0x222c44d80870046 0x1f46ea88911132 0x1e1203ec003000e 0x1dfc3c9878b00ea) (w 0x47ce800300fa 0x1f3c15c8fc680fb 0x1dc46df87d50fba 0x1f0203ec00300fa)) (q (w 0x64230807d00e2 0xc00481b50b4e 0x18dc00580011f3a 0x18dc00040098002) (w 0x1c63e988f08017 0x3c3c00d84350465 0x240f8800300aa 0x18040008f9d0032))) (q (q (w 0x260048e6d0012 0x1f600385251661 0x19bc353865f0339 0x12fc16b83ad0132) (w 0x2ac47287fb044e 0x185430483030532 0x3c3c00d82331bf6 0x18dc164807d000a)) (q (w 0x1c00480010c62 0x7c4004807d1cda 0x240008f9d00fa 0x17dc0118736810f) (w 0x156418184a10156 0x159c73f8f0d1e16 0x21c00c80031d8a 0x400486350226)))))) (q (q (q (q (q (w 0x21c0038059000e 0x1c1c00440598032 0x1ba422b81308113 0x3c2c51280230606) (w 0xc0448e7f1e1a 0x6d40438009000e 0x11840008f9d0b4e 0x3ad2044c01900b2)) (q (w 0x74430489411ae2 0x3c3c1198071000a 0xc02c81b50112 0x18dc00c80870002) (w 0x1c1c69e40598002 0x2402c8dc0810f 0x182c383882680b3 0x16441c800903e2))) (q (q (w 0x22a004c0011f3a 0x3c2c6fe8303015e 0x2c840da85971e1a 0x1c29283dd18ca) (w 0x128449d85f680b3 0x13a46fe85590606 0x393c73f8f0d1e16 0x1c0c280670c6a)) (q (w 0x2400c80590002 0xb6c4dc8b6c8113 0x196445582990872 0x3502045c0af1146) (w 0x22c2c3836b071e 0x744003810907a2 0x2d4400080031932 0x18d40048109015e)))) (q (q (q (w 0x118400081b500b2 0x22e00480190112 0x11e43a480a5087d 0x1afc37889c3085e) (w 0x1e4c3c5876f0766 0x614045877f0f2a 0x118400081b500b2 0x2408480190112)) (q (w 0x233c18180d68117 0x1642be808b0f0a 0x22423081b50012 0x2435884c50032) (w 0x37f420684648117 0x39fc7868f0b09d2 0x16404481b50116 0x400481850006))) (q (q (w 0x3743dd40598032 0x8cc4688f0f11ca 0x2260028609036a 0x1640448051019d) (w 0x1c00481850032 0x6600086370002 0xada028c0ef00c1 0x47ce80090032)) (q (w 0xfbc0f18bbe8013 0x70c56a81c71146 0x1494000854f020e 0xeac1cd4019800e) (w 0x1c29280190cf6 0x66a00cc0090042 0x228c05088ab099e 0x41c0e18ad50b0e))))) (q (q (q (q (w 0xcd431a854f00ae 0x86c2058fc080b3 0x3ef41f180591a7a 0xa4c00380030032) (w 0x18c419786351f3a 0x400483e11bca 0x37ec0b282328033 0x2400c80619cda)) (q (w 0x34f40b28f0a8033 0xc03e805907c6 0x18d47ce8293000e 0x431883e11bca) (w 0x2403080190012 0xb1200cc0010c6e 0x240ab8059800e 0x5c478540618032))) (q (q (w 0x18c431a817b07c6 0x940c282930006 0x47ce80090032 0x22000c00b00c2) (w 0x42ee8019004a 0x232c1378a0c8003 0x1f3c42f8c710fe2 0x281c02a8dd48013)) (q (w 0x248c52f400b9c4e 0x288c59c88eb1756 0x2fb444d40198fb2 0x8a41798b4e804b) (w 0x227c40582f70a46 0x6405b8bab03ea 0x1fd444a8e3b11b6 0x1c3ec88691446)))) (q (q (q (w 0x13fc2c140198006 0x1c595800080c3 0x1c2c32680408113 0x2eac011866f0dd2) (w 0x32bc42c88651e2a 0x22e05b80070006 0x219204ac0071399 0x26642c886d00ea)) (q (w 0x392c00582bd0be9 0x23bc17e849108fa 0x24a402a81af0852 0x27e05b8da50cde) (w 0x357417b802d08f1 0x109404f81d10766 0x369433789bd0e0a 0xb60da80b70006))) (q (q (w 0x38a428a85450399 0xd601a8142813f 0x1be437889630d9e 0x2a61098a4a8143) (w 0x3a6470881151935 0x226a055c8ff1a22 0x10c05580d500fe 0x2ae0018c771c5a)) (q (w 0x217c46580d511a1 0x1abc378805b0156 0x19ac333871f0d2a 0x2dc58e866d0ce2) (w 0x41c64b817b0006 0x1c3df80b101de 0x2ae04481b50bce 0x26c4017c02f1639))))))))) (q (q (q (q (q (q (q (q (w 0x2dc00380030cd6 0x2bec2cf8514815b 0x10cc62c80af8c4a 0x8c37c80ad0d5e) (w 0x22343f5889b141a 0xbe42168dd51122 0x22c004826f0016 0x15f400380b70032)) (q (w 0x22464b81b50006 0x1c1c31c8ca10156 0x19d421c801c8013 0x32bc43684910017) (w 0x1c3df800310be 0x124404f408b836a 0x13442458514813f 0x1bc4057897509de))) (q (q (w 0x10a421281f50cd6 0x226448280551b4a 0x2ae05b88e10ff2 0x92c1d886e908f1) (w 0x2dc17e8491185a 0x149431680030156 0x24c5d540ab800e 0x2ac48f88cf0fe2)) (q (w 0x1efc00180b70116 0x18b406581b5000e 0x2c3df408b8012 0x6da005c1b5000e) (w 0x1d4400e801f0886 0x22c4148823085e 0x149406581d30d76 0x243168001000e)))) (q (q (q (w 0x1fc402a8024803b 0x16cc1318997195e 0x17242f281bd0af2 0x41c10882cb02f6) (w 0xf4014848901de 0x2d1c1d48983094e 0x400384450182 0x2262012c0030c5a)) (q (w 0xb444d8e51013e 0xc05b8ec50132 0x9940544029836a 0xc1c57d84af0c96) (w 0x28404f82950616 0x352441c80750166 0x20a441b8823105e 0xa43f1882b103e))) (q (q (w 0x13142be8025036a 0x18b400e80030b4a 0x41c3cb401d8012 0x30429f89831682) (w 0x1f7c04f81b5088a 0x1f1439487cf0fba 0x18b40008007003a 0x1522004c7070012)) (q (w 0x1c1528001017e 0x3c9a012c639003b 0x135422d89f5074e 0x167423f858d0476) (w 0xc4428b8d8d043a 0xd5c05f8b1909da 0x24012862d0026 0x792004c001000e))))) (q (q (q (q (w 0x1a82014cdfd000e 0x1c50681c9078e 0xce2016c00304de 0xf1c00f88e90bfe) (w 0xebc5a487cd08c6 0x1140248e7d12c2 0x40018e4f005a 0x1c292806d102a)) (q (w 0x32c0da87bf016e 0x2434f8be7000e 0xf6004869e805b 0x9bc50680a517a5) (w 0x8c78d406d8006 0x29c052851f0762 0x258407d850311f6 0x289473f806d008a))) (q (q (w 0x425980070006 0xa45f380070226 0xa601e802d0012 0x1a5c3268651005d) (w 0x2dc00380030d26 0xbc02d804a805f 0x10c17980ad0d5e 0x9bc3918e27141a)) (q (w 0x289473f8e4f0046 0x2dc00180071bfa 0xf401481b517ce 0x34f401680090afa) (w 0xbf406940298012 0x2dc00380031e1a 0x1efc01e80cb036a 0x2f9c0048029000e)))) (q (q (q (w 0xb60048e4f0012 0xf66f5880b1131 0x1544d88dd505b1 0xbf44b88a070d5e) (w 0x317a01ec26f007a 0x156407c406d8992 0x132405683468117 0x38ec0da81250262)) (q (w 0x22ec465880711d6 0x44c41988fd1df2 0x24e00180070fb2 0x25c4512808b1cfd) (w 0x1c0018f0d05fa 0xb40498be70d3e 0x9601280090052 0x15400540298c5a))) (q (q (w 0x37f47868fc10922 0xa401280090006 0x32c0da80b7036a 0x1aa005c00917ce) (w 0x1494296800b0ac6 0x2e0128009000e 0x33e40e3859d0a25 0x129c1d483ae805b)) (q (w 0x50a035c0070002 0x19bc388825500a2 0x155c56486b30d26 0xa3c035859b0b66) (w 0xbdc05280551cfe 0xbf45238e7d000e 0x77a028c003144a 0xc2cd85b306a2)))))) (q (q (q (q (q (w 0x33e401681c300d6 0xbdc73e80a500a2 0x28947e08a4700aa 0xc78682fd000e) (w 0x39fc03a8fc0805b 0x6d405b8dfd1e1a 0xc34f8be7005a 0xa400580250012)) (q (w 0x1141d8860e805b 0x203c4b08b6307da 0x1a405285030b36 0x1c000800305fa) (w 0x28945f38e7f1e1a 0x94004869f0006 0x9601680290016 0x27c37c806d1181))) (q (q (w 0x2dc17e80231eda 0x39fc5f380070006 0xc6fe8a251e1a 0x2c01281b50d3e) (w 0x2469e80290012 0x363410e80628017 0x1e418d83110932 0x2c00380090002)) (q (w 0x62005c62f0013 0x9605b8003007a 0x122425e8abd08f1 0x2ab40d18b2101d6) (w 0x1c2928001041a 0x26f442c80cb036a 0x21641788da50cde 0xc40f80b7011a)))) (q (q (q (w 0x1c1c00580cb036a 0x201a014c0090c66 0x23417e8e5100fe 0x35ea016c00b016e) (w 0x7241088d670376 0x9bc1b189ed1496 0x8c44198d490f3a 0x1c1c014802d1072)) (q (w 0x149406581b50c66 0x2c00480070006 0x400385928053 0x2eac4918d5c805b) (w 0x21a42ac802d036a 0x18cc001881f10ca 0x21b40048859195e 0x29a400180290016))) (q (q (w 0x9201ec007062a 0x19ac01a40258c66 0x26842ca86af0dae 0x2fec1b1826f01aa) (w 0x20bc6a488230f3a 0x1f8c41588390462 0x1c1c2628003004a 0xa401e802d036a)) (q (w 0x9600580090afa 0x1546db40298d3e 0x28947868fc105fa 0x1c00186330226) (w 0x3f0402a806e806b 0xd40da8a251e1a 0x1c012839d0006 0x2f9c014800b0012))))) (q (q (q (q (w 0xbf46f54035804a 0x36da01eca07141a 0x1247868a2505fa 0xc0898c291cfa) (w 0xd43198007073a 0x2400580250052 0x40d18aca80a3 0xf40248e7c80c7)) (q (w 0xe740018063081e 0x940148035000e 0x6d405b80090016 0x2f9c004863300a2) (w 0x9bc104400b804a 0x6d431980190bbe 0x18bc39487dd005a 0x242be87070fbe))) (q (q (w 0x1efc3ea81d10f8a 0xc00587c1000e 0x1422005c00b1a7a 0x3c5434f84ad0186) (w 0x90c718886d106a 0x147c2a3821d08fe 0xc6c18883c31b1a 0x1c14357807905e2)) (q (w 0x402f866f0cd6 0x1c18b84130c66 0x281200cc01d0026 0x36fc0e482f105d6) (w 0x2fc3e5835505d2 0x104c1528001005a 0xc1378097062e 0x18cc3ec87dd0ab2)))) (q (q (q (w 0x34f400987d5000e 0x2c00e80190f8a 0x41c05840098012 0x1c11c869f0017) (w 0x8b2009c62d0012 0xebc5d3802b002a 0x408380611146 0x1494644823902ae)) (q (w 0x1c004802103a6 0x4e009869f002b 0x664de87050081 0x76004804706b9) (w 0x74012c62d0109 0xc4643401d8012 0x84459740298d3e 0x254c12a8df31636))) (q (q (w 0x1ba437286530da6 0xa4c173800d195e 0xc004811703a2 0xe400e8029008e) (w 0x36004885f0026 0x5ac11c800b1bf9 0x18b40038009001a 0x2c00a8dfc8017)) (q (w 0x2e004800d02d6 0x94c349864d0031 0xa4c78387f10766 0x2ee464440138006) (w 0x4c6fe80158012 0x45c14980b704de 0xe4006816b18e2 0x9400180090016))))))) (q (q (q (q (q (q (w 0x123408040138012 0x95423c847b006e 0x1fc41d98df31ee6 0x37f430580151e0e) (w 0x1a5436986511676 0x247c6fa86a50d4e 0xe463880130e4e 0x2dc006816b0016)) (q (w 0x1c11c81110006 0x240138293022e 0x1f3c00a80da8017 0x360058d3d0016) (w 0xc0e8806504a9 0x147c2e540138532 0x2d0c58d85cf0872 0x24a44de87050bea))) (q (q (w 0x17d200cc0070006 0x1c0c14e872d0bb2 0x42c2548b1b0d3a 0x4a00ec0070006) (w 0x64349801d00a6 0x263c16c8299011e 0x547838dbf016a 0x8e42be84c5020e)) (q (w 0x7443e287bd004e 0x45c00387bf0faa 0x1c9c24887290006 0x1f3c0048293001a) (w 0x2e0058d3d0016 0x7fa006c0bf0001 0x341aa82e90542 0x1c1528591043a)))) (q (q (q (w 0x18bc005400d8002 0x1c0048239001a 0x55c030819e8027 0x8e4000800d0016) (w 0x39fa00ac0070012 0x2c00a8019873a 0x240038239001a 0x393c17e8faa803b)) (q (w 0xa4c05b83b31e1a 0xc34f801d1f82 0x2c3198013002a 0x1c11c800d022e) (w 0x1c00c401d8012 0x2b2402289ca8033 0x393c2ac808104de 0x1c3198f0d1cfa))) (q (q (w 0x6400181d10002 0x5434f8167003a 0x55c006800b022e 0x4c00380090472) (w 0xbac04385de802b 0x1f740e8826f0ab2 0x1f543ef87290fb2 0x4c00a87c50f7e)) (q (w 0x3408b800b0c66 0xc00480210472 0x2e3db8009800e 0x1c192842b0225) (w 0x10dc163400d8002 0x15fc39183d28027 0x16ac01d82f30456 0x9bc05b8ca31342))))) (q (q (q (q (w 0x182447287fb0c4e 0x392414c85890026 0xc29e85e70036 0x18b46fd800d036a) (w 0x2c740788364801b 0x31642aa82150c12 0x16c4b4804b0ca2 0xbc35380430d5e)) (q (w 0x283416d8723015a 0x2240da80b70046 0x9bc62682f905e6 0x1c4724829903a2) (w 0x3400180070036 0x2e004800b0c5a 0x2e005800903e1 0x39b400580090bb9))) (q (q (w 0x9bc571400b8012 0x6c72482fd0532 0x304051400d9e1e 0x3c3a009c0070002) (w 0x108430040158252 0x38402280550762 0x2dc24880151946 0x37ec14c8013036a)) (q (w 0x240018f0f0036 0x4e00481f10016 0x384651897d1135 0x124414c8075013e) (w 0x6c6fd8071002a 0xc3db80b71e1e 0x1c1e781b503e2 0x2c00980090a4e)))) (q (q (q (w 0x7e2005c0090bba 0x1cb472585f5079a 0x3844d8826f04ca 0xc16b8ae314fe) (w 0x39b2009c4910a7a 0x3b72005c00b0012 0x2e00580198012 0x39b400580090d01)) (q (w 0xb42ee400b8012 0x2dc319800c803b 0xc317801d036a 0x243db81f10016) (w 0x96317800a803b 0x76004801d1cd9 0x4dc1a282370445 0x89c3598f7106a6))) (q (q (w 0x5472487b71e1e 0x13ec08380070006 0x8e43198157022e 0x240058007003a) (w 0x2c003802503f6 0x741498117016e 0x15640df81c4804b 0x15c400a8f0f0872)) (q (w 0x39242ee80710c5e 0x1c11c86330012 0x45c05b800b02ae 0x39b4012801d0526) (w 0x2c2004c0190012 0x3a0a005c62d0212 0x37f472780590312 0x24000862d0016)))))) (q (q (q (q (q (w 0x42405c8dd88017 0x10dc76540198bba 0x392466b801d9bf6 0x2c31680090002) (w 0x34405e823e8017 0x2400080070c72 0x1c05e84c2804b 0x269c3ff40278002)) (q (w 0x6242178eca8053 0x1fec00980a5029e 0x42401381b5013e 0x647878601002a) (w 0x37ec0f885dd0f6e 0x2c012801b0532 0xfa009c0090002 0x24095860919ae))) (q (q (w 0x4c00580250002 0x4e66b80008017 0x6661d80158012 0x54012ce831bf9) (w 0x1c1c72780190e0e 0x60479a40278032 0x9c2ee402b8002 0x7600e8e48804f)) (q (w 0x24013804f0031 0x1ffc02689ae8033 0x9b47868fc1144a 0xadc66380279cfa) (w 0x1c316800300ce 0x2c00c80150012 0x1dac2f1809e805b 0x278435e40318ebe)))) (q (q (q (w 0x9b40bd8ec506c6 0x18b40018cc70062 0x2c0168ae5036a 0x35040c08019002a) (w 0xb600480010212 0xb415b80270d3d 0x5400c80090c5a 0x11c005c00b0006)) (q (w 0x317c0148838805b 0xac04d84e90c16 0x3c346fe826d0922 0x18b400a80031cfa) (w 0x115435881b5005a 0x1cc004800b0032 0x5d2005c0090016 0x2400a800b00ee))) (q (q (w 0x660878f388017 0xa6000818d00b1 0x1412015c62f0015 0x240058001031a) (w 0xb40138be6805b 0xc0008019002a 0x2400580290056 0x7c200ac00b0c66)) (q (w 0x4240a780a5001a 0xac00a818d0006 0x4004800b0032 0x18cc003800b03f6) (w 0x9bc570400d8016 0x7c478781d10532 0x18bc038801b1c92 0x2400080030032))))) (q (q (q (q (w 0x18cc00680150016 0x2c0c68f350016 0x522006c0010012 0x2e42c540158296) (w 0x400c802d002a 0x24005800d0026 0x2272005c00b0c66 0x182c45888bf013e)) (q (w 0x37c5c68097198e 0x335c6758bc702ea 0x40c178853b0a82 0xba42a484130212) (w 0xa9405d83170a2e 0x400380090016 0x3ac1c880828013 0x18d410680010342))) (q (q (w 0x319461d8009000e 0x32c31881d31642 0x1c00486350a4a 0x3631880088017) (w 0x2c00486350f71 0x235471f8b5e8017 0x111404a8b67003e 0x400481a1000e)) (q (w 0x3ac1ef8572802b 0x4008800f041e 0x14cc0e3828d0106 0x400481a1003e) (w 0x1c1ac83d1001f 0x24ac5f840118012 0xcf476282f10532 0x6841a684b9043a)))) (q (q (q (w 0x247ce81b50002 0x224401789688033 0x98c4cb80551a92 0xa1c22783970422) (w 0xc0038533001e 0x247ce80010342 0x4407781b50032 0x3284005800d002a)) (q (w 0x329a00ac0090c6a 0x41c0bd8ec502be 0x54005800d0022 0x18d43dc80090c6a) (w 0x2431a8c3b0012 0x2c0488fc08017 0x30ec00980090c6a 0x72a005c0090c6a))) (q (q (w 0x460058001000e 0x2a009c5d70015 0xbc425c40158e0e 0x124400787370bee) (w 0x231405b85590046 0x1c472481f11e1e 0x3e7400380031cda 0x6d400080090342)) (q (w 0x4c00a8011001a 0x12008c0151bf6 0x240088015083e 0x7c02e8b3c800b) (w 0xc640e182231546 0xc19a854f00ae 0x400481a1000e 0x160058015000a)))))))) (q (q (w 0x14005807d0bb9 0x4e614800a8023 0x393c2ac8f170a85 0xc73f8a251e1a) (w 0x3400880091f3a 0x6600981b5000a 0xa241b6823700f5 0x7c02e810d001e)) (w 0x6428f84150386 0x684005800709d2 0x340098dfd0002 0x6600280110012))))
set_option maxRecDepth 65536 in
private def delta4 : List (Nat × Nat) := [(0,152),(1,46),(2,1080987070569365649),(3,115),(4,192),(5,1835214),(6,249),(7,9150666050926424719505),(8,1080990919195607185),(9,15034146961),(10,15772418267),(12,8855446048569004531744),(14,131957100642448),(16,1761313),(18,123159933223025),(25,113812406788249),(189,1277980),(225,12148170866),(227,12081004712),(292,1053945678844493871),(384,1058470720894754958),(396,869298093518168209),(410,12953559197),(522,1017933376915914866),(551,106115020177522),(665,106115288629401),(1694,14631026718),(1790,15034171488),(1831,16107913328),(1880,58337054090517622958440584)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : fits4 (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).1 delta4 = true := by rfl
set_option maxRecDepth 65536 in
private def bank4 : Store4 := carry4 6 s2574519 delta4
set_option maxRecDepth 65536 in
private def prog5 : Prog := (q (q (q (w 0x161c07180170845 0x113c04e84150492 0x3ac400785330386 0x6419a801f00ba) (w 0x1c00180110026 0x400481a10016 0x34f2006c005001a 0x340bd8dfd02be)) (q (w 0xc04124400f800a 0x71c0e1844f082a 0xc6400f805d1d62 0x34010800f066a) (w 0x1c00181a1000a 0xe00580090002 0x393a002c015003a 0x18d40028003004a))) (w 0x400580330012 0x486370012 0x0 0x0))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready5 : (runProg 6 (evenMask 217) (bank4,get4 bank4 0) prog5).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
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
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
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
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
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
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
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
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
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
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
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
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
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
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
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
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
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
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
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
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2282 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2286 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2295 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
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
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2709 := (m.upC 52 0 [53, 60, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2918 := (m.upC 56 0 [57, 60, 40] (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2931 := (m.upC 56 0 [60, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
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
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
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
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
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
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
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
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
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
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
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
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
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
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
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
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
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
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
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
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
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
  intro h40 h59 h61 h67 h69 h95 h126 h128
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u67 := posOk (f:=f) (i:=67) ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mpr h67)
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u73 := (R u67 (R u65 Z25 65) 67)
  have u81 := (R u67 (R u65 Z26 65) 67)
  have u97 := (R u67 (R u65 Z27 65) 67)
  have u3 := (R u67 Z88 67)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u104 := (R u40 Z2011 40)
  have u125 := (R u61 Z3124 61)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u55 := (R u63 (R u61 Z3238 61) 63)
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u31 := (R u63 (R u61 Z3240 61) 63)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2574519 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),Z4019,(R u1 Z12 1),(R u1 Z12 1)⟩,(R u82 Z1000 82),(R u40 (R u34 Z1917 34) 40),(R u128 Z3116 128)⟩,⟨⟨(R Z403 u104 104),Z4097,(R Z403 u104 104),(R Z403 u104 104)⟩,Z1215,(R Z2218 u111 111),Z3496⟩,⟨⟨Z643,Z4165,Z643,Z643⟩,Z1403,Z2368,Z3774⟩,⟨Z804,(R (R Z1628 u31 31) u64 64),Z2732,Z3929⟩⟩,⟨⟨⟨(R u67 Z173 67),Z4036,(R u67 Z173 67),(R u67 Z173 67)⟩,(R (R Z1070 u69 69) u81 81),(R (R (R Z2009 u104 104) u111 111) u119 119),(R u61 Z3184 61)⟩,⟨⟨(R (R Z509 u66 66) u73 73),Z4116,(R (R Z509 u66 66) u73 73),(R (R Z509 u66 66) u73 73)⟩,Z1265,Z2242,Z3572⟩,⟨Z704,Z1432,Z2511,Z3830⟩,⟨Z820,(R u34 Z1720 34),(R Z2801 u126 126),Z3946⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z4054,(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,(R u82 Z1119 82),Z2093,Z3321⟩,⟨⟨(R u67 Z547 67),(R Z4132 u126 126),(R u67 Z547 67),(R u67 Z547 67)⟩,(R u82 Z1319 82),Z2270,Z3637⟩,⟨(R (R Z747 u31 31) u47 47),(R u61 Z1467 61),(R (R Z2615 u55 55) u59 59),Z3874⟩,⟨(R u82 Z910 82),(R u67 Z1782 67),Z2932,Z3964⟩⟩,⟨⟨⟨Z335,Z4071,Z335,Z335⟩,(R (R Z1181 u95 95) u119 119),(R u98 Z2151 98),Z3439⟩,⟨⟨Z611,Z4149,Z611,Z611⟩,Z1375,Z2330,Z3716⟩,⟨Z782,Z1515,Z2670,Z3911⟩,⟨Z952,(R u98 Z1840 98),Z2995,Z3981⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z116 65) 67),Z4024,(R u67 (R u65 Z116 65) 67),(R u67 (R u65 Z116 65) 67)⟩,(R u82 Z1010 82),(R u98 Z1938 98),(R u63 (R u61 Z3126 61) 63)⟩,⟨⟨(R u1 Z411 1),Z4104,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1222,Z2223,Z3517⟩,⟨Z660,Z1411,(R Z2379 u126 126),Z3791⟩,⟨Z808,(R Z1632 u64 64),(R (R Z2747 u119 119) u125 125),Z3933⟩⟩,⟨⟨⟨Z184,Z4041,Z184,Z184⟩,(R u18 Z1077 18),(R u40 Z2016 40),Z3196⟩,⟨⟨Z515,Z4120,Z515,Z515⟩,(R (R Z1285 u73 73) u81 81),Z2254,Z3579⟩,⟨Z711,Z1440,(R (R Z2538 u81 81) u97 97),Z3848⟩,⟨Z829,(R u98 Z1737 98),(R (R Z2881 u55 55) u64 64),Z3951⟩⟩,⟨⟨⟨Z308,Z4058,Z308,Z308⟩,Z1129,(R (R Z2114 u73 73) u97 97),Z3327⟩,⟨⟨Z557,Z4136,Z557,Z557⟩,(R u82 Z1328 82),(R u61 Z2286 61),Z3644⟩,⟨Z751,Z1490,Z2623,Z3895⟩,⟨Z917,(R u67 Z1792 67),(R (R Z2961 u123 123) u125 125),Z3969⟩⟩,⟨⟨⟨(R u67 Z345 67),Z4075,(R u67 Z345 67),(R u67 Z345 67)⟩,Z1187,(R u98 Z2158 98),Z3458⟩,⟨⟨Z615,Z4153,Z615,Z615⟩,(R (R Z1390 u95 95) u123 123),Z2339,Z3724⟩,⟨Z786,Z1528,Z2679,Z3915⟩,⟨(R u67 Z962 67),Z1877,Z3085,Z3989⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z126 65) 67),Z4028,(R u67 (R u65 Z126 65) 67),(R u67 (R u65 Z126 65) 67)⟩,Z1023,(R Z1955 u104 104),(R u63 (R u61 Z3136 61) 63)⟩,⟨⟨(R u1 Z421 1),Z4108,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1228,Z2229,Z3536⟩,⟨Z671,Z1423,(R u40 Z2446 40),Z3799⟩,⟨Z812,(R u128 Z1650 128),Z2753,Z3937⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4045,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u18 Z1088 18),(R u40 Z2021 40),(R u128 (R u127 Z3297 127) 128)⟩,⟨⟨Z524,Z4124,Z524,Z524⟩,(R u18 Z1293 18),Z2258,Z3615⟩,⟨Z718,Z1445,(R u34 (R u18 Z2560 18) 34),Z3861⟩,⟨(R u18 (R u1 Z840 1) 18),Z1746,(R u128 Z2903 128),Z3955⟩⟩,⟨⟨⟨Z315,Z4062,Z315,Z315⟩,(R (R Z1153 u31 31) u55 55),(R u34 Z2122 34),Z3337⟩,⟨⟨Z588,(R Z4140 u126 126),Z588,Z588⟩,(R u82 Z1334 82),Z2309,Z3683⟩,⟨(R (R Z774 u95 95) u111 111),(R (R Z1499 u95 95) u125 125),(R (R Z2642 u119 119) u123 123),Z3901⟩,⟨Z935,(R u40 (R u34 Z1810 34) 40),Z2966,Z3973⟩⟩,⟨⟨⟨(R u40 Z373 40),Z4079,(R u40 Z373 40),(R u40 Z373 40)⟩,Z1192,Z2170,Z3464⟩,⟨⟨Z619,(R Z4157 u126 126),Z619,Z619⟩,Z1394,Z2344,Z3758⟩,⟨Z790,Z1538,Z2692,Z3919⟩,⟨(R u18 Z971 18),Z1892,(R (R Z3092 u59 59) u64 64),Z3999⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z130 65) 67),Z4032,(R u67 (R u65 Z130 65) 67),(R u67 (R u65 Z130 65) 67)⟩,Z1051,(R (R Z1984 u47 47) u55 55),(R u63 (R u61 Z3140 61) 63)⟩,⟨⟨Z471,Z4112,Z471,Z471⟩,Z1235,Z2235,Z3543⟩,⟨Z698,Z1427,(R u128 Z2477 128),Z3823⟩,⟨Z816,(R u34 (R u1 Z1663 1) 34),Z2778,Z3941⟩⟩,⟨⟨⟨Z287,(R Z4049 u126 126),Z287,Z287⟩,(R u82 Z1109 82),Z2064,(R u128 (R Z3316 u126 126) 128)⟩,⟨⟨(R u67 Z543 67),Z4128,(R u67 Z543 67),(R u67 Z543 67)⟩,(R u18 Z1303 18),Z2265,Z3619⟩,⟨Z723,(R u61 Z1456 61),(R u98 (R u82 Z2586 82) 98),Z3865⟩,⟨(R u18 (R Z900 u2 2) 18),Z1778,(R u61 Z2919 61),Z3959⟩⟩,⟨⟨⟨(R u67 Z331 67),Z4067,(R u67 Z331 67),(R u67 Z331 67)⟩,(R Z1176 u95 95),(R u34 Z2132 34),Z3385⟩,⟨⟨Z605,Z4144,Z605,Z605⟩,(R (R Z1366 u31 31) u59 59),(R (R Z2325 u111 111) u125 125),Z3697⟩,⟨Z778,Z1510,Z2652,Z3906⟩,⟨Z948,(R u98 Z1827 98),Z2978,Z3977⟩⟩,⟨⟨⟨Z391,Z4087,Z391,Z391⟩,Z1211,(R (R Z2195 u47 47) u59 59),Z3489⟩,⟨⟨Z630,(R Z4161 u126 126),Z630,Z630⟩,Z1399,Z2357,Z3764⟩,⟨Z794,(R Z1552 u126 126),Z2697,Z3924⟩,⟨(R u18 Z983 18),(R (R Z1904 u69 69) u97 97),(R u128 Z3110 128),Z4013⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z4020,(R u1 Z14 1),(R u1 Z14 1)⟩,(R u82 Z1007 82),(R u40 (R u34 Z1918 34) 40),Z3117⟩,⟨⟨(R Z404 u104 104),Z4099,(R Z404 u104 104),(R Z404 u104 104)⟩,Z1216,(R (R Z2219 u111 111) u123 123),Z3498⟩,⟨⟨Z647,(R Z4166 u126 126),Z647,Z647⟩,Z1404,Z2370,Z3784⟩,⟨Z805,(R (R Z1629 u31 31) u64 64),Z2733,Z3930⟩⟩,⟨⟨⟨(R u67 Z174 67),Z4038,(R u67 Z174 67),(R u67 Z174 67)⟩,(R (R Z1072 u69 69) u81 81),(R (R Z2010 u111 111) u119 119),(R u61 Z3186 61)⟩,⟨⟨(R (R Z510 u66 66) u73 73),Z4117,(R (R Z510 u66 66) u73 73),(R (R Z510 u66 66) u73 73)⟩,Z1268,Z2250,Z3575⟩,⟨Z705,Z1436,Z2513,Z3832⟩,⟨Z821,(R u34 (R Z1729 u2 2) 34),(R Z2805 u126 126),Z3947⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z4055,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,(R u82 Z1120 82),Z2096,Z3323⟩,⟨⟨Z548,Z4133,Z548,Z548⟩,(R u82 Z1322 82),Z2275,Z3639⟩,⟨(R (R Z748 u31 31) u47 47),Z1478,(R (R Z2616 u55 55) u59 59),Z3875⟩,⟨(R u82 Z912 82),Z1789,Z2958,Z3965⟩⟩,⟨⟨⟨Z336,Z4072,Z336,Z336⟩,Z1182,(R u98 Z2152 98),Z3445⟩,⟨⟨Z612,Z4150,Z612,Z612⟩,Z1381,Z2331,Z3719⟩,⟨Z783,Z1516,Z2671,Z3912⟩,⟨(R u67 Z953 67),(R u98 Z1841 98),Z3001,Z3983⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z117 65) 67),Z4025,(R u67 (R u65 Z117 65) 67),(R u67 (R u65 Z117 65) 67)⟩,(R u82 Z1011 82),(R u98 Z1948 98),(R u63 (R u61 Z3127 61) 63)⟩,⟨⟨(R u1 Z414 1),Z4105,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1224,Z2224,Z3521⟩,⟨(R (R Z665 u69 69) u73 73),Z1412,(R Z2380 u126 126),Z3792⟩,⟨Z809,(R u128 Z1645 128),(R (R Z2748 u119 119) u125 125),Z3934⟩⟩,⟨⟨⟨Z185,Z4042,Z185,Z185⟩,(R u18 Z1081 18),(R u40 Z2017 40),(R Z3203 u64 64)⟩,⟨⟨Z518,Z4121,Z518,Z518⟩,(R (R Z1286 u73 73) u81 81),Z2255,Z3602⟩,⟨Z714,Z1442,(R (R Z2539 u81 81) u97 97),Z3854⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1739 98),(R u128 Z2896 128),Z3952⟩⟩,⟨⟨⟨Z309,Z4059,Z309,Z309⟩,Z1135,(R (R Z2115 u73 73) u97 97),Z3328⟩,⟨⟨(R u67 Z558 67),Z4137,(R u67 Z558 67),(R u67 Z558 67)⟩,(R u82 Z1329 82),(R u61 Z2295 61),Z3665⟩,⟨(R Z771 u95 95),(R (R Z1495 u95 95) u125 125),Z2624,Z3896⟩,⟨Z922,Z1799,(R Z2963 u125 125),Z3970⟩⟩,⟨⟨⟨Z346,Z4076,Z346,Z346⟩,Z1189,(R u98 Z2160 98),Z3460⟩,⟨⟨Z616,Z4154,Z616,Z616⟩,(R Z1391 u123 123),Z2341,Z3733⟩,⟨Z787,Z1529,Z2680,Z3916⟩,⟨(R u67 Z963 67),Z1880,Z3086,Z3993⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z127 65) 67),Z4029,(R u67 (R u65 Z127 65) 67),(R u67 (R u65 Z127 65) 67)⟩,Z1026,Z1958,(R u63 (R u61 Z3137 61) 63)⟩,⟨⟨(R u1 Z423 1),Z4109,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1230,Z2230,Z3539⟩,⟨Z690,Z1424,(R u40 Z2453 40),Z3800⟩,⟨Z813,(R u128 Z1651 128),Z2767,Z3938⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4046,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u82 Z1103 82),(R u40 Z2025 40),(R u128 (R u127 Z3298 127) 128)⟩,⟨⟨Z525,Z4125,Z525,Z525⟩,(R u18 Z1297 18),Z2259,Z3616⟩,⟨Z719,Z1446,(R u34 (R u18 Z2561 18) 34),Z3862⟩,⟨(R u18 Z890 18),Z1763,(R (R Z2908 u104 104) u119 119),Z3956⟩⟩,⟨⟨⟨Z316,Z4063,Z316,Z316⟩,(R (R Z1154 u31 31) u55 55),(R u34 Z2125 34),Z3339⟩,⟨⟨Z590,Z4141,Z590,Z590⟩,Z1341,Z2311,Z3684⟩,⟨(R (R Z775 u95 95) u111 111),Z1500,(R (R Z2645 u119 119) u123 123),Z3902⟩,⟨(R Z938 u3 3),(R u40 (R u34 Z1811 34) 40),Z2968,Z3974⟩⟩,⟨⟨⟨Z374,Z4081,Z374,Z374⟩,Z1200,Z2174,Z3465⟩,⟨⟨Z620,Z4158,Z620,Z620⟩,Z1395,Z2345,Z3760⟩,⟨Z791,Z1540,Z2694,Z3920⟩,⟨(R u18 Z972 18),(R (R Z1900 u69 69) u97 97),(R (R Z3093 u59 59) u64 64),Z4007⟩⟩⟩,⟨⟨⟨⟨(R u67 Z139 67),(R Z4033 u126 126),(R u67 Z139 67),(R u67 Z139 67)⟩,Z1053,(R (R (R Z2005 u104 104) u111 111) u119 119),(R u61 Z3149 61)⟩,⟨⟨Z472,(R Z4113 u126 126),Z472,Z472⟩,Z1239,Z2236,Z3559⟩,⟨Z700,Z1428,(R u128 Z2480 128),Z3826⟩,⟨Z817,(R u34 (R u1 Z1666 1) 34),Z2782,Z3943⟩⟩,⟨⟨⟨Z288,Z4050,Z288,Z288⟩,(R u82 Z1113 82),Z2067,Z3317⟩,⟨⟨Z544,Z4129,Z544,Z544⟩,(R u18 Z1305 18),Z2266,Z3620⟩,⟨Z724,(R u61 Z1457 61),(R u98 (R u82 Z2587 82) 98),Z3866⟩,⟨(R u82 Z906 82),(R u67 Z1779 67),Z2922,(R Z3960 u126 126)⟩⟩,⟨⟨⟨(R u67 Z332 67),Z4068,(R u67 Z332 67),(R u67 Z332 67)⟩,(R (R Z1177 u95 95) u119 119),(R u34 Z2134 34),Z3395⟩,⟨⟨Z606,Z4145,Z606,Z606⟩,(R (R Z1367 u31 31) u59 59),(R (R Z2326 u111 111) u125 125),Z3703⟩,⟨Z779,Z1512,Z2655,Z3907⟩,⟨(R u67 Z949 67),(R u98 Z1828 98),Z2981,Z3978⟩⟩,⟨⟨⟨Z400,Z4091,Z400,Z400⟩,Z1212,(R (R Z2196 u47 47) u59 59),Z3491⟩,⟨⟨Z632,Z4162,Z632,Z632⟩,Z1400,Z2359,Z3765⟩,⟨Z795,Z1606,Z2699,Z3925⟩,⟨(R u18 Z985 18),Z1905,Z3111,(R Z4015 u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u3 3),Z4022,(R (R (R u1 Z18 1) u2 2) u3 3),(R (R (R u1 Z18 1) u2 2) u3 3)⟩,(R u82 Z1008 82),(R u98 Z1936 98),(R Z3121 u123 123)⟩,⟨⟨(R Z405 u104 104),(R Z4101 u126 126),(R Z405 u104 104),(R Z405 u104 104)⟩,Z1217,(R (R Z2221 u111 111) u123 123),Z3500⟩,⟨⟨Z648,(R Z4167 u126 126),Z648,Z648⟩,Z1406,(R Z2376 u126 126),Z3787⟩,⟨Z806,(R (R Z1630 u31 31) u64 64),Z2736,Z3931⟩⟩,⟨⟨⟨(R u67 Z175 67),Z4039,(R u67 Z175 67),(R u67 Z175 67)⟩,(R (R Z1074 u69 69) u81 81),(R u40 Z2013 40),(R u61 Z3187 61)⟩,⟨⟨Z512,Z4118,Z512,Z512⟩,Z1274,Z2252,Z3577⟩,⟨Z706,Z1437,Z2525,Z3842⟩,⟨Z823,(R u98 Z1735 98),Z2859,Z3949⟩⟩,⟨⟨⟨Z300,Z4056,Z300,Z300⟩,(R u82 Z1121 82),Z2102,Z3324⟩,⟨⟨(R u67 Z555 67),Z4134,(R u67 Z555 67),(R u67 Z555 67)⟩,(R u82 Z1323 82),Z2276,Z3641⟩,⟨(R (R Z749 u31 31) u47 47),Z1479,(R (R Z2619 u55 55) u59 59),Z3878⟩,⟨(R u82 Z914 82),(R u67 Z1790 67),(R (R Z2959 u123 123) u125 125),Z3966⟩⟩,⟨⟨⟨(R u67 Z343 67),Z4073,(R u67 Z343 67),(R u67 Z343 67)⟩,Z1184,(R u98 Z2154 98),Z3449⟩,⟨⟨Z613,(R Z4151 u126 126),Z613,Z613⟩,(R Z1388 u95 95),Z2332,Z3721⟩,⟨Z784,Z1525,Z2673,Z3913⟩,⟨(R u67 Z960 67),(R Z1850 u104 104),(R Z3017 u126 126),Z3985⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z118 65) 67),Z4026,(R u67 (R u65 Z118 65) 67),(R u67 (R u65 Z118 65) 67)⟩,(R u82 Z1012 82),(R u98 Z1949 98),(R u63 (R u61 Z3128 61) 63)⟩,⟨⟨(R u1 Z417 1),Z4106,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1225,Z2226,Z3524⟩,⟨(R (R Z666 u69 69) u73 73),Z1413,(R Z2381 u126 126),Z3793⟩,⟨Z810,(R u128 Z1647 128),(R (R Z2750 u119 119) u125 125),Z3935⟩⟩,⟨⟨⟨Z186,Z4043,Z186,Z186⟩,(R u18 Z1082 18),(R u40 Z2019 40),(R u128 (R u127 Z3295 127) 128)⟩,⟨⟨Z519,Z4122,Z519,Z519⟩,Z1288,Z2256,Z3613⟩,⟨Z715,Z1443,(R u34 (R u18 Z2551 18) 34),Z3858⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1740 98),Z2898,Z3953⟩⟩,⟨⟨⟨Z310,Z4060,Z310,Z310⟩,(R Z1150 u31 31),Z2117,Z3333⟩,⟨⟨Z565,Z4138,Z565,Z565⟩,(R u82 Z1331 82),(R Z2298 u47 47),Z3670⟩,⟨(R Z772 u111 111),(R (R Z1496 u95 95) u125 125),Z2630,Z3897⟩,⟨Z924,(R u40 (R u34 Z1800 34) 40),(R (R Z2964 u123 123) u125 125),Z3971⟩⟩,⟨⟨⟨Z353,Z4077,Z353,Z353⟩,Z1190,(R u98 Z2161 98),Z3462⟩,⟨⟨Z617,Z4155,Z617,Z617⟩,(R (R Z1392 u95 95) u123 123),Z2342,Z3745⟩,⟨Z788,Z1532,Z2681,(R Z3917 u126 126)⟩,⟨(R Z965 u81 81),Z1881,Z3087,Z3995⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z128 65) 67),Z4030,(R u67 (R u65 Z128 65) 67),(R u67 (R u65 Z128 65) 67)⟩,Z1027,(R u40 Z1965 40),(R u63 (R u61 Z3138 61) 63)⟩,⟨⟨(R u1 Z424 1),Z4110,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1231,Z2231,Z3540⟩,⟨Z694,Z1425,(R (R Z2458 u47 47) u64 64),Z3813⟩,⟨Z814,(R u128 Z1652 128),Z2768,(R Z3939 u126 126)⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4047,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u82 Z1107 82),(R u40 Z2028 40),(R u128 (R u127 Z3299 127) 128)⟩,⟨⟨Z528,Z4126,Z528,Z528⟩,(R u18 Z1299 18),Z2261,Z3617⟩,⟨Z720,Z1447,(R u98 (R u82 Z2577 82) 98),Z3863⟩,⟨(R u18 Z891 18),(R Z1769 u3 3),Z2912,Z3957⟩⟩,⟨⟨⟨Z320,(R Z4064 u126 126),Z320,Z320⟩,(R (R Z1155 u31 31) u55 55),(R u34 Z2126 34),Z3341⟩,⟨⟨Z593,Z4142,Z593,Z593⟩,(R (R Z1363 u31 31) u59 59),Z2320,Z3686⟩,⟨(R (R Z776 u95 95) u111 111),Z1503,(R (R Z2646 u119 119) u123 123),Z3903⟩,⟨(R Z940 u3 3),(R u34 Z1813 34),Z2969,Z3975⟩⟩,⟨⟨⟨Z382,Z4083,Z382,Z382⟩,Z1202,(R (R Z2191 u47 47) u59 59),Z3467⟩,⟨⟨Z621,Z4159,Z621,Z621⟩,Z1397,Z2354,Z3762⟩,⟨Z792,(R Z1548 u126 126),Z2695,Z3922⟩,⟨(R u18 Z981 18),(R (R Z1901 u69 69) u97 97),(R (R Z3094 u59 59) u64 64),Z4009⟩⟩⟩,⟨⟨⟨⟨(R (R Z165 u2 2) u3 3),Z4034,(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,Z1058,(R (R Z2006 u104 104) u111 111),(R u61 Z3182 61)⟩,⟨⟨Z497,Z4114,Z497,Z497⟩,Z1260,Z2240,Z3560⟩,⟨Z702,Z1429,(R (R Z2483 u104 104) u111 111),Z3828⟩,⟨Z818,(R u34 (R u1 Z1668 1) 34),Z2783,Z3944⟩⟩,⟨⟨⟨Z289,Z4051,Z289,Z289⟩,(R u82 Z1114 82),Z2089,Z3318⟩,⟨⟨Z545,Z4130,Z545,Z545⟩,(R u18 Z1306 18),Z2267,Z3632⟩,⟨Z735,(R u61 Z1465 61),Z2594,Z3868⟩,⟨(R u82 Z907 82),Z1780,(R u61 Z2930 61),Z3961⟩⟩,⟨⟨⟨(R u67 Z333 67),Z4069,(R u67 Z333 67),(R u67 Z333 67)⟩,(R (R Z1179 u95 95) u119 119),(R u98 Z2145 98),Z3434⟩,⟨⟨Z607,Z4146,Z607,Z607⟩,Z1369,(R (R Z2328 u111 111) u125 125),Z3704⟩,⟨Z780,Z1513,Z2656,Z3908⟩,⟨Z950,(R u98 Z1829 98),Z2990,Z3979⟩⟩,⟨⟨⟨(R Z401 u104 104),Z4093,(R Z401 u104 104),(R Z401 u104 104)⟩,Z1213,Z2211,Z3493⟩,⟨⟨Z633,Z4163,Z633,Z633⟩,Z1401,Z2362,Z3771⟩,⟨Z796,Z1617,Z2700,Z3926⟩,⟨(R u82 Z997 82),(R u40 (R u34 Z1906 34) 40),(R u128 Z3114 128),Z4017⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u67 (R u65 Z115 65) 67),Z4023,(R u67 (R u65 Z115 65) 67),(R u67 (R u65 Z115 65) 67)⟩,(R u82 Z1009 82),(R u98 Z1937 98),(R u63 (R u61 Z3125 61) 63)⟩,⟨⟨(R u1 Z408 1),Z4103,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1218,(R (R Z2222 u111 111) u123 123),Z3505⟩,⟨Z654,Z1407,(R Z2378 u126 126),Z3789⟩,⟨Z807,(R (R Z1631 u31 31) u64 64),Z2745,Z3932⟩⟩,⟨⟨⟨(R u67 Z176 67),Z4040,(R u67 Z176 67),(R u67 Z176 67)⟩,Z1076,(R u40 Z2014 40),Z3195⟩,⟨⟨Z513,Z4119,Z513,Z513⟩,(R (R Z1282 u73 73) u81 81),Z2253,Z3578⟩,⟨Z707,Z1439,(R (R Z2537 u81 81) u97 97),Z3847⟩,⟨Z826,(R u98 Z1736 98),(R u40 Z2878 40),Z3950⟩⟩,⟨⟨⟨Z302,Z4057,Z302,Z302⟩,Z1126,(R (R Z2112 u73 73) u97 97),Z3325⟩,⟨⟨(R u67 Z556 67),Z4135,(R u67 Z556 67),(R u67 Z556 67)⟩,(R u82 Z1325 82),(R u61 Z2282 61),Z3642⟩,⟨(R (R Z750 u31 31) u47 47),Z1481,(R (R Z2620 u55 55) u59 59),Z3881⟩,⟨(R u82 (R (R Z916 u66 66) u81 81) 82),(R u67 Z1791 67),(R (R Z2960 u123 123) u125 125),Z3967⟩⟩,⟨⟨⟨(R u67 Z344 67),Z4074,(R u67 Z344 67),(R u67 Z344 67)⟩,Z1186,(R u98 Z2157 98),Z3452⟩,⟨⟨Z614,(R Z4152 u126 126),Z614,Z614⟩,(R (R Z1389 u95 95) u123 123),Z2333,Z3722⟩,⟨Z785,Z1527,Z2678,Z3914⟩,⟨Z961,Z1852,Z3071,Z3987⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z125 65) 67),Z4027,(R u67 (R u65 Z125 65) 67),(R u67 (R u65 Z125 65) 67)⟩,Z1021,(R u98 Z1950 98),(R u63 (R u61 Z3135 61) 63)⟩,⟨⟨(R u1 Z420 1),Z4107,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1227,Z2228,Z3525⟩,⟨(R (R Z670 u69 69) u73 73),Z1421,Z2435,Z3794⟩,⟨Z811,(R u128 Z1648 128),(R (R Z2752 u119 119) u125 125),Z3936⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4044,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u18 Z1087 18),(R u40 Z2020 40),(R u128 (R u127 Z3296 127) 128)⟩,⟨⟨Z522,(R Z4123 u126 126),Z522,Z522⟩,(R u18 Z1290 18),Z2257,Z3614⟩,⟨Z716,Z1444,(R u34 (R u18 Z2557 18) 34),Z3860⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 (R (R Z1745 u66 66) u97 97) 98),(R u128 Z2900 128),Z3954⟩⟩,⟨⟨⟨Z314,Z4061,Z314,Z314⟩,(R (R Z1151 u31 31) u55 55),(R u34 Z2119 34),Z3335⟩,⟨⟨Z572,Z4139,Z572,Z572⟩,(R u82 Z1332 82),Z2307,Z3680⟩,⟨(R (R Z773 u95 95) u111 111),(R (R Z1497 u95 95) u125 125),(R (R Z2641 u119 119) u123 123),Z3900⟩,⟨Z926,(R u34 Z1802 34),Z2965,Z3972⟩⟩,⟨⟨⟨(R u40 Z362 40),(R Z4078 u126 126),(R u40 Z362 40),(R u40 Z362 40)⟩,Z1191,(R u98 Z2163 98),Z3463⟩,⟨⟨Z618,Z4156,Z618,Z618⟩,(R (R Z1393 u95 95) u123 123),Z2343,Z3756⟩,⟨Z789,Z1534,Z2682,Z3918⟩,⟨Z970,Z1886,Z3091,Z3997⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z129 65) 67),Z4031,(R u67 (R u65 Z129 65) 67),(R u67 (R u65 Z129 65) 67)⟩,Z1048,Z1971,(R u63 (R u61 Z3139 61) 63)⟩,⟨⟨(R u1 Z426 1),Z4111,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1234,Z2233,Z3542⟩,⟨Z695,Z1426,(R u128 Z2473 128),Z3816⟩,⟨Z815,(R Z1653 u95 95),Z2776,Z3940⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4048,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u82 Z1108 82),(R u40 Z2031 40),(R u128 (R u127 Z3300 127) 128)⟩,⟨⟨Z531,Z4127,Z531,Z531⟩,(R u18 Z1302 18),Z2262,Z3618⟩,⟨Z721,(R u61 Z1454 61),(R u98 (R u82 Z2583 82) 98),Z3864⟩,⟨(R u18 Z894 18),Z1777,(R u61 Z2918 61),Z3958⟩⟩,⟨⟨⟨(R Z323 u3 3),Z4065,(R Z323 u3 3),(R Z323 u3 3)⟩,Z1161,(R u34 Z2131 34),Z3352⟩,⟨⟨Z594,Z4143,Z594,Z594⟩,(R (R Z1364 u31 31) u59 59),(R (R Z2323 u111 111) u125 125),Z3688⟩,⟨Z777,Z1504,Z2647,Z3904⟩,⟨(R Z941 u3 3),(R u34 Z1815 34),Z2977,Z3976⟩⟩,⟨⟨⟨Z385,Z4085,Z385,Z385⟩,Z1210,(R (R Z2193 u47 47) u59 59),Z3488⟩,⟨⟨Z622,Z4160,Z622,Z622⟩,Z1398,Z2356,Z3763⟩,⟨Z793,(R Z1551 u126 126),Z2696,Z3923⟩,⟨(R u18 Z982 18),(R (R Z1903 u69 69) u97 97),(R (R Z3096 u59 59) u64 64),Z4011⟩⟩⟩,⟨⟨⟨⟨(R u67 Z172 67),Z4035,(R u67 Z172 67),(R u67 Z172 67)⟩,Z1064,(R (R (R Z2008 u104 104) u111 111) u119 119),(R u61 Z3183 61)⟩,⟨⟨Z498,Z4115,Z498,Z498⟩,Z1262,Z2241,Z3561⟩,⟨Z703,Z1430,Z2488,Z3829⟩,⟨Z819,(R u34 (R u1 Z1669 1) 34),Z2789,Z3945⟩⟩,⟨⟨⟨Z293,Z4053,Z293,Z293⟩,(R u82 Z1115 82),Z2091,Z3319⟩,⟨⟨(R u67 Z546 67),Z4131,(R u67 Z546 67),(R u67 Z546 67)⟩,(R u82 Z1316 82),Z2269,Z3635⟩,⟨(R Z745 u31 31),(R u61 Z1466 61),Z2604,Z3873⟩,⟨(R u82 Z909 82),(R u67 Z1781 67),(R u61 Z2931 61),Z3963⟩⟩,⟨⟨⟨Z334,Z4070,Z334,Z334⟩,(R (R Z1180 u95 95) u119 119),(R u98 Z2148 98),Z3437⟩,⟨⟨Z610,Z4148,Z610,Z610⟩,Z1370,Z2329,Z3706⟩,⟨Z781,Z1514,Z2665,Z3909⟩,⟨(R u67 Z951 67),(R u98 Z1839 98),Z2994,(R Z3980 u126 126)⟩⟩,⟨⟨⟨(R Z402 u104 104),Z4095,(R Z402 u104 104),(R Z402 u104 104)⟩,Z1214,(R (R Z2217 u111 111) u123 123),Z3495⟩,⟨⟨Z634,(R Z4164 u126 126),Z634,Z634⟩,Z1402,Z2364,Z3773⟩,⟨Z797,Z1623,(R u61 Z2709 61),Z3928⟩,⟨(R u82 Z998 82),(R u40 (R u34 Z1916 34) 40),(R u128 Z3115 128),Z4018⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  have checked4 : Good4 f bank4 := spliceBase (depth:=6) (n:=217) (p:=prog4) (a:=delta4) baseGood checked3 ready4
  exact refute (finish_target 6 217 checked4 prog5 ready5)
