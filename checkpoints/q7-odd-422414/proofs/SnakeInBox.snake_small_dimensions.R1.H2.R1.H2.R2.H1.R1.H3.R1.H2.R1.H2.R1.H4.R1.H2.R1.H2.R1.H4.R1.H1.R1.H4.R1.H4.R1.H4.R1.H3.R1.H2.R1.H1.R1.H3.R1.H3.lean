import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1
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
private def s2574723 : Store4 := (node (node (node (node (node (lf 155655) (lf 62125695688745) (lf 139103053766813) (lf 3416479)) (node (lf 113811198697607) (lf 1414163272303001642) (lf 130307900154029) (lf 704547)) (node (lf 8043618171440365453450) (lf 927851487757353094) (lf 1139544861982818492) (lf 128657491050586)) (node (lf 6715398561535624495238) (lf 114912858284177) (lf 3547567) (lf 6715398561535624495238))) (node (node (lf 11208302727) (lf 1466419) (lf 860261) (lf 128652524994576)) (node (lf 12013756563) (lf 68723570860061) (lf 132506789224625) (lf 123157516910646)) (node (lf 87421510402190) (lf 129206509478091) (lf 3547567) (lf 16912449656)) (node (lf 1400875) (lf 14832804051) (lf 3424599) (lf 1400875))) (node (node (lf 10403029131) (lf 7852204085) (lf 62129453998121) (lf 128653061865496)) (node (lf 819738705199775878) (lf 1441187618913452080) (lf 68727597867093) (lf 12885606464)) (node (lf 15100747921) (lf 14832738507) (lf 3490079) (lf 15100747921)) (node (lf 8633859947400709554314) (lf 66526963769429) (lf 3228003) (lf 8633859947400709554314))) (node (node (lf 43433863553039) (lf 1515577) (lf 129758144315562) (lf 10469965852)) (node (lf 87421711769739) (lf 1728707) (lf 8121032793) (lf 119860592590926)) (node (lf 1417385) (lf 113813011087502) (lf 3506479) (lf 1417385)) (node (lf 1433647) (lf 53332555817037) (lf 3408241) (lf 1433647)))) (node (node (node (lf 1335431) (lf 35737416605713) (lf 1585320401323098192) (lf 83572547584016)) (node (lf 10035389090457605750792) (lf 103916399583387) (lf 62129722695761) (lf 16107044899)) (node (lf 51131384569877) (lf 7047159881) (lf 1974497) (lf 128657893703776)) (node (lf 2751782921) (lf 8855446076609772716176) (lf 3342661) (lf 2751782921))) (node (node (lf 13355835527) (lf 133603213615283) (lf 1908965) (lf 85772107743256)) (node (lf 117110136348821) (lf 95509714816837451367415836) (lf 7852679267) (lf 138550679928886)) (node (lf 15100797085) (lf 120410416439435) (lf 3490065) (lf 15100797085)) (node (lf 58827831894059) (lf 5973401683) (lf 3473755) (lf 58827831894059))) (node (node (lf 11476787339) (lf 12685090997) (lf 1080992018976014504) (lf 138548666662936)) (node (lf 48932092846101) (lf 1441187618913452080) (lf 139104664576181) (lf 131954281152576)) (node (lf 352291) (lf 15906513101) (lf 3260709) (lf 352291)) (node (lf 4094009387) (lf 1558296054712647754) (lf 3309929) (lf 4094009387))) (node (node (lf 96216999387275) (lf 66524279119897) (lf 62129722712141) (lf 105563719991326)) (node (lf 120407060603027) (lf 1679555) (lf 66527500640313) (lf 13825409102)) (node (lf 1876141) (lf 62128917192783) (lf 3359035) (lf 1876141)) (node (lf 1360113478899384334) (lf 68725718605853) (lf 3539313) (lf 1360113478899384334)))) (node (node (node (lf 1335443) (lf 106114751783085) (lf 1843409) (lf 95667175669776)) (node (lf 1543675923) (lf 103366643761306) (lf 1657386792527921200) (lf 105564793733166)) (node (lf 14832607389) (lf 13490512009) (lf 3162371) (lf 15704342629)) (node (lf 11879653543) (lf 133604958691475) (lf 3342667) (lf 11879653543))) (node (node (lf 7305658333200028598407) (lf 133602945163411) (lf 15235342503) (lf 105563317338136)) (node (lf 47830836371475) (lf 103916399665309) (lf 133605898215603) (lf 119859250413626)) (node (lf 12953313425) (lf 8634004080183119200394) (lf 3375389) (lf 12953313425)) (node (lf 129204361732267) (lf 5839052823) (lf 3375457) (lf 129204361732267))) (node (node (lf 13624500363) (lf 3691307031) (lf 1630362445917470794) (lf 105563585773596)) (node (lf 32437673631771) (lf 1581241) (lf 991319) (lf 1597526)) (node (lf 1400995) (lf 1504246261309063182) (lf 3211559) (lf 1400995)) (node (lf 7315365933) (lf 121510733439179) (lf 3457387) (lf 7315365933))) (node (node (lf 113809185431687) (lf 101717107974297) (lf 68727060930605) (lf 123155906297886)) (node (lf 102815008776339) (lf 1745101) (lf 1711436585663037500) (lf 827478)) (node (lf 10846928731713944436742) (lf 62128917192777) (lf 3522875) (lf 10846928731713944436742)) (node (lf 96768768688294) (lf 68725987057693) (lf 3375481) (lf 96768768688294)))) (node (node (node (lf 2617319431) (lf 132504104607919) (lf 106994141370980030466244642) (lf 113259361976336)) (node (lf 14161191059) (lf 35738222026797) (lf 16175177905) (lf 105565330604086)) (node (lf 157232243359758) (lf 58829979639883) (lf 3326211) (lf 15704457322)) (node (lf 12416589993) (lf 1744981) (lf 3490127) (lf 12416589993))) (node (node (lf 1006739467) (lf 3825639475) (lf 15168225446) (lf 10201251864)) (node (lf 100615582834823) (lf 9298023808194401697948) (lf 1099011914909499570) (lf 131953878499386)) (node (lf 15100780697) (lf 7315529805) (lf 3359007) (lf 15100780697)) (node (lf 129204361715851) (lf 53332287348809) (lf 3514795) (lf 129204361715851))) (node (node (lf 918828892453707914) (lf 101167352135846) (lf 130307900137643) (lf 119857237147676)) (node (lf 32437673615371) (lf 680003) (lf 1684412238985347126) (lf 16107724912)) (node (lf 10773348927599370633250) (lf 114363102478534) (lf 3359023) (lf 10773348927599370633250)) (node (lf 12685025453) (lf 120960977551514) (lf 3309933) (lf 12685025453))) (node (node (lf 113810124955787) (lf 864792845495992488) (lf 132507057873101) (lf 138549069316126)) (node (lf 120409073901723) (lf 13893181639) (lf 16980549853) (lf 16241279062)) (node (lf 100617059360903) (lf 132505178595533) (lf 3408193) (lf 100617059360903)) (node (lf 1450033) (lf 139103053766869) (lf 3187075) (lf 1450033))))) (node (node (node (node (lf 9518817198302440800262) (lf 35737416622097) (lf 9298167940976408625308) (lf 3506557)) (node (lf 113811198828687) (lf 1414163272303001626) (lf 8855504637150434525356) (lf 1335382)) (node (lf 8043618172539877081226) (lf 1646665) (lf 2072817) (lf 131956025983066)) (node (lf 1384489) (lf 132506252353743) (lf 3178821) (lf 1384489))) (node (node (lf 13355786375) (lf 92487031301390908245950482) (lf 893029) (lf 131951059927056)) (node (lf 14161240211) (lf 68723839311925) (lf 16174948529) (lf 128655075131446)) (node (lf 10671595673) (lf 129207314784459) (lf 3383707) (lf 10671595673)) (node (lf 32438747504683) (lf 16443416787) (lf 3539287) (lf 32438747504683))) (node (node (lf 11476770955) (lf 12416622771) (lf 13282196222757233557544) (lf 131951596797976)) (node (lf 819742003734659206) (lf 175926223011896) (lf 68727597867061) (lf 119859653066816)) (node (lf 1008911880251736208) (lf 15906480331) (lf 3522847) (lf 1008911880251736208)) (node (lf 8633913990596238000266) (lf 66526963769417) (lf 3309923) (lf 8633913990596238000266))) (node (node (lf 25840603750411) (lf 66524816023607) (lf 129207784521898) (lf 138548935098396)) (node (lf 102815008792731) (lf 1859779) (lf 8121032761) (lf 123159127523406)) (node (lf 1482921) (lf 1712209) (lf 3522863) (lf 1482921)) (node (lf 26941189349391) (lf 68725987057755) (lf 3457393) (lf 26941189349391)))) (node (node (node (lf 1204363) (lf 62126769446957) (lf 193520556802136) (lf 85771570872336)) (node (lf 14027202705) (lf 102816351084699) (lf 62129722695729) (lf 16107462768)) (node (lf 10478164998020038606868) (lf 5973286921) (lf 1974465) (lf 131956428636256)) (node (lf 7046766631) (lf 1728595) (lf 3211591) (lf 7046766631))) (node (node (lf 11208417415) (lf 133602810945683) (lf 1941733) (lf 10200834072)) (node (lf 954862087250813074) (lf 106115557187765) (lf 7852679219) (lf 105565599039546)) (node (lf 10671562897) (lf 129206509461643) (lf 3522833) (lf 10671562897)) (node (lf 90068884478223274941366282) (lf 5973401671) (lf 3490139) (lf 90068884478223274941366282))) (node (node (lf 13624270987) (lf 16443187381) (lf 1925227) (lf 86871887822876)) (node (lf 10330573028832560988180) (lf 12953559225) (lf 134706483601589) (lf 12885884992)) (node (lf 417827) (lf 15906611405) (lf 3309861) (lf 417827)) (node (lf 4094042157) (lf 1558296054712647706) (lf 3342697) (lf 4094042157))) (node (node (lf 113809185431691) (lf 66524816023593) (lf 62129722712109) (lf 113260301500446)) (node (lf 102814874558603) (lf 1745091) (lf 13872496542763149099064) (lf 138552290541646)) (node (lf 1876149) (lf 53331750412305) (lf 3391803) (lf 1876149)) (node (lf 1360112928808026126) (lf 68725987057749) (lf 3342709) (lf 1360112928808026126)))) (node (node (node (lf 1597587) (lf 132503030849709) (lf 1859683) (lf 102264245534736)) (node (lf 5570207763) (lf 102816283967642) (lf 1657386792527724592) (lf 11677646894)) (node (lf 8117414155484147122316) (lf 15638077641) (lf 3187075) (lf 983141)) (node (lf 12416524455) (lf 133605361344659) (lf 3359055) (lf 12416524455))) (node (node (lf 9740205152083657170950) (lf 133603213598867) (lf 15571108038) (lf 10201096216)) (node (lf 47832447049751) (lf 139100906021045) (lf 134156727894226) (lf 123157785346106)) (node (lf 15100797073) (lf 8634058123378647646346) (lf 3391773) (lf 15100797073)) (node (lf 102815948431499) (lf 12617969311018801217558) (lf 3408225) (lf 102815948431499))) (node (node (lf 7453250302387237781643) (lf 101717107957927) (lf 1630362445917470762) (lf 13087506460)) (node (lf 50029859676187) (lf 1581233) (lf 991287) (lf 15033983072)) (node (lf 1466531) (lf 1504246261309030414) (lf 3309863) (lf 1466531)) (node (lf 11879686315) (lf 121510733439131) (lf 3506539) (lf 11879686315))) (node (node (lf 113810124972175) (lf 106115288719529) (lf 110016382146554406048989228) (lf 128653464518686)) (node (lf 120407194820755) (lf 1026937276964864194) (lf 1711436585662906428) (lf 1876054)) (node (lf 100617059377319) (lf 53331750363153) (lf 3277117) (lf 100617059377319)) (node (lf 96768768688270) (lf 123709890978005) (lf 3424633) (lf 96768768688270)))) (node (node (node (lf 1543626759) (lf 132503030849681) (lf 16309379299) (lf 9664380944)) (node (lf 10403111059) (lf 35738222026781) (lf 132507057660081) (lf 13087719478)) (node (lf 157232243326990) (lf 99739700883462732043010058) (lf 3350935) (lf 138554169589866)) (node (lf 15637815465) (lf 6241853525) (lf 3539279) (lf 15637815465))) (node (node (lf 1812062219) (lf 4094074931) (lf 1908841) (lf 123155503644696)) (node (lf 100615985488019) (lf 9298023808194401632412) (lf 133605831098546) (lf 12483231802)) (node (lf 12953297041) (lf 5436448781) (lf 3408159) (lf 12953297041)) (node (lf 129205167022219) (lf 66526963769431) (lf 3539297) (lf 129205167022219))) (node (node (lf 1171471) (lf 101167352135830) (lf 129207851638955) (lf 123155772080156)) (node (lf 50031738740763) (lf 811075) (lf 8121131113) (lf 983107)) (node (lf 1384611) (lf 936862535504150670) (lf 3408175) (lf 1384611)) (node (lf 15906250925) (lf 120410617757850) (lf 3342701) (lf 15906250925))) (node (node (lf 113811198697611) (lf 864792845361676440) (lf 132507057873069) (lf 12215148598)) (node (lf 120409073868947) (lf 113812943986823) (lf 16980549821) (lf 983126)) (node (lf 12282355879) (lf 114912858316945) (lf 3473729) (lf 12282355879)) (node (lf 35737416622125) (lf 121510733455517) (lf 3219847) (lf 35737416622125))))) (node (node (node (node (lf 1138823) (lf 62126769446959) (lf 1843297) (lf 3539325)) (node (lf 6420178585566483398790) (lf 1414163272302936090) (lf 9298240007367613317292) (lf 15033720928)) (node (lf 1286173) (lf 5973352521) (lf 2072801) (lf 14630715482)) (node (lf 3288670247) (lf 123709085573265) (lf 3195205) (lf 3288670247))) (node (node (lf 10134610055) (lf 102816619602099) (lf 958565) (lf 9664659472)) (node (lf 14161436819) (lf 68723839311917) (lf 1085497268139327664) (lf 131953610063926)) (node (lf 10671595665) (lf 120410282221707) (lf 3211529) (lf 10671595665)) (node (lf 58827026571307) (lf 14295916693) (lf 3359067) (lf 58827026571307))) (node (node (lf 13624254603) (lf 12685058227) (lf 16175145161) (lf 133051108442136)) (node (lf 1253401) (lf 175926223011888) (lf 112434528969722038816768052) (lf 123158187999296)) (node (lf 1008911880117485712) (lf 13758980237) (lf 3178789) (lf 1008911880117485712)) (node (lf 8633913991695749628042) (lf 66526963769369) (lf 3342691) (lf 8633913991695749628042))) (node (node (lf 25840603750407) (lf 35737953542169) (lf 1941613) (lf 95668115193886)) (node (lf 120407194837147) (lf 11953940565911115726914) (lf 8120901689) (lf 131955220676686)) (node (lf 1876137) (lf 53331750412365) (lf 3162419) (lf 1876137)) (node (lf 1360113478899417126) (lf 53332555816989) (lf 3482023) (lf 1360113478899417126)))) (node (node (node (lf 1335435) (lf 62126769446953) (lf 193520556802128) (lf 86871082516496)) (node (lf 7674638247921714299016) (lf 103366643826858) (lf 62129454063665) (lf 983075)) (node (lf 10478164998020038606860) (lf 14027399367) (lf 1843393) (lf 15033368672)) (node (lf 3825606697) (lf 102158438002440724053245970) (lf 3162443) (lf 3825606697))) (node (node (lf 13355901063) (lf 102816619585683) (lf 2007269) (lf 10939990040)) (node (lf 1237015) (lf 106115557187757) (lf 7718330419) (lf 113262180548666)) (node (lf 12953313433) (lf 129207314768011) (lf 3277077) (lf 12953313433)) (node (lf 102816082665643) (lf 5973401623) (lf 3539291) (lf 102816082665643))) (node (node (lf 11476885643) (lf 16443220149) (lf 59930565173323) (lf 10940022812)) (node (lf 7969822186296669536392) (lf 1581245) (lf 1135041811574325428) (lf 138551351017536)) (node (lf 811043) (lf 1695823) (lf 3326245) (lf 811043)) (node (lf 3288702989) (lf 1558296054712582170) (lf 3359083) (lf 3288702989))) (node (node (lf 87420906365063) (lf 66524816023577) (lf 68726792478765) (lf 10603905054)) (node (lf 120407060603019) (lf 1679561) (lf 2072701) (lf 14630469718)) (node (lf 1026919682631073954) (lf 62127843434513) (lf 3473723) (lf 1026919682631073954)) (node (lf 97318524510375) (lf 53332555767837) (lf 3252619) (lf 97318524510375)))) (node (node (node (lf 873787397950750854) (lf 106114751783081) (lf 13060772240729089523746) (lf 105562780467216)) (node (lf 1812127763) (lf 1548349) (lf 1657386792259289136) (lf 131953073193006)) (node (lf 1302559) (lf 15638012041) (lf 3195139) (lf 1876088)) (node (lf 11342766217) (lf 981901281160872082) (lf 3408207) (lf 11342766217))) (node (node (lf 900812294652502150) (lf 6863008549520194945170) (lf 15571108006) (lf 13087473688)) (node (lf 100615582834835) (lf 103916399599773) (lf 134156727894194) (lf 12483076154)) (node (lf 10537345169) (lf 6241755211) (lf 3490077) (lf 10537345169)) (node (lf 129205167038635) (lf 1777753) (lf 3473761) (lf 129205167038635))) (node (node (lf 9887797121271134789642) (lf 101717107859607) (lf 1630362445917274154) (lf 113260167282716)) (node (lf 50031738724379) (lf 581699) (lf 942167) (lf 1876163)) (node (lf 1859747) (lf 1504245711217672206) (lf 3326247) (lf 1859747)) (node (lf 12684992683) (lf 120960977617098) (lf 3539307) (lf 12684992683))) (node (node (lf 113811198713999) (lf 106115288719513) (lf 110016824868412175078228012) (lf 131951999451166)) (node (lf 102815008776331) (lf 1630279) (lf 1711436585126035516) (lf 15704342614)) (node (lf 11745435815) (lf 62128917192721) (lf 3350935) (lf 11745435815)) (node (lf 96768768655502) (lf 123709890977997) (lf 3449251) (lf 96768768655502)))) (node (node (node (lf 2617368583) (lf 8855301943827497320616) (lf 8929278099347788546210) (lf 119856431841296)) (node (lf 12013723795) (lf 68723839311931) (lf 16175145169) (lf 113261912113206)) (node (lf 1288046537603203086) (lf 99740291179273090748661770) (lf 3482023) (lf 16107110512)) (node (lf 15637881001) (lf 5973385237) (lf 3162451) (lf 15637881001))) (node (node (lf 2885902347) (lf 4094107701) (lf 66528037642313) (lf 10201374744)) (node (lf 100615985488007) (lf 9298023808193998979228) (lf 2007157) (lf 138550948364346)) (node (lf 15100780689) (lf 7315628109) (lf 3440927) (lf 15100780689)) (node (lf 6862972516324592599178) (lf 53332287348761) (lf 3162467) (lf 6862972516324592599178))) (node (node (lf 25840603766799) (lf 101167352037526) (lf 129758144512202) (lf 128653330300956)) (node (lf 50031738707987) (lf 1630403) (lf 8121131097) (lf 1597560)) (node (lf 1417379) (lf 114363102478478) (lf 3440943) (lf 1417379)) (node (lf 15906349229) (lf 1810525) (lf 3285391) (lf 15906349229))) (node (node (lf 96217938911367) (lf 1531963) (lf 139104127639757) (lf 12482723875)) (node (lf 120409073868939) (lf 13490512007) (lf 16980484285) (lf 16912449622)) (node (lf 11745419399) (lf 123709085573321) (lf 3506497) (lf 11745419399)) (node (lf 62125695688749) (lf 139103053766861) (lf 3375485) (lf 62125695688749))))) (node (node (node (node (lf 1204359) (lf 62125695688721) (lf 53332555800657) (lf 3383707)) (node (lf 10035389090457605750796) (lf 1414162721943142426) (lf 1974385) (lf 15704342563)) (node (lf 51129237069837) (lf 7047094345) (lf 2072769) (lf 138553095848026)) (node (lf 3825541159) (lf 132505178595473) (lf 3293509) (lf 3825541159))) (node (node (lf 11208351879) (lf 133602945179827) (lf 1876195) (lf 138548129792016)) (node (lf 10182981059645284720658) (lf 68723839311901) (lf 1990771) (lf 12214796342)) (node (lf 12953313437) (lf 129207314800843) (lf 3326221) (lf 12953313437)) (node (lf 58827831877675) (lf 16443482325) (lf 3391835) (lf 58827831877675))) (node (node (lf 10403045515) (lf 16443154611) (lf 16175145129) (lf 10201530392)) (node (lf 48929945346057) (lf 175926222979120) (lf 139104664576213) (lf 128655746220096)) (node (lf 319523) (lf 14832771277) (lf 3195173) (lf 319523)) (node (lf 1417261) (lf 1794139) (lf 3211625) (lf 1417261))) (node (node (lf 43433863667727) (lf 66524816023605) (lf 68727060930667) (lf 102265185058846)) (node (lf 102814874558611) (lf 1646787) (lf 66528306077785) (lf 133054732320846)) (node (lf 1482925) (lf 53331750412361) (lf 3309875) (lf 1482925)) (node (lf 1360113478899417102) (lf 68725718605909) (lf 3506545) (lf 1360113478899417102)))) (node (node (node (lf 1597579) (lf 62126769446929) (lf 193520556769360) (lf 10939924496)) (node (lf 1204243) (lf 103366643826842) (lf 1657386792527921232) (lf 1335416)) (node (lf 12684861595) (lf 15638012103) (lf 138554573062336) (lf 138553498501216)) (node (lf 7046897705) (lf 133605361361107) (lf 3293515) (lf 7046897705))) (node (node (lf 13356032135) (lf 133603213631667) (lf 15637995687) (lf 102264782405656)) (node (lf 47830836387863) (lf 106115557187741) (lf 134706483716307) (lf 12482953274)) (node (lf 15100797081) (lf 8043708269824413548682) (lf 3522841) (lf 15100797081)) (node (lf 96218878664843) (lf 5839151127) (lf 3318163) (lf 96218878664843))) (node (node (lf 13624369291) (lf 1499191) (lf 58830516477995) (lf 102265050841116)) (node (lf 1269787) (lf 12953526449) (lf 991347) (lf 704579)) (node (lf 1368227) (lf 1504246261309063238) (lf 3162407) (lf 1368227)) (node (lf 7315267629) (lf 1558295504352788506) (lf 3391851) (lf 7315267629))) (node (node (lf 96216999387271) (lf 106115288719541) (lf 68727060930637) (lf 119857371365406)) (node (lf 120409073885339) (lf 1745097) (lf 1711436585663037532) (lf 15033172054)) (node (lf 1368103) (lf 62128917192781) (lf 3506491) (lf 1368103)) (node (lf 96218744414351) (lf 68725987057741) (lf 3342711) (lf 96218744414351)))) (node (node (node (lf 1105927) (lf 132503030849705) (lf 13060808269526108487714) (lf 13087408144)) (node (lf 3422773267) (lf 35738222026805) (lf 16175177961) (lf 11677925422)) (node (lf 157232243359766) (lf 1663051) (lf 3293443) (lf 131957099724906)) (node (lf 15637749927) (lf 1089990970752647314) (lf 3457359) (lf 15637749927))) (node (node (lf 1138699) (lf 1482805) (lf 15570878630) (lf 113259898847256)) (node (lf 100615985504407) (lf 139100906021037) (lf 134156727763122) (lf 128655343566906)) (node (lf 12953297049) (lf 6241787981) (lf 3522845) (lf 12953297049)) (node (lf 102816082649227) (lf 53332287348821) (lf 3490145) (lf 102816082649227))) (node (node (lf 86321394720907) (lf 100617327796375) (lf 1630361895557480490) (lf 10469687324)) (node (lf 32437673615379) (lf 614467) (lf 712759) (lf 15704342595)) (node (lf 434217) (lf 113813078204559) (lf 3326251) (lf 434217)) (node (lf 15906218155) (lf 120960977617050) (lf 3244397) (lf 15906218155))) (node (node (lf 96217938911371) (lf 101717107875993) (lf 139104396091627) (lf 10604183582)) (node (lf 120407194820747) (lf 12027628456416746422278) (lf 16980549869) (lf 16107044950)) (node (lf 12282306727) (lf 123709085573325) (lf 3375425) (lf 12282306727)) (node (lf 96218677297294) (lf 123709890977949) (lf 3539321) (lf 96218677297294)))) (node (node (node (lf 2617434119) (lf 8855301943827363070096) (lf 827491) (lf 123154966773776)) (node (lf 14161207443) (lf 68723570860085) (lf 16175145137) (lf 12214517814)) (node (lf 10671579287) (lf 120410416455883) (lf 3514795) (lf 16241328242)) (node (lf 15637749897) (lf 7852433429) (lf 3359063) (lf 15637749897))) (node (node (lf 9597722763) (lf 3825639445) (lf 66528037642281) (lf 15369175064)) (node (lf 711652314142883974) (lf 1581121) (lf 68727597867123) (lf 113262583201856)) (node (lf 12953264273) (lf 14027432139) (lf 3473695) (lf 12953264273)) (node (lf 8633913991695816810658) (lf 66526426882073) (lf 3195235) (lf 8633913991695816810658))) (node (node (lf 43432789811215) (lf 100617260679318) (lf 129758144512170) (lf 131951865233436)) (node (lf 87421711769747) (lf 1663171) (lf 8121131065) (lf 13825130574)) (node (lf 1482915) (lf 114363102445710) (lf 3457327) (lf 1482915)) (node (lf 8707709976289488486540) (lf 53332555817045) (lf 3375473) (lf 8707709976289488486540))) (node (node (lf 113810124955783) (lf 33539064422427) (lf 139104127639725) (lf 1597603)) (node (lf 6862900449933387776138) (lf 13893165191) (lf 139104664395965) (lf 123159932829786)) (node (lf 12282290311) (lf 132505178595529) (lf 3522881) (lf 12282290311)) (node (lf 35737416622121) (lf 121510733389981) (lf 3391869) (lf 35737416622121))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1a4223ac42308e9 0x1852348c207041e 0x18463488611040a 0xd72348c369069d) (w 0x14e2391c361061a 0x1c962bb85398c0e 0x181c2bb4727822e 0x1cae39282c48e53)) (q (w 0x1aec396c0db022d 0x212397c7050cee 0x26c14747318092 0x15fe290857e8e67) (w 0x147c2be4735858e 0xa3a39bc541058e 0x17d42f94739819e 0x17de29085f68be7))) (q (q (w 0x156239dc41b0865 0x14e42d8473d8c0e 0x15a23a0c40f0e7f 0x16bc2a545698c0e) (w 0xb943a1c1590b0e 0x1d1e3a081168e8b 0x1d260a8815508bd 0x9c0c082310029)) (q (w 0xc4c0b6835f0362 0xbe421c8433032e 0xcac22f84c90e97 0x117419082f30e92) (w 0x1d3621684c709ee 0x9842b185f709d5 0x1a4c0c0825b03d6 0x5b41af81b100b6)))) (q (q (q (w 0x5bc0cb843b0626 0x10b417c84390866 0x1c04f81a1097a 0x13243a684bb072a) (w 0xc84179845f0df6 0x1174193842d098e 0x15622fbc4f70e92 0x7ac16385598e52)) (q (w 0x9843498729840a 0xd7c06681b100b6 0x65c189831502da 0xbe421c843302de) (w 0x13241ca8099013e 0x117c0d085030dee 0x10b4263832105e6 0x13dc3a4845d064e))) (q (q (w 0x2643a584ba8133 0x17dc1da83c50c72 0x117c195832105e6 0x1324263842d08ba) (w 0x1d2428286ef0df6 0xc9c1ea409989ee 0x26620d8098819b 0xed616f82e308b9)) (q (w 0x112204cc4f70132 0x181c2ef45f7832e 0x26604c86f48e9b 0xdee1bd838105e5) (w 0xe0605a823104b5 0x2643a7c4d10e31 0x1d4e20d845c8ea3 0xbfc00a47558656))))) (q (q (q (q (w 0x1d5e27b87490eaa 0x14a22a1c5210a85 0x1d662f385298b72 0x11723adc22f04b5) (w 0x13dc19383d5095e 0x1cf42ef44f989f2 0x65c3a584488ebb 0x10cc21c845f0976)) (q (w 0x10b43ab83950836 0x1d2426484c70a06 0x13dc3a8875509f2 0x1d5e10282c689f3) (w 0x1d7e38183e50cbd 0x134438e87290d2d 0x16c0c0825b04c2 0x27c0b6835f0362))) (q (q (w 0x12ec0cb831302de 0xbe43a584330872 0x106c22e832105e6 0x13242638503085a) (w 0x1c27b87550e92 0x179429f44c78342 0xa6c32f47298abe 0x8cc078828e8e93)) (q (w 0x1d56268871c8e97 0x117a3b0c4d10e19 0x13e426387638836 0xed43a884f70132) (w 0x103a04cc4f70ea2 0x134436543b586ea 0x1b042838099098f 0xf5a04cc5070132)))) (q (q (q (w 0x36c08c40f381e6 0x1a5c268869289f3 0x134426b86a68ea3 0x1bec269869e8ecb) (w 0x67412c47678eca 0x79a3b4c177086e 0x1994333876b8352 0x103c27484948ccb)) (q (w 0x15dc2d885df058e 0x1db60be843689d3 0x1dbe0a982330029 0x15142b2c5f90ac9) (w 0xb023b8c1590446 0x92c2664773853a 0x130c14f84f08eeb 0x80421f84908eef))) (q (q (w 0x8601080348ef3 0x15da3bdc7290231 0xb0c140877d8ad2 0x7a23c0c29d0eff) (w 0x14fc3c1c51d0abe 0x5ec21a47858236 0x1e26392811a8f0f 0x18042d9478b858a)) (q (w 0x523c6c40d0bfe 0x16da3c7c6d10d06 0x1e4e2be87918b72 0x1e5e1628795881a) (w 0x16622cbc5e50b2d 0x1cfc20645998b72 0x17fc30085788f33 0x147c2be82c48f37)))))) (q (q (q (q (q (w 0x181c2d2479d8b6e 0x15ba3cfc5b10b4b 0x18042b547a18a3e 0x16aa3d2c53b0f47) (w 0x1b4c00a45ab8f42 0x17742a446858d0a 0x29e05381590a5a 0x14b61fe831f07b1)) (q (w 0x15ea2afc51d0abd 0xddc17946d38f06 0x3c00980fe86ef 0xb7c17083d48f07) (w 0x1e9e11082828f43 0x167a2d0c5f50b41 0x1344390459f8c0e 0x135c34c45f58dfa))) (q (q (w 0x19ec00a47a98d82 0x14842b1467b8d36 0x1a7c13186fa8ac7 0x135c35447ab8d82) (w 0x1eb60bd825e8d53 0x16c21fec3fd05e5 0x18042ff47af8b3e 0x147e28f85408f63)) (q (w 0x5b22a0c7610ddd 0xb92341c6f30d06 0x134435d47b38b06 0x134433b47b58d5e) (w 0x146c2a647b78cda 0x8fc3a1451b82b2 0xca41ec454d85ca 0x1ee621684b48e87)))) (q (q (q (w 0x1eee147804d0519 0x1ef60f4873d0b61 0x16c4291859306a5 0x1efe04181208a47) (w 0x1a8635084d30e19 0x7d23e0c6d30589 0x181c2c947c382f6 0x169a3e3c5b10f8b)) (q (w 0x106c25d47c98c02 0x165e2cb853e8f97 0x1f360ba8447086d 0xd7c1ac804b0109) (w 0x1c5426886f2810b 0x1f4619483d48f9f 0x7da3e9c17b086d 0xd7402887d582f6))) (q (q (w 0xa6c33147d780f6 0xb8c21c47d9853a 0x1cdc08d47db85ba 0x196c06986fe8fbb) (w 0x109c21684b28fbf 0x1f8e0db81f28fc3 0x89414647e580f6 0x8b412d47e78556)) (q (w 0x14742f147e9816a 0x1c3c1f486fe8fd7 0xd2424247ed8cb6 0xbc41c447ef8856) (w 0x181c2e647f185de 0x181e17f835e8b9b 0x1fce15081a90509 0x12423fac203058d))))) (q (q (q (q (w 0x1e6c16147f78eba 0x1fee2e685fc8ff3 0x1ff61218249051d 0xa0a3ffc5770585) (w 0x1442400c2c30efa 0xc2a288038bf2 0x6a40f5480582b2 0x79c2ac82c4900f)) (q (w 0x144c28880029013 0x144e3d885e08a23 0x70a405c02d06bd 0x18042ad480d83a6) (w 0x20461d08402901f 0x1a5a409c77d0509 0xa4a34bc6bb0352 0xdfc179481580a2))) (q (q (w 0x14862908570902f 0x118a2b8c5690bf9 0x117a40cc04d009e 0x206e27881a108ca) (w 0x2076024804b08c5 0x117a131c263058d 0x1d342c9447788ee 0x178c28e857a8b27)) (q (w 0xff22f1c2c70a3b 0xff61ea83f987f2 0xf5a3a6c7f703cd 0x17942e847f781f6) (w 0x7540ec81f2903f 0x208e0c881f29043 0x173a412c04d03ed 0xdfc1af48278c02)))) (q (q (q (w 0x1d763ae81e69053 0xf6a2e7c80f0b9d 0x1672407c2df05c2 0x16322cec5830bf2) (w 0xc6c2c1858d8bf2 0x80c311482b85ca 0x78410286958d2a 0x1a563088694905b)) (q (w 0x9ea417c46709e9 0x119c24948318496 0xfd61fa82f29067 0x87a41ac2a10ca1) (w 0x58413d421f82ce 0xfd61f983f4906f 0x15ae2b586010b29 0x124a1bbc37d06ed))) (q (q (w 0x20c1b0437d8eba 0x18d431680148b2b 0xc40185828c5b 0x934266458385ca) (w 0x56c00a44ff89fe 0x18d6117825e82b7 0x102a401c22f0525 0x16e42f3479d8f3a)) (q (w 0xf5c1d384b28bcf 0x7cc34a4839871e 0x1cfc205483b83f2 0xf5a41fc117107b) (w 0x45a1a0c3db0682 0x8bc25d4841815e 0x2116300853a9087 0x211e189830d086d))))))) (q (q (q (q (q (q (w 0xa12424c41b0965 0xa9c161484b8f4a 0x213e07c828e909b 0xd2428c46708a1) (w 0x169a011c0230622 0x17942d445a7908a 0xc6422b83c90ba2 0x540d7816c8b53)) (q (w 0xa322e8c17d02ea 0x4622f2c247049a 0x34408b48458e82 0x208e41181f690a7) (w 0x215628685050579 0x215e027804706b9 0xf2c3cfc79f0815 0x16de2f385b690b3))) (q (q (w 0xd3a2f3c22f0969 0x123a3e3c40f0f8e 0x6ec401485b86d2 0x5dc223843490bb) (w 0x21861b3840e90bf 0x17fc30085b30815 0x16262c482e48bff 0x13d2431c02f0869)) (q (w 0x16c08d48658f36 0x21a60dd876e90cf 0x45a060c12f0181 0x15fc426473f8e7e) (w 0xa41ac486b8b76 0x21ac205486d86ba 0x21be150828290d7 0x124a438c02d04b9)))) (q (q (q (w 0x1e3427a487386d2 0x21d60cc825c8f1b 0x10d243bc09f04b5 0x1e7c1e4487982ee) (w 0x10d401783008f3f 0xbfc21c487b8866 0x10cc2fb843890fb 0x21fe26f84f08bef)) (q (w 0x13ba440c0db050d 0x36c1e64883897a 0x161e2c382e4910b 0x12cc25d82470999) (w 0x222613682c2910f 0x103a2cec59d05c9 0x1cc1c445238a46 0x96c01582589117))) (q (q (w 0x860ca8020911b 0xe520c0c14f0301 0x55420e419585c2 0xc0616e8300872b) (w 0x6fa0dec1510379 0x5440e141bf82a2 0x7060a881c08387 0xe5a197c2df065d)) (q (w 0x54c11a439785c2 0x10762168774846b 0x712266c42d0999 0xb7c19941c582a2) (w 0x120e21584828667 0x1122198c2df0661 0x10ac24244298852 0x121615f86948893))))) (q (q (q (q (w 0x13fa34ac1511019 0x5240d544ff874e 0xc7616b831c8357 0x110a18dc2d70635) (w 0x109426244438842 0x88e0a58222884b 0xe32239c42308e5 0x51c0b8438d85b2)) (q (w 0xbde16a82f682e3 0x105220bc14d082d 0x53420c4415829a 0x106615f883a829b) (w 0x1742262c14b0ee1 0x145c00145d182a2 0x146628c80028a2f 0x562001c5150005))) (q (q (w 0x151c0ac45158a8a 0x151e2a481588a8b 0xb920acc54b02b1 0x17bc26c42e58b0a) (w 0x14ce300853289b3 0x14aa29ac5b90a69 0x1604297452b8b02 0x14de2c085368a5f)) (q (w 0x153a2a4c5f90b79 0x17ec2df454b8bf2 0xe2fd80028a9f 0xb922a2c5fb0a89) (w 0x17b42e042e58bf6 0x151e2ee85468b03 0x145a2c2c5af0b1d 0x16bc2c345178b5e)))) (q (q (q (w 0x149e2ba85268b0f 0x155a2aac5750aa9 0x15d428c45578aea 0x53e0a780148a33) (w 0x520afc15f0029 0x54400a415582aa 0x54e0a9801482a3 0x520aec15d0029)) (q (w 0x193400a45758d16 0x16be34780148b1f 0x5b200ac60f0029 0x340b640098012) (w 0x46008816c801b 0x105a0b6c67f02d9 0xb6c20a441785b6 0x53616d814c882b))) (q (q (w 0x105216dc41f082d 0x107c0a64415883e 0xe562138394829b 0x55220bc42d09fd) (w 0x1b540b6415585c6 0x13fe36c857482db 0x16ba2bac6530b1d 0x185c00a458f8dba)) (q (w 0x16be0528194802b 0x21ba2dcc7a30505 0x240a945bd81aa 0xa6c16145bf801a) (w 0x177602681c08b83 0xa4c14781d50381 0x17be00580a30bdb 0x17e6162851d0925)))))) (q (q (q (q (q (w 0x14ea192c32507b1 0xe8c25d45b98b72 0x165c08c45fb896a 0x18062d383ce8b2f) (w 0x552307c2a50a35 0x1d1230bc0bd0176 0x702326c43f087a 0x144c27846538092)) (q (w 0x19fe1c584b68a27 0x4022cbc59706a1 0xdb42cb4101800e 0x2ec12d459780be) (w 0x169c1e5468b8462 0x18142bf82c88d1f 0x45c39282c28593 0x1b660eb84488dab))) (q (q (w 0x9c0a7477188c6 0x11cc2c385d88eeb 0x20ee233848e901b 0xf62437c0cf07ad) (w 0xf2a447c317019e 0x161a448c0d307d2 0x16741c643e787ce 0x16760d08762871b)) (q (w 0x102a449c41b110d 0x130427748958f22 0x132626484b4912f 0xc8c22e4899844e) (w 0xda4207489b88f2 0xcf419a8450913b 0x172e28d85ca88a3 0x102a44fc5ff09e5)))) (q (q (q (w 0x1f1a450c2c30f26 0xbf421c47c7862e 0xc3c21a48a382fe 0xadc0e0430f8872) (w 0xa6c3ce48a58526 0x22a612684cc914f 0x45a455c3f10815 0x28412d48ad8f32)) (q (w 0x12dc06787a6915f 0x9ac3b948b187ae 0x2942f748b3841a 0x11be237848e8bdf) (w 0x45a45ac22f04b1 0x146c2f5468f8d1e 0xffc1fd82f28bd7 0x118c1a586d887f7))) (q (q (w 0x164c24943ff88ba 0xfc4150878c8b27 0x10cc01781808db3 0x984163478d886a) (w 0x22e623c845c916f 0x31e04480c70235 0xf5a45dc29d0585 0xa7416240e981d2)) (q (w 0x22fe116825e917b 0x1e72460c22504b5 0x1fe427948c3853a 0x8bc0da828c8ff3) (w 0x23161c984ba836b 0x97213fc27f08ad 0xbca463c0b902fe 0x8bc14748c9868e))))) (q (q (q (q (w 0x20ee1b4883a9197 0x12d2466c2a30585 0x14522d7c4b30b5e 0x6f20a6c14d0a92) (w 0x163418e48cf83ae 0x934147431d8f66 0x23462db84928b1b 0xd72469c3fb07b1)) (q (w 0xcac23188d58092 0x22e619088b891af 0x236624e83130bed 0x82e105820d0a35) (w 0x1312059c0b30235 0xc5c1ae420d8472 0x10962f584248473 0x205a2f5c32b06b9))) (q (q (w 0x1cd42dd437986f2 0xd842a188668e6b 0x219e1dd840e902f 0x3a246dc17f10f9) (w 0xbfc21b40e98726 0xd2417948dd82fe 0x16de2db849491bf 0x962470c5ab0509)) (q (w 0x23441da48e38442 0xfc444f48d186ea 0x16de2db840e913f 0x17da472c0d50795) (w 0x59c22448e78836 0x53a474c4f7099a 0x230a475c02b013e 0x1cd420748c387c6)))) (q (q (q (w 0x24c053473584da 0x734064839d047e 0x43408583cb031a 0x14dc2d282c3058a) (w 0xa6c2dd85b10afe 0xcec1ce854c8127 0x434085818d039a 0xd4c1d5840e814f)) (q (w 0x7361f8886a8193 0xb1211fc7650d3d 0x1e5445e439d8536 0x106c23143ab87c6) (w 0x153643288bc8a6f 0x131228ec51d1065 0x1ec1ae469f812e 0xf1413688a090d7))) (q (q (w 0x35c06c851891db 0x146613388cc81af 0xa8c161824109e5 0x7ec0ff85148483) (w 0xa7440988bc919b 0x10e422d81f691df 0xf94453445b82fa 0xa5c13282c291e3)) (q (w 0x7ec0ff815884cb 0x23d6122829291e7 0x216247bc26b0a35 0x1bc0fa48f987ca) (w 0x23f610183aa91f7 0xd8247fc21303e5 0x1a540fb490180f6 0x5d421a469583ea)))))))) (q (q (q (q (q (q (q (w 0x240e19f833282eb 0x1dc2482c233051d 0x13ba3b8c7530836 0x28414644e789ce) (w 0x3543f949078522 0x242e06981189213 0x14b4486c2f905e5 0x1fcc2b8882e8a5b)) (q (w 0xfe41eb45718542 0x243e1bf83588fe7 0x1d7641981a90eb9 0x54a409c8130589) (w 0xe844644911813a 0x70a464c3db07b2 0x91c11a491382c2 0xd7a48ac4bb0966))) (q (q (w 0x13434a49039206 0x246623684f0922f 0x22f20e4c1c91009 0x2016107851d8a3a) (w 0x1aba48dc17b04b9 0x247614a829d051e 0x247e0a8814f03ed 0x165616e82df0b29)) (q (w 0x60210cc2190289 0x24862198439032e 0x80c38583870c3d 0x233c22e4923840a) (w 0xc3446448cf88c6 0x1242492c36106ba 0xd1c1c445138a26 0x15662ac81e4924f)))) (q (q (q (w 0x1122494c31708ad 0xa421c492b83ba 0x80c45e492d804e 0x39420083d8925f) (w 0x2f405d878e9263 0x24d601684389267 0x482452c8a5051d 0x5bc47149339266)) (q (w 0x158c29081e50502 0x96405e891091c7 0x27c25b493784ba 0xbee17d88289273) (w 0x1fce179838f0fe5 0x118a414c07f0c0d 0x1d3249dc45f0686 0x19c306474d840a))) (q (q (w 0x17430c460d80c2 0x1252306c60d0cd6 0x34432a493d86da 0x117a49fc6ad0cd6) (w 0x1aa437e494188f6 0x178e10285e28d53 0xa424a1c36906a1 0x24ae49d845f1256)) (q (w 0xc5c23285930d21 0x164e1b4846308be 0x1dd2348c0f90525 0x1dd60f981f1008e) (w 0x25160bc80b904bd 0x251e25a85fb0839 0x252603b807d02bd 0x7d40d7807d02a1))))) (q (q (q (q (w 0x9e20d7c21303e2 0x9e60c9824304a6 0x10e24a5c30f0601 0x106c21a494d8836) (w 0x2546124828c929f 0x254e0cc819303e1 0x65248bc91703ed 0x208414849558742)) (q (w 0x90c4a84821835a 0xdac1ba86e492a3 0xf8c1f286628dcb 0xd463e2835092af) (w 0x256628d85c505b5 0xcc61ed83410661 0x255c32c83f10e0d 0x255e21d84348683))) (q (q (w 0x1fb233fc4bd0cfd 0x209c42843418682 0x9401581f48fdb 0x25760d8894092b7) (w 0x257e22f805108b9 0x6618580190065 0x9342f2804d051d 0x7d402481c28067)) (q (w 0x64c0b0895312c3 0x17ec17949638332 0x3fe02780fe92cb 0x88a4b3c3190799) (w 0x154c2b3817102ae 0xa1400e80970a2e 0x15a40f281e70502 0x6a416085770e7a)))) (q (q (q (w 0x79c01d828482af 0x15dc01dc73d0ad2 0x55e0d482c102ae 0x114a01dc1a90075) (w 0x10a43c645678352 0x25a60b081b10f1b 0x6524b5c19d04b9 0x96a4b6c301000e)) (q (w 0x1114179496f928e 0x17ec266447988f2 0x1bc4884971896a 0x25ce0fa825d04b2) (w 0xae615c81670575 0x18ea15dc3130851 0x1c32189c3bb077e 0xefe1898647077a))) (q (q (w 0xf1637783c50c71 0x1c6a4bac3bf0df6 0x1240f849778632 0x65c0fa497983ea) (w 0x6dc488497b8336 0x1a724bec28f0522 0x16234ec6a506d2 0x235c0de4059808a)) (q (w 0x1e5e14d87968d4b 0x23aa1cac2e30729 0xc4c1e248eb85c2 0x660c480188627) (w 0x11e21e2c0110b7d 0x1f8444344798856 0xb6616c838c8b7f 0x232216bc2d70639)))))) (q (q (q (q (q (w 0xb74296431d901e 0x14b60cb896a871b 0x117422f8051065d 0xf160b683c48fc3) (w 0x120a049c0d50125 0x105c482448383ae 0x232615387f8910f 0x1cec20d88630601)) (q (w 0x7460e8874490c7 0x1952080c0050201 0x97a32ac60b06d6 0x1dd23a2c0bb0462) (w 0xc3c2144775809a 0xbd43e9496b886a 0xfe4192497f8876 0x6f2192c00f0fe6))) (q (q (w 0xfe622f845d00a2 0x53a2e5c5cb0885 0x247a3f9c93702f2 0x24424c0c0bb017a) (w 0x5ec12c4983805a 0x117c49d8448930b 0x2626008891e930f 0x2400680110b1d)) (q (w 0x252c21c498b8e2a 0x1efc05d88ae9297 0x165404187f31302 0x263618c8456915f) (w 0x1b3225cc4cb0971 0x10bc1af44cb87c6 0x1774147442f83ea 0xaac0b387e70bbb)))) (q (q (q (w 0x263e11789468557 0x2fa4c8c1771169 0x1d640444993805a 0x3400881548eb3) (w 0xf124cac4270012 0x440a74997844a 0x266e0b6800d1333 0xf622a3c5470ae5)) (q (w 0xcac231457381de 0x267e117828c933b 0x8bc45a802b04b5 0x261c0ed845e9343) (w 0x268e0cd896a83b7 0x265a4d2c17f12d5 0x269e12d825d02ee 0x13ca4d4c1771295))) (q (q (w 0x265233fc3cb0cfe 0x9624a8c95112a6 0x1f6c0ce89a71306 0x254e0bb84350872) (w 0x179a4c1c2b3051d 0x2f4316458d8b1a 0x1b4c16049a78176 0x34008862c9357)) (q (w 0x18b631f80090c7e 0x241a31fc5ef096d 0x240a849ad835a 0x34432c49af8022) (w 0x26ce08c84f91363 0x19124d8c0db1361 0x36c3254645899e 0x34c32749b581aa))))) (q (q (q (q (w 0x79c39484f8936f 0x26ee18b84549373 0x13e24dcc05d1371 0x6a44dc49bd80ba) (w 0x26fe10182c49373 0x12421aac06706a9 0x8a4264447588ea 0x132610282c48453)) (q (w 0x76a252c3870949 0x6aa4e0c45f0932 0x6ae1408283007a 0x270e13a80b504b9) (w 0x2716118893904b5 0x110a49cc9111271 0xcd416b418b8316 0xcd6033811a85af))) (q (q (w 0x271e101805d0fb9 0x184641686110d91 0x159a416c8650ee5 0x2c11a486588ce) (w 0xb8417585be846b 0x6cc4cf45bf85c6 0x8bc25b49c9855a 0x20de0b388369397)) (q (w 0x55a1e6c8e10799 0x133c269829704ce 0x5840b7896a91c3 0x27360d081bd03ca) (w 0x106c3a9876300a2 0x25d439a49cf83c2 0x1cd631c86ef0df6 0x1194226845d0de9)))) (q (q (q (w 0x1bd2226c3170826 0x104c0d0844f08c6 0x1164252444f862e 0x1d40f9835d085e) (w 0x130c0a6442f870e 0x13d40e7814d897e 0xfac2c344a589e6 0x274e19386ec93a3)) (q (w 0xa8c30749d588ba 0x12441b781d08c1f 0xdbc23741d1892a 0xdd4098861a88df) (w 0x275e28686ef092a 0x23aa4ecc22f0d5d 0x1d6c42184fb0f76 0x1eac45a85e7045e))) (q (q (w 0x16224edc50704c2 0x261a4eec3ef07d6 0x6ac14081c70342 0x261c0dc89108357) (w 0x18e40e382590172 0x99c28d817b1236 0x22cc13087ab04da 0x1b4434086f10ee6)) (q (w 0x1bd427682bf0826 0x142437b84150b8a 0x257c4e649df8df6 0x161a4e6c50908be) (w 0x124c260843d066e 0x119427884f50922 0x1cf43d887eb139a 0x27862bb85790af6))))))) (q (q (q (q (q (q (w 0x8844f1c94704b1 0x104c34981ab02f6 0x10542e285570dea 0x6ac0f089e08357) (w 0x1bc436785770ad2 0x170c37a84ed0826 0x1bec28486f7082a 0x238c30245578d5e)) (q (w 0x11c40d189e589e2 0x99c26f851b0d26 0x1dcc45989df04c2 0x1bc4357829d0aae) (w 0x1bdc20a85c50d02 0x133c37c87670a12 0x6ec2f245578df6 0x1d6c45a897111d6))) (q (q (w 0x263c2f3822f1086 0x133c37c85570eb7 0x13b420986fb0ece 0xf0c43045578dea) (w 0x27461f789d090c3 0x257a4efc2270d05 0xd5c4a549e788ca 0x10e422e81f50052)) (q (w 0x1e1c0bd8497093e 0x104c349850f0ece 0xa024f4c6f509da 0x104c25684a91036) (w 0x15e43d885770ad2 0x5340c186828953 0xa040d081a31282 0x12f425a8221044e)))) (q (q (q (w 0x1bd420986810de2 0x11cc0e381bc829b 0x119419e845f12be 0x121c0a684f109e6) (w 0x1be437d850f0ece 0x1ec44f481e10952 0x104c2bb85790ad2 0x16042eb86f509da)) (q (w 0xa7445e86af082a 0x5362ab82bf0d5e 0x1d9c267875b0df1 0x104c0a6833d8df6) (w 0x23320a6c6f509da 0x14240d544ad8a32 0x15a427689e90ece 0x1bd425486f90aee))) (q (q (w 0x1ddc1f784728357 0x142437786fb094a 0x7fc0fd88cd0dee 0x1bc414e81ab040a) (w 0x175c2a482bf0d02 0x1ec40a684150b02 0x8c44f141ab8af2 0x25e40fa80290f1e)) (q (w 0x1296209817b0872 0x1be425284ad0d25 0x6ac37d8767099e 0x5340fc833d0d5e) (w 0x1bc437a84150a92 0x53627684130d02 0x6ae25f84c312b1 0x244a20ac17d10f9))))) (q (q (q (q (w 0x12a64b581f112f2 0xb0c13089850f55 0x5844a942bf857e 0x12b60bd896b12f2) (w 0x5ec4ad89790f1d 0x5ec4d144bf9236 0x5c2256c4ad0f0e 0x760f281e7003a)) (q (w 0x12a2223c44702e9 0x1e1c0bd896b0336 0xc2420744a98ece 0x12a22abc371091e) (w 0x16060a6844b0826 0x55c13084df13c9 0x1bec3b384d3099e 0x160434982050352))) (q (q (w 0x1a0436786af053a 0x16060a686f708ce 0x104c37984ad0ecd 0xcc4b844ad8b02) (w 0x268411785ef0f1e 0xce2f38843131e 0x1bec3b384cf0df2 0x13b42098581095a)) (q (w 0x1292256c14d0896 0x16062098787093e 0x238c28d86051231 0x55c13084df04d6) (w 0xa7426784d311c2 0x8843bf45d78352 0x233411b826712e2 0x1b3c14e81a90bae)))) (q (q (q (w 0x53420986810de2 0x1a4c16d85490b8a 0x1bec26786f90b02 0x175e27684ad0ece) (w 0x16042eb80330d5d 0x1bec3b384cf0df2 0x13b40a6844b095a 0x27412c40338826)) (q (w 0x66c0ce84bf1236 0x5363c3817b12d6 0x2672256c5030826 0x294140878f0342) (w 0x160625a84b30442 0x5bc2ebc18312d5 0x1b7c01685808c0b 0x146c2c9825d052e))) (q (q (w 0x6840d182f5033a 0x5dc00e8439086a 0x12d411386830306 0x15a44e7847f09ee) (w 0x104c34086f10e7a 0x1be426985050dde 0x1d9c2568693040a 0x17142aa85030dee)) (q (w 0x1bf437d84cf05b6 0x23da2c9c6af0066 0xb143ab8299052e 0x181400e477f840a) (w 0x164c37a81a903ca 0x1abc3bf85770e7a 0x81420986810de2 0x1bdc3b384ad0d26)))))) (q (q (q (q (q (w 0xb6c2e285550a06 0x1bf437d84d3099e 0x5fc2eb45938066 0x6843c7873d003a) (w 0xa343dd85770146 0x8bc16384fb051e 0x164c4ed85e71086 0x1a4c2e282050aaa)) (q (w 0x133c25686f905b6 0x1bdc37d876709a6 0x104c01986fd0a06 0x274427384088067) (w 0x24444f38490895b 0x97412c802d0876 0x19b2273c439086a 0x13c3c7459380ce))) (q (q (w 0x68400e86928baf 0x60c0cd8987094a 0x104c21a896b02c2 0x134c3b3850b0a0e) (w 0xb6c2e285550df2 0xcc36086fb099e 0x1b7c09085928c0b 0x8c43c7832b009e)) (q (w 0x261c0b3897104ae 0x7a40d0805b08c6 0x5ec0bf869303ca 0x141c209860502de) (w 0x133c37c87670a16 0x95e01986c10df6 0x10d44b5819d09cd 0xf0426084ea89cf)))) (q (q (q (w 0x125423783710b0e 0x102424484ee8b27 0x10f427084db13a2 0x17cc3c885df0b26) (w 0x15742b0873d0f62 0x1bc436782570ab6 0x141c37e850d0dde 0xb6c2e1850b0dee)) (q (w 0xcc36086fb099e 0x1a4c0d4801c8813 0x6744c884a50d5e 0x10d44b581830336) (w 0x1d9c28585070826 0x17142aa86f909a6 0x1b0437d84cf05b6 0x1332244c6f50066))) (q (q (w 0x179c42187e70746 0x7940d081a90d5e 0x12240b7817b0d26 0x1be43b385070826) (w 0xcc36086fb099e 0x274427743a38dea 0x20cc248837109b6 0x156c39e87b10bbe)) (q (w 0x1b3c37a84670746 0x1bf428686ef0de2 0x170c28586f70a0e 0x1b0437d84cf05b6) (w 0x22144ea43a38066 0x119422689d10dbe 0x12441b883690cda 0x1f242ef849513ae))))) (q (q (q (q (w 0x1abc2ad873d09c6 0xe8c19e82570812 0x1b3c26782db0b86 0x143437784130de2) (w 0x142c37b85070dfa 0x95e01986c10df6 0xe8e0b089a50f1d 0x1b7c23189870656)) (q (w 0x6a40f189430dea 0xa7c14081a1089e 0x88411782310d5e 0x7f428d823712e2) (w 0x12942e286930402 0x1d9c26786f905b6 0x1bbc20986810de2 0x1bdc28386fd0a1a))) (q (q (w 0xcc36086fb0a16 0x1f142b4825703f2 0x13ac1e189d083c7 0x1ddc14f848b09e6) (w 0x8dc4b8822f0d5e 0x8040fe81ab0a36 0x12942e185c50d26 0x1d9c26786f905b6)) (q (w 0x104c34086f10d9e 0x141c37e850d0dde 0x1b0437d850b0dee 0x17c412b81f90066) (w 0x18e20d5c1e30bfa 0x146c30d8269027e 0x171434981fd040e 0x133c37c82db094a)))) (q (q (q (w 0x7e40d5818d0ece 0x142c37b86fb04ae 0x1bc401986c10a0e 0xda441540338d02) (w 0x6ae1f183ef07d6 0x246c12c80291221 0x66c0ce897b12f2 0x1e1c0bd843912d6)) (q (w 0x536243814c83c7 0x20bc41985570355 0x15f43d887eb0f22 0x119c16285790af6) (w 0x69c260864c8357 0x114427887770922 0x17343d887eb08a6 0x20b42bb85790af6))) (q (q (w 0x69e233829d0ee6 0x1b7a0a6c14d0ecd 0x19b403380db13a6 0x2024067805b1266) (w 0x255a100c29d11de 0x27840ac425782de 0x15e43d8827d0eee 0x9a62bd87eb0ef2)) (q (w 0x1abc49589070bad 0x261c0e381dd04d2 0x7940d0846308be 0x1fac273816f02fe) (w 0x1a0437886cf0af6 0x13b434984870da2 0x137c28941dd8df6 0x774160826989c6))))))))) (q (q (q (q (q (q (q (q (w 0x1bec34989cd08ca 0x13b419e86af053a 0xa04047822283bb 0x14540d0878f0aca) (w 0x1194238845f12be 0x99c271817f0922 0x177c16088b309ce 0x156c39e87a30aee)) (q (w 0xcf4357829d03ba 0x93c37d850f099e 0x121c36886810de2 0x1d9c276814d0d82) (w 0x6844cf408f8dea 0x8bc2f2897083bb 0x114c35781a10bce 0x119c276803310ca))) (q (q (w 0xa540ee86ae8447 0x95c27881a703ca 0x17f424884db09c6 0x17542e685630bbe) (w 0x1bec26786f90446 0xcc34086f10d9e 0x119c0a686930d82 0x19b2047c767011e)) (q (w 0x9b43968639016e 0xe3c16380ad0dda 0x674179857f04ba 0x139c21a830f0bd2) (w 0x12cc113868302ee 0x11f423f84f7096a 0x1b4437986af139e 0x133c37c8767090e)))) (q (q (q (w 0x77639e85390df6 0x1eec0da89530d05 0x8a42f3822f09f6 0x176c23a42298de6) (w 0x1dfc1b7829909c6 0x177c27482c5058e 0x8a435781dd0aee 0x1bd43b384cf0df2)) (q (w 0x1a4c36086810de2 0x1bec28286ef029a 0x720eec08f0dfa 0x60c114c5150a96) (w 0x794235816f12d6 0x121c0d4856711c2 0x7020c1c5cd0e7a 0x17bc14687bb0746))) (q (q (w 0x179c421822f09f6 0x133c37c81830d5e 0x1a0437886cf049e 0x1bec34984870066) (w 0x53436087670896 0x60e0ee808f0dfa 0xc6c43680370f1d 0x156c4138457062e)) (q (w 0x16142a580e9003a 0x145432b86ed0352 0xf7c1ee86af02b2 0x102c4ed846b07da) (w 0x139437c849103a2 0xda436f84cf09c6 0x9ac1b1836f06e2 0x1d5c27482c504ce))))) (q (q (q (q (w 0xcc34086f10d9e 0x15dc37d85050dde 0x15dc13185df0b62 0x1bf437d81dd0306) (w 0x1b040a68693011e 0x53605a825e811f 0x195a0c1c0750c35 0x776153891d01de)) (q (w 0x98e37c84cf0df5 0x23c37a82678836 0x26843f48154853f 0xb1c14a82610f76) (w 0x16c1af436f858a 0xe8e0b7843103d2 0x181a204c3930fed 0x1384207407180e2))) (q (q (w 0x15f43f58791092a 0x13942db444d8af6 0x1bec22682c709c6 0x147437e85050dde) (w 0x119c13481a6889f 0x1b3c37d81a7853a 0x9a601986810de2 0x5ec03a87d70d29)) (q (w 0x186c1b486df06c6 0x16c11c445186ea 0x1a4c0d4876b08ae 0x1d9c1b486df08a2) (w 0x9a437e85050dde 0xcc357844f06c6 0x21fc16042398896 0x17a42f0857f0f62)))) (q (q (q (w 0x138c16484f084d3 0xa54134849109b6 0x68437d8767133e 0xe54019846708a6) (w 0x11341b742698896 0x8bc37786fb0e6a 0x68449442c18ece 0x1d40fb835d0593)) (q (w 0x26c452436f82f6 0x20541ae444d82aa 0x18d4226806b10ae 0x1c41b786930746) (w 0xda41ba86df0c36 0x1d9c11782c106c6 0x9a437e85050dde 0xa7c22583950472))) (q (q (w 0x1b04019873d0b9a 0xf9c0ac4239811e 0xcdc15182a50dda 0x8bc27784f103ba) (w 0x1abc26d843f087a 0x119c41981a70922 0xcc34086f10d9e 0x55425787d0834f)) (q (w 0x195c37680e90a02 0x11941f683df07ba 0x12440e8840b00e2 0x138c27286df0c36) (w 0xdd414a823d04d6 0xb1c1b1837106d2 0x141437784e9058a 0x1bec3b381a70dfa)))))) (q (q (q (q (q (w 0x17f414f844b072a 0x8e42bb85b10bbe 0x1a0437886cf011e 0x11942ce408f8d82) (w 0x7d4037878e834f 0x6e40f9406f92f2 0x3a432b41d1903a 0xf741f183f10dda)) (q (w 0x1d9c13381e28473 0x1a4c24386d10dea 0x9a6360808f040a 0x1e3a034c0690fc5) (w 0xa8e037829f82fa 0x81434984870951 0x9a422586c1011e 0x25e44b942a584fa))) (q (q (w 0x8c40a688368583 0x25e403782c10386 0x1b443b3817b03e2 0x5360bd82c080df) (w 0x9f4152806f0729 0x186c102869303f2 0x112c360808f041e 0x78c3b3406f84d2)) (q (w 0x39c32b42a58da2 0xb0614a82a7051e 0x13ec18082ef0839 0x92c13d828f0ed2) (w 0x24e405a809b00ea 0x5ec0a688bf03ea 0xa8c00382330ece 0x1abc03482a5072a)))) (q (q (q (w 0x186c134844b00de 0x7e4102820f0d26 0x121c36886c1011e 0x1be03d81f280d3) (w 0x60c36f408f8372 0x177c419836906ea 0x7d40d084530b9a 0x536233803303e2)) (q (w 0x85410889df04b1 0x99c37a814d059e 0x133c0bd81e30df2 0x1bbc24386d10ece) (w 0x1bec28386fd0a1a 0xc4c1da414d80d2 0x1d43c7861b1386 0x1bec28686ef0102))) (q (q (w 0x20ec4bf83528307 0x177c0c186df06d2 0x174c2e685990f22 0x16c37a846708a6) (w 0x25e40fa82670342 0x1d9c0bd81e303e2 0x1bbc24380330da2 0x1a428386fd0a1a)) (q (w 0x19b20a6c14d03f2 0x1bbc4a180670262 0x84618b81838a1a 0xabc41783f10cad) (w 0x59c4b84215852a 0x257c3c781bd0462 0x8c44b242698ec6 0xbe4467878f0686))))) (q (q (q (q (w 0x10ec36f873b11ae 0x124c248836306d2 0x139c0bf826908ca 0xa8e24386d10de6) (w 0xa964c387ef0d49 0x8c40bf832b0f1d 0x12044b8896b0ee2 0xa96152816702c2)) (q (w 0x10e44a5819d10e1 0x118a167c43512d6 0x1840d0861b0422 0xb3c0b781e903ca) (w 0x1f144e782a50dbe 0xa8c2f485df0ac6 0x1a4c28686ef090e 0x133c37c8767029a))) (q (q (w 0x141c133833d0df6 0x2364219421180d2 0xa94134807105fe 0x1f1c3b842a38de6) (w 0x1cec43182f505da 0x21ea152c43b09c2 0x1dc419bc2ed0852 0x177c3e28183062e)) (q (w 0x9a423282a510b6 0xb3c1b4817f02ee 0x81c30d82a30dbe 0x1b44133833d0422) (w 0x14343778507090e 0x1be43b3814d0d26 0x60e03486fb099e 0x6840d4899f0d5d)))) (q (q (q (w 0x95c27881e5052a 0x158c233849109b6 0x17342fe85df0baa 0x1d9c0c186f50446) (w 0x1a4c37d84cf0df2 0x1a428386fd029a 0x161c4e888968423 0x177c247846f06e2)) (q (w 0x10f425642578bfa 0x95e2fe8257091a 0x8dc3bb89d912e1 0x8440fe825702b2) (w 0x1e442ef85fd0ef2 0x1b3c11185d30b9a 0x143437786810de2 0x1be43b3814d0d26))) (q (q (w 0x1bd423386fb099e 0x1a428386fd0306 0x13bc4e885528423 0x17342b185fd003a) (w 0x119c43281a90baa 0x88e16888b4803b 0xd642ad83170fd9 0x1abc11184310746)) (q (w 0xda426d86df003a 0x20cc248836306e2 0xcc37886cf0ef2 0x534349850d0dde) (w 0x133c37c84d30ece 0x60c37a84670df6 0x84403485070dfa 0x68410a899e803b))))))) (q (q (q (q (q (q (w 0x1ec443284530d5e 0xcc2ef85e10b9a 0x1bf4233850d0dde 0x1ddc0ac42158a0e) (w 0x17343c885fd04ae 0x7f423388650ba6 0x8e42fe888283fb 0x21443c785cd0c7e)) (q (w 0xd641af831700d6 0xd8c03882230862 0xcc41d848f0dbe 0x1bf4233850d0dde) (w 0x1a4c37a82150a0e 0x26c3c74223845e 0xb2c016828f0f76 0x8bc45a8635086e))) (q (q (w 0x114c3fd84ee846f 0x267c3c781a10472 0x5dc34182ad1392 0x10ec26d823702fe) (w 0x1abc11782ab0446 0x74103861b03fa 0x119c10882150ef2 0x133c37c81830dea)) (q (w 0x1bec0a686930ece 0x143428386ef0dfa 0x1a0437886cf00d2 0xbf4179401d8066) (w 0x1e3c44d892d08b6 0x13cc1f182390dda 0x8842fd84b5097a 0x11744af81a10502)))) (q (q (q (w 0x1bbc36886f30ec6 0x142c360829d0a12 0x7437b85030dfa 0x10d411c829e80d3) (w 0x126424b84f503a2 0x1424377806908ca 0x1bf428586c1053a 0x1a600e86f70a06)) (q (w 0xf041e182d90791 0x230c1f180dd0672 0x68437688ef0756 0x117422f8317064e) (w 0x142437786f108ca 0x22f42bb85a50df6 0x142c36085030dfa 0xbca06ec01d0dee))) (q (q (w 0x36c336414d85f6 0x24e41c987bf0dda 0x60e06786d10f1e 0x1bb41c7892d0299) (w 0x12f41f184b30b02 0x15a43d884f109ea 0x22f406e85770af2 0x142437786d10de6)) (q (w 0x142c360829d094e 0x1bdc45c85030dfa 0x14443540dd803a 0x12f41b184b70306) (w 0x1bf414e84f3081a 0x1b0428486ef0a06 0x1d0c3c7414d8a16 0xf741f182390dda))))) (q (q (q (q (w 0x1bf428486ef029a 0x1a520a6c0cf0a06 0x140be81838102 0xa04110814c8423) (w 0x1b0414e81a1050a 0x1bdc28186fd0a16 0xdcc406414d803a 0x13d420684c10672)) (q (w 0x1e442bc87b109e6 0xde443642158afa 0x1e3c19380cd071e 0xf741f182390dda) (w 0x142437786d10de6 0x7d2066c5030dfa 0x1e3c111c08102f2 0xb0c13087ab0702))) (q (q (w 0x33447682150c72 0x23c217861b0412 0x1bec37886cf0dea 0x140c37e829d03f2) (w 0x142c36085090dde 0x1ba104c01d0dee 0x1ec4034406f829a 0x106c2bb85790ad2)) (q (w 0x1be037878e80d3 0x1b443b782c10f1d 0x142c36085030dfa 0x1e7426e84f2829b) (w 0x1e3c4a0800c842b 0xa0445181a11352 0xe3c110822705e6 0x1b4437988b1096a)))) (q (q (q (w 0x15dc2b480dd0ece 0x133c37c823907ba 0x8541f186ed1136 0x1abc45e85790f62) (w 0x142c36086fb067a 0x140c37e85090dde 0x8de00e86f704ce 0x1d4c4af81a30401)) (q (w 0x12f4278846508e6 0xfbc4e885d9046e 0x1e443498861042a 0x15f403486df0f62) (w 0x1b3c45e80dd0af2 0x1bbc3b386fd0de2 0x1be428586c10a12 0xcf435786fb099e))) (q (q (w 0x1bdc28186f504ce 0xc9c43d40dd803a 0x118c3768303092e 0x6841f189d108be) (w 0x1a4c140840b11e6 0x15f403485690f22 0x12d416182210aee 0x12f426f84c309ba)) (q (w 0x1b4434086f10d9e 0x1b0428486ef0dfa 0x1bec26786f90a16 0x1bd4133833d0d5e) (w 0x37400e86f70a06 0x251c1c086388347 0x1e3c066823111da 0x186c1c3807111ae)))))) (q (q (q (q (q (w 0x1bbc10486930406 0x1d9c28586c10a12 0x1abc37d84cf0df2 0x140c37a8267067a) (w 0x33606e801d0dee 0x1a43418227057d 0x142c360895d088e 0x1bec26786f90ece)) (q (w 0x140c133833d0d5e 0x2252034c01d0dee 0x13cc3fc860309ca 0x13c4430880c8403) (w 0x15e42be87b10f22 0x9a424b887a8413 0x9844e888c70606 0x1464161863911e6))) (q (q (w 0xfbc1f582091112 0x1a434981fb0402 0x3740d180cd0dbe 0x1b3c37a8267067a) (w 0x1bf436886810de2 0x142437787670a06 0x133c37c850b0d82 0x1a600e86f70df6)) (q (w 0x1e3c251832910d5 0x133c37c821100de 0x112c00e86f70df6 0x35c08c406f8d5e) (w 0x5c03e805b0cda 0x1a04367878f0d2a 0x3363b3817b0d5e 0xc5c17a836b069d)))) (q (q (q (w 0x86c1ec84370c36 0x3344bc80ed093e 0x1bc36f886113ba 0x1d9c37886cf02f6) (w 0x1be411c83dd0896 0xf8c37686fb099e 0x142437783f10cae 0x7437b85030dfa)) (q (w 0xa04135869e80df 0x6a40ab846d11de 0x1bc349856711c2 0x1a0437886cf0d5e) (w 0x14e403484cf0066 0x15dc2e687c50ad2 0x1ec410a857d0f22 0x1bec26982c50af2))) (q (q (w 0x140c37e850b0d82 0x7437b85090dde 0xa4c16483d880df 0x195c037822f01de) (w 0xf741f183f10dda 0x15e42e687b1042a 0x1bf401982c50aee 0x142437787670a06)) (q (w 0x133c37c850b0d82 0x1a400e86f70df6 0x137c26e88a080df 0x8843c040cd8402) (w 0x70c3c78837128a 0x7c44bc82610342 0x112c3b3817b097e 0x8e403781f900d2))))) (q (q (q (q (w 0x1be428586c1019a 0x140c37e86fb099e 0x7437b85090dde 0x223c22b40dd8d5e) (w 0x68e2b485cd050a 0x1ac100c32906b9 0x1e3c1b186df0413 0x2744463840f10c2)) (q (w 0x18e40ac826109ca 0x16c444485190586 0x6a430d81a30aee 0x1a4c10181ff03f6) (w 0x1bc436786af01ba 0x1a43b380330d02 0x1be411c83dd00de 0x3341f186ed099e))) (q (q (w 0x1bbc28586c10df6 0x1bdc28186fd0a12 0xa43e64033803a 0x1744341878f03ea) (w 0x75415880510382 0x3bc147829307b2 0x1bb432b8033045e 0xf741f183f10472)) (q (w 0x112c03781f9019a 0x1bf436886f300d2 0x142437787670a06 0x133c37c850b0d82) (w 0xa600e86f70df6 0x2e408b83131079 0x19b40bf8635015a 0x33c071814d07c6)))) (q (q (q (w 0x77414787bb0dda 0xa9c3578657045e 0x1be40148295053a 0x1b0437d8767099e) (w 0x140c28586ef0dfa 0x7600e86f70a12 0xa625d85fb0329 0xce3d887c90cfd)) (q (w 0x24400d83050b05 0x13cc19d8039073e 0x46408b840b081a 0x1e442fe810d0216) (w 0x15bc2b485350a3e 0xa8406883f10506 0x1a61f288e48073 0x1be391892706b9))) (q (q (w 0x235a048c4650acd 0xf8c27940dd8fde 0x5361038832821b 0xca0eec72903cd) (w 0x332108c3e301b6 0xc641e6421587c6 0x8e620d894a846f 0x12e028804b0fa9)) (q (w 0x118c40e804d1249 0x36c3d3821084af 0xec0d584548423 0x15dc2e681a908ce) (w 0xee14e8205058a 0x8320d5c1a90501 0x25e1428281012e 0x2442106c0ad0e59)))))))) (q (q (q (q (q (q (q (w 0x246c12c897912b6 0x67443c426782f6 0x9ae20d889884d3 0x916122824904b1) (w 0xca14fc06709f1 0x8c446242a387d2 0x80c03081e6854b 0x134426a871e855b)) (q (w 0x1c841f18704857f 0xb2626887048583 0x1892165c2f5086d 0x75415e42cf89a2) (w 0x1e1216cc28f0526 0x1c9408c42fb80ba 0xc4e0fa875085fb 0x216420583af0e7d))) (q (q (w 0xea41d6868e8673 0x151c15443398672 0xcee02e878a8553 0xcea040c08103ed) (w 0xda4311433b8406 0x265219ec6e50c32 0x34c41f43439322 0xdbe0578334869f)) (q (w 0x26ba1b9c6450c8d 0xd3a1cac16d001a 0x1774146434f87ca 0x80c03088088747) (w 0xf0610288728757 0x18721e1c14f04b1 0xce21e4c62707c6 0xdac47e43e781b6)))) (q (q (q (w 0xf94268866087db 0x5bc130825c885f 0x10ca21ec1e9058e 0x260a21fc2e305ba) (w 0x2772223c00d132e 0x91c1e2444d8c1e 0x113e10189b8848f 0xf9a1e1c1530785)) (q (w 0x1c14390845187c6 0x115634b871888a7 0x1a1222dc4cf0dcd 0x98a236c0eb01ce) (w 0x5fc0aa4263857e 0x11be0d48880857f 0x462238c1d30729 0x19c4d9447381a2))) (q (q (w 0x11d635886e10cde 0x11f635d81a90e31 0x12061f287991215 0x1c12243c3c50051) (w 0x1c6439086611212 0x242c23a44898d76 0x1ae40d487168917 0x1af427c8678891b)) (q (w 0x684232837c891f 0x122c2de866686fb 0x11d4247840d0caa 0x15843d1851f0f22) (w 0x18340f4860d0ab6 0xa842dc89b288eb 0x19c43ef870f0cb6 0x18341a084750d66))))) (q (q (q (q (w 0x182c240861c88eb 0x197c24087028917 0xf9c4db83388903 0x2b4429442f885e) (w 0x444ca8486891f 0x121e26886468023 0x125e382834f0cc1 0x134432b834f0dd9)) (q (w 0x2bc323434f892e 0x2744c9449789a2 0xdbc1b487408933 0x1ba426886de894b) (w 0x1bec252871c8953 0x129620289750c8e 0x12b64c584d10d05 0x31e2a1852b018d))) (q (q (w 0x1b02164c2c90dd9 0x1d4a25fc6cb09a2 0x1ed2260c53703ae 0x1822229c4d108a6) (w 0xdbc32344c38276 0x16ec2a184d10f6e 0x4ec306811a89a7 0x4ec31244db815e)) (q (w 0x18dc49f884089bb 0x17d41f8866089bf 0x2fa275c4d109cf 0x1ba2277c25b111a) (w 0xb3c30d445b88b6 0x19842688656859f 0x195c48486f489e3 0x17d43da848909a2)))) (q (q (q (w 0x94c4b544f78592 0x144e3aa86f684a7 0x146608c85a712cd 0x134433b850b0949) (w 0x147606284a58952 0x31433584db09bd 0x16ec2a180c509a6 0x1c741ba84dc89a7)) (q (w 0x136e28584eb09a2 0x108c38885670d69 0x162c2a782e505b6 0x5a4179830305ee) (w 0x13bc16a82271316 0xe2c1c9838f0766 0xf641eb8327063e 0x134426a834d0f42))) (q (q (w 0x46c067806504c6 0x1edc06280af1082 0x16c42a1859f0b9a 0xf7426d840f0b76) (w 0xb4428e83ef07d6 0x5a4269840a82d3 0xb6c428871885ab 0x24942e28317064e)) (q (w 0x1b6c346871d01ae 0x33c40787b50f9e 0x19426a84d10a16 0x2bc420811b00b6) (w 0x16c42e685bb0a86 0x1edc16a81690816 0x21ba032c4530bea 0x1984258874707f6)))))) (q (q (q (q (q (w 0xe421c8363108e 0x88401680250c0e 0x97412c809d017e 0x1b6c346871302ee) (w 0x129413187b50dba 0x59426880af018a 0xef4276806504e6 0x17d2032c4ed08a6)) (q (w 0x24e2032c0650a0e 0x2c07d8409110e 0x8bc4d0825b09de 0x134436e80c505a2) (w 0x1ce419c416584c6 0x1c141a783e3055e 0x98c2fa822f02ca 0x19426880af077a))) (q (q (w 0x106c3ad40658a0e 0x5a6012863482cb 0x97412c84990871 0x72157c1770836) (w 0x81c3ae406580ca 0x184a16ac05d06ea 0x45c02e861d01b6 0x3442b842f78236)) (q (w 0x133c312430387e2 0x1c8401c86608673 0x1aec36d868d0e26 0x1c6416a871c869f) (w 0xfae35d87210c4a 0x114e35e81a90e35 0xd42155c2250555 0x25d21a8c5b106d6)))) (q (q (q (w 0x244cc4499880a 0x15ba252c00d02da 0x94c4a344b1912a 0x19603287b684a7) (w 0x18a2048c09103bd 0xb5430483030276 0xed410387bc83bf 0x2c05f430380ba)) (q (w 0x89c0de825b09a7 0x25ac0bf862d130e 0x88401c44db8836 0x59c09d89710c52) (w 0x5bc181860909b6 0x18f40f0841b12d6 0x192431786330c56 0x190209dc50b0c86))) (q (q (w 0x1924317813b03be 0x4ee032850b0c86 0xabc32082d50985 0x96411080390c52) (w 0x18ac31e813b02ee 0x192428586430c66 0xcda01cc0650c5e 0x16fc3f7844911ae)) (q (w 0x81c240413b8836 0xcf430684750916 0x88409f8405026e 0x13044b8832b065a) (w 0x53c4af813b02ce 0x142c20d896b02de 0x4ee46383810b7e 0xfac0efc4d10039))))) (q (q (q (q (w 0x4fc01c813b0a16 0x3744d442af8072 0x3760b0841b12be 0x7409f84d107d5) (w 0xf0c15780dd0a16 0x16fc01c8381118e 0x12ac44f40398a16 0xe409b8372855f)) (q (w 0xa84157413780ca 0x1aec38f8661069e 0xe409b81df0e42 0x4de21787048073) (w 0x4ea157c4990071 0x231c2df83c301ba 0x98c157850b0702 0x1bf416a86ae81bb))) (q (q (w 0xeec37a861b0dee 0x4fc157413b87d6 0x37428580390276 0x7f411440398f6e) (w 0x177c2fe87790eee 0x21942ea85cd0ac6 0x106c32081a908ce 0x18f412782530826)) (q (w 0x71c32386330c56 0x1924139826f0c5a 0x9d428586430c5e 0x191c32280650072) (w 0x141c032803904ea 0x214c39686588073 0x196032864681bb 0x163c15589c90019)))) (q (q (q (w 0x26840bb81650e2a 0x7843f48263116a 0x77c03282750072 0x5dc0cd84348073) (w 0x4ee3bd81e680cb 0x12c201cc5070071 0x10141a084f712ea 0x49e0938038827f)) (q (w 0x59616f83290785 0xd6403c82dd0785 0x5320b2c16506ba 0x189438e87190fd6) (w 0x103c2fa84d10b6a 0x16ec0d388e2829b 0xdd410382a10db2 0x1894330871d0816))) (q (q (w 0x17d43da84d109d6 0x142c202801d12ea 0x20a40b2419b824e 0x4fc0a68363067a) (w 0x1a2c2858039003a 0x25d40cd81270072 0x24da093c263080a 0x49a09fc3c302fe)) (q (w 0xe409680390262 0x184374412785a2 0x1e4090412d8c4a 0x5360f086108263) (w 0x1cca0b2c0b7134d 0x8942c6409d813a 0x69e00389388337 0x18fa0e3c4210b95))))))) (q (q (q (q (q (q (w 0x203c46941fd8466 0x69e00981a6844b 0x96c08f82cd051d 0x54208fc2d1045e) (w 0x98a129c0bd0176 0x141c01c8127023e 0x47e0eb83948073 0x1c22093c0d511f1)) (q (w 0xe42a041d788ce 0x5ec4b540398a1a 0x1abc1dd86b284df 0x1c341a7867684e7) (w 0x9be137875084eb 0xa3e0bd87db04cd 0xf8c20542ab8ea2 0xb362c8831a855f))) (q (q (w 0x13142a8800102e1 0x159a000c14b0a8a 0x614000841f0846 0xa140f581cb0476) (w 0x157c0d4876b08de 0x14ec29f87a3104e 0x1994339400181b6 0x6164b081f08297)) (q (w 0x1d420e5c2730d75 0x414f40398072 0x6b41ca423b80ce 0xc0e0b9897885ab) (w 0x5ec3ed82d304cd 0x5444c340398072 0xe6168803885a7 0x16fc0aa898f0785)))) (q (q (q (w 0xf8c2ff810c85a3 0x8960768224821b 0xc6e14882b7088d 0x111a19bc595123d) (w 0x192a18dc31b0366 0xb1219ec0f501d6 0x15fc3ab434f8ab2 0xeee03585ea86e7)) (q (w 0x16dc2dd84e306e5 0x12521b9c205081e 0x81427084e50bc6 0x101619388ce87d7) (w 0xf5a049c0930819 0x1154142441f8802 0x111e09a8646885f 0x2352237c0b70289))) (q (q (w 0x126c230447580a2 0x6e4195808f10d6 0xc0e10b8302811f 0x7460dc89c103a1) (w 0x57c0a9847712e1 0x21da23bc15502a2 0xa6c14240a5814a 0x12dc1d3841c8903)) (q (w 0xd62245c2310d16 0x28c25d449986f2 0xe1c10440a18142 0x126e11081aa8413) (w 0xb520c1c1790305 0xb560fa81f70332 0x24bc3be87d90355 0x6ae31287210d76))))) (q (q (q (q (w 0xcda255c0f70261 0x89c25c43378106 0xb7416f83588963 0x97c05b827a8973) (w 0x56c0a781530786 0x81436944c382be 0x1e42f544c58eae 0xb4e0ae82d289b7)) (q (w 0x13760a7815b12d5 0xb4a079c39301e5 0xccc1b042d382aa 0xb8400989148667) (w 0x1f543a8401385c6 0xf2e06d83ca89bf 0xc6406a82a10799 0x103218cc1a90543))) (q (q (w 0xd461b5806106a2 0x5ae0b5842712e1 0x84629d87a30421 0x1c2a271c13d0c4d) (w 0x1343ea41d783ae 0x35414d83cc89cb 0xdce1f58372879b 0x7d21f5c29b0ffd)) (q (w 0x1d2436444eb8436 0x13de3e9875089df 0x1322283c2670ea1 0x5f447d450b8f36) (w 0x13407381508a1b 0x55228ec99f1196 0x1c3a073c0eb01ce 0x142c41741d783ae)))) (q (q (q (w 0x232c026899e8a17 0x98411088008a6b 0x15160bd891b04be 0x26da2a3c783101d) (w 0x46a2a5c1170e5a 0xa9c279454f80be 0x9840fc850689e7 0x141e16284c90586)) (q (w 0xe722a8c8370309 0xd7a17ec0d105fa 0x77408d455580d6 0x1426941dd80ba) (w 0x155e0c381e489a7 0xf400f81870391 0x4640f481e7012a 0x8f42a185630236))) (q (q (w 0x71e0c781c6807b 0xb120e4c5570451 0xf62bf82c7007a 0x8a62bf85630879) (w 0xf6221ec00b0ee9 0xcc2d9455781f2 0x8b404d82928067 0x15664818360845b)) (q (w 0x322adc40f0d89 0x15760db88211046 0xe222b2c17b0871 0x244c443898116) (w 0x6c447f4009801a 0x1ec02941b18012 0x159e194885708ea 0x80218dc0f50635)))))) (q (q (q (w 0x152c358420180f2 0xc3421940dd81ba 0x83c249430d90f6 0xebe1d781168867) (w 0x8722a5c32707b5 0x24322b7c16302ce 0xdec1ae835f063e 0x15c61ba840c863f)) (q (w 0xe841e980a30329 0x160626a801c8743 0x158c0f4816f108d 0x722c1c40d0b76) (w 0xee42c4458589ae 0x3fc1eb458b876e 0x56c10e40ff87aa 0x8140f2421d82ba))) (q (q (w 0x95e193825683cb 0x2c07d85ef0661 0xf5e13888c087ab 0x16360fc82050625) (w 0x16461ec881107b5 0x162109c2130789 0x7dc3a84059868a 0x3f40758340868b)) (w 0x166608d87b68b27 0x1c3c37183190cb5 0xd0435986ff0e12 0x633)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,5821333838919109726230351664373774),(1,14499438098204019736582),(4,68915929865478614002499726),(6,1026919682631073931),(8,8966144560396730990760),(9,133603750527158),(10,657604719695413264),(12,1188999232510689289),(14,86),(16,109962371203209),(17,109412682498185),(20,1094498968896159890),(25,874059116546623953578809065498),(28,1581239),(29,2535581007247792759327058047754287),(30,8782530966338704686193726175043598),(37,111612712575115),(44,111611974221965),(50,124257096310953),(52,12765583798204147130397),(55,72543814313632103021019278),(56,114363102011527),(64,932341341542989959),(66,62871780463815627174445190),(71,1085496716705521803),(72,60151380338080115905612708876753788975),(73,16617317568851476198115683360619905053),(75,52174511276858908223245567086349860904),(76,1139545412208287850),(78,103366643605651),(80,133605830647955),(82,116010826260627),(83,25942769225122153660684405521167855167062856146970),(89,1288077325875011598),(96,8301854575722788700294),(99,1072082975572320985181528924174),(100,106397794988025603334725646),(102,4612231007314788229180),(107,123615100291544634567647238),(110,10552519497145680912406),(115,1022419930287661190),(116,1094495670428213395),(121,1094495670428229779),(127,66499000698567076326113426),(128,981886983818403975),(134,4612208489316584456252),(143,1067478468093370536),(147,3579078226249758760989),(150,927820696128970767),(152,932332544376094859),(155,65893320060420229052424223),(157,1771099123350428139534),(159,7158165463546727645322),(165,747786512751789650465547075598),(166,1080969473349263407),(167,873790146729820294),(168,873792345753075846),(169,873796743799586950),(170,124804368777350),(171,155186539079191546771280519075977541050402),(172,14905419600110310195234),(173,873791246241448070),(174,873793445264703622),(175,873797843311214726),(178,824246153117777944),(180,8965959893569615552647),(181,138554774429874),(182,107214464712872),(184,1324087979945549830),(186,127558516859049),(192,819750800968704134),(193,70729798237272470224715911),(194,8633913992795529773222),(197,1621361843598065703),(202,119860996235410),(205,8966135536155247419546),(209,1022604971449958754996294475818),(211,1099011909875818634),(213,5111627780968255276051519481724975),(215,72844938756707060769087634),(216,596758131740044746872449204366),(218,8966176069101918019757),(222,837765199746654346),(223,1053944579064430763),(224,1053937981860438154),(225,1053944578930204810),(226,1053944579064422538),(227,36271648728984866989113378),(228,50180385222982426264936842372453842978),(229,123157785288762),(230,4612122915974116999197),(232,1135036313881665675),(235,9298240005718076661856),(237,9298240006267967250602),(238,1771099123350428106769),(239,121),(241,1080988168403476655),(242,11142342363015744405542),(254,9003105611335123452051),(256,986402681496264843),(260,1085487920612253835),(261,123616834470152191827386402),(262,1288112512663248927),(264,710651029405472784137509625887),(265,72846193157825370428661928),(266,4612231007314721120316),(268,72846045570359781437407376),(270,594269858843580798572375916678),(271,8855301946026721869968),(273,932345739992227975),(274,8412701696994047139979),(276,130872972157190267312922638),(278,842273747041968275),(282,837769598330101899),(283,264946977058585754074440089626),(284,1094503915893080198),(285,282282671080404632232341659679),(287,1490998),(288,14020966716625669070901),(290,103916131229862),(291,1103507265045233832),(297,7158160953350030549130),(299,71032804635591001771622539),(305,242),(306,1441187618846318617),(307,873799495061995695),(308,124257230577833),(309,1139544312159592629),(311,1080988167665156142),(313,1008908579233275962),(314,76170591614823062465085490),(316,105565532872871),(319,109411734719749163661615131),(327,101167352119471),(335,10551947481162623344671),(336,309517351981630540618521722909),(337,1032515441575152628214060523546),(338,1094498968963309715),(340,2515266397298923014271456770277404),(341,101167352119342),(342,11142189240628413808657),(343,1585335794821455960),(348,1135012671898730652),(349,131957033410728),(351,1022417731935420554),(352,1135026960918650973),(356,1785946),(357,15570616391),(358,15052948530999511834634),(359,1179664),(360,76171292595615206279823494),(361,76171182131329593450250374),(362,68915671633582329186009230),(363,262473514905463726972644950026),(364,76169411027718040785748122),(365,23757471843),(370,14499591248083033849922),(379,86446239720610822038478870),(381,1771099121151404851217),(382,2398342468350616248334),(384,113263121064070),(385,1085468127255666827),(390,1044959372391334082),(391,15168250022),(393,96768164479022),(396,5111746643766496111482519551737903),(397,76472970648196653763518603),(398,8412701700842472407194),(399,68916852346815081218187406),(402,76473524235186243129000075),(407,981897982156300426),(408,8634062630277010899082),(409,70730204160229230425260170),(410,1288072927291629590),(411,7637740263871517638790),(412,9664618512),(413,2398346971400487747601),(414,842258351797813276),(416,1135030266030686301),(417,73450619205672484170268844),(418,93469629595694),(423,2398346971951317467174),(424,3579082724901046837265),(426,12322780866295170981919),(439,10551929466763308425241),(441,4464621025927287545903),(443,8412728724089973891266),(444,8892357580805304344770),(445,8412670175645416308881),(446,71635164107590728847581198),(448,1094475876802961555),(452,8855446076609772716209),(454,76472970792327787375550618),(458,1026919682631098536),(459,133055538421906),(462,1441187618846277661),(464,14832787611),(465,8633923006042299809964),(469,2914878330610391531537),(471,1288077327754059802),(474,1585329197751664657),(477,1058460275534078091),(479,123155503587415),(480,111225344855148633803726895),(481,7158165463545855164550),(482,1026919683100868776),(484,9298140877039728304144),(485,12765561280206010277919),(486,27808651491859996669722653),(490,8634062628076712738963),(491,842273747780182166),(499,3579082731498989117471),(501,1855518784564428829),(502,309514329630133965006056054801),(506,8412728729038447247554),(508,8707921672960638042284),(509,8412710713539151020189),(510,76472970792326687528386754),(511,9298240006267967611082),(514,71032730817082911062605962),(516,1094495670428459155),(522,124258706907271),(523,16443482301),(524,8855202846491604951089),(526,138554908508345),(527,1139531116342124698),(530,2434178864865468816020628893401122),(532,131957033337000),(535,777497073694638756173210673178),(537,13577312604387119996945),(542,873795096478441611),(543,1900739),(545,1621361843598065704),(547,86321394548760),(548,1135039063399170220),(550,20771215915288153484462613428554760226),(551,32342123274879160088256529),(552,4612122917624860860447),(553,9298212957725321977899),(554,1053944579064004651),(557,16242032718),(566,8264983604474263158880),(567,67706930272389691704795280),(568,1026919682966642856),(569,1288061931101593614),(570,114363102224523),(571,73451135930684825226264710),(572,8892398125847945052354),(574,1053944575439527979),(576,11584848044703789326362),(577,1080994218401956011),(578,1080959577744744497),(579,10201260056),(580,777502515631912647754544775215),(581,76171292748752439500595347),(582,8855491099955487432747),(583,1288112510515535901),(587,83568722436119),(588,72846193301955953345216706),(589,11585361481450796834863),(594,1026919682631073959),(596,1687630),(597,986402128519151755),(598,12081004712),(600,8966135550450710536373),(604,13960339651),(607,1572928),(608,133606435012781),(609,58639986625279972223303814),(610,4169256925423617753102),(611,12885614656),(612,1441214007528095791),(613,9298023757610624966720),(614,138554908508340),(617,86871620378763),(620,1837534626315943990),(621,1058460275534192779),(622,8855455075558797426822),(623,100616723611694),(625,1135030811692597264),(626,824254949479268491),(627,1134992876058189917),(628,124523824041332732282282032),(629,1085463728604979342),(631,8855301932278463569979),(632,1277980),(633,14020088509750529499165),(635,127556637876270),(636,1288079525166702606),(639,1080944184179867760),(643,11806790006114720686140),(645,37783101309053562094321711),(646,96768768483463),(648,14351864145614343323654),(649,1966192),(650,14315123789751604543522),(651,14942159955973048975366),(652,32342160285471891861487630),(653,15089887040847405711394),(654,73449401725068868234485894),(655,3514655),(656,3547451),(657,3579064711052628901902),(659,3350797),(660,3514641),(661,3547409),(662,128105386942614),(663,3547417),(665,3416349),(666,1094478076094898315),(667,133606435012778),(668,3383583),(672,1835104),(673,3547423),(674,55314813283370765346365466),(675,986395533261389980),(676,3187043),(677,1058466323049865370),(678,37782916774043986845720624),(679,1288072926217814033),(680,579413973687921528972961431704),(682,936862535235281035),(683,990912328102273183),(684,8634058125027579117706),(685,12987516739767077830720),(686,68915671611061580860604555),(687,3481903),(689,3547439),(690,124258102993071),(691,8080610766818475344011),(692,3383611),(693,2744635),(695,1080969475833340078),(696,1585329197751697425),(697,990912328102273181),(698,702641815480746012),(703,3547457),(704,115),(705,517519688522807315472920731662),(706,55),(707,14942313105852063088706),(708,15052993570294320398402),(709,123314123386405015691821122),(710,747675611052908593),(711,80273610948728),(712,76170591763467142023053466),(713,9298167922280885215325),(714,113812541137055),(715,4169319985712931749905),(716,157240766152718),(719,3383639),(720,3449175),(722,3383643),(724,32342381650910976496230442),(725,2842939),(727,1099011914909565140),(731,4169432588351825379376),(735,16913424579),(736,1441187618846343197),(742,3383659),(743,2973999),(755,1099011914909311159),(758,8633918497494601515146),(762,2064508),(763,1080989270062727366),(764,4169450593402942357552),(765,133605831123122),(768,1292583126337929242),(771,114363101986951),(775,123617277192009961460531234),(779,1022417731398590602),(794,1094477526070509718),(809,1053937981860438159),(829,819735405792378934),(834,1008886590141939808),(837,1094475876803010707),(840,986391134678106271),(842,8633913992245169733770),(846,8855364996965891448886),(848,15033876576),(852,16912924796),(874,2398346976348290105366),(913,113813011112078),(914,2629919),(915,176473696845846),(917,157784281153584),(918,1288079525166702614),(919,10552519497145815859222),(920,6420237140058287759494),(923,157784281120816),(925,133606435258566),(926,3383599),(928,157786428866640),(930,1094475325906346131),(931,3579064711049407315990),(933,1094478076094701715),(934,34156139369243293977493518),(935,15704342615),(936,1425454),(937,133606502392010),(939,1441214007528063023),(940,13614057440757258764296),(943,8855419025868775497821),(944,15033172055),(945,133606502391978),(946,1491031),(947,182),(948,108863933530281),(949,11142315338119512449038),(950,127556637810823),(952,9298253519816232632522),(961,878304192523108507),(964,176473696813070),(965,2398346971950243561486),(966,8855455078859748524200),(968,3514721),(969,2892097),(970,176478126571600),(971,29319845686888028321480733),(974,3579082729848245289008),(975,3579082731499056414794),(976,14765744323),(977,3416379),(978,2580767),(980,12886392896),(982,100617260753046),(983,2892119),(984,3416445),(985,14315123807345938333762),(986,1523770),(987,1294366),(988,133606032556210),(991,932341340804694166),(992,2398346971951317434382),(993,100617126535310),(994,3383631),(996,3416411),(997,133606435078322),(999,229),(1001,127556637876399),(1002,100617059385486),(1003,936862534228893835),(1004,1134992872366907451),(1005,1597606),(1006,2398328957551734079502),(1008,8707921672962785788108),(1010,932347939015483531),(1013,3481969),(1016,1080987070167130256),(1017,58639691477383589835980938),(1018,1441187618644942865),(1022,102816753819802),(1025,1094477526070542490),(1026,37783101309046965024546833),(1027,11142315338119445266446),(1028,2398346971951317467150),(1029,936862532081139847),(1031,14698438810),(1033,2398346977998698528794),(1035,15975812724019299606550),(1036,129207784136843),(1038,129207784038539),(1039,3481963),(1042,788221204657979531),(1044,114363102126215),(1048,1103487474238554264),(1050,7084252354570109820987),(1051,105565532823704),(1052,1094498968963555482),(1056,1288077324264357913),(1057,1094498968359362743),(1058,3579064711049407315982),(1059,14027399334),(1060,134156727967954),(1061,1292566082363932698),(1062,1441220604597829661),(1063,986391685037965471),(1065,1288061931101593622),(1066,1013413832088191132),(1067,114363102093451),(1070,8966176068551893532811),(1071,132506319249577),(1073,1094503917638238408),(1075,1585333595798167632),(1076,73450914385104509913620614),(1082,824256049930616982),(1093,594278926414552331282430550159),(1096,12765709898993713274909),(1097,9298253517066983866578),(1100,1139544311555612853),(1101,1085496717980950733),(1102,1585329197751664719),(1105,124258304319623),(1107,29319845722916825340444701),(1108,138554908508349),(1109,1585335794821431325),(1110,3579082725447916797974),(1111,7637780809464249835658),(1114,1094477526137757862),(1115,175934276116528),(1116,1085496717980852429),(1117,1441220604597854264),(1118,1441220604597854256),(1121,37782510941183410327478320),(1124,4612208486566060294173),(1125,1094478076094898330),(1126,117269494144196338226946082),(1127,8670987639222433071242),(1128,4169450602750334599185),(1131,1058470171206344843),(1133,124258706972807),(1134,127557241856135),(1135,8744783628215627874498),(1139,8966198612941329727686),(1140,1103513866007642316),(1141,116009685147786),(1143,4611978784841981575194),(1144,29319808829428677921341469),(1146,851283146058317978),(1152,932356186829086859),(1154,1094478076094660755),(1159,1085481323207401670),(1160,873796744135131270),(1163,8633913992245169840270),(1165,101167352111254),(1167,7158124910807975280774),(1168,1017922379652120710),(1169,67707557569739948162424879),(1170,68916852324294334302339214),(1172,1630414672719790122),(1174,15167774855),(1175,11806479192865622056977),(1176,1139531115805270173),(1178,124255955247239),(1181,129207784546474),(1182,13577312602188029493265),(1184,1085496717980573866),(1185,12322934001327489499150),(1187,1135040711928258738),(1188,7158151948349799022735),(1189,124258639724678),(1190,133606434980006),(1191,133606435258534),(1192,8375664084311025746090),(1194,121510666330258),(1195,15167963241),(1197,96768768532615),(1198,1085496717980590253),(1199,129758144512139),(1201,1053944579802652841),(1204,72544220164515873135370411),(1205,131956563312806),(1206,8043735295270669844679),(1207,9298253512116161364118),(1208,1135040711928217778),(1210,15033630809),(1211,9298212923638247186507),(1212,96768768655499),(1213,128104850071694),(1214,58639839069350577686372486),(1216,58639654547857848767987850),(1218,101167352135855),(1222,13355924648408021327914),(1223,9298253512116429856951),(1226,124806650757288),(1229,8412526040113757872262),(1231,1094478076094898346),(1232,1094477526137757831),(1237,19647258430254539801411598),(1238,846779546028318867),(1240,981870484633411611),(1242,711654509138894875),(1245,1630414672786972714),(1246,10551947470166701629457),(1247,1441187618913378321),(1250,1099011912090706067),(1251,2398328957001978265617),(1253,1099011913835569335),(1262,123315045737123898500644930)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2574723,get4 s2574723 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2574723 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x14e406983af1121 0x15dc33b83af8b4a 0xe7c212459d89a2 0x42c279824103f6) (w 0x99c29885fd0ea2 0x1a3436e80d3075e 0x135c33b86a70e26 0x9841f484d109aa)) (q (w 0xa9c162818d03f2 0x13442ce86cb109a 0x9ec05c86348217 0xad428e89a102fe) (w 0x42c26886610dba 0x99e0b0816704c6 0x71a1a9c36d06a5 0x1a9a183c491060e))) (q (q (w 0x99e26884d704ce 0x15dc06785391081 0xb1c33b87fd0c8e 0x98416a827103f2) (w 0x109c0bd88b503ea 0x17ec20e80a4873f 0x8bc2f388430052 0x98c268839e814b)) (q (w 0xebe20d8262873f 0x5dc1ca82b10cc1 0x134c13b80108563 0xac445a8635048a) (w 0xe8c26885ed1006 0x19da212c263045e 0x98405682c30e4e 0x1982248c8b50c6a)))) (q (q (q (w 0x124426ac17f01ce 0xe8c14a8425019e 0x134402d839f075e 0xe7e2138263045e) (w 0x13b405284d109a9 0x256c0e043a384c6 0x267c20d80e703f2 0x19dc33087dd0a6a)) (q (w 0x124413080ad052a 0x33c1d188b50c6a 0x13b4052839f09a2 0x1e2433b43a384c6) (w 0x18d413080ad0586 0x1ff41ca4425916a 0xac421244918326 0xe8c4658803052a))) (q (q (w 0x1d940528427073e 0xf1c268826304ce 0x1aec263810b09da 0x6e43ea40a589a2) (w 0x42e04185951302 0x6e616e82df06c1 0x99e1b0833f06bd 0x12f427388c90cc1)) (q (w 0x106c2f681fd01ce 0x2d4130898f0f5a 0x1b2c11782d10702 0xcc20640e78e42) (w 0x164c07e83630e0a 0xce39080cf10ae 0x9140068277090d 0x17ec218801d116a))))) (q (q (q (q (w 0x124028837906c2 0x8bc0b5847503aa 0x3629a85030b7e 0x3414981df0065) (w 0x140c1178535052a 0x9ec26880e6801b 0x744e581770496 0x26c051825f04b6)) (q (w 0x191a019c2d1045e 0x3400e84d101ce 0x215c149400d8a06 0xcec3a840e788ea) (w 0xe1c251861f0fca 0x19c429a829501ce 0x2b405a80b70d0a 0x17433842b1845e))) (q (q (w 0xa4c30f89ab01ea 0x6cc14a83871246 0x6ce117853501ce 0x12f432d83411191) (w 0x17b40fe846d01f6 0x266c13081b305a2 0x1d4420d816f02ee 0x25bc12f825b07ae)) (q (w 0x1c3c31d82b10f5a 0x140c0b5800d0d8a 0x124412f400d845e 0x75411781a7138a) (w 0x1c120d9c8cb1006 0x12f420b810d0812 0xcc46582950366 0x1c84117816b05a2)))) (q (q (q (w 0x1d442bf89be8067 0x103c31287e50b76 0xa541b183870946 0x1344019853501ce) (w 0x131c281801d045e 0x34062801d12ea 0x28c0d9400d8a82 0x127430340339396)) (q (w 0xbfc31a8437004a 0xb431a40c582fe 0x314006410d805e 0x3601c85090952) (w 0x1da421b88470851 0x8bc015802506be 0x5fc12f40c5821a 0x5a2062c22f018a))) (q (q (w 0x3142544027804e 0x75404e40c5801a 0x141c2ad4169845a 0x168c2cf857f0b62) (w 0x13ec4e5838b0766 0x5ae14a83bf0a1e 0x134c0b5812910a9 0x914056800f003a)) (q (w 0x10a421a416b8a6a 0x144a0d9c277132a 0x1c8c17a81b302d6 0x754024805106c2) (w 0x22d411780e706c6 0x22b20fec535048a 0x1b3428286c507ca 0x194408b853b0546)))))) (q (q (q (q (q (w 0x5aa13bc6690d86 0xa8c33c82b70366 0x14e408b833d0cde 0x9143ab85770af2) (w 0x9dc17a804f0e46 0x14d414a80eb01fa 0x1d4407a80ad019e 0x8bc149804703ee)) (q (w 0x19d20b5c8b504c2 0x9dc0b582c30e4e 0x3f4027804706c2 0xa4c06780eb01ea) (w 0xa5445a826103fa 0x8bc07383630a6a 0x1d7c206416b815a 0xe143a889230992))) (q (q (w 0xb140fc8419087a 0x11c0268363001e 0x10320d9c5b10aee 0x19e4282867107ca) (w 0x15e42be82a30f22 0x7e421e875083fb 0x19bc0fe82c50992 0x14e408b8675067a)) (q (w 0xa54007822f0366 0x3ac06783630a6a 0x3f413b80fd01ea 0xa5406780eb01ea) (w 0x8bc07383630a6a 0x10b44cd40e7815a 0x5dc21884b50336 0x754024805106c2)))) (q (q (q (w 0x8bc0b580e71006 0x26543dc40e78a6a 0x8bc40181d50922 0x263a075c2490326) (w 0x5ae11784b509f6 0x13c02383610862 0x39c12f825b01d6 0xcca073c22f0a6a)) (q (w 0x3ec25787cb0862 0x1074178825f01d6 0x109c0aa803309f6 0x19e20cdc22f04b6) (w 0x464337864b0546 0x6ce2bb85790a72 0x1b3408c82a30a75 0xb0c33486510d86))) (q (q (w 0x3c40cd805b0366 0x13ec15a80cf01f6 0x2654130829501d6 0x39c0aa80330496) (w 0x97c12d8193084e 0x1314334419b845e 0x158428f81190cea 0x1564130805b03d6)) (q (w 0x3ec0d087510862 0x26b43a581b5019e 0x26540cd88cb133e 0x109c0aa80330496) (w 0x96c0c9816f01ce 0x53a07dc22f04be 0x5ac17088cb0142 0x97c12d80fb1086))))) (q (q (q (q (w 0x210a07dc0e7045e 0x64e0a8815505c2 0x22d204ec99f013a 0x5ae421816b11d6) (w 0xcc12681690685 0x2740b5842702aa 0x7020cdc0e701f6 0xb0c26341b38836)) (q (w 0x16c2cc85390aee 0x98412a81b305aa 0x2ec0b4824d0336 0x55400e8033045a) (w 0x27414a816b084e 0x12a407380fb015a 0x360068039018a 0x96c12f80eb1195))) (q (q (w 0x10ac08f4033845e 0x2162aa8084818b 0x10f2073c00b034d 0x14d404e40eb801e) (w 0x3ee1f482a0813b 0x2208fc43f0619 0x11c272400982da 0x216002808482d3)) (q (w 0x95a0b5c0f50ab9 0x1dc0b5416d801e 0x80c395811882d7 0x80c0ee419b80ba) (w 0x6ce0958612834f 0x6d615b82b31329 0x70639188df06b9 0x77623980d11095)))) (q (q (q (w 0x7f614e821109f1 0x846317826d0d75 0x40a116c2350379 0x64443a42359032) (w 0x40e02381028323 0x1baa124c9770e0d 0xa9c35e425587c6 0x44a12bc7d90c9e)) (q (w 0x1b8201fc03f0206 0x85c109410384aa 0x50e03581428427 0x118a12ac29d0a99) (w 0x892062c45d018a 0x4d401142258652 0xe0c23a4277811a 0x1b241b486be8543))) (q (q (w 0x103c1b389dc8547 0xc1405342b18816 0x34c4da864e814f 0x1b72069c9b10d62) (w 0x5ec3a842b389a2 0xace15986d0856b 0xc0215bc85f0ecd 0x67421b42d1821a)) (q (w 0x10ca16ac177116a 0x29c205430586da 0x16c416282c3081a 0x14ec29c85330aee) (w 0x49431240a78536 0x13840c5430d8cc2 0xc2c3ac84948317 0xbf4359430b8612))))))) (q (q (q (q (q (q (w 0xbf632d86710d8a 0x26e118809b0f59 0x7d40e1807d08ed 0x3ae0d781f101d6) (w 0x25243d688251301 0x3ac10b84ad044e 0x134436e8263035e 0x26c3b3817b003a)) (q (w 0x282075c2630ece 0x15a41f542178836 0x85c22a833d850a 0x1a2c27882610536) (w 0x1ed4067826301be 0xe400e84d10d96 0xa6c19e40df8ece 0x53c13080e109e2))) (q (q (w 0x33c12f825b02fe 0xe436586dd0f6a 0x134422a80df0ece 0xe1c312433d803a) (w 0x23bc374820310ae 0x3dc27882c901f6 0x140c261872101c2 0x1b743da80cf017a)) (q (w 0x1d443b380390d96 0x3ac22a871901be 0x24207dc01d09a2 0x1040bb84a505b6) (w 0x4fc12e8549009a 0x9940fc8261119a 0x13c415c88ef0b82 0x33c13184a70f9e)))) (q (q (q (w 0x1b2c36e87130f6a 0x1d443b3868d0072 0x74268872101be 0xb3c10181568083) (w 0x38409f812504c2 0x140c390829d0082 0x1b7436d84a7049e 0x1d4434680390d96)) (q (w 0x1d9c113871901be 0x15dc2b6881f04c6 0xcf411082870ad2 0x3ac22a80cf01f6) (w 0x1063da801d09a2 0x48c365812b0355 0x88428180410c8e 0xe438c80fb067a))) (q (q (w 0x1d443b3801d09a2 0x139c1a8404181d6 0x140c16785410246 0x9ec254812b025e) (w 0x97c21c822705fe 0x4fc18b80bd02fe 0x206415b88cf08ee 0x1d4406f80410836)) (q (w 0x1b7401c826301d6 0x1063b3801d09a2 0x4fc048c26912d5 0x25aa020c7670082) (w 0x10e4016894f0a5a 0x20642c7876702fe 0x37e13182170836 0x6841aa856b050d))))) (q (q (q (q (w 0x25744a083170ea2 0x12c411083c5018a 0x226c179838f0bf6 0x1edc11a80df056e) (w 0xbfc3da84a90082 0xc3c21c82f5021a 0x206410b858f02fe 0x1f3c13187670836)) (q (w 0x118a020c6dd019e 0x131a06fc45d06fa 0xe436080e18072 0x3ee138847081d7) (w 0x4be101805d0079 0xd34006c00d04c5 0x8d619088ce8357 0x9a645d87250e59))) (q (q (w 0x60a138c0251015 0x8142db4183800a 0x28c04f8032850f 0xade11788430052) (w 0xae6195847508c1 0x87a03bc0770ea1 0x13c148421f82c6 0xa463b1853709fa)) (q (w 0x24b40fa849f0869 0xac49a417d82fa 0x5fc048825c85b7 0x10d40ce896a8123) (w 0xc540cf8428833b 0x2ec05e8574833f 0x97c14581f68177 0x97603e81790242)))) (q (q (q (w 0xa2e3ab87931139 0x1aec38c8455046d 0x5ac0db88f4846f 0x90c238416b92fa) (w 0x55403e8694862b 0x97c0c88314867b 0xef43cf41918fe6 0xa6113802884bf)) (q (w 0x1a9a0c8c1ed0321 0xc29241ed8b0a 0x5b60b684048007 0x8660fa84eb0431) (w 0x243a18ac2430f59 0x7644a8433f85f2 0x5ec0f88985051a 0xa363b1826283b3))) (q (q (w 0x70c0ae80b5106d 0x89c10941c38072 0x472109c985051e 0x12da000c00101b6) (w 0x8844c2411d9062 0xa3e130828e8687 0x1eca1a8c94d04c5 0x1ba21aac3df07c2)) (q (w 0x1d9a1bec62500be 0x10b412343818072 0x77602e81dc848f 0x98a1c1c4bb04c5) (w 0x13ec45443859006 0x12d42fd8905073f 0x1c62050c2330142 0xa741414233900a)))))) (q (q (q (q (q (w 0x89c131428381b6 0x8ae1158262844f 0x98a1d1c4b304c5 0x26413143c5896e) (w 0xe3e1c782628133 0xe5a1c8c39104c5 0xe4c1314397894e 0x8be11782628727)) (q (w 0x98a118c23104c5 0x20e413143d79086 0xfae434826287d3 0x98a202c85d04c5) (w 0x224c13144098c6a 0x106639d8262882f 0x98a20dc68b04c5 0x1d4c131441d8bf6))) (q (q (w 0x109e2d78262884b 0x98a215c8e704c5 0x1dc413140e981d2 0x10c64a38262885b) (w 0x98a219c98f04c5 0x218c131443592e2 0xc961928262887b 0x98a21fc9a104c5)) (q (w 0x267c131445d8bce 0x118e45a826288c3 0x98a236c5bf04c5 0x39c13144879396) (w 0x9ae135826281cf 0x98a248c89904c5 0x130413144a38a6e 0x116e253845a895f)))) (q (q (q (w 0x98a253c84904c5 0xa94131448b8916 0x11de23b8262854b 0x98a009c01304c5) (w 0x4413140f381e6 0x12c646582628023 0x98a0c9c19304c5 0x27413140338066)) (q (w 0x9e0138262813b 0x98a086c10d04c5 0xb4413142d585aa 0x7f60fe826285a3) (w 0x98a148c29104c5 0x85c13140298052 0x26e04d8262842f 0x98a15bc2b704c5))) (q (q (w 0x84c13144b38e8a 0x8e611c82628427 0x98a08ec11d04c5 0x13bc35c40a18142) (w 0x2a6054811284c7 0x19841f28093024d 0x1c4c346870d0d96 0x1a433040938d76)) (q (w 0xc1c24940698e1a 0xdbc1de8740860f 0x198406a8704896b 0x264bd800881ab) (w 0x246a25bc1551295 0xb0438644bb916e 0x95c41a86cc8583 0x1e0c1fb87a0897b))))) (q (q (q (q (w 0x1ac1bd835a8983 0x131606d860086b7 0x135630e861305ee 0x1aac262c4c50e59) (w 0xe3c17944e18d86 0xb841388267108e 0xcca133c7cf004a 0x654178827186a2)) (q (w 0x10e40aa802504ce 0x12c199c8eb013e 0x19640d484808097 0xf3c36187010d62) (w 0x34c29d87a30f92 0xcec27040d381ba 0x44c09a829509aa 0x13c025875101a6))) (q (q (w 0x2b418b832b008a 0x1edc26980390716 0x6ac0ca83a512aa 0xd82022c09f0666) (w 0x294154404b80d6 0x69c11e8187034a 0xcec10189c705f6 0x1aac35b804b0c26)) (q (w 0x7435886b50cfa 0x1b0a025c9010ea2 0x1740d481a70002 0xfc1b040018ea2) (w 0x4363833b052a 0x93c16789010ea2 0x41401c804b0072 0x1cc4251403f826a)))) (q (q (q (w 0x4d401f83610097 0x12a01fc901000a 0x2404002836100d6 0x1c1403487b48097) (w 0x13441c58505009f 0x1d442688489003a 0x14ec3e487a31202 0xe9401f804b01ba)) (q (w 0x740228955032a 0x27c26983970356 0xfe05687b70666 0xbf2022c04706c1) (w 0xd8c1bb805b081a 0x1d440a6808506c2 0x12e3e784991202 0x16ea069c7cf06b5))) (q (q (w 0xf641ee804b102e 0x11619480d3008a 0xfdc20080390a1d 0x126402280ed07b2) (w 0xe417080ad071e 0xfc19481ab0f6e 0x69a01fc7cf0666 0xb3c36584a308aa)) (q (w 0x1d44022c01d09a2 0xe4035807b0092 0xca417089250652 0x112024c7cf07a6) (w 0x11c0268751063e 0xe3c02483d902d2 0x1f3c194803905c2 0x1263db80ad0356)))))))) (q (q (q (q (q (q (q (w 0xd3409a800d01b9 0x41621787b48097 0x6ac2688135009d 0x13e00e838b0282) (w 0x13c2d685430095 0xa6c09c84f08097 0x13e29c85770a0e 0x1ed206ec13901b9)) (q (w 0x38406e8513009e 0xb8428481ab003a 0x11418b84c4809f 0x11d43a882c90f6a) (w 0xe2c3f880390fae 0x41dc82d6808b 0x15041e58713098a 0x72c26882c9059e))) (q (q (w 0x14f43e485a10766 0x743a882f70a76 0xc0c07d82128003 0x1ec3ea817b03ea) (w 0xe2c1a680450002 0xe6401b82f5049e 0xb12000c7cf0072 0x6ac0004045890a)) (q (w 0x6541cb804b009e 0x2fc3db80ad0092 0x601f809f005a 0x57c0ae815b0959) (w 0xfc016800105c2 0x95c3554001813e 0xac133403f897a 0x404f80c3005a)))) (q (q (q (w 0xac00282708093 0x40618025005a 0x27c024819505e2 0x141428482d28003) (w 0x302015c4db004b 0x10440008829013e 0x115406a88ee805b 0x131c26887b50bea)) (q (w 0x4a43eb8751029a 0x130c10081ab0266 0x1414284802b003a 0x2f401c809f05c2) (w 0xae2088001005a 0x2492016c0830f85 0x1f3c17081950652 0xbc41c487d68093))) (q (q (w 0x5a4016804905de 0x27c1708083123e 0x12e00080bd0056 0xe2c26880930e09) (w 0x4940d58363003a 0xe3c00080390056 0x13e3e782e106f6 0x1fc40ca80f70091)) (q (w 0x4015809f009e 0xef44ab82868093 0x185c075868509fe 0xac04f88eb02ca) (w 0x1d4400e8001017a 0x1e4024404f8096 0x1260008363009e 0x2fe20787af0765))))) (q (q (q (q (w 0xbd43b080c192ea 0xac1c580ad06be 0x12403c801d016e 0x49c18640c38002) (w 0x144c3da82c906ea 0xe2c10084d1077e 0x6ac00e80b70056 0x150406180010092)) (q (w 0x49402c40c38056 0xd7c1ae8023011a 0x13c1ba801500e6 0x5740ad84ff043a) (w 0x12c02480c30d0a 0xe4015809f05c2 0x8e00080bd016e 0x2ea024c26104b1))) (q (q (w 0x32c00a8109024a 0x16c420582c30fea 0x168c2cf857f0a5e 0xe2c05682f50766) (w 0x741de83370ea2 0x3ac17089110092 0x405e88eb02ca 0x23ac30b8439013e)) (q (w 0x25d420740158002 0x25d41d9404986c6 0x1e44024835f05ea 0xe2c2bb857d0b3e) (w 0x22f42fa404980f2 0x12416385030422 0xb3a024c1ab0406 0x4941e4404b870e)))) (q (q (q (w 0x167c2d8840b0682 0xbd428183bf0766 0x2b4025820106be 0x7405b802b0716) (w 0x400a80790046 0x1f4c17a80c08097 0xb43eb83630942 0xe2c05680490ea2)) (q (w 0x8c00e80b70056 0xb60258001002a 0x1b0c28184cb04bd 0xe41c583170652) (w 0x12e17a80be8093 0x1241ae836106c6 0x1e40168631077a 0xe41c580ad002a))) (q (q (w 0x8c00e8001016e 0x2552000c02b0a82 0xdcc353401587a2 0x600087668047) (w 0xdda015c7cf05e5 0x1f3c2fb402d8f9e 0x13e3e784168093 0x10aa02cc7cf07f5)) (q (w 0x1f3c18e40738f9e 0x27e3e7892480f3 0xe3205dc7cf07f9 0x1f3c1bc40bf8f9e) (w 0x30e3e783248183 0x1262065c7cf0729 0x1f3c1fa40dd8f9e 0x3ee3e781b081c3)))))) (q (q (q (q (q (w 0xc6a008c7cf0021 0x1f3c23841098f9e 0x56e3e7837a824f 0x7020aec7cf0949) (w 0x1f3c112415f8f9e 0x61e3e7831e82cb 0x5aa0c8c7cf0321 0x1f3c0b6416b8f9e)) (q (w 0x6963e7821282db 0x1a8a004c7cf0011 0x4bc05986c70072 0xf742b885bb0a86) (w 0x1a1c36b83d90dea 0x41c02a40b38e22 0x14a428f80870232 0x15840c581e880ab))) (q (q (w 0xb9429385c700aa 0x108c23584690b12 0xc2c1cd8493092a 0xc00c4055840e) (w 0x2240a3801f012a 0x31c0f4811b0232 0x17a42b185430a56 0x81c1da840d00aa)) (q (w 0x154c12881708007 0x7c04a81890a2e 0x46c08c8089028e 0x158c2a1852b03d2) (w 0xe10380030b76 0xf6200cc3af02d9 0x1b6a00fc32d1032 0x13a02ac6cf09a2)))) (q (q (q (w 0x142403982ef032a 0xd7a043c505000e 0xcbc474845f03de 0xbb4177842d084e) (w 0x14140e884290576 0xd4420c81970a12 0x22604383af1242 0x11fc03982ef009d)) (q (w 0xe8c1c182471282 0xd4420c8197075e 0x25040394095851a 0xebc177802902ba) (w 0x2241a88419032e 0x1ce0058095032a 0x11e421482ed0859 0x3141138491083a))) (q (q (w 0x3c0398051084a 0xd4420c8197075e 0x141421a40738112 0x53c0de823102ce) (w 0xebc21482e7056e 0x5ec0438419032e 0x142403983510112 0x1074118814e812b)) (q (w 0x23a421340c785d6 0x128c49d82df08f2 0x1cc0638095051a 0xd4420c80870112) (w 0x14140274073875e 0xbe4197800b032a 0xebc49d84a30056 0x10f2043c07305ba))))) (q (q (q (q (w 0x10a4017814f0656 0xebc224816112d6 0xa34284802f85ba 0xbbc039893b0946) (w 0x1e32044c3af010e 0x11240ed81f302c2 0x8c419783570a12 0x128c14680890016)) (q (w 0x107417780731276 0x21e28283af010e 0xb7417c83210055 0x2564b6804e8113) (w 0xebc04487e105da 0x226212850500e6 0x8b4065800902e9 0x94118822b12d2))) (q (q (w 0x14241ab82ff07d6 0xbbc178841d0fc2 0xebc21280510112 0x26043807305ba) (w 0xbc4012c5090859 0x21c00484590a0a 0x141404a80728113 0xbb401240958112)) (q (w 0x21c00484590a0a 0x31e0b184cc804b 0x7bc11a82b70302 0xd2446b82ff0a0a) (w 0x57c1d784270056 0x1cc16e8025012a 0x224043800908b2 0x109c063896a8013)))) (q (q (q (w 0xac04a88b90012 0xb742828089004a 0x1182004c3af00e6 0x1cdc08c4025821e) (w 0x15fc2c684ba80e7 0x1d1c2dd805b015a 0x5ec075889d108a 0x1b4090408786d2)) (q (w 0x2260cf803080db 0x25606d884b022d 0x322063c5cd1319 0x56c1dd40c98b36) (w 0x43e3d68750820f 0xb14161818d012d 0x12ca04bc57f0a42 0x1e5445d411782f6))) (q (q (w 0x26143a8412f87c6 0x57e02a8586829f 0x35a0b3c0550a21 0x1540ab40d780aa) (w 0xee02a803a82af 0x162a01ec0550079 0x154158417180aa 0x29e02a80a682eb)) (q (w 0xd520c0c0550899 0x154001418980aa 0x15607a816a8007 0x972012c0250709) (w 0x6ec148416b817a 0x63601c84c28317 0xf6a02ac00500a9 0xca407b84ab0002))))))) (q (q (q (q (q (q (w 0x188c0ad8856832f 0x1b2433a82630336 0x1d440678039001e 0x15a408241a782d2) (w 0x13443a884c90aee 0xa6c35d41b1803a 0x7426881b109e2 0x1b1402e80028363)) (q (w 0x6c430a86c70cd2 0xd740c38363005a 0xca401b800f0946 0x69c023804d019e) (w 0x65c1c780ed0072 0x5a43a8834d001a 0xc060835c8007 0xe3c194800f008e))) (q (q (w 0x1ed4068819a8007 0xde27887b7059e 0x6a40ee404d8ea2 0x1b1c33486ab0ca2) (w 0x59401f804d0c2a 0xe425180bf05f2 0x8240cb834d001a 0xe3c06e80c108ea)) (q (w 0x27c03d875107b6 0x6fa026c00f0652 0x14c2b3808d03a6 0x41c06980570622) (w 0xca4007806b02b6 0xca4007809e80a7 0xd641b1858280bb 0x95438740bf85f2)))) (q (q (q (w 0x3405f81d70d66 0x10b42428751069a 0x14c02e805b00f6 0xf741a6800d0802) (w 0xf6c1c780eb009a 0x14e176832907b2 0x65c029814300b9 0x2cc38440538072)) (q (w 0x1cf4285814b0c42 0x20242bb848d08a6 0x16c0358485008a 0x1d4419483d907ba) (w 0xfc1a582b9013e 0x1e40b2802b0fae 0x3400780530186 0xe3c075804d069a))) (q (q (w 0x65c19483d907b6 0xbe404240398072 0xb4070805d00f6 0xf6c1ec838f0072) (w 0xb60cb8329001e 0xb402383290e45 0x88426882748073 0xd1c01583a7078a)) (q (w 0x2ec070835d003a 0x11c00180ff0072 0x340cb802d01da 0xca4005800f069a) (w 0x27412d40038ece 0x1722007c22f087e 0x63c234844302be 0x312016c4950926))))) (q (q (q (q (w 0x135c3684039932a 0x4e0098150808b 0x4c2b288cf0389 0x54416f82dd02aa) (w 0x11433d40138326 0x203a022c1510026 0x10042a340478982 0xc240e3404d8f42)) (q (w 0xb14163889d047a 0x246a029c5770b62 0x73c27a405d862a 0x90430781590f16) (w 0x14ec3d885390aee 0x90c1e2406b8236 0x1a543a840798496 0x7dc0cc812680f7))) (q (q (w 0x6ac0c1408583ea 0x27e0d68750813b 0x5d2059c2990589 0x15dc2d882650a36) (w 0x1e2c29c81fb03fe 0xa74057806706de 0x2ee09c865c815f 0x2fe0a4814703d5)) (q (w 0x7426881370a81 0x316042891a8187 0x34e0e182310f59 0x14e42a185b10191) (w 0x17e1b5854f00be 0x3761d683b10a45 0x7ec04b40e186d6 0x5ec02e80c481db)))) (q (q (q (w 0x16c275837c80bb 0x3fe06d87b4818b 0x1594187817d0601 0x1a82083c3af02f6) (w 0x1a9c354829d042a 0x31428c411b8f52 0x77c1a687190582 0x1ed408d817b020e)) (q (w 0x16141a6850301fe 0x1b2c0fe8720818b 0x19c3da854103be 0xb2406287510a06) (w 0x2b42a240c58a12 0x5ec2a881a481ff 0xa0c13083428237 0x1cb429d87a304d2))) (q (q (w 0x3fe06d829d01fe 0x1f6c08380d30089 0x6944bc850d03e2 0x125a069c21b02f6) (w 0x40c06641278282 0x31425441038dd6 0xa42578038818b 0x2e1d7800b0656)) (q (w 0xac17c84450831 0x2c23b8231083a 0x217c46d88b908da 0x3fc2fa400b875e) (w 0x49c2a0403981d6 0x17d414e8451012a 0x131c0d4844f059e 0x7401c87510e9e)))))) (q (q (q (q (q (w 0x140c062800b0f6a 0x17201cc2c90ece 0x15dc02d8539041a 0x1ce06d82c700e6) (w 0x125204ac0390a25 0x1362029c36900a6 0xa5c029820b02e2 0x1fac2bb85070532)) (q (w 0x1d1c29f853907c2 0x36c127872d115a 0x1743a840c586d2 0x37402d8067024f) (w 0xda406280ad003a 0x1a3436e86e90e1a 0x1d9c3da81df0e26 0x3761d781e2818b))) (q (q (w 0x1d42062c0c50591 0x1604062413781ba 0x138c01f40c5812a 0x1f6c12485070b2e) (w 0x2540bd80ff0a0a 0x1ed406d80c50012 0xa6c05d864081ff 0x1d5c264871904da)) (q (w 0x15dc07f87510476 0x31400480950a72 0x2563da824f0b02 0x1d4402d80ad00b9) (w 0x25414f84f90e5a 0x1d9c16484a90f6a 0x684232828c812b 0xa6414b81c9060e)))) (q (q (q (w 0x157c2bb85070eae 0x93c29f85390fd6 0x4d424b40bb840a 0x26f4312801d0186) (w 0x3743a880bb0e5e 0x1ed4389868d0dba 0x77c08a80390a26 0x1cc1dc802c8177)) (q (w 0x1fac1078375076a 0xf7c29c85b10a7e 0x4d4269402d87ce 0x189403a805d0d2a) (w 0x4540bd801d005a 0xa6c33087190e26 0x1b7429c85770a0e 0x8140e48756805b))) (q (q (w 0xa5c016875108aa 0x157c2bb85070532 0x1c4c127853f0a72 0xa1a016c6dd0d1a) (w 0x62428a83710882 0x204c0b38299052e 0xf9c058820500c6 0x743a88455075a)) (q (w 0x2b402d801b00ba 0x1c34016872f09f2 0x1ed406d87130d1a 0x45401c80950a26) (w 0x1c8200dc1df0176 0x1152016c29d0a0a 0xa1402d80ad00ba 0x15a427c872d00bb))))) (q (q (q (q (w 0xb428385770a72 0x1ed40ef80db0dba 0xe400d80090a26 0x1f6c06e401b8592) (w 0x6c3b3402d82f6 0x2d43d6401b897e 0x68423f828c8073 0x5bc0bb81e502ba)) (q (w 0xfbc206406384d6 0xa3c161407386ca 0x14e43c5857703f2 0xdf4390854f053a) (w 0x14a03ac6e90c4a 0x166c4a140538bbe 0x81406f803d062e 0x164402b8276812b))) (q (q (w 0x80c196881d0c4a 0x5fc3e0847703f2 0xc3c20c811f02de 0x226c1f4802b088a) (w 0x140c1d7885f054a 0x19c02080578dba 0x41c3908751053a 0x743da84d10a06)) (q (w 0x252058c7670036 0x1c4c346871d06d2 0xb43a881df00ce 0x14a04ac0b1075e) (w 0x1d9a029c5770166 0x1d4204ac541012a 0x25425440b1820e 0xe4c10b854a812b)))) (q (q (q (w 0x128c0b68415008a 0x2541938003075e 0x1424022c4bf0036 0xffc00a804e812b) (w 0xfe200ac3af07e6 0xc3c4b5802f02c2 0xb4c191817f06a2 0x3741d782a5119e)) (q (w 0x141400a801f005f 0x11402382a5012a 0x1d9c1d781150036 0x1f540288694802b) (w 0x11cc02e8852803f 0x141c2bb85390ad2 0x11635d80d10536 0x814029873d03cd))) (q (q (w 0x1c3438e845500ce 0x1d4434686e90d76 0x1514053848e808f 0x13e14e80d107e2) (w 0xa6c23987a50209 0x1d202ec6bb01a2 0x34c312837d01c2 0x1aa03ac6e90d76)) (q (w 0xedc203817102be 0x2bc223406b875a 0x324039836700d6 0x7ec0ff80970b76) (w 0xb3c02e88090cc2 0x1d4422a83ab00ce 0x140c3908075053a 0x93c35d868d0e26))))))))) (q (q (q (q (q (q (q (w 0x1c342c0801d0dd2 0x4d41674075802a 0x741d6897500be 0x141c18b827e80bf) (w 0x33c2bf85cd07b2 0x227404385bb0b62 0x78c200841300be 0x11c02286610a1e)) (q (w 0x6c37480750e3a 0x1c6438686bb0dba 0x207c4944047802a 0x16c2b6838706ba) (w 0xa6c02e8105006e 0x1aec08a866101a2 0x13c22a87510e32 0x1aec34687130cc2))) (q (q (w 0x8c401c811c806f 0x6940aa89630726 0x201a01cc0030306 0x5bc22b805b0b9e) (w 0xdfc21b831706be 0x13e17c8445067e 0x24bc167838700e1 0x3a40d1858f0aee)) (q (w 0xa7401b804f00b2 0x1c6435d85030e42 0x115420986dd0006 0x5400d80390ea2) (w 0xa9446d858e806f 0x107c28740398006 0x60c0aa83930136 0xb3422b404f8006)))) (q (q (q (w 0x4ec2ea80d901ae 0x25d4143403d807a 0x181c01883630172 0xc646e843b05fe) (w 0x16c3a684690079 0x237421d819f0062 0x3a42c782bf002e 0x81401d87210802)) (q (w 0x1984027875108aa 0x104c01b871d008a 0x11c1a680030072 0x1a34389801b078e) (w 0x1c6438686bb0dba 0x1d4200bc1ed002a 0x77c00b403181a6 0x51c0f28688802f))) (q (q (w 0xee026846c806f 0x142400bc017097d 0x11e2828016807b 0x1fac182813d059d) (w 0x141c23386610af6 0x134414e8719008a 0x12a43da85130bea 0x5401e8047003a)) (q (w 0x45400d803b002e 0x114278404d897e 0x11600e84d10a26 0xec00b801507ee) (w 0x5e01e801b022a 0x5540d1809d08a9 0x141c07484130aee 0x11438c8039053a))))) (q (q (q (q (w 0x13442fa87b50a26 0x45401d801d0006 0x54026803d002e 0x7426380470036) (w 0xf941e640158ece 0x6e1118750802f 0x102a01dc3ff07b1 0xb74024403d80d6)) (q (w 0xb2a022c2e305ce 0x24f41a9816f0876 0x222c0dc404783d2 0x12617482e70972) (w 0x1363a880830431 0x1d42027c15509b9 0x5e43a8405982e6 0x17e3b6875080bb))) (q (q (w 0x1d42035c07d0ea1 0x20c3a84071836e 0x1f62ca875080eb 0x1d42041c1af0ea1) (w 0x1efc3a8408792c6 0x25e4578750812b 0x1d4204ec95b0ea1 0x2043a840a783c6)) (q (w 0x2be0f086528103 0x17b2047c08f0ea1 0x3ec3a840b383c2 0x2e60f083d4816b) (w 0x1d4205dc1e10add 0x78411b40c38216 0x3460c88750818b 0x1d42069c33d0ea1)))) (q (q (q (w 0x26c3a8405580aa 0x35e0b587508137 0x1d4206cc1d90ea1 0x245c3a840db834a) (w 0x37e0c2875081bb 0x1d42070c1170ea1 0x46c3a84085810a 0x660f0801881d3)) (q (w 0x1d4200fc01f0ea1 0xa2c356402d805a 0x3dc01d40fb8d72 0x52401b403b865a) (w 0x1d406e8094806f 0x6c068808081ef 0x1e002800700ba 0x6e1c080150f6d))) (q (q (w 0x1d43b380c3024d 0xb411f405d8036 0xa0420786b28103 0x15dc2be85690f22) (w 0x44c1108295058a 0x1fc404280ab029e 0x22c0a2806f043e 0x11d40fc897506c6)) (q (w 0xc4c05b81a10086 0x137c03d80dd003e 0xad407580e1024e 0x20400d80750ece) (w 0x11d2037c5850702 0x1d41a2807b0822 0x1d9c15a805d0036 0x16405a405d80de)))))) (q (q (q (q (q (w 0x25c05184b300f2 0x23c04a800708ee 0x1edc03e80750186 0x1e442058540800f) (w 0xb1c054857d07ba 0x3041228975009a 0xa8402180b703f2 0x7c1ae808500f6)) (q (w 0xd1406e80f70626 0x54003801b00ea 0xad43ed80eb0702 0x1d9c02e80db04c2) (w 0x1b40928100800f 0x20640984015817a 0x109c0008391031a 0x143c46d8099094e))) (q (q (w 0x1c1c083af0032 0x1d9c00d80490896 0x1c00c800a8003 0x600087670a06) (w 0x2e1c9848b01e5 0x63446e849d1051 0xc281846d0016 0x15dc1ee81a28093)) (q (w 0xa6c1ba839d0f2e 0x48c09584f1059e 0x12cc0bb811c809b 0x166118841b0726) (w 0x237417f807f0111 0x13402c858f057e 0xc01c84130c2e 0xe38e87190d96)))) (q (q (q (w 0xb3c1ba81230125 0xb241d489750256 0x1b2c38e82050006 0x74268800708fa) (w 0x1d9c1c085410f6a 0x72201cc01b0002 0x15fc2b1875704ca 0xed446885bb08d6)) (q (w 0x48c0928647059e 0x13c4102868d0e26 0xc164803911e2 0x15042c2871d040a) (w 0x11f41c086cb0f6a 0x742688719000e 0xe000801b0ece 0x48c24485ab00d1))) (q (q (w 0x6c00383a912ea 0x3b42dd403989a2 0xe415788c3009b 0x1242fa82c9053a) (w 0x1b2c23e80030a06 0x15043da84d10e26 0x43b38581003a 0x6c00385850702)) (q (w 0x1c00c80088003 0x26ec1ae40038002 0x15dc02d83630b9a 0x119c45e88090bf2) (w 0x81428285f5053a 0x11f428487190e3a 0x77c35d86cb0006 0x600383810002))))) (q (q (q (q (w 0x16141c080eb0d31 0xf7445387b48007 0x1e49883d909e2 0x227438c80c70b61) (w 0x1c25484d10592 0x163405b81a1077e 0x49c26f801f01ba 0x29c20980d300ee)) (q (w 0x38415a801d0006 0x1d9c01680450036 0x1e1c0850f0002 0x43c035807702a5) (w 0x1a740114019824e 0x1c00180010b0a 0x8e00084a8803f 0x16ec11480610365))) (q (q (w 0x9cc07d821110ce 0x81400e80010d76 0x7c01183690036 0x1202016c0070006) (w 0x16c090830d019e 0x1cf42b4876b055a 0x1a3423e871900a6 0x14a01cc20509a2)) (q (w 0x1161b484e90d1a 0x143c04880630471 0xe40008381075e 0x7401680450e7a) (w 0x7c011801b040a 0x1d3a016c0070006 0x7240d081a9051a 0xf0411e829908ca)))) (q (q (q (w 0x158c3f584c9006e 0x16ec2da84210afe 0xa2c44e82870422 0xda401680b7077e) (w 0x6c2c2801f0046 0x1c0018205003a 0x962003c5410a26 0x9840b785690936)) (q (w 0x13240ab834f0aee 0x1a00fc1a9040a 0xec01740238266 0x1c1d780090a0a) (w 0x13441b682328013 0x12a43da82cf0bea 0x8c09b8505003a 0x1c000876701d6))) (q (q (w 0x11a011c5130036 0x1fac0998339025a 0x15dc2bd873d0f8a 0x116c1028721117a) (w 0x141426786bb0002 0x6c0048766805b 0xa6c09484f08013 0x13443468719003e)) (q (w 0xb43da8009003a 0x1c2c287670006 0xacc289801b0046 0x26092801a800f) (w 0xe04018846f0031 0x1c281800b0002 0xcb42c8401f8036 0xa400840239032))))))) (q (q (q (q (q (q (w 0xebc42f895f08f6 0x6c20d813f000e 0x13dc1c5804a8023 0x2b424f807906d6) (w 0x3a4043827b0c4a 0x36c01880b10032 0x6c00380010702 0xeac02b847c8053)) (q (w 0xa40928625025a 0x1504072812312ea 0xa7400580010952 0xe0400e84d10d96) (w 0x1c28185f50f6a 0x632014c01b0ece 0xfa4011802b1146 0x2c1d780411136))) (q (q (w 0x1343ce400b8a06 0xb3c09589751156 0x139c005847d0756 0xa74014801f09e2) (w 0x1ed426887130d96 0x742a084a90bea 0x140c00085850702 0x6c3b380070b02)) (q (w 0xb3c1b5812e8017 0x12a42fa82c90f6a 0x36c07582610a82 0x2400385030002) (w 0x1ed200fc7670016 0xb24167854107da 0x8e00084a90bea 0x1ba4375829d0205)))) (q (q (q (w 0xa014c0010d5a 0x140c004801f0046 0x13c2004c00b000e 0xb243da897511e2) (w 0x37c2a080b703f2 0xad405880190106 0x1c00080e101d6 0x5411c40198036)) (q (w 0x44218802304f2 0x140c0008381075e 0x64001801b000e 0x1aec06686bc8023) (w 0x9242298016802b 0x31200bc6630e0e 0x5c066870501aa 0x4418c8029002a))) (q (q (w 0xfc1a080190006 0x1d9c281800b0012 0x142400380010702 0x9f4000c2b3000e) (w 0x1e07e80008007 0x2004c0ef0001 0x3d4000400b81f2 0x5607180008023)) (q (w 0x200bc0f10001 0x8bc00040198526 0x7e04f80008037 0x2011c0710001) (w 0xf5c00040298512 0xb620280008057 0x2017c4090001 0x10cc00040318ffa))))) (q (q (q (q (w 0xe622e8000806f 0x201dc4630001 0xb64000403f890e 0x11605980008083) (w 0x2023c5730001 0x155c0004049870a 0x13608480008097 0x2029c4b10001)) (q (w 0xc05240578172 0x3600680008007 0x202cc1b50001 0x213c00040338066) (w 0x9e013800080b7 0x202ec10d0001 0xb44000406185aa 0x1a60c5800080c7))) (q (q (w 0x202ac0550001 0xadc000406b81ae 0x1be050800080db 0x2038c0d90001) (w 0x10fc00040758d22 0x96012800080ef 0x17a000c00f0001 0x194155400f893e)) (q (w 0x17e15a826f033a 0x4c177839f01cd 0x214030802700c6 0xbc02980310196) (w 0x7c006834d0076 0x1eda00fc023056a 0x17d427882a70daa 0x120c0ca85010012)))) (q (q (q (w 0x10a41d082ed05de 0x18421b80790496 0x4c013805d010a 0x7c067809b0052) (w 0x1c405682610046 0xebc00d802f0076 0x1d9c15a80eb00be 0x174007809c804f)) (q (w 0x8c00f809b0026 0x36c017803700e2 0xad401385030036 0x15425b400f8ece) (w 0x384017834d00d6 0x3c3b382b5001a 0xf6c0288018801f 0x4409f40138662))) (q (q (w 0xb6c0484019802e 0xebc034806f009e 0x33c019401f8a06 0x3c19a8119015a) (w 0x340078067001a 0x7e00f87668047 0x1afc31882a30969 0x22a400040278d8a)) (q (w 0xebc01c8037083a 0x7c3b380298036 0x1b042818026803f 0x5bc01d4027801e) (w 0x8143ab81e904c2 0x140c2894031801e 0x15dc0138031006f 0x19c29f85390abe)))))) (q (q (q (q (q (w 0x1d9c006800f0046 0x14402240278f6e 0xf740128009008e 0xabc20584f10592) (w 0x16c44ba85411156 0x3c00f80230a72 0x1d9c01385f50036 0x15dc01840098f6e)) (q (w 0x19c29f85390abe 0x9e006800f0046 0x2401385090a25 0x263db84bf0ece) (w 0x2c03a82530065 0xa2c28940318036 0xec13080398a82 0x34026897502ee))) (q (q (w 0xd40464045801e 0xbb41a381630176 0x5140228403057a 0x4c025838f0222) (w 0x75402880af0086 0x1d402d8005005a 0x24007800b0062 0x163b3801b097e)) (q (w 0x162016c9750071 0x98401d800102ee 0x12fc007806d005a 0x143c0028767001a) (w 0x5bc0fc834e8003 0xd1c1228021011a 0x100c0a2804105da 0xa541c7804b0222)))) (q (q (q (w 0x75402880af0086 0x1d402d80130342 0x3c00d800b0062 0x1d9c00085030052) (w 0x1502002c009097e 0x16a438c400b839a 0xfc1c582c909a2 0x14c02081a1049a)) (q (w 0x104c006801b0092 0x98400c401380da 0xd04278800b0026 0xb3a005c01d0bea) (w 0x68414a80138756 0x54012812500a6 0xa400289750016 0x3c00684bf0012))) (q (q (w 0x63b380010a06 0x5bc12240058a0a 0x4a40a682bd069e 0x4cc0d081d5052a) (w 0x3c00d807500b6 0xa5409980128017 0x3402480530342 0xafc0174013801e)) (q (w 0x4c00880170c2e 0x24002800b00da 0x160008767097e 0x600285090001) (w 0x41a6800d0ecd 0x9c01b40018702 0x122002c767097e 0xf2003c1a1000e))))) (q (q (q (w 0xb1c16181ff0302 0xf0c00381ea8013 0x98401d807702de 0x32438983670012) (w 0x1cc25f801d09a2 0x150c1a680570a82 0x2fc29c85b10aee 0x19c011853f0abe)) (q (w 0x72003c00f001a 0x17d400382c90006 0x1edc3b3801f000a 0x12fc01385128007) (w 0x1edc00185090ece 0x5c0bf818c8007 0x2dc01780330022 0xe0400080030ece))) (q (w 0x2001c2e30003 0xac34d400585c2 0x1400180010b0a 0x0) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1.H3 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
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
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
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
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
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
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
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
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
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
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2178 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2186 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2190 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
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
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2916 := (m.upC 56 0 [57, 58, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h59 h80 h95 h107 h115 h124 h125 h128
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u51 := (R u115 Z2594 115)
  have u123 := (R u59 Z3018 59)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u59 Z3233 59) 63)
  have u61 := (R u63 (R u59 Z3237 59) 63)
  have u55 := (R u63 (R u59 Z3241 59) 63)
  have u47 := (R u63 (R u59 Z3242 59) 63)
  have u31 := (R u63 (R u59 Z3243 59) 63)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2574723 := ⟨⟨⟨⟨⟨(R u1 Z9 1),Z1189,Z2365,Z3875⟩,⟨Z345,(R (R Z1469 u31 31) u61 61),Z2789,(R Z3995 u107 107)⟩,⟨Z669,(R Z1794 u107 107),(R Z3228 u125 125),Z4128⟩,⟨Z964,Z2044,Z3620,Z964⟩⟩,⟨⟨(R u65 Z117 65),Z1235,(R u34 (R u18 Z2557 18) 34),Z3913⟩,⟨(R u65 Z449 65),Z1510,Z2904,Z4041⟩,⟨(R (R Z776 u95 95) u111 111),Z1881,Z3339,(R Z4167 u124 124)⟩,⟨Z1023,(R u98 Z2148 98),Z3719,Z1023⟩⟩,⟨⟨(R u65 Z225 65),(R u18 Z1303 18),Z2666,Z3935⟩,⟨(R Z562 u107 107),(R (R Z1628 u31 31) u64 64),Z2977,(R Z4068 u107 107)⟩,⟨(R u80 Z821 80),(R u98 Z1936 98),Z3465,(R u80 Z821 80)⟩,⟨Z1072,Z2235,Z3769,Z1072⟩⟩,⟨⟨Z310,Z1394,(R (R Z2750 u119 119) u125 125),(R Z3959 u124 124)⟩,⟨Z646,(R u98 (R u65 Z1694 65) 98),(R u59 Z3079 59),Z4104⟩,⟨(R u82 Z906 82),(R (R Z2010 u111 111) u119 119),Z3542,(R u82 Z906 82)⟩,⟨Z1129,Z2331,Z3827,Z1129⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1196,(R (R Z2456 u47 47) u64 64),Z3895⟩,⟨(R Z378 u16 16),Z1481,Z2871,Z4009⟩,⟨Z690,(R u34 Z1813 34),(R u128 (R u127 Z3298 127) 128),Z4136⟩,⟨(R u18 Z973 18),Z2063,Z3641,(R u18 Z973 18)⟩⟩,⟨⟨(R u65 Z127 65),Z1268,(R u98 (R u82 Z2583 82) 98),Z3918⟩,⟨Z504,Z1525,(R u59 Z2914 59),Z4049⟩,⟨(R u80 Z807 80),Z1893,Z3397,(R u80 Z807 80)⟩,⟨Z1038,(R u59 Z2173 59),Z3738,Z1038⟩⟩,⟨⟨(R u65 Z232 65),(R u82 Z1325 82),(R Z2699 u124 124),Z3939⟩,⟨Z581,(R (R Z1632 u16 16) u64 64),Z2998,Z4075⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1943 98),Z3493,(R u18 (R u1 Z836 1) 18)⟩,⟨(R u18 Z1081 18),(R (R Z2297 u47 47) u61 61),Z3799,(R u18 Z1081 18)⟩⟩,⟨⟨Z329,Z1410,Z2756,Z3966⟩,⟨Z651,(R u98 Z1731 98),Z3091,(R Z4112 u124 124)⟩,⟨(R u82 Z912 82),Z2019,Z3589,(R u82 Z912 82)⟩,⟨(R (R Z1154 u31 31) u55 55),Z2339,Z3832,(R (R Z1154 u31 31) u55 55)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1210,(R u128 (R u80 Z2481 80) 128),Z3900⟩,⟨(R u1 Z408 1),(R (R Z1497 u95 95) u125 125),(R (R Z2881 u55 55) u64 64),Z4019⟩,⟨(R u80 Z713 80),(R u98 Z1829 98),Z3317,Z4143⟩,⟨(R u82 Z997 82),Z2100,Z3670,(R u82 Z997 82)⟩⟩,⟨⟨Z139,Z1277,(R u115 Z2636 115),Z3925⟩,⟨Z525,Z1532,Z2958,Z4055⟩,⟨(R u80 Z811 80),Z1901,Z3451,(R u80 Z811 80)⟩,⟨Z1053,(R u59 Z2190 59),Z3758,Z1053⟩⟩,⟨⟨(R u65 Z239 65),(R u59 Z1361 59),(R (R Z2721 u55 55) u61 61),Z3946⟩,⟨Z621,(R u128 (R u80 Z1651 80) 128),(R u63 (R u59 Z3024 59) 63),(R Z4082 u107 107)⟩,⟨(R u82 (R u65 Z862 65) 82),(R (R Z1982 u47 47) u55 55),Z3500,(R u82 (R u65 Z862 65) 82)⟩,⟨(R u18 Z1094 18),Z2307,Z3806,(R u18 Z1094 18)⟩⟩,⟨⟨Z333,Z1423,Z2768,Z3972⟩,⟨Z656,(R u98 Z1739 98),(R (R Z3199 u61 61) u64 64),(R Z4116 u107 107)⟩,⟨(R Z941 u51 51),Z2028,Z3596,(R Z941 u51 51)⟩,⟨(R (R Z1177 u95 95) u119 119),Z2345,Z3858,(R (R Z1177 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z1217,Z2513,Z3906⟩,⟨(R u65 Z441 65),Z1502,(R u128 Z2900 128),Z4035⟩,⟨(R (R (R Z748 u16 16) u31 31) u47 47),Z1866,Z3327,(R Z4160 u124 124)⟩,⟨(R u82 Z1007 82),Z2117,Z3686,(R u82 Z1007 82)⟩⟩,⟨⟨(R u1 Z195 1),(R u18 Z1290 18),(R (R (R u115 Z2646 115) u119 119) u123 123),(R Z3929 u107 107)⟩,⟨Z546,Z1549,(R Z2962 u123 123),Z4061⟩,⟨(R u80 Z816 80),(R u34 Z1917 34),Z3460,(R u80 Z816 80)⟩,⟨Z1065,Z2228,Z3763,Z1065⟩⟩,⟨⟨(R Z298 u66 66),(R (R Z1389 u95 95) u123 123),Z2736,Z3951⟩,⟨Z632,(R u34 (R u1 Z1668 1) 34),(R u59 (R Z3042 u51 51) 59),Z4096⟩,⟨(R u18 (R Z900 u2 2) 18),(R (R Z2005 u111 111) u119 119),Z3536,(R u18 (R Z900 u2 2) 18)⟩,⟨(R u82 Z1113 82),(R (R Z2326 u111 111) u125 125),Z3816,(R u82 Z1113 82)⟩⟩,⟨⟨Z341,(R Z1442 u124 124),Z2782,Z3980⟩,⟨Z660,(R u115 Z1778 115),(R u128 Z3215 128),(R Z4121 u107 107)⟩,⟨Z960,Z2040,Z3615,Z960⟩,⟨Z1182,Z2361,Z3866,Z1182⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1190,Z2381,Z3878⟩,⟨Z346,(R (R Z1470 u31 31) u61 61),Z2802,(R Z3996 u107 107)⟩,⟨Z670,Z1799,(R u128 (R u127 Z3292 127) 128),Z4129⟩,⟨Z970,Z2045,Z3632,Z970⟩⟩,⟨⟨(R u65 Z118 65),Z1259,(R u34 (R u18 Z2560 18) 34),Z3914⟩,⟨(R u65 Z450 65),Z1513,(R u128 Z2905 128),Z4045⟩,⟨(R u80 Z804 80),Z1886,Z3341,(R u80 Z804 80)⟩,⟨Z1025,(R u98 Z2151 98),Z3724,Z1025⟩⟩,⟨⟨(R u65 Z226 65),(R u82 Z1316 82),(R Z2671 u51 51),Z3936⟩,⟨(R Z564 u107 107),(R (R (R Z1629 u16 16) u31 31) u64 64),Z2978,Z4069⟩,⟨(R u80 Z827 80),(R u98 Z1937 98),Z3467,(R u80 Z827 80)⟩,⟨Z1074,Z2240,Z3773,Z1074⟩⟩,⟨⟨Z314,Z1401,(R (R Z2752 u119 119) u125 125),Z3960⟩,⟨Z647,(R u98 (R u65 Z1695 65) 98),(R u59 Z3080 59),Z4105⟩,⟨(R u82 Z907 82),Z2011,Z3543,(R u82 Z907 82)⟩,⟨Z1132,Z2332,Z3829,Z1132⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1197,(R (R (R Z2458 u16 16) u47 47) u64 64),Z3896⟩,⟨(R u80 Z399 80),Z1490,Z2872,Z4010⟩,⟨(R Z694 u16 16),(R u34 Z1814 34),(R u128 (R u127 Z3299 127) 128),Z4137⟩,⟨(R u18 Z974 18),Z2064,Z3644,(R u18 Z974 18)⟩⟩,⟨⟨(R u65 Z128 65),Z1271,(R u98 (R u82 Z2586 82) 98),Z3920⟩,⟨(R Z509 u66 66),Z1527,(R u59 Z2916 59),Z4050⟩,⟨(R u80 Z808 80),Z1894,Z3399,(R u80 Z808 80)⟩,⟨Z1046,(R u59 Z2178 59),Z3739,Z1046⟩⟩,⟨⟨(R u65 Z233 65),(R u82 Z1329 82),Z2700,Z3940⟩,⟨(R Z588 u16 16),(R u128 Z1645 128),Z3001,(R Z4077 u124 124)⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1948 98),Z3495,(R u18 (R u1 Z838 1) 18)⟩,⟨(R u18 Z1087 18),(R (R Z2299 u47 47) u61 61),Z3800,(R u18 Z1087 18)⟩⟩,⟨⟨Z330,Z1412,Z2757,Z3969⟩,⟨Z652,(R u98 Z1732 98),(R Z3097 u64 64),Z4113⟩,⟨(R u82 Z914 82),Z2020,Z3591,(R u82 Z914 82)⟩,⟨(R (R Z1155 u31 31) u55 55),Z2341,Z3849,(R (R Z1155 u31 31) u55 55)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1212,Z2488,Z3902⟩,⟨(R u1 Z415 1),(R (R Z1499 u95 95) u125 125),(R (R Z2883 u55 55) u64 64),(R Z4023 u107 107)⟩,⟨Z722,(R u98 Z1837 98),Z3318,(R Z4149 u124 124)⟩,⟨(R u82 Z998 82),Z2109,Z3680,(R u82 Z998 82)⟩⟩,⟨⟨(R Z165 u2 2),Z1280,(R (R (R u115 Z2641 115) u119 119) u123 123),Z3926⟩,⟨Z531,Z1533,(R (R Z2959 u123 123) u125 125),Z4056⟩,⟨(R u80 Z812 80),Z1903,Z3452,(R u80 Z812 80)⟩,⟨Z1057,(R Z2192 u47 47),Z3759,Z1057⟩⟩,⟨⟨Z244,Z1369,(R (R Z2722 u55 55) u61 61),Z3948⟩,⟨Z622,(R u128 (R u80 Z1652 80) 128),(R u63 (R u59 Z3025 59) 63),Z4086⟩,⟨(R u82 (R u65 Z864 65) 82),(R (R Z1983 u47 47) u55 55),Z3505,(R u82 (R u65 Z864 65) 82)⟩,⟨(R u82 Z1103 82),Z2309,Z3808,(R u82 Z1103 82)⟩⟩,⟨⟨Z335,Z1425,Z2776,Z3976⟩,⟨Z657,(R u98 (R Z1745 u66 66) 98),(R (R Z3200 u61 61) u64 64),(R Z4117 u107 107)⟩,⟨Z948,Z2029,Z3602,Z948⟩,⟨(R (R Z1179 u95 95) u119 119),Z2356,Z3860,(R (R Z1179 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1218,(R u115 Z2525 115),(R Z3907 u107 107)⟩,⟨(R u65 Z443 65),Z1503,Z2901,Z4037⟩,⟨(R (R (R Z749 u16 16) u31 31) u47 47),Z1874,Z3328,Z4161⟩,⟨(R u82 Z1009 82),(R u34 Z2128 34),Z3688,(R u82 Z1009 82)⟩⟩,⟨⟨(R u1 Z205 1),(R u18 Z1293 18),Z2647,Z3931⟩,⟨Z550,Z1550,(R (R Z2964 u123 123) u125 125),(R Z4063 u124 124)⟩,⟨(R u80 Z817 80),(R u34 Z1918 34),Z3462,(R u80 Z817 80)⟩,⟨Z1069,Z2229,Z3764,Z1069⟩⟩,⟨⟨Z300,(R (R Z1390 u95 95) u123 123),Z2745,Z3952⟩,⟨Z634,(R u34 (R u1 Z1669 1) 34),(R u59 Z3073 59),(R Z4099 u124 124)⟩,⟨(R u82 Z901 82),(R Z2006 u111 111),Z3538,(R u82 Z901 82)⟩,⟨(R u82 Z1115 82),(R (R Z2328 u111 111) u125 125),Z3817,(R u82 Z1115 82)⟩⟩,⟨⟨Z342,(R Z1446 u124 124),Z2783,Z3984⟩,⟨Z663,Z1779,(R u128 Z3216 128),(R (R Z4122 u107 107) u124 124)⟩,⟨(R u115 Z961 115),Z2041,Z3617,(R u115 Z961 115)⟩,⟨Z1184,Z2362,Z3868,Z1184⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1191,Z2435,Z3879⟩,⟨Z347,(R (R Z1471 u31 31) u61 61),Z2805,Z4000⟩,⟨Z671,(R u34 Z1810 34),(R u128 (R u127 Z3293 127) 128),(R Z4131 u124 124)⟩,⟨(R u18 Z971 18),Z2046,Z3633,(R u18 Z971 18)⟩⟩,⟨⟨(R u65 Z125 65),Z1262,(R u34 (R u18 Z2561 18) 34),(R Z3916 u124 124)⟩,⟨(R u65 Z452 65),Z1515,(R Z2908 u119 119),Z4046⟩,⟨(R u80 Z805 80),Z1887,Z3352,(R u80 Z805 80)⟩,⟨Z1027,(R u98 Z2152 98),Z3733,Z1027⟩⟩,⟨⟨(R u65 Z227 65),(R u82 Z1319 82),(R u115 Z2679 115),Z3937⟩,⟨Z565,(R (R (R Z1630 u16 16) u31 31) u64 64),Z2989,Z4070⟩,⟨(R u80 Z829 80),(R u98 Z1938 98),Z3488,(R u80 Z829 80)⟩,⟨Z1075,Z2242,Z3774,Z1075⟩⟩,⟨⟨Z317,Z1406,Z2753,Z3963⟩,⟨Z648,(R u34 (R Z1729 u2 2) 34),(R u59 Z3081 59),Z4110⟩,⟨(R u82 Z909 82),Z2013,Z3553,(R u82 Z909 82)⟩,⟨(R (R Z1151 u31 31) u55 55),Z2333,Z3830,(R (R Z1151 u31 31) u55 55)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1200,(R (R (R Z2459 u16 16) u47 47) u64 64),Z3897⟩,⟨Z402,(R (R Z1495 u95 95) u125 125),Z2878,(R Z4013 u124 124)⟩,⟨(R Z695 u16 16),(R u98 Z1826 98),(R u128 (R u127 Z3300 127) 128),(R Z4139 u124 124)⟩,⟨(R u18 Z981 18),Z2088,Z3661,(R u18 Z981 18)⟩⟩,⟨⟨(R u65 Z129 65),Z1273,(R u98 (R u82 Z2587 82) 98),Z3921⟩,⟨Z512,Z1528,(R u59 Z2927 59),Z4053⟩,⟨(R u80 Z809 80),Z1898,Z3417,(R u80 Z809 80)⟩,⟨Z1051,(R u59 Z2180 59),Z3741,Z1051⟩⟩,⟨⟨(R u65 Z237 65),(R u82 Z1332 82),Z2706,Z3942⟩,⟨Z615,(R u128 (R u80 Z1648 80) 128),(R Z3017 u124 124),Z4078⟩,⟨(R u18 (R u1 Z840 1) 18),Z1958,Z3496,(R u18 (R u1 Z840 1) 18)⟩,⟨(R u18 Z1088 18),(R (R Z2300 u47 47) u61 61),Z3801,(R u18 Z1088 18)⟩⟩,⟨⟨Z331,Z1413,Z2762,(R Z3970 u107 107)⟩,⟨Z653,(R u98 Z1735 98),Z3177,(R Z4114 u107 107)⟩,⟨(R u82 (R Z916 u66 66) 82),Z2021,Z3594,(R u82 (R Z916 u66 66) 82)⟩,⟨Z1156,Z2342,Z3854,Z1156⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),Z1213,(R Z2511 u51 51),Z3903⟩,⟨(R u1 Z417 1),Z1500,(R (R Z2884 u55 55) u64 64),Z4030⟩,⟨Z724,(R u98 Z1841 98),Z3319,(R Z4150 u124 124)⟩,⟨(R u82 Z999 82),(R Z2112 u107 107),Z3682,(R u82 Z999 82)⟩⟩,⟨⟨(R Z191 u66 66),Z1282,(R (R (R u115 Z2642 115) u119 119) u123 123),Z3927⟩,⟨Z541,Z1534,(R (R Z2960 u123 123) u125 125),Z4057⟩,⟨(R u80 Z814 80),(R u34 Z1910 34),Z3456,(R u80 Z814 80)⟩,⟨Z1058,Z2223,Z3761,Z1058⟩⟩,⟨⟨(R Z272 u2 2),Z1375,(R (R Z2724 u55 55) u61 61),Z3949⟩,⟨Z628,(R u34 (R u1 Z1663 1) 34),(R u63 (R u59 Z3030 59) 63),Z4090⟩,⟨(R u82 (R u65 Z866 65) 82),(R (R Z1984 u47 47) u55 55),Z3506,(R u82 (R u65 Z866 65) 82)⟩,⟨(R u82 Z1107 82),(R (R Z2323 u111 111) u125 125),Z3809,(R u82 Z1107 82)⟩⟩,⟨⟨Z336,Z1426,Z2778,Z3977⟩,⟨Z658,Z1746,(R (R Z3201 u61 61) u64 64),(R Z4119 u107 107)⟩,⟨(R u115 Z950 115),Z2031,Z3613,(R u115 Z950 115)⟩,⟨(R (R Z1180 u95 95) u119 119),Z2357,Z3861,(R (R Z1180 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1230,Z2539,Z3908⟩,⟨(R u65 Z446 65),Z1504,(R u128 Z2902 128),Z4038⟩,⟨(R (R Z750 u31 31) u47 47),Z1875,Z3335,(R Z4163 u124 124)⟩,⟨(R u82 Z1011 82),(R u34 Z2132 34),Z3697,(R u82 Z1011 82)⟩⟩,⟨⟨(R u1 Z211 1),(R u18 Z1299 18),Z2664,Z3932⟩,⟨Z555,Z1552,Z2965,Z4064⟩,⟨(R u80 Z818 80),(R u34 Z1922 34),Z3463,(R u80 Z818 80)⟩,⟨Z1070,Z2230,Z3765,Z1070⟩⟩,⟨⟨Z308,(R (R Z1392 u95 95) u123 123),(R (R Z2747 u119 119) u125 125),Z3956⟩,⟨Z637,(R u98 (R u65 Z1689 65) 98),(R u59 Z3074 59),(R Z4100 u124 124)⟩,⟨(R u82 Z902 82),(R (R Z2008 u111 111) u119 119),Z3539,(R u82 Z902 82)⟩,⟨(R u82 Z1120 82),Z2329,Z3823,(R u82 Z1120 82)⟩⟩,⟨⟨Z343,Z1447,Z2787,Z3985⟩,⟨Z664,(R u115 Z1782 115),(R u128 Z3218 128),(R Z4123 u107 107)⟩,⟨(R u115 Z962 115),Z2042,Z3618,(R u115 Z962 115)⟩,⟨Z1186,Z2363,Z3873,Z1186⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1192,Z2446,Z3881⟩,⟨(R Z377 u16 16),(R (R Z1473 u31 31) u61 61),Z2859,Z4007⟩,⟨Z680,(R u34 Z1811 34),(R u128 (R u127 Z3294 127) 128),Z4132⟩,⟨(R u18 Z972 18),Z2047,Z3639,(R u18 Z972 18)⟩⟩,⟨⟨(R u65 Z126 65),Z1265,(R u98 (R u82 Z2577 82) 98),Z3917⟩,⟨(R Z483 u2 2),Z1516,Z2912,(R Z4048 u124 124)⟩,⟨(R u80 Z806 80),Z1892,Z3380,(R u80 Z806 80)⟩,⟨Z1032,(R u98 Z2160 98),Z3735,Z1032⟩⟩,⟨⟨(R u65 Z231 65),(R u82 Z1323 82),(R u115 Z2680 115),(R Z3938 u124 124)⟩,⟨Z574,(R (R (R Z1631 u16 16) u31 31) u64 64),Z2997,Z4074⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1942 98),Z3489,(R u18 (R u1 Z833 1) 18)⟩,⟨Z1076,Z2276,Z3794,Z1076⟩⟩,⟨⟨Z320,Z1407,Z2755,Z3965⟩,⟨Z650,(R u98 Z1730 98),Z3085,Z4111⟩,⟨(R u82 Z910 82),Z2016,Z3560,(R u82 Z910 82)⟩,⟨(R (R Z1153 u31 31) u55 55),Z2335,Z3831,(R (R Z1153 u31 31) u55 55)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z1202,(R (R (R Z2460 u16 16) u47 47) u64 64),Z3899⟩,⟨Z406,(R (R Z1496 u95 95) u125 125),(R (R Z2880 u55 55) u64 64),(R Z4014 u124 124)⟩,⟨(R u80 Z700 80),(R u98 Z1828 98),(R u128 (R Z3316 u124 124) 128),Z4140⟩,⟨(R u18 Z985 18),Z2096,Z3668,(R u18 Z985 18)⟩⟩,⟨⟨(R u65 Z130 65),Z1274,(R u115 Z2630 115),Z3924⟩,⟨Z519,Z1529,Z2946,(R Z4054 u107 107)⟩,⟨(R u80 Z810 80),Z1900,Z3439,(R u80 Z810 80)⟩,⟨Z1052,(R u59 Z2186 59),Z3756,Z1052⟩⟩,⟨⟨(R u65 Z238 65),Z1341,Z2719,Z3945⟩,⟨Z618,(R u128 Z1650 128),(R u63 (R u59 Z3019 59) 63),(R Z4081 u107 107)⟩,⟨(R u82 (R u65 Z859 65) 82),(R (R Z1979 u47 47) u55 55),Z3498,(R u82 (R u65 Z859 65) 82)⟩,⟨(R u18 Z1089 18),(R (R Z2302 u47 47) u61 61),Z3803,(R u18 Z1089 18)⟩⟩,⟨⟨Z332,Z1421,Z2767,Z3971⟩,⟨Z654,(R u98 Z1736 98),(R (R Z3198 u61 61) u64 64),(R Z4115 u107 107)⟩,⟨Z917,Z2025,Z3595,Z917⟩,⟨Z1167,Z2343,Z3857,Z1167⟩⟩⟩,⟨⟨⟨Z88,Z1215,(R Z2512 u51 51),Z3905⟩,⟨(R u1 Z423 1),Z1501,(R u128 Z2896 128),(R Z4032 u124 124)⟩,⟨(R (R (R Z747 u16 16) u31 31) u47 47),Z1852,Z3325,Z4158⟩,⟨(R u82 Z1000 82),(R Z2116 u107 107),Z3684,(R u82 Z1000 82)⟩⟩,⟨⟨Z194,Z1288,(R (R (R u115 Z2645 115) u119 119) u123 123),Z3928⟩,⟨Z544,Z1535,(R (R Z2961 u123 123) u125 125),Z4060⟩,⟨(R u80 Z815 80),(R u34 Z1916 34),Z3458,(R u80 Z815 80)⟩,⟨Z1063,Z2224,Z3762,Z1063⟩⟩,⟨⟨Z275,Z1381,(R (R Z2726 u55 55) u61 61),(R Z3950 u107 107)⟩,⟨Z630,(R u34 (R u1 Z1666 1) 34),(R u63 (R u59 Z3037 59) 63),Z4093⟩,⟨(R u18 Z891 18),Z1997,Z3525,(R u18 Z891 18)⟩,⟨(R u82 Z1109 82),(R (R Z2325 u111 111) u125 125),Z3813,(R u82 Z1109 82)⟩⟩,⟨⟨Z340,Z1428,Z2781,(R Z3979 u124 124)⟩,⟨Z659,(R Z1769 u51 51),(R u128 Z3214 128),(R Z4120 u107 107)⟩,⟨(R u115 Z952 115),Z2039,Z3614,(R u115 Z952 115)⟩,⟨(R (R Z1181 u95 95) u119 119),Z2359,Z3864,(R (R Z1181 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1234,(R u34 (R u18 Z2551 18) 34),Z3909⟩,⟨(R u65 Z447 65),Z1507,(R u128 Z2903 128),(R Z4039 u107 107)⟩,⟨(R u80 Z751 80),Z1880,Z3337,(R Z4165 u124 124)⟩,⟨(R u82 Z1012 82),(R u34 Z2137 34),Z3716,(R u82 Z1012 82)⟩⟩,⟨⟨(R u65 Z221 65),(R u18 Z1302 18),Z2665,Z3933⟩,⟨(R Z560 u107 107),Z1606,Z2966,Z4067⟩,⟨(R u80 Z820 80),(R u98 Z1932 98),Z3464,(R u80 Z820 80)⟩,⟨Z1071,Z2233,Z3767,Z1071⟩⟩,⟨⟨Z309,(R (R Z1393 u95 95) u123 123),(R (R Z2748 u119 119) u125 125),Z3957⟩,⟨Z645,(R u98 (R u65 Z1692 65) 98),(R u59 Z3075 59),(R Z4103 u107 107)⟩,⟨(R u82 Z903 82),(R (R Z2009 u111 111) u119 119),Z3540,(R u82 Z903 82)⟩,⟨Z1126,Z2330,Z3826,Z1126⟩⟩,⟨⟨Z344,Z1455,Z2788,Z3992⟩,⟨Z665,(R u115 Z1791 115),Z3222,Z4124⟩,⟨(R u115 Z963 115),Z2043,Z3619,(R u115 Z963 115)⟩,⟨Z1187,Z2364,Z3874,Z1187⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
