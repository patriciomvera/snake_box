import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H1_R1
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
private def s2568065 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 113260301500446) (lf 90119) (lf 90119)) (lf 15637881001) (lf 8707854109071898132620) (lf 2007157)) (node (node (lf 97316511015053) (lf 133053390143546) (lf 97316511015053) (lf 97316511015053)) (lf 97318524526737) (lf 16443482325) (lf 3244301)) (node (node (lf 7969714099905612644488) (lf 16242221170) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 66524279136281) (lf 139103322218715) (lf 3293509)) (node (lf 53328528793625) (lf 11953940565911115726914) (lf 108807751456828358694338600) (lf 3391869))) (node (node (node (lf 22541129293831) (lf 14630469667) (lf 22541129293831) (lf 22541129293831)) (lf 102266259734699) (lf 62128917192783) (lf 942167)) (node (node (lf 1728663) (lf 14630469699) (lf 1728663) (lf 1728663)) (lf 133603213615283) (lf 118211594469526) (lf 3391773)) (node (node (lf 10404369013426366930954) (lf 138554572243056) (lf 10404369013426366930954) (lf 10404369013426366930954)) (lf 1414163272303001626) (lf 9298154428528259072156) (lf 3359067)) (node (lf 88521357598865) (lf 5973286983) (lf 129758144512170) (lf 123154966773776))) (node (node (node (lf 9887797121271134789642) (lf 126455514972206) (lf 9887797121271134789642) (lf 9887797121271134789642)) (lf 11611234445) (lf 132506252353737) (lf 1711436585663037532)) (node (node (lf 954862087519273109) (lf 123159664394326) (lf 954862087519273109) (lf 954862087519273109)) (lf 7852171285) (lf 123709622509721) (lf 3309863)) (node (lf 85837127663781805736280084) (lf 68723570860085) (lf 1859683) (lf 3228003)) (node (lf 827445) (lf 15638012041) (lf 130307900154029) (lf 123155503644696))) (node (node (node (lf 43433863667727) (lf 128655075131446) (lf 43433863667727) (lf 43433863667727)) (lf 96768768688294) (lf 1744981) (lf 3187075)) (node (node (lf 14429708439) (lf 14630715482) (lf 14429708439) (lf 14429708439)) (lf 3691307031) (lf 1810525) (lf 3473723)) (node (lf 10551681742394114621454) (lf 1135011022027194524) (lf 1892455) (lf 3482023)) (node (lf 126456052383911) (lf 5167996941) (lf 1990771) (lf 119857237147676)))) (node (node (node (node (lf 1006706695) (lf 10604027934) (lf 1006706695) (lf 1006706695)) (lf 32438747504683) (lf 1504246261309030414) (lf 68727597867093)) (node (node (lf 114909770817679) (lf 14362001472) (lf 114909770817679) (lf 114909770817679)) (lf 132503030849681) (lf 5973401683) (lf 3277077)) (node (node (lf 7969822190145161560200) (lf 16913309820) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 66524816023593) (lf 139103053766861) (lf 3162443)) (node (lf 18143888220177) (lf 1876181) (lf 1049465172316979368) (lf 3539325))) (node (node (node (lf 110511187435657) (lf 16241279011) (lf 110511187435657) (lf 110511187435657)) (lf 3288703019) (lf 62128917192777) (lf 712759)) (node (node (lf 945853788618670228) (lf 117661569302606) (lf 945853788618670228) (lf 945853788618670228)) (lf 16308953267) (lf 66526963769431) (lf 3408159)) (node (lf 12550643867) (lf 103916399648923) (lf 53332555800609) (lf 3539291)) (node (lf 123705863938201) (lf 7047094345) (lf 68727060930667) (lf 133050571571216))) (node (node (node (lf 112161730035853) (lf 11677925422) (lf 112161730035853) (lf 112161730035853)) (lf 15906250925) (lf 8855446076609772716176) (lf 16980549869)) (node (node (lf 47830836387863) (lf 128657222615126) (lf 47830836387863) (lf 47830836387863)) (lf 12685090997) (lf 1008925627771322520) (lf 3326251)) (node (lf 121506572230797) (lf 68723839311901) (lf 133606435250403) (lf 3342697)) (node (lf 1876137) (lf 99739700883462732043010058) (lf 9298226494919463764140) (lf 128653061865496))) (node (node (node (lf 113811198828687) (lf 138550679928886) (lf 113811198828687) (lf 113811198828687)) (lf 1450033) (lf 6241853525) (lf 3260675)) (node (node (lf 48932092846101) (lf 126458870415456) (lf 48932092846101) (lf 48932092846101)) (lf 100617327796375) (lf 53332555816989) (lf 3350935)) (node (lf 720663361889681550) (lf 1441187618913452080) (lf 128108608413863) (lf 3309941)) (node (lf 7046766631) (lf 6241755149) (lf 64329148424243) (lf 126454307012636)))) (node (node (node (node (lf 1543626759) (lf 131951999451166) (lf 1543626759) (lf 1543626759)) (lf 58827026554891) (lf 114363102478534) (lf 139104664576181)) (node (node (lf 7674638256168252850312) (lf 1876032) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 1080961228892078224) (lf 5839052823) (lf 3293463)) (node (node (lf 50029859676187) (lf 15436021862) (lf 50029859676187) (lf 50029859676187)) (lf 101717107875993) (lf 123709890863261) (lf 3457359)) (node (lf 53328528777233) (lf 118211393167559) (lf 1630362445917470794) (lf 86871082516496))) (node (node (node (lf 2885787659) (lf 11677466670) (lf 2885787659) (lf 2885787659)) (lf 4094042157) (lf 114912858316945) (lf 8121131065)) (node (node (lf 1243039680132481045) (lf 15369617486) (lf 1243039680132481045) (lf 1243039680132481045)) (lf 4094074931) (lf 53332287332377) (lf 3522847)) (node (lf 14698143899) (lf 103366643826842) (lf 1585320401323032608) (lf 3408225)) (node (lf 1008894837687255184) (lf 14564270279) (lf 68727060930605) (lf 86871619387416))) (node (node (node (lf 43431850270727) (lf 12214362166) (lf 43431850270727) (lf 43431850270727)) (lf 1433647) (lf 133605092925651) (lf 139104664527069)) (node (node (lf 10256777044238889312262) (lf 138552827412566) (lf 10256777044238889312262) (lf 10256777044238889312262)) (lf 16443220149) (lf 1558296054712582170) (lf 3506479)) (node (lf 6936696433977169445004) (lf 103916399599773) (lf 827491) (lf 3506539)) (node (lf 1368103) (lf 129207314784459) (lf 1657386792527921200) (lf 138548666662936))) (node (node (node (lf 113261375897743) (lf 117660227125306) (lf 113261375897743) (lf 113261375897743)) (lf 35737416622097) (lf 7852433429) (lf 3350935)) (node (node (lf 119307817394327) (lf 15033368672) (lf 119307817394327) (lf 119307817394327)) (lf 828762948696850582) (lf 53332555767837) (lf 3473729)) (node (lf 87421510402190) (lf 11806208974138999439392) (lf 127558852591782) (lf 3309943)) (node (lf 11879653543) (lf 14832738507) (lf 134706483716307) (lf 10469965852)))) (node (node (node (node (lf 4764917767) (lf 11677319203) (lf 4764917767) (lf 4764917767)) (lf 102816082665643) (lf 1712209) (lf 991335)) (node (node (lf 1466517) (lf 16241279040) (lf 1466517) (lf 1466517)) (lf 102816619602099) (lf 118211661586583) (lf 3162395)) (node (node (lf 50031738740763) (lf 15704457322) (lf 50031738740763) (lf 50031738740763)) (lf 101716906541208) (lf 9298167940976811344076) (lf 3277139)) (node (lf 53330676293649) (lf 117661570236615) (lf 130307900334251) (lf 9664200720))) (node (node (node (lf 5033517067) (lf 119858445107246) (lf 5033517067) (lf 5033517067)) (lf 7315365933) (lf 123709085573265) (lf 66528306077785)) (node (node (lf 12147990677) (lf 133054732320846) (lf 12147990677) (lf 12147990677)) (lf 3825639445) (lf 103972048106303450790821912) (lf 3309861)) (node (lf 15944730714125) (lf 35738222026805) (lf 15101304993) (lf 3514795)) (node (lf 811043) (lf 15638077641) (lf 132507057873101) (lf 10201071640))) (node (node (node (lf 25840603750411) (lf 123157516910646) (lf 25840603750411) (lf 25840603750411)) (lf 1360113478899384334) (lf 133605361377491) (lf 2072801)) (node (node (lf 100615985504407) (lf 126458467762266) (lf 100615985504407) (lf 100615985504407)) (lf 3825655847) (lf 120960977617098) (lf 3326259)) (node (lf 8117414155484147122316) (lf 139100905906333) (lf 1876195) (lf 3285391)) (node (lf 127005875314855) (lf 128657491853515) (lf 16175177905) (lf 102265050841116))) (node (node (node (lf 44531361882121) (lf 15369453626) (lf 44531361882121) (lf 44531361882121)) (lf 62126769446957) (lf 16443416787) (lf 3547567)) (node (node (lf 119309428007061) (lf 15704342629) (lf 119309428007061) (lf 119309428007061)) (lf 35737953558581) (lf 105180088500219139439820828) (lf 3178821)) (node (lf 35736342749213) (lf 811075) (lf 66528037642313) (lf 3539321)) (node (lf 12416589993) (lf 15906513101) (lf 134156727894194) (lf 100066161770526))))) (node (node (node (node (node (lf 286727) (lf 117658348077086) (lf 286727) (lf 286727)) (lf 15637749897) (lf 1695823) (lf 68727597867123)) (node (node (lf 114908697059469) (lf 12483231802) (lf 114908697059469) (lf 114908697059469)) (lf 132503030849709) (lf 14832803989) (lf 3522833)) (node (node (lf 7969822190145161576596) (lf 983141) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 35737953542169) (lf 123709890977949) (lf 3342661)) (node (lf 35736342749201) (lf 1679561) (lf 132506789404873) (lf 3416479))) (node (node (node (lf 40133315338247) (lf 15435874339) (lf 40133315338247) (lf 40133315338247)) (lf 128654538801323) (lf 53331750412305) (lf 942135)) (node (node (lf 1466523) (lf 15435874371) (lf 1466523) (lf 1466523)) (lf 16308936883) (lf 1777753) (lf 3490077)) (node (node (lf 10671595675) (lf 16241328242) (lf 10671595675) (lf 10671595675)) (lf 1414163272302936090) (lf 9298167940976408625308) (lf 3391835)) (node (lf 123705863954585) (lf 7047028807) (lf 129758144315562) (lf 126453501706256))) (node (node (node (lf 95118293082253) (lf 128654538260526) (lf 95118293082253) (lf 95118293082253)) (lf 15906218155) (lf 123709085524113) (lf 1711436585663037500)) (node (node (lf 1237015) (lf 14362124374) (lf 1237015) (lf 1237015)) (lf 12416622771) (lf 119311441666201) (lf 3326247)) (node (lf 85837127663781805736280076) (lf 68723570860061) (lf 106993846205060452603936802) (lf 3309923)) (node (lf 10773348927599370633250) (lf 1663051) (lf 139104396091597) (lf 10201374744))) (node (node (node (lf 96217938927759) (lf 131953610063926) (lf 96217938927759) (lf 96217938927759)) (lf 96768768688270) (lf 5973385299) (lf 3195139)) (node (node (lf 14429905047) (lf 138553095848026) (lf 14429905047) (lf 14429905047)) (lf 101717107957927) (lf 53332555817045) (lf 3506491)) (node (lf 1288047087694594070) (lf 35738222010417) (lf 7047274535) (lf 3506545)) (node (lf 1384489) (lf 6241787981) (lf 7852679267) (lf 123155772080156)))) (node (node (node (node (lf 1543577607) (lf 15369224222) (lf 1543577607) (lf 1543577607)) (lf 58827026571307) (lf 1504245711217672206) (lf 68727597867061)) (node (node (lf 114908697043081) (lf 14630469696) (lf 114908697043081) (lf 114908697043081)) (lf 132503030833297) (lf 5973401671) (lf 3162391)) (node (node (lf 1269787) (lf 128658296356966) (lf 1269787) (lf 1269787)) (lf 66524816023577) (lf 121510733389981) (lf 3342667)) (node (lf 35736342732825) (lf 125358554317000) (lf 1080992018976014504) (lf 3383707))) (node (node (node (lf 109962438246537) (lf 983075) (lf 109962438246537) (lf 109962438246537)) (lf 4094009387) (lf 62128917192721) (lf 13798705061769037660214)) (node (node (lf 1220629) (lf 119860592590926) (lf 1220629) (lf 1220629)) (lf 16308986035) (lf 53332287348761) (lf 3440927)) (node (lf 14698127515) (lf 103916399583387) (lf 1585320401323098192) (lf 3244381)) (node (lf 123705863938193) (lf 7047159881) (lf 62129722712141) (lf 9664659472))) (node (node (node (lf 1171471) (lf 138550143057966) (lf 1171471) (lf 1171471)) (lf 12684992653) (lf 1728595) (lf 16980549853)) (node (node (lf 47832447000599) (lf 131955757547606) (lf 47832447000599) (lf 47832447000599)) (lf 12416622741) (lf 1794139) (lf 3359023)) (node (lf 121508719730843) (lf 95509714816837451367415836) (lf 128658297356515) (lf 3359083)) (node (lf 1482925) (lf 99740291179273090748661770) (lf 9298240007367613317292) (lf 131951596797976))) (node (node (node (lf 95668115996815) (lf 12482773050) (lf 95668115996815) (lf 95668115996815)) (lf 35737416622125) (lf 7852466261) (lf 3285391)) (node (node (lf 84628054252200188107210772) (lf 128657893703776) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 828762948696850582) (lf 68725718605909) (lf 3375425)) (node (lf 87971601793174) (lf 1441187618913452064) (lf 127008828350631) (lf 3342709)) (node (lf 3825606697) (lf 7315496973) (lf 7718330419) (lf 128653330300956)))) (node (node (node (node (lf 2617368583) (lf 133051511095326) (lf 2617368583) (lf 2617368583)) (lf 58827831861259) (lf 114363102478478) (lf 134706483601589)) (node (node (lf 7674638256168252833928) (lf 15435874368) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1466419) (lf 119311441748167) (lf 3375385)) (node (node (lf 50031738724379) (lf 138553901154406) (lf 50031738724379) (lf 50031738724379)) (lf 101717040857256) (lf 139103322218653) (lf 3490127)) (node (lf 53330676293661) (lf 127007486189767) (lf 1630362445917470762) (lf 95667175669776))) (node (node (node (lf 1812062219) (lf 11677491246) (lf 1812062219) (lf 1812062219)) (lf 3288702989) (lf 123709085573321) (lf 8121032793)) (node (node (lf 10537345173) (lf 126457662455886) (lf 10537345173) (lf 10537345173)) (lf 3557187605) (lf 66526963769417) (lf 3178789)) (node (lf 14698373275) (lf 103366643761306) (lf 1585320401054597152) (lf 3440993)) (node (lf 319523) (lf 15638012103) (lf 110016382146554406048989228) (lf 95667712540696))) (node (node (node (lf 25840603766799) (lf 113261912113206) (lf 25840603766799) (lf 25840603766799)) (lf 26941189349391) (lf 14430150867) (lf 139104664395965)) (node (node (lf 10671562903) (lf 123159932829786) (lf 10671562903) (lf 10671562903)) (lf 9002857885867424759956) (lf 1558295504352788506) (lf 3522863)) (node (lf 8117288054694580748428) (lf 139100906021037) (lf 860261) (lf 3539307)) (node (lf 88859811120682653817520134) (lf 129207314800843) (lf 1657386792527724592) (lf 86871887822876))) (node (node (node (lf 1187857) (lf 119859250413626) (lf 1187857) (lf 1187857)) (lf 62126769446959) (lf 102762974726248130400632852) (lf 3416479)) (node (node (lf 101715094462601) (lf 138553498501216) (lf 101715094462601) (lf 101715094462601)) (lf 101167352037526) (lf 68725987057741) (lf 3506497)) (node (lf 1318945) (lf 581699) (lf 127008761233574) (lf 3342711)) (node (lf 12416524455) (lf 15906480331) (lf 134706483716275) (lf 138548935098396)))) (node (node (node (node (lf 4765048839) (lf 12214255651) (lf 4765048839) (lf 4765048839)) (lf 129204361732267) (lf 53331750412365) (lf 991319)) (node (node (lf 1728661) (lf 983104) (lf 1728661) (lf 1728661)) (lf 12282405043) (lf 118761685926086) (lf 3244315)) (node (node (lf 50031738707979) (lf 138554169589866) (lf 50031738707979) (lf 50031738707979)) (lf 1531963) (lf 8265136760400524181660) (lf 3342675)) (node (lf 88521357631641) (lf 126457663258823) (lf 130307900137643) (lf 113259361976336))) (node (node (node (lf 1155085) (lf 123156980039726) (lf 1155085) (lf 1155085)) (lf 7315234829) (lf 132505178595473) (lf 66527500640313)) (node (node (lf 14295474325) (lf 13825409102) (lf 14295474325) (lf 14295474325)) (lf 7852204085) (lf 123709622509781) (lf 3326245)) (node (lf 33537050976269) (lf 35738222026797) (lf 15101272273) (lf 3539297)) (node (lf 434217) (lf 14027399305) (lf 132507057873069) (lf 113259898847256))) (node (node (node (lf 43432789794827) (lf 12214640694) (lf 43432789794827) (lf 43432789794827)) (lf 1360112928808026126) (lf 14698602707) (lf 1974497)) (node (node (lf 118208171548823) (lf 128657491050586) (lf 118208171548823) (lf 118208171548823)) (lf 3825655831) (lf 120960977617050) (lf 3211577)) (node (lf 8117414157133615890572) (lf 1135011022429913260) (lf 1908965) (lf 3375473)) (node (lf 127005875364007) (lf 128657491869899) (lf 16175145137) (lf 10469507100))) (node (node (node (lf 82209907429036952849072140) (lf 126456320278586) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 35737416572945) (lf 14832836821) (lf 3383707)) (node (node (lf 119309428072601) (lf 15705350250) (lf 119309428072601) (lf 119309428072601)) (lf 35737953558569) (lf 105181121517887267174711324) (lf 3195205)) (node (lf 53328528793629) (lf 696393) (lf 66528037642281) (lf 3187075)) (node (lf 11879653513) (lf 14027432077) (lf 134156727763122) (lf 102265185058846))))) (node (node (node (node (node (lf 548871) (lf 119857371365406) (lf 548871) (lf 548871)) (lf 8560118009301034123400) (lf 1504246261309063238) (lf 68727329415253)) (node (node (lf 97316511015049) (lf 138550948364346) (lf 97316511015049) (lf 97316511015049)) (lf 97318524493969) (lf 9003002018649834406036) (lf 3178773)) (node (node (lf 7969822186296669536392) (lf 1876088) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 66524816023605) (lf 139103053766869) (lf 3211591)) (node (lf 53328528793617) (lf 1745097) (lf 132506789404841) (lf 3473789))) (node (node (node (lf 9740205152083120300038) (lf 15704342563) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 128655344107691) (lf 62127843434513) (lf 843863)) (node (node (lf 1728667) (lf 16241279043) (lf 1728667) (lf 1728667)) (lf 12550856883) (lf 53332287348821) (lf 3522845)) (node (node (lf 102815008792731) (lf 138554706460786) (lf 102815008792731) (lf 102815008792731)) (lf 1414162721943142426) (lf 1843297) (lf 3473755)) (node (lf 123705863954577) (lf 4899528713) (lf 129207784521898) (lf 128652524994576))) (node (node (node (lf 112710479126669) (lf 131953073193006) (lf 112710479126669) (lf 112710479126669)) (lf 12685025453) (lf 132505178546321) (lf 1711436585662906428)) (node (node (lf 17044108140551) (lf 15369683030) (lf 17044108140551) (lf 17044108140551)) (lf 12685058227) (lf 123709622493337) (lf 3162411)) (node (lf 121506840682651) (lf 68723839311925) (lf 106994141352965631956762658) (lf 3342691)) (node (lf 1417385) (lf 58829979639883) (lf 132507057627309) (lf 15369175064))) (node (node (node (lf 113810124972175) (lf 133053121708086) (lf 113810124972175) (lf 113810124972175)) (lf 96768768655502) (lf 7852433491) (lf 3227907)) (node (node (lf 118209782210711) (lf 15033213024) (lf 118209782210711) (lf 118209782210711)) (lf 101717107957911) (lf 53332555817037) (lf 3522875)) (node (lf 1288047087694594062) (lf 35737953509409) (lf 6912794663) (lf 3539313)) (node (lf 3288670247) (lf 5436448781) (lf 7852679251) (lf 10469810204)))) (node (node (node (node (lf 2617319431) (lf 126454441230366) (lf 2617319431) (lf 2617319431)) (lf 58827831877675) (lf 114912858300559) (lf 112434528969722038816768052)) (node (node (lf 7674566190327676371080) (lf 15033172032) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 132503030800529) (lf 5973401623) (lf 3211543)) (node (node (lf 17044376608779) (lf 131956831289446) (lf 17044376608779) (lf 17044376608779)) (lf 94300641405253634983526424) (lf 139103053766813) (lf 3359055)) (node (lf 53328528777241) (lf 1630279) (lf 1925227) (lf 83572547584016))) (node (node (node (lf 109962438312073) (lf 100067235512366) (lf 109962438312073) (lf 109962438312073)) (lf 3020251149) (lf 123709085573325) (lf 8121131113)) (node (node (lf 1243022086335823893) (lf 123159127523406) (lf 1243022086335823893) (lf 1243022086335823893)) (lf 1482805) (lf 66526426882073) (lf 3473695)) (node (lf 120409073885339) (lf 846779546229620890) (lf 12986944727638820388896) (lf 3318163)) (node (lf 123705863905425) (lf 7047028745) (lf 62129722712109) (lf 138548129792016))) (node (node (node (lf 17043571204107) (lf 102266795671606) (lf 17043571204107) (lf 17043571204107)) (lf 15906349229) (lf 12470512451469814947906) (lf 16980549821)) (node (node (lf 30238650327047) (lf 133055269191766) (lf 30238650327047) (lf 30238650327047)) (lf 16443187381) (lf 1558296054712647754) (lf 3408175)) (node (lf 103914654638229) (lf 103916399665309) (lf 133056343867619) (lf 3391851)) (node (lf 1876149) (lf 120410416455883) (lf 1974385) (lf 133051108442136))) (node (node (node (lf 113260302041231) (lf 12482797626) (lf 113260302041231) (lf 113260302041231)) (lf 35737416622121) (lf 5973385237) (lf 3293443)) (node (node (lf 84628054252200188107210760) (lf 131956428636256) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 101167352135846) (lf 68725718605853) (lf 3408193)) (node (lf 87971601793166) (lf 1441187618913386528) (lf 127558852821190) (lf 3252619)) (node (lf 3288670217) (lf 59929625468941) (lf 7718199347) (lf 131951865233436)))) (node (node (node (node (lf 4764852231) (lf 10604183582) (lf 4764852231) (lf 4764852231)) (lf 90067113590792198824411146) (lf 114363102445710) (lf 1135041811574325428)) (node (node (lf 1237141) (lf 15704342592) (lf 1237141) (lf 1237141)) (lf 63225878454323) (lf 119311441748119) (lf 3424537)) (node (node (lf 32437673615371) (lf 131957099724906) (lf 32437673615371) (lf 32437673615371)) (lf 101717040857240) (lf 139103053717661) (lf 3539279)) (node (lf 35736342700049) (lf 127008023060679) (lf 1630362445917274154) (lf 100065222246416))) (node (node (node (lf 2885902347) (lf 113261375242286) (lf 2885902347) (lf 2885902347)) (lf 7315267629) (lf 132505178595529) (lf 8121032761)) (node (node (lf 12147957909) (lf 128656685744206) (lf 12147957909) (lf 12147957909)) (lf 7852171315) (lf 53332287234073) (lf 3195173)) (node (lf 981886983952629915) (lf 102816283967642) (lf 12986944727638820388896) (lf 3473761)) (node (lf 352291) (lf 13490512009) (lf 110016824868412175078228012) (lf 100065759117336))) (node (node (node (lf 43432789811215) (lf 117659958689846) (lf 43432789811215) (lf 43432789811215)) (lf 1360113478899417126) (lf 133605361361107) (lf 1139544861982818492)) (node (node (lf 12282175639) (lf 14630559834) (lf 12282175639) (lf 12282175639)) (lf 1499191) (lf 121510733439179) (lf 3162419)) (node (lf 8117414157133615939732) (lf 139100906021021) (lf 893029) (lf 3244397)) (node (lf 100617059377319) (lf 119860593524939) (lf 1657386792259289136) (lf 95667980976156))) (node (node (node (lf 18143082815497) (lf 123157785346106) (lf 18143082815497) (lf 18143082815497)) (lf 62125695688721) (lf 14564368595) (lf 3482023)) (node (node (lf 119307817394325) (lf 15435874405) (lf 119307817394325) (lf 119307817394325)) (lf 100617260679318) (lf 53332555702301) (lf 3522881)) (node (lf 18144022470681) (lf 614467) (lf 1908841) (lf 3424633)) (node (lf 11342766217) (lf 13758980237) (lf 133605898215603) (lf 10603487262)))) (node (node (node (node (lf 1122313) (lf 12482723875) (lf 1122313) (lf 1122313)) (lf 129205167038635) (lf 53331750412361) (lf 991287)) (node (node (lf 1269911) (lf 16912449600) (lf 1269911) (lf 1269911)) (lf 133602945179827) (lf 118761685926038) (lf 3293467)) (node (node (lf 10404224882845128286218) (lf 133057014022256) (lf 10404224882845128286218) (lf 10404224882845128286218)) (lf 33539064422427) (lf 9298167940976811344028) (lf 3424597)) (node (lf 88521357631633) (lf 126458200129735) (lf 129207851638955) (lf 117657408552976))) (node (node (node (lf 24740957921293) (lf 11677769774) (lf 24740957921293) (lf 24740957921293)) (lf 11879686315) (lf 123709085556881) (lf 13872496542763149099064)) (node (node (lf 99516339658901) (lf 138552290541646) (lf 99516339658901) (lf 99516339658901)) (lf 4094074901) (lf 119311441764505) (lf 3162407)) (node (lf 51129237020685) (lf 35738222026781) (lf 15101272225) (lf 3162467)) (node (lf 434221) (lf 15638143177) (lf 139104127639757) (lf 117657945423896))) (node (node (node (lf 25840603750407) (lf 15369420854) (lf 25840603750407) (lf 25840603750407)) (lf 97318524477583) (lf 16309215443) (lf 16913400032)) (node (node (lf 118209782161559) (lf 131956025983066) (lf 118209782161559) (lf 118209782161559)) (lf 3691405351) (lf 120960977551514) (lf 3359035)) (node (lf 1302559) (lf 1135011022429913244) (lf 1941733) (lf 3408241)) (node (lf 100067236446375) (lf 5436448843) (lf 132506789224625) (lf 113260167282716))) (node (node (node (lf 82209907429036952849072136) (lf 128655343566906) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 62126769446953) (lf 16443449557) (lf 3178761)) (node (node (lf 119309428007049) (lf 16108003440) (lf 119309428007049) (lf 119309428007049)) (lf 35737953558553) (lf 123709890978005) (lf 3227973)) (node (lf 18144022437905) (lf 696397) (lf 62129453998121) (lf 3219847)) (node (lf 15637815465) (lf 15906611405) (lf 1099011914909499570) (lf 10603724830))))) (node (node (node (node (node (lf 1161964990027087878) (lf 123155906297886) (lf 1161964990027087878) (lf 1161964990027087878)) (lf 1400875) (lf 1504246261309063182) (lf 68727329415221)) (node (node (lf 114908697059465) (lf 13825065024) (lf 114908697059465) (lf 114908697059465)) (lf 132503030849705) (lf 1761367) (lf 3227925)) (node (node (lf 7969822190145161576584) (lf 16912449637) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 35737953443865) (lf 121510733455517) (lf 3342663)) (node (lf 53330676293663) (lf 1745101) (lf 128108608430249) (lf 3506557))) (node (node (node (lf 92919001391241) (lf 16107044899) (lf 92919001391241) (lf 92919001391241)) (lf 1417261) (lf 62128917192781) (lf 843831)) (node (node (lf 1728691) (lf 983107) (lf 1728691) (lf 1728691)) (lf 133603213631667) (lf 53332287348809) (lf 3359007)) (node (node (lf 120407194837147) (lf 16912449656) (lf 120407194837147) (lf 120407194837147)) (lf 103916399648939) (lf 53332555800657) (lf 3490139)) (node (lf 88521223381137) (lf 5973352521) (lf 1941613) (lf 131951059927056))) (node (node (node (lf 112161729937549) (lf 133052584837166) (lf 112161729937549) (lf 112161729937549)) (lf 11879686285) (lf 8265082710607389065360) (lf 1711436585126035516)) (node (node (lf 30238650343447) (lf 126458199326806) (lf 30238650343447) (lf 30238650343447)) (lf 16443154611) (lf 123709622395033) (lf 3309867)) (node (lf 103914386186389) (lf 68723839311917) (lf 106994141370980030466244642) (lf 3309929)) (node (lf 1482921) (lf 58829174300683) (lf 9298240007368016167084) (lf 126454038577176))) (node (node (node (lf 113811198713999) (lf 12214796342) (lf 113811198713999) (lf 113811198713999)) (lf 96218677297294) (lf 5704933397) (lf 3252619)) (node (node (lf 1253401) (lf 15369764960) (lf 1253401) (lf 1253401)) (lf 101717107859607) (lf 68725987057755) (lf 3277117)) (node (lf 1288047087694561294) (lf 11806208974138999439392) (lf 128108608643271) (lf 3359091)) (node (lf 3825541159) (lf 7315628109) (lf 7852679219) (lf 15369207836)))) (node (node (node (node (lf 4764803079) (lf 128653464518686) (lf 4764803079) (lf 4764803079)) (lf 58827831894059) (lf 113813078204559) (lf 139104664576213)) (node (node (lf 7674638256168252850316) (lf 827456) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 1080961229026328744) (lf 5839151127) (lf 3277079)) (node (node (lf 32437673631771) (lf 133056342933606) (lf 32437673631771) (lf 32437673631771)) (lf 101717107974297) (lf 123709890928797) (lf 3408207)) (node (lf 35736342732817) (lf 98531217821732469624815622) (lf 58830516477995) (lf 85771570872336))) (node (node (node (lf 1006739467) (lf 102266258800686) (lf 1006739467) (lf 1006739467)) (lf 7315234859) (lf 132505178595533) (lf 8121131097)) (node (node (lf 1243039678521868309) (lf 13825253454) (lf 1243039678521868309) (lf 1243039678521868309)) (lf 3825639475) (lf 66526963769429) (lf 3490079)) (node (lf 12550660251) (lf 103366643826858) (lf 1585320401323098144) (lf 3375457)) (node (lf 1008894837821505680) (lf 14027399367) (lf 68726792478765) (lf 85772107743256))) (node (node (node (lf 17043571204103) (lf 12214337590) (lf 17043571204103) (lf 17043571204103)) (lf 8707709976289488486540) (lf 120410953392339) (lf 16980484317)) (node (node (lf 47832447049751) (lf 14362280022) (lf 47832447049751) (lf 47832447049751)) (lf 12685058197) (lf 1558296054712647706) (lf 3457327)) (node (lf 121508719763613) (lf 139100906021045) (lf 133056612303075) (lf 3457387)) (node (lf 125356406571176) (lf 129206509478091) (lf 1657386792527921232) (lf 10201530392))) (node (node (node (lf 113261375783055) (lf 113262180548666) (lf 113261375783055) (lf 113261375783055)) (lf 62125695688745) (lf 6241820693) (lf 3326211)) (node (node (lf 84628054252200188107194376) (lf 133055940280416) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 101167352135830) (lf 68725987057749) (lf 3440961)) (node (lf 87971601760398) (lf 1441187618644951072) (lf 127558852821158) (lf 3277175)) (node (lf 7046897705) (lf 14027432139) (lf 13651113095330339110962) (lf 133051376877596)))) (node (node (node (node (lf 2617434119) (lf 138549069316126) (lf 2617434119) (lf 2617434119)) (lf 90068884478223274941366282) (lf 113813011087502) (lf 991347)) (node (node (lf 1269909) (lf 16107044928) (lf 1269909) (lf 1269909)) (lf 11289920813158069854242) (lf 119311441649815) (lf 3522841)) (node (node (lf 50029859659787) (lf 133056611369066) (lf 50029859659787) (lf 50029859659787)) (lf 101717040758936) (lf 139103053652125) (lf 3162451)) (node (lf 53330676293657) (lf 127008023109831) (lf 1630361895557480490) (lf 102264245534736))) (node (node (node (lf 5033385995) (lf 117659421818926) (lf 5033385995) (lf 5033385995)) (lf 4094009357) (lf 114912858284177) (lf 8120901689)) (node (node (lf 14295441557) (lf 131955220676686) (lf 14295441557) (lf 14295441557)) (lf 4094107701) (lf 66526963769369) (lf 3260709)) (node (lf 1286173) (lf 1548349) (lf 15101305049) (lf 3490145)) (node (lf 417827) (lf 14564335817) (lf 110016824881924623227781164) (lf 102264782405656))) (node (node (node (lf 43433863553039) (lf 119858981978166) (lf 43433863553039) (lf 43433863553039)) (lf 1360113478899417102) (lf 16309199059) (lf 2072817)) (node (node (lf 14429659287) (lf 15369715802) (lf 14429659287) (lf 14429659287)) (lf 3825655859) (lf 121510733373595) (lf 3309875)) (node (lf 8117414157133615939724) (lf 139100905971869) (lf 958565) (lf 3342701)) (node (lf 127005338443943) (lf 128656686547147) (lf 16175177961) (lf 100066027552796))) (node (node (node (lf 26939175837705) (lf 12483076154) (lf 26939175837705) (lf 26939175837705)) (lf 35737416605713) (lf 14832804051) (lf 3514795)) (node (node (lf 119307280490633) (lf 15436914790) (lf 119307280490633) (lf 119307280490633)) (lf 1515577) (lf 68725987057693) (lf 3547567)) (node (lf 18144022470673) (lf 680003) (lf 66528037642343) (lf 3449251)) (node (lf 15637749927) (lf 14832771277) (lf 134156727894226) (lf 95668115193886)))) (node (node (node (node (lf 13745036271623) (lf 14362001443) (lf 13745036271623) (lf 13745036271623)) (lf 129205167055019) (lf 62127843434569) (lf 942183)) (node (node (lf 1466519) (lf 14362001475) (lf 1466519) (lf 1466519)) (lf 12550840499) (lf 118761685827734) (lf 3375389)) (node (node (lf 10404368998033204142090) (lf 16107110512) (lf 10404368998033204142090) (lf 10404368998033204142090)) (lf 1414163272303001642) (lf 9298167940976811278492) (lf 3211609)) (node (lf 123705863954589) (lf 1646665) (lf 129758144512202) (lf 119856431841296))) (node (node (node (lf 42333143965709) (lf 15369355310) (lf 42333143965709) (lf 42333143965709)) (lf 12684992683) (lf 132505178579089) (lf 2072701)) (node (node (lf 117108525703317) (lf 119861129461846) (lf 117108525703317) (lf 117108525703317)) (lf 7852236853) (lf 123709622509769) (lf 3211559)) (node (lf 51131384569877) (lf 68723839311931) (lf 1013430876934635680) (lf 3195235)) (node (lf 827437) (lf 14564270217) (lf 139104127639725) (lf 119856968712216))) (node (node (node (lf 43432789794823) (lf 126456051843126) (lf 43432789794823) (lf 43432789794823)) (lf 96218744414351) (lf 16309248211) (lf 3162371)) (node (node (lf 12282224791) (lf 133055537627226) (lf 12282224791) (lf 12282224791)) (lf 3691405335) (lf 120410617757850) (lf 3391803)) (node (lf 10551681742394114621454) (lf 1135011022429847708) (lf 2007269) (lf 3457393)) (node (lf 126455515512999) (lf 6241755211) (lf 1085497268139327664) (lf 117658213859356))) (node (node (node (lf 79724190736521) (lf 131953878499386) (lf 79724190736521) (lf 79724190736521)) (lf 62126769446929) (lf 14564368533) (lf 3178765)) (node (node (lf 6789122479188201341064) (lf 16241279077) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 66524816023607) (lf 123709890977997) (lf 3260741)) (node (lf 35736342749209) (lf 827469) (lf 108807456308923179341512744) (lf 3375485)) (node (lf 12416524425) (lf 14832738445) (lf 133605831098546) (lf 10603749406))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x20ea494c4590935 0x16d2495c7a104ea 0x9fc418492d8aaa 0x9cc3cc492f84ea) (w 0x1012497c92f0f26 0x23c445d89318842 0x18644864933923e 0xedc1c54935923e)) (q (w 0x105c1d78412926f 0x24ee31288ce9273 0x219a49ec45d0935 0x1e2c353493f8c4e) (w 0x58c4a1c6eb1283 0x251e25b87c6928b 0xdb24a4c78b0dd5 0x12dc3e5494b9286))) (q (q (w 0x58a4a6c91f11da 0x220c0c3894f8232 0x1f1a4a8c8e1102a 0x186447849538c32) (w 0x274198495591d2 0x2566218841292af 0x19e437a495b80ce 0x23a24afc36f12bb)) (q (w 0x1bca4a3c911128e 0x2586357836f0cee 0x21d23bac7770ee9 0x19e43bc49638232) (w 0x25962a4856c8ef3 0xe2a4b3c3bd1279 0x1e2c36549698986 0x25b60c3853292d7)))) (q (q (q (w 0x12844b7c09f0bfd 0x2504397497188ba 0x25b44bac16712e7 0x24fe30c893e92db) (w 0x24fc488861d10bd 0x17c425080e3127f 0x1b724b8c9710a92 0x1cb435c49778f16)) (q (w 0xe044bcc1c30e02 0x25f61cb893e92f7 0x77a4bfc1f305dd 0xbbc0f981cf0436) (w 0xe5c4be80e305ea 0xe2c1e786490b46 0x23a24c0c55f0722 0x17cc4c049838c32))) (q (q (w 0xe441c583cf0b3e 0x183c324855f12e2 0xaa40ee45f38c22 0x15b40fb81cf0436) (w 0x231c4b8c3930ae6 0x233c30889818c32 0xf3c1c585f30b42 0x157c30786490b3e)) (q (w 0x1b4c3bc863c930b 0x774177825b05ee 0x105410d804b106e 0x7dc2ba83b9039e) (w 0xe4c2b9856d03a2 0x1de610386010abe 0x1de44c3c619118d 0x18444c285ff0142))))) (q (q (q (q (w 0xf3c1c585a1119e 0x17cc2cf855f0c1e 0x252436547798c92 0x9cc12d836f130b) (w 0x5cc17b88371313 0x404082821b0096 0xee41e081cf082a 0x15cc2b681d103ee)) (q (w 0x28430c88c70726 0x232c46786110136 0xe2c2d082070cae 0x167c2af860f079e) (w 0x17fa4c5c6490be6 0x12dc3de898b1302 0xf3c1c587790946 0x183c2af859f0b42))) (q (q (w 0x196446088cf0c22 0x13623bcc6490be6 0x15244c3498187a6 0x17ce2f988cf0ef2) (w 0x162a3bcc2f705dd 0xfbc49b498783ee 0x12824c6c4151317 0x1864485498f813e)) (q (w 0x17fc4c783971323 0x263e2f988c91232 0x263a4c9c78b0eb5 0x263e2f988c908ba) (w 0x132426d838307b1 0x128424d80d7013a 0x203c0cc896c932b 0x132421880db0f4a)))) (q (q (q (w 0x12c20c83b70716 0x30c4ca84170822 0xe5c24d84a10946 0x23244c7854b0be2) (w 0x19642af85f311d6 0xe2a2f9c60f0c96 0xbba4b6c431086e 0xbd24c7c0d50552)) (q (w 0x265615485ff0ad6 0x17cc4cbc61b1231 0x105c49c839c9333 0x1ac633c86b09337) (w 0x16d437e876d0ea9 0x87c13345b58702 0x267e1038332933b 0xbba4d0c6251221))) (q (q (w 0x25ac3ad49a3854e 0x269e139836e934b 0x26a646e84e90fd9 0x186c48f89891091) (w 0xbdc18c810102e6 0x86c02581dd05de 0x28404d81cf082a 0xee41e083bd03a2)) (q (w 0x15b42b985ff03ee 0xf3c1c5839312e2 0x195c2af85490b3e 0x81c32486110c1e) (w 0xf0430d89108783 0x1b3c3b086ac8783 0x262619e87ec92e3 0x26ae0b7809d02d9)))))) (q (q (q (q (q (w 0x26b61b5833d0fc1 0x26be155812f0661 0x220a1e0c6250781 0x26824d8c87b0c32) (w 0x186c48f49a18c36 0x26d630d88f09367 0x16844d0c5491341 0x266432485f30782)) (q (w 0x17ce30d889a8783 0x186444949998782 0xe444b3856d136f 0xf3c1c589991112) (w 0x183c324855f0b3e 0x259e1e088951136 0x226c4b38549136d 0x231a1e0c3c1112a))) (q (q (w 0x24424b3c6190c36 0x136a49dc9671276 0x4640b249678262 0x20da4dcc1871333) (w 0x26f642489bb8c36 0x26fe30d862910cd 0x26fc467861d10a9 0x26364c684169383)) (q (w 0x7642b8820105d9 0x271610782569387 0x271e0c381830f41 0xdbc299863b0ba9) (w 0x18ee375872f0eb6 0x5ba4e4c4390829 0x152446c49cb834a 0x273630b861911be)))) (q (q (q (w 0x1acc36ac77b0da9 0x5c24e7c1c3052e 0xcfc1b449d181ca 0x2756166861493a7) (w 0xd0630583410c85 0x9be137857b0ba1 0x275e1d783b7093d 0x59a4ecc97102c9)) (q (w 0x1baa4edc181018e 0xdac18f89dd92ee 0x70a4efc187067e 0x1a0435b804106fe) (w 0x1a1c34486670cd6 0xdfe0018001015a 0x22724f0c1a91119 0x54c445888d0a02))) (q (q (w 0x1b3c12c49e393c2 0x27960b386ad0cea 0x24006807700ea 0x1db434349e78016) (w 0x1041be80ae93d3 0xdf6000867f0d0a 0x262a33fc9e30f71 0x19fc3ed49e388ea)) (q (w 0x1cac3b686fc8cff 0xfb423784f90702 0x1caa1f6c6450c86 0x13e44f4c0af13d2) (w 0x19fa27cc46f07d2 0x8c01d800507da 0xaf40e0810b0156 0x4e4010837f0582))))) (q (q (q (q (w 0x13ea1f6c22d003e 0x27a623783e913d2 0x14c24f5c1db0add 0x4e403c807513d2) (w 0xb0415e8643003e 0x7c010813906fe 0x11b4237852c93d3 0x1a043338687015e)) (q (w 0xfb44f483eb0082 0x1bac397877f06ce 0x2c0b386a70cf6 0x1e403a80770012) (w 0x841bf82bd0572 0x198436282150232 0x279c00f813906fa 0x106000822d0006))) (q (q (w 0x191c15f823706fd 0xb0432242158c82 0x85411d837f057a 0x8dc15e837e842b) (w 0x140c0d48152846f 0xfae4a1816686cf 0x6f405643ed86da 0x19fa056c68506fa)) (q (w 0x2ac01d84f9042a 0xe021bec1390216 0xacc37f837f037e 0x2bc344831f0cd6) (w 0x8dc002846f07d2 0xfb4298837c89f3 0x1cbc11b807900ee 0x13e4353867b0efe)))) (q (q (q (w 0x59c35486730dbe 0x48403a80090016 0x2b433086990002 0x8c01081390082) (w 0x144c4464041803e 0x1ee21bec153113a 0xdf63ed837d13c2 0x1dfc33d86a702cd)) (q (w 0x27840a984e1042a 0x8411b83ed06fa 0x2c004807700ea 0x7c055810b0272) (w 0x8dc1f687b90076 0x1d400f80210272 0xdf6005800900ee 0x13e634487590dfd))) (q (q (w 0x1f6a057c0af0702 0x4e411b83ed06fa 0x1dc03a801f0042 0x21aa1bec00b0012) (w 0x14c2296c89d06aa 0x14b40ac84e112ea 0x1e043c187308ccf 0x19fe10a85310cd7)) (q (w 0x1394057468189ce 0x1f6a342c00509c6 0xfb41be86810cce 0x1dc01d80090016) (w 0x42c055807900ea 0x7c0108139046e 0xcc2020c0410232 0x36c0b7437d86aa))))))) (q (q (q (q (q (q (w 0x1ff444480690ccf 0x5aa343c831110e 0x1b163fb883701b6 0x5ac06c80db10a9) (w 0x66c0d4880693cf 0x130406d810093d3 0x27be3fe888913db 0x27c6416806910a5)) (q (w 0x213a4f9c67b0efd 0x27de06c89f58c52 0x27bc1c584c70202 0x144428787fd1122) (w 0xec0858153003a 0x278444680410156 0x21a431488d093df 0x40406c80db13f3))) (q (q (w 0x242440b838b098e 0x27ee28985110a1e 0x27f606d84c30201 0x216406c831101fd) (w 0x73c4fe88c10c52 0x14541ac83570716 0x239c40388f30a2e 0x54c270821513f6)) (q (w 0x2ac01d801d02a2 0x1bb433987810216 0x27bc03a804106da 0x7c0108139046e) (w 0x27a602089e900ee 0x1bb44f7c36d0f71 0x1f4410a87810ce6 0x67c0a984e10a26)))) (q (q (q (w 0xec4f487c10f62 0x42c055807500ee 0x4e400f8021046e 0xc444df49e98082) (w 0x27f444489f701fe 0xd641ab838b039e 0x224444e85170a2a 0x19dc379836d0ffa)) (q (w 0x54c27085310e6e 0x1ce439b49f782a2 0x14c4500c6f313ff 0x1a14502c36d1407) (w 0x66c40487fd140f 0x27de055801d13ee 0x1cdc33b86f313dd 0x27dc3e186850a62))) (q (q (w 0x1dc01d89e90d02 0x42c03c80750046 0x1a6408f8021046e 0x400f80ad0cc2) (w 0x1c42342c0410272 0x18a43ef47118ec2 0x5ac06c80db0fae 0x27a636582588f87)) (q (w 0xdb44f7c6eb0cf6 0x19ec38684089413 0x14c4506c72f1417 0x1f6c50387e2941f) (w 0x1ebc3f287c30346 0x8c03b86850fa6 0x8dc085807900ea 0x198434c811f0042))))) (q (q (q (q (w 0x4e4000801f015a 0x1ce438940418082 0x102408fc6d1015b 0x1bb41b8413984b2) (w 0x1e04084867305ee 0x1ff41c58215098e 0x144c288850f102e 0x54c2708137046e)) (q (w 0x1a1640580ab0076 0x1bd410a86790f11 0x1fe234cc23706da 0x1a62389c8150c3a) (w 0x1d43fe813700ee 0x20123e1c01f0042 0x1f0c40b850d13ee 0x1dc00e8685100e))) (q (q (w 0x8dc03c80750046 0x138400f8021026e 0x1a16055803b02a6 0x57c10a89f30d4d) (w 0x7c004800b0f87 0x1f9602080750042 0x2400587c31139 0x10403a8021003e)) (q (w 0x57e4a5815e8f87 0x54c27085130f85 0x8dc0af80ab0076 0x10400f8021026e) (w 0x2c004807700ea 0x27ce4b985308f87 0x28464468a0782c2 0x1384342815f0f86)))) (q (q (q (w 0xec004800b02a6 0x2ac03c807500ee 0x8409b82370082 0x1e0c3764685803e) (w 0x284e1b687c38f02 0x1423783e9015d 0xacc116837e87d3 0x14c250ac3210646)) (q (w 0x281250bc6770e6e 0x1bcc1b64a19846e 0x281250dc7370cee 0x202440387fd07d2) (w 0x281a50ec137046e 0x57c4f0888f07d2 0x2c34281a9143a 0x1d401180770012))) (q (q (w 0x4dc11b804100f2 0x2ba342c01f0042 0x134426783e108ce 0x1c82057c3e9000a) (w 0x281e39789e18f16 0x1bac33d86dd1429 0x1ff450ec23706da 0x7c03b81290ff6)) (q (w 0x4dc02080750042 0x8dc50a4a1f8d0a 0x6fc0e0837e942b 0x70633b86e2837f) (w 0xdfe0b086af142a 0x1aa4510c7830dbd 0x4a41bf886a9447 0x2c3428a1f02be)))))) (q (q (q (q (q (w 0x10403a80770012 0x7c09b8021046e 0x7060e0872686ff 0x1a1643a835511e5) (w 0x287e094812b10e5 0x2bc512c9e10efd 0x144c44e8a27842a 0x28a609b81bf07d2)) (q (w 0x28a4446868113ed 0x57411b80790046 0xec1bf819b02a6 0x10409b8a1d0156) (w 0x1dc00f802100ea 0x223433f889c8d03 0x1a0444583670a1a 0x1e403a8077143a))) (q (q (w 0x840df83e90082 0x54c00f8023026e 0x2ac01d837f0336 0x6fc1f48a268d03) (w 0x57402089fb13ef 0x7c0108023026e 0xdfc0cd8153003a 0x215a4fdc0ab0076)) (q (w 0x27f406c88bf0c52 0x27ec46b838b02d6 0x54c1b385110a1e 0xdfc0cd803b0156) (w 0xdb44464367803a 0x27ee37687310a62 0x8542968a050d09 0xd9c4fd86730f02)))) (q (q (q (w 0x8dc03c807500ee 0x4dc01081bf07d2 0x66c0a8801f0046 0x1a04055803b06fe) (w 0x1ee21b3c37f0246 0x24005837f82be 0x8dc020807500ee 0xd9c00f81370042)) (q (w 0x19ec36e8a148a5b 0x144c3e882150efe 0x2ac01d819f02a6 0x85609b81bf07d2) (w 0x8543e08a190f71 0x48c09b81bf07d2 0x8c03b852d0f62 0x10403c80750042))) (q (q (w 0x1efa10ac01f06ce 0xd5428187d113ee 0xec0cf815102a6 0x14b609481370156) (w 0x4dc1aa867f0fa1 0x19ec39080ae8d03 0x14343df85310e5e 0x1a040ac867f0fa2)) (q (w 0xdfc3d8852d0f82 0x2c10a87b70252 0x1d403b803b0012 0x8dc02080ab00f2) (w 0x4dc01081bf07d2 0xee00f83670046 0x70c34487590d6d 0xacc23380af8162))))) (q (q (q (q (w 0x1b743908321099e 0x13e405842158006 0x1423882c10702 0x5843fe40058aae) (w 0x19ec35380090016 0x19cc376836d0efe 0x8c00286450f02 0x10cc1c540b1803e)) (q (w 0xb061cb841082c3 0x13720b0c4ff02c1 0x12f44b44367879a 0x119e0af8a1086ff) (w 0x13e64038a050ff9 0x57c44e452d88ce 0x1e04322415f902e 0x1bb401f8673000a))) (q (q (w 0xfa2002c36d0d32 0x1b3a09ec13d037e 0x68c4f641bf8cea 0x4ee09d823687d3) (w 0x4f4444800511a1 0x1a441d42378276 0xfc0584673915a 0x4f4020807500ee)) (q (w 0x7c010813b0046 0xfc3f287d2807f 0x8c010813d0076 0x10b41c5403f803e) (w 0x19fe14983208163 0x1a06468861b124d 0x1d92342c9930d4d 0x1a2637a85d50cf2)))) (q (q (q (w 0x1a6645d861d10a5 0x57a353c9f51111 0x24005803f0cb2 0x4ec020807500ee) (w 0x1b4a01fc01f0042 0xbfc467415f8cf2 0x226a367c88910aa 0x8dc340861b000a)) (q (w 0xbd211bc13b027a 0x196411b46d383b6 0x84011801f00ee 0x7405583e900ea) (w 0x14241c5403f807e 0x21542548866846f 0x1e0c3c043e990b2 0x1abe33b86ae8deb))) (q (q (w 0x1b7419082b3139d 0xf4310872f0cf6 0x1f5c42d88550a62 0x1ad23c0c00310b2) (w 0x1f960e186db0efa 0x19ec22c821511a5 0x185c10ac6eb11de 0x2234478803d06da)) (q (w 0x25a609d87e311ca 0x223c44d8617139d 0xc8c1b682b3045a 0x19dc36e86f30642) (w 0x14c439787370cf6 0x4ec001849d12d2 0x1024456400385aa 0x23a433d83970e1a)))))))) (q (q (q (q (q (q (q (w 0xdb430c84a10dd6 0x3c44688f112d2 0x4ec00480410076 0x7c0118021027a) (w 0x8b603b807500f2 0xa4c34380fb05dd 0x964190840906da 0x1b2c36e870d0de6)) (q (w 0x1cbc39b867b0cee 0x3c001822d0a62 0x36c243803b001a 0x24020846709f2) (w 0x4f409d803f0016 0x1e400f80230042 0xdb2001c07700ea 0x223401e8623042a))) (q (q (w 0x4ec3f188e510b2 0x8560348170807b 0xdb44188887014a 0x1c3437982590812) (w 0x1cdc33d86770d96 0x3c01e85310e5e 0x119c27c803b001a 0x4ec00580090082)) (q (w 0x7c0118021027a 0xf603b807500f2 0x1bcc204836d110d 0x1cdc33d86770e1a) (w 0x8b41cb85310e5e 0xc01e84a1127e 0x119c27c800f01b6 0xfc00580090082)))) (q (q (q (w 0x8c010813d0276 0x1dc03a8079003e 0xf64da88c08007 0xdb441882930da5) (w 0x1b7437982590642 0x1cdc33d86770d96 0x24ec01e85310e5e 0x285c460422d81b2)) (q (w 0x1e041b686290de6 0x13e4001822d0d4e 0x24005803f08ce 0x1e403a8077001a) (w 0x8c09e803b0082 0xe00f80210276 0x73a01dc65910d1 0x1be41c0422d918a))) (q (q (w 0x119e48481ce8567 0x13e6438861b1105 0x1a1e401861b1029 0x1aea36ec4c11381) (w 0x25e2338c1c30ce2 0xcba35dc3810572 0x8643c0c3330146 0x2396069816a911f)) (q (w 0x19643404909825e 0x25e62af85f892d3 0x280429a49b58ab2 0x14d6435887506da) (w 0x9824f6c45b0939 0x280c1b849f5843e 0xbd24fbc86b10ea 0x1a41cb82a503be))))) (q (q (q (q (w 0x4bc0b888ad13f7 0xdc44fd888693fb 0x14c439b86770de6 0x27ee097817113fa) (w 0xdc44feca0b0dd5 0x1dc0078009111a 0x8409d807900ea 0x168a1b8c03f003e)) (q (w 0x283c1b84a0b843e 0x5ac07d849f13f6 0x27dc06d8311025e 0xfc296800305ee) (w 0x8c010813d0276 0x1d403c8041003e 0x2c004800f00ee 0x27ee097817086e3))) (q (q (w 0x283e44d86171131 0x226a508c2a505dd 0x23c250ac84f0c3a 0x14c450bc8590c3a) (w 0xdb437986770e6e 0x128c29a8a11142a 0x27ea50cc0db020a 0x96420485310ce6)) (q (w 0x19dc365870d0e6e 0xdb437586f30cf6 0xbdc1b889f7142a 0x14b400180db1432) (w 0x8409e813b007e 0x2ac020801f0046 0x3403b807500f2 0x740058009001e)))) (q (q (q (w 0x22243108898801f 0x230431088ee86e3 0x1bcc33b87370a62 0x14d21b8c37106da) (w 0xbbc08282a70946 0x18a442c410581b2 0x19dc39b85311182 0x14d6353836d0de6)) (q (w 0x76c33d89e91379 0xa9c29882f50e5e 0xbdc4fb893b007a 0xdc429a80d9020a) (w 0xc01f852d001e 0x34004800b003a 0x2ac03c807500ee 0x4ec011813d0082))) (q (q (w 0x1682001c01f0042 0x19643e0400b8a92 0x1f4433b87370a62 0x1ee41b680050de6) (w 0x4f403c807500ee 0xc010813b0046 0x4c40b54003803e 0x3e0ed8264800b)) (q (w 0x1cbc00ec78b0e19 0x863c18722803f 0x1ab2011c5490bfd 0x106204803f8e22) (w 0x1d60eb85850ae1 0x15c203bc06b0829 0x76c133407983b6 0xcfc19e87f28157)))))) (q (q (q (q (q (w 0x1fbc19e8880820b 0x1f541a4884a8277 0xdc64b08166827b 0x14b648187e50619) (w 0x14d62ac855f0bed 0x12f4339c4530939 0x1a9e06a8a108cef 0x105c1db83ef0891)) (q (w 0x19d43af4449882a 0x20dc25488488d97 0x23cc27688d28fcb 0x1e2c3a549e98fc6) (w 0xd0c107832293ef 0xc5c0e3831493f7 0xc5e138836e862b 0xf6250cc9ef06dd))) (q (q (w 0x105420b8a1d87de 0x1d9e3c58766944f 0x36c514c19b02d5 0x1d2e4a4874a9457) (w 0x28b60e281cb0625 0x136c26f83f107ad 0x28c63e1836a945f 0x5aa519c9f70efd)) (q (w 0x15742e44a358246 0xb0c16483308b93 0xdac4ee8320946f 0x28ee3bd865e9473) (w 0x28f60e180070d66 0x96a51fc20b0422 0xefc0154a41841e 0x95c4c2836c877f)))) (q (q (q (w 0x198432f80069487 0x198637a875c8cbf 0x1b32522c23d0449 0x1b7e36f8a478f06) (w 0x292617e82ff0f9d 0x2122525c9dd0645 0x20c2526c883041e 0xe2a527c82d05fe)) (q (w 0x19e43724a51886a 0x15362ac854c8cf3 0x1682372c9770efd 0x294e32182070b4e) (w 0x1c3252ac33d110d 0x19d437849939326 0x1d7e1b786758ebe 0x141411b4a578ba6))) (q (q (w 0x141609984da846f 0x1b8452cc7610e9d 0x8fc122826294b7 0x297e0f8826294bb) (w 0xc8a530c20f0b29 0x1d3252dc59514b6 0x269412b4a638f06 0x1d36523874c934b)) (q (w 0x1c5e37c877b0e2d 0x1be4384c77b0e11 0x5821e4c3810792 0x9c43d3416189fa) (w 0x9441398a47908a 0x291e4978a4694cb 0x226a533c5a90c8d 0x12ec1c543018602))))) (q (q (q (q (w 0x29a6250849d0722 0x128424e83b10735 0x12fc1c8849e94d7 0x29be166831894db) (w 0x174a538c45909bd 0x25fc0ef4a738b52 0x29d61cb841692ff 0x1f6a53bc4ff0715)) (q (w 0x11ec1c54a798686 0xfdc4eb849d14f7 0xa460e5829094fb 0xe2a4f1c9e3093d) (w 0x5aa53fc4bb097e 0x71418c4a818a7a 0x2a1623b838a9507 0x15ba543c4fd14ed))) (q (q (w 0x10cc0584a8983ba 0x2a2e4d285d28163 0xbd2546c1f303bd 0x5ac0518a8f92fe) (w 0x1dfc3234a9181be 0x28ec37c467b8cf6 0x185237cc381000e 0xbd2329c65305a2)) (q (w 0xa9c19a4a3b854e 0x2a5633c83209527 0x14ba2a5c5590a95 0xe1c28f4a1b9436) (w 0x10ac299451d8a3a 0x2a5e39c87628a3f 0x17da54cc4590939 0x115426d8a9b8902)))) (q (q (q (w 0x2a7e0d18908953b 0x1272550c3d30821 0x136a551c4a10762 0x58a552c4df07e2) (w 0xa9c2ff4aa78192 0x2aae2b5854c9553 0x1aa2556c29b05dd 0x288c0b24aaf8f06)) (q (w 0x2ac619f81830642 0x2ace1dc83af0ae1 0x136255aca230645 0xd241b543d787ae) (w 0x19ee33d8720956f 0x7c2954ab9899a 0x164255dc421080e 0xed40164abd8b52))) (q (q (w 0x1c8e5578722957f 0x2abe08c84d1129e 0x2b0626384c50715 0x2b0e1e2811109a1) (w 0x1c92562c12d145d 0x13343a7c74f0ec2 0xcba3b0c3c50b2e 0x14ca563c2c705a2)) (q (w 0x2b2e0b28ac992e6 0x58a566c0550846 0x6744d54acf821e 0xb6016809295a3) (w 0x1342569c3970941 0xf042fd4ad589ce 0x297e52f826695af 0x133c56cca070a5d))))))) (q (q (q (q (q (q (w 0x19bc374870a95b7 0x20ba385c0070796 0x16f42cf4add854e 0x2b860d0816e95bf) (w 0x2a5c39b4ae380ca 0x2a5e13e85d08e6f 0x2a5a572c2a70bf1 0x49c0b64a978af6)) (q (w 0x2ba60c3883095cf 0x2bae299801f0809 0x2bb63c981991061 0x20c2577c4e90fa9) (w 0x2b240b14af18326 0x2bd630c884095e7 0x16142b74af79092 0x10742994af983b2))) (q (q (w 0x2bf6398852e95f7 0x20c257fc61d1059 0x2ba43fb4b01832e 0x1c0e38183809607) (w 0x191a582c0dd0f65 0x5cc0b54b078f86 0x25ce4b981629613 0x14bc39d895d156d)) (q (w 0x2c361a183209617 0x2c3e2e787370a55 0x1272588c9930b9d 0x17fc23e8b13813e) (w 0x2bdc2a48b158bee 0x28c54e4b17937a 0x2c661cd849a953b 0x2c6e3c980650fed)))) (q (q (q (w 0x174a58ec39d0821 0xaac1104b1f8842 0x77e0ef82ec9643 0x15242ff8b210b49) (w 0xe2c1f985c115ee 0x14c22e0c83f162e 0x11742e04b21940e 0x2c8e05082ee8b83)) (q (w 0xe02592c1d90add 0x18b432046fd8dfa 0x2ca622889bc964f 0x261e2b689870ae5) (w 0x190a595c5750b9d 0x17044de4b2d8c62 0x2cbe07184a08b83 0x1362192c1190649))) (q (q (w 0x1342598c3d109fe 0x3742644b338232 0xe0259ac49b0942 0xb1c30a47018e02) (w 0x2c6a59bc5f70bfe 0x1eca58dc1870332 0x128c25b849d01ae 0x1fdc09187d49673)) (q (w 0x5cc0c381930d8a 0x195c42546c5890e 0x101c00f85309677 0x61459fc055167b) (w 0x1c5c1c04b418846 0x283650685328e2f 0x1c82393c7390e4d 0x2adc3ea47219292))))) (q (q (q (q (w 0x121605f84849293 0x2c125a1c3d50b3d 0x293e4188a4f0616 0xaa40e2858b1511) (w 0x2c162ff82ab0442 0x2d16193823f0441 0x152441f865b1609 0x2c162e08af70016)) (q (w 0xe1c1ea8a9d0bfd 0x2d1e1cb849a953b 0x11f454e8b49937a 0x17042a4859f0bee) (w 0x5645774a9d95ee 0x2ce405180990a56 0x1c343c5872f137a 0x21244c3838d1262))) (q (q (w 0x20d44228421107e 0x1912386c5ff168a 0x195c59b478b8dca 0xf3c1fa88390e1a) (w 0x2a741c583d107e2 0xf0c41f8b051076 0x2bdc00585490b3e 0x1540b2470d8b82)) (q (w 0x1540208164953b 0x27562af89d48083 0x162a30ac55f0c29 0x15742e5458b8ab6) (w 0x171e2ae85c68b97 0x194a2c4c55b0b11 0x6d410b46538902 0x15fe2a9857e842f)))) (q (q (q (w 0xf2a1c7c373071d 0x154c2c043cb86ea 0x18362ab860c8b03 0x16da14bc1b7052d) (w 0x15542d945b78aaa 0x11361bb844c8b67 0x15120e9c1b303a5 0x6e42a145458372)) (q (w 0x151e0dc85468a87 0x273a33bc0d70ced 0x20ac29641b7836e 0xdd61ba870a8a5b) (w 0x1a385c1b5147d 0x19bc003466d8cda 0x198e33180068cdf 0x1a332c665000d))) (q (q (w 0x1acc0e140078cd2 0x1ace35a81c28cd3 0x70a35ac6b70385 0x1bec1c041c38d72) (w 0xe0637f83808d6f 0x18aa239c71d08e5 0x1dc431546b98ede 0x18ae3b9862a8df7)) (q (w 0x1a52350c7830d41 0x1ddc23946958eee 0x1a8e39c86a288e7 0x1a5a341c6f70d05) (w 0x1bdc35246978dee 0x1bde3bd873c8d4b 0x1af2345c77b0d15 0x1df439f46bd8ef6)))))) (q (q (q (q (q (w 0x198e3be86628dff 0x1ada359c77d0d65 0x1db43a046b78efa 0x19963b686648e3b) (w 0x1a37ec76d0df9 0x1d6435a40078eb2 0xe063ac83808d6b 0x1a72348c72d0d21)) (q (w 0x1cb4336469d8e5a 0x1c0639687008cdb 0x1b22361c6e90d85 0x1ba436c46c98dd2) (w 0x19be374866e8db3 0x150a2a2c3790a89 0xde42a3454386f2 0x15162a8854486f3))) (q (q (w 0xde22a1c5510a85 0x15642a743798aa2 0x153e2af86528a8f 0xe2a2afc1851599) (w 0x294198445788ae 0x72c16882210ca7 0x196405385f90c2a 0x1c3441f8457070e)) (q (w 0x2bdc2e085490016 0x1ba6010870e88af 0x190a396c1131619 0xdaa39cc3210dca) (w 0x8fc1b0473d867a 0xcc411f82228e7f 0x1d660528741866a 0x1db61b686750ba5)))) (q (q (q (w 0x1dbe14b866d0dad 0x2a6a3b8c1d105e5 0x11e42ff477388ee 0xfc0b247778bf2) (w 0x10423bec40b0ef7 0x1c8c269478387b2 0x191c5198abc939f 0x20e409e8541078a)) (q (w 0x138427e850f0ee6 0x2522519c84b0b52 0x14fc3c9817f0356 0x106421287f70f66) (w 0x20b420280e501ba 0x1d4430e895d015a 0x196c4228abd0ea6 0x20c442186591096))) (q (q (w 0x1ce24a4c849149e 0x20bc3fb8119067e 0x18744168aa901ca 0x1ddc2fb82930c02) (w 0x12741c689490a82 0x20e41e289bd0936 0x212c2d4884907ae 0x196c42288351466)) (q (w 0x20fc1c586591062 0x26f239cc4571086 0x2ca439c89498976 0x19c239cc83f0716) (w 0x25245a44a33868e 0xe2c57b87391652 0x28942684739907e 0xd0c27681130c8e))))) (q (q (q (q (w 0x28fe1c689869293 0x25ea54dc451168d 0x2b0a566c57b0af2 0x15044c34aef89da) (w 0x27dc2028591071a 0x24bc2e9875b003a 0x1642582c419087a 0x2c3659b89f70a82)) (q (w 0x2ae4323844b0efe 0x20fc2708511027a 0x2b0a594c63f070e 0x1f5409e84ed0cf6) (w 0x109452b467b8c7e 0x1ecc3c9892f0616 0x5cc41881a90356 0x2574497836c94af))) (q (q (w 0x191c3fb8789034a 0x1f5409e867b09da 0x2ca429f817314ae 0x211442485a9160a) (w 0x20fc1e2865b1062 0x115c421873915ee 0xb044de467b8c7e 0x2b4a52bc42d07e2)) (q (w 0x26f45278b058896 0x25744f08ab7099e 0x44432387890efe 0x18fc3ea813d09da) (w 0x1da594c8491062 0x2ca40d589bd072e 0xdb203bc1730fee 0x1f5409e84ed160e)))) (q (q (q (w 0x1dc0d2819f125e 0x16a452b853f02e6 0x10b432d8831108a 0x1ce457b867b106a) (w 0x1de31f84571086 0x19ee2a2866f0e89 0x2ada330c6610c85 0x13043d9830b0316)) (q (w 0x191c3c4895d137a 0x212441884ed0692 0xf14160883494af 0x18045724b298786) (w 0x18743218541105a 0x1bb44fb86f5157a 0x2ce62d4836b0dd6 0xf6c12182410801))) (q (q (w 0xcdc153832f0446 0x2ce642184cb1672 0xd04008805b0edd 0x1bd40b181650642) (w 0x1bac376894112ee 0x20bc08c833f06d6 0x5fc30e882d1672 0x16a42f088191066)) (q (w 0x2ca4424830b108a 0x2a023b7c4031086 0x55a59cc12301c2 0x5945a2c3370216) (w 0x1d4c4ae86b106d6 0x261c0258541157a 0xb041cb83f5082a 0x1fdc0bf876f106a))))))))) (q (q (q (q (q (q (q (q (w 0x1ecc1858b291672 0x295c3ea89bd0982 0x14f429b88311092 0x1ce457b883f0a76) (w 0x210c42285a900ee 0x112c2fd407788ae 0x1de32d80768edf 0x5923bdc77b080d)) (q (w 0x2bde4a08a578096 0x1de03b86591095 0x2ce615480df05dd 0x25225a4c2930ef1) (w 0x298c2c84b4b8b52 0xcfc096882e969b 0x2d3e55b836b0faa 0x5fc3ea81270fed))) (q (q (w 0x2d3e1858b4f0316 0x1ecc26080dd0939 0x18744ae882d169e 0xf0c2a085910ea6) (w 0x116455284d9166e 0x212c42285a9137a 0x212432c865b1062 0xe1c22b8843107e)) (q (w 0x1ce403b883909fe 0x115e22e84a080ef 0xdaa39cc38d0809 0x28942674b4f92ba) (w 0x2d4e30b884896a3 0x2d343874b55908e 0x16a41e28ab8969b 0x2d66310883696af)))) (q (q (q (w 0x19125adc723099d 0x2d461a1811316a2 0x133a5aec7110815 0x2d7e322872d0bd2) (w 0x58c5b0c94306d5 0xd24509864496c7 0x63c509c60309da 0x2d9e12185ca96cb)) (q (w 0x30c24f4b698b4a 0x2db604e849c96d7 0x2dbe24e809d09b5 0x2d42333c1a30ccd) (w 0x16a42e74b5189da 0x17943c5872c96e3 0x13722f2c4ed0bda 0x12722f6c3c30216))) (q (q (w 0x44c5af4b738896 0x1a241b74b5f89da 0x44427684ce8d13 0x56c04b815696eb) (w 0x2de630b884696ef 0x1c025bdc38d0941 0xdec2264b7d89d6 0x19bc383871b071e)) (q (w 0x133426880150066 0x8bc2db4b7f9262 0x73a2dbc5970b22 0x64c50d4b81907e) (w 0x1c5e38b844c9707 0x112c5c2c3c50999 0x2e2600a838e970f 0x2e2e21084071262))))) (q (q (q (q (w 0x65c24e80db0f65 0x14bc57487f71062 0x2e3e06d849c971b 0x2e4628a85170715) (w 0x112c2cf83c30999 0x2e2a5c9c70d0a92 0xf1430c86331622 0x12cc2d385c11086)) (q (w 0x257438a4b118952 0x183c2288484972b 0x543378706890b 0x24c42688b97806a) (w 0xf142ca8abb1716 0x170458788430af2 0x108440c88330b4e 0x2e2c2a28b4c9733))) (q (q (w 0x1adc38087050e86 0x2e2e1e28aea969b 0x101c20287051711 0x2e6e25985270d6e) (w 0x1eca5cec19706d5 0x24bc31d46c58d8a 0x1f543d981a71062 0x14c429984e9096e)) (q (w 0x112c24d4b9f82e6 0x24c42668ba1871a 0x2e96050849a9747 0x160c2b64ba7893e) (w 0x65c3624ba9872a 0x15241ca856c8d8b 0x2eb61c18b429757 0x2ea25d7c3c51085)))) (q (q (q (w 0x2ece2e08bb18a92 0x127a5dac30f05dd 0x11743864bb7872a 0x2e242024bb99762) (w 0x117424e4b89880e 0x187441680dd1777 0x128c3f284b70f66 0x2ef65a988471092)) (q (w 0x13444988b971711 0x210c1e285951576 0xe7c1ca857512ca 0x20cc2d38b99161e) (w 0x2c3e42084211032 0x132c2a48bad1725 0xf145bf8aba972f 0x27dc5878b971086))) (q (q (w 0x1cbc420801d13c2 0x14ac30c89bd0c36 0x100c40c88330842 0x2ef45a988471092) (w 0x19042e1884a961f 0x20fc23084650716 0x1b144184b7f8b4e 0x2e5e2a48b368d8b)) (q (w 0x164401980150cf5 0x27dc202840709a2 0x14ac397801d13c2 0x170c586467b878a) (w 0x11845bf838b0efe 0x20fc266844b0e2e 0x169c4238833107a 0x2c36362852e8b87)))))) (q (q (q (q (q (w 0x210c2e180210e62 0x170e42388411772 0x16443a889ff1619 0x106c2e18ba90a82) (w 0x20cc2d3867b083a 0xf1430d8bbd1032 0x18644208bb91086 0x2c3c42289bd1092)) (q (w 0x2e222e1cb53108e 0x1c64382844d06f6 0xcc00a80070cc6 0x101420384d1099a) (w 0x14ac397801d13c2 0x13244f387f686f7 0x14bc0b98b8d15d2 0x267c417467b8a4a))) (q (q (w 0x191419f8597066e 0x2cdc418884b0a82 0x1cc44fb86f50cae 0x1184232867b0e5e) (w 0x1334085844b0e2e 0x20cc41e883f09a2 0x211c5dc8843078a 0x20c4527836e88cb)) (q (w 0xe542ef82690942 0x1334232844b0b06 0x1cec397895d13c2 0x107420d86c50a5e) (w 0xf142e1837b0832 0x186c4208bb91086 0x211430c861d137a 0x20644198bbd161e)))) (q (q (q (w 0xdee5a988471092 0x210c232c5490b3d 0x21045cd83c3078a 0x138c2728833107a) (w 0x2edc58845c38952 0x1adc38285270946 0x1394419883d0966 0x134a33dc84109c6)) (q (w 0x112c1b58045168a 0xe2c24e8831125e 0x1ecc2428529107e 0x1384273884b096e) (w 0x128c27487d5108e 0x24b41e28bb7108a 0x2e7c2e785d5046a 0x257401087350eb6))) (q (q (w 0x1c543878711003a 0x139c422867b0b86 0x1d5442385270946 0x20cc41e84b30dfa) (w 0x121642084e309ca 0x2e6c3878a630b6d 0x17345dc8843078a 0x151441680dd090a)) (q (w 0x187431b86331082 0x1ecc3aa87430c32 0x12a425b86fd0e02 0x20cc41e87e50966) (w 0x13945a988471092 0x12161bd84e309ce 0xf144218bab0b81 0x15e435b87051712))))) (q (q (q (q (w 0x20f42d385cf0aea 0x14a642084871066 0xf0c1c18a3f1261 0x100c2a4859f1686) (w 0x14a45c48baf0b6f 0x132c424883f1082 0x1c144228421090e 0x14a6419883d0d6e)) (q (w 0x170e30784510bed 0x2cea33dc0dd093d 0x2caa38cc37b09ce 0x210c00e89650eb6) (w 0x21044238b4d1712 0x20f435b87050842 0x18442fc48199066 0x2e044f3c29d133f))) (q (q (w 0x15244b285bf0b0e 0xe5440c83c51086 0x169c4208847073e 0x27fc36285328b0f) (w 0x2d342bc85cf0ec6 0x161c2e08843078a 0x211c419883d0b4e 0x212c27184e516a6)) (q (w 0x1864242837b09ce 0x1874416861b137a 0x1c6442284211092 0x7436585288b0f) (w 0x1b14299872f0e6a 0x14a64228421073e 0xbdc52781d905e5 0xd641ab836b1702)))) (q (q (q (w 0x2cd22e0c831066e 0x195430787638be2 0x2bac1c689870b82 0x742db8843078a) (w 0x14cc39d872f12ba 0x10842c385290d8a 0x21044168719108a 0x121430c861d137a)) (q (w 0x138c274884b0faa 0xdec27084e509ce 0x20fc2658b53108e 0x5aa1bdc5251092) (w 0x13ea242c4db0142 0x1c3227dc6fd0e56 0x167a294c4591762 0x2322c3c5b907a2))) (q (q (w 0xbc41fa80fb01fa 0x1e4c4c583d70992 0x11f42a483b10ad6 0x17ec2ff84a10abe) (w 0x28c07187f700e2 0x136c0858b6d0262 0x20b4423845909b2 0x186430e86171082)) (q (w 0x14944248403107e 0xdec41c89bd09c2 0xf9c1ef85908b6f 0x1bf622c8b6e87bf) (w 0x26f42db84a316f2 0xdec41c884909c2 0x1c6633887488b6f 0x14ba395c3950935))))))) (q (q (q (q (q (q (w 0x1e4e32287498cd6 0xcfc09e8ac5105d 0x14bc39886f50c8a 0x18fc22c86c51062) (w 0x2804297413d8a52 0x2d3c39d452986d6 0x1b14418852f067e 0x18c42fd82a7105e)) (q (w 0x1864420813d0c02 0x211c22c861d105a 0x2c5c5cb413d8c2e 0x2c9c2e746c5907e) (w 0x1bd436288430b52 0x14ac39a87310d96 0x18fc09e88450842 0x186442085b70806))) (q (q (w 0x212430b884708b2 0x4f61bd8839137a 0xe544b283bd0935 0x1ce459a46c58e1a) (w 0x13641c183870786 0x2cba39cc40307ae 0x1b1439c8237072a 0x1084295872f003a)) (q (w 0x4f44258657108a 0x2104416884708b2 0x26f430c861d0c2e 0x20e42928849107e) (w 0x2a6209ec5b706f6 0x185c416884701ba 0x1f9425b87b30c3a 0xdec41c813d0946)))) (q (q (q (w 0x9c102413d9092 0x15cc1d9856e86f7 0xcd41a982228b6f 0x206619e8b828e73) (w 0x2d0a417c2d10c29 0x20ce2a4846507e2 0xbba41ec9f302c5 0x42c33f4a3f8146)) (q (w 0x9f418489d2949f 0x1d660538758958b 0x24f2574c395174d 0x212430c8841072a) (w 0x26f45aa8077097e 0x4f609e883b127b 0x58a587c2a705d9 0x19c43b54b1196b6))) (q (q (w 0x2c9e283838a962f 0xff45b34b2b8a16 0x174a597c59f0b4a 0x12124c9c4071326) (w 0x191a242c127033a 0xd0c298866b8cd6 0x16e42cf4b3b89ee 0x11ec1fb8936968b)) (q (w 0x2d362de838a926f 0x136a5a7c33f06d5 0x2d6e22d8b538256 0x2b7a5b3c33f06d9) (w 0xa9417a4adf87a2 0x41a5b7c0e316db 0x7042674b79804e 0xd5c1ac8b8096ff))))) (q (q (q (q (w 0x2e0614c82ee86af 0x19125c6c33f1435 0x8741974a319462 0x117c2ff4b99854e) (w 0x744f08ba29737 0x58a5d1c72f173f 0xfcc26c4bab818e 0x27fc2994bad87fa)) (q (w 0x2ee61fb838a975f 0x2dc25dec2a70661 0x29c2fc4b718842 0xa9c0ef4bbf8bee) (w 0xde437b866883bf 0x2d7e1a18b5e86f3 0x2f06032819d02d9 0x26025e1c3970ad9))) (q (q (w 0xf3c1c54bc588ea 0x2f261218220978f 0xf2a5e5c0e10fed 0x26021e5c2b30e12) (w 0xcc223cc48108f2 0x1cdc2e9470985a2 0x2f3e59584dc979b 0x2f2e06181671795)) (q (w 0x2d1c1cb80a1093d 0x2f1623d8bc497a3 0x2d125e9c3930821 0x2dc0544b45879e) (w 0x2f5622584a0816f 0x19c25ebc3850a35 0x5925ecc27904fa 0x33c0b34bdb8216)))) (q (q (q (w 0x2f7e15781b697bb 0x18325f0c3c30825 0x29ea3b4c7010ed2 0x38c57f4be387e2) (w 0x11645f3cad317cb 0x4ac2914be99072 0x260426f8383070a 0x148e22c83d30e1a)) (q (w 0x2c12362c45d0d89 0x2c1659484cd01c6 0x2c044a78add0bf5 0x2cd43d987f70c1e) (w 0xedc06180dd01ca 0xe5c41d8b4715a6 0x2784582845d15bb 0x2d5439d872f0d62))) (q (q (w 0x1874416813d106a 0x210c5f4883b161a 0x2d5432e88490d8a 0x2bd44de813d106a) (w 0x2c5c30648439092 0xafc2358768960b 0x1174071849c857f 0x191c15f86408ed3)) (q (w 0x25fe4bf8a3a857f 0x2c3622f813309bd 0x210441683970cf5 0x12dc3d986190c3a) (w 0x20d425187e51083 0x212441d8843027a 0x210e1e789588fcb 0x29424acc3cf0821)))))) (q (q (q (q (q (w 0x17c45e14a51885e 0x257c39d4b17968e 0x2ca61ec82c092bf 0x35c5f4c45d15a5) (w 0xe0c1c384c915ea 0x212409e883516aa 0x2ec45c9883897d7 0x2b4a291c5231766)) (q (w 0x148c59484591796 0x148e1cb84150096 0x20fc1c584510e19 0x27842918af48e1b) (w 0x14bc39d872f0d62 0x2fac1bf87b31602 0x1f945aa883b107e 0x128c424813d106a))) (q (q (w 0x17dc5f3854a8a47 0xe2c386845108fa 0x20fc291842f086a 0x4f441a87e516aa) (w 0x1e0a291c9bd1092 0x2f4457a470d8722 0x17ea3d9c13d106a 0xaac19a4b018c02)) (q (w 0x148c3d989ba9727 0x148e3f286571092 0x14ca3d9c3f11509 0x13845ad47e58952) (w 0x139c41c84f70faa 0x2d6441d85231096 0x84c2cb49bb908e 0x4ac22f84da950b)))) (q (q (q (w 0x13dc3ea84e116b3 0x148c42584e71072 0x24ba425c9bb1076 0x2845a34437886e) (w 0x29404e8ad29377 0x15b41de89869767 0x2f9e0f881dc9797 0xb025f5c3f90715)) (q (w 0xd5c32a83f907e6 0x261c59a85f51386 0x195c41f8383070e 0x10dc2e94357872e) (w 0x195422885a70716 0x1ac436585c115ba 0x14cc39d873512ba 0x20fc1ab8b290832))) (q (q (w 0x20e427487d509c2 0x2114424883b0a46 0x4f441a8b550d8a 0x261a1abc84b0cae) (w 0xee458b43f98ec6 0xfe41c18b29076e 0xe5c41f83570c1e 0x212c5aa86570d8a)) (q (w 0x212457f813d106a 0xd5c251884086af 0x212441d813d106a 0xd5e4248af5137a) (w 0x12821fcc41915e5 0x170c264839117ca 0xf341bf8bb30a96 0x136426d89811092))))) (q (q (q (q (w 0x138441f86fd08b2 0xd5c4258b550a46 0xd5e4de813d106a 0x1fda21bc7370ba9) (w 0x20c458d818715a2 0xd5c29184e90faa 0x2bb409e88351076 0x4f641d883906ae)) (q (w 0x138409e84851605 0x1f5441d83570a46 0x2bb441d835715e2 0x24ea09ec3571076) (w 0xcc21abc3930722 0x37c0b544858556 0x17060e083228a47 0xbb232ac3911251))) (q (q (w 0x24f409e46c58526 0x10ac5e6851e827b 0x10de21b85328e6f 0x162a3b1c0d902dd) (w 0x133a3eac3bd03fa 0x15244c347f78226 0x18540e585ca906b 0x185c43348398c92)) (q (w 0x1fe406987b49077 0x270241fc187032e 0x139c5c6484181c2 0x21264be89c0908b) (w 0x212e185895f0a65 0x2ba49ec4e10c89 0x8cc074846d0572 0xdb40a1814103d6)))) (q (q (q (w 0x1cec4ae86a506d6 0x2e3c1f440af867a 0x128c4f084cf0896 0xf9423686ba81d3) (w 0x50c0a081eb0466 0x1a7c1b5836d0467 0x214408980e90dd6 0x3a61d3885b1036)) (q (w 0x1f5c3fc883f1469 0xae60b98193030e 0x213a236c4c1093d 0x122c29946a584e2) (w 0x13dc585448b8812 0x18042fd88648d77 0xc3028472907f 0x16a41d683750796))) (q (q (w 0x10bc43187370baa 0x1ec03e838b07c2 0xdc160841913ae 0x278436584cd0786) (w 0x1cbc39a87330d06 0x139c56d852f0e76 0x117422d886510ae 0x2f4456984750896)) (q (w 0x216c40d885110ba 0x384025893f0806 0x1bc35289bf10aa 0x1f5a001c25100e6) (w 0x5cc0c8816b0246 0x2154070800306eb 0xc2c4334003937e 0x1cec4ae8ab7075b)))))))) (q (q (q (q (q (q (q (w 0x1f5c42784f70a5e 0xf2e0d0819d0f6a 0x1bd44328b010c89 0x14bc56d87310bca) (w 0x215c42684f70686 0x28c09780a50fae 0x5ac08581230262 0xae442743cb8796)) (q (w 0x38400187950796 0x70a001c9bf10aa 0x19b411c8309056e 0x6c1b6836f0ba6) (w 0x101c4ae86cb0072 0x1cd412b82590812 0x14cc4b5801d0e76 0x214442984210c76))) (q (q (w 0x6e139885b1036 0xadc018800d1479 0xdbc03d807d0612 0x2574341822f06da) (w 0x25ac39d825704b2 0x9cc31d87370a3e 0x6c03287950856 0x219c431884f0572)) (q (w 0x214400188690cae 0xe025885b1036 0x2f44006c61f10bd 0x1174432825100de) (w 0x215407084a3093a 0x219a00dc003137e 0x6843da8031896e 0x1274052816b0036)))) (q (q (q (w 0x215407080030946 0x2d9442b4003937e 0x1f5c22e845b10ca 0x6940cf849d0f2a) (w 0x213c070816b1502 0x6e433865910d2 0x284c01cc83f1461 0x13043da818b0616)) (q (w 0x215c24e834909da 0x4c405180a50fae 0x218c139801b0246 0x196c427886910ce) (w 0x38400188590cb2 0x2832001c9bf10aa 0x127425084a3071a 0x1f610f833480f7))) (q (q (w 0x11741e5c83b10c9 0x1e54211837500f6 0x38402589f100c6 0x26fc42a8003105a) (w 0x26fc00d885486eb 0x196c431884f04fe 0x18c3ca837510b2 0x27f200dc003105a)) (q (w 0x12840c78b67071a 0x4bc05287d7109a 0x9fc212801b0246 0x196c427886910c6) (w 0x3841ba88590cb2 0x20b44f880630f2a 0x12c4df88550006 0x139c5018b668007))))) (q (q (q (q (w 0xdd62a485a48037 0x13a4276803b10b1 0xc8c103826287c3 0xdaa302c82d08e7) (w 0x1ed40b9895d075a 0x1f5c426833d0342 0x2740b7884f033a 0x14ba341c7950006)) (q (w 0x4bc341873b0062 0x5cc098885707c2 0x6843da89cb10b2 0x2740b7819d0fae) (w 0x1812018c7950006 0x1cec13486a50cf2 0x181619e852f1032 0x181407480af0a61))) (q (q (w 0x215c42683e1067a 0x4c409787d70362 0xc42d881b0246 0x149401880730216) (w 0x3a642780031356 0x1ed45b2830b0071 0x26ac05180a50346 0x48c3eb83e10692)) (q (w 0x196443488670006 0xc432d886304fe 0x215c0748859109e 0x63c42740398262) (w 0xc401c81230fae 0xc442081708063 0x19d453940038006 0xe62bf863c8063)))) (q (q (q (w 0x14a2074c2350c8d 0x95a1f0c4b70616 0xd141b5457f930a 0x191231ec3050c0b) (w 0xaee1a2836b0576 0x1a0e135826d0cd1 0x1a9619f8a4b16cd 0xe2a399c1170cd9)) (q (w 0x206241dc5110a1e 0xc0c1b5483f89d2 0x9b40e148418672 0xf3c4ad495f84d6) (w 0x25f642e81ce92b7 0x2f9a4c3c3090ce1 0x13a456d425d84ba 0x11f423a85f6937b))) (q (q (w 0x664138801a93e3 0x27c62a489f08037 0x99a501c28304c5 0x29da0f0ca5f03c2) (w 0x29141334a1388f6 0x29426c4a4584ca 0x75c2b74a5f89ba 0x14bc50384cc94ef)) (q (w 0x16841f983d495a3 0x7c2034add8b4a 0x23c0fd8abe95db 0x15245b441fb811a) (w 0x18e43204abf88ca 0x2bc60eb82608c73 0x54c0aa824b008d 0x2bfe08989fa95eb)))))) (q (q (q (q (q (w 0x299a580c11102c9 0x1b961a189fb0dca 0x2692581c4350821 0x136a4d2ca73041e) (w 0xdb2585c38b08f6 0x11dc5dc4b179496 0x89258dc4df09ba 0x287420a4b55838a)) (q (w 0x278e4f18414943b 0x122d7c5af0c85 0x116c535400581c2 0x2da622c85fe96cb) (w 0x11642fb82c70bfd 0x2ee61158a3c971b 0x2c2a5e6c0fb0991 0xc45b34b0b954a))) (q (q (w 0x76c179403184fe 0xcfc198887097cb 0x7dc0ee4be7866e 0x1efa5f6c56d0ae6) (w 0x63c1b64bef832e 0x1b7c18f4bf1867a 0x16945e4859e97e7 0x2fd6070816a9793)) (q (w 0x15ca5fbc3bd0ae1 0xe541c54bf9872e 0x2ff61cb8bec97f7 0x23da330c6610ba1) (w 0x2ffe2ac855b1786 0xe5c53a89e315a5 0x26164c2825493c7 0x96a600c3c30b2d)))) (q (q (q (w 0xe545854c0397e6 0x290a585c4a1093a 0x128c24f4c05866e 0x3026053849c980f) (w 0x1c361c189d70e19 0x1b1239cc7390661 0x19e412a831f03a2 0x27c17646c582be)) (q (w 0x17ea605c2f313af 0xe4c5fb4c0d8142 0x303e1d8839c97ef 0xfce2d083f30b49) (w 0x304646586251219 0x304e02b80610f21 0x304c40080530f35 0x214c31388b29827))) (q (q (w 0x216431388e8982b 0x306621285d4982f 0x306e43186271219 0x2bb62108aed0a65) (w 0x22343fe81850f31 0x18943138854983b 0x231c314885e983f 0x4bc0b54c1f983e)) (q (w 0x308e36585d09843 0x1682612c4f70a5d 0x9cc3af4c278b76 0x24c4e38c1c8ebf) (w 0x189c4344c2982e6 0x10842034c2b9226 0x221c03087fc985b 0x1ba63748406985f))))) (q (q (q (q (w 0x73a618c80b039d 0x1ddc4ea4c339122 0xb8c1894c358bf2 0xe62171c1f30586) (w 0x15242b94c378b6e 0x30ee2a4856e9873 0x98261ec2c9065d 0xbd261fc1f903e6)) (q (w 0x16fc2d04c418146 0x30f61618c3c9887 0x3116211842b116d 0x311e27384e90fe5) (w 0x5ba624c12f10e9 0x76c0374c4b8346 0x238425b87be989b 0x21d427487d8989f))) (q (q (w 0x314e00e840698a3 0x315633887450a89 0x101a202c3c50809 0x48c5fa4c57878a) (w 0x316e22e8a6a98b3 0x1c925fac12f17e9 0x2d76266838d16ba 0xe2a62ec4230a65)) (q (w 0x1bc0b84c5f88a6 0x1f8427b88e298c3 0x27c1984c47988e 0x2b7610f8adc98c7) (w 0x14823b7c6010edd 0x27a2632c383070a 0x2942fd49e9988e 0x16a44074c47890a)))) (q (q (q (w 0x10f4221838a98cf 0x111e1c3844698d3 0x30fa635c4210a61 0x1742636c1c5044a) (w 0x30c2637c2730aee 0x402638c28b051a 0x44c5bf4c738052 0x204c31187f896ff)) (q (w 0x31de1e284d098eb 0x136a222c4450715 0xef42c54c79825a 0x6ec14b4c7b8402) (w 0x19b436086d703a6 0x95412b831f0026 0xda4375896b12ee 0xcc19141bb841e))) (q (q (w 0x31f64b5897704ae 0x83c1b481bb0dd6 0x31f61078c7c8377 0x201263fc20f0b25) (w 0xec44b24c8189ce 0x75c5e44c83877a 0xaac61885850ade 0x11942d28abf0486)) (q (w 0x162c54442438a92 0x321e0e2821b190b 0x1c4a644c3970d0d 0x117c5a14c8b8552) (w 0x17fc22e83990706 0x32242a4859b1916 0x323622f83d49917 0x19441ea80a309b5))))))) (q (q (q (q (q (q (w 0x32342fb85ff166e 0x1684644880b070a 0x19462a48c8b07e6 0x28c04f8b0b0731) (w 0xe2c3bb8c8908aa 0x202c64583f30ca2 0x322c1f983d50a92 0x90a328cc890a92)) (q (w 0x11442e185f70c26 0x90e2a483870eee 0x11741218b4d166d 0x194423285491016) (w 0x196c40342438d0e 0x90c1ca86868ca3 0x32261c383d48487 0x16e62dc85830715))) (q (q (w 0x2cdc05082ef0e25 0x184c16382cd0c22 0x322e2a4880b177e 0x1a1a646c2a917d9) (w 0x86c64685ff08ba 0x15cc0fb8c8b1862 0x322e12189650a92 0x16e461882a30eed)) (q (w 0x15cc0fb880b184e 0x322c2d0824312ca 0xe1441a4c8d8a92 0xa8c61885bf166e) (w 0x15cc0fb880b014e 0x322c2d0824312ca 0x1852647cc8d0a92 0x172a648cc310b7e)))) (q (q (q (w 0x1ddc64881cb0c22 0xfcc6468c8f0bf2 0x15cc0fb8c8b0b42 0x90e2a4824312ca) (w 0x184621c80670825 0xd761ae81cb06bd 0x1f021afc3b90b15 0x23c21dcc4a9095a)) (q (w 0xee61dc87cf0956 0x12b646084b70f79 0x148a645c4b70f61 0x233a620c0df1882) (w 0x246a256c3b9095a 0x29c1774c8d878a 0x32461dd802a991f 0x2034649c2431025))) (q (q (w 0x99264ac6190c2e 0x24e264bc1fd03ee 0x2eaa64cc38307b2 0x6644034bab82ea) (w 0x214a4e3c9c70f22 0x214a64dc8630842 0x10842994c9d80c2 0xcf40c98a04993f)) (q (w 0x284e25f8a12940b 0x16e24e3c9c71839 0x14d459b45b98aba 0x1c5e1bb8716966f) (w 0x311a60ec15d1851 0xd0c2f24c298556 0xf860cb83e08bcb 0xf62057c113015d))))) (q (q (q (q (w 0x21e40e74c4789ae 0x1ddc30a85f89943 0x32961a48a309947 0x14ba653c23912f5) (w 0x108c3d64ca993fe 0xf144a44cab917a 0x32be1f783d4995b 0x127a658c2c505dd)) (q (w 0x48c2914cb38736 0x32de15482f4996b 0x32641ce4cb981be 0x2e2e2108b8a9977) (w 0x162a65ec18d0fb5 0x148a65fc56f0b6e 0x5aa660c0df147e 0x8842d04cc381b2))) (q (q (w 0x1c6638c8580998b 0x331e3d084251159 0x172a664c0631395 0x73a665c5a107e6) (w 0x30dc2b94ccd920a 0x85406f8a3e986f 0xf142694a3f81be 0x333e1e2859689a7)) (q (w 0xbba668c21b04c1 0xa9c61a4cd381ba 0x1d3e3a7859699ab 0x2c3c65181d90a95) (w 0x144453f4cd7854e 0x336e2ac81ce99b3 0x22e266ec299039d 0x247266fc7a9084a)))) (q (q (q (w 0x2382670c9210c06 0x1b9a671c7f109da 0x11642fb46b58d6a 0x3396062866e8dcf) (w 0xcba673c12d09b9 0xec453d4ce9854e 0x168253dc49d0942 0xbba675cccb0492)) (q (w 0x76c1764ced81c6 0xbcc0ec8cdc99df 0x1dbc3224cf185de 0x90c407476f899e) (w 0x3945f24cf39026 0x30f461f8cda99eb 0x8044eb8cf099ef 0x2b9267cc1d90ade))) (q (q (w 0x27bc1b447098e12 0x33f6248816699f7 0x1f8267fc7590bf5 0x5944cc8d01821e) (w 0x296e1078a5a9a07 0x341645683c511a5 0x2aba680c1191a01 0x81c1304aaf878a)) (q (w 0x342602b88b89a0f 0x342e06780c70f79 0x3436426820f10c1 0x343e08981190fa5) (w 0x342c3da80c910a9 0x218462b88529a23 0x95c4b889989a27 0x345e47381ce9a2b)))))) (q (q (q (q (w 0x47e12b811f080d 0x136a68cc3c30b29 0x346e22c8aa514f6 0xece1d983bd1251) (w 0x34761d783b71251 0x120468fc09f0bf5 0x2a9468d83b30716 0x102a1d9c45909b6)) (q (w 0x24b42e84d2180c2 0xa86150899e925b 0x2aa24cfc21d1885 0x2c3422f83350b3a) (w 0x11f44ea4c438266 0x3496139836c9a47 0x349e17e817f06d5 0x17662d085d919d5))) (q (q (w 0xc7c1908035042d 0xaa460682ee9a53 0x303604f8c0c9a57 0xdc2696c06113c9) (w 0x1daa697c27100a6 0xad414b860d0db2 0xeec043802a856b 0x299449788968777)) (q (w 0x24be58389d28db3 0x31fa532c1f9051d 0xa9c2fd4b078b52 0x34ce0538b129a63) (w 0x1342541c1cb1505 0x186c45f4d358b82 0x34e633f82f49a6f 0x186419c83050375)))) (w 0x69dc6170c3a 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,12215115830),(2,120410952958111),(3,1805979736741068806),(5,1094504467595583658),(6,126456051949622),(7,1040432131049119886),(13,309514329630138468605683425297),(14,3383631),(15,2892111),(16,3416411),(17,1094503917571162290),(22,515043509127709532471063355532),(24,309519165923712737481087778833),(28,62481017768964913116192491671568973864),(29,123707272953910),(30,15034138720),(31,2744607),(32,24181431293125797785845777),(58,1085494517078286505),(59,1094498417932353582),(60,1044962120432017583),(61,532377691032703401500782886926),(62,1058448728716075162),(85,1040432130981970062),(86,3514703),(87,58654213782778251633642296189116481565),(88,1026944424327389391),(91,7859258829188887683222),(116,14020088496554242351149),(130,1134992872366907451),(143,24181431311148993462222862),(156,24181431293134594952708110),(157,8929061886975671803965),(158,1425454),(175,3547439),(176,8412728729038447321295),(219,34458075451054643992690728),(221,1271288134118283426971757827006145081196797986),(223,3481903),(224,2842939),(225,14905419600110310195234),(233,10847144912192706764806),(239,73450729886136926427529384),(240,1035927981598785678),(253,62871485144761566481203340),(266,932341340804694166),(267,10994736874783114616842),(278,963869287847886934),(281,212523165492200682788326650029407069528578917757329434),(283,1139536064883155144),(289,1094503917570736158),(302,100067437764751),(311,13577348635934796931113),(328,1080963428250878096),(331,1378164161762459699),(336,1139544311555645621),(345,14315123807345938333762),(346,4427745561524495106099),(348,819708462857895969),(349,114859759342597481028821024),(351,517249969341432039186687935647780430217282),(352,1040449725382910154),(369,12416606375),(384,35188197744665),(394,12416630936),(395,11806208971939372072977),(402,11584965138294637936671),(416,14020088512500382261301),(427,13893181639),(430,138551150198940),(431,131957033410728),(435,990912328437964954),(440,19647110820264355939139598),(442,1094503917571096746),(444,282282369181081190045405478946),(445,70124486732194071539032209),(446,1139513522008596634),(447,1026940026482163865),(448,14794739153262386675778),(455,12027736550504451858438),(470,819690870134980633),(473,8966167083895043580058),(476,123155503587415),(477,114910240563337),(479,119308287082633),(480,1139545412208287850),(484,2028463814962558657141726528421898),(485,16241836086),(491,8634067138824709456076),(495,1630361895557636173),(496,4464548965583463874585),(500,1008923976489705526),(501,1445673074652528654),(502,19647258394216945615552526),(505,129207784546474),(508,63169953139549035506647062),(514,12322906976431257542726),(539,34155991763778153507848224),(546,8892357580805304320145),(547,8265100726655300206736),(548,72543814295617704243101838),(550,1522279351986061395),(555,133605092802710),(562,1094504467595583690),(563,1135006073687965820),(566,1013428126947156118),(569,94907170881870340119027738),(572,1103511116020621519),(578,133603280773274),(581,871610736541905742518072639502),(598,123159664853081),(617,12765628834200420999194),(636,14362820666),(637,2515266406971510306941989988876316),(642,120960977617083),(654,1135030266232520860),(655,12987016787981636993041),(657,100616052662426),(660,29319845722916825407619104),(662,36269877760486248263516184),(666,16309330130),(673,194620672491619),(674,194621209362531),(675,16242262243),(677,15705358563),(678,16242229475),(679,16443482301),(687,3579064710499651502097),(703,1445681871819456526),(704,13282196222757367775272),(707,1085496717980950733),(708,128108541313192),(709,131957033337000),(727,14020088509751536091181),(729,13429734148749316948012),(730,2515288693821595292415957181939756),(731,127008761258150),(732,8892398125847945208020),(736,1562782060006162458),(737,1139544311555875029),(739,1135039063399415980),(740,1135037413930401964),(741,1135039063399170220),(748,1135036313881682090),(754,4612203982417885093917),(758,120960976511003),(761,712768),(770,11806479192865420779552),(774,13724918087124272185396),(776,1013423729169260689),(778,138554908508340),(789,15053083658781287170102),(796,114852565094403134571905113),(797,1020099166546597742856454406176),(798,11806479223652350337056),(808,132501755133982),(809,116011094728882),(810,8966104026902922125513),(815,1751936541212622854),(816,37783212016548400826122288),(817,1769950939722104838),(818,1787965338231586822),(819,1013428124329910414),(820,14315123789751604543522),(821,1589839395187032124),(822,1823994135250550790),(823,1842008533760032774),(824,15089887040847405711394),(825,118761685950614),(826,3023169),(827,14430150809),(828,3547451),(829,972895730301067417),(831,1414228693312036890),(832,16913186940),(833,117269494144196338226946082),(834,3023135),(835,14362591262),(836,34155991687204313848217632),(837,3186967),(840,3318039),(842,3449113),(843,3547417),(844,13825917006),(846,3318043),(848,3416349),(849,3514653),(850,37781330205425513064038426),(851,102816686727321),(855,3514655),(856,3547423),(857,14499591230488700059682),(858,11695686131284848214050),(859,14499591248083033849922),(860,14757935753601934344246),(861,37782510927659966457446429),(862,3186983),(865,3350823),(866,1072111691360620170398830813226),(868,3350827),(869,3481969),(871,117659958689849),(873,1040432131183337622),(874,3186995),(876,1080959577744613423),(878,123709622239385),(879,2580783),(882,309519165923766777377276010522),(883,1099011914909573335),(884,1562793056464879630),(890,3416445),(891,3187043),(892,247613398103517356855681695750),(893,14905509706191610757174),(894,1094495670428696791),(895,3219811),(896,14942313105852063088706),(897,15052993570294320398402),(900,73450582312183786861117594),(901,264949393987766175309473579014),(902,8634058129426230091926),(904,3481935),(905,12215107614),(907,34458075595187426402336840),(908,2434149150677748454006948261855266),(910,3252579),(912,2842945),(913,2842911),(915,3514715),(917,1040450275608510665),(918,11585118278274758623261),(921,122407096840658888262115334),(923,34156139337730741036646417),(924,9335106446426121814170),(926,11806208973589243494429),(927,1135011022027186332),(928,1053945129088696474),(932,1715924790516842528),(933,2974017),(934,2973999),(935,1562807901146923050),(940,128657021952174),(943,13614206068893428342816),(944,32342381650910976496230442),(945,824246703410585742),(947,3383667),(948,133605160050871),(950,34156139261156903793066016),(951,7708172377343631389729685710012442),(952,101167351906343),(953,133605831188693),(954,3449209),(955,133605831123122),(956,100617260548153),(957,24181431311140196295327758),(958,23879015370781403396653070),(960,12617998506),(961,8634058125577939419334),(965,1418702609883824188),(969,37783211944482009621430304),(985,1026942225236975816),(993,3121473),(1002,131957033476273),(1010,12987052816778589241376),(1019,12765561280206010277917),(1036,29319845722916825340444701),(1047,138554908508349),(1049,73450951463264434129682638),(1050,73451099037217024275710150),(1052,1103513866007642316),(1053,1026944424931295389),(1054,29319845686869884500394006),(1055,29319808829428677921341469),(1056,11806208973589042167833),(1057,1058459725644046478),(1058,309514329630174497402702397472),(1060,13893165238),(1061,299610809205174961963494801433),(1095,103366643802285),(1138,87971601793177),(1156,102815075917977),(1172,1094495120471548102),(1173,8264925050529462878257),(1174,7464827991973284322505618016829484),(1175,309517654212968340240143417392),(1176,12322934001327489499206),(1177,100954161383896490955063366),(1178,16108011632),(1179,125359158403281),(1180,113813011112078),(1181,1884374),(1182,1711489362825216060),(1183,1884342),(1184,3383583),(1185,2629919),(1186,1445673074652561430),(1187,1035951069798907993),(1188,4612172457219889520669),(1189,1292568831210160160),(1190,1080987066072694873),(1191,10551947470165694996502),(1192,708167595791306944670606041110),(1193,126454038732824),(1194,15436873824),(1195,103366643826839),(1196,1058460275534569670),(1197,1058459725644292241),(1198,3547457),(1199,122105197422654854925770786),(1200,1292568830941724704),(1201,8264979067335235330075),(1202,1094503917638443206),(1203,120960977617055),(1204,15101247612),(1205,3383599),(1206,1026937277300465809),(1207,133605831098519),(1208,2482463),(1209,1589788262728417302),(1210,1589788262728384526),(1211,3383611),(1212,133606032556210),(1213,2028448957264014187371642338213922),(1214,819754099772031030),(1215,73450729886136376336171158),(1216,1058466873409683663),(1217,126458870571104),(1218,1445681871819456550),(1219,1012671525831125987457279295522),(1220,8855139778499468304443),(1221,1026940026280878283),(1222,8412692695292820635790),(1223,133603012305049),(1224,128658296479850),(1225,34156139261164601313984526),(1226,8966158066798841749654),(1227,15704342615),(1228,10551947470165694996494),(1229,1035945575932575886),(1230,1058448728514674830),(1231,1139539913509134509),(1232,133606435217495),(1233,1094477526137757846),(1234,309519165923712734181814820878),(1235,11806425149669892284448),(1236,8855419025868775497821),(1237,10738720910),(1238,792347517355601883927392223264),(1239,133603280773279),(1240,15436562490),(1241,16107044951),(1242,16309330098),(1243,15436030016),(1244,86441775180659589822799886),(1245,1040450275608486039),(1246,29319808829438021958082586),(1247,1491031),(1248,1753270),(1249,1040440377856114857),(1250,11142315338119512449038),(1251,123155906691105),(1252,1013423728900579470),(1253,1013397337400287374),(1254,1058470721632542810),(1255,1292583126337929242),(1256,968374535870169230),(1257,11806479192865622130736),(1258,138554908508345),(1259,101167352037527),(1260,1364608281359892494),(1261,10551974489564368805902),(1262,2629947),(1263,309514328670813196232205615135),(1264,3383643),(1265,8523422700980246069390),(1266,14508844000472858901004302),(1267,1139544311555612853),(1268,1135030266030686301),(1269,1044962122311065775),(1270,120411020517526),(1271,1445681871819423758),(1272,1094503917571219669),(1273,1292586425543950368),(1274,1058448728581857446),(1275,3383659),(1276,138552827887740),(1277,94905289007684416478355482),(1278,1445699466153213966),(1279,3514721),(1280,2892097),(1281,1085463729074946190),(1282,29319845686888028321480733),(1283,2892123),(1284,19647258394225192422604814),(1285,1062978718233223343),(1286,29319698112943135964528654),(1287,1982528),(1288,102816686727318),(1289,8412728729038447386839),(1290,1491008),(1291,15033876576),(1292,19647110820272602746191886),(1293,29319845722916825407553568),(1294,8634058125027915120782),(1295,86322065391674),(1296,3416379),(1297,2580767),(1298,3121499),(1299,1053962173465280654),(1300,716158662750707862),(1301,968361341596418201),(1302,12416630957),(1303,1053962723422486682),(1304,37783211921949166198521888),(1305,1012672734756945604285477224482),(1306,87971601817750),(1307,102816753819802),(1308,19647258443769736931311642),(1309,1094477526070509718),(1310,247607957051759260403119505414),(1311,932346290217803935),(1312,11142315338119445266446),(1313,19647258394225192691040270),(1314,1053944579131490446),(1315,1080959577744744497),(1316,83567246254135),(1317,1445688469694529562),(1318,837765196256469035),(1319,1414228699687387195),(1320,1085492868750647503),(1321,114856623850986658133934123),(1322,927784408285929501),(1323,1288108110657085466),(1324,3481963),(1325,32644945066126123295170586),(1326,103915594293390),(1327,14765744330),(1328,13355929156954310008879),(1329,3416427),(1330,1080965627274182828),(1331,14020088508102268911676),(1332,68917073721256414755258518),(1333,1035946125889749142),(1334,1013428127551529110),(1335,134702590918808),(1336,1094495120404332698),(1337,13577366650333239574576),(1338,1040449725315760270),(1339,1044962122311000233),(1340,702630265642000443),(1341,8412710711340798935190),(1342,8412710711340798976150),(1343,1026944424662982860),(1344,1013429223841546390),(1345,12416557208),(1346,13355924648406880313355),(1347,1026944424931451080),(1348,8560329705972183711912),(1349,34156139261147557071765518),(1350,126456253759655),(1351,1035928531555958934),(1352,1035928531287408799),(1353,1094477526070542490),(1354,1950091627960090650),(1355,13577348635934797078569),(1356,1094495120471548054),(1357,8966158070098450620623),(1358,10551893412126692425745),(1359,123707608785049),(1360,1058466322915647686),(1361,118211594494102),(1362,120410617782426),(1363,10551929440923711389721),(1364,1094498968359362743),(1365,133056142303399),(1366,101167352160406),(1367,264946977058585753522872246294),(1368,309504657042854804172140847118),(1369,127007620407462),(1370,1292566082363932698),(1371,11806479192865420607517),(1372,37782916774058281973399612),(1373,34155733486843123370377230),(1374,13356005721448725102666),(1375,76171292834334579537576138),(1376,1026944424662892697),(1377,104576031414278396255133725),(1378,96718677800186443045756969),(1379,134702725243050),(1380,1292586425275514912),(1381,29319698112917294823981070),(1382,20106865608529699711243525526577840162),(1383,10551803340134145040406),(1384,29319845736440270149992480),(1385,1040449725517127830),(1386,12765709902292852490266),(1387,9335146991469098057834),(1388,1562802403186245664),(1389,29319845736440270149648410),(1390,8670987648019868377263),(1391,1139539913509396685),(1392,716156463458951310),(1393,932332544308986001),(1394,1099011914909311159),(1395,986376289995956366),(1396,127008090284233),(1397,29319698112943136233275424),(1398,34155733468823776722681870),(1399,104576695564619044209549341),(1400,1040428282691272873),(1401,29319698112917294823981078),(1402,66498447071048940483936400),(1403,1860065263333138458),(1404,1085494518957400233),(1405,12986944725439193096224),(1406,1873550777474809888),(1407,94905289007702009469853725),(1408,10551947455322220896270),(1409,1085481323207401670),(1410,2434178864865468816020628893401122),(1411,109412398870107956040917039),(1412,87421510402081),(1413,69823878784448976383066262),(1414,133605361270971),(1415,1094477526137757862),(1416,27808651527870649867649046),(1417,118761685926067),(1418,1094498968695120082),(1419,19647258443765338347929626),(1420,8486475169637500305608),(1421,8412701700842472407194),(1422,8486466158589753508040),(1423,13577312604388260962352),(1424,1562802403186180128),(1425,116010826260658),(1426,1044962122311065769),(1427,8412710713539419504797),(1428,70730683825120790760251596),(1429,1026942225773822109),(1430,14020088512500382269497),(1431,9298240006267967611082),(1432,1058469622188753101),(1433,12765561280205473407007),(1434,67707778953249512037597367),(1435,1135040711928479954),(1436,133603012305055),(1437,37782916796570231252451357),(1438,29319845686895725909377038),(1439,240188175867049786649616834577),(1440,3579082724901046706193),(1441,8707921672962785788108),(1442,1085496717980852429),(1443,1040450275608510671),(1444,100615380738099),(1445,37783101309053012942479389),(1446,9335119983616638746824),(1447,11806479192865622130720),(1448,4612208486017445355549),(1449,120960977617053),(1450,128655344099497),(1451,309519165923766794971811274812),(1452,133605428519069),(1453,120960977658013),(1454,60147454136610015368790030),(1455,940939013525403965817992208413),(1456,1292568831210225696),(1457,19647258430245742634549270),(1458,1035948325248549014),(1459,11806479192865622065184),(1460,1094498968963571890),(1461,118761685827607),(1462,102816619479190),(1463,118210050842790),(1464,111225787599529900205940815),(1465,118761685434451),(1466,12765709898993713274909),(1467,990895282853224588),(1468,65288783422205408773849233),(1469,118211594076231),(1470,1002769214442788679370135896130),(1471,11621863147636018077725),(1472,842274297670443158),(1473,29319845722916825407553565),(1474,12765628834750780817487),(1475,12766097217358431739983),(1476,827042477460455760500823244872),(1477,279806791223248859707182989344),(1478,1094498968963571893),(1479,972895731106177177),(1480,1139536064882999453),(1481,133603213525146),(1482,2744641),(1483,76171292811814382176207058),(1484,8966176069101918019757),(1485,133605831172274),(1486,11806353092076122865689),(1487,8377170021389043374715695199281226),(1488,118761684885575),(1489,7160225445169943149278860122120266),(1490,118761685827735),(1491,14497276102),(1492,1085494518957662409),(1493,10551785325185745502233),(1494,130306826453197),(1495,1932097572362125344),(1496,8966203116541158547657),(1497,127008023109787),(1498,824258249557745814),(1499,1040450275608436886),(1500,2028404386888390116774549011906566),(1501,133605160050838),(1502,1094478076094898330),(1503,16376553698),(1504,932332544577454225),(1505,1044962122311327951),(1506,1058466323519676623),(1507,8670996651920655474888),(1508,1058470170803519662),(1509,8855477612254001307846),(1510,8265118742702674354337),(1511,8412701696994047139994),(1512,127008090284239),(1513,1040445877025063113),(1514,118210788769875),(1515,8265136760399987286172),(1516,123616834470152191827386402),(1517,1288114707726852110),(1518,10551929453568162258958),(1519,34458075464566542386429992),(1520,114363101986891),(1521,1026942225639629000),(1522,1040432681274695830),(1523,64684099083895969310842941),(1524,1094501717474140310),(1525,1067478470241165512),(1526,1040455772025569454),(1527,8043465016613079097377),(1528,11806208973588706598929),(1529,1364623676401926186),(1530,118210050654367),(1531,1040450824827379878),(1532,1040455773166624934),(1533,8523422700980582056135),(1534,8523413693780991590574),(1535,125908511481958),(1536,1630414672719790122),(1537,18136064235225958058344462),(1538,57124143269719434202447886),(1539,118210788769881),(1540,118761685672086),(1541,12349530278),(1542,16376553623),(1543,126458401571015),(1544,131956832125040),(1545,927828394320977935),(1546,126457663111246),(1547,126458871070816),(1548,13577312602188029493265),(1549,131956831862896),(1550,67707520536664406315245599),(1551,15436791990),(1552,102815075917974),(1553,1914091971288039472),(1554,12987070831177165439005),(1555,1085496717980573866),(1556,134156727582907),(1557,138553901629564),(1558,12322934001327489499150),(1559,927828388952268815),(1560,810742502202261534),(1561,98967590600768),(1562,1135040711928258738),(1563,1040455773099507878),(1564,1094503917571063974),(1565,1094503917638443174),(1566,102816753819818),(1567,101716571013289),(1568,100616455323807),(1569,8966176086144348250290),(1570,1080977166776803345),(1571,1053963822531436699),(1572,1008893738108059706),(1573,1013397337601654926),(1574,8523323604193573470351),(1575,981868288160776281),(1576,8264979100320718872634),(1577,1860030631871332366),(1578,282281160255261575416230772770),(1579,12322906976431257542670),(1580,118208238706845),(1581,1094501167718318230),(1582,12986944725439192760337),(1583,1026938926702100680),(1584,7600842272125008134288),(1585,103366643630231),(1586,1135028616763613340),(1587,8633787863964255625246),(1588,1026944424327389329),(1589,12987016787981905813536),(1590,1053944579802652841),(1591,111225640025577860217970735),(1592,8892141388778314014750),(1593,65289410570967669760229521),(1594,133053122068510),(1595,12765628834750780792858),(1596,990912328639144093),(1597,131957033476281),(1598,124825538748690652589318155),(1599,13355929156955920621615),(1600,8043492053604476100638),(1601,1094503917571219657),(1602,72544072590563283458965672),(1603,594282251772298576948570202283),(1604,119861063303371),(1605,5829855740962542395422),(1606,9298212923638247186507),(1607,116010826260630),(1608,114910240571529),(1609,1058472916629209118),(1610,129203220455454),(1611,128104850071694),(1612,1053962173465305230),(1613,8855364996965891448886),(1614,7600878243190485016591),(1615,12987016787981637378080),(1616,837768498281513018),(1617,1135040711928217778),(1618,37783211921949165929889821),(1619,18112759891526742782501747786997104674),(1620,1932097572630626336),(1621,9298086833846011830353),(1622,37782916841612276182507549),(1623,119860794867915),(1624,851281496925184150),(1625,8486475169637231820950),(1626,100616052662429),(1627,133602945056918),(1628,133602945056927),(1629,70730646931632093518160014),(1630,702614872478982169),(1631,1080990919329906854),(1632,101167351988383),(1633,824246703410593945),(1634,8707921672960638042284),(1635,8265069165717538734161),(1636,1013406134097330321),(1637,9298240006267967209642),(1638,98967590600824),(1639,13355924648408021327914),(1640,1058442681200779430),(1641,968375087236792473),(1642,9298253512116429856951),(1643,623995230677291748065262600361),(1644,8412728729038313152669),(1645,124806650757288),(1646,8412557571359201657000),(1647,8929151952371149840465),(1648,9298249016208954138736),(1649,981870489063325789),(1650,123615100178952994213257226),(1651,990912328102273181),(1652,1094478076094898346),(1653,9298240006267967250602),(1654,118209849516210),(1655,1040432681274720431),(1656,69823878640316744065187990),(1657,1040418382992457758),(1658,8523364137141049614495),(1659,8375664084311025746090),(1660,69823878815958778800079017),(1661,19647258430254539801411598),(1662,10551929462364255281166),(1663,9003105611335123484846),(1664,981870484633411611),(1665,86446239585456102966550542),(1666,8265123242997524987979),(1667,96768768655403),(1668,8929151935873978343439),(1669,963853886832238615),(1670,8633913996085943459883),(1671,711654509138894875),(1672,963870386016215063),(1673,827014676003959742973000204302),(1674,225322920576877649162462814222),(1675,1008905284121591904),(1676,1630414672786972714),(1677,8966144560948835467414),(1678,1094495120404390089),(1679,134156727763095),(1680,12322780866295170981919),(1681,138554908549305),(1682,11806425149670160719904),(1683,11806208974138932191257),(1684,777516413555760094553181634604),(1685,134156727550135),(1686,23878056036510077672480790),(1687,19647110815760756311769105),(1688,1099011913835569335),(1689,14497276083),(1690,27808651491857247890653210),(1691,119861129715802),(1692,94907429095759373452927002),(1693,2454436501159933558788927737159714)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568065,get4 s2568065 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568065 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x9540e281d1197d 0x2c69ec2070442 0x212a69fc2510a92 0x1ef446088cf095a) (w 0x46402981649097 0x232c63788889a83 0x49c2914c6f8cb6 0x35162b0893a9a87)) (q (w 0xde6301860b06f1 0x8d63228647046a 0x2e726a3c4ef0e01 0xd145194d498616) (w 0x1e7403189aa9467 0x5cc0c381991006 0x17442138ca69a97 0x318c0b54ca78baa))) (q (q (w 0x9343c04c63824a 0x353610f85a11996 0x13dc45f8d430fbd 0x2f643b54d4389ce) (w 0x200c63187de8ed7 0xcdc0b981870326 0x2aa2631c36906de 0x35464d18d4f8142)) (q (w 0x354e4e98c6310e1 0x355627984ef0e05 0xc7c11382071995 0x275c5f24d299a52) (w 0x1b3c6abc1db13af 0x351446389d305ee 0x196c69e85a08d9f 0x15e41f187009a7b)))) (q (q (q (w 0x191c2e885d30c12 0x1b2c69e85a70c86 0x1bb4378896b0dea 0x30d41764d598dd6) (w 0x34a40ed82931ab7 0x23244638541106e 0x35142a187450d92 0x1b241288d588d93)) (q (w 0x230c44f86eb12ee 0x232431f88c70a82 0x232c6a285430e86 0x34a643888cf0cb6) (w 0x357632186c50f11 0x19c441b85b10412 0x1b3c17b83050c62 0xcfc69489d3158a))) (q (q (w 0x1d1440f88c310e2 0x196c4658d450a86 0x233c30b88cd1382 0x34a666a8d508d9f) (w 0x270430b88cd0d9e 0x1b3e31f8541119e 0x351a57dc4b315f5 0x103c61b4d4789e6)) (q (w 0x176c2b9859f04ca 0x27044f581db0bae 0x231c2a088370cba 0x175e464863f1a8a) (w 0x17ac2f18a53063d 0x1bd437589770a82 0x78c11645db8dda 0x81c1048c2706f2))))) (q (q (q (q (w 0x17e4149829d063e 0x150440f88c30c02 0x89c11043799192 0x169c1f385a10b66) (w 0x17341bc86430c8a 0x2334467865d1382 0x1bd42eb82510bb6 0x150437586ed12ee)) (q (w 0x1c743aa88c90c7e 0xde64388d450a86 0x9522f1ccb510a9 0x19c410485eb97e6) (w 0xb5c17c82fb05b2 0x20dc40187df0bc6 0x5cc6a581870326 0xcfc1bc8d5316ce))) (q (q (w 0x1d1440f88c310e2 0x1b3c4608d450a86 0x1ef4484880285f7 0xde60b98197030e) (w 0x270430b8d291199 0x150417d86cf919e 0x196c36442fb8c7e 0x25dc31f85d71382)) (q (w 0x23242ed88cd0dd6 0xd0427985b28baf 0x196c46088cf046a 0x9b413586831196) (w 0x230c19f85d704e6 0x1c743aa86f7103e 0x1bd417d8d450a86 0xaa46ad42358dda)))) (q (q (q (w 0x3514463854103b6 0x200c2f187de8b67 0x23042ebc1870326 0x232c31e865b02e6) (w 0x16cc41b82730d06 0x270430e8617119a 0x1b3c4388235119e 0x230c2a186f705f6)) (q (w 0x18fc6a28541103e 0x180c3058c54846b 0x32fc5aa826085f7 0x32fc0e28cf88a87) (w 0x4c0e945db83b6 0xcc2009c25504ae 0x150a2f1c129053e 0x27ac0ed8cbf03fa))) (q (q (w 0xeac29945439382 0x150a2e7c4290b9e 0x16346a288c70a82 0x18c46ae4603846a) (w 0x187430b81bb05ee 0x9cc10788cf1382 0x21c419f8603106e 0x16a46a2881f113e)) (q (w 0x2702301c2351196 0x231c2a088c50bb6 0x2aa22edc6031a8a 0x185c46686c98eb2) (w 0x180c2ed88cf1382 0x176e11a858d0a82 0x1b1433887890b5d 0x6ec17b86310612)))))) (q (q (q (q (q (w 0xcfc30b861d1a76 0x5cc6a145af841e 0x1bac3bf836b0c8a 0xc7c4ef89771006) (w 0xc143058ca30526 0x83c2d78683055a 0x207c461889f067e 0x196c46082350a82)) (q (w 0x35142a286f70e8a 0x185c46685b3106e 0x18fc2ed89c1119e 0x176e36488708b5f) (w 0x185c46685b30b5e 0x8d42c688cf1382 0x275a11ac5410c7e 0x27ac0ed8cbf0402))) (q (q (w 0x351446385410b5f 0x78c65f45b38cae 0x19245df460383a2 0x15044b586c59a7e) (w 0x20dc13988cd118e 0x195c46589c10b66 0x8d446888cf0c2e 0x5cc2eb46c99a8a)) (q (w 0xcec19c89868baf 0x1c76139836d134e 0x83c12a86030025 0x1bac4b586c91192) (w 0x207c46188710e3a 0x20dc13988c70a82 0x195c46589c10b66 0x185c2a287450d86)))) (q (q (q (w 0x233c30e85d71a8a 0x8d446886591182 0xa9c32686528b67 0x23342d98ae51552) (w 0x234446789c10c2e 0x14aa11ac541046a 0x80460545b38c72 0x2222301c56f197e)) (q (w 0x10841e44235846a 0xf2627384f309de 0x173431cc5af1275 0x29cc2e783c88ca7) (w 0x1bd436589ff14ce 0xdb437686f10de6 0x182456643c98b52 0x190c1a085d1041a))) (q (q (w 0x1bd4365859307be 0x1bac37686f113ee 0x16a419f89d3125e 0x173e32989c087bf) (w 0x15d42b1856f118d 0x11ac297456383a2 0xd046ac81c288d7 0x9bc37686f50636)) (q (w 0x21c21a0c6f10d96 0x89c12683410f02 0x95410385a11996 0x31bc463860303a2) (w 0x230c44f86f10d96 0x18fc41b85cd103e 0x18c43304227919e 0x89c1b483418c6a))))) (q (q (q (q (w 0x233c41b8d3d0b4e 0x1b3c438833f1276 0xa5c18f42278c7e 0x168433482070daa) (w 0x18d42e885a70b62 0x1d6c1b48ac5060a 0x1b344b58a210dd6 0x1b3c438833f044e)) (q (w 0xb54467865d0c2e 0x22242e6881f1186 0x23244e0863f0b9e 0x16c61038ce8844f) (w 0x2b941538ac71945 0x2c1c2c98871040e 0x180e2d4863f046a 0x95419b85b110e1))) (q (q (w 0x18d42b1864307be 0x1d6c3bf85d10c5a 0x180c3a989f702be 0x227c4678617119a) (w 0x222411a881f1186 0x89c2d485cf106e 0x48c47242279382 0x24ec2e686c48ac7)) (q (w 0x25ac4678617119a 0x2e6467c822c8b63 0x23141508ae50c9a 0x18d43ab892c8c07) (w 0xdbc38e84270676 0x1bac3ad863b06da 0x233430188710b62 0x187449d86170bae)))) (q (q (q (w 0x207c46188c91382 0x23042e788371112 0x89c46888cf0cb2 0x19a435e8012884f) (w 0x74465f81e30b63 0x31fc69d82550b5a 0x27dc4b585cd041e 0x185c46685db0c32)) (q (w 0x230c44f82d51276 0x233c41b8235103e 0x173c44489c10b1a 0x2d6445f4427884e) (w 0x138c27085db8fbe 0x180e653852f09e2 0x185c31a8637119a 0xdb418283090852))) (q (q (w 0x227c2eb89a70c76 0x1964460881f1186 0x1d6c39786eb119e 0x234446784270c3a) (w 0x22242e78837044e 0x109e06a82f4844f 0xd245f3812d0fbd 0x233430b88ce8b9f)) (q (w 0x18242a4893a8c13 0x198611388c90ca7 0x1b1663182f70d4d 0x15ac12c804b0829) (w 0x117c28246c983a2 0x190c31888ce8d9f 0x1d744ae86f513a6 0x16a419f8a730eca))))))) (q (q (q (q (q (q (w 0x175431985328e3b 0x1bc437986cb13fe 0x18d431b84368e8b 0x18742eb874506de) (w 0x234432c88c1119e 0xd041ef471d8e3a 0x233c1a0c33f0b52 0x8d440f88c3113e)) (q (w 0x1d560338a4487bf 0x1084454875783b6 0x2f8242ac42b0f3a 0x83c4e285970096) (w 0x10844548855106e 0x234432c88c11382 0x21c438e841907be 0xda21efc58d046a))) (q (q (w 0x1d744ae86f5165a 0x1f0c1b4471d8eca 0x174431686350c86 0x270467483370e3a) (w 0x16a42c98207119e 0x164e2c68547046a 0x233c42587450d89 0xde64e088c106f2)) (q (w 0x99c20982071801 0x1ce2362c1db00ce 0x20dc3648a3b013a 0x10ac454879d0d8a) (w 0xa9c1bc84190842 0x234432c88c11382 0x151c2a583df0b26 0x25ac4fb86610b1a)))) (q (q (q (w 0xde61138889046a 0xd1c45f8b7d0385 0x190c2e783e3068a 0x15ec2bc82a70c82) (w 0xd042e888710c5a 0x230c44f85a914e6 0x180a11ac235103e 0xadc18486350c6e)) (q (w 0x18ec1b6836f0852 0x234432c88c10bae 0x233c4e0861d046a 0x1dfc330858d0a8e) (w 0xde4375872f0eb6 0x207c461889f044e 0x18c0b642279112 0x8d61f385b482db))) (q (q (w 0x138427384f70bb5 0x24ec32985ae8683 0x20dc2e688c91382 0xde6444822704e6) (w 0x9cc41b85cd0a85 0xde42c68889044e 0x2a0a1efc93b0636 0x302c11282a9084e)) (q (w 0x152c4e081db04c2 0x9a418d83df0a8e 0x22241138273106e 0x27021efc3790b1a) (w 0x4a43ef43e38c72 0x109e19b83490662 0x19341cc838513a9 0xb3418c83311386))))) (q (q (q (q (w 0x303406a809d00ce 0x76c6ab8b6d04ca 0x151c2a582ab1382 0x16341ef887107c6) (w 0x9fc41b879d06f2 0x2224113826904e6 0x139c29842278b9a 0x2344155842686f3)) (q (w 0x32a21efc8890cae 0x191451887870c6e 0x18c4317852887c7 0xa4c4ef43e387c6) (w 0x175c1a083e2884f 0x185c46688890c3a 0x230432b88d1119e 0xd0611388cb0cb6))) (q (q (w 0x27dc19185ed0b2d 0xf7c438452992ee 0x185c4668341067e 0x195c4688889119e) (w 0x197a113c2271196 0x9fc60c4341822a 0x1bd4010876e87bf 0x15e602582648a87)) (q (w 0xdaa2bdc0cd0cbd 0xe9c37c459385b6 0xf9401784710022 0x58c29785310c8a) (w 0x1dfc0a1814102ca 0x25dc35186af13fe 0x43c27b83210dc6 0x1c8c561402f8686)))) (q (q (q (w 0x16d64a0816487cb 0x173e52e8af70dd5 0xc822ebc4e90fed 0xb5c19045db821e) (w 0xb7418f45ed86d6 0xb764b5897704aa 0x274c16b82d90bd5 0xb5e19f82dd0dd6)) (q (w 0x95a16ecd111005 0x4642a145eb92e2 0xf1469a460389ce 0x18e661a82ee8c5f) (w 0x257a329c549186d 0x19fc30146619a8e 0x86c2d146038232 0x1adc38f84b88cff))) (q (q (w 0x8f412485a28973 0x31f41e485948d47 0x1bac4fb820f0b52 0xf2619f827306da) (w 0xc7a21fc43f0889 0x2f7c18f4445841e 0x1b16061894e8d6f 0x2c92364c043011d)) (q (w 0x15244f346f98402 0x1c7e31a85d08e3b 0x150a39cc0611331 0xf14530474589da) (w 0x271436f83228ebb 0x15c12b46df841e 0xbfc1b5476f84e2 0x186c31089228f0f)))))) (q (q (q (q (q (w 0x249c27388e08f87 0xd341a8897c8fef 0x207e30d88ba9007 0x1eaa41bc38d0ae1) (w 0x186c666484b8c36 0xcc439f833490ab 0x59c4b8825a8e7f 0x2306132813c917f)) (q (w 0x2b6c297848f12e5 0x12242468b109187 0x1ad41a548c39186 0x1ad627386448697) (w 0x31143cd84210f4d 0x231e0fc8264918b 0x1fe2468c28104c5 0xeb43da48e5993a))) (q (q (w 0xc043dc43ad9492 0x74441b43019492 0x344406587b09213 0x1840b340cb890e) (w 0x9924b8c0c9125b 0x1f324b9c28503aa 0x24124c3c7cf0c2e 0x2f1c2cf49d78c2e)) (q (w 0x1ccc4af49df969a 0x27ae29a890093cf 0x290a524c901039d 0x2c7a529c27100ae) (w 0x15c3cc4a6184e6 0xf1456a4acd910e 0x1eb4273879e95ef 0x2c1e64088168f3f)))) (q (q (q (w 0x1bac4b582e104b1 0x1fb41a489209623 0x31ac50089a6963f 0x2d3630e87aa964b) (w 0x2d56470861d10ad 0x2df6493861d10d1 0x1c0a1f2c3e51601 0x1fc25e3c4f509e2)) (q (w 0x13842984be18c3a 0x2fce3588b0097cf 0x302e375810b0b69 0x230a613c6170fdd) (w 0x108c00d48c38232 0x22ac08987dc8037 0x315630d87f0988b 0x1e52631c4e91185))) (q (q (w 0xbdc1794b4d969a 0xc7412b4c6f83a2 0x31bc1b74c7d86da 0xcfc3014c6f84b2) (w 0xdb412983229903 0x1f5a129c6f30dc6 0x212c3ce4be197c2 0x1b2614586c88f3b)) (q (w 0x55a304c7c30c11 0x2154116484b8086 0x215662a87de845b 0x1ea462ac6170f55) (w 0x329e19b824e993b 0x54a654c1191099 0xd644254ccb808a 0x141c05f815286b3))))) (q (q (q (q (w 0x212e05e80fe8a0f 0xbca1fcc0c307f1 0x139c46141f583ea 0x2936526891899f3) (w 0x34ee16c82db1a59 0xdbc69ecb1106e1 0x185c45c4d3f9a76 0x2de61888b789a87)) (q (w 0xf8a6a5c68d01a1 0x6cc12d4d5189ce 0x1bac2f64d53836a 0x17b635489411442) (w 0x3566187829d19a5 0x10c10e85bb049d 0x356e30b88f0849f 0x476332869b0239))) (q (q (w 0x19960c981990f1d 0x232a34dcc951029 0x244a6aec8630c52 0x16a445b4d5f89ce) (w 0x2fc0844d61916a 0x205430c880c9ac7 0x359e0c987dc9acb 0x235441088a112f5)) (q (w 0x246c27388da9143 0xd6c125815292f7 0x7d60fa81069ad3 0x1f6a4dbc9b71135) (w 0x83c1924d6b82f6 0x35b627487da864b 0x2222345c68b0565 0x2b0a6b7c89b0c36)))) (q (q (q (w 0x1d3c5994d7189d2 0x8f40e7474f841e 0x36311800c9ae7 0x5ec5f9cbf30e51) (w 0x83c48c4d759ae2 0x2bfc4704d779106 0x220c48c89270fe2 0x205408789fa95ff)) (q (w 0x27ee44189270fe2 0x35e643f820f1229 0x35ee4428999102d 0x1fea5f9cbf315dd) (w 0x300a6bec86f00c2 0x5ec5674c03841e 0x213430e888282f7 0x81c2d38a8a9aff))) (q (q (w 0x1f2c0cb88969517 0x61c0c087b89b03 0x61c0cb87b09b07 0x361e30e891e9b0b) (w 0x189c3e34d8990c6 0x3243e747c78f6a 0x23f40e74d8b8c36 0x1eec25b88ba9b1b)) (q (w 0x364625b88829b1f 0x364e3e884b7124d 0x1fc26c8cd910f6d 0x25326cac92709ee) (w 0x14bc2988d8f0842 0x207c454494d8a4a 0x22a669b88e0903f 0x1fb24d9c9b31195)))))))) (q (q (q (q (q (q (q (w 0x191a0c6c7cb031a 0x31da69bc8bd1ac2 0x365e0b28d8f8e46 0x238a23cc47913a9) (w 0x15ac2504d7b9af6 0x221408c88e29b33 0x36765e5849e9b37 0x243a6cfc3870991)) (q (w 0x2462487c6170c32 0x187c49149fb93f6 0x249c01787f09b43 0x220c453882b1206) (w 0xe5c5ff8d9c805f 0x2214107891a9b3b 0x2ffc5e589ba9b47 0x36724ddc561072e))) (q (q (w 0xe345ea4bff8ac2 0x243c6d0891097ab 0x15b62ad856c9b3b 0x22ea6d0c617123d) (w 0x187c4864d439a86 0x314a6d3c91d1b4b 0x127a629c72f0846 0x4644554da9872e)) (q (w 0x59c0b180611afa 0x12841d884c89b57 0xe5c4c64dad893a 0x36c61ca8b6a9b5f) (w 0x21ca628cc5110e5 0x2ab26d9c7d90222 0x2640814aad81aa 0x73a6dac0dd19a6)))) (q (q (q (w 0x3746ac82f303b2 0x27664ec82569b6f 0x232a47bc61911ed 0x23726dcc7cb0956) (w 0x18943ef4dbb94ce 0x3940b747df8fd2 0x41c0fa802a9b7b 0x236430c88e0820f)) (q (w 0x36fe5d9806e83eb 0x5ba6e0c1310a45 0x36fe072816b1b7e 0x370e3d580571175) (w 0x311a684cd090f51 0x94436c4c4787e2 0xece2ad83b28db3 0x158a2f1c34d0bc5))) (q (q (w 0xb540654dc58336 0x255e04f89568197 0x310a14cc2990e11 0xa2c12747098556) (w 0xa2e1648cb0849f 0xbea38cc5530e31 0xaac67f42fb8372 0x8d62aa82349887)) (q (w 0x335a658c1831a5d 0x15242fb4cd7838e 0x93e1a8824e8bef 0x24ba17dc55705f5) (w 0x64c35d492f867e 0x111e1c284468d77 0x88a4dec1131379 0x5d43f64cff847a))))) (q (q (q (q (w 0x10944d24d2f9022 0x27d60ea89f4934b 0x21c643884a910e9 0x1f2a6e3c6191225) (w 0xe345b54d2f9a5e 0x37264f08b7496d7 0x2ffa017c02f11e1 0x9d44d249bb9376)) (q (w 0x2ffe22c84d8934b 0x12842b58d230bf9 0x117462087690552 0x1cac1c545fd81ca) (w 0x17f62fe8cc08e57 0x1b125b9c4a316e5 0x1dcc59b4dcb8d62 0x15442aa8c7e9b9b))) (q (q (w 0x8c415881e5036e 0x2714192832304b6 0x298c0df81e5841e 0x46435486ad1442) (w 0xc9614983248563 0x31da6e7c4e911c1 0x13a46358dd1940e 0x34044024dd38226)) (q (w 0x44c63b4dd59a1e 0x376602b89c49baf 0x376e03082b10e71 0x73a6eec2a519d9) (w 0xaa46764ddf8432 0x17ec23e8dac99db 0x11743b482a901c6 0x27b607189ec9bc3)))) (q (q (q (w 0x378e6c18d850ff9 0x379643581970f6d 0x25fa6f3c2991945 0x674291497f854e) (w 0xa940718a8e9bd3 0xcb619b832c9bd7 0x1ad2570c06315c1 0x22023a4c4e70e92)) (q (w 0x29c17a4ded867e 0x37c6292865c9bdf 0xcd419882071809 0x26164c2836c980b) (w 0x1cec31a895d134d 0x37ce1398533086e 0x18cc31b875f0ba9 0x69c07f475f84e6))) (q (q (w 0xf4c5e44df58166 0x35ae6b587fc9bef 0x128c254849d044d 0x28c04e8a8e9bf3) (w 0x37f62748c6a9bf7 0x34423080e71b59 0x1c38d868f089a 0x253c4cc80110cde)) (q (w 0x2b6c39d844b0d62 0x118608c85250a5e 0x17ea057c0af0a61 0x3e40544dff88a2) (w 0x11743b48ced1bc2 0x24ec071890f0552 0xa9419a4e018a4a 0x35b44454e03843e)))))) (q (q (q (q (q (w 0x2b5c2c6854a9adb 0x24ec535890f0bfe 0x37c4051809d014a 0x61c3e9490f9c02) (w 0x20026b5cd6b0326 0x136a6f8c887030e 0x61c4064e058a1a 0x382630c8e079126)) (q (w 0x225444584d3110d 0x40c1df80fe9c17 0x38360948d6a877f 0x232239c67908e5) (w 0xcf41f04e0f8052 0x384e52683229c23 0x367407182a9151d 0xaa45cd4e159276))) (q (q (w 0xb2c07c83189737 0x1da417a80a903aa 0x38c154845d19da 0x385449d8d9d0597) (w 0x163456b865c9c2b 0x29ac6ce85ff0a96 0x27405185251276 0x330a70ace15014a)) (q (w 0x186446c4e178336 0x152c32b8de69c33 0x379e1538335043e 0x36746f38deb1275) (w 0x195c4894de79c2a 0x387619f83e29c37 0x224c70d8e1f89ce 0x379c70a89b10c32)))) (q (q (q (w 0x11846e5873a9bcf 0x75413044618a5e 0x379c70c4dcb850e 0x198631e86609bcf) (w 0xc8a591c0a71645 0x116449d4e1b867a 0x38866f38d9d09b6 0xcc422f854f1a61)) (q (w 0x38744894e23854e 0x26c4712c6191126 0x17ec24089d49c4f 0x389a714c2a91672) (w 0x367471084e11c46 0x195c70a4de79bce 0x10426f3cde71c43 0x357c46c4e2394a2))) (q (q (w 0x17fa6afc6191c4e 0x152c713c0a3014a 0x38b66f38e2b9b3a 0xf52717cdfb1bcd) (w 0x98c2ef85a3081a 0x162414185bb0436 0x7541c2838719b6 0xbd42fd82cd13aa)) (q (w 0x2740528e2705de 0x379c71786570146 0x10366ce8e2d1c2a 0xbbc23c8a6b1275) (w 0x28c04e80a50bf6 0x3674716840d0cae 0x2a42206ce151bce 0x11e62068e0902e6))))) (q (q (q (q (w 0x1e622c4c7730a31 0x64633287db0322 0x274091816f00c6 0x10347008e0902e6) (w 0x61c448440d88f2 0x195c49344799016 0x32065108c808ccb 0xc826f3c0e31a35)) (q (w 0x1bcc371836b1692 0x111614984449693 0x2c6e1e98b1b1541 0x377a700c17f0f75) (w 0x377e132826703f2 0x29a2307c60f1bfd 0x37fe21680b108a2 0x17fa716c4bb13a9))) (q (q (w 0x29a2717c2a908ba 0x2d92534ca6d18be 0x9cc4f74b6581c6 0x15b45e549ef934e) (w 0x2f2e07184568adb 0x116c2824c5f8a8e 0x274462682f48a0b 0x313607280a51a66)) (q (w 0x29fa718c3cd14fd 0x32c16e4e33879e 0xb760618ad28197 0x38d625f89050715) (w 0x26ec16083d30a8d 0xb041f88b289c6f 0x2cdc3d98b2e9c73 0x10940184e3b8ee6)))) (q (q (q (w 0x21843ca884d1c7b 0x38fe431886910a6 0x1e324d2c0571349 0x1b944394e41831e) (w 0x11541eb46e591b6 0x6543c74455870e 0x3845dd4e438316 0x390672087ae9777)) (q (w 0x39163d381950f95 0x1224b3c45f12cd 0xd245334e47848e 0x392e5fd89289c93) (w 0x218a726c6011461 0x393e429879507be 0x2212728c5a90b29 0x1f6443e887f1c92))) (q (q (w 0x39561ec84169ca7 0xda272bc8fd0715 0x2ac09e46758cea 0x39067218e409cb3) (w 0x390e3db818b0fb1 0x238a72dc301109d 0x397648d88bd18ee 0x47a6ddcdbb11b5)) (q (w 0x164a72fc3c5041e 0x16a4656459392ba 0x2254443889d195b 0x398644b87db1116) (w 0x203c3e98cad1021 0x1e3a656c8051002 0x2462731c18302f2 0x4642674e658c3a))))))) (q (q (q (q (q (q (w 0x22ec30c88b29ccf 0x253c3918e669167 0x9fc185892e8e47 0x1e6c45d88870f76) (w 0xf82497cd61116e 0x3946594d61867e 0x215c31388d89967 0x399673288609cd3)) (q (w 0x1ec2735c20f05ad 0x201c3fe88151ac2 0x2184313890a9ac3 0x37c66f888ac9217) (w 0x2252736c1871429 0x222a737c8eb030e 0x1c9c5a44e71830e 0xcfc3354e738186))) (q (q (w 0x39c4402466b8b52 0x39be737880e9ce3 0x3622390c72118ed 0x39d64f0877f14ce) (w 0x39de3df818b0fc1 0x39e640281790fc1 0x1f6c3dc81750ff9 0x39ee0bf87ae82eb)) (q (w 0xf1408983431a69 0x2fbe5f7888a9cfb 0x39fe44a81970f91 0x3a06445833f1b75) (w 0x96208fc057023d 0x36c51a49099212 0x4f251ac1731bca 0x1dcc2904e838506)))) (q (q (q (w 0x3a16419854907fa 0x39f24c8c9911231 0xcfc5294e87841e 0x31c4a24e89841e) (w 0xe1428c49459a4e 0x83c5294e8b8706 0x314e62985309d1b 0x18ba747c42300ae)) (q (w 0x22ea317c919149a 0x2a72748c8ad07c6 0x387c40a4e939b1e 0x39c44694e95900e) (w 0x15241fe85889d2f 0x27745a745899066 0x27cc54e49dd8642 0x39cc63b49f38846))) (q (q (w 0x4644758a17155e 0x1c9c5a488669ce7 0x31dc5a780c305b6 0x320448c86ed155e) (w 0x4647488e7307c6 0x30c274ac33f1d2a 0x1c44205804b0d92 0x133428c872507ee)) (q (w 0x2de42258477071a 0x3746ac849d093e 0x203c6b083c50e26 0x37c44e381730a3a) (w 0x285a618c4e11d2a 0x3a5461881870ed2 0x18409e4c3189c2 0x30c43b48a149ac3))))) (q (q (q (q (w 0x4642e08e669863 0x81c4db833f1aca 0x14641fe83f10b46 0x162458c844b08ee) (w 0x2eec74584e11862 0x387447045a38cb6 0x168c469888b1ce2 0x168e5dd865b09c2)) (q (w 0x357a2e0c5411b99 0xa244938b7d001e 0x35ec39c804b027a 0xc6c72e87290d62) (w 0x22740c389f30f5a 0x22f440b88e30232 0x249a007c4e111e6 0x3c2c489130c32))) (q (q (w 0x3e2d18bbb0cb6 0x168e443833f1a6d 0x17f40d181a5125d 0x200445d861d10a6) (w 0x246471e87aa925f 0x28546c48e3f0c3a 0x14e42fe4c318636 0x31da618cc311a6f)) (q (w 0x63c3d28d7b9cea 0x1caa6e6c33f0226 0x2d5c732472b8a6a 0x143c288872b0896) (w 0x362419f8dcd17c2 0x30c40b985fd142a 0x30c6270800f125e 0x126c287851117f5)))) (q (q (q (w 0x25242258be10a6a 0x39941e285a916ae 0x138450a8d89067e 0x30c40d285fc97f7) (w 0x3c270892f17f6 0x2d5c225872a8bfb 0x203c2878511067e 0x17f465688110ffa)) (q (w 0x17f600784e1125e 0x6dc24082ad0c29 0x834149844b0bf6 0x2b1419183211cce) (w 0x1dfc4ae867913c2 0x168c19f861d0f12 0x22dc45a88871176 0x4642f084e1115e))) (q (q (w 0x168c3b48bfa8b47 0x2cda2d1c00f0bfa 0x17f62a5877308ba 0x76c17845a38b46) (w 0xa4c09e82f70186 0x1b940bc8ab7159e 0xc6c68087e10642 0xc2c5a746e5867e)) (q (w 0x127c06e87bf02fe 0x2014372883b072a 0x2d5430c88d91a6e 0x1e244ae86b10cf2) (w 0x23744458e8111c2 0x3c27085a311ae 0x2ae22d1c00f0cba 0x2c62372c44b0786)))))) (q (q (q (q (q (w 0x1dce6328e8508ba 0x169c37248af8b46 0x1384419872b157e 0x1b943b4893e8dcb) (w 0x1b96457850f0a22 0x328a497c00f0b46 0x16dc24f81cb05d2 0x20cc2a483950b96)) (q (w 0x2854449883b05d3 0x1444497833f1122 0x3c2d18619115e 0x226c19f86e49127) (w 0x1b962d1800f1126 0x23a46af8bbb1c0d 0x31aa449c31b0c32 0x205464081870e62))) (q (q (w 0x247c44d893f1966 0x162444988f11176 0x3c27086e51d16 0x156465146e58b46) (w 0xff41ea41cd839a 0x186446c8833165e 0x168c37288e1139a 0x107438b400f801e)) (q (w 0x31da2d1c4630836 0x180a372ca67144a 0x224e35486039442 0x150433c83250bf1) (w 0xf1463b874f0e52 0x319c40843258232 0x3c3b48b7c8e9f 0x61c5908b32801f)))) (q (q (q (w 0x24be29b800e915f 0x24124e6c1791cf5 0x37c41f148f791ee 0x221c19f88ad1b8a) (w 0x39cc4034a259176 0x285a55cc33f07c6 0xa2468342b98572 0xf1409e8d3503b6)) (q (w 0x201c4758119064a 0x744601813c958b 0x334c1798be50526 0x23c049804b01fa) (w 0x2b140c3880f18e2 0xae406e8d590c2a 0xcfc55c8173138e 0x307215cc61d0cba))) (q (q (w 0x14bc5f2828901fa 0x1e64192872f027a 0x2ccc2af861513c2 0xf1408c80dd1ab2) (w 0x223444a87fd109e 0x1974251861d0572 0x32040c38afc8573 0xc9644d88f1102a)) (q (w 0x28942518dc50572 0xffc1fb851d09c2 0x11ec26485890a32 0xae6007892f1d16) (w 0xcfc6e28e7107c5 0xae4470888b11a6 0x3a2c28e84e10992 0xae6497800f08f6))))) (q (q (q (q (w 0xffe23d8dc50991 0xc944c18e091c49 0x7d425184e107fe 0x24bc0078e8b0a3a) (w 0x12c6de41f58572 0xc965c2880e8573 0x23721ffc5a90eb9 0x2af22afc8ab0842)) (q (w 0x2b64599475d878a 0x371440b4a25830e 0x22f448d83c5144a 0x289647188f3113a) (w 0x249c51285891b8d 0x147425184e10992 0x7d4007847b1d16 0x1c8c400400f925e))) (q (q (w 0x196400741f59156 0x2f846eb8e648e47 0x2f82497c9e116aa 0x289650b8a150326) (w 0x15640e4855b1511 0x156e32b800e8393 0x285a544ce7f11d5 0x36245f08e651ba6)) (q (w 0x44c19e8d349573 0x1f8c682820f158b 0x1d7c6f94ad991d6 0x1f6c6e9889695fb) (w 0x2e8c6354b19912a 0x36247328a17078a 0x2cbe3b486989643 0x1f8c403833d1ce5)))) (q (q (q (w 0x38443e44b33911a 0x278463b87eb1232 0xdaa5c2c94d0e5e 0x1fb448f833d0c6e) (w 0x27844ae872f18d6 0x112c2678adb0e52 0x2c645c280dd093a 0x2ae66878ab91666)) (q (w 0x22343f18179100d 0x2ae45974b199ad6 0x2d245aa4ab99632 0x31ac41e89ff0186) (w 0x237419e8d010842 0x222c3f088d3100a 0x156c58c8ab91156 0x2ae65dd872309c2))) (q (q (w 0x2aba4b7c96f0939 0x23ac4038b911b62 0x2cbe27088e7115a 0x22c40fa8db11721) (w 0x399c19241f589c2 0x3745db8e56864b 0x2784397894d18d6 0x2cbc0fa8b21064a)) (q (w 0x145c28a872b0896 0x24320fac4e1001e 0x24cc30c88e91262 0x1c9424f8711071a) (w 0xf145578c770186 0x22cc6b289910232 0x1f020fac4e103ea 0x2e440bf83950cf6))))))))) (q (q (q (q (q (q (q (q (w 0x239c50b888d100e 0x14567368712864b 0x2e441ca849f01ba 0xc9619284791bc6) (w 0x35944db818712a9 0x3c0fa83251267 0x156c55c8bbb0e46 0x7d43b48b5483eb)) (q (w 0x1ec406e8b4883eb 0xcf463b83e10e4e 0x1ff440a880f0e26 0x992192cd0f0fa6) (w 0x35c08047238512 0x193c419494d8166 0xff42e1851a8c9f 0x2f5a55cc8330a92))) (q (q (w 0x388449f4b2f8706 0x10844084b338c9e 0xc143344b859002 0x193c32c89549747) (w 0x1f825ebc1f5001e 0x2f5a5fdc88b0326 0x7d600781f51666 0x1524599c39517d9)) (q (w 0x2b6656c888c97af 0x1cba601cd67110d 0x289434c852f125e 0x25741348368925f) (w 0x1ca410382f704c2 0x31dc69a8be503b6 0xcf409e80dd11d2 0x132430c8d050226)))) (q (q (q (w 0x22343f18ad9142e 0x2cbc47888eb115a 0x7d429b847b09c2 0x14bc4ff8b4895b3) (w 0x1f74601833d183b 0x29aa618c887188a 0x31024c8c991170e 0x26445f281db01f6)) (q (w 0x2314295872f13c2 0x264606e84a315c2 0x31dc02d882508c1 0xddc35889e11a06) (w 0x2b6c192873b0e5e 0x264458c8d0f0a5e 0x30c416a85e1090e 0xc96251892f01ba))) (q (q (w 0x83c2cb85411c5d 0x9cc41f4377878a 0x118644a87eb122a 0x14bc39789f706ed) (w 0x20964c4889686ef 0x12c0858abb1a6a 0xddc0b9816f1986 0xdde10783c501ba)) (q (w 0x2c646878dd10a5d 0xc9409e846106ee 0x2b6449780dd1862 0x13242ad84a309c2) (w 0x7d429b847b165e 0xdde70a893e864b 0x156c1928ab912aa 0xc960fa800f0a6e))))) (q (q (q (q (w 0x215c06e8be5121d 0x25741b582f705fe 0x14bc139873b027a 0x23740c9833d1032) (w 0x238444588d30fc2 0x14dc59784c9064a 0x7d423d84a309c2 0x378450b43258ab6)) (q (w 0x144c0fa88e706fe 0x118600783250a2e 0x198c2a281b50b2d 0x54382811b0dfe) (w 0x24c45c48c7706e6 0x1cbc00e89e113ee 0xf142108abb0a56 0x399434c8d890ac2))) (q (q (w 0x13241cf8de1127e 0x128c2f084e1090e 0x124c2b6401588f6 0xdfc2ac853511ee) (w 0x144c2ad81f5002a 0x118400783250a2e 0x13246418376802b 0x20cc47b411b88f6)) (q (w 0x5408d837f0aba 0x144c2ad81f508c2 0x5600783250a2e 0x236409e807916a9) (w 0x1efc1858619164a 0xdfc1de83b117de 0x222c46988dd1722 0x5446b88ab11c2)))) (q (q (q (w 0x156c19285130a2e 0x3e0fa800f09c2 0xdba00ac0790279 0x196c28e411b875a) (w 0x2cdc2a0875c83eb 0x1dfc225832593ee 0x21fc1a48e5316ae 0x21f444287d910d6)) (q (w 0x39245f0437390de 0x1bd45be8e651b12 0x28541d6836b0dda 0x11862a186ec873f) (w 0x27343d8818b0fa5 0xd245be417582ea 0x28541cf851797c2 0x14dc0fa876909c2))) (q (q (w 0x2fd40ba439f8a3a 0xdcc28e8539073e 0xe7e270800f03ea 0x3992295c5390a39) (w 0x14d634c8b7d1af6 0x1c4c29a811117c1 0x145e2708a150a2e 0xbd424f856b0c71)) (q (w 0x130428b82a701ba 0x36d228bc51d153e 0x145c2a5893f19aa 0xdcc1cf84c10a56) (w 0x138428e81f5001e 0x120468f8a7a86e7 0xdcc1c4838708ee 0xdce28e85370ee6)))))) (q (q (q (q (q (w 0x22721c4c20713b1 0x355a1cfc7f302f2 0xdac5aa851785ee 0x14746328d2500ee) (w 0xd246dd878912ba 0x138444588e30fc2 0x36c610407791ba 0x5e40c588050f7e)) (q (w 0x147403b8e188a3b 0x3c43981f50a56 0xdcc44587e111c2 0x1dc7428e1880ef) (w 0x3a3a03bc37311c2 0x1e5c43a81f5878a 0xdce437887d027a 0x1476745847b0991))) (q (q (w 0x1dc32d819b1776 0x14ae2118b3e8337 0x3c24282cb1afd 0xb2e03b8145029e) (w 0x5944af80c50e65 0x2574358836f1b56 0xc2c1a2852f0e76 0x1edc44183e31b22)) (q (w 0x21ac3fd8d7d10ea 0x14d640e887710da 0x3c270848506e5 0x196c0a2814f02e6) (w 0xaec341453980ee 0x25743bf836f0a87 0x151439489e10dee 0x1d8426681b90aa2)))) (q (q (q (w 0x112c1d68e65078a 0xa9c5898a150d32 0x14d41998331040e 0x17842708539034e) (w 0x53c0b98561001e 0x4f403b865b028a 0x2d520dcc2cb0336 0x6e4165c873177a)) (q (w 0x1dc0a2814f001e 0x3c2428d7e8373 0x3ec5f28145029e 0x1dc32d851d01e2) (w 0x14bc50b40f18372 0x154636889ff0a73 0x81c12b82711699 0x2ef450a85510666))) (q (q (w 0x4f425184e106e6 0x3c409e8c130596 0x3c0dc851d034e 0x196c0a2814f02e6) (w 0x2df2078c19b00ee 0x5140788885177a 0x3c603b800f029e 0x31dc01980510239)) (q (w 0x1cbc00e89e1080e 0x1461e284230a62 0x4760ed80e3196d 0x1e420a2c00f1afe) (w 0x203c3ff87f500a2 0x14ac1e28e6480a3 0x285c34c8051169a 0x2fd409b84e1029f))))) (q (q (q (q (w 0x1dc32d80f1028a 0x38c17a419b801e 0xb2e15381db0373 0x17ea0cdc1450336) (w 0x1476578832708ba 0x333461983e31a2d 0x13842a7851d08ce 0x12141a8834d066e)) (q (w 0x196c0cd82890252 0x345a0cdc077028a 0x153c28e81cf08f2 0x4a4242834d06a2) (w 0x2fd40cd89c70512 0x1dc32d80f1028a 0x21cc1658b54828b 0xdca0a2c145001e))) (q (q (w 0x3a4a0cdc4e10cb6 0x9c41538c050216 0x22343d08807029e 0xdce60988ad11d6) (w 0x3014674810b0711 0x1e6c7488271066e 0xe261538c131002 0x27cc0b28d8f0f49)) (q (w 0x9c41f187aa88f3 0x42c5de8c05066e 0x304c1c4805108f2 0x7d43cc4051854e) (w 0x1eb21c4c887112a 0x14445e891b03ea 0x4f41b9814f0712 0x66c32d813717ea)))) (q (q (q (w 0x3c403b800f09c2 0x32d46bf4051828a 0x32841888db6826f 0x5420a7cd5910f2) (w 0x42c0a780430166 0x187419b884d1b2e 0x1fec6be853507c6 0x3c42708883026e)) (q (w 0x21f40a2813d00a2 0x21d4435888510de 0x14600780770cb6 0x494078c2ab0e81) (w 0xf8c19b8484826f 0x1847328d970216 0x14ba0a7c4e1027a 0x1cbc26684070b46))) (q (q (w 0x1ab44a080210e22 0x112c5ae419b8d52 0x150a0fac49d093e 0x1cc412c895d0dea) (w 0x128c29785510e76 0x30c170857b03ea 0x240c433819b125a 0x45c0a7882b114e)) (q (w 0x18473283c51b2e 0x178424386990e26 0x196c09b813d142e 0x138403b814500a2) (w 0x2ef20a7cb7d142a 0x88c19a419b8252 0xa9c0cd814b06a2 0x51403b814f05c3))))))) (q (q (q (q (q (q (w 0xcdc1f1405180a2 0x21cc4708b550336 0x238c445865b11a6 0x1dc00784e100a2) (w 0x61c51a87fa80a3 0x285a0a7c86b10ea 0x51409b43738cb6 0x53c1b9851500ee)) (q (w 0x1dc028800f0cb6 0x196c028814f05c2 0x17f40078077028a 0x4de2258ad080a3) (w 0xbea0a2c1251455 0x1dfc3ae8641152e 0x1c944f086cb14b2 0xf145ab84cd068e))) (q (q (w 0x336439542e18b52 0x2dc217dc50f0a22 0x27fc3ad877f0b66 0x10842d4875113ee) (w 0xdcc2e0875c86e7 0xb8422582fb10ea 0x2214435887f1106 0x138443c886f10fa)) (q (w 0x29643ae43738ac2 0x13346c483898e4a 0x1a645be8e65078a 0x11e622584e10a82) (w 0x145629b8ae91075 0x224447e82e11209 0x2df428a82e191f6 0x14dc395844b0d32)))) (q (q (q (w 0x143c2b084e10596 0x317c23c451d8a22 0x156441d82fb072a 0x1474599883a85f7) (w 0x1a645be82e105f6 0x2cdc225856109c2 0x66a170c50f05f6 0xbec1708ae50a9e)) (q (w 0x36241e28aec85c3 0xb8432e42fb9cca 0x3c03b805106e6 0xb86094848480a3) (w 0x2d541658a1f01e1 0x1dc007805110e6 0x14417089b080a3 0x24fa165c00f00ee))) (q (q (w 0xb2c2a5854f15ca 0x14600780511362 0x3c02885891361 0xdce5d889b08597) (w 0xdcc4d882e900a1 0x144466c883b1afe 0x3c43c805100ee 0x52c5c942cb8596)) (q (w 0x14410f807705c2 0xff41f88a0a8297 0x52e0a582ca85d3 0x15240e48bd71c75) (w 0x196c0a58051127e 0x73466c87688393 0xb2c03b81c9054e 0x1dc2c4893e80ef))))) (q (q (q (q (w 0x16246f541c980a2 0x1204698405180a2 0x1440e4437388ee 0x146165814b00ee) (w 0x35fa03bc1831539 0x35f46ba414b801e 0x1420e4c86f0ff6 0xf9444a42cb8c9e)) (q (w 0x196402843fd8fb6 0x143e32b805088f3 0x2b4428ec0db17a9 0x128c23d84c915d6) (w 0x289459083c50842 0x2d5450b8e651b12 0x11e459784e10d32 0x1874470452b8a1e))) (q (q (w 0x31ac5038d708a6b 0x39946c48be10e26 0x2c6434c8535142e 0x11e4270850f0a56) (w 0x14ae00187f88a1f 0x31ac39789e11586 0x213c0c9865710c6 0x214c3eb885910c2)) (q (w 0x144270850f10ae 0x1474264450f88f2 0x27845cf8405099a 0x1084635872f003a) (w 0x196455c451d878a 0x143e287893f00a2 0x14d63e9818f0f21 0x23b22a1cc031159)))) (q (q (q (w 0x20522a8c7ed0326 0x1fe22adc8f1030e 0xb822aec859030e 0x144287814b06aa) (w 0x143e1e281f48297 0x72409e811d1361 0x2e7a08ec7d910fa 0x31ac28e872f08f6)) (q (w 0x64c08e865710fe 0x1f6432c8875165e 0x21ac0a5805109c2 0x21f4439886f078a) (w 0x19ec6f2411d801e 0x1cbc2068531072a 0x7262108883173e 0x1864592801510f5))) (q (q (w 0xef41d887b70616 0x53c43f81c90986 0x144c5c888750cae 0x21ac43e83c5023a) (w 0x21e4439886f1106 0x52c028800f09c2 0x192c22e8d30802b 0x560a58051002a)) (q (w 0x3c00a82cb1361 0x47619b83ec801f 0xba46f080dd12fd 0xdcc23c8ab90a36) (w 0x52c007801500a2 0x541aa819a802b 0x3e028814b001e 0x248a00ace630a69)))))) (q (q (q (q (q (w 0xf2c028c61d0c46 0xbe01788148297 0xbd417b82931471 0x29220a7c1db17ca) (w 0x98c09e41c983f2 0x344406587f88597 0x21f41f287d88197 0x59a174c87310de)) (q (w 0xf3416043bd80aa 0x9cc69e89a68797 0x11e6139889887cb 0x1841398d3b07c9) (w 0x144e1a4864487cb 0x146e16f82db1471 0xdba28ec6b10779 0x2dac20445359622))) (q (q (w 0x168e570813c8b13 0x14522d9c0a502d5 0x12d438145c19202 0x250c5a744b18962) (w 0x355c09e44b59332 0x34941b582f70bfb 0x6e40718c088c83 0x962325c05110ca)) (q (w 0x7440ed88471a12 0x1022327c05110ca 0x193c45c8d09106e 0x7436583df0aea) (w 0x22e437586f112d6 0x1bfe3d4827f19be 0x2b4c24f853d0b65 0x21940728d9d072e)))) (q (q (q (w 0x3102382c60900a2 0xbdc67d472b834a 0x3304025884703a2 0x6944e58cc90e56) (w 0x14443280e51132 0x193c620472b8c12 0xbdc1b486eb12d6 0x219444c8d9d1982)) (q (w 0x193e395870500a2 0x193c29e8c4d0939 0x21940728d9d0e56 0x193e382860900a2) (w 0x9fc382c65b1239 0x9cc382472b9132 0x1ea466488470e67 0x219407288990e56))) (q (q (w 0x4ea395c60900a2 0x1dce0d28cb517ea 0x367462081db1b7d 0x2264395864f0ee6) (w 0x1dce02888650c12 0xd243cdc6591249 0x1dcc0cf87ff8fde 0x193e44c872b0c9e)) (q (w 0x74a395c7ff1131 0x1b045418cdd03c6 0x74433682f305ea 0x59412c8257006a) (w 0x30c062894112d6 0x9c41b78cb10dd6 0x151a0f1c18300a6 0x33740fc86f913ea))))) (q (q (q (q (w 0x76c5f282f51506 0x1dce02583708d83 0x78c09e80e30d81 0x229448087cd0616) (w 0x36742b089231052 0x14443286091132 0x2db20f1c64f1026 0x219406e87ff83b6)) (q (w 0x20663048d9d00a2 0x9c41b686ff0e09 0x1cac1cb8819108e 0x78c0d480dd08da) (w 0x226464e81831b3a 0x204c02888650c12 0x1abc5a446ff8c9e 0xe5c08788b9153a))) (q (q (w 0x37423687ef0276 0x22640c18d9d0352 0x204c02888650c12 0x1e6a382c8810c9e) (w 0x60c4a086eb169e 0xc2c440864f1026 0x1cae49188990f9a 0x2b4c18c806d118d)) (q (w 0x2f9417a8def0586 0x37bc585481983b6 0x42c4b5825903a2 0xc5c0b288df0dd6) (w 0x211c02982711a82 0x60c6ce89011032 0xc2c440864f1026 0x219430488990f9a)))) (q (q (q (w 0x3274395892300a2 0x1bfc382831781c6 0x1444328609193a 0x32740f183168dff) (w 0x78e02888650c12 0x9fc66f89fd06dd 0x22e448e82f700aa 0xe541cb865b020e)) (q (w 0x374260846d071a 0x32740c186ff03c6 0x219430488991b3a 0x41e327881300a2) (w 0x2a1c3f78b0111bd 0x102420c853f0b82 0x204c4808941003a 0x130408381ad0c9e))) (q (q (w 0xe5c45c8395071a 0x14443280dd08da 0x192a0f1c6091b3a 0x2264139813d03b6) (w 0x182432d891d0982 0xc5e02888651b3a 0x22641b782f7191d 0x182406e84c1093a)) (q (w 0x1bfe18b805110ca 0x12746ce81db1bdd 0x14443280dd0982 0x78c37547058c12) (w 0x1c1442380610dfe 0x37423683971172 0x18246ce805110ca 0x4e20f1c64f1026)))))))) (q (q (q (q (q (q (w 0x37bc29f81d10832 0x78c0bc87ef0b82 0xc5c382884700c2 0x12741c683971172) (w 0x6b406e84c108da 0x219430488991b3a 0x41c327881300a2 0x78e3998a188273)) (q (w 0x5fc1cb88b900c2 0x2264185864f1026 0x211c0e889230c12 0x1444328d9d03b6) (w 0x1844e488b8862f 0xc5c0f186ff8096 0x36740e881db108e 0x193c409817f020e))) (q (q (w 0x226409c87cd0616 0x78e491805110ca 0x30c0a9809905e9 0xc5e0b281670216) (w 0xcdc440812902ad 0x2504375836b169e 0x19640228925062e 0x6ac2e0853f14fe)) (q (w 0x5fc0838d9d1202 0x1f34185864f1026 0x219430488990272 0xc5e0f1892300a2) (w 0x237c54384bf176d 0x24040b38b010186 0x193c40986091b3a 0x5fc55b879a8b83)))) (q (q (q (w 0x2264185864f1026 0x107c1c747059246 0x22e41e184070816 0x19bc71b84dd0e0e) (w 0x42c08680c511be 0x5940b38b010b82 0x1c143758941003a 0x20a445283170fde)) (q (w 0x5fc6ce85610f86 0x193c40981390f9a 0x196c48e86091132 0x742c48166862f) (w 0x12ec325438f9282 0x2404025831718d2 0x107e0f18609020e 0xdbc4d382691181))) (q (q (w 0x12ec45c838f0dd6 0x247420c8c690872 0x41c480865b062e 0xc2c327881302fe) (w 0x182444c81390f9a 0x4e620f81e31246 0x18437f83971171 0x292414d81b8862f)) (q (w 0x4f44b982650502 0x78c20f8139062e 0x18246ce805110ca 0x41e083864f1026) (w 0x1c5a09cc0e30ce5 0x3420f1c4630912 0xa6e0b38259002e 0xa6c1c783dd0d15))))) (q (q (q (q (w 0xe5c45c80610816 0x25044b5801d071a 0xdbc06e86eb093e 0x248c25b86370f9a) (w 0x128c45288ff1b3a 0x22640c387c3119a 0x23bc409805110ca 0x184204429b820e)) (q (w 0x106c2728530862f 0x107e087816487bb 0x378c3e6830b06e1 0x33d406180dd1026) (w 0x226408388ef17ca 0x2ac02589230c12 0x36740ed826104d2 0xdc22e0c05110ca))) (q (q (w 0x39406e88131bc6 0x23bc02888650186 0x2eba325c899020e 0xdbc34486f30c66) (w 0x24743d481990856 0xb0c52482830502 0xbdc32582f503f2 0x98402582690b82)) (q (w 0x226408388ef0156 0x36740ed89230c12 0x722055c05110ca 0x2e4449241c9847a) (w 0x4ec19f823d82b2 0xc7c04c80a30b6e 0x90411f88810a8e 0x226448082190436)))) (q (q (q (w 0xbd414980ab040e 0x1444328d9d03b6 0x10842ef891c863f 0xe5c29988b90832) (w 0x151c03c84b70b32 0xc4437c82010f9a 0x25dc4ff831f1492 0x41c47786eb0de6)) (q (w 0xb0c0e489230c12 0x36740ed82f305ea 0xc7e055805110ca 0x195c48e842100f5) (w 0xe5c5a788b9124a 0x1b0403c88811bde 0x23bc48083110402 0x9940258609020e))) (q (q (w 0x2ac17a82c30392 0x76c17982f7063e 0x226402888651b3a 0x28c2db823c80f3) (w 0x4ec2a38b4f0132 0x86410d82411102 0xdac19b80791492 0x2ac44c8901063e)) (q (w 0xbcc17a82c305ee 0x1444328d9d03b6 0x204c03187a880f3 0x99403c81870332) (w 0xbcc17a82c30392 0x76c44c810711de 0x2ac02888651b3a 0x144432860901c6)))))) (q (q (q (q (q (w 0x2ae2f5816680f3 0x233209dc1e704a9 0x38c43241c98f86 0x22020e4c1c900a2) (w 0x79c5dc423d8666 0x96412b8035002e 0x1ac40af816702ca 0x1dc412a431f856e)) (q (w 0x211c02888650456 0x248a115c1c900f2 0x25741b785c18612 0x1641158a3d1132) (w 0xbdc15b831f00ba 0x229447f836f06da 0x1e442388991052 0x14cc39d815f12ba))) (q (q (w 0xcb202ec10711de 0xbdc12d836b040e 0xa945b682ef03a2 0x226402581650216) (w 0x21940e48079108e 0x278c304422b80a2 0x24046ce822b065b 0xcb46ce422b8392)) (q (w 0x2b4a196c1c91202 0x367430485eb88b6 0xcb402589b911be 0x41c477822b1102) (w 0x92115c8990392 0xdac15e80ef074a 0x1a0c34780d10606 0xdc32f80070cfa)))) (q (q (q (w 0x101c0b28cfd0032 0x22e4030892d062e 0x174138826d0456 0x57c3588697003a) (w 0x14cc39d872f12ba 0x14441488a511fe 0x211c44c810711de 0x195c492402580f2)) (q (w 0x3be44c834500bb 0x1594297801f0815 0x96c1a581d31aaa 0x19b401a810d006e) (w 0x19c40af80610682 0xc7411e401f8d7a 0x7c00b825b040e 0xcdc077895f0d06))) (q (q (w 0x20a445288ff06d6 0x9420e806100a2 0x9ac136810711de 0x24b40af810b1132) (w 0x22e403c88470d62 0xde6aa83e2803f 0x23bc45288ff00ba 0x96a077c899020e)) (q (w 0x31433680350ee2 0x1acc36d80ef061a 0x229447f895f0ce2 0x72402888651052) (w 0x1e4423826b04da 0x3be44c836305ee 0x7c07783051245 0x22640af86b1125a))))) (q (q (q (q (w 0x107403c884700c2 0x41c47780251172 0x248c330805c803f 0x23fc00f873b0a5e) (w 0x211c44c8829114a 0x9445c841d00f2 0xe200fc10711de 0x19c43a383050c16)) (q (w 0x195c4928d551a8e 0x23fc6ce89230ac2 0x41c4778829114a 0x211c135826d0b9a) (w 0xe6297889900f2 0x1bbc379877513fe 0x9445c841d003e 0xe200fc10711de))) (q (q (w 0x1aac4a087750e5e 0x211c030801f02ca 0x9445c841d00f2 0x19ba00fc10711de) (w 0x96412b8017006a 0x25044b5892d02ca 0x1704519403580c2 0xdbc1b6882911fe)) (q (w 0x195c4928d551132 0x41c47788a511fe 0xd46aa805c8073 0x229447f80390dd6) (w 0x107403c88471052 0x41c47780251172 0xc7c1b74025803e 0x14bc50d873b12ba)))) (q (q (q (w 0x22e4030801f004a 0x23bc41488a511fe 0x1e44238899020e 0x57c358822a803f) (w 0x23bc297873b12ba 0x172012c01f020e 0x18242f588df09ce 0x36740e4810711de)) (q (w 0x7e409801f004a 0x72424f83971b39 0x7c3e188cd0946 0x12cc257829a804b) (w 0x211c08388ef1246 0x139c287403580f2 0xe2c48b844f11be 0x23bc48085c50b76))) (w 0xe60e4849d020e 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,12215115830),(2,120410952958111),(3,1805979736741068806),(5,1094504467595583658),(6,15436529779),(7,1094496220117393614),(9,747804643539490373091471999016),(10,711654512695713825),(13,309514329630133965006056054801),(14,3383631),(15,8929309586054688997408),(16,3416411),(17,1094503917571162290),(18,8929309612995676880928),(22,515043509127709532471063355532),(23,623989486508630527713980334112),(24,309519165923712737481087778833),(26,1089957978893393968),(27,67793163385842882208442191496734015520),(28,329433378980307384372777303043162174513166),(29,123707272953910),(30,15034138720),(31,2744607),(32,24181431293125797785845777),(40,1982519),(46,133057081213042),(58,1085494517078286505),(59,10551893430268634284049),(60,16241778802),(61,532377691032703401500782886926),(62,1058448728716075162),(85,14508844018487257410486286),(86,3514703),(87,136129065524031293014963678090198262218781),(88,1026944424327389391),(91,7859258829188887683222),(101,963870386419859479),(116,14020088496554242351149),(120,1094503364862263450),(130,1134992872366907451),(131,16242188402),(141,11806735945873540644896),(142,57124143269711187126960142),(143,24181431311148993462222865),(155,63774416067403188022100000),(156,118761685950647),(157,11142090152090762821673),(158,1425454),(162,968376734893449369),(165,1982646),(167,4685689757393953241241532473016346),(175,3547439),(176,8412728729038447321295),(182,788217906391629969),(186,86871888822305),(189,10551974491763392094230),(198,8855139800492855271457),(200,85771571437601),(205,1094478076094898333),(219,34458075451054643992690728),(220,118209782366374),(221,1271288134118283426971757827006145081196797986),(223,3481903),(224,2842939),(225,14905419600110310195234),(228,16241582194),(230,138554774429874),(233,10847144912192706764806),(239,73450729886136926427529384),(240,1035927981598785678),(241,4206308057702352912456),(242,4036862325767564787850139144829966806031745038),(250,534855082268526168386226962446),(253,62871485144761566481203340),(266,932341340804694166),(267,10994736874783114616842),(275,1753174),(278,117659825176744),(281,212523165492200682788326650029407069528578917757329434),(282,307042076882487431396084695084),(283,1139536064883155144),(289,1094503917570736158),(295,8892389092256384262289),(297,1059696320886729280101571313679),(302,100067437764751),(311,13577348635934796931113),(325,103916131229846),(328,1080963428250878096),(331,1378164161762459699),(332,8966135536155247419546),(336,1139544311555645621),(344,5821333838919109726230351664373774),(345,14315123807345938333762),(346,4427745561524495106099),(348,968374535937318927),(349,114859759342597481028821024),(351,517249969341432039186687935647780430217282),(352,1040449725382910154),(357,96768432914478),(363,37781330205429361757511722),(366,1040449725517127703),(368,133603280773277),(369,12416606375),(372,38884340952089902338576044580126580750),(381,4868357715824490330407870105124878),(384,10201014327),(394,12416630936),(395,12322785372643577421855),(399,589385676195802809921743210661550512922638),(402,68626507051319342068935786182552019023),(416,117570471193471488694116358),(427,13893181639),(428,76472675437228434505547921),(430,138551150198940),(431,131957033410728),(435,990912328437964954),(440,19647110820264355939139598),(441,1094496219781619895),(442,1094503917571096746),(443,16108011617),(444,12987070831177367158816),(445,70124486732194071539032209),(446,1139513522008596634),(447,1026940026482163865),(448,14794739153262386675778),(452,104878927046553096636031055),(455,1022603762376443580140264611854),(463,1134992876326101023),(470,100065759207481),(473,1094502817254269082),(476,123155503587415),(477,114910240563337),(478,10551893412126692392977),(479,55616786528941771532173456),(480,1139545412208287850),(484,20771479611373918284407259527203119136),(485,8523382168583667310797),(491,8634067138824709456076),(494,12986944727088460570656),(495,13577312602188029632529),(496,4464548965583463874585),(497,37783396411922745173442592),(498,34155069282441135797829663),(500,1008923976489705526),(501,1445673074652528654),(502,19647258394216945615552526),(505,129207784546474),(508,63171945428472179177283610),(510,4746470112355399432226868566417422),(511,896306371543924372040243961903),(514,12322906976431257542726),(518,126456119107681),(527,10551803340134145040398),(531,443220316574990212290379595807),(539,34155991763778153507848224),(543,1085492868750647441),(546,11585361481450796834863),(547,1008923428546789520),(548,72543814295617704243101838),(550,1522279351986061395),(554,8966171583096624423118),(555,133605092802710),(560,794830954032359615985265115162),(562,1094504467595583690),(563,1135006073687965820),(565,12987034802380415344672),(566,1013428126947156118),(569,130872714015405558066536474),(572,1089933789570146351),(578,133603280773274),(581,871610736541905742518072639502),(598,123159664853081),(600,123314123386405014953541657),(602,309512515282083774287235506190),(604,2434136767347830231678982132613144),(617,12765628834200420999194),(636,14362820666),(637,2515266406971510306941989988876316),(642,120960977658043),(643,66196547657538609962229900),(649,14020088509750529499165),(650,8523422706478744264861),(651,127005875363897),(653,19647258443769185967489047),(654,15975236169797300568081),(655,12987016787981636993041),(657,100616052662426),(660,1022604971449958754996294475818),(661,12214255646),(662,36269877760486248263516184),(666,160949132097932087276167421966),(668,12987516734269788192800),(673,1008919576698273825),(674,194621209362531),(675,16242262243),(677,15705358563),(678,16242229475),(679,16443482301),(680,8855446047466539458593),(685,1008893186003181601),(686,8264961087019841667105),(687,8855419053355559501905),(689,87971601817753),(694,1080990919330308294),(700,96768768655375),(701,117570471175457090184601610),(703,1445681871819456526),(704,13282196222757367775272),(707,1085496717980950733),(708,100953275899579284265820174),(709,131957033337000),(713,15975173134797290864663),(721,716156463458951214),(727,1080990919330029743),(728,411078048925814595148352666896638757109794),(729,116009215451286),(730,1860004240370647054),(731,127008761258150),(732,8892398125847945208020),(737,1139544311555875029),(739,1135039063399415980),(740,1135037413930401964),(741,1135039063399170220),(743,97023270681558898174058522),(747,12765583798204147130397),(748,1135036313881682090),(749,11584825526706189361181),(753,12550840477),(754,4612203982417885093917),(757,1040451924875927702),(758,86742825904327642453377050),(761,712768),(763,1099011915513651410),(766,127005942538286),(769,1032515439619671655611281924127),(770,11806479192865420779552),(772,1982678),(774,13724918087124272185396),(775,1139544310817661106),(776,1013423729169260689),(778,138554908508340),(789,15053083658781287170102),(791,38883691835734473333646765805460217882),(796,9298253512116161364118),(797,1020099166546597742856454406176),(798,11806479223652350337056),(800,96722588789153246367678496),(808,132501755133982),(809,8966176092743230144678),(810,8966104026902922125513),(815,1751936541212622854),(817,1769950939722104838),(818,16174252152),(819,1013428124329910414),(820,14315123789751604543522),(821,106692315775975039995224123),(822,1823994135250550790),(823,1842008533760032774),(824,15089887040847405711394),(825,118761685950614),(826,1661864000654606384),(827,14430150809),(828,3547451),(829,972895730301067417),(831,1062978718233125037),(832,16913186940),(833,117269494144196338226946082),(834,3023135),(835,14362591262),(836,34155991687204313848217632),(840,3318039),(842,3449113),(843,3547417),(844,13825917006),(845,15771877406),(846,3318043),(848,3416349),(849,129206173704365),(850,37781330205425513064038426),(851,102816686727321),(855,3514655),(856,3547423),(857,14499591230488700059682),(858,14020088509750865256508),(859,52174511276858908223245567086349860904),(860,14757935753601934344246),(861,4612122915974116999197),(862,3186983),(865,3350823),(866,10552217703737335218207),(868,72845455256526777952116878),(869,3481969),(871,133605428519099),(873,1040432131183337622),(874,3186995),(876,131951059410991),(878,123709622239385),(879,32340979549718945017839630),(882,309519165923766794971609792538),(883,1099011914909573335),(884,1562793056464879630),(890,3416445),(891,3187043),(893,14905509706191610757174),(894,1094495670428696791),(896,14942313105852063088706),(897,15052993570294320398402),(900,1094503916765667511),(901,264949393987766175309473579014),(902,8634058129426230091926),(904,3481935),(905,12215107614),(908,297137347494716228791800496162),(910,9335147005214604058805),(911,13577348635934797013040),(912,11843291631065303212058),(913,1085463728604979342),(915,3514715),(918,11585118278274758623261),(923,34156139337730741036646417),(924,86441553765684210439553055),(926,11806208973589243494429),(927,9298001285247925452954),(928,1053945129088696474),(930,1032515441575152628214060523546),(932,37783211944481459865616416),(933,2974017),(934,2973999),(935,8855491084563197567006),(938,8634008573885262643345),(939,70730683775565250262589585),(940,128657021952174),(942,109412398870107956041179215),(943,36574175408367542557073440),(944,32342381650910976496230442),(945,824246703410585742),(947,3383667),(948,133605160050871),(949,112736502093620529255030818),(950,34156139261156903793066016),(951,11142189240628413808657),(953,43221496380180544797007894),(955,133605831123122),(956,100617260548153),(957,24181431311140196295327758),(958,23879015370781403396653070),(960,12617998506),(961,8634058125577939419334),(963,11806461178467179749408),(965,1418702609883824188),(969,37783211944482009621430304),(974,14362476560),(975,9298140877039728304144),(985,1026942225236975816),(993,1982551),(995,126456052252696),(1002,131957033476273),(1007,126458199769116),(1010,12987052816778589241376),(1019,1135026960918650973),(1023,1040434330542137494),(1025,6973711533059362496566),(1039,14362984526),(1042,1080949679992578107),(1047,138554908508349),(1050,73451099037217024275710150),(1051,127558852329543),(1052,1103513866007642316),(1053,1026944424931295389),(1054,29319845686869884500394006),(1055,29319808829428677921341469),(1056,11806208973589042167833),(1057,1058459725644046478),(1058,309514329630174497402702397472),(1060,13893165238),(1061,55617266144289887205113992),(1066,14362574876),(1080,8265105217604838694970),(1095,103366643802285),(1097,710651029405472784137509625887),(1104,539769061058762446553242501160),(1108,14631485530),(1111,240188176272882659873069162527),(1113,15436726350),(1119,14206428078128464511811598),(1120,96768164479022),(1121,29319845736439718850330655),(1122,1080977169931051089),(1128,788225053955334286),(1138,7600878300365559554063),(1156,91282459710525253729247246),(1157,128658296979562),(1172,1094495120471548102),(1173,8264925050529462878257),(1174,10551893420373096783894),(1177,126458870874145),(1178,16108011632),(1179,125359158403281),(1180,113813011112078),(1181,1884374),(1182,1711489362825216060),(1183,1884342),(1184,3383583),(1185,2629919),(1186,19647258425742143007178777),(1187,1035951069798907993),(1188,4612172457219889520669),(1189,1292568831210160160),(1190,7969961801733878521992),(1191,10551947470165694996502),(1192,708167595791306944670606041110),(1193,126454038732824),(1194,15436873824),(1195,12617998487),(1196,1058460275534569670),(1197,1058459725644292241),(1198,3547457),(1199,122105197422654854925770786),(1200,1292568830941724704),(1201,8264979067335235330075),(1202,1094503917638443206),(1203,133605428519071),(1204,15101247612),(1205,3383599),(1206,1026937277300465809),(1207,1094498968762245330),(1208,86441406191725022686732313),(1210,1589788262728384526),(1211,3383611),(1212,133606032556210),(1213,9298212975316300472413),(1214,819754099772031030),(1215,8966153550553756844182),(1216,1058466873409683663),(1217,126458870571104),(1218,19647258394225192691089440),(1219,16241590296),(1221,1026940026280878283),(1222,8412692695292820635790),(1223,133603012305049),(1225,34156139261164601313984526),(1226,8966158066798841749654),(1227,15704342615),(1228,10551947470165694996494),(1229,1035945575932575886),(1230,1058448728514674830),(1231,1139539913509134509),(1232,133606435217495),(1233,1094477526137757846),(1234,37783101309046414865981457),(1235,11806425149669892284448),(1236,8855419025868775497821),(1237,10738720910),(1238,792347517355601883927392223264),(1239,133603280773279),(1240,15436562490),(1241,16107880560),(1242,16309330098),(1243,1884224),(1244,86441775180659589822799886),(1245,1080990919330291919),(1246,29319808829438023770046493),(1247,1491031),(1248,1753270),(1249,1040440377856114857),(1250,11142315338119512449038),(1251,123155906691105),(1255,1292583126337929242),(1256,968374535870169230),(1257,11806479192865622130736),(1258,138554908508345),(1259,1876083),(1261,10551974489564368805902),(1262,309504657079788838461712367642),(1263,76473229087284912872612040),(1264,3383643),(1265,8523422700980246069390),(1266,14508844000472858901004302),(1267,136128068075627420567365118791552516448262),(1268,1135030266030686301),(1269,15369650290),(1270,120411020517559),(1271,34154552733070276633559054),(1272,1094503917571219669),(1273,29319845682366284873023505),(1274,8670811988390934077609),(1275,3383659),(1276,138552827887740),(1277,777502515631768517173306130479),(1279,3514721),(1280,2892097),(1281,1085463729074946190),(1282,29319845686888028321480733),(1284,19647258394225192422604814),(1286,29319698112943135964528654),(1287,1982528),(1288,102816686727318),(1289,8412728729038447386839),(1290,1491008),(1291,15033876576),(1292,19647110820272602746191886),(1293,29319845722916825407553568),(1294,8634058125027915120782),(1296,3416379),(1297,2580767),(1299,1053962173465280654),(1300,716158662750707862),(1301,968361341596418201),(1302,12416630957),(1303,1053962723422486682),(1304,37783211921949166198521888),(1305,123617277192009961460531234),(1307,102816753819802),(1309,1094477526070509718),(1310,247607957051759260403119505414),(1311,932346290217803935),(1312,11142315338119445266446),(1313,19647258394225192691040270),(1314,1053944579131490446),(1315,1080959577744744497),(1316,1089970077414260850),(1317,1445688469694529562),(1318,1053944579064004651),(1319,1414228699687387195),(1320,1085492868750647503),(1321,23878683284360327426474001),(1322,927784408285929501),(1323,1288108110657085466),(1324,3481963),(1325,32644945066126123295170586),(1326,103915594293390),(1327,14765744330),(1328,111225344855148633803726895),(1329,3416427),(1330,1080965627274182828),(1331,14020088508102268911676),(1332,8412728725739107090582),(1333,1035946125889749142),(1334,1013428127551529110),(1335,134702590918808),(1336,1094495120404332698),(1337,13577366650333239574576),(1338,1040449725315760270),(1339,1044962122311000233),(1340,702630265642000443),(1341,8412710711340798935190),(1342,8412710711340798976150),(1343,1026944424662982860),(1344,1013429223841546390),(1345,12416557208),(1346,13355924648406880313355),(1347,1026944424931451080),(1348,1053965468308422689),(1349,71635164107590728847581198),(1350,126456253759655),(1351,1035928531555958934),(1352,1035928531287408799),(1353,1094477526070542490),(1354,1950091627960090650),(1356,1094495120471548054),(1357,8966158070098450620623),(1358,10551893412126692425745),(1360,1058466322915647686),(1361,118211594494102),(1362,120410617782426),(1363,10551929440923711389721),(1364,1094498968359362743),(1365,133056142303399),(1366,101167352160409),(1367,264946977058585753522872246294),(1368,309504657042854804172140847118),(1369,127007620407462),(1370,1292566082363932698),(1371,11806479192865420607517),(1374,13356005721448725102666),(1375,76171292834334579537576138),(1376,1026944424662892697),(1378,27808651491859996669722653),(1379,134702725243050),(1380,1292586425275514912),(1381,29319698112917294823981070),(1382,927820692370874383),(1383,10551803340134145040406),(1385,1040449725517127830),(1386,12765709902292852490266),(1387,9335146991469098057834),(1390,8670987648019868377263),(1391,1139539913509396685),(1392,788217356233130129),(1393,932332544308986001),(1394,1099011914909311159),(1395,986376289995956366),(1396,127008090284233),(1397,29319698112943136233275424),(1399,104576695564619044209549341),(1400,1040428282691272873),(1401,29319698112917294823981078),(1402,66498447071048940483936400),(1403,104576695564622343550132250),(1404,1085494518957400233),(1405,12987052816778052313120),(1406,36574175444396339576037408),(1407,777502515631912647754544775215),(1409,1085481323207401670),(1410,2434178864865468816020628893401122),(1411,9298140884736309698590),(1412,87421510402081),(1413,69823878784448976383066262),(1414,133605361270971),(1415,1094477526137757862),(1418,1094498968695120082),(1419,19647258443765338347929626),(1420,123155906789409),(1421,71032804604059206840533146),(1422,8486466158589753508040),(1423,9298239962829606625341),(1425,14161477815),(1427,8412710713539419504797),(1428,70730683825120790760251596),(1429,1026942225773822109),(1430,14020088512500382269497),(1432,1058469622188753101),(1434,67707778953249512037597367),(1435,1135040711928479954),(1436,133603012305055),(1437,37782916796570231252451357),(1438,29319845686895725909377038),(1440,3579082724901046706193),(1441,8707921672962785788108),(1442,1085496717980852429),(1443,1040450275608510671),(1444,1059731987518848873676346228762),(1445,37783101309053012942479389),(1447,11806479192865622130720),(1448,4612208486017445355549),(1449,120960977617053),(1450,14631223386),(1451,309519165923766794971811274812),(1452,133605428519069),(1453,120960977658013),(1455,940939013525403965817992208413),(1456,1292568831210225696),(1457,19647258430245742634549270),(1458,1035948325248549047),(1459,11806479192865622065184),(1460,1094498968963571890),(1462,102816619479190),(1463,118210050842790),(1465,118207567044691),(1466,12765709898993713274909),(1467,990895282853224588),(1468,65288746528717261354746001),(1469,118211594076231),(1470,16912924796),(1471,11621863147636018077725),(1472,842274297670443158),(1473,29319845722916825407553565),(1474,8855364983771751915550),(1477,279806791223248859707182989344),(1478,1094498968963571893),(1479,972895731106177177),(1481,133603213525146),(1482,2744641),(1483,76171292811814382176207058),(1484,8966176069101918019757),(1485,133605831172279),(1486,11806353092076122865689),(1488,118761684885575),(1489,960678044181140015910979174434),(1490,118761685827735),(1491,14497276102),(1492,1085494518957662409),(1493,10551785325185745502233),(1494,130306826453197),(1496,8966203116541158547657),(1497,127008023109787),(1498,824258249557745814),(1499,1040450275608436886),(1501,133605160050847),(1502,1094478076094898330),(1503,16376553698),(1504,932332544577454225),(1505,1044962122311327951),(1506,1058466323519676623),(1507,123314123386407213708361757),(1508,1058470170803519662),(1509,133605092802743),(1510,8265118742702674354337),(1511,8412701696994047139994),(1512,127008090284239),(1513,1040445877025063113),(1516,123616834470152191827386402),(1517,1288114707726852110),(1518,10551929453568162258958),(1519,34458075464566542386429992),(1520,12215091228),(1521,1026942225639629000),(1522,1040432681274695830),(1523,1585388571379499040),(1524,1094501717474140310),(1525,1067478470241165512),(1526,1040455772025569454),(1528,11806208973588706598929),(1529,309517351944682983435171766286),(1530,118210050654367),(1531,1040450824827379878),(1532,1040455773166624934),(1533,981870487184031777),(1534,8523413693780991590574),(1535,1094495670428688586),(1536,1630414672719790122),(1538,463043377573595008880301309966),(1539,118210788769881),(1541,1445740694684819470),(1542,16376553623),(1543,126458401571015),(1544,131956832125040),(1546,126457663111246),(1547,126458871070816),(1548,13577312602188029493265),(1549,131956831862896),(1550,30409133005208674505372812331022811162),(1551,15436791990),(1553,1914091971288039472),(1554,12987070831177165439005),(1555,133051376934940),(1556,134156727582907),(1557,138553901629564),(1558,12322934001327489499150),(1559,927828388952268815),(1562,1135040711928258738),(1563,1040455773099507878),(1564,1094503917571063974),(1565,1094503917638443174),(1566,102816753819818),(1567,101716571013289),(1568,100616455323807),(1569,1099011915446182062),(1570,8043708243427744768027),(1571,128657693171867),(1572,1008893738108059706),(1573,1013397337601654926),(1575,981868288160776281),(1576,8265123232005697019962),(1577,240188175867049786649616719886),(1578,9664618512),(1579,12322906976431257542670),(1580,118208238706845),(1581,1094501167718318230),(1582,12986944725439192760337),(1584,7600842272125008134288),(1585,29319808824921777947009053),(1586,1135028616763613340),(1588,1026944424327389329),(1589,12987016787981905813536),(1590,1053944579802652841),(1591,6491118844266153468700924303376398),(1593,65289410570967669760229521),(1594,133053122068510),(1596,990912328639144093),(1597,131957033476281),(1598,6491118808599484406086204083363854),(1599,13355929156955920621615),(1601,1094503917571219657),(1602,72544072590563283458965672),(1603,594282251772298576948570202283),(1604,119861063303371),(1605,5829855740962542395422),(1606,9298212923638247186507),(1608,114910240571529),(1609,1058472916629209118),(1610,129203220455454),(1611,128104850071694),(1612,1053962173465305230),(1613,8855364996965891448886),(1615,12987016787981637378080),(1617,1135040711928217778),(1618,37783211921949165929889821),(1619,8707655931444491026493),(1620,6863008500583537827867),(1621,9298086833846011830353),(1623,119860794867915),(1624,2398328957001978265617),(1626,100616052662429),(1628,133602945056927),(1629,70730646931632093518160014),(1630,702614872478982169),(1631,1080990919329906854),(1632,101167351988383),(1633,824246703410593945),(1634,8707921672960638042284),(1635,8265069165717538734161),(1636,1013406134097330321),(1637,66498483964537087903039633),(1638,98967590600824),(1639,13355924648408021327914),(1640,1058442681200779430),(1641,968375087236792473),(1642,9298253512116429856951),(1643,76171292807286590339997865),(1644,8412728729038313152669),(1645,124806650757288),(1646,8412557571359201657000),(1648,9298249016208954138736),(1649,981870489063325789),(1650,123615100178952994213257226),(1651,990912328102273181),(1652,1094478076094898346),(1653,9298240006267967250602),(1654,133605092688055),(1655,1040432681274720431),(1656,69823878640316744065187990),(1657,1040418382992457758),(1658,8523364137141049614495),(1659,8375664084311025746090),(1660,37782510941182860168790047),(1661,19647258430254539801411598),(1663,128654740144299),(1664,981870484633411611),(1665,86446239585456102966550542),(1666,8265123242997524987979),(1669,963853886832238615),(1670,8633913996085943459883),(1671,711654509138894875),(1673,827014676003959742973000204302),(1674,225322920576877649162462814222),(1676,1630414672786972714),(1677,8966144560948835467414),(1678,1094495120404390089),(1680,12322780866295170981919),(1681,138554908549305),(1682,11806425149670160719904),(1683,11806208974138932191257),(1684,1135040711928275127),(1685,134156727550135),(1686,23878056036510077672480790),(1687,8855148809893817745441),(1688,1099011913835569335),(1689,14497276083),(1692,94907429095759373452927002),(1695,195614173281016867888986054670),(1696,86441553675605619815735313),(1697,16242032718),(1698,1753191),(1699,122408351372412926619615298),(1700,11806461196059701379097),(1701,14462634693044667080710),(1702,9298240006267967332527),(1703,1094498966815826071),(1704,37783396411922195417628704),(1705,166029410197518),(1706,123315045737123898500644930),(1707,127005942538415),(1708,1094492919233421465),(1709,15033327712),(1710,131955758121072),(1712,95662813470735),(1713,65289853400915678606860424),(1714,15436333086),(1716,5111711970866114490478215791067284),(1718,981870487184056384),(1719,1753152),(1721,1026919682966642856),(1722,32342344752912628957028366),(1723,1053944575439527979),(1724,8855491099955487432747),(1727,12483739706),(1728,1080947480969617441),(1729,83569393541151),(1730,711652310518341665),(1731,16107044919),(1732,16107618416),(1733,83568722436119),(1734,1080962878159519856),(1736,837753100084912186),(1737,1134990677303369817),(1738,1134992876058189917),(1739,264946977058585738679398121486),(1740,8523418197380820164758),(1741,9298140900131283918875),(1742,1982694),(1743,1008925627301560472),(1744,16107069552),(1745,9298212957725321977899),(1746,131956831314032),(1747,133057014972528),(1748,1040450275608486038),(1749,5801308950768048777592174132060182),(1750,8265109735504090431638),(1751,69823878775441777262977166),(1753,8043618171433854951451),(1756,8855401009271242760281),(1760,120408805474463),(1761,927820696128970767),(1763,138553901154425),(1764,15237573604870793191453),(1765,1085468127255675049),(1767,981850695974756381),(1769,279806791223248854758038175773),(1770,981871590654828571),(1772,91277847339953085911261201),(1773,2312459641490674747247342876098591),(1774,118210050850999),(1775,68915671633582329186009230),(1777,86871619936289),(1778,837753100084658209),(1779,8966144560948835704986),(1780,824246153520562321),(1782,8929061869933241573437),(1783,116010759012502),(1784,1008919576832491553),(1785,299615645240530850851462701088),(1786,6789108968389319205000),(1787,8670987648569691291822),(1788,945838393240854617),(1789,126456119541915),(1790,106389641527147222668673053),(1791,73450656270314461604733078),(1792,7600743148397011410975),(1793,1058448729051619482),(1794,1139531116342124698),(1795,1035914782559707169),(1797,104580717454789893650120730),(1798,842260002139545633),(1799,62871558931738411075223692),(1801,777497073694638756173210673178),(1802,131956831871073),(1803,824246153520562329),(1804,126458467917914),(1805,11584848044703789326362),(1806,37783396411922745173434400),(1807,37783396411922195417620512),(1809,8892357580805170086086),(1811,16309305499),(1812,9298253509369194274975),(1813,15705358491),(1814,9298262518767942295737),(1815,133605831139511),(1816,68917073739274662092333259),(1817,71032804631086303169601739),(1818,8302012232500166361208),(1820,70730683838633239379574991),(1824,702645114417717281),(1825,6862891440529069260833),(1826,8855121781696299016225),(1827,112162065580173),(1828,114852565058373786924490781),(1829,601708682971479263127449272524),(1830,74051318551781368211636256),(1831,911196412064095052748571549750),(1832,13356005721448724906026),(1834,8634058125027982229646),(1836,1040432130646196270),(1837,100065759199289),(1839,264946674421302480245042307086),(1840,623994323983066660774645071931),(1842,15704965226),(1843,12765561280206010277919),(1844,126458468417626),(1845,37782879758955350617096239),(1847,1053965468711075873),(1851,8043483061248158343201),(1852,8043492070646436339745),(1854,309517351981630540618521722909),(1857,132503030833198),(1859,309517351981630540618521763869),(1860,309517351501898090115840081937),(1862,264943047090355745753244368913),(1863,29319845682389375690997777),(1867,1008926173902356513)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568065 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x19c46788ded006d 0x240452482ad061e 0x219441488a511fe 0x226408388ef00a2) (w 0x34cc17a40378392 0x219401c85df0ad2 0x9445c806100a2 0x127c1ca88471026)) (q (w 0x72403c803504d2 0x1f0c4668d9d0946 0xc441bd4039803e 0x172077c1d90b0a) (w 0x12cc135826d006e 0x248c25b87cd01de 0x9c43d4810711de 0x9a444c8079108e))) (q (q (w 0x21946ce801f006a 0xe402e403580a2 0xc7c38a4035806a 0x1bac18b836f06da) (w 0x23fc24f838f071a 0x72444c8829114a 0x1843e188cd0946 0xde4098079108e)) (q (w 0x113c397837911bd 0x41c477849d071e 0x1e442380610392 0x1f0c46684a31026) (w 0xdc13887a9087e 0x7c01288b90832 0xd444c8079108e 0x1aea00fc05d1202)))) (q (q (q (w 0x37bc26d402585ee 0xc2c1388cfb03a2 0x12c0ce87cd0f52 0x1fbc4e8816b1456) (w 0x237c27084f70262 0x23bc19f8e1f07c6 0x1e44238899020e 0x7c02888650392)) (q (w 0xd602e88811246 0xde092819d02d5 0xd2427b83e31245 0xe644c810711de) (w 0xc2c50c81d116d9 0x12c0a287cd1246 0x1ea4138812513a2 0x249401c87ef006e))) (q (q (w 0x14443280350cae 0x1e442381c9003e 0x1c6200fc6091132 0x4ec2d8403583de) (w 0xe60e88a18806f 0xe2c3e68bf70616 0x12c4ac837f08ea 0x2b4c1cb8da90a8e)) (q (w 0x108445c89bb13c6 0x248c6f986090832 0x226408388ef1202 0x7c48e84790392) (w 0x22e202ec079108e 0x1d7c30484211b52 0x211c44c810711de 0x7c48e81c900f2))))) (q (q (q (q (w 0x7e491805d0946 0x25741b7831f06d9 0x25740af8c6e80bb 0x7e00f8d9c80f3) (w 0x1fbc086c1231c2d 0x65c0c988130f9a 0x23bc44c801f030e 0x7e0288865020e)) (q (w 0x14608089370125 0x24a083c3bb0201 0x114049c15301ee 0x8ae2108a0c8393) (w 0x105211ec4b70a5d 0x19c13385a11556 0xec4550429b843e 0x27419a431d876e))) (q (q (w 0x284517431f854a 0xe24577432d8266 0xde6206889a8697 0x15ca1bdc42318a5) (w 0x86c501438983b6 0x8bc191438f839e 0xeb472d42398472 0xeb628e8714874b)) (q (w 0xede08c89cf1331 0x1a221ddc17f1289 0x9fc2e9444f84e6 0x12be10d88d088f3) (w 0x137a247c48f02c5 0x1444665450f87a6 0x15a6273852e8a3b 0x5922d8c3c51681)))) (q (q (q (w 0x2cc0a945c192c2 0xba662882e88b8b 0x182e464862910c1 0x34fa29ac2db0a69) (w 0x72c147463380c2 0x1842bf464b838e 0x13422bfc273134e 0x97420a464f89d2)) (q (w 0xd441a681ce84bb 0x19f6727884e8cc3 0x89a345c621044d 0x26b444546c18c52) (w 0x129425387028ddf 0x1bfe25585328df3 0x28f2327c1130c9d 0x7b40048231057a))) (q (q (w 0x59c076836f01d6 0x3b62208a868013 0x7b61d280cb06e1 0xdac13b827b1745) (w 0x5e439e423186da 0x76c6748da6857b 0x1c1670a88ec8883 0xbba383c1db0cb2)) (q (w 0x23f466e8d8d0592 0x173c55b471783aa 0x20440bc82ef05ee 0x24840858329025e) (w 0xd443f688970e0e 0x2a4c6d343298e2e 0x76c38b823f0652 0x76c5de8da68653)))))) (q (q (q (q (q (w 0x86422045cf8652 0x338465244418652 0x34bc44b8c29123e 0x248417b830f059a) (w 0x23742768a110fda 0x7542208d8d0266 0x4bc19487071242 0x2db42e781290fda)) (q (w 0x26004836a8653 0x26ca220c33716c1 0xca417282e70372 0x2842a58aa885cb) (w 0x173e10f8b0f03b6 0xb961728329063e 0xca407186211195 0x232172c2e5123a))) (q (q (w 0xca61f880290092 0x1c1e08182c30151 0x1c1c079809f05a5 0xe742fb829b06ba) (w 0x19c20a83d90cee 0xa6e73c888a81e7 0x3f4169caad0db9 0x30f4081435d811a)) (q (w 0x1c1e4ad821f1582 0x13041ce86d30db9 0x1c1c6238c990a7e 0x2740e780a3012e) (w 0x19c20a8611026a 0x34c0b741358872 0x2b04022835c8e0f 0x20ea1aec43900ce)))) (q (q (q (w 0xd7429f81491c1e 0x73a09ac135039e 0xfd404680fd05a6 0x10e403381348293) (w 0x18440a48ac0826b 0x2320a4c43900ce 0x1ecc240848301e6 0x19c19485210092)) (q (w 0xd5c41d404987e2 0xfc40e785cb0092 0x196409a81490a7e 0x10e403384150c22) (w 0x12614282810512 0x14fc2818329150d 0x3ce21c83cd1582 0xa0407987070091))) (q (q (w 0x26aa024c61100ce 0x34ac30440f380ca 0x10e404680fd0dba 0x131432586150982) (w 0x4d606a86dc81fb 0x1b34510861b13f5 0xaa417a81d104b2 0x3fc0fc83130c12)) (q (w 0x13041138269026a 0xbbc36e41498096 0x4d40a4809901f2 0x147207ccb770f02) (w 0xd6c1b080b30252 0x21456080f9048a 0x192c09e80fd19fe 0x2f8c32d83cf07ea))))) (q (q (q (q (w 0x12432c84c71582 0xa6c37740f981e6 0x17dc30440fd90e6 0xe2c2408677073a) (w 0x14fc1f883d90f66 0x4241238a64826b 0x319401480b3011a 0x196c024840f026a)) (q (w 0x196421c80f90a7e 0x299406a8a2c826b 0x1482084c1090202 0x21408484830166) (w 0x14fc1f88135082a 0x196421c80f90cb6 0x17ec30440f98092 0x126c0848099026b))) (q (q (w 0x1854014808d081e 0x13f4543864b1c8e 0x196c29f850309aa 0x10e407c83cd1582) (w 0x1b7a046c0490cb2 0x185409a40f9867e 0x120c04c809b093a 0x192c29b8109012a)) (q (w 0x152430441098cb6 0xa3c2e381f10ade 0x1f5460784010492 0x42429f84c11582) (w 0x104c20880850102 0x12432c84390cb6 0x5e43f84049811a 0x23630d80819136)))) (q (q (q (w 0x42646e811910fd 0x95209acd831119 0xa1c578414984e6 0x91e19c8bd883e3) (w 0x9260998759145d 0x327a12ac1a718e5 0x494199429b9b22 0x4a40a8412586aa)) (q (w 0xca61878b8085a7 0xcce13482731181 0xd5613f894b1539 0x4d21abc283039d) (w 0x378c3e0880702fe 0xd766dc88ec826b 0x22721cec2670279 0x201a1ecc92104e6))) (q (q (w 0xfc6904483960e 0x331c476403f925a 0x87c2d044c7918a 0x148627385b089ab) (w 0x23cc4568e870fc5 0x27a443a88d311d6 0x1ff461783fc8b63 0x123c5ba4611910e)) (q (w 0x123e4f089410222 0x192e30d86eb102a 0x9ac238c4711609 0x4f40a085130576) (w 0x123c6ab869f0efe 0x219c481882b0222 0x186c3108629102a 0xdb40f582f709da))))))) (q (q (q (q (q (q (w 0x11c236fcab70692 0x144c15d86470476 0x1a7c3bf81430282 0x203447a8111091e) (w 0xdb40f586df1046 0x18943108349156e 0x192c44d84ed0c36 0xac40b241418c36)) (q (w 0xd440cd41438232 0x50430d87f10477 0xa0409e42b18f86 0x11c621284088503) (w 0xea62e883a90069 0x186c31482b110cd 0x42c4a08aa68563 0x205451b87cf0dd6))) (q (q (w 0x377c187826906de 0x76c587826505ee 0x1f7a247c5590a96 0x123c2a4807d0252) (w 0x1f0c153861b090e 0x144e4d087c2891f 0x7640e7834d0fe1 0x1f0c15387408c97)) (q (w 0x1b7e09487f08d3f 0x12c24785130d3e 0x186c36f448f8c36 0xdac1f588148a27) (w 0x2c3c51d82f70186 0x7cc51b81ce87d7 0x22fc325880c8d3f 0xbbc2e780c3027a)))) (q (q (q (w 0x81c1f581d10d3e 0x144c5de8a93066e 0xa9c6948559091e 0x18943e182b1137e) (w 0x17cc0a0863f0c36 0xac602589748283 0x220a1f5c1db186d 0x10520a0c61b0282)) (q (w 0x1ad21f7c41707de 0x1bd41908e670bd2 0x4643548a210042 0x1f7220bc4e71332) (w 0xc4435d8cdb0476 0x31e211dc88705ee 0x138427388ab08b2 0x1f740cd833707c2))) (q (q (w 0x221c25b830b0d76 0x8ec2b58c0687c3 0x334c06e8ca305ea 0x10341f087bb1ab2) (w 0x22b445e88bb103e 0x8ee32b865b054e 0x23846ca846106d5 0xcdc085812f1c1a)) (q (w 0x223c701870906a2 0xc444bf854b19b6 0x35417b8cd5061e 0x249c44d82a7131e) (w 0x365465287f087c3 0x4bc0948e0d0c02 0x1b4c2a487411886 0x263c06a82f719aa))))) (q (q (q (q (w 0x1186493889b054e 0x1182247c61b044d 0x76416683190c36 0xbd417782271a62) (w 0xa9c04e8bb3014a 0x17a61cb8bca8a27 0x89c30d84610f9d 0x1f3a230c6570bd2)) (q (w 0x195c230840d07c2 0x2c647268d3087c3 0x1a409980a513d2 0x297403e8351066e) (w 0x7cc0e782f7111e 0xbbc4bf83290a96 0xa9c0e6863905ea 0x23cc44680d50cae))) (q (q (w 0x11861f087c10cae 0x1f8c58c89e91949 0x4a462481330c02 0x152417b87411886) (w 0x354369863905de 0x223447987c108c2 0xa9c32b831b07c2 0x260c2f4803c87c3)) (q (w 0x1a7c17a446191e2 0x8fc1538c0d1a56 0x2382312cbbd1526 0x18042a787490d9e) (w 0x2ef419b86250c73 0x249c15381cd0a26 0x17a411381970c36 0x89c25685f30cae)))) (q (q (q (w 0x11841f080e70bd2 0x18e619b86388a27 0x189669880a50c49 0x255c3f8802505dd) (w 0x9615386390336 0x9425187690959 0x249c15381cd0c4a 0x144c1bc840d032e)) (q (w 0x195c1f080e708c2 0x1d62012c65b0476 0x1b4c5728d310a92 0x207a0e6c2e7054e) (w 0x1b4c3ac89950942 0x934005423b854e 0x73c11d821d1732 0x7cc45981cd059a))) (q (q (w 0x255a0e6c8b105ce 0x200211dc31f047e 0x261406f898f1c02 0x81c2e7813d04e6) (w 0x221c45b8337063e 0xa9c0e682ef03a2 0x7341778957004a 0x38c40f41cd854e)) (q (w 0x1a1a0e6c1cd1476 0x25e21f0c227011a 0x2a4c11f869f19b6 0x118616481f3054e) (w 0xa9c2fc864d19a9 0x8c2b58e548a27 0x336c2f88a5d12fe 0x118409981f3059a)))))) (q (q (q (q (q (w 0x19344ea838705ea 0xa9c17785590c4a 0x1ac21c87828c73 0x205a325c6d30046) (w 0x59440287d30e8a 0x1ad637586ed1282 0x22740b287450d51 0xdac3fe87db1116)) (q (w 0x41c29f46b58d6a 0x18e402586b502e6 0x25c32e89d508fa 0xd440858133025e) (w 0xcdc230864d0a9e 0xb3466d831905ee 0xbbc0f985590c4a 0x192a083c2a705ea))) (q (q (w 0x18e632e89d5070e 0x59440889ef0ff9 0x1abc31c86591632 0xbdc025825b0da2) (w 0x4f44bf856b144e 0x2e640858133040e 0x33a40cd888f135e 0x17c466d8107177a)) (q (w 0x7442ac8625059a 0xa9c17a82ef03e6 0x144c7138bbc820f 0x41e15382ef020e) (w 0x25b4041837302a5 0xe1430a40838112 0x266c0358083163a 0x173c0ec82230b3a)))) (q (q (q (w 0x25406f80e3161e 0x1cfc11d8cdb063e 0xb4404e82a70c9a 0x255c6a785590c4a) (w 0x10e40354083820e 0x15242ce899b163a 0xdac2f9406b8446 0x1a1a044c9410dd6)) (q (w 0x2bd40b9808902ce 0x1ac6ef80670096 0x185432e8385070e 0x20c17b82e70a9e) (w 0x8ec168864d0e7e 0xc7c04e80df012a 0x156407182270c4a 0x30c4ab83371a9e))) (q (q (w 0x9415381cd020e 0xbd42308bbc804b 0x152a035c2a705de 0x20e5b484591b32) (w 0x1e62044ce051631 0x543ed87fd02ee 0x22740c388f2802b 0x41e25d8e34812b)) (q (w 0x3ba0bbc1231bd1 0x6ac28e40ef851a 0x8ee2768e7c839b 0x36aa024c1ad0091) (w 0x6144f9428d82ba 0x7260d381c8830b 0x5920f2c11903c9 0xb9e02982711296))))) (q (q (q (q (w 0x28a21b9c24d0b91 0xd3c66d4127824e 0x9a42bc435386a6 0x144e0988d1a88c3) (w 0x147649c8beb0825 0x13422a7c1130fc5 0x185c40a44d18dd2 0x15e62d48b3a8ab3)) (q (w 0xff22e4cde510e9 0x222c44688871ada 0x201c11e881487fb 0x17c670388e8847b) (w 0x189619f88931371 0x221231ccd6902a9 0x205c48d88e31bb6 0xc2c441464b917a))) (q (q (w 0x18743da46b58f6e 0x29dc0fe8af08d77 0x22ac08c886e83fb 0x46426946d19002) (w 0x340c6d9816489a7 0x117415585fe8dbf 0x246c1e283b68dd3 0x22f440b88e3110a)) (q (w 0x1c1e64688e28ddf 0x226a384c30b0f81 0x1a14530455b8ab6 0x11f430a46858e72) (w 0x39941e285908e2f 0x17238ccb550d32 0x184062816513ce 0x109a395c6b1051a)))) (q (q (q (w 0x109e10381b905ee 0xf8c39d83450e55 0x1edc6c884e70ad2 0x21bc40e886d10ee) (w 0x9fc3c8472b90e6 0x37d2399c7fd1022 0x69c4a6474581ae 0x1d7e1bf894c8eb3)) (q (w 0x7544fa81f9161d 0x285c17d8b548ee3 0x1dd627388bc85f7 0x1e6e4088061116d) (w 0x1cec4ae836f1429 0x1ece06b80a88f53 0x1c623e1c4b70f71 0x28542a4836b0e96))) (q (q (w 0x221238cc541127e 0x41608287d90692 0xd5a3bac7751155 0x1140ab4357850e) (w 0xde444647cd834e 0x75c143820486f3 0x22340c787a0840b 0x221a0c8c1910fc6)) (q (w 0x21aa3eac8970842 0x10746aa47df820a 0x177a3f7c52f0a66 0x136c27086470b4e) (w 0x2052323c4590766 0x394406c7b10616 0x206617b82ef19a6 0x33a2119c3a70465)))))))) (q (q (q (q (q (q (q (w 0x1ba461b42238446 0x1b2c38f8368874f 0xda63c4878512ba 0x17fa169c0b305a5) (w 0xaa422e85e90a96 0x1e162f48d648e3f 0x1c4a121c2431ac9 0x2a1c00782430e3e)) (q (w 0x19543c1481d9016 0xe0c21984bf0722 0x3592121c243103a 0x13fc27e84bf1c96) (w 0x202c121800f150e 0x1e1400742438d0e 0x2a1c2ac88130d0e 0x90c63a44339016))) (q (q (w 0x5e444844338866 0x1f6232ac80b0fce 0x340443981111a1e 0x1e1652a87dc8223) (w 0x1f3a3eec20f1169 0xd523f3c89b1a4e 0x60c3ca43558306 0x32a442b480b909e)) (q (w 0x2c3c10085709027 0x5e43f6481d83b2 0x19d42e948239022 0x11e621284788ceb) (w 0x906125824119d1 0xdac29882330a5d 0x1a84375872f06da 0x92e19e86a91282)))) (q (q (q (w 0x20a60c9865911e1 0x66647881990f55 0x20ce6ce8c5b1275 0x211e3f8819d0f55) (w 0x2196154809d0da5 0x5ba436c5491c4d 0x21b449d487782e6 0x292c15e48798c12)) (q (w 0x12f424e487b867a 0x5cc575488188a2 0x285c6d6842101fe 0x29dc1018c7b0cb2) (w 0x125c1638099199a 0x17dc2ff82210946 0x38bc22e8c8712de 0x20d445d838d0dd2))) (q (q (w 0x15244828383079e 0x247c00584650786 0xe546418ba6858f 0x22462288b14911f) (w 0x1f3c44d83011739 0x1f040c987b88603 0x62c3f148938f5e 0x2f1418e838a9133)) (q (w 0x1e2e3c58322863b 0x226a452c0d315c1 0x2a2c2d248b18c2e 0x202c3fc459f8b3e) (w 0x27c4641838a9017 0x9c4029805c9173 0x1f3c0bf881480a7 0x231e1e78bc8918b))))) (q (q (q (q (w 0x23265a78943129d 0xdbc1b58269194d 0x212e187884a919b 0x1aa21bc273086d) (w 0x234655480a50142 0x286050809d0a1d 0x7c2ac86170101 0x110c21e838b1102)) (q (w 0x5d458c80dd002a 0x185c00f44438caa 0x13043b480810cab 0x89a46bcb1902ea) (w 0xb2a046c8d7011a 0xa4246fc26904e6 0x80465f4291838e 0x2654250456f8ade))) (q (q (w 0x1fa407188e788ba 0x1fc430c8be110aa 0x1fc23f4c7f1184e 0x28dc08148ef8c2e) (w 0x23de052809b0e7e 0x23dc05480b50e7d 0x269c5008c9e816b 0x185c062830c8e7f)) (q (w 0x1acc0db866d0db6 0x219a186c2af0386 0x216c19f865f0462 0x1bac118c8511036) (w 0x2ac4190804f12ee 0x216c19f8213061a 0x9dc13d88511036 0x134027823084ef)))) (q (q (q (w 0x25dc35786eb02ca 0xcfc13b83230dc6 0xa5c31080d0809b 0x198c18386d70d1a) (w 0x13c157830d0cda 0x25044bb81650642 0x1a943758213041a 0x216c19f804d06da)) (q (w 0x782026c8511036 0x21744df822713c6 0xc8c429804b040e 0x25044bb8a9d02ca) (w 0xcfc173813d0dd6 0x1341b5404f8186 0x52a026c33f009e 0x1b5414b804f8bc2))) (q (q (w 0x834157827b0cd2 0xc8c1908b6706d6 0x1aa44a08a210dd6 0x216c40d804d02c6) (w 0x146c0b1404d867e 0x13619f804d0bda 0x7c48280e10a25 0x187431482270c46)) (q (w 0x83603289e283c3 0xb1a109c62f1105 0x17dc5cb86490cae 0x223c448838b08ba) (w 0x18a4113861d120a 0x24fc311801f0a92 0xcf4180423185aa 0x108c3d581a11136)))))) (q (q (q (q (q (w 0x27844ae872f0a62 0x5cc274864f0e52 0x18741188919078a 0x9de16a81e116aa) (w 0xe9467187210e79 0x19643338b7d1136 0x48c5f08277142e 0x5bc0b9812f1106)) (q (w 0x278c45d81710216 0x241449f8629044e 0x2d5430e82311232 0x89c07082d503c2) (w 0x19645be42778c52 0x2f840c98dfc84f7 0x333c44d8207024a 0x1c3c00e8a630e5e))) (q (q (w 0x2d5445d83c5185a 0x1874118891903c2 0x196450b82770096 0x4bc078412585aa) (w 0x188c00f812500d2 0x2fa2092c2770462 0x5cc03d42c781c2 0x384091845d02d6)) (q (w 0x1c3c010864f0fe2 0x4944418421185a 0xf140258659142e 0x24fc13b82c71176) (w 0x8c448c8629044e 0xb540f08b550c3a 0xbea092c623003e 0x128c0b581730cb2)))) (q (q (q (w 0x8c40708bbb1c4e 0x9dc16388bb0096 0x17340f0861d127e 0x18a411381250a82) (w 0x496311801f05aa 0xb5409286571b11 0x14bc0858b08824b 0x74010872f15aa)) (q (w 0x12841c6840b0e1e 0x1fdc0fa845d0946 0x12c32d8a1701c2 0x9dc16388bb078a) (w 0x89c311801f127e 0x187411889190c52 0x4945be81e116aa 0x1ba444142fb85aa))) (q (q (w 0x298c55e83ff0a82 0x12841c6840b0e1e 0x18c09e80e108ba 0xb1c45d83c50096) (w 0x188c00f893f04ee 0x8c448c8629044e 0x4945be81e116aa 0x187417d891f05aa)) (q (w 0x264c13f8a148603 0x16a418087ab084a 0x4945be82fb123e 0x12c16388bb078a) (w 0x2d54118891904ee 0x187440a893f03c2 0x7c16a8629044e 0x138429c41258c46))))) (q (q (q (q (w 0x2d5455284db14fe 0x1bcc085811913fe 0x18a41138b67009a 0x128c30e890505aa) (w 0x195c5be41e18306 0x1eac44d81e10463 0x187440a82d50512 0x28520f0c26905f6)) (q (w 0x195c5be82779cd6 0x4f448c826905aa 0x1874311801f0a92 0x46402682308603) (w 0x226c22c818316aa 0xc0414481e10f56 0x205416a8629044e 0x7c2a4891905f6))) (q (q (w 0x2c9a0f0c61d0c46 0x24a455284db072a 0x4643f88b5508b2 0x60c026810b021e) (w 0x89c14487ab1136 0x241417d88150c52 0x188c00f85491232 0x195c5be81e10c3a)) (q (w 0x9dc09e404d85aa 0x246432b8b7d009a 0x188c00f82d50a92 0x2932026c2690c3a) (w 0x28520f0c2070bb2 0x195c5be81e105ae 0x9a430e831b05aa 0x9720f0c13d009a)))) (q (q (q (w 0xe5c5e18bf90bba 0x17b419f8b7c8463 0x8c445d8a9d0cae 0x2e340c18b550232) (w 0xa0c3d58ccd1136 0x1340f08289050e 0x7c16a8629044e 0xbec30e88150c46)) (q (w 0x78619f85ec809b 0x253c16f82db13b9 0x46444d833f03c2 0xbec30e881516aa) (w 0x156a118c2d516fa 0x9de30e825d8cb6 0xbec13b86570461 0x116471384da84ef))) (q (q (w 0x7c314822704ee 0x2eb42ef42778c46 0x11541eb85671316 0x2745d98a990942) (w 0x116426c84db0a92 0x18744828629044e 0x8c216bc623003e 0xb5c32d86570ab6)) (q (w 0xbec30e804d04ee 0x38e46418be28463 0x3c1cb841117a2 0x294449b8a9a84ef) (w 0x191a13bc00f04ee 0x19e437a85fb149e 0x1e4c39d87310c02 0x285c5be833f0a5e))))))) (q (q (q (q (q (q (w 0x128c32d86571136 0x9dc22c84e1009a 0x89c30e89050462 0x188c00f82d50c52) (w 0x43c125817a809b 0x2a1c5f08a171136 0x24a406183951656 0xbec40a804d1532)) (q (w 0x138441588a71206 0x1874482823104ee 0x7c16a8629044e 0x43c41e404d8c46) (w 0x2cac50b80c317c2 0x106468e80ed14fa 0x138417d8815009a 0x2414118827708b2))) (q (q (w 0xb5431482270c3a 0xbec12e8623003e 0x13616a893f0c3a 0x24fa076c0c7129d) (w 0x574092417b85aa 0x9760cf8cb48463 0x219a16bc1a31985 0x152c71742df824a)) (q (w 0x385447842fb9b3a 0x3092180c6590cae 0xd8c35b430d8952 0x24e0d3809286c7) (w 0x136c1e184e11679 0x2f9c26c43d789be 0x1dec4a083c30e5e 0xf5e1eb810b02ca)))) (q (q (q (w 0x1b4a17fc2ff06c5 0x19bc25843638586 0x12a61c98b028823 0x33da216c42d12b1) (w 0x235c3084513848a 0x144c197451b8ffa 0x144e0ed826119de 0xaa436980e31add)) (q (w 0x2a0a29cc831141e 0xc62112c22501aa 0x17ea2b3c225146e 0x44c3ed45cd94de) (w 0x17764a987ce8bb3 0x1eea2f6c6170f9d 0x17b400f86bb0bd2 0x2e5a2f6c7cf0bba))) (q (q (w 0x18fc4c388350926 0x177425d84bf0f8a 0x19643e845dd8cb6 0x2cb433a45dd8bba) (w 0x16a4212827f06d2 0x25741b286408bef 0x18c4321878906d2 0x4f46368d5686cb)) (q (w 0x18461348273005a 0x190c378862d1845 0x18441b489d30c5b 0x16a430e87b506ca) (w 0xd963db833f0f92 0x1ebc2fb878d008a 0x1f3c3db833f1292 0x17de3e483c50b52))))) (q (q (q (q (w 0x17ec66d84931039 0x20bc1a8834d15ca 0x7c3da82a70336 0x124e3e786170c3a) (w 0x1dfc2258325003d 0xd247248b570c2e 0x124c3d7432589da 0x29fc25f85f7064a)) (q (w 0x17b43e784bb0f8a 0x1f2c3dc853d0a76 0x1f2432c87d10cb6 0x291409e43258bba) (w 0x1f3c5ac86548927 0x17de19287bf0a6e 0x1e343da8d3106c9 0x11e4321861d0c02))) (q (q (w 0x16444fb875b0efe 0xf0c1fa8b370a82 0x185c00f8bff08b2 0x1efc2fb87e90692) (w 0x1f443e585a9064a 0x196c29b853d0f72 0x29fc25f86590a76 0x1f243e784bb0f8a)) (q (w 0x1f3c4a985ed0bba 0xd961498cee864b 0x261c30e87690f69 0x18b2192c3250f9e) (w 0xef21b4c36d06d2 0x7a1fac0550b12 0x18a43de453d9872 0x138c27282b28b13)))) (q (q (q (w 0x1ed462c85888b23 0x224c6c28173196a 0x1140fd45898f82 0x7a0fdc43107de) (w 0x22e437e43ef96d2 0x16262c487b88bbb 0x22ea2f6c603003d 0x47a2fbc7ab00aa)) (q (w 0x23b4456892b1a0a 0x4f426388eb0f42 0x180e39d851e823f 0x32c308c0c70649) (w 0x140628084da8c5b 0x342a2ffc5ff003d 0x946ce46118c22 0x18be2b08403127e))) (q (q (w 0x24445d986d31381 0x18be04e80a30c5e 0x52a318c8c51135 0x76c5b746479726) (w 0x191c54986091b3a 0x20ca317c62f0c8f 0x192649f893b01c6 0x76c4328b6f0c11)) (q (w 0x20ba327c62f0c92 0x199e326865588fa 0x28c3c0849d0bf6 0x52c4e0845d013a) (w 0x87c323c6470c9e 0x1ac3698d9c8c9f 0xb7c09782a501be 0x117c30442df82ba)))))) (q (q (q (q (q (w 0x193c0998a2f08b6 0xb7c039806c8ceb 0x1a965c9801e8d1b 0x4043ac80d51381) (w 0x20ec0ab46af8166 0x9c014807f0cc2 0x2cc0e68ac10d5e 0x226c04088c50252)) (q (w 0x5cc16f8815120a 0x1a343d582df0ab6 0x18245b7814a8103 0x55e62d801e8297) (w 0x12441c68457119d 0x2b40b3840b0186 0x333c3a987510d62 0x97c0a583a70a82))) (q (q (w 0x2043238649040e 0x22ec33a88e1078a 0x205432789190096 0x199c4ab408185be) (w 0x117424d84a10bf6 0x3542b340ad8556 0x1ffc432881d1aae 0x193c05689c11276)) (q (w 0x204317825f0296 0x2b40128848815b 0x18bc12f84030296 0x193441740818102) (w 0x17e43bb8485015b 0x1ff20a5c2ab1c4e 0x14fa16fca15011a 0x1c4c12184c10886)))) (q (q (q (w 0x1fa2121c1730d0e 0x2c640ba824302f2 0xf8446b8a14874f 0x2c640ba8243074e) (w 0xe9e730886a8487 0xf863c8817f0f19 0xf840ca81830f61 0x46419f832087c3)) (q (w 0xa0e1418cd08817 0x7a22bc33f082d 0x322c40a400b8016 0x116622c801e8937) (w 0x7a14ec29d003d 0x184c00f42a38546 0x17e62fc801e8acf 0x7a2fdc5fb003d))) (q (q (w 0xaac00f45498a92 0x151e2f085468557 0x7a2fac5f5003d 0x114400f43c18782) (w 0x117e22f801e88a3 0x7a22ec45d003d 0xaa400f42a7854e 0x1826538801e8553)) (q (w 0x7a2a6c5e10a99 0x2b5c00f46139476 0x191e5cb801e8c5f 0x7a2e1c5c3003d) (w 0x259400f46499762 0x198659c801e8c9f 0x7a333c777003d 0x24a400f446588ca))))) (q (q (q (q (w 0x1a365df801e8ceb 0x7a359c769003d 0x2c3400f41df83be 0x1b5641a801e8d77) (w 0x7a36dcb59003d 0x121400f470f957e 0x1c86614801e890b 0x7a394cc35003d)) (q (w 0x328c00f475999aa 0x1b9e373801e8ed3 0x7a3bbcae5003d 0x2c3c00f478d99d2) (w 0x1ede66b801e8f5f 0x7a3ddcd31003d 0xa6400f47bd9346 0x1f165cc801e8533))) (q (q (w 0x7a3e4ca99003d 0x346c00f43b38766 0xa86150801e8fff 0x7a418cc0d003d) (w 0xdd400f471d8e3a 0x1b3e367801e86eb 0x350a419c5e11b39 0x38a400f45e18bc2)) (q (w 0x223e717801e906b 0x7a449cb9b003d 0x33b400f460f8c1e 0x233e6ff801e918b) (w 0x7a46bcde7003d 0x3c00f48f79c4e 0xb86170801e801f 0x7a47dc96f003d)))) (q (q (q (w 0x2ffc00f445588aa 0x66e0cd801e91fb 0x7a47fce4b003d 0x3c400f49019776) (w 0x24164b3801e81e3 0x7a487ca93003d 0x173c00f40238046 0x244661d801e8b9f)) (q (w 0x7a48bcbbd003d 0x1ac00f4025804a 0x20e041801e80d7 0x7a48ec9b5003d) (w 0x207400f45e98bd2 0x1bf637e801e903b 0x7a111c223003d 0x1c7c00f47198e32))) (q (q (w 0x1ba6374801e8e3f 0x7a120c241003d 0x189400f47718ee2 0x9de13b801e8c4b) (w 0x7a436c86d003d 0x22e400f48e791ce 0xb1e163801e9173 0x7a448c891003d)) (q (w 0x219400f48819102 0x2346468801e90cb 0x7a491ccb9003d 0x173400f46538ca6) (w 0x17762ee801e8b9b 0x7a0a5c14b003d 0x209443f401f8486 0x209603489e28487))))))))) (q (q (q (q (q (q (q (q (w 0x24961a9864d0bf1 0x382a494cdcf11e1 0x1164517492b8896 0x53416780c0925f) (w 0x127405480f508fe 0x2fd4155848508ba 0x97c19a40a981c2 0x5c400182a516da)) (q (w 0x306097823101c2 0x3d6098845b1615 0x1cea0a6cb7f0e59 0x286c297826908e6) (w 0x2e605c8158859f 0x2254443823b0fb5 0x8ee22584d282b3 0x1fc427480af1379))) (q (q (w 0x240c41588f11136 0x175c3f840af9106 0x185c470447391e2 0xea61d485d288ff) (w 0x218a396c42115d5 0xe0c6cf49318c46 0x25c42558ac89273 0x5a606981688957)) (q (w 0xc4a2c55d109d 0xc32c89449293 0x213c0bc852a928b 0x14ec6b1494b8fae) (w 0x31642ae495398d2 0x252c0b984c1109e 0x258605185fa92b7 0x256c4e04965814a)))) (q (q (q (w 0x259e634853e92b7 0x256c0b986af1295 0x56c41789648d5f 0x3dc0278093098a) (w 0x1fc4a4883b0a7e 0x5cc42e8087010a 0x1abc014894b128a 0x216164831280ff)) (q (w 0x23c29d809d0205 0x2942fd409382e6 0x13c16882c50627 0x214049824512fa) (w 0x1abc03f8027028e 0x3dc4b340859296 0x24e014883b017e 0x1140458ac10a7d))) (q (q (w 0x54a045c0291076 0x24c045815b010a 0x252c0b9885d1076 0x5a2042c6af0052) (w 0x5cc427855d0246 0x1fe042807f1296 0x1fe03f80031015 0x14aa042c2930bf5)) (q (w 0x1fc3da884f02fe 0x213c1d280088127 0x213c1d28b4e8013 0x15c72f40bf8126) (w 0x344c5ca811a81ef 0x218c36a842504fe 0x51e429809310ba 0x5a64e0804f001d))))) (q (q (q (q (w 0xfd64a0801d07e9 0x42c08c836710ad 0x1316281800e86cf 0x157649f8bd11381) (w 0xd9c52b46af8dba 0x14dc53f84bb1b5e 0x24fc4e0894117a2 0x217435780bf0dd6)) (q (w 0x213400187f90126 0x85a1b3c65910d2 0xc8c3ae8297037a 0x1bac4bb89f70816) (w 0x151406880e7017e 0x1d0c36386d70d1e 0x214440d866d000e 0x26fc08c884f067e))) (q (q (w 0x17c32d88630c32 0x1ce44cc894f00b6 0x13c00187f90126 0xd9c4298867109a) (w 0x6f628186da800f 0x1e0038857009e 0x254c103808711bd 0x9fc13c879505fe)) (q (w 0x130432d853f10c6 0x6a44df8227098a 0x2d9c05f82f70612 0x250451086eb169e) (w 0x216c42780070d52 0x219c027809310ba 0x1e01d884d06ce 0xeb201dc50302d1)))) (q (q (q (w 0xf0c22c84070196 0x51a10bcce718f2 0x11c425f8857071a 0x741fa821710be) (w 0x1a2437584c50aee 0x24c1d2811b03da 0x9fc4338007009e 0x1fe402a8403109e)) (q (w 0x196c43184250006 0x119437e8cae8237 0x15dc2d3886110be 0x1d6c33e847914e6) (w 0x24c26083f50a7e 0x21a402780030ff2 0x9fc03988670cb2 0x218c2128403109e))) (q (q (w 0x270408d81a90cb6 0x353201dc4030076 0x16a41b440738a92 0xb8419b807310c2) (w 0x196443388690126 0x213c13f804f000e 0x218208dc65b10c6 0x25642a083c3157a)) (q (w 0x14ec53f856d0582 0x1d4c4e0884917a2 0x217c08d882d00a6 0x216c01d88530c32) (w 0x24c42e88511036 0x213c43480030ff2 0x196432d886710c6 0x4a471980f08077)))))) (q (q (q (q (q (w 0x270421c855d0582 0x1af400b81d281e3 0x18d433483711432 0x17441378345068e) (w 0x214402e876506d2 0x206c049827310b6 0x21842a4814a8237 0x23920a3c8630b52)) (q (w 0x2174128811b01e2 0x218c42780030ff2 0x51c01d879510ce 0x196c32c886910be) (w 0xcca078c04f000e 0xcdc401836903ae 0x218c42788690126 0x1c32c865b10ce))) (q (q (w 0x196c434814705c2 0x46e02780070cb2 0x1c6441786770749 0x52c22e85fb066e) (w 0xaac26282e10db6 0x3c4416811b00ce 0x21a404989c1028e 0x13c00386590cb6)) (q (w 0x186442f803b0f2a 0x1346bf400790ce 0x226c41487f08077 0x3c60cc889a809b) (w 0x21ac3ec819310e9 0x51e2ec888a8237 0x23820ccc54f11a5 0x156a0f6c7f10226)))) (q (q (q (w 0x65c44c42178c36 0x65c65e888c832f 0x63c3f841978b12 0x1404044418f8f56) (w 0x23dc04f87fe8113 0xa5e42e826f87de 0x12c4728a451059 0xf4442980830efa)) (q (w 0xec423e838b079a 0x12843e485fb071a 0x4c404e80a30ff2 0x136c1e1810b0d9e) (w 0x116442e809311fa 0xc84300808485ff 0x24c42683430f26 0x142c28487d710d2))) (q (q (w 0x1fe40b180c314f6 0x1ac422c810b0006 0x2164297873b0cf2 0x128c049885d1426) (w 0x21a2042c2ff09c2 0x2b3c3eb850d017e 0x30c1bf852b0126 0x213404287ff154a)) (q (w 0x1cec358895d08b2 0x217450988590a5e 0xbfc27084a30126 0x59c0198008810b) (w 0xdfc06187b502c6 0x216c26b83f10ffe 0x1ac44ae88511036 0x2164297873b0d2e))))) (q (q (q (q (w 0x128c049885d1426 0xc3fc82ff09c2 0x152a004c0850d76 0xa5c22c8b470142) (w 0x24fa019c0090f92 0x213a042c2970a92 0x21341a1886707c6 0x2cac3eb84e10126)) (q (w 0x8dc4348a8710b2 0x19d414b854b072a 0x21417f885d0012 0x243e48085065a) (w 0x42c56540098066 0x7448484088067 0x28664b81ce810b 0x238205fc7f711e1))) (q (q (w 0x29e444e4297878a 0x13045c74105820a 0x247405389ea85ff 0x42c58b430993ae) (w 0xcce57e8814865b 0x1f7a1a1ce1309f1 0x254444d4105820a 0xeb6314800286cf)) (q (w 0x89a1d8cafd10cd 0x12f44c643ad875a 0x17ea1fac309092e 0xc241c54409905e) (w 0xdfe184837e8717 0x2c211bc309046d 0xc2453f40b18612 0x125e184898c88f3)))) (q (q (q (w 0x73a25fc3090c8d 0xc2449b41cf8612 0x135e1848b2a898b 0x2c2a280c30913c5) (w 0xc2463445098612 0x58618481608a6f 0x337229dc30914a1 0xc2453d454f8612)) (q (w 0x15de18487fe8abb 0x2f3a2c4c3091b5d 0xc2471145d18612 0x18d618488ce8bb3) (w 0x235a323c30914d1 0xc2458d467d8612 0x1a3e1848e308d13 0x2a1a34bc30911fd))) (q (q (w 0xc2466c46af8612 0x1b1e184883a8d77 0x10fa1c7c309071d 0xc24028443f8612) (w 0x126184804880a3 0x25b236ac3091ae5 0xc244ef46d78612 0x1a7e184869e8e33)) (q (w 0xd5a28ec3090a39 0xc2413b43578612 0x1d0e18488b884ef 0xc72106c3090419) (w 0xc242ee431d8612 0x145618485148bbb 0x3d23ecc3091049 0xc2404540f58612))))))) (q (q (q (q (q (q (w 0x1d7e184875e8117 0x284a137c30904dd 0xc2405047df8612 0xc26519836a8143) (w 0x1d0a3fbc617114d 0x17723ffc549168a 0x161c373838b0902 0x37da240c5490c92)) (q (w 0x15245fe45878a92 0x267c0fe81ce8bbb 0x1524039821f0542 0x7f6216847880e7) (w 0x2c5a150c61d114d 0x18644514649867a 0x200e2a488928dcf 0x2d92405c72f0a5d))) (q (q (w 0x209638f80e311ce 0x394414c1310aed 0x19fe2dd867e905b 0x19fc2d28dcb19b5) (w 0x19fe30d889e8b4b 0x214241dc28704c9 0x229c33f82a101c6 0x1b9c150885111ce)) (q (w 0xa86453867f114e 0xa8233fc0e30a01 0xcf42ed42a18fee 0x2f4426282c08bb7) (w 0xdbc2308166898b 0x125a230c95d0d62 0x125e1cb8bd10976 0x1052358c1331c05)))) (q (q (q (w 0xf5441c85a104be 0xe0c1c2870f0d1a 0x196c32c858b06be 0x2fb429e864f03ee) (w 0x19643b441f78a92 0x234411082a90396 0x14f40fb81db0a92 0xd7e15486668397)) (q (w 0xfcc2dc88390d19 0x7dc1af81cb0016 0xf520e5c5490c9e 0xfcc1ba838b0726) (w 0x32120fbc1cb0a92 0x172c6758263038a 0xaa41ea840f0cb6 0x72c1f983750016))) (q (q (w 0x15240fb8667070a 0xf3c1c541f78cb2 0x11741cc435f8726 0x2d0c1c18375897e) (w 0x19640e5854906be 0x28453b435f88ca 0xa8c6438221039e 0x196c20782ab0552)) (q (w 0xe141c386671686 0x72c2a4846506be 0x196c38740a183ee 0x166c32c83870443) (w 0x72a1afc1f70142 0x72e1af865906ea 0x166c32c83830441 0x1852110c1f70142))))) (q (q (q (q (w 0x23440ee8375838e 0xe2c32c825f118e 0x72c28e85490d1a 0x7dc050859b0442) (w 0xdd465f40a186be 0x72c5a280a10d1a 0x19641af82210716 0x45c0b240a18a92)) (q (w 0xa84672411780b6 0x7760eb883a8397 0x134428d81730571 0x223427487d51ba6) (w 0xf1432b8659112e 0x227426581470fb6 0x100c2c6820f02b2 0x285444d861b044e))) (q (q (w 0xb4122828e828f 0x714094835a805b 0xe0c128802d038e 0x196c32c81ab008a) (w 0x56602281ab16ee 0x14fa0d5c2e510fd 0x5fc44e41f78a6e 0x37e41c6872c8443)) (q (w 0xf4c30442458942 0x2de22980b684bf 0x157211ec23d0f61 0x58a147c51908ee) (w 0x5f43fe42b9956a 0x5f61f087b90f32 0x31821afc0e30bd5 0xdd606f812302ee)))) (q (q (q (w 0x11e2110c221102d 0xf5622c86fd1662 0x15243e48adf0e85 0xe2c3a18bb687c3) (w 0x11de22e849c881f 0x321c66281d7039d 0x195c64344d18cae 0x1cb434c45198706)) (q (w 0x3fc0b98a171b12 0x73c2c282030402 0xe3426889110a32 0x17fc25082a30132) (w 0x128c22e86e9111e 0xf0c1e784771272 0xe0c1f985bd08ca 0x170c1f0840f0142))) (q (q (w 0x224425f40ff8a92 0x3fc100c54908ba 0x80e38a848a81ff 0x40a1f0ca1d14e9) (w 0x13040d4894d03fe 0xb6c15c41a98166 0x188c4368d7910f6 0x1fb443f88110216)) (q (w 0x225c41181330486 0x21ea0ffc12b0262 0x42c4368d790ef2 0x21fc40880a3013a) (w 0x4c444b81330fda 0x4f40ff88630256 0x94454741ff9b42 0xf4c03b88b685b7)))))) (q (q (q (q (q (w 0x98c25786a30f4e 0x1bac4a0841f0096 0x7cc0e782bd0436 0xbbc17a82f7059a) (w 0x152c2fd8dfb112e 0x28c04e810b1126 0x4cc43f8811014a 0x4c444b88230fda)) (q (w 0x306c486861f0256 0x7fc3698d8880ef 0x1de03b80a3013a 0x7fe03b867d1365) (w 0x232c22d80e30a11 0x1dc43181ff0c42 0x369433e41ff9b0e 0x1de03b8c111836))) (q (q (w 0xdb41b581eb0d6d 0x1da10dc95d0cf2 0x1b4c70a407783fe 0x98e118886283ff) (w 0x3ec5c18ddd0485 0x26a43f688970946 0x36a470a42bd80ee 0x291c4d988ed057a)) (q (w 0x6840698897042a 0x98c16b8e170a46 0x44c1498a94857b 0x6ac0ff873b0486) (w 0x131c037853105ca 0x23b43f689a9057a 0x385c0b981a102e2 0x2374131852305ae)))) (q (q (q (w 0x30720d5c0d300ee 0x21fc4d481931bf2 0x247c12188970fda 0x23b417f89b2857b) (w 0x2940978123057a 0x34c03b81ab0216 0x76c49140d384c6 0x98e07080fe8357)) (q (w 0x6364d4818d0a5d 0x369215ec19d02d9 0xbdc01c42d78fb2 0x3914523804b0073) (w 0x8342808b231bde 0xb5c09e8da515a6 0xb5e0698931112e 0x17ec2c6862f1a45))) (q (q (w 0x240433082a90e3e 0x5cc62c43f388ba 0x2b4c1f98c1a881f 0xb5e4d982d708ba) (w 0xd76476835d0319 0xb5c06f80e11ab9 0x37c0d5815685af 0x11de6f7807a88cb)) (q (w 0x12c2328da503b6 0x48c45b89d106ea 0x5cc118886301be 0x6740cf84c711da) (w 0x291c1b7446585ae 0x19840d5895d05ee 0x304437f86210e76 0x23b426384651196))))) (q (q (q (q (w 0x1f2c0b9819d033e 0x218c44b82d701a6 0x8c44318cb50462 0x6345b985d6833b) (w 0x1fb446e88ed06ba 0x4f452381ba831b 0x186407f81ab122a 0x247c49a8da10616)) (q (w 0xc6c12182d5104e 0x67406f87cb112e 0x294a1aec2a101a6 0x6ac050813d1af2) (w 0xd744658c110c42 0x63416b88b70f4e 0x90c5a4872713fe 0x225c0c581130636))) (q (q (w 0x37c46e87cb0fda 0xb5e03b80d3033a 0x290448a8da110d9 0x7441b586eb12d6) (w 0x4f4548804b05ee 0x148c0b78cc11882 0x63416b81a51992 0x62c5a4872713fe)) (q (w 0x1f2c06f88970486 0x1fb4089831b01a6 0x362403b88dd033a 0x26cc6d080a881a7) (w 0x2a6069887f025e 0x2f72069c4c10939 0x23a0c6c7871286 0x10e402480910116)))) (q (q (q (w 0x231471685fa8093 0x1964154845d0d66 0x22e6c388631366 0xcdc19f819b10fd) (w 0x3684045408f912e 0xac1da846c8117 0x26ca015c94d0352 0x1b4c09e879b0a02)) (q (w 0x25040b2804b126a 0xbbc17b836b0dd6 0x204444b81870552 0x35404588ed0152) (w 0x22dc6ed89148123 0x1dc46e85e901fe 0x204444b818705aa 0x67604588ed0152))) (q (q (w 0x2c7a16bc18719f1 0x23e44b8921011e 0x7fc70a819d0279 0x23b40cd887f1366) (w 0xcdc06a82a90116 0x239c4d9419d8122 0x1a9c5b682e5151a 0x354048819d0486)) (q (w 0x24840478d508123 0x38c48f8dad0c1e 0xaa403b88dd08ba 0x2a44088897030e) (w 0x26cc048808b11da 0x35c24e408f9b12 0x676150870a8123 0x19ba0ffc2a10cd9)))))))) (q (q (q (q (q (q (q (w 0xa8427d42438542 0xe06150838086bb 0xaca1dac2a10e01 0xa8438142b38542) (w 0x11b6150865e88cb 0xafa245c2a10cc5 0xa840dd42bf8542 0x12be1508d468377)) (q (w 0x15ea1e4c2a10791 0xa841a044bf8542 0x8d615082348683 0x172268c2a1178d) (w 0xa84258405d8542 0x12e615084b88963 0x8ca27dc2a10df1 0xa843f742338542))) (q (q (w 0x92e150824a8a13 0x1642029c2a100a5 0xa8420845198542 0x1046094890e8543) (w 0x146e44b830b123d 0x30c4ab84411259 0xdac605806a8883 0x4fc297451d8882)) (q (w 0x250434a872f01d6 0x31c1dd8bab0d56 0x204209fc18705fa 0x15446c08187028a) (w 0x20420a2c8ed112e 0x24543cd89a91b2e 0x4f40858129025e 0x24d4172806b01fe)))) (q (q (q (w 0x1dc46e88b71b12 0x1de045814511da 0x51620180251b11 0x146c28e407780ee) (w 0x20443cd833702fe 0x3944ab813d0f96 0x22dc6c482e501ba 0x1de44b8077028a)) (q (w 0xea088c15d0221 0x38c473403b85aa 0x2360ae808c828b 0x12aa172c15d0c59) (w 0x43c17341818302 0x2154343879d09f2 0x12ae311809285cf 0x1eb228dc45909b5))) (q (q (w 0xe7c0c186c703ee 0x8843e884c1113a 0xe1c1c1881702e6 0xe2a04ac817012a) (w 0x127404d82550cee 0x1f441bf8817073e 0x227204ac0950442 0x205c04a87ad0306)) (q (w 0x112c22c86ee812b 0x1c1c6cd877c8443 0x301408585c0873f 0x14f6220889c8a3b) (w 0x1a046ba808311c5 0x184c03581290fe6 0x244c2a4891b0a7a 0xbdc3ac89270c32))))) (q (q (q (q (w 0x22140128061054e 0x22fc103831e8a7b 0x1ef43d780c303a2 0x221401280610a7a) (w 0x1ef406e87d08a7b 0x147417b830b0d02 0x23cc32d83d9124e 0x18444e82a70a7a)) (q (w 0x66a1ecc885004a 0xc3c1888467047e 0x7c3e884110d4e 0x5fe44e815d02fe) (w 0x1d6449385491b8d 0x1a040f98b6e847f 0x147611182c908ce 0x1aa29ec0df0da5))) (q (q (w 0x2a0c06c8551825e 0x152c153853d0a3a 0xf6409e451d8eb2 0xf6410c851287b3) (w 0x205c3ac854b054e 0x1a0229ec8850a3a 0x152c15381db0372 0x184c22080248abb)) (q (w 0x88c164846703e6 0x205c29e855d027a 0x1d6417b889d0a3a 0x88e442823f110a) (w 0xbba11fc31b07b1 0xc7a1ecc2a712ae 0x8fc15382ef0b9e 0x205a111c31b0446)))) (q (q (q (w 0x205c06f82230aa2 0x37c03542238446 0x4bc111817f102e 0x5fe111817f102e) (w 0x16ac2c083b50e8d 0x7be2ea85d303de 0x88e0f5822917bd 0x8fe06f83f302ad)) (q (w 0x297a18fc3c71509 0x61c3fd43c787a6 0x24e418e43f390d6 0x38407a431d97a2) (w 0x816102813c81eb 0x327c15b83ab0069 0x1bac397836d06de 0xd8e1b18be48883))) (q (q (w 0xfb208ec0c30239 0xaec51981c301d2 0x1aa437a89410dd6 0x257c2fe40e982ce) (w 0x222c08c886a8387 0x17c2458d4a88cf 0x45e08b8999129e 0x17ea28ec6170ab5)) (q (w 0x1f02161c2cd0586 0x185c44142cd864a 0x154606b87c88a7b 0xfd628083f517a1) (w 0x1e822aec45d12c1 0x6243ed457b8f3e 0x21d20c4ce410f32 0x187404943f387e6)))))) (q (q (q (q (q (w 0x99c0fc86d48b03 0x22404a426584ca 0x4d406b845b0256 0xa43af40899632) (w 0x18e204ac50b09ae 0x1ecc04a8155058a 0x4d40b980b308b6 0x4ac31f89c71632)) (q (w 0x242044cb190112 0x25622d81750982 0x116c04a850316a5 0x5cc00240898112) (w 0x64c3f840058112 0x17fa044c6171162 0x24a04acc410ad6 0x128404a812b8462))) (q (q (w 0x5cc032808902ae 0x28c0cb80db0322 0x51c44a4089814a 0x5cc044816e84cf) (w 0x21da044c19701b6 0x25450b42c581b6 0x29405181570942 0x22416280651ab6)) (q (w 0x65c06d819102e6 0x224661812a8113 0x226207819702e6 0xbfa095c1890649) (w 0x4ac06dc0db0b66 0x4ae044840f02e6 0x127206dc17301b5 0xb160b980e10b66)))) (q (q (q (w 0x55c43580231cc1 0x1fa40c580a50146 0x196423c8a8102b2 0x4f4192800f0cb6) (w 0x36c16280e11992 0x1fa40c588b08047 0xc94011817318b2 0x8e0b980f301b6)) (q (w 0x11e429b80e10ce5 0x2240028023087a 0x110c25540238256 0x4e2044c023003e) (w 0x28e21e853708f2 0x2ec04e85670c71 0x114424e809f0bf6 0x3c29b84790cb2))) (q (q (w 0x22421e800502e6 0x22605180930c46 0x35c4a681a91921 0x5f400a84c102e6) (w 0x1712044c0230112 0x512051c3f707f6 0xebc1cd855b0c2e 0x28a05dc0230112)) (q (w 0x16042ad40a3814a 0x2ee01180890176 0x2c640b980a30941 0x1602051c13506fe) (w 0x156c05d80a301ba 0x28e0118089026a 0x2ec05180d7093d 0x2260118089026a))))) (q (q (q (q (w 0x220406e817b0125 0x10c41bf8bd10dae 0x22401189c7026a 0xdfc5e885f10c3e) (w 0x22409a89c70862 0x37444040a38046 0x1e8c313861f00fe 0x2c42608bd10306)) (q (w 0x22421c802302fa 0x13045e88d650146 0x224011843902fa 0x13045e889b70146) (w 0x224051843902fa 0xe445d2407f8046 0x14fc363808994da 0x271c00a84c10147))) (q (q (w 0x23ba058c17302fa 0x7c05dc2df02f2 0x14fc04484330d8e 0x226011807f02e6) (w 0x24ca06dc0670279 0x24ca044c0230112 0x22601180890982 0xb40e381c506b5)) (q (w 0x1140fd8b7700ce 0x28a016c3830a22 0x196432d802d08f2 0x2c4044813502ea) (w 0x22603f802302e6 0x55c5bb882f1061 0x14fc25d8479008a 0x19640448005001e)))) (q (q (q (w 0x5f40ba817300fe 0x28e4198023026a 0x14fa058c0231265 0x20cc00780b10982) (w 0x140b980890146 0x294665408980fe 0x2cc33b849d0716 0x147400740a381ae)) (q (w 0x1b1c1c583f1098a 0x22433b8023000a 0x3ce26182548163 0x296c09e88650b01) (w 0xf6c1e284010b4e 0x3a5c085886d1cde 0xfcc2ad86171be2 0x56c2608bb3066e))) (q (q (w 0x2c402280a302a6 0x140b980f30716 0x19dc06b807f0046 0xaa051c0b30112) (w 0x5cc05189c70982 0x10ca051c0d70046 0x2ba43f4853f02f2 0x28c58c82df0982)) (q (w 0x22403f802302e6 0x145405d84328147 0x5cc29f800f15d2 0x2f4403f8023000a) (w 0x9342e340b18112 0x185c05083db0802 0x11432d802d16ee 0x2c423c86310d76))))))) (q (q (w 0x4d40ba817d0cb2 0x8c03f80890146 0x542002c173000a 0xb4a011c0bd069a) (w 0x140b9804306a2 0xb64e38b19026a 0x9c3a281f900a1 0x2cc0118153039e)) (q (w 0x140b9812901ae 0xb44e38b19026a 0x73c14f80b68047 0x2cc12a80270716) (w 0xdfc3af812901ae 0x271c0168023008a 0x140b981351632 0x47))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,12215115830),(2,14429929505),(3,123707273224246),(4,986406528108871734),(5,1062978720179241074),(6,15436529779),(7,995415378846400626),(9,747804643539490373091471999016),(10,86871888756769),(13,309514329630133965006056054801),(14,3383631),(15,86871888511009),(16,3416411),(17,123159732011041),(18,102816619053134),(21,557138307605500927637458174096),(23,623989486508630527713980334112),(24,309519165923712737481087778833),(25,46849454574777929994330126),(26,297137347494716231541116469282),(27,411078048925822023393198867443441444667426),(28,55918980662457585532928014),(29,16174759991),(30,15034138720),(31,23879015370789649801011222),(32,24181431293125797785845777),(36,68009715026031669142495374),(38,139098690879521),(39,1491059),(41,1072086299564918101250582765585),(46,8782530966035846037480816169443342),(53,842273745968218226),(57,8855495628299160641650),(58,1085494517078286505),(59,1080982120619196528),(60,1072111387911702669827462397966),(61,532377691032703401500782886926),(62,1058448728716075162),(64,102816082419832),(65,70730241089731879131857010),(66,8377382952218088548518203918508046),(69,16107970672),(70,100615783194655),(71,131949046661146),(72,118761685926041),(73,12214255649),(74,571991774098003852970551402610),(80,1058472921126355058),(84,16107430000),(85,14508844018487257410486286),(86,16443408573),(87,554653358406387076397378699296),(90,5111702066741042059649330885894294),(92,8117414168678488031372),(95,1135030266030391389),(96,118210050777247),(101,963870386419859479),(105,1013428127752462486),(109,113809185431598),(116,4561052310175672571901300630257953891300851726),(118,86441553675610017862246425),(119,8892371075658583056529),(120,123154966970401),(122,127008291610783),(123,264946674421302480245042307089),(124,309517350985362228406894411790),(126,96722109187342873920225336),(127,1058472920454709362),(130,138550948626493),(131,1013429227600052344),(132,8855419042361449373723),(134,100615985537177),(136,981886983817388059),(139,47521746761534239977301491585189666840),(141,1008908581581832225),(142,57127316186261854995341326),(143,4868357728522676066388554661232682),(146,450590),(147,986375740105891990),(154,123155906756641),(155,63774416067403188022100000),(157,11142090152090762821673),(158,1425454),(159,240186966387719739778397323289),(160,5829734127279257632800),(161,2312459641489936854962547059843086),(162,127008022913138),(163,47152054978073312753049647),(164,11142342363015744405542),(165,15168135282),(166,37782326473739374294351901),(167,4685689757393953241241532473016346),(171,1035946125620854898),(175,3547439),(176,1013431426891784399),(180,121510666289334),(182,788217906391629969),(186,86871888822305),(187,100615985537169),(190,86871620321313),(191,1135009922716500082),(192,29319661219454987001913369),(194,3579082724898160984081),(196,702645114417455129),(198,299607786041985620508739362830),(199,702640714760593441),(200,123155772473377),(203,123155772538913),(204,8265123215508995792923),(205,846779546565058674),(206,32342455257719094366240774),(213,1040432130981879922),(219,34458075451054643992690728),(220,118209782366374),(221,155186539809358292502740654338078587346978),(222,123709756252274),(223,3481903),(224,2842939),(225,8194665463790764357961313002332194),(228,4462667441652123926058495919726737),(229,15089589791725851959306),(230,8301958157414907936913),(231,12081004712),(233,10847144912192706764806),(238,1085494515534733454),(239,69520134538887693346340978),(240,86745039536134485736423450),(241,4206308057702352912456),(242,492781045625923436016862688577876807376910),(246,981870488727281691),(247,500915584819735427168524935864474682204208),(248,1085494515534741673),(250,534855082268526168386226962446),(251,8302025743848803926161),(254,8670983143871089336518),(255,222653386407942),(256,1135036314217537650),(257,1069686582993754852333218693134),(258,72846340961464289342849070),(262,8523364149783822516369),(265,4746544413541805826861177466486810),(266,932341340804694166),(267,123155906224161),(269,71946777714161043026866710741162213408),(272,343043510136423217708594222858142960844814),(273,34458075464566542386470955),(274,8633913997743868960919),(275,1753174),(277,34155733468823776454246414),(278,117659825176744),(280,1302583),(281,3166841946426044148029137236295895989476368410),(282,37480722275694266527842348),(283,139103053766856),(284,1414190210337841178),(285,104579868404599722252656671),(286,106393736979084699435794462),(287,1035946124077424754),(288,842273747243212914),(289,224852409663494),(290,4361238044940791857438637930659872),(291,1012669107979486760398422941730),(292,1053962723153895598),(293,47688082829932397421023843468236267546),(295,8892389092256384262289),(297,1059696320886729280101571313679),(302,123707340349597),(303,8670956121173276180594),(305,1058472920454783090),(306,833264898855452814),(307,70727916241477805195878447),(311,124259512541298),(315,8892371096552592826482),(317,15100985468),(320,97318390079534),(321,1085496714558021798),(325,103916131229846),(326,708167596529302768272017711126),(327,76170591772482038731997334),(328,131953543487632),(331,981850696645730379),(332,8338770595064497520754),(333,871566008315838952282819870752),(334,100617462112370),(336,247617327592064447122667290630),(337,12148170866),(339,102816619585650),(340,12282388594),(341,12550824050),(344,1589849285690908694),(345,1747451636638908488),(346,4427745561524495106099),(348,18136064199188913963876374),(349,114859759342597481028821024),(350,788217356501598353),(351,63140865398124028221031242144504447048),(352,1040449725382910154),(353,115461137539186),(355,1040449725315407986),(357,96768432914478),(358,118207701319704),(359,29079742750146929419105613692732178458),(363,37782510941182860571664415),(365,1035928531555762223),(366,1040449725517127703),(368,103366643654770),(369,12416606375),(370,8301854571868054609943),(371,4340896216634397539669908526587936),(372,38884462676264130927638662805811617806),(381,128658297249975),(384,139103657451640),(388,8296297847301297351307029624668192),(390,106390084357094681826557981),(393,134152365236338),(394,12416630936),(395,12322785372643577421855),(398,71032915307048245311168664),(399,13355924648407215857675),(404,842273747780182166),(406,46848273857044879218393120),(409,391223208147612954149433638942),(416,14351832620417824284678),(417,777497074727710497187314499610),(421,309519165923793816569373777949),(425,1139535512979595432),(426,34155069282443883503108113),(427,132503232192687),(428,76472675437228434505547921),(430,307039356319764441765379637276),(431,1040451924875927735),(433,1040432131384664214),(434,1040432681274695731),(435,86446239720618523519361046),(436,309521583996838996413585424416),(440,19647110820264355939139598),(441,1135037413930401981),(442,927842140230508701),(443,16108011617),(444,126458871078976),(445,29319845682389374684241934),(446,1139513522008596634),(447,119311441690777),(448,1805998431794724936),(452,1040455772025577647),(453,14228750536),(455,8892389088408227872910),(462,93469629595694),(463,41875428490870181241535359303859560462),(466,12215058489),(467,623994323983066660776659091520),(468,61146921975065661993044060364001869858),(470,14362787999),(472,450644330033311207345061486624),(473,1049459124130234482),(474,1824012830304206920),(475,27506087995559712257204238),(476,123155503587415),(477,2398346975798534291481),(478,10551893412126692392977),(479,55616786528941771532173456),(480,1139545409791606890),(483,129207382008015),(484,2535581007247792759326507889188896),(485,8523382168583667310797),(490,8670983145520625279090),(491,542281209391555010140188172302),(492,846779546632380530),(494,12986944727088460570656),(495,13577312602188029632529),(496,70730683825120790693068942),(497,37783396411922745173442592),(498,34155069282441135797829663),(500,1008923976489705526),(501,8523413693231168676015),(502,19647258394216945615552526),(503,1017933926738837618),(506,1040449725315358862),(508,63171945428472179177283610),(510,4746638510286148659719198354956302),(511,896306371543924372040243961903),(514,12322906976431257542726),(516,9298113891732022509682),(517,94905288935630121780789279),(518,126456119107681),(520,842273747042017394),(523,2535585955985303143781221217329166),(527,10551803340134145040398),(531,35726755085634031725437986752489283615),(534,1058469621383405766),(539,279805884528870633537433624608),(543,132505379938449),(544,4594116865210905763658227894359473756846702624),(546,11585361481450796834863),(547,1008923428546789520),(548,72543814295617704243101838),(550,1522279351986061395),(551,34155991687204313848209440),(552,118211795902578),(554,8634067138824910782578),(555,2535585955985303166299219354181646),(556,120410953375858),(558,14430134386),(559,14698569842),(560,1072108970650359255324858507286),(562,1837523629186318408),(563,981886977643372571),(565,12987034802380415344672),(566,213857293385734),(568,12322933991431280402446),(569,104580348240637964166250555),(571,4361171201015443564451645343662094),(572,123709622509772),(575,14630674522),(576,8892389116448727556210),(577,9298167939323516395550),(578,103366643630194),(581,216056316641286),(583,1753209),(585,1053944578527313966),(587,1040455223410811022),(589,711652310518538270),(596,1085494517682487497),(598,123159664853081),(599,14942425704640249831496),(600,15052993577442018426905),(602,309512515282083774287235506190),(604,297135835857889432578000748568),(607,14351814606019314769930),(611,1080987069696835665),(616,15052993577442286829597),(617,104576031409769848825667615),(618,1062978719843836079),(619,121510733349021),(636,14362820666),(637,15052993577442018517068),(640,1040449725315334286),(642,120960977658043),(643,66196547657538609962229900),(644,1010265462141132823407404638240),(647,1058466323049865370),(649,69823841746828046554751146),(651,127005875363897),(652,14315123814493904920648),(653,990912328974418034),(654,123155906453537),(655,12987016787981636993041),(656,37782879903088132489469969),(657,100616052662426),(660,1022604971449958754996294475818),(661,12214255646),(662,36269877760486248263516184),(666,19647073926784454924361742),(667,123709286916241),(668,127005874454574),(669,132505379938511),(670,12483190842),(673,1008919576698273825),(674,194621209362531),(675,15705333875),(676,129208120270962),(677,15705358563),(678,15436898419),(679,842273747646120104),(680,986407080079597682),(684,10604142622),(685,123155906494497),(686,134154848264306),(687,8855419053355559501905),(689,87971601817753),(692,12987070831177367224352),(694,1080990919330308294),(695,1080990919330046118),(699,986406526230118514),(700,309519165923789306921090285597),(701,9298167939322576871440),(703,279798327561762288056119066655),(704,12214804513),(707,71032915284523648158122098),(708,8523373161384681005198),(713,15975173134797290864663),(719,581900130225930512271197724686),(721,716156463458951214),(722,72846451511323793389117610),(727,1080990919330029743),(728,5111746643766496111482519551737903),(730,1860004240370647054),(731,127008761258150),(736,19647110820264355939172366),(737,1139534964968824946),(740,1008908581313396769),(742,7748465774756885626994),(744,986399382491603098),(748,1085484072322023622),(749,11584848044704326213661),(750,71032915266509249380204658),(752,13825368142),(753,12550840477),(754,4612203982417885093917),(756,1040449725315604594),(758,1032479775902164654429017956383),(761,712768),(762,124808731189362),(763,927820696128839695),(764,134155586650226),(765,134154512908402),(766,127005942538286),(769,15938495839775165251601),(770,11806479192865420779552),(773,128657223237738),(774,13724918087124272185396),(776,1013393482733314071),(777,842273746773524594),(786,309519467786282299260091490318),(789,15053083658781287170102),(792,86871620124705),(793,23878683261842879380979743),(794,8302003222002040750194),(797,1020099166546597742856454406176),(798,11806479223652350337056),(800,96722588789153246367678496),(803,1013428127551553686),(804,19647221500734295821754394),(805,343043510197258061073494111458073199894560),(807,1058473471284658290),(808,132501755133982),(809,8671010163818981802098),(810,138554908549309),(816,101167351980146),(818,16174252152),(819,124259109585010),(820,14315123789751604543522),(821,106692315775975039995224123),(824,15089887040847405711394),(826,986407080079966322),(827,14430150809),(828,3547451),(829,972895730301067417),(830,986406528176308338),(831,1040449725315604622),(832,16913186940),(833,117269494144196338226946082),(834,18777536180887004683810397234389057567),(835,14362591262),(836,8670956116774760267930),(837,1753203),(838,16376414322),(839,8302021240799134081227),(840,3318039),(843,69823546729544850863652978),(844,13825917006),(845,15771877406),(846,3318043),(847,842274846687944858),(848,3416349),(850,102815746965618),(855,123709890977992),(856,1058466321506164911),(857,118761685704818),(858,837753097937174585),(860,14757935753601934344246),(862,3186983),(864,1753143),(865,3350823),(866,10552217703737335218207),(867,123709890822301),(868,72845455256526777952116878),(869,3481969),(871,120960977428594),(872,8043708259925788049435),(873,1040432131183337622),(876,131951059410991),(877,120960977182834),(878,123709622239385),(879,86446239720617418101612558),(882,309519165923766794971609792538),(884,124259243876466),(890,3416445),(891,3187043),(893,14905509706191610757174),(898,1080990369439998064),(899,9298212975317508284491),(900,8264825958692135903289),(902,8634058129426230091926),(904,3481935),(905,12215107614),(907,138554908549300),(908,9335110971468507898056),(910,9335110974215340597362),(911,1053960524197716082),(912,134153036587122),(913,1085463728604979342),(915,3514715),(916,1135031363327901810),(917,2431061650217814913501919617662676736611188767),(918,34155733468823776722993184),(921,1080950781651591198),(923,34156139337730741036646417),(924,86441553765684210439553055),(926,11806208973589243494429),(927,279803768576604373966018437152),(928,1053945129088696474),(929,1058472920589369458),(932,37783211944481459865616416),(933,2974017),(934,2973999),(935,8855491084563197567006),(938,8634008573885262643345),(939,70730683775565250262589585),(940,9298176929482153582706),(942,109412398870107956041179215),(944,32342381650910976496230442),(945,824246703410585742),(947,3383667),(948,1135031362992357490),(949,112736502093620529255030818),(950,34156139261156903793066016),(951,11142189240628413808657),(952,8670811988390866919538),(953,43221496380180544797007894),(954,9298140911124588765262),(955,1099002566443196530),(957,24181431311140196295327758),(960,12617998506),(961,8634058125577939419334),(962,927827290380279867),(965,37783211921946417352228890),(966,846779546565165170),(969,37783211944482009621430304),(974,14362476560),(975,9298140877039728304144),(980,1589870727778402336),(983,842274297670320242),(987,76170960554222431746990194),(989,1098993770350174322),(993,684613670324084800),(994,8670816494190054449266),(995,126456052252696),(996,986407080079573106),(998,66498484090637877469454481),(1002,1080977166776803392),(1006,8634004010904221769771),(1007,1013431426891849943),(1010,12987052816778589241376),(1011,11806600820292197998623),(1012,1277980),(1023,8892389116448593272946),(1025,1058472920723415154),(1029,1855536378965327904),(1030,711652308370792478),(1033,8043618185727237677083),(1036,7932924208287813410846),(1038,8523287577596651708530),(1039,14362984526),(1042,1053962723757842546),(1044,986406526565662834),(1046,986406528176349298),(1047,138554908508349),(1048,16375799922),(1049,1884275),(1050,9298154424128266035314),(1051,127558852329543),(1054,29319845686869884500394006),(1055,29319808829428677921341469),(1056,11806208973589042167833),(1057,1058459725644046478),(1058,309514329630174497402702397472),(1059,725166959234351120),(1060,13893165238),(1061,55315034689386229911437448),(1066,14362574876),(1074,1040432130981847154),(1078,129208119681138),(1080,8265105217604838694970),(1084,15772336283),(1088,968391028141899890),(1095,124259243843698),(1097,124259512279154),(1104,539769061058762446553242501160),(1106,96217938993297),(1108,14631485530),(1111,240188176272882659873069162527),(1112,942144),(1113,15436726350),(1120,96768164479022),(1121,29319845736439718850330655),(1122,118209849516146),(1124,309512515282083774287235506198),(1126,792352958149339777467081490464),(1128,124257364795506),(1138,7600878300365559554063),(1147,15167873138),(1149,1017932277471658098),(1150,990912328974811250),(1154,120960977199218),(1157,128658296979562),(1159,842273747041992818),(1163,846779546565034098),(1169,100616455315570),(1170,9334903784442890092658),(1172,1008926171352244253),(1173,104580717454792650750689306),(1174,10551893420373096783894),(1175,8634062633025789968498),(1178,16108011632),(1180,123159866613912),(1181,1884374),(1182,1711489362825216060),(1183,1884342),(1184,3383583),(1185,2629919),(1187,1035951069798907993),(1191,10551947470165694996502),(1194,15436873824),(1195,12617998487),(1196,1058460275534569670),(1198,3547457),(1199,122105197422654854925770786),(1201,8264979067335235330075),(1204,15101247612),(1205,3383599),(1208,86441406191725022686732313),(1211,3383611),(1213,9298212975316300472413),(1216,1058466873409683663),(1217,126458870571104),(1218,19647258394225192691089440),(1227,15704342615),(1228,10551947470165694996494),(1230,1058448728514674830),(1234,37783101309046414865981457),(1235,11806425149669892284448),(1240,15436562490),(1241,16107880560),(1243,1884224),(1244,86441775180659589822799886),(1245,1080990919330291919),(1247,1491031),(1248,1753270),(1249,1040440377856114857),(1250,11142315338119512449038),(1258,138554908508345),(1261,10551974489564368805902),(1264,3383643),(1266,14508844000472858901004302),(1268,1135030266030686301),(1270,120411020517559),(1271,34154552733070276633559054),(1275,3383659),(1276,138552827887740),(1279,3514721),(1282,29319845686888028321480733),(1284,19647258394225192422604814),(1286,29319698112943135964528654),(1290,1491008),(1291,15033876576),(1296,3416379),(1297,2580767),(1299,1053962173465280654),(1304,37783211921949166198521888),(1307,102816753819802),(1311,932346290217803935),(1312,11142315338119445266446),(1313,19647258394225192691040270),(1314,1053944579131490446),(1318,1053944579064004651),(1321,23878683284360327426474001),(1324,3481963),(1325,32644945066126123295170586),(1326,103915594293390),(1328,111225344855148633803726895),(1329,3416427),(1331,14020088508102268911676),(1333,1035946125889749142),(1345,12416557208),(1348,1053965468308422689),(1352,1035928531287408799),(1361,118211594494102),(1367,264946977058585753522872246294),(1369,127007620407462),(1371,11806479192865420607517),(1378,27808651491859996669722653),(1379,134702725243050),(1381,29319698112917294823981070),(1382,927820692370874383),(1383,10551803340134145040406),(1385,1040449725517127830),(1390,8670987648019868377263),(1391,1139539913509396685),(1393,932332544308986001),(1395,986376289995956366),(1399,104576695564619044209549341),(1401,29319698112917294823981078),(1403,104576695564622343550132250),(1404,1085494518957400233),(1405,12987052816778052313120),(1406,36574175444396339576037408),(1407,777502515631912647754544775215),(1411,9298140884736309698590),(1419,19647258443765338347929626),(1420,123155906789409),(1425,14161477815),(1428,70730683825120790760251596),(1434,67707778953249512037597367),(1442,1085496717980852429),(1445,37783101309053012942479389),(1447,11806479192865622130720),(1448,4612208486017445355549),(1450,14631223386),(1453,120960977658013),(1455,940939013525403965817992208413),(1457,19647258430245742634549270),(1459,11806479192865622065184),(1462,102816619479190),(1463,118210050842790),(1465,118207567044691),(1468,65288746528717261354746001),(1469,118211594076231),(1470,16912924796),(1474,8855364983771751915550),(1477,279806791223248859707182989344),(1488,118761684885575),(1492,1085494518957662409),(1497,127008023109787),(1498,824258249557745814),(1504,932332544577454225),(1510,8265118742702674354337),(1512,127008090284239),(1513,1040445877025063113),(1516,123616834470152191827386402),(1517,1288114707726852110),(1518,10551929453568162258958),(1520,12215091228),(1522,1040432681274695830),(1526,1040455772025569454),(1528,11806208973588706598929),(1529,309517351944682983435171766286),(1530,118210050654367),(1532,1040455773166624934),(1533,981870487184031777),(1536,1630414672719790122),(1546,126457663111246),(1547,126458871070816),(1548,13577312602188029493265),(1551,15436791990),(1554,12987070831177165439005),(1557,138553901629564),(1558,12322934001327489499150),(1567,101716571013289),(1568,100616455323807),(1570,8043708243427744768027),(1573,1013397337601654926),(1575,981868288160776281),(1578,9664618512),(1579,12322906976431257542670),(1582,12986944725439192760337),(1585,29319808824921777947009053),(1589,12987016787981905813536),(1590,1053944579802652841),(1598,6491118808599484406086204083363854),(1599,13355929156955920621615),(1604,119861063303371),(1609,1058472916629209118),(1610,129203220455454),(1613,8855364996965891448886),(1615,12987016787981637378080),(1621,9298086833846011830353),(1624,2398328957001978265617),(1626,100616052662429),(1629,70730646931632093518160014),(1632,101167351988383),(1633,824246703410593945),(1636,1013406134097330321),(1638,98967590600824),(1641,968375087236792473),(1645,124806650757288),(1649,981870489063325789),(1657,1040418382992457758),(1658,8523364137141049614495),(1660,37782510941182860168790047),(1661,19647258430254539801411598),(1670,8633913996085943459883),(1674,225322920576877649162462814222),(1676,1630414672786972714),(1680,12322780866295170981919),(1682,11806425149670160719904),(1686,23878056036510077672480790),(1692,94907429095759373452927002),(1696,86441553675605619815735313),(1698,1753191),(1700,11806461196059701379097),(1702,9298240006267967332527),(1704,37783396411922195417628704),(1705,166029410197518),(1707,127005942538415),(1709,15033327712),(1712,95662813470735),(1714,15436333086),(1719,1753152),(1722,32342344752912628957028366),(1723,1053944575439527979),(1727,12483739706),(1732,16107618416),(1733,83568722436119),(1737,1134990677303369817),(1738,1134992876058189917),(1739,264946977058585738679398121486),(1741,9298140900131283918875),(1744,16107069552),(1745,9298212957725321977899),(1750,8265109735504090431638),(1760,120408805474463),(1761,927820696128970767),(1763,138553901154425),(1764,15237573604870793191453),(1765,1085468127255675049),(1770,981871590654828571),(1772,91277847339953085911261201),(1773,2312459641490674747247342876098591),(1774,118210050850999),(1783,116010759012502),(1787,8670987648569691291822),(1793,1058448729051619482),(1794,1139531116342124698),(1802,131956831871073),(1804,126458467917914),(1805,11584848044703789326362),(1806,37783396411922745173434400),(1813,15705358491),(1825,6862891440529069260833),(1832,13356005721448724906026),(1836,1040432130646196270),(1839,264946674421302480245042307086),(1842,15704965226),(1844,126458468417626),(1847,1053965468711075873),(1851,8043483061248158343201),(1857,132503030833198),(1860,309517351501898090115840081937),(1862,264943047090355745753244368913),(1863,29319845682389375690997777),(1867,1008926173902356513)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2568065 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x40405a80290d8d 0x294053809b0a7e 0x35c33b849d0a6e 0x130432c800502e6) (w 0x35c01540278046 0x5cc2608027002a 0x185c22e40158046 0x38c2c04027893a)) (q (w 0x9e00a8631004e 0x1c5c04d86170bf5 0x11e40e680990bc6 0x19640028129004e) (w 0x5f401181750c62 0x5cc5fa4015802a 0x1faa002c015000a 0x39bc54481930ac6))) (q (q (w 0x560b98525112a 0x8e22d80e10939 0x502013c1eb0275 0x86409e402b99f2) (w 0x14619d836c805b 0xf740e1846f0769 0x21041b780eb0a5e 0x1fe37586930e5e)) (q (w 0x1cbc42086710a11 0x2504135826d0dd6 0x324030897107da 0x1cc09e4089867e) (w 0xae0ae802a80e7 0x234a04cc3eb0279 0x318c3f8409b92c6 0x186c01e888311c2)))) (q (q (q (w 0x9945f240a3844e 0x2c60d783be814f 0x89405ac2a90da5 0x12342488a0c816f) (w 0x86a064c4230177 0x53c09e40e184d6 0xd9c39c80c301d7 0x1fc419e84e90496)) (q (w 0x20ac47088f11106 0x185c458804f1206 0x3ce088815d1632 0x29e0ed8363014d) (w 0x29c0a7804b05d1 0xbdc5b180c301fe 0x94408885391aae 0x21a41f188668203))) (q (q (w 0x4140808a17142a 0x57458c80a313d2 0x3cc20186570076 0x23ac274824a8203) (w 0xff40f288f90fd6 0x298c510811105d2 0x1ab40df8d530d52 0x4ae0ae8b190dbe)) (q (w 0x4f409586570401 0xed40e1836c8257 0x176c17b82af09ea 0x92c57d84f1067a) (w 0x238442b87e101fa 0x235446988731116 0x1bac3978d530256 0x1ab44a08a21037e))))) (q (q (q (q (w 0x4f403086df0d52 0x100c051803b0202 0x3cc088815d1632 0x12c39185f681e7) (w 0x195c22b892681fb 0x100c0ed80fd0203 0x4f403081008223 0x23c42ad88830222)) (q (w 0x185c458804f11c2 0x27c394410182ba 0x6e2088c54901fe 0x204c27c81db0552) (w 0x1c8a095c03b0232 0x21f43cb8d970096 0x355c2738111030a 0x13e46bf888503b6))) (q (q (w 0x4441cc413990ea 0x76c6ab83890b6e 0x354450b413b8a92 0x28544338b7d067e) (w 0x2fc07e8d9682a3 0x2dea07ec4031232 0x8841cf8261044a 0x5742e084b504d2)) (q (w 0x2aba0a9c2f70806 0x1c8c06187a50af6 0x54c0258055014e 0x4ec07e861b044e) (w 0x5440ed85391aae 0x94432b812b0272 0x15601d81010806 0x7d43cb87cd06fd)))) (q (q (q (w 0x3fc43e83c50a42 0x1cac007833701ba 0x220c27c84e707c6 0x119c08c88131b36) (w 0x184201810b0136 0x3fc06e872a801f 0x220c27c8d7f110a 0x249a04dc87510d6)) (q (w 0x1fa07ec89b0c4a 0x241c6c987d10616 0x1fe3978afb0c4a 0x1ee444e84b70ad1) (w 0x44406180dd00fe 0x3f430d822701fe 0xc2c166407f8e5e 0x23cc07f84b501ba))) (q (q (w 0x1fc446803d11e2 0x184201809b02a2 0x21d457b887c80ff 0x24644bd8e1c8137) (w 0x26c6ed88eb112a 0x6fc6a9807f0c96 0x1aa435689410042 0x18432b800f02ca)) (q (w 0x57401d8055027a 0x3e08080f30806 0x1560028217044d 0x2d2007c15d001e) (w 0x11b402f81670186 0xacc37b8545063e 0x25044fb89ff15f6 0x236c1b586eb0de6)))))) (q (q (q (q (q (w 0x15846ab813b05ee 0x238446a88210806 0x13cc2778873067e 0x1bac6a4405f91c6) (w 0x37414687bf1282 0xd04191407f8186 0x25dc1468a41002e 0x18f4375894112d6)) (q (w 0x1cec57d82b31142 0x290c136826b0436 0x1fc07f88db041e 0x13cc02f813d00c2) (w 0x238c19f83e309de 0x22a401d8b550cae 0x21cc46a88210806 0x234c74b888b11c2))) (q (q (w 0x3e0ae8101001e 0x1a2a00bc0e3029d 0x30c0a7405f800a 0x3e32d800e80ff) (w 0x232420582f706c9 0x1fc4a786a91442 0x89a03fc119067e 0x26e06180cf01fe)) (q (w 0x195c130813b016d 0x2de14481db1aae 0x1a2a079c00f0bc1 0x27fc12940fd97f2) (w 0x128c09e84170ad2 0x2f4408c807f067e 0x22c44788883124e 0x3cc080c6170d16)))) (q (q (q (w 0x3ce027865b0cae 0x2bcc1bf80c70f9d 0xf8a088c4a311e2 0x22b2095c8bd0eea) (w 0xcfc45d812b0cb6 0x3c4378887117a 0x160c32741398cae 0xaa4333838b0726)) (q (w 0x4e209dc549168a 0x13e40a8c0f30bd2 0xb5c32d803c82a7 0x54411385f30d02) (w 0x2b4a0a8c65702a6 0x12c1db844b01ae 0xb0420a89390786 0x54e1cb8bd11652))) (q (q (w 0x30c57988c911e5 0xdfc22883a515a6 0x54c20c842f0a76 0x4645e887ff0946) (w 0x3cc6bf8a150cb6 0x3ce0a881390cae 0x3ce07981511381 0x11fc09cc5e91151)) (q (w 0x2d54079800f1156 0x1401e400f81e6 0x3c0c3865b01e7 0x3c00282270be6) (w 0x54607180a6801f 0x54402580e308ed 0x566210868b03b6 0x8bc220415b9b42))))) (q (q (q (q (w 0x1b2c0df85d504ae 0x20ac21082730d0a 0x185c6d086ad1282 0x56c09e80610e72) (w 0x56e6ad85e10ac2 0x5d603f8617124d 0x3c29e815b08fd 0xe8c01a415b809e)) (q (w 0xcec19c86cb07be 0x1041aa86ad0b82 0x1eac4cc827f084a 0xd641581190bee) (w 0xcfc39c89430c81 0x19640ba8927027a 0x14f42f08617123e 0x11fc027815b001e))) (q (q (w 0x10ac0258aca8083 0x128c47887ab0892 0x546033815082b7 0x14bc1d484e30469) (w 0x174214873b0eca 0x19020bac2731596 0x82437581750672 0x266468a85c11282)) (q (w 0x4f4139867f0096 0x18fc2c6815b02a2 0x46408084a30a8e 0x23c45e883971376) (w 0x3684481882b11c2 0x3c2b086170d16 0x29a080c53d0082 0x1bac02589410d8a)))) (q (q (q (w 0x54608c836f0b82 0x26ec083842d0a8d 0x185c3458bd1072e 0x104007810102eb) (w 0x2f441cb81fc8083 0x17c020804e8203 0x5e602583f48083 0x23a020c0411161)) (q (w 0x23e020800f0212 0xa6c084c4610e75 0xf14122417b8d6a 0x1b4c43e856f0bea) (w 0x76c44180ff17ca 0x30c06e817a82fb 0x2bf409e81db02fa 0x220c43a84f90842))) (q (q (w 0x11042ea417b90de 0x13ec315417d8842 0xcec19c817d17b2 0x139436586eb0c82) (w 0x20f457986ad1282 0x46416a8561129e 0x12c05341858842 0xf146ed877b027a)) (q (w 0x4f20c9c11905aa 0x12c03081a9814e 0x246407f82270176 0x10840c280c30326) (w 0x240c41588bb11e2 0x186c0a282268177 0x23ea05dc17b0176 0x10120bdc54908ba))))))) (q (q (q (q (q (q (w 0x5ec48c84d31742 0x1ab425180210e22 0x285c4a78af30d52 0x5ee6bf81191382) (w 0x1cbc20283a1193d 0x134c39289e10e22 0x90c28c871b089a 0x1dec271805b097e)) (q (w 0x33448c83c5115e 0x20ac433817b0136 0x285c21089bf1206 0x16e6bf81190d32) (w 0x18ec5b1824708c9 0x138c27286370966 0x253c41e8af31282 0x2bec0f1409b8232))) (q (q (w 0x8439784d3193e 0x45a066c6a91282 0x128208bc61d096e 0x1cbc1c689e10476) (w 0x33408b8c9f0e5a 0x21841e288af09ca 0x206c04d80c301fe 0x108402d861d10b6)) (q (w 0x1a644e089bf1afe 0x16ba02dc0bb142e 0x42464f409b8a92 0x23843df8c4f0616) (w 0x2ec06e80b48177 0x17d403d40b583b6 0x2f94369804b0ade 0x76c05a80c3014e)))) (q (q (q (w 0x2d542af8afd027a 0x22ac47088d31152 0x26c09e405b80b6 0x104007805a80f7) (w 0x1040a2405b811e 0x17d40698318816b 0xd8c369856f18da 0x13e205dc1db17ca)) (q (w 0x38c05d40b5816a 0x1fc32c8681019b 0x10402d80a1001e 0x19646d1407f816a) (w 0x9cc0308b671a2a 0x2504375807f027a 0x10402d80a1011e 0x30c053407f816a))) (q (q (w 0x26644a7813d0096 0x1fe05a807f0e72 0x2d619f86591179 0x83c05dc0bb0279) (w 0x25dc4a783230186 0x2d432086eb1282 0x21bc368881f116a 0x23c007815d00fe)) (q (w 0x1fe020805b0142 0x238a05ac0a10199 0x83c521833f0cb2 0x2d409e827300c2) (w 0x22ac43988db1152 0x284007808f00fe 0x9ea03fc04100b6 0x7da05ac86703c2))))) (q (q (q (q (w 0x30c36e81ad1102 0x2d4076894f0f9e 0x270434c8867006a 0x2d2c43440358232) (w 0x187400387d70cb2 0x5a46bf83c5006a 0x1fc7328b550d32 0x1584047805b0142)) (q (w 0x17a44d940358082 0x1fe2f484f880b7 0xea410385a70015 0x269c19d8339006e) (w 0x1b2c0df86eb0c82 0xb542b086ad1282 0x2de4116408f84e6 0x13840d3871d06b2))) (q (q (w 0xac4618d8b124e 0x89c05188790e86 0x12c3d580ff1086 0xd9c4dc8d410186) (w 0x23c404d813d011e 0x16c03f89031056 0x5740078041006a 0x186c4dd82268057)) (q (w 0x10400785490056 0x129c0f7402b806a 0x9fc215851f02a2 0x1cbc35686cb0ac2) (w 0x23e46184e31282 0x89c04787550f55 0x246448181db0bd2 0x9cc01b89a6811f)))) (q (q (q (w 0xce4047813d149a 0x6fc37586410676 0xb542b086ad1282 0x10da047c82b1206) (w 0x146433484290afa 0x2c5c236833b0672 0x1234461827300b2 0x29c113813d149a)) (q (w 0x30c02580110a02 0x23c404783671372 0x1fc08c89031056 0x3c020803500b6) (w 0x89a008c02b02ba 0x44015c61b0bd2 0x249a008c0350082 0x293202cc33f0cb2))) (q (q (w 0xc8c02580c3014e 0x25dc4cc894f011f 0x16432086eb1282 0x16c03f802b0232) (w 0x10400780110142 0xd40208139006a 0xae03383e08023 0x12c3ca842b1595)) (q (w 0x36240ad84490c3a 0x16e50b84a31092 0x10c457e811110cd 0xac09e81530832) (w 0x21246c48a1700b6 0x2d5408c89c117a2 0xe9425a827a8057 0xac24b86dd0096)))))) (q (q (q (q (q (w 0x21245e8856d0a92 0x3c5aa89c11afe 0x4600880350082 0x223464f80dd0f85) (w 0x89c050872f01fe 0x1ce430d88951282 0x222c16a85391bb6 0x1044438a1510d6)) (q (w 0x3c00888971136 0x10541fc888c8057 0x50c02584970a02 0x26ec2518549112a) (w 0x14e416a8bd1072e 0x119c4458041091e 0x3c008889b10d6 0x460088a150056))) (q (q (w 0xae008800509f1 0xd600280a10079 0xad4321405b830e 0x27dc33c877f0816) (w 0x16bc2a0875d0ea6 0x1b9452d84eb027a 0xf14493833f0b52 0xf44d989190cb2)) (q (w 0x14113881f0c36 0x19e08c82d5030e 0x19a03fc1db1489 0x104007802b00b6) (w 0x354369402b8022 0x1401588a880b7 0x144e0402b8022 0x1401589c080cf)))) (q (q (q (w 0x16fc005402b8022 0x7640a481cf040e 0xd2051c71d03a2 0xd600881870082) (w 0x336008818701e5 0x4f4340827301f1 0x1d5c08c86590096 0x22a431889190092)) (q (w 0x5cc30d879d09f2 0xd40c18005044e 0x10400f80cd0116 0x57400780110056) (w 0x17cc00880051382 0x3e0088005044e 0x17dc211845b07ad 0x1a2c2f08c5511e2))) (q (q (w 0x1b405340118c2e 0x46008800e8057 0x355c1308427124d 0xd614481db0cae) (w 0x10620d84f30a61 0x19c4024c4b10a11 0x10fa053c0410606 0x69c02186c90a0e)) (q (w 0x3bc1568ccd0087 0x1c405387cf0a5a 0x9b41358927169e 0x1bac3978c7d0cae) (w 0xb543568941037e 0x42c09e882b1206 0x74c4af8a08819b 0x1422069c3070606))))) (q (q (q (q (w 0x1bcc4ff80410542 0x7fc35f80d3169e 0xcfc06281cb0916 0x17441e8837e81a7) (w 0xc3c05e80290206 0x1c40218ccd1096 0x34c3e780ef034e 0x59c0618657124e)) (q (w 0x43c08a87f1019a 0xb542b0815d0216 0x4f441589030bc2 0xa630b868b006a) (w 0xa5405ec0a70a59 0x2d3c190826d04d6 0x195c493833f16ce 0x250451086eb0e5e))) (q (q (w 0xb5401481650d52 0x4f441589030bc2 0x18430b868b006a 0x220c4788035027a) (w 0x3c30b868b0bc2 0x145c1b540118022 0xef419f89410dd6 0xa645d87ab124e)) (q (w 0x5f2008c011009d 0x116c26d40358eb6 0x34e0ac813c819b 0x334085816500c2) (w 0x143401a89410d16 0x158419d833d0fe2 0x8e2066c91f1056 0xf9c11a835d021e)))) (q (q (q (w 0x31ac64f83ab08d2 0x25dc36589ff0baa 0x1db437586f10de6 0x163426580cd0c82) (w 0x247c21089030c7e 0x33413980d2819b 0x440078617123e 0x3362f0804f0a7a)) (q (w 0x4606680110cb9 0x356a066c5af0279 0x1c5461640118022 0x9cc2cf805d0786) (w 0x34e401800e80bb 0x3c24089c10022 0x108402e40ed8022 0x184481882b123e))) (q (q (w 0x123c2e1869680bb 0x3c2a48adf0e86 0x26c09e805d0cba 0x17607680110a92) (w 0xd637580510069 0x174028c26f1381 0x1760088549001e 0x30c06e870906e1)) (q (w 0x184139803d01fe 0x23b4478809b027a 0x4402e80ed142e 0x3fc04f83ee80bb) (w 0x3c40f809b8a92 0xca008c01100ba 0x130c344804b0832 0xe5c33f82c10946)))))))) (q (q (q (q (q (q (q (w 0x1a2c1e9831d17a2 0x185c008800f11e2 0x21b42874033809e 0x3c008803308be) (w 0x35ba019c8b10023 0xcc008800f0136 0xf4408389ec8023 0x1764f6800e8067)) (q (w 0x4f437580610b69 0x125419f814f0c82 0x137426c89270216 0x247c02e87df0cb2) (w 0x22ec44180330cb6 0x1a2c30b800f0022 0x1440698033809e 0xce00780330a92))) (q (q (w 0xf1c357816117a5 0x3c008803307a6 0x285406988b10023 0xce02f80118022) (w 0x3c008880300cd 0x2ea434540118066 0x1462a382370067 0x179c00b8a4d0f15)) (q (w 0x249c3f8802f021e 0x5e0ae86170d16 0x3c29e8051020a 0x3582017c4e10022) (w 0x43c125841f0712 0x20ac47887f1072a 0x185c34585e11206 0x8dc2bc892680a3)))) (q (q (q (w 0x23c448c87f10842 0x185c2f08da100a2 0x442a3802f0a7a 0xbe027800f09c2) (w 0xce00885470065 0xe541e483890279 0x240c4788919124e 0x151c30b868b1b42)) (q (w 0x135c019804f0a7a 0x44007802f0a1a 0x23c2017c15d0a3a 0x41430b80171b2a) (w 0x5e008853d0cae 0x1a2a019c4991bdd 0x3c017801716b6 0x23c5674017809e))) (q (q (w 0x1bac4a08977083e 0x220c087833d0c82 0xd44b58256805f 0x247c526806104e6) (w 0x20ac45d888311e2 0x15842d78617027a 0x13c00b80110a8e 0x92c0618ace802f)) (q (w 0xcfc08784f7029e 0x22c402f801680a3 0x3c1af868a802f 0x5e00b804f00bb) (w 0x23e1bf84190795 0x1eac2fb842307ad 0x11ac1c0409f9176 0x1ae437d84af0c8a))))) (q (q (q (q (w 0x9ac10d873b0f12 0xf5c521841d0836 0x2dc09e8a4d00c2 0x195c493833f013e) (w 0x240c2b0822708b2 0x22ec16a88f11106 0x107c5118342813f 0x34e441810f067a)) (q (w 0x1eac2fb80c90051 0xa645d8883016e 0x11541c580450801 0xf0c2ef858309ae) (w 0x31fc2cb84190b4e 0x86c39d87530406 0x1e743f8826904d6 0x18452980d31486))) (q (q (w 0xcfc014813d149a 0x220c4818657124e 0x22ec16a891911e2 0x156c2a0809f090e) (w 0x3c008801702ba 0x13ec1da80e8808b 0x32624684a50a4e 0xab411680710d91)) (q (w 0x14243e78671034e 0x106420e80c90112 0x86c39d82030082 0x290c3f8826b04da) (w 0x294c030879d01a6 0xa419f813d149a 0x240c0ae8657124e 0x22ec16a88831056)))) (q (q (q (w 0x27c0228af9090e 0x5742ad800f002e 0x1b6a014c01111e2 0x1fc432e80458a1a) (w 0x3c014891f005e 0x440ae855b002e 0x104c52c8c008053 0xb9c02586e10876)) (q (w 0x43c19e80d30686 0x2464441815d0fe2 0x1fc40288a4d027a 0x146441882b1206) (w 0x117c154805b0b99 0x290202dcd5718da 0x7442cb804b0e9a 0x10d42b883c3082a))) (q (q (w 0x2261c985830952 0x14404484d70db5 0x24644418657124e 0x4f4526854106be) (w 0x146008800f00b6 0x117c4328e050cb9 0xf24022892680b7 0xbc3f8805b027a)) (q (w 0xa44498051123e 0x156c4818017001e 0x2464478888302ba 0xec43340298022) (w 0x164c39d403b8052 0x15442518c9f15e6 0x43c19e83bb0f9e 0x108443388830fe2)))))) (q (q (q (q (q (w 0x19ac49340519382 0x1b6c270850d18d6 0x2464478888300a2 0x3c01d891f1176) (w 0x440ae855b002e 0x23c3e7403b8052 0x128c087813f15e6 0x25743f3405197a2)) (q (w 0x135c29784c30e76 0x14202dc4a309c2 0x219c4e0845905ba 0x42c0f0816280a3) (w 0x249c19f805b0a36 0x116456980c3008a 0x1fc443389c117a2 0x23c4014803b00a2))) (q (q (w 0x5c0ae855b1106 0x1fc09e4029801e 0x11600b81448077 0x123a028c0b70279) (w 0x16e0148045808a 0x1fe4e0861d0011 0xa4007801700b6 0x6cc0a48826802f)) (q (w 0x16e00489c08053 0x285400b80451135 0x1645214017802e 0x4f4526806104e6) (w 0x220c32d891f0b5e 0x5c2a386170bc2 0x5a022c8b10022 0x196400b40598cb6)))) (q (q (q (w 0x13fc3ef86968113 0x2754178408f89fa 0x38c154855d0106 0x20e04784550a36) (w 0x186c01781bd0fe1 0x22404182271366 0x11400b801100b2 0x19640414089801e)) (q (w 0x22444d848f0107 0x5c008800f008a 0x7a044c05f008b 0x5c0228089037a) (w 0x174022c15d001e 0x26cc017885480bb 0x140c017c2270c36 0x1141af80170022))) (q (q (w 0xba044c059001e 0x164044835f0db6 0x3c008804500ba 0x1141af82270be6) (w 0x6f40464011801e 0x5c007805d0022 0x1f22017c04f0023 0x58c06186110dba)) (q (w 0x23c28d810b016a 0x27046bf807f0012 0x3c0178011002e 0x5e26087c8801f) (w 0x3e008800f1429 0x23c017c68f11f9 0x19c007404597a2 0x13a4562400f8022))))) (q (q (q (q (w 0x16600788328023 0x24fa02ec00f1361 0x22600789270602 0x186432c840d11d1) (w 0x3c49f8089001e 0x23e14e8bb4811b 0x3c044808d1b8d 0x2d3c17b88c48113)) (q (w 0x196c47885ed0dda 0x6da046c33f11c2 0x2d9c157827904fa 0x250451086eb0816) (w 0x27e464894f0d52 0x2d604f80c302ad 0x3c16a808d123e 0x220c47080891206))) (q (q (w 0x2d9a05bc0590806 0x102c1918b4f0446 0x1aa44a08a210dd6 0x1aca064c119067e) (w 0x1cc42b480d38946 0x3a647088f10bda 0x191a046c08d1105 0x18d4076c413079e)) (q (w 0x3240b2804b01d2 0x23448f809f0186 0x240c02c80b71176 0x238408c893f05aa) (w 0x3c0448883067e 0x3862046c00f1276 0x260a05bc9b10232 0x3a670c833f1aa2)))) (q (q (q (w 0x2d2079c9b10cb6 0xb5449a861911ea 0x26c4079861911b2 0x164044808d0806) (w 0x12c07640b5801e 0x30c064863502ca 0x186445988f5013e 0x3a470c82d5126a)) (q (w 0x2dc05a89b101e6 0x1640468089001e 0x3c49d800f127e 0x23400782fa811b) (w 0x3c49f800f1276 0x27e085867c811b 0x2d62ab85550c85 0x164007809f1275))) (q (q (w 0x8a405e409f811a 0xc845b382af03d6 0x250451086eb0e5e 0x58c5b182b90d52) (w 0x2de4158903067e 0x100c05b80c314d5 0x1e4a05bc45905aa 0x157427084a30c02)) (q (w 0x38c12f89810f92 0x2dc45d888f0a96 0xf5205bc459067e 0x17ec2a58601127a) (w 0x1bd4190829307de 0x29aa064c4591442 0xbc45d40e98806 0x30c3e487df01d2))))))) (q (q (q (q (q (q (w 0x23c406486a902c6 0xbe22c833f016e 0xc2c06180170599 0x1bb43548b4f02c6) (w 0x186420688e90192 0x27c49d802f067e 0x22402c800f00ba 0x5e007893f011a)) (q (w 0x1cbc2678b730ad1 0x139c35489410042 0x16616181ce805f 0x5e0078017136d) (w 0x5c002800f1275 0x5e002893a801f 0x2d4427685e70299 0x14bc158858880bb))) (q (q (w 0x2ecc28d84e108f6 0x2b4c0618bd10946 0x15d441b408988b2 0x96460c847103a2) (w 0x5600a88ea811b 0xf2c1e683f711f9 0x128c5e88946813f 0x2d7c47040b7895a)) (q (w 0x4f2064c883124e 0x87c09e40e983aa 0x1be128806e81db 0x4f2079c2610279) (w 0x76c09e40f9850e 0x18e031813c8207 0x4f2038c25100e1 0x75c09e406980d2)))) (q (q (q (w 0x426142813c820f 0x77a087ca5d0279 0x1d409e411184a2 0x4561288bec80eb) (w 0x4f208bcc3f0279 0x267409e411995ba 0x4fe10a813c8273 0x4f20a1ca3f0279)) (q (w 0x33d409e414d9992 0x5461288a90829f 0x4f20a9c2511bed 0x380c09e41599b96) (w 0x576128874082b7 0x4f20b0c38f0279 0x1f409e416382da 0x5a626a813c80fb))) (q (q (w 0x4f20b6c2510491 0xd5c09e417b83e2 0x60e3b8813c82fb 0x4f20c2c2510425) (w 0x1c8c09e4187914a 0x6b6432813c8327 0x47a0d7cd4d0279 0x144c09e411f84a2)) (q (w 0x206040813c836f 0x4f20dec2830279 0x30409e41c3859e 0x73612885dc8183) (w 0x4f20eac5a50279 0x77409e41d78d62 0x776128837483b7 0x4f20d5c1ab0279))))) (q (q (q (q (w 0xd8c09e41df857a 0x78e128858683c3 0x89a015c02b0279 0x179402e413d800a) (w 0x6440c3819680bb 0x21fc39f886e8323 0x7ae0f981ce83cb 0xa20f7c131027d)) (q (w 0x9d46ec4029836a 0x4960078124836b 0x124a0f8c2c70d81 0x3c6b241f780d2) (w 0x7ee70a895483f3 0x7f609281f90006 0x6a20ffc00f0d35 0x1a4027820181be))) (q (q (w 0x8260fe820383fe 0x8242a380cd009d 0xc649420983fa 0x17a4343407b80f6) (w 0x7f410487f90427 0xa10ac125001e 0xec10a8217824a 0x82403d821500d2)) (q (w 0xee092800f03fa 0x289a03dc0df03dd 0x3c29541ef9976 0x7cc02c41fd824a) (w 0x50c49180a51506 0x37c09f8c4b1066 0xec0fe81f900d2 0x7ce007868680b3)))) (q (q (q (w 0x82602c803b0202 0x16410480690401 0x36c460420183fa 0xcfc1b482690e66) (w 0x204432c88170e9e 0xec00788150ff6 0x1640fe85390206 0x40c10081f70402)) (q (w 0x7ca01dc05903fa 0x8040fb803b000a 0x16401d80930206 0x3c3fc403b824a) (w 0x3c2ac4059824a 0x7be38f81ee81b7 0x248c16180e902c1 0x37c09f8143014a))) (q (q (w 0x1ec0f7413f80d2 0x7e4034803b027e 0x80c034c1fd1066 0x1ec2a380fc80f7) (w 0x1ee03481fd0206 0x84a07ec13f1925 0x1a40fe807b001e 0x40c00780fd03ee)) (q (w 0x7f401d806900f6 0x1a615482da8077 0x24fc01d81f901be 0x1c7c343407b9066) (w 0x7fc3fc88150c2e 0x1a1a07ec125001e 0x7344e0413f800a 0x50e03d803b009e)))))) (q (q (q (q (q (w 0x152432e83c10d19 0x1eaa0b0c07b0b1a 0x19425180790c06 0x19fc5e880e50096) (w 0x185c345827311e2 0x50c0b088b11b42 0x58607e807b0076 0x1a24287856b1bdd)) (q (w 0xf4c06f84a90262 0x3f403d803b02a6 0x11c14580b882a7 0xa3c0d88a830632) (w 0x7640b5895901f6 0x37bc59180a50a76 0x3945698475041a 0x1ec32b839717a2))) (q (q (w 0x1ea023c15301fa 0x11c34540b98276 0x11e0b081430172 0x148a05cc21701f9) (w 0x2c8c22980a5179a 0x3944dd8ba90942 0x151c345839717a2 0x3f405c807b008e)) (q (w 0x117c41a89048277 0x138429441438cae 0x10ac5f88a050dd6 0x2b8c42a879d067a) (w 0x7642e64127824e 0xaa4330845f1246 0x224c2a080df024e 0x247c48c889b0e3e)))) (q (q (q (w 0x10ac08680ae824f 0x2dc06c8ae30f3a 0x49c45485610912 0x35dc44d891f04e6) (w 0x13e4113861b0076 0x2e409d871f007a 0x2be03d80fd008e 0x57c4d38841006d)) (q (w 0x1cdc39d85ad12ba 0x2f043e7879d0a3e 0x20ac4818123021a 0x2bc41f885504e6) (w 0x247c13981271152 0x13e401e8561024a 0x246401d8d771136 0x4ec38f82270c36))) (q (q (w 0x11c03d80fd0172 0x2bfc0e08472815f 0xec24480b7021a 0x186c07e807b0ac2) (w 0x2114070873a816f 0x22a419f80b70ad2 0x2bc32b81430d02 0x186c481889b1aee)) (q (w 0x1c7c113803d09f2 0x49402380b90276 0x282023c0fd0076 0xb1c11340af83c6) (w 0x3f403d86170c36 0x40434580ae816f 0x2be023807b0076 0x10644fb8d190825))))) (q (q (q (q (w 0x290c3b686eb0096 0x1a0419f85a916ce 0x5d413986590e3e 0x35dc32d8919123e) (w 0x220c433889b015e 0xec0928047016e 0x43408d403b80f6 0x11e09280930b92)) (q (w 0x1f3a03dc05f0141 0x63c0c580650ec6 0x32d405b889b0fe2 0xec049817301fa) (w 0xafc297403b824a 0x2be00787fc80cb 0x151c40a80cd0819 0x1640ff800f100e))) (q (q (w 0x204440384210666 0xec057800f1002 0x2de0a28d64815f 0x16440a861b044e) (w 0x178202cc00f015e 0x2a4251838d0456 0x37bc025849d0942 0x385407281030352)) (q (w 0x164027868b0076 0x4940018058815f 0x38606c85a28173 0x2812057c0af1ab5) (w 0x3d40ee87f11252 0x2e405788830076 0x20cc210827300b2 0x2bc2f086171162)))) (q (q (q (w 0x1f7443740af8076 0x1e1458b40fd8076 0xec4378c4501fa 0x2be057868a8203) (w 0x356c05780a900b1 0x2bc11f80b8815f 0x2bc05c81ab00b2 0x162086c93b00b2)) (q (w 0x2bc08680b90356 0x51c414888a8173 0x57c0da879902ee 0x22540698c9f0e76) (w 0x221c42780e501fe 0x34e01d812510d6 0x494086cc9b0761 0xcb42bb411b8076))) (q (q (w 0x131c0bb81010f0a 0x21bc45d80fd15fa 0x39407f82730076 0x16405c80d30236) (w 0x113a07ec377015e 0x4c0a4802703d2 0x35dc01a86c312d6 0x2bf4441882b0c56)) (q (w 0x39407f80fd0842 0x49406982730236 0x158405c80af00b2 0x397a009c48706ee) (w 0x51c0bb86d9159a 0x34e0098d6e804f 0xec443802710d5 0x34a013c125109e))))))))) (q (q (q (q (q (q (q (q (w 0x207a07ec0b90236 0x6843cb411b8076 0x1e4025805702de 0x79435a87e50e76) (w 0x89c01d888310e2 0x46c210805904e6 0x2e400980d301fa 0x211c0858e1a824f)) (q (w 0x1dbc025816f02e2 0xd44b58977138a 0x186c4158d771232 0x20ac01a413b84e6) (w 0x194a01ac4210c76 0x4ec01d865d0146 0x2bc093803512d6 0x16413982270ac2))) (q (q (w 0x4c06980fd0236 0x265a01ac0b906ee 0xdc103820f0016 0x298415b833b0b4e) (w 0x57c3658d250052 0x1cec39a855312ba 0x1cfc64f84370d6a 0x108401a80d90772)) (q (w 0x16409280fd0236 0x89c1bb8561015e 0x2e406982730026 0x23a2005c0590152) (w 0x16411f800b1a8a 0x2bc092800b10b2 0x1f8c0cc86488027 0x23ac107811f02ee)))) (q (q (q (w 0x9cc072882d01fe 0x4c05c803d11da 0x49442c8875111a 0xec02c80af0016) (w 0x2d9c3a583fe8017 0x1114176401384e6 0x1bac17b81d112ee 0x9cc69281bb130a)) (q (w 0x8fc49d4029841e 0x7e4419893f006b 0x1660d28dc0806f 0x28e0cf806f15cd) (w 0x53201ac8330069 0x28413340a981be 0x2be0bb80591116 0x28205cc1a31981))) (q (q (w 0x34e01b800b1006 0x15c03c8715080d 0xec4378797084a 0x38c05d407984e6) (w 0x1a1c3fc8617192a 0x3c0058125102a 0x7b407540bb806e 0x1fc407a80e5067a)) (q (w 0x14e430b868b1106 0x2c05d825d006e 0x2ec01b82170356 0x4c32c88168177) (w 0x32540418cf3100a 0x1fec3fe88010c2e 0x205434387f91022 0xdc005803b024a))))) (q (q (q (q (w 0x2c5a075c0bb001e 0xcf442b8d0d0226 0x9cc3eb800904c6 0x2134003804f1382) (w 0x225207ec125109e 0x20b444580a1004e 0x186c3cc8227084a 0x221c458889b015e)) (q (w 0x3ac07e803b10d6 0x9e00580370176 0x1640bb80c90fe1 0x31546e1808c8193) (w 0x278437a86cb0192 0x1bc44b58977003a 0x249c5b386eb0dda 0xec2f0827301fa))) (q (q (w 0x23632c86171106 0xaa422e80950941 0xf1403c81a5012b 0x39443980a110fa) (w 0xec43784f9105a 0x34c07e407981fa 0x2ec0758027011a 0x252064c00b006e)) (q (w 0x25a204ac1a501ca 0x22a430d89190026 0x16404a8227103e 0x23403c80fd0076) (w 0xdc05d80eb004e 0x34e2009c0c90016 0x1bac504897703a2 0xcf45f8811300ae)))) (q (q (q (w 0x15e3f587a511b6 0x9cc01481b31309 0x109407b4029841e 0xa419e878f0fc2) (w 0x9cc092810100ae 0xec41680e503ba 0x25a2014c0370ac2 0x186c21289190062)) (q (w 0xa4113881f0f3a 0x23403c80c90026 0x2c01d80fd004e 0x22c07580bb006e) (w 0x269444e400b8016 0x21ac4438799112a 0x4fc00540138076 0x5c0054027801e))) (q (q (w 0x58c09181968053 0x2a018c17301c2 0x134082405780be 0x1b3451083230c36) (w 0x21b400a820f1482 0x12c62081d100ae 0x65c66187630216 0x5dc09e80470062)) (q (w 0x24c013802902e6 0x1ea00ac1250016 0x9c014801500b2 0xc6092800b0126) (w 0x9cc67d81d11881 0x12c17b83a7020a 0x5dc3b180b90cb2 0x54054805902e6)))))) (q (q (q (q (q (w 0x4940058093004e 0x221a023c0310076 0x2a401d886b015e 0x7b46718184809b) (w 0x41430d881f0d02 0x1347218e770cb2 0x2a40188057008e 0xec0bb801500b2)) (q (w 0xa4013813d000a 0x56092800b0126 0x4f4018c61b01e1 0x3102023c0150016) (w 0x1d8a026c1730206 0x13401d817300de 0x49404980270052 0x28202cc0150016))) (q (q (w 0x1964009406f8146 0xec3dc818900de 0x6543e740138016 0x15c009861b0f3a) (w 0x54023804d00b2 0x4f400280270052 0x26cc092800b0126 0x120a005c00b000a)) (q (w 0xcfc1f184e10db6 0x1ff43fd8815102e 0x36c32b800f100e 0x142009c00b0cb6) (w 0xaa00ac03b0c2e 0x4943fc803b01ba 0x126c62e4027891e 0x5400540298ca2)))) (q (q (q (w 0x1fe440a8027002b 0x9e00781f9024a 0x2c00a80290f21 0x200409287f9102a) (w 0x1bcc4ff81f90076 0x1ff4013880d0e7a 0x3c00987d30ff6 0x42c2bb8dd4802b)) (q (w 0x14bc33884d0804f 0x2bec1b58637060a 0x9ac13689ff0dd6 0xc8c58b86e312ee) (w 0x83c32d8807004e 0x185c3438cf301ba 0x4943fc88150016 0xec40088090fea))) (q (q (w 0x1fec3fe87d3067a 0x138411e4027801e 0x42c6ea851b0106 0x27fc679820f0646) (w 0x185c3438c9512ee 0x203439e86eb0de6 0xcf400a81f9004e 0x1fe440a80130fa6)) (q (w 0x3c3fe87fb024a 0x3e007813f0076 0x4e0928539109d 0x77a00ac0410091) (w 0x16740ac40278246 0x37bc04c8cdb09be 0x37c07a813103c2 0x3c005803b037a))))) (q (q (q (q (w 0x3ec18c40298206 0x78462080230057 0x2be404c80e5029e 0x13c08180290a8e) (w 0x2c419800f0076 0x13a408981c28047 0x1ed43eb84b7067a 0x213442c886710ae)) (q (w 0x61c01381930206 0x3c005812500c6 0x36b41cc40138026 0x16642ef84471566) (w 0x1d42c2831115f2 0x37bc0e7817d02b2 0x6f42fe80df03c2 0x40c007800b0076))) (q (q (w 0x7840158c40804f 0x3940a78033093a 0x151c57c85730132 0x4c0278103004e) (w 0x20cc007803b0046 0x3d434540138016 0x1992011c00f1066 0x220c47087f100ba)) (q (w 0xec0ee800b0c2e 0x3c02780230026 0x24a009c00b0cb6 0x5cc0078125196a) (w 0x8c0c8800e8047 0x4e02f80128047 0x3da013c177001d 0x50c005402984e2)))) (q (q (q (w 0x1982015c00f0026 0x7f2019c00f0026 0x4c0d5402b8056 0x7f40078037008f) (w 0x39407f88948093 0x139c1bd8227078a 0x22743cc8acd0c36 0x221c44d888d1116)) (q (w 0xdc00986570076 0xac013800f0016 0x3fa026c04903fa 0x6c27c405181ca) (w 0x1a04454879d007a 0x4aa02bc03b103e 0x21bc45d88bd067e 0x139c74740598076))) (q (q (w 0x21f44428797078a 0x32ac014405d90e6 0xa6471891b0f5a 0x18e4bd8e8d0f3d) (w 0xf8c470801b0f55 0x174014833f00c6 0x23aa00dc03b00b2 0x22b447987a11d12)) (q (w 0x15c028801b10ea 0xec0138049009a 0x2c01b80130cae 0x6e015800f03fa) (w 0x89a014c047001d 0x51c30d889500a2 0x21ac443889b1116 0x11e009800f0076))))))) (q (q (q (q (q (q (w 0x14439482e30ca5 0x195c01d85490066 0xce007800b0026 0x12644183e31109) (w 0x238c3838da30021 0x7b40c240118fe6 0x12400883e311c2 0x11c01985b100b2)) (q (w 0x6c08289e90052 0xec0fe86570056 0x2c32d800b006e 0x4f401380308023) (w 0x6e00881250126 0x27a45fd861b0309 0x195c43685b1020a 0x150c661810b02a2))) (q (q (w 0xec011801b032e 0xac09e81730016 0x440498013001e 0x2e005865b024a) (w 0x249432e400f8636 0x20cc3c68183054e 0x4600580ed127e 0x2a009c34f0015)) (q (w 0x874005401b869a 0x9e076800a8047 0x2a014c2ab0015 0x4b4005402b8266) (w 0xce097800a8063 0x2a01bc1290015 0xcc4005403b865e 0x12619a800a808f)))) (q (q (q (w 0x2a026c00f0241 0xa94005402d805a 0x15e193800a80a3 0x2a02cc3510015) (w 0x184c005405d8656 0x1be563800a80c7 0x2a03ac1110015 0x1e0400540798d4a)) (q (w 0x20e08c800a80f7 0x2a046c7210015 0x2db400540938272 0x26651b800a812b) (w 0x2a051c7590015 0x1ddc00540a98a9e 0x2e63c6800a815f 0x2a05dc7af0015))) (q (q (w 0x1eec00540c98f6e 0x36e14c800a81a7 0x2a06fc7c50015 0x93c00540e18d9e) (w 0x3ae6ee800a81cb 0x2a076c15b0015 0x66c00540f185c2 0x3de0ae800a81eb)) (q (w 0x2a07dcb6f0015 0x1f400540fd921e 0x3fe0b4800a80fb 0x2a080c9170015) (w 0x3c0a0410582da 0x446282800a801f 0x2a012c0250015 0x1a7c005411386a6))))) (q (q (q (q (w 0x1ae035800a8233 0x2a08dc9570015 0x2074005411f8652 0x48e374800a8243) (w 0x2a092c2410015 0x6bc00541278306 0x4ae468800a8253 0x2a096c14b0015)) (q (w 0x204005412f836e 0x4c6242800a8103 0x2a060c0c10015 0x75c005407380e6) (w 0x4e6208800a8267 0x2a09dc17f0015 0xf64005407780ee 0x2e1be800a827f))) (q (q (w 0x50648c8e51124d 0x34008854b04dd 0xfbc49d400d983e 0x342a588330552) (w 0x464075400d8022 0x36c3b4401181f6 0x152c41986570552 0xac49f800d0266)) (q (w 0x22ec14b8918801b 0x32240ea40db8282 0xbbc06982c913aa 0x44c32e809d014a) (w 0x49c05c84030106 0x20cc01282a901fa 0x3649f800d004e 0x342a588330255)))) (q (q (q (w 0x1640e7400d927e 0x20bc2fc401b8036 0x214a02bc05700b3 0x21843eb886915de) (w 0x55a069c857000e 0x16401d40fb813a 0x3a408b82ea80b3 0xec009809d039e)) (q (w 0x196c09440e9804e 0x3b401d824d01d2 0x942a680ff00a2 0x9c49f800d0806) (w 0x3b6076893e81d3 0x3ec49d40ff8056 0x3a407f80830a9a 0x1964006408381da))) (q (q (w 0x4043338056801b 0x152c49f88330552 0x3f2006c00d0106 0x3649f800d1066) (w 0x3600680831c55 0x20202bc66700b1 0x11744e040598c2e 0x11c32e864d0bf6)) (q (w 0x117425d84088107 0x20c32c89c117a2 0x20e006804f008e 0x24bc5aa84e90ec1) (w 0x270450b8e650d32 0x17ec2fc844b0a82 0x1974005864d0fd2 0x20c027804700fa)))))) (q (q (q (q (q (w 0x20ac3b5400b840e 0x187417c84eb0c1a 0x34c05a8a670c86 0x1c9c3bf836b06da) (w 0x1d4c3a889f712ba 0x16a45aa83c50b2a 0x2df47328699125e 0x19644e08a151b12)) (q (w 0xcdc03e87130016 0x81c041804f008e 0xa2005c04900ce 0xc32005c00b009e) (w 0x22743ed888d0e5e 0x1f65ee818d1282 0x11745e886550bf5 0x4c401486571382))) (q (q (w 0x20e005800d009e 0x2d6168845d0bf5 0xc542ef80870409 0x20bc1c3867706e6) (w 0x3e4036845d0bf6 0x2d40e781db0b0a 0xb4005800d0cae 0x2704013804f008e)) (q (w 0x1e402780290106 0x2ecc4e0400b809e 0x1d22023c00d0016 0x213c1f488590692) (w 0x2a03cc86910ae 0x2e2c5aa40838056 0xe3450b8e650d32 0x29424e84a10946)))) (q (q (q (w 0x9c0058077013a 0x20c0278659008e 0xd2c5aa40879382 0x2d65be8e650d32) (w 0x23dc3f485410e26 0x17403b802b01e2 0x13c02380270016 0x3c2043c9c1010e)) (q (w 0x34e027800b00ba 0x1a645aa8d75142d 0x64c02587131cca 0x275426481c70162) (w 0x128423e87170ad6 0x25c0468aa3093a 0x2743f488f7014a 0x9c005805d01a6))) (q (q (w 0x21c32b865b008e 0x176041800d009e 0x2702041c4e71015 0x128202ec06700ba) (w 0x15ac4e0809d014a 0x13c02e80f311ee 0x3622043c00b001a 0x17e40098541016a)) (q (w 0x73c151806f0076 0xdc3f481090502 0x11c02e80870e26 0x13c039800b0056) (w 0x43c03d4013801a 0xa441ce8107039e 0x11c009806d010e 0x1e2009c05d001a))))) (q (q (q (q (w 0x1c4c300822700fa 0xcdc2b585fb0942 0xa404e80a50fd2 0x1ec025808111ee) (w 0xac07982cb006e 0x3400986570cb6 0xae005805d009e 0x73c151806f0625)) (q (w 0x4c0bd802b1d06 0x2c02e804f001a 0x4c01b801e8027 0x24a005c00b009e) (w 0x40c066854700b2 0x20c2009c00d0016 0x4841cc8385015a 0x18c0808099039e))) (q (q (w 0xb401284030176 0x6b408182a90372 0x4c154802b825e 0x4e006800b019a) (w 0x2be405481b90d15 0x40c013802d0a8e 0x9e006800b0026 0x2c01380591cb1)) (q (w 0xac0514027801a 0x195c01382a90bfa 0x2e006800b0026 0x4e00580c10d15) (w 0x9e00580c10759 0x2c01380130355 0x25ac042400b801a 0x269c22786eb0aea)))) (q (q (q (w 0x67412d400d84e6 0x9e21789588027 0x22c400682f701d5 0x2c2f080610842) (w 0x1a2c6d0804f1ab6 0x76401181ce801b 0xbbc17a80490132 0x25401c80ea8057)) (q (w 0x1842f0402d81c6 0x3ac0e882f713de 0x22c407180950116 0x1a2c027800d0016) (w 0xc22006c8330ab2 0x54135826d014e 0xe6375872f006f 0x72c0e9821104b5))) (q (q (w 0x4a01dc0c50d86 0x9b434186bd03a6 0x4c18186048027 0xec00a873b12ba) (w 0x250449680c504da 0xe44b580610072 0x5620e84b88027 0x1fc415d852d156d)) (q (w 0x47c66680e51b2a 0x31543e780ef01ba 0x9ac138826d0072 0x20ac458868b05aa) (w 0x195c30b89271206 0x250437586a90dea 0xd1c0f380bc8077 0xdb412c8047856e)))))))) (q (q (q (q (q (w 0x1bac397803b06de 0xb543568941037e 0x249c481882b1162 0xaa01dc6570c2e) (w 0x594061810b00a2 0x2c030803b125a 0x2382015c61711e2 0xfc1e183c50ba2)) (q (w 0x128c3f8849f071a 0x19c42968509156e 0x1cbc37589031056 0xee03081671282) (w 0x365405f80710085 0xec15682bb199a 0x1aa437a892711e2 0x1840b389410dd6))) (q (q (w 0x238201dc7cf0016 0xbe0178043820a 0x1f3c06e803b0216 0x9c4136801318aa) (w 0x22c42b082d504d6 0x249c47889031056 0x2be430b89190cae 0x3401585471752)) (q (w 0x1840b3804f0d16 0x11c1b8403b8016 0x1cbc01d8d2d07da 0x18416a81671282) (w 0x240c41588b10016 0x195c30b892711e2 0x13201dc04f001a 0x20a023c4e709ee)))) (q (q (q (w 0x34840fa801d0946 0x10c026c061078a 0x3440008019008e 0x30c4af86910d3a) (w 0x20ac49385610026 0x2c16a89191206 0x138408880be8003 0x17bc2c78d208033)) (q (w 0x744225838d04b6 0x1d9c179849d093e 0xabc251815f003a 0x1e4c3c4877f05ee) (w 0xd1400c86451462 0x2c03080010c0e 0x30c48c892711e2 0x401781648003))) (q (q (w 0x249c478800b00c2 0xac01d802d0186 0x185c310868b1162 0x184027800d0cae) (w 0x1784006865b0016 0xb2000c5591066 0x368434588b104e6 0x1a2a006c04f0016)) (q (w 0x13c006804b0cfe 0x14407b400d8002 0x3600688328033 0x23c44708569124d) (w 0x2ecc04c8318803b 0xdfc02889c301d6 0x1a2c1cb8bd1004e 0x13342258b34804f))))) (q (q (q (q (w 0xb0459483c3070e 0x14c4f08c550876 0x7405f873b0e5e 0x240c41588b10cae) (w 0x128c2a38ba9072e 0x185c470868b17a2 0x9c345835f0cb6 0x4006804f0016)) (q (w 0x602f85591066 0x12401180110d15 0x13c005801900a2 0x48a000c0010066) (w 0x2704000893f0a92 0x42a4812c801b 0x201c24d873e8023 0x81c08580fc8033))) (q (q (w 0x64030857f0b82 0x2c1398001004a 0x4fc030811c804f 0x9c17b880d00d2) (w 0x4012800b04e6 0x9e09a89b7126a 0x594061810b00d5 0x4012800b125a)) (q (w 0x4012800b00c2 0x4432c80268057 0x602013c00d0cae 0x223444387b90faa) (w 0x1ed401b8868805b 0xe2017c85b10b2 0x30ac60b87c711ea 0x1cbc6a9802f0c4e)))) (q (q (w 0x1ab44a081bf0dd6 0xbe0308371125a 0x21a40038ab70fad 0x1f5c6e486ea806f) (w 0x199c417813e8077 0xaa42a480af0146 0x344db80438002 0x81c09c4047804e)) (q (w 0x7140e8836104b6 0x1d405d813f038e 0x18a024c00b0002 0x81c12d81d10236) (w 0xbdc1b583370172 0x25040df86eb0092 0x94030802b0d5a 0x12e021800b0002)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,115),(1,12215115830),(2,1761313),(3,123707273224246),(4,986406528108871734),(5,46),(6,1925302),(7,711637466708893728),(8,1925351),(9,93545879718851571368623392239188739727705545252266009),(10,19940448417921372654668027041166229528),(11,1884193),(12,37221588879062948417271626608440246302),(13,12684951709),(14,106394770294026688340361248),(15,86871888511009),(16,3416411),(17,15772000427),(18,12281856078),(19,139103992791192),(20,1466482),(21,157242443956255),(22,594278926303624104530109915167),(23,2810206992014501436103046478338236361671434262),(24,14698127515),(25,1302683),(26,15436538015),(27,792357795771133621612812091424),(28,560806111901621871709627116021657440092185),(29,794812517101953753096770732063),(30,15034138720),(31,23879015370789649801011222),(32,12987070831176561827872),(33,138554237575351),(34,8523409192380924551282),(35,129203220709440),(36,11142968454082853265422),(37,9298217459671722360863),(38,2397534299033552442948245254809659668798111775),(42,15033679905),(43,1135031362858074226),(45,120408737988662),(49,100616455241842),(50,4237620726065064683823065261805323755931107360),(51,1490977),(53,100615649935474),(59,131955824672880),(63,120408738046066),(68,571994494771501847447356047391),(71,824258247879999602),(72,118761685926041),(77,1058472920723677298),(79,8523382168583600185458),(80,1058472921126355058),(81,1135031363327942770),(83,3925101312742167678799194081404364583195639833),(85,14508844018487257410486286),(91,968374535802732574),(93,101167352037490),(100,9298212956629770772594),(101,963870386419859479),(109,896344759403309165137561002026),(111,1058449278807416946),(112,14765744242),(122,103366375219314),(123,128654807089199),(128,103366375194738),(130,128657558978607),(134,4868288391182880671931786162724896),(138,1040455772025569327),(146,100616924930162),(154,123155906756641),(155,63774416067403188022100000),(156,100616723734642),(157,138550747037810),(158,704545),(162,127008022913138),(188,1040449725315358735),(223,3481903),(228,4462667441652123926058495919726737),(230,71032915266509249379713071),(245,101716906573991),(248,1040445324047302711),(250,534855082268526168386226962446),(253,131956832207031),(275,1753174),(280,1302583),(281,3166841946426044148029137236295895989476368410),(315,8892371096552592826482),(340,12282388594),(370,8301854571868054609943),(395,12322785372643577421855),(436,309521583996838996413585424416),(440,19647110820264355939139598),(444,126458871078976),(447,119311441690777),(466,12215058489),(473,1049459124130234482),(491,542281209391555010140188172302),(497,37783396411922745173442592),(498,34155069282441135797829663),(543,132505379938449),(552,118211795902578),(556,120410953375858),(558,14430134386),(587,1040455223410811022),(598,123159664853081),(653,990912328974418034),(656,37782879903088132489469969),(666,19647073926784454924361742),(676,129208120270962),(677,15705358563),(686,134154848264306),(692,12987070831177367224352),(699,986406526230118514),(748,1085484072322023622),(773,128657223237738),(792,86871620124705),(793,23878683261842879380979743),(819,124259109585010),(826,986407080079966322),(829,972895730301067417),(835,14362591262),(844,13825917006),(848,3416349),(890,3416445),(898,1080990369439998064),(902,8634058129426230091926),(904,3481935),(905,12215107614),(908,9335110971468507898056),(916,1135031363327901810),(934,2973999),(942,109412398870107956041179215),(953,43221496380180544797007894),(961,8634058125577939419334),(980,1589870727778402336),(995,126456052252696),(1002,1080977166776803392),(1012,1277980),(1036,7932924208287813410846),(1042,1053962723757842546),(1088,968391028141899890),(1108,14631485530),(1126,792352958149339777467081490464),(1138,7600878300365559554063),(1157,128658296979562),(1173,104580717454792650750689306),(1174,10551893420373096783894),(1180,123159866613912),(1181,1884374),(1183,1884342),(1184,3383583),(1235,11806425149669892284448),(1241,16107880560),(1243,1884224),(1248,1753270),(1258,138554908508345),(1261,10551974489564368805902),(1266,14508844000472858901004302),(1276,138552827887740),(1279,3514721),(1290,1491008),(1291,15033876576),(1329,3416427),(1371,11806479192865420607517),(1385,1040449725517127830),(1406,36574175444396339576037408),(1411,9298140884736309698590),(1428,70730683825120790760251596),(1450,14631223386),(1470,16912924796),(1474,8855364983771751915550),(1512,127008090284239),(1517,1288114707726852110),(1520,12215091228),(1529,309517351944682983435171766286),(1546,126457663111246),(1547,126458871070816),(1551,15436791990),(1554,12987070831177165439005),(1557,138553901629564),(1579,12322906976431257542670),(1613,8855364996965891448886),(1624,2398328957001978265617),(1641,968375087236792473),(1645,124806650757288),(1686,23878056036510077672480790),(1714,15436333086),(1719,1753152),(1722,32342344752912628957028366),(1732,16107618416),(1738,1134992876058189917),(1739,264946977058585738679398121486),(1802,131956831871073),(1842,15704965226),(1844,126458468417626)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2568065 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x12c027c0431ac9 0x9c0068135008e 0x269c03b893a8097 0x6fc375804905ee) (w 0x18401586ad1282 0x13c00080250016 0x196c0138043008e 0x10c00b800d0096)) (q (w 0x222a00bc027001a 0x315c1c684a30cea 0x400583170a66 0xf940868a16804f) (w 0x1a6400080770016 0x285409a89c10cae 0xe44a089da808f 0x18cc48187cf1056))) (q (q (w 0x15a2025c0610c3a 0x4c42b84b70f52 0x216c3da800910ce 0x39945be804b1036) (w 0x2c00083a5142e 0x4d400b86990ac2 0x29a025c047142a 0x2ac39783070416)) (q (w 0x59c009894106e2 0x239442987b510b2 0x182c314881b10b6 0x12c11380cb13f2) (w 0x2c00b8561008e 0xba009ca15026a 0x34b2017c2fd018e 0xfc4a085650072)))) (q (q (q (w 0x4dc2504039925a 0x1340fa838d0946 0x139c1e280390186 0x216c004885f1cd2) (w 0x305c3e3802f1036 0x2c030890b1856 0x5c0238c150002 0x307c0098a15026a)) (q (w 0x1964009c7130026 0xf9432d8076805f 0x1f5a01cc0010016 0x24003885717e6) (w 0x18401c886110d2 0x285434c80010016 0x27040098017005e 0x1f52004c71300ce))) (q (q (w 0x2c03080270cae 0x1ab43888001004a 0x4e01589410e5e 0x4c44486570059) (w 0x5c005888d112a 0x2ea013c1350012 0x269c12c82f703a2 0xb6000800b04e6)) (q (w 0xbe000865700ed 0xbe01786571365 0x6fc3758027005a 0xac03086ad1282) (w 0x400480250016 0x195c4084027826a 0xaa400588190032 0x4d40008009004a))))) (q (q (q (q (w 0x9c34380270ffa 0x9e00081448033 0x9c2a587290091 0x18400c82a9002e) (w 0x6fc00080250016 0x2409a802b0d5a 0x22a401880f6804f 0xf461285690fd2)) (q (w 0x25043978027095a 0xaa400580170056 0x2400c813b026a 0x405b40198002) (w 0x6600480190d0e 0x15a013c1050015 0x1d742ca8541040e 0x225a01cc3c50b52))) (q (q (w 0x9c44580390cb6 0xaa444a86590276 0x298c00c8001004a 0x24002802b0d52) (w 0xb2013c7fd002e 0x1ab44a081bf0dd6 0x94005802b00c2 0x3d43e9402d8002)) (q (w 0xda401cc3370692 0x196409d85a9102a 0x9c139802d101e 0x2c002865b00ee) (w 0x6400b80090002 0x26ca013cd6f002f 0x18c201ec02d0cb6 0x6401e813d0c36)))) (q (q (q (w 0x1a1c0138009002e 0x8c40014009802e 0xc1188008802f 0x440fd40198012) (w 0xcc07b40278032 0xaa4004803d8016 0x9e01380010032 0xf201ac0430069)) (q (w 0xd601a80010552 0x6401386570012 0x6400480350cb2 0x2c0e6893e8013) (w 0x240008403004a 0x1c641c981148033 0x9400585490cce 0x401480010806))) (q (q (w 0x9400c8c1e804f 0x2401380010806 0x100c0128a148033 0x13840708782804f) (w 0x27fc299852f0832 0x9c4d38a170de6 0xe5c00580771272 0x941d28bd10946)) (q (w 0xa600080090806 0x9449f80190cb2 0x195c00080090806 0x2420180251382) (w 0x196409a40198002 0x9c00440198032 0x22447840278002 0x944e0807f008a)))))) (q (q (q (q (q (w 0x125a01ac0010806 0x1dc01482730ee6 0x940e68027074a 0x2400580010806) (w 0x2ca432d89388053 0x18743d5803d8876 0xf43ca403f97a2 0xe946588029007e)) (q (w 0x2f4400581cd004e 0x420180251382 0xea014c009006a 0x13241728037000e) (w 0x2b4c386844b08a2 0xd45aa80290186 0x27045be81cd17a2 0x941d280190016))) (q (q (w 0x2400080270806 0x2420180250e26 0x100c012893f0002 0x9403380010012) (w 0x1e00080090806 0x9400381f10005 0x24fc00080090806 0x40048403004a)) (q (w 0x2704000809a8007 0x279416c8370800f 0x6601689b68013 0x1c1400c8e15100d) (w 0xde2008c00d0022 0x49401185bb119a 0xc4418780a319b6 0x6fc375804905ee)))) (q (q (q (w 0xac03086ad1282 0x10c01280030016 0x3400880010cae 0x3432b80431aca) (w 0x1c49f400d8022 0xc22e8090800f 0x28449f40118002 0x1e0068001000e)) (q (w 0x26da006c6590019 0x8c06f824d119a 0xc3c0518cdb024a 0x1bac02482f70622) (w 0x1843568941037e 0x401280030056 0x10c6b280430016 0x19c003c007001a))) (q (q (w 0x6606a8002801b 0x18c177808f03d5 0xaa409c80230032 0x7c00680030002) (w 0x89a003c001000e 0x3606180cf0aee 0x1a640bc85350011 0x27046c483e504e6)) (q (w 0x260058003142a 0x406b845d15a5 0x326c4e080198006 0x2164433886315fa) (w 0x260058009109e 0x2f6c00640238cae 0x13842d38064801b 0x1bd41d9851b0bbe))))) (q (q (q (q (w 0x9e4a0872f0d52 0xd246128233156d 0x42c0188be11b2a 0x1a84375872f004e) (w 0x240c5be86a91282 0x1064134807f1056 0x9c006892c804f 0x1841eb841b083a)) (q (w 0x285450b86990c66 0x116400480230016 0x27c1bf400d8002 0xc000800d17a2) (w 0x36000805b1382 0x7402084630029 0x1c4439784cd080e 0x1aa435689410042))) (q (q (w 0xdfa00ac90309ce 0x22040fa843f0392 0x42c00a892d0186 0x365c13487f10f56) (w 0x18cc1e28d750a42 0x39c000800b00c2 0x139c30e84870006 0xf0c09b8ad2802b)) (q (w 0x128c25e85d901ae 0x5434c8bd1072e 0x39945aa8b7d09ce 0xc13b8a15142e) (w 0x8c00680090002 0x55200ac9c1000e 0x1e5408581a70166 0x239442985211b2e)))) (q (q (q (w 0x6427380030016 0x270442b800104ee 0xf8c19b83490fae 0x219c434885709ce) (w 0x54427885910c2 0x1c0048023001a 0x2222004c713127e 0x226c44a861b0026)) (q (w 0x40128403111a 0x34016802e801b 0x2092006c0070012 0x100c08240138002) (w 0x560058001004a 0x1572007c00f044d 0x334c035888113aa 0x4154800301ba))) (q (q (w 0x6400788a88033 0x1c006813b002a 0x1a1a006c0010012 0x2e1457e400f8026) (w 0x100c40a86571022 0x560058001004a 0x4ec583803907c5 0x201c40a800f002a)) (q (w 0x4004800d0ffa 0xc440644009800e 0x22006c0030002 0x1304008400980aa) (w 0x3e00489c10006 0x3c6b7802d1365 0xb4085892a8023 0x4c03b806b093a))))))) (q (q (q (w 0x8400884c101ba 0x24001802b0d52 0x3c0128403000e 0x6c08040118002) (w 0x1d3412b40138062 0x26cc30d827301b6 0x3410380131ade 0x4f400f86590272)) (q (w 0x100c32d8011000a 0x2c03080070012 0x16000800f004a 0x19ec031856b0145) (w 0x130406e8cd30cb2 0x1a1c00082a90006 0x35940028009001e 0x1e00b8005800a))) (w 0x1c06c803300d5 0x18001000a 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H1_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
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
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z896 := (m.upC 17 0 [21, 49] (by decide))
  have Z898 := (m.upC 17 0 [25, 49] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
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
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [37, 49] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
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
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2178 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2186 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2190 := (m.upC 42 0 [34, 58, 10] (by decide))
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
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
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
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2603 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2614 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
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
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2915 := (m.upC 56 0 [57, 58, 40] (by decide))
  have Z2916 := (m.upC 56 0 [57, 58, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [58, 40, 24] (by decide))
  have Z2937 := (m.lowC 56 0 [57, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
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
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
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
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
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
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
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
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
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
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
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
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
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
  intro h59 h67 h69 h73 h96 h97 h124 h128
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := posOk (f:=f) (i:=73) ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mpr h73)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u81 := (R u73 (R u65 Z31 65) 73)
  have u9 := (R u73 Z406 73)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u123 := (R u59 Z3018 59)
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
  have u95 := (R u128 (R u127 Z3252 127) 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2568065 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3969,(R u1 Z8 1),(R u1 Z8 1)⟩,(R u82 Z1011 82),Z1955,Z2965⟩,⟨⟨Z382,Z4062,Z382,Z382⟩,Z1211,(R u98 Z2160 98),Z3375⟩,⟨⟨Z613,Z4148,Z613,Z613⟩,Z1404,Z2358,Z3639⟩,⟨Z784,(R u34 (R Z1729 u2 2) 34),Z2671,Z3874⟩⟩,⟨⟨⟨Z147,Z3997,Z147,Z147⟩,(R (R Z1070 u69 69) u81 81),Z2019,(R u63 (R u59 Z3030 59) 63)⟩,⟨⟨(R u73 (R u65 Z447 65) 73),Z4083,(R u73 (R u65 Z447 65) 73),(R u73 (R u65 Z447 65) 73)⟩,Z1268,(R (R Z2222 u111 111) u123 123),Z3452⟩,⟨⟨(R Z643 u9 9),Z4164,(R Z643 u9 9),(R Z643 u9 9)⟩,(R (R Z1470 u31 31) u61 61),Z2380,Z3733⟩,⟨Z808,(R u34 Z1801 34),(R (R Z2748 u119 119) u125 125),Z3909⟩⟩,⟨⟨⟨(R Z272 u2 2),Z4028,(R Z272 u2 2),(R Z272 u2 2)⟩,(R u82 Z1108 82),Z2054,(R (R Z3198 u61 61) u64 64)⟩,⟨⟨(R Z511 u66 66),Z4115,(R Z511 u66 66),(R Z511 u66 66)⟩,(R u18 Z1308 18),Z2256,Z3505⟩,⟨Z694,Z1507,Z2488,Z3769⟩,⟨(R u18 Z898 18),(R u98 Z1841 98),Z2789,Z3931⟩⟩,⟨⟨⟨Z320,Z4045,Z320,Z320⟩,(R (R Z1177 u95 95) u119 119),Z2117,Z3318⟩,⟨⟨(R u73 Z551 73),(R Z4131 u124 124),(R u73 Z551 73),(R u73 Z551 73)⟩,(R u59 Z1361 59),Z2329,Z3594⟩,⟨(R Z746 u47 47),(R Z1552 u96 96),Z2594,Z3830⟩,⟨(R (R Z967 u67 67) u81 81),(R u34 Z1912 34),Z2912,Z3951⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3973,(R u1 Z89 1),(R u1 Z89 1)⟩,Z1025,(R (R Z1983 u47 47) u55 55),Z2977⟩,⟨⟨Z388,(R Z4068 u96 96),Z388,Z388⟩,Z1218,(R u59 Z2173 59),Z3417⟩,⟨⟨Z617,Z4152,Z617,Z617⟩,Z1412,Z2363,Z3661⟩,⟨Z788,(R u98 Z1742 98),(R Z2697 u124 124),Z3879⟩⟩,⟨⟨⟨Z185,Z4011,Z185,Z185⟩,(R u18 Z1077 18),Z2028,(R u63 (R u59 Z3037 59) 63)⟩,⟨⟨(R u73 Z455 73),Z4103,(R u73 Z455 73),(R u73 Z455 73)⟩,(R u73 Z1277 73),Z2229,Z3462⟩,⟨(R u73 Z650 73),Z1479,Z2448,Z3741⟩,⟨Z816,(R u34 Z1811 34),Z2755,Z3915⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),(R Z4032 u124 124),(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,(R u82 Z1115 82),Z2063,(R u128 Z3214 128)⟩,⟨⟨Z519,Z4119,Z519,Z519⟩,(R u82 Z1325 82),(R Z2275 u124 124),Z3525⟩,⟨Z706,Z1516,Z2525,Z3800⟩,⟨(R u82 Z909 82),Z1874,Z2804,Z3935⟩⟩,⟨⟨⟨Z346,Z4049,Z346,Z346⟩,Z1182,(R u34 Z2128 34),Z3323⟩,⟨⟨Z581,Z4135,Z581,Z581⟩,Z1381,Z2333,Z3613⟩,⟨(R Z772 u111 111),(R (R Z1628 u31 31) u64 64),Z2630,Z3848⟩,⟨(R u18 Z974 18),(R u34 Z1923 34),Z2922,Z3955⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3977,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1039,(R (R Z2005 u111 111) u119 119),Z2998⟩,⟨⟨Z404,(R Z4072 u96 96),Z404,Z404⟩,(R Z1234 u96 96),(R u59 Z2190 59),Z3428⟩,⟨⟨Z622,(R Z4156 u124 124),Z622,Z622⟩,Z1428,Z2370,Z3684⟩,⟨Z792,Z1777,(R (R Z2721 u55 55) u61 61),Z3897⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z4019 u96 96),(R u1 Z200 1),(R u1 Z200 1)⟩,(R u18 Z1087 18),Z2041,(R u59 Z3075 59)⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z4107,(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,(R u18 Z1293 18),Z2236,Z3467⟩,⟨(R u73 Z657 73),(R (R Z1496 u95 95) u125 125),(R (R Z2459 u47 47) u64 64),Z3759⟩,⟨(R Z829 u96 96),(R u98 Z1827 98),Z2768,Z3919⟩⟩,⟨⟨⟨Z307,Z4036,Z307,Z307⟩,Z1129,Z2093,Z3220⟩,⟨⟨(R Z536 u9 9),Z4123,(R Z536 u9 9),(R Z536 u9 9)⟩,(R u82 Z1332 82),(R (R Z2300 u47 47) u61 61),Z3542⟩,⟨Z718,Z1534,(R u34 (R u18 Z2551 18) 34),Z3808⟩,⟨Z917,Z1886,(R (R Z2881 u55 55) u64 64),Z3939⟩⟩,⟨⟨⟨(R (R Z352 u67 67) u69 69),Z4054,(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,Z1190,(R u34 Z2137 34),Z3328⟩,⟨⟨Z598,(R Z4139 u124 124),Z598,Z598⟩,(R Z1391 u123 123),Z2342,Z3617⟩,⟨(R (R Z776 u95 95) u111 111),(R Z1632 u64 64),(R (R Z2645 u119 119) u123 123),Z3856⟩,⟨(R u82 Z997 82),(R u98 Z1936 98),Z2946,(R Z3959 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z3981,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1051,Z2011,(R u63 (R u59 Z3023 59) 63)⟩,⟨⟨(R u73 (R u65 Z440 65) 73),(R Z4076 u96 96),(R u73 (R u65 Z440 65) 73),(R u73 (R u65 Z440 65) 73)⟩,Z1262,Z2211,Z3441⟩,⟨⟨Z634,(R Z4160 u124 124),Z634,Z634⟩,(R (R Z1446 u96 96) u124 124),Z2376,Z3703⟩,⟨Z797,(R (R Z1794 u67 67) u97 97),Z2733,(R Z3903 u96 96)⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4024,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u18 Z1094 18),Z2046,Z3085⟩,⟨⟨(R u73 Z491 73),Z4111,(R u73 Z491 73),(R u73 Z491 73)⟩,(R u18 Z1302 18),Z2247,Z3495⟩,⟨Z676,Z1501,(R u128 Z2477 128),Z3763⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1837 98),Z2782,(R Z3925 u96 96)⟩⟩,⟨⟨⟨Z314,Z4041,Z314,Z314⟩,(R (R Z1154 u31 31) u55 55),Z2102,(R u128 (R u127 Z3293 127) 128)⟩,⟨⟨Z544,Z4127,Z544,Z544⟩,(R u59 Z1350 59),(R (R Z2323 u111 111) u125 125),Z3561⟩,⟨Z722,Z1546,(R u98 (R u82 Z2577 82) 98),Z3823⟩,⟨Z952,(R (R Z1903 u69 69) u97 97),(R u128 Z2900 128),Z3945⟩⟩,⟨⟨⟨Z366,Z4058,Z366,Z366⟩,Z1197,(R u98 Z2151 98),Z3339⟩,⟨⟨Z607,Z4143,Z607,Z607⟩,Z1395,Z2351,Z3632⟩,⟨Z780,(R u34 (R u1 Z1669 1) 34),Z2664,Z3864⟩,⟨(R u82 Z1007 82),(R u98 Z1943 98),(R (R Z2960 u123 123) u125 125),Z3964⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3970,(R u1 Z10 1),(R u1 Z10 1)⟩,(R u82 Z1012 82),Z1958,Z2966⟩,⟨⟨Z383,(R Z4063 u124 124),Z383,Z383⟩,Z1212,(R u98 Z2161 98),Z3399⟩,⟨⟨Z614,(R Z4149 u124 124),Z614,Z614⟩,Z1406,Z2359,Z3641⟩,⟨Z785,(R u98 Z1735 98),Z2679,Z3875⟩⟩,⟨⟨⟨Z148,Z4005,Z148,Z148⟩,(R (R Z1072 u69 69) u81 81),Z2020,(R u63 (R u59 Z3031 59) 63)⟩,⟨⟨(R u73 (R u65 Z449 65) 73),Z4091,(R u73 (R u65 Z449 65) 73),(R u73 (R u65 Z449 65) 73)⟩,(R u73 Z1271 73),Z2223,Z3456⟩,⟨⟨(R u73 Z645 73),(R Z4165 u124 124),(R u73 Z645 73),(R u73 Z645 73)⟩,(R (R Z1471 u31 31) u61 61),Z2381,Z3735⟩,⟨Z810,(R u34 Z1802 34),(R (R Z2750 u119 119) u125 125),Z3912⟩⟩,⟨⟨⟨Z287,Z4029,Z287,Z287⟩,(R u82 Z1109 82),Z2055,(R (R Z3199 u61 61) u64 64)⟩,⟨⟨Z512,Z4116,Z512,Z512⟩,(R u82 Z1316 82),Z2258,Z3506⟩,⟨Z695,Z1510,Z2511,Z3773⟩,⟨(R u18 (R Z900 u2 2) 18),Z1852,Z2793,Z3932⟩⟩,⟨⟨⟨Z334,Z4046,Z334,Z334⟩,(R (R Z1179 u95 95) u119 119),(R u34 Z2119 34),Z3319⟩,⟨⟨(R u73 Z554 73),Z4132,(R u73 Z554 73),(R u73 Z554 73)⟩,Z1369,Z2330,Z3595⟩,⟨(R (R Z747 u31 31) u47 47),Z1617,(R u59 Z2603 59),Z3831⟩,⟨Z970,(R u34 Z1916 34),(R u59 Z2914 59),Z3952⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),Z3974,(R u1 Z90 1),(R u1 Z90 1)⟩,Z1027,(R (R Z1984 u47 47) u55 55),Z2978⟩,⟨⟨Z392,(R Z4069 u96 96),Z392,Z392⟩,Z1224,(R u59 Z2178 59),Z3422⟩,⟨⟨Z618,Z4153,Z618,Z618⟩,Z1413,Z2364,Z3670⟩,⟨Z789,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R Z2699 u124 124),Z3881⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),(R Z4013 u124 124),(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,(R u18 Z1081 18),Z2031,(R u59 Z3042 59)⟩,⟨⟨Z459,Z4104,Z459,Z459⟩,(R u73 Z1280 73),Z2230,Z3463⟩,⟨(R u73 Z651 73),Z1481,(R (R Z2456 u47 47) u64 64),Z3745⟩,⟨Z818,(R u34 Z1813 34),Z2756,(R Z3916 u124 124)⟩⟩,⟨⟨⟨Z300,Z4033,Z300,Z300⟩,(R u82 Z1119 82),Z2064,(R u128 Z3215 128)⟩,⟨⟨Z522,Z4120,Z522,Z522⟩,(R u82 Z1328 82),Z2276,Z3536⟩,⟨Z707,Z1525,(R (R Z2537 u81 81) u97 97),Z3801⟩,⟨(R u82 Z910 82),Z1875,Z2805,Z3936⟩⟩,⟨⟨⟨(R (R Z347 u67 67) u69 69),(R Z4050 u96 96),(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,Z1184,(R u34 Z2131 34),Z3324⟩,⟨⟨Z588,Z4136,Z588,Z588⟩,(R Z1388 u95 95),Z2335,Z3614⟩,⟨(R (R Z773 u95 95) u111 111),(R (R Z1629 u31 31) u64 64),Z2636,Z3849⟩,⟨(R u18 Z981 18),(R u34 Z1924 34),(R u59 Z2927 59),Z3956⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3978,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1043,(R (R Z2008 u111 111) u119 119),Z3001⟩,⟨⟨Z405,(R Z4073 u96 96),Z405,Z405⟩,Z1235,Z2198,Z3432⟩,⟨⟨Z628,Z4157,Z628,Z628⟩,(R (R Z1442 u96 96) u124 124),Z2371,Z3686⟩,⟨Z793,Z1778,(R (R Z2722 u55 55) u61 61),Z3900⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4020,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u18 Z1088 18),Z2042,(R u59 Z3079 59)⟩,⟨⟨(R u73 Z486 73),Z4108,(R u73 Z486 73),(R u73 Z486 73)⟩,(R u18 Z1296 18),Z2240,Z3488⟩,⟨(R u73 Z663 73),(R (R Z1497 u95 95) u125 125),(R (R Z2460 u47 47) u64 64),Z3760⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1828 98),Z2776,Z3922⟩⟩,⟨⟨⟨Z308,Z4038,Z308,Z308⟩,Z1132,(R u73 Z2094 73),Z3222⟩,⟨⟨(R u73 Z539 73),Z4124,(R u73 Z539 73),(R u73 Z539 73)⟩,Z1337,(R (R Z2302 u47 47) u61 61),Z3543⟩,⟨Z719,Z1535,(R u34 (R u18 Z2557 18) 34),Z3809⟩,⟨Z941,Z1892,(R (R Z2883 u55 55) u64 64),Z3940⟩⟩,⟨⟨⟨Z353,Z4055,Z353,Z353⟩,Z1191,Z2140,Z3331⟩,⟨⟨Z599,Z4140,Z599,Z599⟩,(R (R Z1392 u95 95) u123 123),Z2343,Z3618⟩,⟨Z777,(R u34 (R u1 Z1663 1) 34),(R (R Z2646 u119 119) u123 123),Z3857⟩,⟨(R u82 Z998 82),(R u98 Z1937 98),Z2947,Z3960⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z3983,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1053,Z2013,(R u63 (R u59 Z3024 59) 63)⟩,⟨⟨(R u73 (R u65 Z441 65) 73),(R (R Z4077 u96 96) u124 124),(R u73 (R u65 Z441 65) 73),(R u73 (R u65 Z441 65) 73)⟩,(R u73 Z1264 73),(R (R Z2217 u111 111) u123 123),Z3445⟩,⟨⟨Z638,Z4161,Z638,Z638⟩,Z1447,Z2377,Z3706⟩,⟨Z804,(R (R Z1795 u67 67) u97 97),Z2736,Z3906⟩⟩,⟨⟨⟨Z247,Z4025,Z247,Z247⟩,(R u18 Z1095 18),Z2047,Z3091⟩,⟨⟨(R u73 Z492 73),(R Z4112 u124 124),(R u73 Z492 73),(R u73 Z492 73)⟩,(R u18 Z1303 18),Z2250,Z3496⟩,⟨Z688,Z1502,(R u128 Z2478 128),Z3764⟩,⟨(R u18 Z891 18),(R u98 Z1838 98),Z2783,Z3928⟩⟩,⟨⟨⟨Z315,Z4042,Z315,Z315⟩,(R (R Z1155 u31 31) u55 55),(R u73 Z2103 73),(R u128 (R u127 Z3298 127) 128)⟩,⟨⟨Z545,Z4128,Z545,Z545⟩,(R u59 Z1351 59),(R (R Z2325 u111 111) u125 125),Z3582⟩,⟨Z723,(R Z1548 u96 96),(R u98 (R u82 Z2583 82) 98),Z3826⟩,⟨Z961,(R (R Z1904 u69 69) u97 97),(R u128 Z2903 128),(R Z3946 u96 96)⟩⟩,⟨⟨⟨Z377,Z4059,Z377,Z377⟩,Z1199,(R u98 Z2154 98),Z3341⟩,⟨⟨Z610,Z4144,Z610,Z610⟩,Z1399,Z2354,Z3633⟩,⟨Z781,(R u34 Z1720 34),Z2665,Z3866⟩,⟨(R u82 Z1008 82),(R u98 Z1944 98),(R (R Z2961 u123 123) u125 125),Z3965⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3971,(R u1 Z11 1),(R u1 Z11 1)⟩,Z1021,(R (R Z1979 u47 47) u55 55),Z2971⟩,⟨⟨Z385,Z4064,Z385,Z385⟩,Z1214,Z2166,Z3412⟩,⟨⟨Z615,(R Z4150 u124 124),Z615,Z615⟩,Z1407,Z2361,Z3644⟩,⟨Z786,(R u98 Z1736 98),Z2680,Z3877⟩⟩,⟨⟨⟨(R Z164 u2 2),Z4007,(R Z164 u2 2),(R Z164 u2 2)⟩,(R (R Z1074 u69 69) u81 81),Z2021,(R u63 (R u59 Z3035 59) 63)⟩,⟨⟨(R u73 (R u65 Z450 65) 73),Z4097,(R u73 (R u65 Z450 65) 73),(R u73 (R u65 Z450 65) 73)⟩,(R u73 Z1273 73),Z2224,Z3458⟩,⟨⟨Z647,Z4166,Z647,Z647⟩,(R (R Z1473 u31 31) u61 61),Z2435,Z3738⟩,⟨Z812,(R u34 Z1803 34),(R (R Z2752 u119 119) u125 125),Z3913⟩⟩,⟨⟨⟨Z288,Z4030,Z288,Z288⟩,(R u82 Z1113 82),Z2056,(R (R Z3200 u61 61) u64 64)⟩,⟨⟨Z517,Z4117,Z517,Z517⟩,(R u82 Z1319 82),Z2262,Z3517⟩,⟨Z701,Z1513,Z2512,Z3774⟩,⟨(R u82 Z906 82),Z1866,Z2795,Z3933⟩⟩,⟨⟨⟨Z335,Z4047,Z335,Z335⟩,(R (R Z1180 u95 95) u119 119),(R u34 Z2125 34),Z3321⟩,⟨⟨Z557,Z4133,Z557,Z557⟩,Z1370,Z2331,Z3596⟩,⟨(R (R Z748 u31 31) u47 47),Z1623,(R u59 Z2614 59),Z3832⟩,⟨(R u18 Z971 18),(R u34 Z1918 34),(R u59 Z2915 59),Z3953⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z3975,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1032,Z1988,Z2989⟩,⟨⟨Z401,(R Z4070 u96 96),Z401,Z401⟩,Z1227,(R u59 Z2180 59),Z3424⟩,⟨⟨Z620,Z4154,Z620,Z620⟩,Z1418,Z2365,Z3680⟩,⟨Z790,Z1746,Z2700,Z3895⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z4017,(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,(R u18 Z1082 18),Z2039,(R u59 Z3073 59)⟩,⟨⟨(R (R Z480 u2 2) u9 9),Z4105,(R (R Z480 u2 2) u9 9),(R (R Z480 u2 2) u9 9)⟩,Z1288,Z2233,Z3464⟩,⟨Z654,(R Z1494 u95 95),(R Z2457 u47 47),Z3756⟩,⟨Z821,(R u34 Z1815 34),Z2757,Z3917⟩⟩,⟨⟨⟨Z302,Z4034,Z302,Z302⟩,(R u82 Z1120 82),(R Z2088 u9 9),(R u128 Z3216 128)⟩,⟨⟨Z529,Z4121,Z529,Z529⟩,(R u82 Z1329 82),(R (R Z2297 u47 47) u61 61),Z3538⟩,⟨Z709,Z1532,(R (R Z2538 u81 81) u97 97),Z3803⟩,⟨(R u82 Z914 82),Z1880,Z2859,Z3937⟩⟩,⟨⟨⟨(R (R Z348 u67 67) u69 69),Z4051,(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,Z1187,(R u34 Z2132 34),Z3325⟩,⟨⟨Z590,Z4137,Z590,Z590⟩,(R (R Z1389 u95 95) u123 123),Z2339,Z3615⟩,⟨(R (R Z774 u95 95) u111 111),(R (R Z1630 u31 31) u64 64),(R (R Z2641 u119 119) u123 123),Z3854⟩,⟨(R u18 Z982 18),Z1925,(R u59 Z2928 59),Z3957⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),(R Z3979 u124 124),(R u1 Z101 1),(R u1 Z101 1)⟩,Z1044,(R (R Z2009 u111 111) u119 119),(R Z3017 u124 124)⟩,⟨⟨(R u73 (R u65 Z434 65) 73),(R Z4074 u96 96),(R u73 (R u65 Z434 65) 73),(R u73 (R u65 Z434 65) 73)⟩,Z1242,Z2200,Z3434⟩,⟨⟨Z632,Z4158,Z632,Z632⟩,(R (R Z1443 u96 96) u124 124),Z2374,Z3688⟩,⟨Z794,Z1780,(R (R Z2724 u55 55) u61 61),Z3901⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4022,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u18 Z1089 18),Z2043,(R u59 Z3080 59)⟩,⟨⟨(R u73 Z488 73),Z4109,(R u73 Z488 73),(R u73 Z488 73)⟩,(R u18 Z1297 18),Z2241,Z3489⟩,⟨(R Z668 u69 69),(R (R Z1499 u95 95) u125 125),(R Z2461 u64 64),Z3761⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1829 98),Z2778,Z3923⟩⟩,⟨⟨⟨Z309,Z4039,Z309,Z309⟩,(R (R Z1151 u31 31) u55 55),Z2096,(R Z3228 u125 125)⟩,⟨⟨(R u73 Z541 73),Z4125,(R u73 Z541 73),(R u73 Z541 73)⟩,Z1341,Z2307,Z3553⟩,⟨Z720,Z1536,(R u34 (R u18 Z2560 18) 34),Z3813⟩,⟨Z948,(R (R Z1900 u69 69) u97 97),(R (R Z2884 u55 55) u64 64),Z3943⟩⟩,⟨⟨⟨Z364,Z4056,Z364,Z364⟩,Z1192,(R u98 Z2145 98),Z3335⟩,⟨⟨Z604,Z4141,Z604,Z604⟩,(R (R Z1393 u95 95) u123 123),Z2344,Z3619⟩,⟨Z778,(R u34 (R u1 Z1666 1) 34),Z2647,Z3860⟩,⟨(R u82 Z999 82),(R u98 Z1938 98),Z2958,Z3961⟩⟩⟩,⟨⟨⟨⟨Z141,Z3985,Z141,Z141⟩,Z1058,Z2016,(R u63 (R u59 Z3025 59) 63)⟩,⟨⟨(R u73 (R u65 Z443 65) 73),(R Z4078 u96 96),(R u73 (R u65 Z443 65) 73),(R u73 (R u65 Z443 65) 73)⟩,Z1265,(R (R Z2219 u111 111) u123 123),Z3447⟩,⟨⟨(R Z639 u9 9),Z4162,(R Z639 u9 9),(R Z639 u9 9)⟩,Z1455,Z2378,Z3710⟩,⟨Z805,(R (R Z1796 u67 67) u97 97),Z2745,Z3907⟩⟩,⟨⟨⟨Z261,Z4026,Z261,Z261⟩,(R u82 Z1103 82),Z2052,(R Z3097 u64 64)⟩,⟨⟨Z497,Z4113,Z497,Z497⟩,(R u18 Z1305 18),Z2253,Z3498⟩,⟨Z689,Z1503,(R u128 Z2480 128),Z3765⟩,⟨(R u18 Z894 18),(R u98 Z1839 98),Z2787,Z3929⟩⟩,⟨⟨⟨Z317,Z4043,Z317,Z317⟩,Z1161,(R u73 Z2106 73),(R u128 (R (R Z3316 u96 96) u124 124) 128)⟩,⟨⟨Z548,Z4129,Z548,Z548⟩,(R u59 Z1356 59),(R (R Z2326 u111 111) u125 125),Z3589⟩,⟨Z724,(R Z1549 u96 96),(R u98 (R u82 Z2586 82) 98),Z3827⟩,⟨(R (R Z964 u67 67) u81 81),(R u34 Z1906 34),Z2904,Z3949⟩⟩,⟨⟨⟨Z378,Z4060,Z378,Z378⟩,Z1200,(R u98 Z2157 98),Z3351⟩,⟨⟨Z611,Z4146,Z611,Z611⟩,Z1400,Z2356,Z3635⟩,⟨Z782,(R u34 Z1723 34),Z2666,Z3868⟩,⟨(R u82 Z1009 82),(R u98 Z1948 98),(R Z2962 u123 123),(R Z3966 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u9 9),Z3972,(R (R (R u1 Z18 1) u2 2) u9 9),(R (R (R u1 Z18 1) u2 2) u9 9)⟩,Z1023,(R (R Z1982 u47 47) u55 55),Z2972⟩,⟨⟨Z386,(R Z4067 u96 96),Z386,Z386⟩,Z1215,Z2170,Z3415⟩,⟨⟨Z616,Z4151,Z616,Z616⟩,Z1411,Z2362,Z3651⟩,⟨Z787,(R u98 Z1739 98),Z2683,Z3878⟩⟩,⟨⟨⟨Z184,Z4009,Z184,Z184⟩,Z1076,Z2025,(R u63 (R u59 Z3036 59) 63)⟩,⟨⟨(R u73 (R u65 Z452 65) 73),(R Z4099 u124 124),(R u73 (R u65 Z452 65) 73),(R u73 (R u65 Z452 65) 73)⟩,Z1274,Z2228,Z3460⟩,⟨⟨Z648,(R Z4167 u124 124),Z648,Z648⟩,Z1478,Z2446,Z3739⟩,⟨Z814,(R u34 Z1810 34),Z2753,Z3914⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z4031,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,(R u82 Z1114 82),Z2059,(R (R Z3201 u61 61) u64 64)⟩,⟨⟨Z518,Z4118,Z518,Z518⟩,(R u82 Z1323 82),Z2267,Z3524⟩,⟨Z703,Z1515,Z2513,Z3799⟩,⟨(R u82 Z907 82),Z1868,Z2801,Z3934⟩⟩,⟨⟨⟨Z336,(R Z4048 u124 124),Z336,Z336⟩,(R (R Z1181 u95 95) u119 119),(R u34 Z2126 34),Z3322⟩,⟨⟨Z565,Z4134,Z565,Z565⟩,Z1375,Z2332,Z3602⟩,⟨(R (R Z749 u31 31) u47 47),(R Z1627 u31 31),Z2623,Z3833⟩,⟨(R u18 Z972 18),(R u34 Z1922 34),(R u59 Z2916 59),Z3954⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z3976,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1038,Z1997,Z2997⟩,⟨⟨Z403,(R Z4071 u96 96),Z403,Z403⟩,(R Z1230 u96 96),(R u59 Z2186 59),Z3427⟩,⟨⟨Z621,Z4155,Z621,Z621⟩,Z1423,Z2368,Z3682⟩,⟨Z791,Z1770,Z2719,Z3896⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4018,(R u1 Z195 1),(R u1 Z195 1)⟩,(R u18 Z1083 18),Z2040,(R u59 Z3074 59)⟩,⟨⟨(R (R Z481 u2 2) u9 9),Z4106,(R (R Z481 u2 2) u9 9),(R (R Z481 u2 2) u9 9)⟩,(R u18 Z1290 18),Z2235,Z3465⟩,⟨(R u73 Z656 73),(R (R Z1495 u95 95) u125 125),(R (R Z2458 u47 47) u64 64),Z3758⟩,⟨(R Z827 u96 96),(R u98 Z1826 98),Z2762,Z3918⟩⟩,⟨⟨⟨Z305,(R Z4035 u96 96),Z305,Z305⟩,Z1126,Z2091,(R u128 Z3217 128)⟩,⟨⟨Z531,(R Z4122 u124 124),Z531,Z531⟩,(R u82 Z1331 82),(R (R Z2299 u47 47) u61 61),Z3540⟩,⟨Z713,Z1533,(R (R Z2539 u81 81) u97 97),Z3806⟩,⟨(R u82 (R (R Z916 u66 66) u81 81) 82),Z1881,(R (R Z2880 u55 55) u64 64),(R Z3938 u124 124)⟩⟩,⟨⟨⟨(R (R Z349 u67 67) u69 69),Z4053,(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,Z1189,(R u34 Z2135 34),Z3327⟩,⟨⟨Z591,Z4138,Z591,Z591⟩,(R (R Z1390 u95 95) u123 123),Z2341,Z3616⟩,⟨(R (R Z775 u95 95) u111 111),(R (R Z1631 u31 31) u64 64),(R (R Z2642 u119 119) u123 123),Z3855⟩,⟨(R u18 Z985 18),(R u98 Z1932 98),(R Z2937 u61 61),Z3958⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3980,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1046,(R (R Z2010 u111 111) u119 119),(R u63 (R u59 Z3019 59) 63)⟩,⟨⟨(R u73 (R u65 Z437 65) 73),(R Z4075 u96 96),(R u73 (R u65 Z437 65) 73),(R u73 (R u65 Z437 65) 73)⟩,(R Z1259 u9 9),Z2205,Z3439⟩,⟨⟨Z633,Z4159,Z633,Z633⟩,(R (R Z1445 u96 96) u124 124),Z2375,Z3697⟩,⟨Z796,Z1789,(R (R Z2726 u55 55) u61 61),Z3902⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4023,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u18 Z1093 18),Z2044,(R u59 Z3081 59)⟩,⟨⟨(R u73 Z489 73),Z4110,(R u73 Z489 73),(R u73 Z489 73)⟩,(R u18 Z1299 18),Z2242,Z3493⟩,⟨Z671,Z1500,(R u128 Z2473 128),Z3762⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1836 98),Z2779,Z3924⟩⟩,⟨⟨⟨Z310,Z4040,Z310,Z310⟩,(R (R Z1153 u31 31) u55 55),(R u73 Z2100 73),(R u128 (R u127 Z3292 127) 128)⟩,⟨⟨(R u73 Z542 73),Z4126,(R u73 Z542 73),(R u73 Z542 73)⟩,(R u59 Z1345 59),Z2311,Z3560⟩,⟨Z721,Z1545,(R u34 (R u18 Z2561 18) 34),Z3817⟩,⟨Z950,(R (R Z1901 u69 69) u97 97),(R u128 Z2896 128),Z3944⟩⟩,⟨⟨⟨Z365,Z4057,Z365,Z365⟩,Z1196,(R u98 Z2148 98),Z3337⟩,⟨⟨Z606,Z4142,Z606,Z606⟩,Z1394,Z2345,Z3620⟩,⟨Z779,(R u34 (R u1 Z1668 1) 34),Z2652,Z3861⟩,⟨(R u82 Z1000 82),(R u98 Z1942 98),(R (R Z2959 u123 123) u125 125),Z3963⟩⟩⟩,⟨⟨⟨⟨Z146,Z3995,Z146,Z146⟩,Z1064,Z2017,(R u63 (R u59 Z3029 59) 63)⟩,⟨⟨(R u73 (R u65 Z446 65) 73),Z4081,(R u73 (R u65 Z446 65) 73),(R u73 (R u65 Z446 65) 73)⟩,(R u73 Z1267 73),(R (R Z2221 u111 111) u123 123),Z3451⟩,⟨⟨(R Z640 u9 9),(R Z4163 u124 124),(R Z640 u9 9),(R Z640 u9 9)⟩,(R (R Z1469 u31 31) u61 61),Z2379,Z3726⟩,⟨Z807,Z1799,(R (R Z2747 u119 119) u125 125),Z3908⟩⟩,⟨⟨⟨Z262,Z4027,Z262,Z262⟩,(R u82 Z1107 82),Z2053,Z3177⟩,⟨⟨Z498,Z4114,Z498,Z498⟩,(R u18 Z1306 18),Z2254,Z3500⟩,⟨Z690,Z1504,(R Z2483 u111 111),Z3767⟩,⟨(R u18 Z896 18),(R u98 Z1840 98),Z2788,Z3930⟩⟩,⟨⟨⟨Z318,Z4044,Z318,Z318⟩,Z1167,(R u73 Z2109 73),Z3317⟩,⟨⟨(R u73 Z550 73),Z4130,(R u73 Z550 73),(R u73 Z550 73)⟩,(R u59 Z1357 59),(R (R Z2328 u111 111) u125 125),Z3591⟩,⟨(R Z745 u31 31),(R Z1550 u96 96),(R u98 (R u82 Z2587 82) 98),Z3829⟩,⟨(R (R Z966 u67 67) u81 81),(R u34 Z1910 34),(R Z2908 u119 119),Z3950⟩⟩,⟨⟨⟨Z380,Z4061,Z380,Z380⟩,Z1202,(R u98 Z2158 98),Z3372⟩,⟨⟨Z612,Z4147,Z612,Z612⟩,Z1401,Z2357,Z3637⟩,⟨Z783,(R u34 Z1724 34),Z2670,Z3873⟩,⟨(R u82 Z1010 82),(R u98 Z1949 98),(R (R Z2964 u123 123) u125 125),Z3967⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
