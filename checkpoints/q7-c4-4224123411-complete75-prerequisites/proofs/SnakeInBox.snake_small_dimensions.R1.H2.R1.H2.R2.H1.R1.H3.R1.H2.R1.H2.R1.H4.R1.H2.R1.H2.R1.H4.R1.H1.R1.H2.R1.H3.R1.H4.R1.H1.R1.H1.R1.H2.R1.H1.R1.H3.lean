import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s2570493 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 15369683030) (lf 155659) (lf 155659)) (lf 12416589993) (lf 47834460741651) (lf 3522841)) (node (lf 43433863667727) (lf 133602945179827) (lf 977398781112287384) (lf 3342675)) (node (lf 819738705199775878) (lf 136902151184565) (lf 15638257831) (lf 136349643374616)) (node (lf 53328528793629) (lf 127008023060679) (lf 134156727894226) (lf 11677491246))) (node (node (node (lf 9597689991) (lf 1876064) (lf 9597689991) (lf 9597689991)) (lf 3288703019) (lf 6241853525) (lf 3211559)) (node (lf 936845489046913160) (lf 4094074901) (lf 120410617757850) (lf 3162467)) (node (lf 119309428007061) (lf 12617859226) (lf 9150666052578913616040) (lf 136349911810076)) (node (lf 1368227) (lf 14564335817) (lf 1117027413064843444) (lf 117659958689846))) (node (node (node (lf 110512261243017) (lf 1015909) (lf 110512261243017) (lf 110512261243017)) (lf 1360113478899417102) (lf 1540279456911474758) (lf 3359031)) (node (lf 14161207443) (lf 1396146674501730326) (lf 121510666338460) (lf 3506545)) (node (lf 10537361547) (lf 106115557073053) (lf 68727060930605) (lf 16107044894)) (node (lf 1026919682631073954) (lf 1679437) (lf 1024091) (lf 12885729344))) (node (node (node (lf 13624369291) (lf 16644014200) (lf 13624369291) (lf 13624369291)) (lf 106114751783081) (lf 53332287348761) (lf 3260741)) (node (lf 30238650343447) (lf 31339772715033) (lf 860261) (lf 85772107743256)) (node (lf 121508719763613) (lf 811075) (lf 1657386792527921232) (lf 14631067738)) (node (lf 8486322024707362447522) (lf 1504246261309063238) (lf 3260675) (lf 16643981379)))) (node (node (node (node (lf 1335431) (lf 133055269191766) (lf 1335431) (lf 1335431)) (lf 15637749897) (lf 120410953392339) (lf 3359007)) (node (lf 11745222791) (lf 16308953267) (lf 1794139) (lf 3473751)) (node (lf 84628054144109948558278664) (lf 136902151184537) (lf 66528037642343) (lf 95667980976156)) (node (lf 53328528777241) (lf 1646665) (lf 133605831098546) (lf 11677728814))) (node (node (node (lf 10134610055) (lf 16241279072) (lf 10134610055) (lf 10134610055)) (lf 11879686315) (lf 7852433429) (lf 3244331)) (node (lf 1204243) (lf 12685058227) (lf 68725987057755) (lf 3424615)) (node (lf 7969822190145161576596) (lf 35738221977629) (lf 7181262891) (lf 11677319198)) (node (lf 434221) (lf 15638012041) (lf 1693419988130267192) (lf 15369420854))) (node (node (node (lf 5033287691) (lf 133056342933606) (lf 5033287691) (lf 5033287691)) (lf 11745452199) (lf 119311441748167) (lf 3522871)) (node (lf 7748434236364146507923) (lf 100617327796375) (lf 53332555800609) (lf 3252619)) (node (lf 14698111115) (lf 1441187618913452064) (lf 1080994218402152620) (lf 11677319203)) (node (lf 56628540203047) (lf 7315628109) (lf 1702428836518248538) (lf 131954281152576))) (node (node (lf 112710479093899) (lf 132504104607917) (lf 53332287332377) (lf 3211591)) (node (lf 47830836371475) (lf 66524816023577) (lf 1908965) (lf 100065759117336)) (node (lf 8117288054694580748428) (lf 1679561) (lf 132507057856721) (lf 15704342563)) (node (lf 1384489) (lf 1712209) (lf 3350935) (lf 786510)))) (node (node (node (node (lf 89070240874630) (lf 14630559834) (lf 89070240874630) (lf 89070240874630)) (lf 11745468587) (lf 120410953375891) (lf 3490079)) (node (lf 14026924173) (lf 1482805) (lf 6107586587) (lf 3318163)) (node (lf 101715094462613) (lf 9150418326558640242840) (lf 108807456308923179341512744) (lf 117658213859356)) (node (lf 106113677893785) (lf 7047094345) (lf 68727597867093) (lf 128654538260526))) (node (node (node (lf 13355901063) (lf 15436914790) (lf 13355901063) (lf 13355901063)) (lf 15906250925) (lf 16443416787) (lf 3440943)) (node (lf 3422740499) (lf 12416622741) (lf 53332555767837) (lf 3211625)) (node (lf 17044376608787) (lf 68723839311901) (lf 15772442827) (lf 639006)) (node (lf 1417379) (lf 99740291233316286277107722) (lf 136905641107641) (lf 133053121708086))) (node (node (node (lf 9597722763) (lf 133056611369066) (lf 9597722763) (lf 9597722763)) (lf 62125695688749) (lf 972895731106496662) (lf 3375425)) (node (lf 86321931657363) (lf 101167352037526) (lf 1585320401054597152) (lf 3506553)) (node (lf 51131384569877) (lf 869298094524989600) (lf 1974503) (lf 12885426211)) (node (lf 88859811120682653817520134) (lf 13758980237) (lf 8389501021) (lf 639043))) (node (node (lf 918828892453707914) (lf 16174686377) (lf 136903762043093) (lf 3342667)) (node (lf 47832446984199) (lf 136901614297269) (lf 57731273252903) (lf 117657945423896)) (node (lf 17044242358287) (lf 1876173) (lf 7852679219) (lf 16241279011)) (node (lf 3825606697) (lf 62128917192783) (lf 3547567) (lf 15704342606)))) (node (node (node (node (lf 2617368583) (lf 131956025983066) (lf 2617368583) (lf 2617368583)) (lf 15772016811) (lf 1089988771796639890) (lf 3227941)) (node (lf 14027202701) (lf 7852171315) (lf 120960977617098) (lf 3473761)) (node (lf 119307280507017) (lf 12684976283) (lf 136905372803241) (lf 15369207836)) (node (lf 319523) (lf 14027399367) (lf 136905641320629) (lf 11677958190))) (node (node (node (lf 11342520455) (lf 16108003440) (lf 11342520455) (lf 11342520455)) (lf 8707709976289488486540) (lf 16443482325) (lf 3162419)) (node (lf 5570453523) (lf 9002857885867424759956) (lf 105181121517887267174711324) (lf 3375473)) (node (lf 50029859659787) (lf 12953559197) (lf 1062978719843958954) (lf 827422)) (node (lf 1876137) (lf 129207314768011) (lf 136905573990584) (lf 12885540928))) (node (node (node (lf 10403045515) (lf 136355548954736) (lf 10403045515) (lf 10403045515)) (lf 62126769446957) (lf 1777753) (lf 3522881)) (node (lf 954862087519248530) (lf 31339772813337) (lf 1053968771944571042) (lf 3342715)) (node (lf 103914386186389) (lf 106115221553312) (lf 1892527) (lf 1335374)) (node (lf 127005875314855) (lf 15906611405) (lf 3162371) (lf 15435874371))) (node (node (lf 43433863536651) (lf 30240126951443) (lf 136903762043033) (lf 3490127)) (node (lf 118207768879239) (lf 101717107875993) (lf 1612345298024710182) (lf 126454038577176)) (node (lf 1288046537603203086) (lf 56630151028807) (lf 134706483716307) (lf 1015843)) (node (lf 11879653543) (lf 16174948553) (lf 3293461) (lf 1015886))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 126458199326806) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 15637815465) (lf 50033618214931) (lf 3244315)) (node (lf 9961448981879698046982) (lf 12148170899) (lf 1117012018962530456) (lf 3391829)) (node (lf 963853893275631750) (lf 136901614280857) (lf 15504007335) (lf 10201563160)) (node (lf 35736342749209) (lf 118210990497927) (lf 134156727894194) (lf 11677581358))) (node (node (node (lf 10134560903) (lf 15435874400) (lf 10134560903) (lf 10134560903)) (lf 4094009387) (lf 7852466261) (lf 3309863)) (node (lf 936845490254889100) (lf 7852236853) (lf 1810525) (lf 3309923)) (node (lf 119309428072601) (lf 103366039781530) (lf 1925227) (lf 10469998620)) (node (lf 1400995) (lf 15638077641) (lf 2039929) (lf 119858981978166))) (node (node (node (lf 1138699) (lf 1876092) (lf 1138699) (lf 1138699)) (lf 1360113478899384334) (lf 1540279456911474710) (lf 3424567)) (node (lf 12013756563) (lf 1396146124410372118) (lf 121510666272924) (lf 3539313)) (node (lf 120407060603019) (lf 864795044384964764) (lf 132507057873101) (lf 16241279006)) (node (lf 1368103) (lf 6241755211) (lf 942187) (lf 15369502784))) (node (node (lf 13624500363) (lf 11879702697) (lf 66526426882121) (lf 3293509)) (node (lf 47830836387863) (lf 66524279136281) (lf 893029) (lf 10200793112)) (node (lf 103914386137229) (lf 696393) (lf 1657386792527921200) (lf 1335392)) (node (lf 8486285992611741450374) (lf 1504246261309063182) (lf 3285391) (lf 1015875)))) (node (node (node (node (lf 1204363) (lf 136353804124246) (lf 1204363) (lf 1204363)) (lf 8560118009301034123400) (lf 133605092925651) (lf 3408159)) (node (lf 95667109314694) (lf 133602945163411) (lf 6241869907) (lf 3490135)) (node (lf 84628054252200188107210772) (lf 136901614182553) (lf 62129454243913) (lf 100066027552796)) (node (lf 53330676293661) (lf 5436416071) (lf 2007157) (lf 11677769774))) (node (node (node (lf 11208351879) (lf 16643981408) (lf 11208351879) (lf 11208351879)) (lf 12684992683) (lf 102762974726248130400632852) (lf 3309867)) (node (lf 1812111379) (lf 12148170901) (lf 53332555816989) (lf 3457383)) (node (lf 7969822190145161576584) (lf 68723839311925) (lf 15906726115) (lf 12214255646)) (node (lf 827437) (lf 8560262142083443769480) (lf 1693419988130136120) (lf 126456051843126))) (node (node (node (lf 2885902347) (lf 136354877866086) (lf 2885902347) (lf 2885902347)) (lf 792729753094504590) (lf 119311441748119) (lf 3326265)) (node (lf 29139004497941) (lf 828762948696850582) (lf 1585320401323098192) (lf 3375481)) (node (lf 981870491076804746) (lf 1441187618913386528) (lf 1067481769849749676) (lf 11678277678)) (node (lf 56628003266567) (lf 14027432139) (lf 8389566573) (lf 133053792796736))) (node (node (lf 11611119757) (lf 16174686381) (lf 66526963769417) (lf 3342663)) (node (lf 47832446984211) (lf 94300641436780481642561560) (lf 1941733) (lf 105563317338136)) (node (lf 8117414157133615939732) (lf 1745097) (lf 1085497268139327664) (lf 15704809578)) (node (lf 3288670247) (lf 53331750412365) (lf 3449251) (lf 827470)))) (node (node (node (node (lf 1105927) (lf 15369715802) (lf 1105927) (lf 1105927)) (lf 11611234443) (lf 133605092909203) (lf 3522847)) (node (lf 11879440521) (lf 3825639475) (lf 6107521051) (lf 3375457)) (node (lf 119307280507029) (lf 9150449853405299277976) (lf 108807751456828358694338600) (lf 119857237147676)) (node (lf 12953329821) (lf 5436416009) (lf 68727597867061) (lf 131953073193006))) (node (node (node (lf 13356032135) (lf 15704342629) (lf 13356032135) (lf 13356032135)) (lf 12684992653) (lf 14832836821) (lf 3457327)) (node (lf 5570224147) (lf 16443187381) (lf 68725987057741) (lf 3309929)) (node (lf 17044376608779) (lf 11658900734476825231388) (lf 15772442795) (lf 14362001438)) (node (lf 1482915) (lf 129207314784459) (lf 136904835801273) (lf 136351656640566))) (node (node (node (lf 10403029131) (lf 136355146301546) (lf 10403029131) (lf 10403029131)) (lf 35737416622121) (lf 118761685926038) (lf 3440961)) (node (lf 99516339658901) (lf 100617260679318) (lf 1859683) (lf 3539321)) (node (lf 85837127663781805736280084) (lf 106115490054320) (lf 1974447) (lf 12886237248)) (node (lf 100617059377319) (lf 14832771277) (lf 8389500989) (lf 14362001475))) (node (node (lf 1171471) (lf 16174817457) (lf 119311441764505) (lf 3359055)) (node (lf 100615582834835) (lf 106115288719529) (lf 1612345848116297798) (lf 119856968712216)) (node (lf 1288047087694594070) (lf 125358554317000) (lf 7718330419) (lf 16241680498)) (node (lf 3288670217) (lf 62128917192781) (lf 3383707) (lf 16107044942)))) (node (node (node (node (lf 4764852231) (lf 133055537627226) (lf 4764852231) (lf 4764852231)) (lf 15771984011) (lf 1089990970819895442) (lf 3260709)) (node (lf 14027202721) (lf 4094107701) (lf 120960977617050) (lf 3490145)) (node (lf 119309428007063) (lf 12013887643) (lf 136904835670185) (lf 128653330300956)) (node (lf 352291) (lf 14564270279) (lf 1117027414004498644) (lf 105565330604086))) (node (node (node (lf 11342651529) (lf 16241279077) (lf 11342651529) (lf 11342651529)) (lf 1433647) (lf 14832803989) (lf 3277107)) (node (lf 12013707411) (lf 1499191) (lf 121510733455517) (lf 3408241)) (node (lf 10404368996933625331722) (lf 12685058205) (lf 1941613) (lf 1875998)) (node (lf 1482925) (lf 119860459298954) (lf 136904768684216) (lf 117660629778496))) (node (node (node (lf 11476787339) (lf 16107143280) (lf 11476787339) (lf 11476787339)) (lf 62126769446953) (lf 53332287348821) (lf 3547567)) (node (lf 1237015) (lf 35737953558569) (lf 1089997568963535010) (lf 3391869)) (node (lf 103914386186381) (lf 581699) (lf 131957100691630) (lf 14362001443)) (node (lf 100617059360903) (lf 14832738445) (lf 3187075) (lf 15704342595))) (node (node (lf 25840603750407) (lf 63225610002451) (lf 136903762026649) (lf 3539279)) (node (lf 118209782161559) (lf 136901614297257) (lf 15638257891) (lf 128653061865496)) (node (lf 1318945) (lf 56630687948871) (lf 134706483716275) (lf 1335420)) (node (lf 12416524455) (lf 131955422757064) (lf 3375385) (lf 119861129461846))))) (node (node (node (node (node (lf 1138823) (lf 128657222615126) (lf 1138823) (lf 1138823)) (lf 12416524425) (lf 102158438020455122562727954) (lf 3391773)) (node (lf 9961593105863866925062) (lf 16308936883) (lf 1117012018962432152) (lf 3359063)) (node (lf 963870385950048390) (lf 106115288604825) (lf 1044962122311188646) (lf 10469228572)) (node (lf 53328528793625) (lf 127008023044231) (lf 134156727763122) (lf 117659421818926))) (node (node (node (lf 11208302727) (lf 15704342624) (lf 11208302727) (lf 11208302727)) (lf 7315234859) (lf 7852499029) (lf 3326247)) (node (lf 936845490254889096) (lf 93091568025198314593337364) (lf 53332555817045) (lf 3342691)) (node (lf 6789122479188201341064) (lf 11946770586) (lf 7315742795) (lf 286750)) (node (lf 1466531) (lf 15638143177) (lf 66527500640313) (lf 12214599734))) (node (node (node (lf 1812062219) (lf 128658296356966) (lf 1812062219) (lf 1812062219)) (lf 1360112928808026126) (lf 1540279456911376406) (lf 3473719)) (node (lf 14161240211) (lf 101717107957927) (lf 121510263619740) (lf 3277173)) (node (lf 14698127515) (lf 1581121) (lf 132507057873069) (lf 16643981342)) (node (lf 30239724216359) (lf 6241787981) (lf 942171) (lf 126456722931776))) (node (node (lf 10537246859) (lf 12953460911) (lf 66526426882073) (lf 3342661)) (node (lf 47832447000599) (lf 35737953542169) (lf 958565) (lf 10939990040)) (node (lf 121508719730837) (lf 696397) (lf 1657386792527724592) (lf 1876131)) (node (lf 8486322021408760414342) (lf 1504246261309030414) (lf 3293443) (lf 14362001486)))) (node (node (node (node (lf 1335435) (lf 14362312790) (lf 1335435) (lf 1335435)) (lf 1400875) (lf 133605361361107) (lf 3440927)) (node (lf 9597722761) (lf 16308920467) (lf 6241869899) (lf 3539287)) (node (lf 84628054252200188107210760) (lf 7084382990303170461848) (lf 62129454243881) (lf 105563585773596)) (node (lf 53330676293657) (lf 7047028807) (lf 68727597867123) (lf 15369355310))) (node (node (node (lf 13355835527) (lf 1015904) (lf 13355835527) (lf 13355835527)) (lf 11611234445) (lf 14564368595) (lf 3326251)) (node (lf 3422724115) (lf 16443154611) (lf 68725718605853) (lf 3506535)) (node (lf 7969822190145161560200) (lf 35738221912093) (lf 15906726091) (lf 12885426206)) (node (lf 10773348927599370633250) (lf 1663051) (lf 1693419987324829752) (lf 128655075131446))) (node (node (node (lf 5033385995) (lf 15436054630) (lf 5033385995) (lf 5033385995)) (lf 1450033) (lf 119311441649815) (lf 3277117)) (node (lf 46731190542357) (lf 101167352135846) (lf 1585320401323098144) (lf 3424633)) (node (lf 1286173) (lf 1441187618644951072) (lf 1080994217999302828) (lf 12214255651)) (node (lf 88858040197222780681601030) (lf 14832738507) (lf 8389566557) (lf 136352327729216))) (node (node (lf 13758603405) (lf 12953460905) (lf 53332287234073) (lf 3162443)) (node (lf 30238650327047) (lf 106115288719541) (lf 2007269) (lf 10201096216)) (node (lf 8117414157133615939724) (lf 1876169) (lf 1990771) (lf 16107044899)) (node (lf 3825541159) (lf 62127843434573) (lf 3482023) (lf 1876046)))) (node (node (node (node (lf 1006706695) (lf 126458467762266) (lf 1006706695) (lf 1006706695)) (lf 15772000427) (lf 133605361344659) (lf 3178789)) (node (lf 14027202703) (lf 4094074931) (lf 121510733439131) (lf 3408225)) (node (lf 119307817394327) (lf 12685041835) (lf 136905372803303) (lf 10469769244)) (node (lf 12953329817) (lf 7047159881) (lf 112434676543674628493180980) (lf 133052584837166))) (node (node (node (lf 7305658333200028598407) (lf 15705350250) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 15906349229) (lf 16443449557) (lf 3506479)) (node (lf 3422773267) (lf 12685058197) (lf 53332555702301) (lf 3342697)) (node (lf 50029859676187) (lf 12953559221) (lf 15772246187) (lf 14630469662)) (node (lf 1417385) (lf 120410282221707) (lf 136905574121688) (lf 12214829110))) (node (node (node (lf 11476770955) (lf 15704490090) (lf 11476770955) (lf 11476770955)) (lf 62125695688745) (lf 118761685827734) (lf 3473729)) (node (lf 117108525703317) (lf 1515577) (lf 106994141370980030466244642) (lf 3187075)) (node (lf 103914654638235) (lf 106115490054304) (lf 1925351) (lf 1335363)) (node (lf 96218610196615) (lf 15906513101) (lf 8389369917) (lf 14630469699))) (node (node (lf 25840603750411) (lf 8855301943827497320616) (lf 136903762043081) (lf 3440975)) (node (lf 118207768879251) (lf 106115288719513) (lf 1612345848116297766) (lf 10201333784)) (node (lf 1288047087694594062) (lf 1630279) (lf 7718199347) (lf 16643981347)) (node (lf 7046832169) (lf 62128917192777) (lf 3244303) (lf 16241279054)))) (node (node (node (node (lf 2617434119) (lf 136354072559706) (lf 2617434119) (lf 2617434119)) (lf 8633859947400709554314) (lf 6241820755) (lf 3309861)) (node (lf 792721504878035080) (lf 3825639445) (lf 120960977551514) (lf 3514795)) (node (lf 101715094446217) (lf 12617924778) (lf 9150666052579048063176) (lf 131951865233436)) (node (lf 417827) (lf 15638012103) (lf 1117027414004498612) (lf 12214362166))) (node (node (node (lf 13490135177) (lf 16242221170) (lf 13490135177) (lf 13490135177)) (lf 26941189316623) (lf 9003002018649834406036) (lf 3309875)) (node (lf 10403111059) (lf 1396146674501828646) (lf 121510733389981) (lf 3457393)) (node (lf 10537361555) (lf 12684992669) (lf 68727060930667) (lf 15435874334)) (node (lf 1876141) (lf 128656552321162) (lf 1024115) (lf 119859653066816))) (node (node (node (lf 13624270987) (lf 136355683172466) (lf 13624270987) (lf 13624270987)) (lf 106114751783085) (lf 53332287348809) (lf 3178821)) (node (lf 17044108140563) (lf 35737953558553) (lf 1089999767986790562) (lf 3416479)) (node (lf 121508719730843) (lf 614467) (lf 62129722695729) (lf 14362632278)) (node (lf 127005875364007) (lf 15906480269) (lf 3195139) (lf 16107044931))) (node (node (lf 43432789794823) (lf 11289920812058490978322) (lf 136903761928345) (lf 3277139)) (node (lf 118209782145171) (lf 136901614297241) (lf 128108608643271) (lf 131951596797976)) (node (lf 18144022470681) (lf 98531217785703672605851654) (lf 134706483585203) (lf 100067235512366)) (node (lf 11342766217) (lf 1728595) (lf 3424537) (lf 14362083414))))) (node (node (node (node (node (lf 1204359) (lf 131955757547606) (lf 1204359) (lf 1204359)) (lf 15637881001) (lf 102158438020456222074355730) (lf 3522845)) (node (lf 11745222795) (lf 12282388627) (lf 1117012018828214424) (lf 3424599)) (node (lf 1253401) (lf 136902151184553) (lf 1908841) (lf 10940022812)) (node (lf 53330676293663) (lf 126457260597382) (lf 1099011914909499570) (lf 119858445107246))) (node (node (node (lf 13355786375) (lf 16107044960) (lf 13355786375) (lf 13355786375)) (lf 4094042157) (lf 6241820693) (lf 3162411)) (node (lf 936845490254872712) (lf 12416622771) (lf 53332555817037) (lf 3359079)) (node (lf 7969714099905612644488) (lf 1548349) (lf 7315742763) (lf 1335326)) (node (lf 1859747) (lf 14564270217) (lf 1693419988130267224) (lf 12214640694))) (node (node (node (lf 2885804043) (lf 131956831289446) (lf 2885804043) (lf 2885804043)) (lf 97318524510375) (lf 1540278906820018198) (lf 3506487)) (node (lf 14161436819) (lf 101717107957911) (lf 53332555800657) (lf 3309941)) (node (lf 14698111123) (lf 1441187618913452080) (lf 130307900154029) (lf 1015838)) (node (lf 56628003282983) (lf 7315529805) (lf 876635) (lf 128655746220096))) (node (node (lf 95118293049483) (lf 12953460909) (lf 66526963769429) (lf 3162439)) (node (lf 30238650327059) (lf 35737953443865) (lf 1876195) (lf 95667712540696)) (node (lf 6936696433977169445004) (lf 11953940565911115726914) (lf 1657386792259289136) (lf 15436374118)) (node (lf 8486322024707295297670) (lf 1504245711217672206) (lf 3326211) (lf 14630469710)))) (node (node (node (node (lf 1335443) (lf 14630518874) (lf 1335443) (lf 1335443)) (lf 10994736873683535806474) (lf 133605361377491) (lf 3473695)) (node (lf 11879440525) (lf 8929043885775664726162) (lf 6241869851) (lf 3244381)) (node (lf 84122774184073) (lf 9150449853405433594024) (lf 66527500754985) (lf 10469621788)) (node (lf 10805813401) (lf 4899528713) (lf 66528306159701) (lf 126455514972206))) (node (node (node (lf 11208417415) (lf 15435874405) (lf 11208417415) (lf 11208417415)) (lf 12685025453) (lf 14832804051) (lf 3359023)) (node (lf 1812127763) (lf 12685090997) (lf 68725987057749) (lf 3539303)) (node (lf 1269787) (lf 68723839311917) (lf 130307900137643) (lf 548894)) (node (lf 1384611) (lf 50033081278475) (lf 136905641238745) (lf 131953610063926))) (node (node (node (lf 5033517067) (lf 131957099724906) (lf 5033517067) (lf 5033517067)) (lf 35737416622125) (lf 118761685926086) (lf 3350935)) (node (lf 10182981059645553156114) (lf 101167352135830) (lf 1585320401323032608) (lf 3449251)) (node (lf 51129237069845) (lf 106115557171377) (lf 1974507) (lf 12215148598)) (node (lf 88859811084653856798556166) (lf 15906480331) (lf 8389566525) (lf 12885917760))) (node (node (lf 112711552966797) (lf 132504104607913) (lf 66526963769369) (lf 3244363)) (node (lf 47832447049751) (lf 101717107974297) (lf 1892455) (lf 10201186328)) (node (lf 8117414157133615890572) (lf 1745101) (lf 7852679267) (lf 16107462768)) (node (lf 2751782921) (lf 53331750412361) (lf 3514795) (lf 15435874382)))) (node (node (node (node (lf 1543626759) (lf 128657491050586) (lf 1543626759) (lf 1543626759)) (lf 11745452171) (lf 981902380739747986) (lf 3195173)) (node (lf 11879424137) (lf 3557187605) (lf 120410684874907) (lf 3440993)) (node (lf 101715094462601) (lf 12685041819) (lf 136904835915945) (lf 10469810204)) (node (lf 105563922071704) (lf 7047028745) (lf 136905641320661) (lf 136351119769646))) (node (node (node (lf 10268778631) (lf 16107044965) (lf 10268778631) (lf 10268778631)) (lf 15906218125) (lf 14564368533) (lf 3522863)) (node (lf 5570256915) (lf 16443220149) (lf 68725987057693) (lf 3285391)) (node (lf 50029859659795) (lf 12953559213) (lf 129207851638955) (lf 786462)) (node (lf 1482921) (lf 129206375243915) (lf 136905574121656) (lf 12885450816))) (node (node (node (lf 13624254603) (lf 133057014022256) (lf 13624254603) (lf 13624254603)) (lf 62126769446959) (lf 118211594469526) (lf 3506497)) (node (lf 954862087250813074) (lf 35737953558581) (lf 133606435250403) (lf 3219847)) (node (lf 86322065875085) (lf 106115489988768) (lf 1925295) (lf 639011)) (node (lf 100616656707719) (lf 14027432077) (lf 14020088509751603462204) (lf 786499))) (node (node (lf 43432789794827) (lf 1466419) (lf 119311441666201) (lf 3457359)) (node (lf 100615582834823) (lf 136902151184567) (lf 1612345848116068390) (lf 15369175064)) (node (lf 1288047087694561294) (lf 47834058006599) (lf 63228563054643) (lf 16644333688)) (node (lf 7046897705) (lf 16174948557) (lf 3293455) (lf 16643981390)))) (node (node (node (node (lf 4764917767) (lf 14630748250) (lf 4764917767) (lf 4764917767)) (lf 1417261) (lf 7852433491) (lf 3326245)) (node (lf 936836692953890952) (lf 7852204085) (lf 990912328639266970) (lf 3539297)) (node (lf 119307280490633) (lf 12617924762) (lf 8855486620552901755048) (lf 133051376877596)) (node (lf 811043) (lf 13490512009) (lf 1103514964915290292) (lf 12214452278))) (node (node (node (lf 13490266249) (lf 16644874360) (lf 13490266249) (lf 13490266249)) (lf 1360113478899417126) (lf 1761367) (lf 3424565)) (node (lf 12013723795) (lf 1396146674501828630) (lf 121510666338508) (lf 3482023)) (node (lf 120407060603027) (lf 106115557138589) (lf 68727060930637) (lf 15704342558)) (node (lf 1876149) (lf 128657491845258) (lf 1024107) (lf 12885688384))) (node (node (node (lf 11476885643) (lf 16241361010) (lf 11476885643) (lf 11476885643)) (lf 11879702701) (lf 66526963769431) (lf 3227973)) (node (lf 17044108140551) (lf 66524816023607) (lf 827491) (lf 3383707)) (node (lf 103914654638221) (lf 680003) (lf 62129722499121) (lf 14630469667)) (node (lf 127005875298439) (lf 8707854109071898132620) (lf 3227907) (lf 16241279043))) (node (node (lf 43433863536647) (lf 12282405043) (lf 1117012018962530504) (lf 3293523)) (node (lf 118209782145159) (lf 106115288703129) (lf 15638257863) (lf 133051108442136)) (node (lf 35736342749213) (lf 98531217821732469624815622) (lf 133605898215603) (lf 105564793733166)) (node (lf 15637749927) (lf 50033618231379) (lf 3490073) (lf 14362124374))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xdca431c3f107c1 0x1b7c35348658742 0x1822434c65110cf 0x21ae32886098dbe) (w 0x1b3c318486d82e6 0x208c284882a90df 0x21ce36f865090e3 0x2164413846f0df9)) (q (w 0x19662f8865890eb 0x1b3c3064877869a 0x17bc32b48798d52 0xc7a43dc611069a) (w 0x1b3c366487d825e 0xdca440c65310ff 0x1b7c317488388ee 0x1b343678696910b))) (q (q (w 0x16ac443c4d10d9b 0x222e0c384d09113 0x1a4a446c5090b4d 0x22460bb888f8c12) (w 0x1a4a449c6df0d95 0x219c36548958dbe 0x1aae2f686aa912f 0x1902439c8730c5d)) (q (w 0xf2c43248999126 0x227636f86b89137 0x227e079828b059d 0x8fa450c5f10c25) (w 0xa2416748a38392 0x229e44286b8914b 0x183a454c2570699 0x1152455c6330d7e)))) (q (q (q (w 0x16942b348ad81f2 0x1a4c35c834d09a2 0xa3400845a58ca2 0x1b5431c48af834a) (w 0x22c616f82bc8c73 0x1152459c2b30b41 0x1a9a45ac3990742 0x22ac0ba48b7913a)) (q (w 0x5d4193887c9173 0x17b4328860f0692 0x17ce31786330be6 0x18be0c280e102ed) (w 0x5da43ec4790b75 0x1f3a45dc34b10d6 0xbfc0e048bd8672 0x23063ae8010917f))) (q (q (w 0x195c461c69d0d35 0x19da463c4cf118b 0x11f409646bf8d7e 0x19e634e86789193) (w 0x17ac32148cb8c6a 0x233e44784ce919b 0x5043b0c7610021 0x42468c145027a)) (q (w 0x1d4c00848d38ef6 0x1d8e3b180108ea7 0x187c1b385e90cc9 0x22fe18288be91ab) (w 0x113a441c4731105 0x17b431948d7881e 0x236632a82430c67 0x19023b2c7650021))))) (q (q (q (q (w 0x22042d548db8dbe 0x237e46d865091bb 0x17bc32348e18582 0x239630882c111c7) (w 0x1834473c6cf0d0d 0x1a12475c44511d3 0x23be36588ed8dbe 0x1b0a478c8cd0c19)) (q (w 0xb0a479c5670be2 0x41247ac61111c6 0x1d3c00848f7817a 0x17c62f886368e9f) (w 0x111447cc8e70ce9 0xb7c40548fb87ca 0x1a4a47ec7bb0f42 0x1b7436d48ff91da))) (q (q (w 0x17be2f786108db7 0x20aa308c1ff0381 0x24063d287bf05be 0x22fe421877b117d) (w 0x1dec3cc825d0381 0x178c31d49039086 0x1e622f1c61b04fa 0x702481c90304c2)) (q (w 0xd9a3aec8010eba 0x1dec0e049058cba 0x17a430f477b9086 0x8a418e45e9835a) (w 0x184230fc33706a6 0x16e42dd84ed0b32 0x13b42c146118342 0xc72484c4e7120f)))) (q (q (q (w 0x1a4a485c31f00be 0x23141a5490d910a 0x24462088452921f 0x244e0d081a505a5) (w 0x19ca48ac8d90695 0x246634989178dbe 0x1aa427b491b87ca 0x247e35f860e923b)) (q (w 0x190a48ec5eb1239 0x59406c464390de 0x5da15ac2b50876 0x1b3c33a486f91d6) (w 0x1ccc47d87309243 0x16f4144874291f7 0xcc43cc49238e8e 0x142427b49258e12))) (q (q (w 0x24a643d8176924f 0x19dc22283e50fc9 0x183c2f585ed0d0e 0x17ae47d81770c1a) (w 0x4233bc74b0021 0x1d6400848fb9226 0x244e15580d88eb3 0x24ae27384ed0b01)) (q (w 0x24b612188ab02ed 0xc720f1c1a103c5 0x16da497c33504fe 0xb3a498c4e909da) (w 0x1af2499c0f3050e 0x117c3cb45ed8bda 0x12b440746bd8f0a 0x158a256c715105a)))))) (q (q (q (q (q (w 0x16c04e48a7914e 0x7ec0f0493580aa 0x1e8c0e4881483c3 0x24e610383aa926f) (w 0xc7a2a5c4eb0a95 0x91249dc2a7055e 0x1b542ec493d8c86 0x6b40018615127f)) (q (w 0x250e2c785aa9283 0x3624a2c46f0b55 0xb7c3e34437886e 0x21cc1a5494790a6) (w 0x176400149498482 0x22642d645d98bb6 0x10bc26245db8582 0x252e19383489133))) (q (q (w 0x253616e82df0e01 0x25124a7c2e30b55 0x72427c494585c6 0x69c27384da92a3) (w 0x227644e867289b7 0x9024a9c2df0e59 0x104425048a7914e 0x237c15f4955828e)) (q (w 0x51c24d49578692 0x256e0e482bc92b3 0x19b24aec58b0b55 0x16343fc466d8daa) (w 0xe7c1ce820a8b1b 0x258647686b892bf 0x1aa24b1c40f0941 0xcc22b49658d9e)))) (q (q (q (w 0x10cc1b94967805e 0x224e449867292d3 0x167a4b5c1b50625 0x25b62da85bb0566) (w 0x16d42dc82070a3d 0x18de479863692df 0xb3c479c1fb03c5 0x424b9c2d312e3)) (q (w 0x24fc32e46e58dca 0x136249fc3670006 0x16824bac5590aae 0xd040b34977856e) (w 0x6bc008406780ce 0x16d4276896c835f 0x25ee1d1837292f3 0xb4a4bec4d30b05))) (q (q (w 0xa24192497f8512 0x260e19b83209303 0xd5246ac8d50359 0xd0a4c2c359045e) (w 0x139c26c4987856e 0x6e401f837289b3 0x243e48784cc9313 0x1306260836f0985)) (q (w 0x114a261c69d0d81 0x220c456498b881e 0x263621c8580915b 0x13324c7c40d0936) (w 0x81c2dc499188c2 0xe6c22949938b6a 0x237c1a6499588ae 0x178c0d64997857e))))) (q (q (q (q (w 0x266614c85710bc7 0x266e1e983db0141 0x26760b988e90885 0x128c0b9888f0999) (w 0x103c4b18499025e 0x12841e6849a933f 0x268e07181729343 0xef24d2c2890b11)) (q (w 0x269e24d849900c2 0x26a615f88f102ed 0xd224d5c3310691 0x23fc26848dd91ba) (w 0x6441aa49ad888a 0x100c1ff893e935f 0x13cc28681cc87ff 0x18c1de41cd89f2))) (q (q (w 0xab415b831c9363 0x26d644784d09367 0x221c2d649b782ea 0x23aa443c50908de) (w 0x26e64d180e308c2 0x26ee1b984090775 0x160a261c4c30d35 0xfd42b049bd8512)) (q (w 0xab42d049bf8a16 0x1e624e0c5810b12 0x27163c389c38b82 0x271e268891907c1) (w 0xafc471c8e30d15 0x272e47882be9393 0x1a140b984910885 0x1a4c32d86df0c26)))) (q (q (q (w 0x26d40b944918d3e 0x273e1f88560939b 0x3bc475c8eb02e5 0x274e10d898093a3) (w 0x1c224eac26d06b1 0x135427949d78302 0x61437349d98d46 0x75c17c82d093b7)) (q (w 0x277e19c89ae93bb 0x492332c66506cd 0x275c0b949e1806e 0x19024ebc12f028a) (w 0x22dc2794641912a 0x14241f888958ac2 0x1a2e34e868a916f 0x113a4f1c21b115d))) (q (q (w 0x223c0b949e5870e 0x1a7c32c89aa93cf 0x27ae0ca835893d3 0x114a324c65b0c91) (w 0x13324f6c44f0062 0x14ac2c049e993d2 0x14b44e284990872 0x158426184ca8a5b)) (q (w 0x27964f689e493df 0x1cc0bd824d0145 0x27ce1f8856493e3 0xb3c4fac02f03c5) (w 0x6dc4fa49f7859a 0x1e1a4fac2cd059e 0xf641e789c30932 0x14b63c6852d06e6))))))) (q (q (q (q (q (q (w 0x133c4fcc1870e51 0x15844b0844093f7 0xf924b0c3f106f6 0x19d4268856513e2) (w 0x1b7c36786930d72 0xfc422086850d0e 0x27c607781728d0f 0x196c3568613039a)) (q (w 0x133c34d869f0d3a 0x1c2400984b70302 0x5240a280110e52 0x1a44351862309aa) (w 0x117422d83670cc6 0x1e0c1f8837b0d0e 0x1e2c3a587490f02 0xff429d85230ada))) (q (q (w 0x103c3c2878f082a 0x1e4c1ee83d50782 0xf3c24e812f0a86 0x10341b9879907b2) (w 0x1e3429689c30f0e 0x1b5432e41cd8f12 0x1b1a296c3670d42 0xd9c2ca86630d22)) (q (w 0x184e28484f28a87 0x110a32ec20105a1 0xb32343c69711ce 0x30416749fd85e6) (w 0x1664140858293ff 0x280e0bd80a69403 0x73232fc65f06cd 0x276c39441cd8aaa)))) (q (q (q (w 0x1d2c00880f513b7 0x1ca406d899e940b 0x279422c838708ae 0x3844bf877c940f) (w 0x259c394899f01b6 0x6244f28459140e 0x1c244f284790dce 0x1e1c1d98499097a)) (q (w 0x1e243c683731386 0x281e2d882ce933f 0x3bc4eb8181119d 0x1c243c183f10e52) (w 0xecc24c84a3097a 0xdcc2e087871342 0x1df43c287930f1a 0x2826299858893af))) (q (q (w 0x1e644cf89d70f11 0x142c34889d893af 0x5c00183ff0bca 0x110422283af0806) (w 0x19cc342886307ca 0x1a4c34e86df0d5a 0xfc41bd84cb0d36 0xffe0ff851e875f)) (q (w 0x1b9c17e80f7059d 0x4439481811372 0x1d2c0a481470512 0xdcc4d0812f0f0a) (w 0x1c243c1837b0f1a 0x1e1c1d98499097a 0x1e143c683730b82 0x1e244eb878f133e))))) (q (q (q (q (w 0x23fc26544038f32 0x198c1b34673888a 0x13cc34883790cc7 0x16040d684d30c3a) (w 0x162c2c8859303e2 0x1b0444685ad0ace 0x1a6c34e86d10d5a 0x14244f784cb0a82)) (q (w 0xecc24c437987e2 0x128c25487870b23 0x1e0c4f2845906f2 0x1e2c3a487810f12) (w 0x1e341b983c10f1e 0x187620187970f26 0x1af425483790f05 0xf043c587490f02))) (q (q (w 0xdcc3c4878f0f2e 0x18743c684030f26 0x1e0c35e83788d0b 0xecc24c84a30f12) (w 0x1e0430e86850f0e 0xf043c7878b0e92 0x1e5c3c9878d06e6 0x169a201c7990806)) (q (w 0x604266461d8d9a 0x1a6e48c84ce8d0b 0x1612246c48d07c5 0x23fe2cc874b850a) (w 0x100a48dc91b09a1 0x10cc24c44038a9e 0x267e2a7853112de 0x1e1a4ebc1490941)))) (q (q (q (w 0x16043c689c3133e 0x26b24cfc4030b2e 0xafa4ecc0e3030a 0x14fc1d74a0b81de) (w 0x224c44643af8952 0x153c3c9489390c6 0x1af41bd8893141b 0xeb43c189e50f0a)) (q (w 0x1e5c4e187870932 0x10d42c5878f133e 0x224e3c484030872 0x12a41bc853f13dd) (w 0x12641f885090f0e 0x1e042a785310f26 0x1e243c1878b0e92 0x16043c7899f0f2e))) (q (q (w 0x100c219879908b2 0xebc45b43799126 0x1e2c3a487810d7a 0x1e243c2837b0f2e) (w 0x1e643c787930ada 0x153c2c084d30a46 0xfc426543af8f06 0x126425187890d7a)) (q (w 0x1b7c34983af0f0e 0x14241bd84f30d4e 0x1e0c4f287930f0a 0x1e5c3c7854f0a62) (w 0x224c2c084d3133e 0x35421e437986f2 0x1e3c3098792875f 0x218c49086a88807)))))) (q (q (q (q (q (w 0xc7a201c7930806 0xdec431443d8672 0xde62aa83788d4f 0xeea354c8ef0881) (w 0x2ec48946df80c2 0x13660d384d89127 0x166a0f3c1a103cd 0x13b42cf459b89da)) (q (w 0x13760d384dc8b3f 0x872147c1a5051d 0x6840f2421d8346 0x1676276859c83cb) (w 0x1682459c4ed1165 0x13a428e45a189da 0x147e274851e8a3b 0x1532290c4e90a41))) (q (q (w 0x13ac2a4454d89d6 0x7860d081e089d7 0x25da2a4c1a712e9 0x138428848b78872) (w 0x165627285948a23 0xec21bfc35b06fd 0x66c10743b186ba 0x144e2708512841f)) (q (w 0x101a13ec19d04f9 0xd7c202440786be 0x7460cc81d0880b 0xdf20e7c199039d) (w 0x67c26a437d86b6 0x244e07b89dc89ab 0xa272c4e51331 0x179c00145e58bca)))) (q (q (q (w 0x17762ee80028bcf 0xa2efc5df0005 0x18540d640038bc2 0x185630b81ac8bc3) (w 0x6b230bc6190359 0x18fc15241ad8c36 0xd9e3308366854b 0x1722215c6830855)) (q (w 0x1b7430245c98db2 0x10ae36e842a8c0b 0xa922fec6cf0bf9 0x1a742ff42a58d9e) (w 0x180632d86008bff 0x1a82303c65b0c0d 0x1b5433346198daa 0x189e36a86268c37))) (q (q (w 0x18522eec6d70bb9 0x1b242ef46158dae 0x185e36486168bbf 0xa31fc6c90cbd) (w 0x1adc0d640038d6e 0xd9e35b8366835b 0x17e22fbc6910bed 0x1a4433f45f98d22)) (q (w 0x179634885e48cb7 0x189232fc6910cc5 0x193c31646258c9e 0x192e327864a8c5b) (w 0x422f3c64f0bcd 0x6cc00841a18342 0x69e0d380108367 0x420d1c1a30021))))) (q (q (q (q (w 0x6c400841a5834a 0x193e3aa80108363 0x42330c7270021 0x1dcc00846638ece) (w 0x19fe3b780108ccf 0x42341c7070021 0x1dac00846918eee 0x2600481c08023)) (q (w 0x702006c00d0381 0xd8426a400f801e 0x139c26e41c189be 0x1376273854889ab) (w 0x139226fc4ed116d 0x6144dc44e5833a 0x1a76354888c8a93 0xb4a012c02503c5))) (q (q (w 0x240d246a18056 0x17c10e46a9801a 0x1c06089728d6f 0xc7c115821c8d93) (w 0x31436ac3250d9f 0x179431e46d78016 0x1b76217898c8db3 0x1c1e2c184310b11)) (q (w 0xf9c393c91f02e9 0xcbe19785e88eab 0x105a3b3c34106ad 0x31c20b476b8182) (w 0xd3444085ac8edf 0x3c00486768ee7 0x9dc4be4777801a 0x22de0fc82cc9103)))) (q (q (q (w 0x1b3e14486cf1301 0x1152490c0e31339 0x394221497581b6 0x25f632f86b292ef) (w 0x263630a86b10a21 0x114c4f680bd0ced 0x2f403086769333 0x114c4f684990936)) (q (w 0x150429f88d48cef 0x26e61938354933f 0x2776134833706ad 0x1262507c12f02e5) (w 0x1b22508c3fd075a 0xb422b46c9818e 0x1dde3c687769427 0x28561a486590cf5))) (q (q (w 0x1a8a50bc27306ad 0xa7c2ca4a198cb6 0xf8214fc5a70b5a 0x179a50dc3c50786) (w 0xf941f08049002e 0x11140598404943b 0x28743404a1f8882 0x110422280b3080a)) (q (w 0xf3e1e783bc8167 0x19f41bc838906cd 0x1e2c2208a1f07fa 0xde2340c7950f02) (w 0x28863c68373081a 0x12e631f868f0971 0xec2347c33f0019 0x288e1f283e10092)))))))) (q (q (q (q (q (q (q (w 0x276a512c3d1013d 0x19da4edca0501f2 0x17a435a4677881e 0x258c0a184c48d6b) (w 0xd2446284cc940b 0xda41b58a04944f 0x281620783790772 0x28a60a483b90939)) (q (w 0xf8a50eca1d0ce1 0x16f43cc4a2b875a 0x3bc4ab4a2d8f2a 0x1a1e34384cc945f) (w 0x28c63c885bf0f31 0xdac2d04a338aaa 0x136429b89b306f2 0x28d614489a50b0a))) (q (q (w 0x60451a89d10ef9 0x4bc0a287090e52 0x1e3c1bd849b0932 0x1e1435e8a2d1466) (w 0x168445989f4946b 0x110420f888c93eb 0x245c476887f0166 0xfc426586930d2e)) (q (w 0x51418f4a3786f6 0xdac2c284c509be 0x1e441bc828906d2 0x283251cc7990b7e) (w 0x28cc3c784a3146e 0x1e1435e84890ada 0x1e443c087490f2e 0x1e6451a8a2d0b7e)))) (q (q (q (w 0x28ee15b85a0946b 0x1c2439484b70d09 0x1a9c5064685828a 0x1a2435f849d075a) (w 0x1e6434285bf0f22 0xff422088e70d2e 0x28cc3c7837b146a 0x1e4251ac6bd0f0a)) (q (w 0x28f63cc85bf0a9e 0x28d42518a370f26 0x28b42b68a330f1e 0x1e5c3a487810912) (w 0x1af64e286bd0f0a 0xa3a519c38508a9 0x28d619283210552 0x1e6430486930d09))) (q (q (w 0xe6c22b80db02e6 0x4bc33b845906f2 0x1ca40a287090302 0x28b4518840f0936) (w 0x233c0b946858d7a 0xe0c45783248e13 0x1b9c17188869463 0x113c22b847713b6)) (q (w 0x258c1d6840306ea 0x270426284d3028a 0x28141b4836b0f1e 0x1df43c883790aaa) (w 0x1e343cc8a390b7e 0x1e4c1f8840f0f2e 0x1af43428a2d147a 0x86c0a083208807))))) (q (q (q (q (w 0x100e20189c48d0b 0x1e3a35ec0c70dad 0x85419046d78aaa 0x14fc2b0478d866e) (w 0xeb424e43ed87da 0x28de1de849c93b7 0x1e2251cc2890599 0x12ec1b944038806)) (q (w 0x9cc1ac44bb897a 0x19b63368904947b 0xdec1e18a3f9446 0x10841f886a708ba) (w 0x29061c184548843 0xd4a4bec97d0a25 0x11c41b94a4385ee 0x3fc519447188ea))) (q (q (w 0x12bc22d84ca948b 0x11f423d8372948f 0x292e18483589493 0x2192526c6710761) (w 0x4b2432c43307a6 0x167c2dc4a4f82ca 0x294e18485ba94a3 0x15941ca81f512f9)) (q (w 0x4fc24d497d8ac2 0xc84061828e94ab 0x155426d4a57863a 0x296e2f3867094b3) (w 0x167a52ec28705a5 0xbec2dd4a5f856e 0x298e01d812a94c3 0x6dc2cf4a658616)))) (q (q (q (w 0x281c2c14a678a3e 0xde41ce844e940f 0x10542c44a69881e 0x29b6070817294d7) (w 0xdca537c0db08ad 0xa2418f4a7187a6 0x29d62df879094e7 0x100c207847506f2)) (q (w 0x29de51685c10f0e 0x11f437389d90e51 0x19b253cc45906f2 0xf0c2e88a23137e) (w 0x1a5c35384cb148e 0x1a2447386bf0bda 0xfc453c83fd0882 0x11643c487810f16))) (q (q (w 0x1e3c1bd85230b82 0x1e1451684030aaa 0x2ca336ca0d14ee 0x19b453a4a77948e) (w 0xdec36b466d8f32 0x19bc22e863e94eb 0x148c53a8a230d02 0x29e62b687810f16)) (q (w 0x29d453c84c70d01 0x100450e4a798ada 0x23b43408a230882 0x27bc349853f122e) (w 0x1d243c084cb0ce6 0x20a50ec3f10f22 0x133c2fb8019030e 0x219c46186a309ee)))))) (q (q (q (q (q (w 0x225435c86c10382 0x12451f853f07da 0x1e043c586a707ca 0x287422d845d07e2) (w 0x14b40e0408386f6 0x1ae427983ed0a5b 0x13ce33a891712ca 0x162c0bd89b90bad)) (q (w 0x230c36d85b9099e 0x1dfc36086bb0612 0x28fc041853f07da 0x116c23086e709e6) (w 0x1e3c1bd8a1d08ba 0x1e043c583f10aaa 0x1e1428387990ada 0x20e3c8878714d2))) (q (q (w 0x23b4461842114ed 0x158435c86c1122e 0x20c3c785d106f6 0x153c3c9855507e2) (w 0x1e2c2838a690f0a 0x1e1c2b687490f02 0x20e3cc85bf0f22 0x258c2c485371461)) (q (w 0xde42278999115e 0x19dc2078a0513da 0x100452d83b086f3 0x1104024801706ca) (w 0x23b443183e50166 0x132c3398693122e 0x1ac04e404987e2 0x249401e818f06cb)))) (q (q (q (w 0xc24185877f0eee 0x16642eb85bb049a 0x1b6c2b285b50b16 0x1e6434c86950bda) (w 0x14fc4fc8a21099e 0xf9451f80730782 0x116c22e83f10f16 0x11843738a530efe)) (q (w 0x1d242b68a750092 0x1e441bc87850f02 0x20c3c387990b7e 0x28b433687891386) (w 0x1a644fd44018806 0x294c3bf84010d7e 0xfc402484610dce 0x29d42b687490f02))) (q (q (w 0x1e443c383790f0a 0x270c04187990b7e 0x28b420187890cda 0x1e642df8791141a) (w 0x28fc4df86d686f3 0x1e043c586bf0bda 0x1df2200c3f10f22 0x17a416a82d71472)) (q (w 0x13e412c83490386 0x25f40e0877f0a1a 0x1a8c52985610aca 0x197c37389650d72) (w 0x132433a89170cca 0x1a0453c845d08c2 0xfc420086550d12 0x168c3a487810f16))))) (q (q (q (q (w 0x12bc2e885d50ada 0x19dc3c28a750966 0x1e443c383790946 0x270c04187990b7e) (w 0x28b420187890cda 0x1e642df8791141a 0x16043b785828107 0x100619b835286f3)) (q (w 0xa92201c28913ed 0x18642f0427984f2 0x10860028100854b 0x132628c851503c5) (w 0xc7a279c46112ed 0x12ec24e44f9856e 0x19b636684cc8bef 0x96612c825b0bd1))) (q (q (w 0xd5212dc0ef02ed 0xf344b4467785ee 0x1aee0a489d28d03 0x1b3620980fd08a5) (w 0x128236bc5970b01 0x1762373c415028e 0x11fa3a4c5e1016a 0x11fa3b7c36906de)) (q (w 0xa341924777874a 0x158426184d08eff 0x1e2e20a8a548f13 0x13423c7c42d0835) (w 0x130c2b3461d8c3a 0x1e4e19f81668f23 0x26a2041c0830f05 0xc1c2dd478381c2)))) (q (q (q (w 0x249621c8a5e912b 0x16dc4bbc4350b3d 0x2666133835692fb 0x6824dcc12102dd) (w 0x1ed24dfc02f0182 0x171c3d649c3896e 0x27ee0c3872a93f3 0x243a4f4c4b713d1)) (q (w 0xc92502c331096e 0x17c0d14a0d8432 0x2886040879e943b 0x288e23782e9144d) (w 0x1782516c8730481 0x1792518c24f04a6 0xc9209bc1370272 0x1d3a52ac3210552))) (q (q (w 0x243d4800f001a 0x10d4216858094b7 0x5c60b889ac94d3 0x21ba53ac2190641) (w 0x10b43b5486f81c6 0x29de142831c8ed7 0x121248cc91907c5 0x296a241c48306d6)) (q (w 0x6143d244858f52 0xc141ac4a5b8e56 0x29ee17f835494f3 0xc7a3b3c2670ecd) (w 0xcfc2424a7d851a 0x14243b94a7f8682 0x225c27b477384ae 0x21fc44648978b5a))))))) (q (q (q (q (q (q (w 0x132c4f786970b96 0xfc43cf49ef8a12 0x1d3c4578a6a9503 0xa142cc85829507) (w 0x2a1e34984cc950b 0x2a2617f83050909 0x9f209ac13502e9 0x20a2545c2990c7a)) (q (w 0x1bd2546c5bd0512 0x240616e890108f2 0x25b64b68a6712dd 0x299e22789bf08a9) (w 0x126a31bc6370485 0xd0a547c3730866 0x2a4e1178a918552 0x1152470c8e10699))) (q (q (w 0x2fc0d2478f8f1e 0x12742178a70952b 0xe6c1c34a718942 0x104454bc45708a6) (w 0x2a6e20785889533 0x103c2c082ad0b11 0x2a7e1118940953b 0x2382547c9a1151d)) (q (w 0x63437948e185ba 0x240648087a49543 0xc841928335051d 0x2a961c083729547) (w 0x1782553c931107d 0x21cc11f4aa98c4e 0x2aae134840090e7 0x2ab61d2839d08a9)))) (q (q (q (w 0xecc24e83d90a71 0x2ac611a854c955f 0x115c2298381151d 0x2ace12b89488703) (w 0x275c20c842f0939 0x2ade2178418956b 0x161255cc1c91045 0x162c46e4abb8182)) (q (w 0x2afe01380a0957b 0x1f12453c257114d 0x1eec3df87b912c2 0x11e40cb48a7914e) (w 0x29424e806d06f2 0x1cc534899b0142 0x1ef42e087ce92c3 0x2b0e2e0880e9583))) (q (q (w 0x159c1f88ac5905a 0x95c12088850d72 0x17043f34ac79582 0x2b1e5638ac98ff2) (w 0xcc45594acb92c6 0x2ace41687150f7e 0x1f14566c37b07c9 0x95c2af87bb0f72)) (q (w 0x1a4c2f889170482 0x5ec55984cd0d3e 0x12f41ed88a7014e 0x2b2c1bc849d0946) (w 0x2584283845907fa 0xdcc28f82090406 0x13a42c08a69074a 0x258c403455f8106))))) (q (q (q (q (w 0xb0c2e080ef1032 0x7241228631119a 0x1ebc3a0884710b6 0x9dc04189610abe) (w 0x13a453483730b06 0xe9428f82030412 0xc6c18a83530a6a 0x80c2d9820d0432)) (q (w 0x157e2c183a50a3e 0x20623c4c3f10f11 0x2b12453c85b0b82 0x258656488a70f12) (w 0x2ace0b483590685 0xf74559817b12c1 0x1e92565c53b07b2 0x24642684ab99572))) (q (q (w 0x229c562891987e2 0x5ec01a80731592 0xf441db8ab3034a 0x2b2c29c83ad079a) (w 0x11e4225844901ae 0x1164557832106f2 0x6d41ff85b30a0e 0x147c0db82030412)) (q (w 0xe941b98583018e 0x2ace274858114d2 0x240407082571251 0x1cdc3d286f50f7e) (w 0x14ec29c83ad1232 0x20c56488a712c2 0x65a565c45900e6 0x2b2c01a81af0d0a)))) (q (q (q (w 0xde423c844b0892 0x1604063831714d2 0x3bc45d4acb8b06 0x1efc3fe833104ae) (w 0x1cdc3d2882d0e2a 0x3bc4964acf904e 0x1ee43f281c904ae 0x1e24398879f0fde)) (q (w 0x201c077899c95a3 0x2b3c56887af0e82 0x110a568c0a100e6 0x2b440e64ad381de) (w 0x51429c853b07ba 0xff456583b3081e 0x4bc2ab858108b2 0x14e41ee80a6839b))) (q (q (w 0x7341bc8acb8766 0x16cc2c1831706a6 0x824101855f1566 0x29a41b9851f07fe) (w 0x2b4628383a509d2 0xf441db816f0295 0x258429d8539079a 0x2b4423c840f01ae)) (q (w 0xffc2838459039a 0x2acc18b83530412 0x80c2c180c7036e 0xdcc2af85b30a3e) (w 0x13a42c08a69074a 0x52c03680a681af 0x31c052817b00b2 0x2b2c0bd85830b02)))))) (q (q (q (q (q (w 0x2acc10480d702f6 0xdcc2af851f0406 0x35e2748a69074a 0x1aa42a382150a71) (w 0xdc41d984810616 0x17aa0e6c2a706d2 0xfc404080ef030e 0x155c041873b06f6)) (q (w 0x200441087c30fda 0xc243d488391062 0x73422c848106e6 0x20439941cd818e) (w 0x3944e484f2876f 0x208c3d586f90abf 0x157c37745eb9006 0x157e3cf87e50fd2))) (q (q (w 0x28fa4adc95b0105 0xfc40248a470966 0x1e9c3d787a50f6a 0x1a4c4ad874d0f3a) (w 0x1a2447686490d7e 0x11641bd84410d1a 0x25860c287328093 0xfc432388c309a2)) (q (w 0x1e8440387fd12b6 0x17ac2af80490de2 0x7341c4847d0aae 0x15b42918489081e) (w 0x29a422c83fd04ee 0x160406b85b705aa 0x61439a40498b06 0x6143a34ab38de6)))) (q (q (q (w 0x2acc25487031597 0x229c1f884cb09a2 0x191c4618ac51592 0x1aa24adc45912b6) (w 0x2ace153878d060e 0x1e8c568c5c10f69 0x20542e0884c95ab 0x155c56a895b15af)) (q (w 0xb54024837908f2 0x160c13b80d70b6e 0x17b42b1404994d2 0x2b6625b84cc81af) (w 0xf54538831b0a71 0x7341fd89310766 0x160c2c0840f0742 0x7362aa804914d2))) (q (q (w 0x95c0c680e11251 0x208c423873d0df2 0xd44ad87c500e6 0xb540f08ad51566) (w 0x256a538c47904ee 0x211c37e87c905ba 0xd4c0398ac70f5e 0x141c1ff8203006a)) (q (w 0x1aa401c8a710b6e 0x278c18a831b042a 0x160c0638277150a 0x112422584790aae) (w 0x14e410683710b02 0xde41fd83d50796 0x1241d08a69039a 0x153c2ab80830aaa))))) (q (q (q (q (w 0x73636f83208093 0x158c3d7825b100d 0x194432a86090bda 0x3bc4d44371869a) (w 0x6c402c80a08893 0x256e01480a08dbf 0x1b7e11a83210dbe 0x14e41dd805d0141)) (q (w 0xe8c1d483690dbe 0x15544b78aad081e 0xa9c35482150a9e 0x160406389930b72) (w 0x1242da84e90b06 0x8bc0e685388dbf 0xeea0e6c2150462 0x1b7c11b853900ae))) (q (q (w 0x25bc1b4840f039a 0x1aa410a854f0aaa 0x31c4c985b9054e 0x16d427485830b02) (w 0x125c19041cd8092 0x85411b82330a72 0x1cb450a86a68777 0x1ccc3a0873d0e62)) (q (w 0x1e6c07787ba8dbf 0x1964450834902ee 0x1e7c51787b893c7 0xf8a50ac67b0d4e) (w 0x28543f74a2f87e2 0x278c33d8a2f0fca 0x211c1bd83e6942b 0x19ec50a88070fe6)))) (q (q (q (w 0x5ec56786df13c6 0x256c01a812700e6 0xcf411780831126 0xc840d2830d064e) (w 0xeb424b83b91566 0x1aa410a82d504ee 0x78406384e9054e 0x1ebc224874083c3)) (q (w 0xfc412b87b8861b 0x1c1236fc5610ac6 0x5d43a3872d1356 0x1b7c36186591142) (w 0x95c1b846df861a 0x1b7c40387bb0e66 0x280c56743719406 0x112439b437186e2))) (q (q (w 0x201a36fc7a50ffa 0xdec399430d861a 0x228448b817507ca 0xfc44e786c30d72) (w 0x5ec2af86df061a 0xdc418483570bd6 0x282186c08305aa 0x4bc0a2830d00e6)) (q (w 0x14ec11a82310642 0xde41dd81e10a72 0xe741d483a3039a 0x155c2aa896f06d6) (w 0x13a435482150a9e 0x264c2da82a70a0e 0xff413b80490b72 0x1262c18581018e))))))))) (q (q (q (q (q (q (q (q (w 0x19d20e6cab10641 0x20439641e1923a 0x24333430d8f72 0x221b8c83d001a) (w 0x1aa21bcc26104ba 0x7921d4c26104ba 0x320f2c24b0ab2 0x1cec00443bb8e76)) (q (w 0x157c1dd86608abf 0x1d4a1ddc73b001e 0x1f0c004800d001e 0x160c38388b28abf) (w 0x19b633685aa8bd7 0x1b7e3e2837b0f75 0xa9e15382af0639 0x224e10081fb0495))) (q (q (w 0x22ce25484ab0e45 0x1bca48ec4dd0b05 0x156a4adc81d08de 0x156454b49e38a72) (w 0x28562098a969407 0xef20f2c89303c9 0xb4a538c4a11342 0xc1c0044ab383b6)) (q (w 0x12dc40f4ac78602 0x1fd2389c8b30e26 0x154426c458d8b1a 0xdec3cf48b38a9e) (w 0x2941eb8070959f 0xcd41aa4adb813a 0x2b7e01d812495bb 0xd62256c7130959)))) (q (q (q (w 0x27b40804ae1860e 0x15a41fd4ae388a6 0xffa2b4c3d50746 0x2b962db85b9074a) (w 0x10d41b583ff0b75 0xc7a573cae50b3e 0xfc42674ae980be 0x110447c83e095d7)) (q (w 0x2bb62f8868c91f3 0x21da1fcc3f906e5 0x51424d4877849a 0x81c1d2852095df) (w 0x17043a345218b66 0x232e46582428b67 0xb3a2d9c5b30e69 0x8240504af18bd6))) (q (q (w 0x170439a4af38406 0x2bde17b840095eb 0x1bd257cc2f70b75 0x20aa57dc45f08ca) (w 0x2bee57d870108c2 0x2bf63fe846f0de1 0x202a57fc2f306b1 0x1f9257dcafb15fa)) (q (w 0x279257ec6ef08c2 0x1bea580c44f073a 0xd4a581c82508c2 0xcfc1dd4b0584ca) (w 0xc041dd4b078682 0x5f45364b09860e 0x34007801094db 0xc1c1808835158e))))) (q (q (q (q (w 0x113c1ce85ba9617 0x132c2e88564961b 0x2c3e48b86930d72 0x19c2588c5d10995) (w 0x13c1d8820f0c5a 0x1a7c2f882410b82 0x159429f85411622 0x18b40d5820e8a7f)) (q (w 0xec433786710c7e 0x291c265804f0966 0x17c446182410b82 0xddc29f86c30d82) (w 0x2c3c1f183e506ba 0xce41aa404f87e2 0x16fc02741ab8612 0x1a4c4e184cc8763))) (q (q (w 0x2a043d7453f8c12 0x99c13684848c5b 0x19be069812c8c7f 0x1342338c06d06e5) (w 0x20448c46c187e2 0x2924181866e9387 0xda41b78480948f 0x1dae225876a9503)) (q (w 0x2a221ffc4e907fd 0x6440d54a8985ea 0x1aa600786a88357 0x2aca545c5711515) (w 0xd144804ab381fe 0x2c3623a8b0c9203 0x27624e0c92b1381 0x24c457249d988c2)))) (q (q (q (w 0x28160c58a0495cb 0x267a523c1bf148d 0x634511499f89c6 0x177c2fa80849447) (w 0x17d619a85a0810b 0x2c3e41681810e45 0x2c4638385a10b05 0x13da509c0291425)) (q (w 0xdec4264b1386f6 0x340d04b158ff2 0x21342848860962f 0x1ad635a85129633) (w 0xb3a58dc5030b05 0x1d1258ec5b7055a 0x2c7e28385090b6e 0x2c86422850910a5))) (q (q (w 0x24006800f0d21 0x2f40804b23907e 0x2c9e1ee8070964b 0xc7a134c26915ed) (w 0x1adc18f4b29817a 0x2cae19a81bb125e 0x17aa596c0fb059d 0x76426c4b2f8512)) (q (w 0xa2451c8b319622 0x2cd6432849a9667 0x28e259bc8b3165d 0x69a59cc40303f2) (w 0x139c004800d001e 0x2cf613f86a89677 0x3459fc00f0341 0x97612e84009683)))))) (q (q (q (q (q (w 0xd4a5a1c4310b3d 0x91e19a892f048e 0x25b2326c1ad0c99 0x103c2c0496d8872) (w 0x2d1620789ec8b03 0x2d1e09981310bcd 0xeea5a4c1450939 0xd6419b833504da)) (q (w 0x62c3968b4b86aa 0xee44eb4b4d82f6 0x2d461bd8730969f 0xc94190833d1679) (w 0x296652c853896a7 0x2d56133826d1679 0xb425abc2890639 0xbc1674b598062))) (q (q (w 0xb3a5adc2891472 0x2d7601781d7167a 0x25a25afc2b30b05 0x2d8622984570736) (w 0xc721cdc39b090d 0xb425b1c277064e 0x16ea5b2c02b0052 0x167a5b3c3a30742)) (q (w 0xb3a5b4c28904fe 0x76459e4b6b81fa 0x8725b6c2cf05a2 0x2692504c9bf1412) (w 0x16fc39f4b6f8896 0x2dce3a3821b16e3 0x28245bac5bd0e85 0xeec0e9874716e6)))) (q (q (q (w 0xcd41dd82f3059e 0x52457a4a09866e 0x282419280bd0cc2 0x75c1798747059e) (w 0x282619b83350776 0xeec1798a3916e9 0x28243a38337066a 0x25f64be8af89413)) (q (w 0x248c5044af58a32 0x2d3418286e29247 0xeec19c87050312 0x2ca504c337066a) (w 0x153c5b840b386f6 0x235c3994b4d8e8e 0x141c27b837506f6 0x142c27a4b738b76))) (q (q (w 0x2a6c06584d3133e 0x2a3c097831702a6 0x103c23c84750dc6 0x1cbc39d80b30e66) (w 0x1cd43a183270e4a 0x9e2285c4590e62 0x185c2ef80cd05b2 0x2d2c0ca86290dc6)) (q (w 0x8fc023807f041e 0x1ce4392872f0486 0x2dc20342798e62 0x33432d842b02a6) (w 0x7041bd86e30d46 0x2b8427a84f7032a 0x142c13c824d0aba 0xfc40f485cb0a82))))) (q (q (q (q (w 0x181c2f886970d2a 0x116447689170d3e 0xcd41dd830716e6 0x2bac3498867066e) (w 0x1cc42ab87290392 0x170439a85bf0e7e 0x1d0450485bd0e86 0xce438284b7169a)) (q (w 0x1cac3a383270e6e 0x162c58f42799246 0x116413c87890bae 0xcd41dd830716e6) (w 0x1cd42de8743066e 0x155c39481c90b82 0x1a5436d869310ce 0x16fc39f873115d6))) (q (q (w 0x282419389230e56 0x1d1c25b8b4d0e82 0x9e639b83390e0a 0x13d423584670a59) (w 0x1d1428489ef07da 0x1a6443385ed04f2 0x7241f88aeb0d26 0x1cfc2ab87290e62)) (q (w 0x1cbc50485bd0b7e 0x1d1c39b84b70e72 0x2d343a083390e0a 0x9e639e89230e56) (w 0xfb62df85550e7d 0x16ea13cc74704f2 0x176a203c5b712ee 0x10ae171846501ca)))) (q (q (q (w 0x258a27cc4f91379 0xd1a285c05f00c6 0x3c372452d91b2 0x1bdc00486f7001a) (w 0x3400480108abb 0x68a2e5c835001e 0x2c422ebc00f0012 0x176e17b82f31676)) (q (w 0x3c00680090eb1 0x7243cf46078fda 0x384378465b8fde 0x243b1469581de) (w 0x1e8236dc00d001e 0x1a5634a86e901c6 0x1ca60e480e10df1 0x198a36dc8210db5))) (q (q (w 0x20c4006800f0012 0xdc600783709063 0x212a491c1c91259 0x126a4bbc7b30392) (w 0x282620789a116c2 0xe761ce83a511ad 0x2c7e1cc83a111ad 0x1b7446b84fd1601)) (q (w 0x258c1ce83730d02 0xe76207849b1342 0x13f657580811121 0xb025a6c08107cd) (w 0x16fc4164b7381de 0x17044164b77904a 0x15be2b784f496f3 0x22c427a858b1101))))))) (q (q (q (q (q (q (w 0x21fc46689650b52 0x2dee10a8b569103 0x2df639b80810fd1 0xd225bfc2570695) (w 0x2aea5c0c2dd0306 0xbdc1664abb952a 0x225628b88949707 0x20a25c2c0811259)) (q (w 0x16d25c3c82d0b7a 0x2d5a2dac4ed09d2 0x16125c4c3370426 0x2fc2294b8b8512) (w 0x1374299821c971b 0x25ae0dd896a971f 0x20225c8c3f10fc9 0x1a6c1f04b938b7a))) (q (q (w 0x1ff40c38732972b 0x12bc32f4b978f76 0xcae195832e9733 0x83a197c5bf1019) (w 0x2e4c4064b9b808e 0x12cc25786649727 0x8fc5cd8242895f 0x26fc10d89b29737)) (q (w 0x26944528a391622 0x229659789bd0512 0xb425ccc4b31731 0x7425cec1df01ee) (w 0x74611f82410032 0x4f4141c283063d 0xede1db87e4973f 0x23025d0c5bf1009)))) (q (q (q (w 0x2043f24ba3827a 0x5142e087fa974b 0x2ea60328166974f 0x25fa5d5c9b31621) (w 0x10544ac4bad81b6 0x179c335837e975f 0x19ae28a85b686ff 0x2ec62c48707082d)) (q (w 0x26ba5d9c3050eb9 0x16e24d7c33f05fe 0x17625dac5990602 0x34408240ed81da) (w 0x2ee61f88886976f 0x29625ddc19306a1 0x39c0764bbd8a9a 0x2efe319824481db))) (q (q (w 0x16525e0c0230139 0x6540524bc38d8a 0x2f1e34a8732978b 0xfe25e4c8ab0481) (w 0x9ac3ae43f987ee 0xab45734bcb84e2 0x108c2ca42ad95ca 0xb32211c5a90b5a)) (q (w 0x2182154c2a9055e 0x205a2cac8530b7e 0x206a2d4c5bf0b82 0x1b6413e4bcd8b7a) (w 0x224644884d08db3 0xc7c192822b0685 0x177c301813a979f 0x180e04089288277))))) (q (q (q (q (w 0x5dc455c8ab0489 0x2f4e1fe8b8a97a3 0x21725eac0810ff1 0x170440e4bd78b7a) (w 0x2f6e2e1885297b3 0x9f25eec5c310a9 0x5245614bdf8b7a 0xd6c1af84469587)) (q (w 0x67405a86d897c3 0x2a1e22c8a868db3 0x2f8e07789cb13e1 0x2672199c64d0665) (w 0x17045e6448b8916 0x16fc2de88508c9b 0x2f96198870e979b 0x1e8a5f3c37b12a1))) (q (q (w 0x15fc0244be98b82 0xfbc4d64beb8afa 0x13321bbc37708ba 0x171442f4bed88be) (w 0x199a326c64d103e 0x4bc4f34bef8b7a 0x2fce11a8a9097e3 0x1d0c5fac5bd0e8d)) (q (w 0x2fe62df87b497ef 0x217a5fdc43916d1 0x2f5c4304bfd97ba 0x10cc1d2848097ff) (w 0x1caa600c5b90b6e 0x2dc43a34a219442 0x1a5407286e296e3 0x16f437f4c03887e)))) (q (q (q (w 0x301e0408176980b 0x30143814c0981c6 0x175e00685d69817 0x3036007800d0295) (w 0x1aa2607c257121d 0x1b62608c26b04e2 0x24ac41e4c138532 0x1fc42e187f49257)) (q (w 0xdc641e8370982b 0xf3e031852f079d 0xb32297c25713e5 0x2f6c42e49f38342) (w 0x14bc2618aea97b7 0x14be12b830c8987 0x1e461f8879115d5 0x305e38e833110b5))) (q (q (w 0x306657588c51151 0xc92246c67b0919 0x199260dc5d7181a 0x218260ec4b50962) (w 0x232c5664bd997b2 0x21ac4d548cb8392 0x70c16a82d0983f 0x308e121834d1843)) (q (w 0x2dca612c5150b75 0x123c24548df91be 0x61c46f834c8917 0x17542e688dc984f) (w 0x124424584cc9853 0x124610983208917 0x2e8a615cb3d13ed 0x1c0a54ba38282)))))) (q (q (q (q (q (w 0xec04e4c2d800a 0xd244548c16985f 0x306e3548c1a9863 0x1d62619c5bf0fe1) (w 0x4261ac149028e 0x4ea61bc8d30b7e 0x16f442b4c398096 0x199c2de88d29877)) (q (w 0x2ff65e68bfc8ccf 0x49261ec3270471 0x6944f94c3f81a6 0x31062e0886093e7) (w 0x133a531c2f914c5 0x34c094448d891a 0x50409e87629887 0x311e546882c988b))) (q (q (w 0x27a49ec93d0585 0x151411c4c4980ca 0x16e22a2c06b042a 0xf6c04f4b6996d2) (w 0x31362e287429897 0xc0c627c5990b71 0x2c4e0e48b1298a3 0x314e42d85bf109d)) (q (w 0x16a440f85c710a9 0x3156142831e8b53 0x5a230cc6191461 0xcec3ae4a3190ca) (w 0x1e7c16f87f698af 0x24007868298b3 0xc2c1dd4683801a 0x7f40124c5b8606)))) (q (q (q (w 0x1f1c2df87ce804b 0x317613b82c283fb 0xc7262fc5990b6d 0x15ec2db4c6198ba) (w 0x318e0c0870c8af7 0x175a632c4ab0e19 0x170c40242298452 0x2043f84c679012)) (q (w 0x2f762de8bdc98d3 0x31ae41285c31051 0x4d625588cf0269 0x12ae42985c71039) (w 0x1d1a467c2b70b05 0xcd453d4c6d961e 0x31be2df85ca94f7 0x2662638c2670db5))) (q (q (w 0x65451e4999866e 0x31d6040874698e7 0x1c443f284b709f9 0x36c07d8807101a) (w 0x4d263bc0fb0e66 0x7245df413587e2 0xfb43a34bbf8c1e 0x31e61dc81ae87db)) (q (w 0x1baa583cb0706a9 0x1b8a63dc187030a 0x122a63ec187031a 0x243b0448b88c2) (w 0x157263fc00f001a 0x1b82640c18504ce 0x1c12641c1850302 0x321664186e30312))))) (q (q (q (q (w 0x321e60483f11369 0x21bc644c37b108d 0x1fda645c081190e 0x4d2646c6ef08de) (w 0x204c63f41358102 0x323e28487c498ff 0x3246381846f10c1 0x324e3818c090e8d)) (q (w 0x1fe264ac4b70e41 0x203264bc70f096e 0x218264cc70308c2 0x16fc37d4c95992a) (w 0x32762de883c9937 0x2b8264fc5bd06e1 0x25f2650c26d0326 0x6dc0fc82031472))) (q (q (w 0x324c3fc4ca385e6 0xfc443a4c93901a 0x21d626684cf191a 0xb3416781df0205) (w 0x2a9c3544ca593ee 0x64c1338350994f 0x32ae19f83709953 0x21bc42d85511629)) (q (w 0x6143fc8081190e 0x32be0c98a16995b 0x6143fa8c8710ad 0x28040074cb188c2) (w 0x100c30f8ca50a06 0xbdc49882891472 0x269429986ce9403 0x2c36480bd0efe)))) (q (q (q (w 0xb3c0ec86cf8206 0x1dfe1448a3916b6 0x322a652c37b10dd 0x100a645c461030a) (w 0x229259bc551166e 0xcdc5bd48a589ae 0x322c17686071967 0x8ec59b88a50806)) (q (w 0x1fc46438c529917 0x61465685bf1916 0x321e11d8b3708c2 0x321a645c02912fd) (w 0x8ec083843f1402 0x32c62de8cb0990f 0x1fd442480811949 0x32b465885510b7a))) (q (q (w 0x321c652c461030a 0x32b65aa89f6990f 0x1dfa658c0bd0941 0xbcc21f81070476) (w 0x2a5a643cca5190e 0x329616884570066 0x128c0b9888f10e9 0x162265ac499025e)) (q (w 0x32e65c18cb78a06 0x235a27dc4fb0af5 0x141227fcaf909fe 0x13fc2d782c9089a) (w 0x103c65c84fb0b02 0x13ee65b82cc889b 0x270227fccb50941 0x2a1c46b457b94d2)))))))) (q (q (q (q (q (q (q (w 0x2c340b983870c12 0x126427f812f0946 0x3fc07e8c7912c6 0x103c2aa8ca501b6) (w 0x12a427e44ff85e6 0x1dac2808af88b5f 0x2a1e17b82cf1706 0x2c3617686a90bb5)) (q (w 0x82a652c3411951 0x64c3b34ca98a32 0x121e1b784868ecf 0x2cc60db8b3113f9) (w 0x26022edc2ed0bb5 0x1a7c29988a1141e 0x116422584cd134a 0x22845074cb581b6))) (q (q (w 0x21d40d0869f13a6 0xce42568cb515f2 0x13fc1a981ff01fa 0x15542018b390efe) (w 0x36c5ad8a390a9e 0xa2465985db059e 0x11345438cb889ff 0xa2417b8a0113ee)) (q (w 0x201c57d86c0889b 0x182407f86930fca 0x4bc05e8173034e 0x2cec19b8b89063e) (w 0x36c2268b371622 0x113614484ff1656 0xbdc597850309b1 0x280614482cf12fe)))) (q (q (q (w 0x1daa226c4ff089a 0x2be44d2877f081e 0x7fc59982cf09b2 0x113417989fd03b2) (w 0x8ec14484ff1656 0x11366438185020e 0x1a3a4fecc9f0ef5 0x2c744be468f8682)) (q (w 0x30ec42d4a0f85ee 0x13441f88c96950f 0x1fe258eca87099a 0x5aa599c7f50b7a) (w 0x9a46154b37864e 0x234a615c2f71262 0x153c5fe4c3b8292 0x224265ac44d193f))) (q (q (w 0x1f94448c08107e2 0x9fc5954cb7900e 0x2cf45aa8af69657 0x2cac280897c9973) (w 0x32e45c1855505ee 0x32e617b89310476 0x100659e8b550801 0x1004166861f162d)) (q (w 0x327664e8842962f 0x8ec64e8b2b162d 0xc7c5f88b1c962f 0xb1c4fe83370ece) (w 0x3fc07e8b1705da 0x61464380db196e 0x2c5e2268555196a 0xb3c2008bcd1085))))) (q (q (q (q (w 0x28cc2908504979b 0xb1410988fb070a 0x4bc18f8321050e 0x2284599808102ea) (w 0xcdc3b38b1d0d3e 0x2f341768b9313fa 0x11342aa84d5162e 0x135665a8185190e)) (q (w 0x24bc19a8ae90365 0x16f43bd450584fe 0x27dc64e84008a43 0x4bc3c644018476) (w 0x1a7c45081750ab6 0x2a1c04083f109a2 0x10041768b3313fa 0x32d426a844d030a))) (q (q (w 0xe9452844d58476 0x9fc4be851f06d6 0x2bd2497c2f713ee 0x2a1a4bec2f3036e) (w 0x2ff24fecb3307e2 0x31e45de4a518aaa 0x3fc574c64d155e 0x136c0da855b196e)) (q (w 0x86c0a480db0476 0x3f43268bfd035e 0x294406d8cb701fe 0x2ba42ad4af5993e) (w 0xa1c1a98315062e 0xb4416781d703f2 0x136c17981b515ea 0x135464f8a510476)))) (q (q (q (w 0x13562268185190e 0x2032574c3391775 0x16bc4034af58b7a 0x16be4068afd0ff6) (w 0x234435f8a2b0939 0x12a464a860f12b6 0x324427e81770946 0x23ea515c3f10102)) (q (w 0x4ec4ad80430822 0x5d443a84b70952 0x19ec48b88a10d26 0x114c22a837507ca) (w 0x28ac06d80dd01be 0x3234522808107e2 0x2bec3f0877510b2 0x6140838cb91922))) (q (q (w 0x13542378459089a 0x2f5c6484043996a 0x32d4021892f01bf 0x11bc22681070476) (w 0x28ac3fb404389aa 0x2bec42c80db01fe 0x6d422c889516da 0x16ba43ac2f30372)) (q (w 0x36c24d84591602 0x2e0c49283170862 0x2b9c1a9859f05a2 0x11646518af90b72) (w 0x37c17981b9036e 0x11bc0218cb510ea 0x614083844d09aa 0x244b94043990e)))))) (q (q (q (q (q (w 0x2459f40df8d52 0x4d43904431801a 0x4d63fb8859103a 0xe6e229839b08ad) (w 0x32b2226c19302d5 0x2f450e44d584da 0x9e418f831d059e 0x1d1c5ba828916b6)) (q (w 0x25f4615459f8086 0xfb602183ec8b5f 0x21d65bd84d9165d 0xcdc1f685bd0e86) (w 0xbb417b82f30776 0x10e02187470b3e 0xfb600781a11705 0x2be22cfc1951495))) (q (q (w 0xcc0f145158a2a 0x2876136868292fb 0x10c38185551935 0x13645b786109457) (w 0x13fc30f82cf0efe 0xbdc1448a390806 0x1c0c3808a2b180a 0x26fa515c0430476)) (q (w 0x187c59584fb001a 0xa241678555154e 0x294427dca3903b2 0x291611d8a2b05ea) (w 0x153c4e981490269 0x45457c8b310d22 0x24cc16781ff06b2 0x28e45ad84031672)))) (q (q (q (w 0x277c522823b0512 0x27aa09aca2b05ea 0x8ec2d7892f1946 0x28ac09a8bff05ea) (w 0xce433b4135948a 0x7fe0bd8c830e02 0xcd419b8ca30d05 0x6ac49886771496)) (q (w 0x242c34845af85ea 0xce45748b9d16aa 0x24cc2d7883f0e42 0x1354574470185ea) (w 0x16bc41f872109ab 0x6040ff82f50e02 0x10c11d813502f6 0x187c598855c826b))) (q (q (w 0x326a0ffc2891656 0x1c0c09a85a3114a 0x10c3818c050086 0x301427f81fe8b5f) (w 0x10c38185a30476 0x8ec26a41ff826a 0x301226ac0430dee 0xcdc2d784ff90ea)) (q (w 0x7fc17682f30aba 0x10c38181350b46 0x25fc0148bc083ff 0x1574372806b03be) (w 0x2cc40a0813d1902 0xa24452831f1656 0x3014641833902f6 0x15722d7c7030b46))))) (q (q (q (q (w 0x135417682f309fe 0x7fc64183390b5e 0x168c021823b0e06 0x140c58841ff826a) (w 0x15541448a391656 0x7fc17a8bfd09ab 0x155411d81350b46 0x84c0a08982826b)) (q (w 0x28a455b8b4e89ff 0x27aa2d7c64d17fa 0xbd409a823b1672 0x4d4200470183fe) (w 0x4d60ff82f50e02 0x4d4200c19513a9 0x90209ac1ff05ea 0x1c6434141ff9172))) (q (q (w 0xce40c883508d07 0xcd419b8a1c8e03 0x277c38c835506b2 0x27dc5ce85048e33) (w 0xd441368b550776 0x6544c282791266 0x4d437182f50e76 0x2012021c23b0086)) (q (w 0x6c458641359606 0x2c9a282c76505e6 0x13a41ce4237846e 0x1c8619d8b9e873b) (w 0x2ca23b2c2bb1805 0x9fc27c4875817e 0x22e60038aba89f3 0x31ea2a2c26b0a89)))) (q (q (q (w 0x2c2d7492f9902 0x1ad627086b48b5f 0x2b9a38cc1950e31 0x24c415649d59262) (w 0x151619e8544855b 0x27a2123c2ed048d 0x163444649e98316 0x28da2c6c7f30fde)) (q (w 0x29c420c842f06de 0x284c016878e93d7 0x14ae29584d88f1f 0x2e1a50ec26d15fd) (w 0x1dfc4fb4a2b8086 0x209465988a50bb6 0x8ec41685bf151a 0x22960ca80431456))) (q (q (w 0x1dfa51bcb510e79 0xb3c30f8611022a 0xa2451c84fb13ee 0x28ac11d82f70b46) (w 0x5f439144fb914a 0xcd4591477f8e8e 0xcd41b848a5866e 0x5141904a45866e)) (q (w 0xcfc1a84abb8672 0x2400683ec95cf 0x168c19a8ca3194e 0xfb611782f71262) (w 0xbcc57ec26d06a1 0x10c6384aff89f6 0xd541ab82ed15fe 0x135459c4aff89f6))))))) (q (q (q (q (q (q (w 0x28ac57f823b069e 0x2c065f087d2869f 0xa24581c3370bb5 0x2bfc27d834f06b2) (w 0x119437d434f9456 0xa1c0d244fb900a 0x2c362ab808295ff 0x2ff258bcbfd069e)) (q (w 0x154c0414b1d8aae 0x2c441238a38964f 0x20c26e8b2f1653 0x117c4064b338512) (w 0xd3c5994b39905a 0x16f442d434f962e 0x2cce2de8860962f 0x20a59fc17d0e29))) (q (q (w 0x2cac5884a2b9456 0x2b125a8c28909b2 0x274c0a489c50086 0x2d6c51c8b6b0342) (w 0xa245a88cb30bb6 0x25d22edc34f1456 0xa24594497586ea 0x155c26c8bfd165e)) (q (w 0xa245fe45db8bb6 0x2ca6648882c938b 0x2d4604180431059 0x14125aaca510bb5) (w 0x3f45888b3b1712 0x2cc459584d501fe 0x155414485591402 0x1416207849889ab)))) (q (q (q (w 0xd3c2ed84d516a9 0x135645b89f6869f 0x1d74591845f0db5 0x201c22f88268bb7) (w 0xa1c5b548b790b2 0x2c8e1458b6a9403 0x3f42c284350735 0xe6e20986cd0516)) (q (w 0x2b32488c0fd1221 0xba43b94b2b87e2 0x198c3a9867f0dca 0x31ec63e872c9663) (w 0x2dae2d78bee96ab 0x2bec04185af1661 0x2dbe1a78b55069e 0x57e052815f0141))) (q (q (w 0x16342de84fd0e85 0x1a5c450887f1926 0x256425184cd0d3e 0x193454380db0182) (w 0x8fc297824496eb 0x230c360858c8a5f 0x14bc318863510fe 0x8345ba82cb0386)) (q (w 0x19345438147064a 0x2dbc0418287069e 0xb2e1a78b5515f6 0x21fc4548c8f0b59) (w 0x134434f86970cb2 0x20c54389fd16aa 0x2bec1a782cb05aa 0x16bc5b588d28597))))) (q (q (q (q (w 0xc9410c8bfc8a5f 0x16340a3864c8b1b 0xb2e165852f050e 0x2c4451c82491365) (w 0xa2426e891d165e 0x136427c8b108493 0x163614489d30a5f 0x16be144897112fd)) (q (w 0xb2e16582490d9e 0x732367c3b90ab5 0x1b3c10d8a59155e 0x25ca0e6c4db0292) (w 0x2ff2367c28701fa 0x2cc40e6c64d039a 0x301464849718106 0xd3c367897108de))) (q (q (w 0x2ff42ab8b550596 0x5cc2d94971869e 0x1c4c266869f1142 0x163409781490282) (w 0x17044ad47139662 0x3244372858d0292 0x36c041871308de 0x2d54124839b12e6)) (q (w 0xb2c1a789710512 0xe6e36f87b88597 0x3cc49988f314b9 0x1c4e0c38bf68dbf) (w 0xb2c36f81cd0ccd 0x3ec47d41cd963a 0x16340a0870c8ccf 0x23ee39687530302)))) (q (q (q (w 0x198438281410b19 0x23ee47d818b030e 0x17042c681490f79 0x243a499c7cf0ea6) (w 0x27ca487c5cf0b9a 0x24ca4b8c1a7165e 0x52425688a7181e 0x17c5ab83270282)) (q (w 0x31dc22f89710b1a 0x23ec4b8858d0282 0x9242d786df0106 0x736165834f039a) (w 0xc7c10683271291 0xa1c0d142cb864a 0xd2a256c321063e 0x128c343487390e6))) (q (q (w 0x1a1e250849d07fa 0x1b92499cc630e59 0x63c0b346678cce 0x86414383248dcb) (w 0x6cc08383129367 0x199e33389f3035e 0x26724fecc650f79 0x26941fe81a1175a)) (q (w 0x61c382499d834e 0x1cc20c5c9330316 0x1cf2499c7b9030e 0x198252ec7c5030e) (w 0x29aa543c753030e 0x4841894a6b8516 0xb4c06481d30562 0xa2c2098b230d9a)))))) (q (q (q (q (q (w 0xee442940c981fa 0x163442e8ab50b86 0x2c76620881d0016 0x1a9c2f38a1b1499) (w 0x1fdc03c837b15d6 0x194432b89171186 0x21cc291834b0396 0x1e5c10e82570596)) (q (w 0x202c42587e10eea 0x83424486910152 0x26cc2ca41cb864a 0xc9c192822b0396) (w 0x2f6434884ad050e 0x21641a787cd163a 0x274c42e41cb839a 0x12ae40e84ab0b8a))) (q (q (w 0xc84144821b17b5 0x170c42e46a7863e 0x28a424d8853081e 0x155c4c08bfc8eeb) (w 0xd2c12b8797042e 0x128c575869f0cb2 0x1fdc35383270eea 0x3245fe44ab8956)) (q (w 0x12ac34886cf1366 0x7343e688590396 0x7345ec40c9869e 0x51c0a486908397) (w 0x32606481cd0396 0x3240e5c1870e89 0x3261a781cd0f9a 0x199a0e6c4a70cc9)))) (q (q (q (w 0x86429744ab8d9e 0x2c42297c289064a 0x1a9e0d381b3034a 0x1bca367c5c111a5) (w 0x1dd616a82e9113e 0x20343a3848b0e05 0x163446984ab0dbe 0x16bc06d85c1069e)) (q (w 0x2af2245c64d0a5e 0x1b7c3ba88b912b6 0x14bc2d7858d0ec2 0x1934144831f064e) (w 0x122e1a7848b0f7a 0xc84031800b1569 0x31c4ff44ab895a 0x14be2c68970895b))) (q (q (w 0xc7c20a84df1715 0x3222c6c2890a5e 0x170c37f4761993e 0x170c42247758df6) (w 0x16345d747979092 0x122e3b0848b0a5e 0x14be3e784b70e19 0x1f2a2c6c6671181)) (q (w 0x21dc34f470d8b8a 0x199c02f8baa9097 0x26f438380c5082e 0x122c1a78289134a) (w 0x162220bc4d90ec2 0x2672333c0c3018a 0x5242c6866108be 0x105c245812f069e))))) (q (q (q (q (w 0x1d8426c86670ec2 0x153c06444178916 0x10cc4f24417882e 0x61c38687bc8917) (w 0x163462687348b1b 0x23ea2c6c34f082e 0xd3c386cb550dbe 0x22f22c6c58d082e)) (q (w 0x17da255c4ab0b7a 0x11de23b8883076a 0x298c06f821316a5 0x3ec4b9827f08ee) (w 0x1c4c3e187cb0956 0x62c0bd8b55150e 0x37e1a784170b1a 0x105c06f86df16a9))) (q (q (w 0xd3c20b870d069e 0x50c09f8a8681bf 0xd3c2c6818b01be 0x3260648553082e) (w 0x115206fcb2f16b5 0x151c52c41438066 0x1c3c74417842a 0x2c0a48ab488ef)) (q (w 0x16361da84988957 0x127236fc0fd1531 0x2362386c3b50292 0x2562389c8a904ae) (w 0x16344d347618822 0x1d963b28bc68b1b 0x235a3c7c96d12dd 0xe6422747c3954a)))) (q (q (q (w 0x21de10d81a290bb 0x49c09582b101b1 0x1f14491879a81b3 0x115244fc72d061a) (w 0x1fa246cc02d0052 0x61c3e348fb9266 0x61c3de4933904a 0x24cc39f495b8e6a)) (q (w 0x25c60c3874692db 0x21b24cecaa10f79 0x12fa436cb8101c2 0x203a4d9c36906d6) (w 0x146453049ff92b6 0x293617e8b2c9437 0x13f24b7c5b512dd 0x22b2530c18501c2))) (q (q (w 0x5fc39b4a638706 0x62e0c587bf0e2a 0x2a6639883f10e81 0x2b82520c0ff1481) (w 0xa244fa4aa184da 0x2f943fc4aa5937a 0x25fc0a185ae956b 0x2be428c8c2a8287)) (q (w 0xa1410886a8957b 0x2c765c68ae295f3 0x2be61908af9063d 0x2c8e032806b0439) (w 0x281a596c2050139 0x834191476b8ed6 0x4f40d34a07864e 0xf4c6254b318282)))))))))) (q (q (q (w 0x2dbe0708c0696d7 0x1dae144876b1349 0x1c025bac8c315d5 0x85c0d14b87860a) (w 0x2e362ab85a89713 0x122a440c2df1101 0x153c2d4448b885e 0xcec2998b109727)) (q (w 0x1e425cec31f064a 0x1d1c12b8b19030e 0x229c3fc87cf105a 0x16a42aa84a30b82) (w 0x1e465c680831726 0x1ed43a38a610e05 0x99c45f4b9f905a 0x1c0c0c889df06ae))) (q (w 0x20b43da874714c2 0x128c2e088a70ff2 0x1e4404183391726 0x2d5a3c8cb8d0982) (w 0x2a945ce853302ba 0x15544d984c10916 0x45fc2890b52 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14794586003383372562438),(4,1026919682631073927),(6,1026919682631073931),(7,1026919682631073939),(8,1053922586415644778),(18,126455515504777),(33,106115153797167),(36,9187577560622870315190),(39,20771479608897131179524977966769889294),(51,58337054090517623562469515),(65,1425454),(66,193138595101796551330866741254),(89,3813882065134531181969828853543102339344777250),(100,9150620989088540336225),(107,1914091971288039472),(108,534854175943384603354314457224),(111,1117026313418760327),(118,117570471175457090184601610),(154,1053959970750283865),(155,122407096840658888262115334),(157,222849155601896803509655912454),(161,73450730016758358051504278),(175,7674696811760306995336),(184,1967611635298214628990811881299983),(197,12886179873),(208,91819019944070),(209,94018043199622),(210,98416089710726),(211,124804368777350),(213,136902150955161),(214,14794739135668052885538),(215,92918531571846),(216,95117554827398),(217,99515601338502),(224,194621209395299),(229,1116958684795641889),(230,1010189298781447905145468289090),(231,10847144907794660253702),(232,747804643539490373091471999016),(240,1508763056686546982),(241,1035923583082487942),(242,55919534564749182701256838),(243,1035927981531652230),(254,15705047104),(255,14508844018487257410519054),(263,1342130966025822218),(270,1053937981860438154),(276,1026919682966642856),(283,130302598029450),(291,869295345544585383),(292,136355750797487),(300,123616834470152191827386402),(301,10551929453568162258958),(302,106115221545133),(308,1121528811319910573),(316,12953559070),(318,1378164161628233746),(321,103366240977043),(327,1089971177462849682),(335,931043344219167655751412547668),(338,13097638680886774136866),(339,12416622762),(340,103916131229862),(342,75264561576132708304052391),(346,121508719665298),(357,53802880862786068028850190),(390,105557411618831),(405,123617277192009961460531234),(407,14362173526),(409,307039355139001662269479469084),(423,16644579511),(434,6494033124652764741768),(435,14794739153262386675778),(440,1089970077414260850),(443,3579060206902842753046),(444,8412584591307564245127),(446,12027736546106405347334),(447,2069018727022511956627962493747206),(448,69823878784448976383066262),(461,1035945574924869696),(462,1094502817254269082),(468,68915892971992665942253714),(471,73752592536779443454320793),(472,2535581004225035443403865492676622),(475,117653515919375),(477,98967590600734),(487,15906463915),(502,1121502422772408497),(508,132506453704913),(511,1080992019110232231),(512,106115221495961),(513,8966153548904489402536),(514,12470512453668838203410),(515,1121529363692978356),(523,1090000316198895789),(528,819738705199775883),(529,931043344219167655751412285492),(533,4464580488031405129753),(536,1026919682631073959),(539,977380085656101010),(542,106114818744474),(548,26296202859679909463449614),(550,8117436690524915581076),(568,1121521666105204940),(571,8929206034601757237383),(577,136354006220952),(578,819754099772031030),(579,1117012018358452376),(581,1035949424760234184),(582,1069686582993772866731728175118),(584,103365704106123),(597,1089991520709853323),(598,116010826260627),(599,123315045737123898500644930),(604,2515266406971510306941989988876316),(605,1026942225773822109),(608,14832844956),(609,279807093454708262015361998880),(612,9187564044322335940742),(618,8486331036855090684078),(620,15705358563),(621,16242229475),(622,1859759),(623,136355885326525),(626,526949196901974034),(629,131957302050988),(633,12618009843415447429145),(636,1094498966547374234),(637,8634040080387332194393),(638,279803768724178316658479456278),(639,106114483200139),(642,1094495670428688586),(645,1094495120404078731),(648,13282160193960348811304),(649,13282196222757367775272),(650,9187564043225643098295),(654,1117024664621465800),(655,1080992019110232232),(656,98967590600819),(661,15906685155),(662,19647258430254539801411598),(663,864776896872423488),(671,86747142609090019552657437),(673,2515308503280075497729613917339700),(674,132506923147421),(676,3579060201952221806617),(677,130307833036972),(678,131957301805228),(686,810742502202212376),(687,864790096045736000),(692,15906709713),(695,13208395741161340067878),(701,1117026313419038930),(704,1099011914909573335),(710,1053963273782313099),(712,1058466873409683661),(714,16644915320),(717,136355885498580),(718,136355885498548),(719,136902151110809),(720,136355885252788),(722,1020099166546597742856454406176),(724,1917146),(727,8966153548354129412230),(729,1785886),(730,16711983320),(740,1837536825339363418),(741,1053941280395296874),(747,1026919682631098536),(748,14351864145614343323654),(749,9150548929847785488473),(750,14499438098204019736582),(751,14647012050793696149510),(752,14315123789751604543522),(753,282280554021248159845097685010),(754,14942159955973048975366),(755,15089733908562725388294),(756,15089887040847405711394),(757,1117026313418776754),(758,3481969),(759,3514655),(760,3547439),(761,91582698169463164836765710),(762,1117027411990945981),(763,8412701696994047139994),(764,3318037),(766,3449113),(767,3514649),(768,3547417),(769,195614173317910356036405157910),(770,3416349),(771,98967590600782),(772,3383583),(776,9187573042176412975271),(777,13208413754460270772294),(778,14499591230488700059682),(779,14647165183078376472610),(780,107295856132375647535620130),(781,3187015),(782,36574286156395326617550880),(783,106115221569709),(786,3350823),(787,3186987),(790,1080963972637270070),(791,10551974489564368805902),(793,3481903),(795,34155991687194967395319822),(796,3186995),(799,869294795721678902),(800,2892087),(801,2548015),(804,3547447),(805,3350841),(806,1982682),(807,80273610948675),(812,3547457),(813,1035927975088218151),(814,824256049930616982),(815,14942313105852063088706),(816,80273610948638),(817,1035908187906162790),(818,15052993570294320398402),(819,133605830647955),(821,1121530463808970936),(822,36574286124867380446691360),(823,65288783476248604570755208),(824,1026937276696076429),(825,29319845722928921377816598),(827,1121502422705299616),(828,3514703),(831,1080944184179867760),(832,1026942225639629000),(833,810742502202245148),(834,129205234016395),(835,542278793642921171429886263318),(837,3514711),(839,8412584596254762442891),(840,1116972981198831736),(842,963870386016215063),(845,1508759207657734176),(846,299616552525258930575983132742),(848,824256598411174023),(851,1117026308049682566),(852,1026919683100868776),(853,3481959),(858,297137347494716228791800496162),(859,1053937981860438171),(861,1094503916765634699),(862,128657021845651),(863,3481935),(864,12987016787981637378080),(868,1035943925054292115),(870,1094493471136735379),(871,80273610948699),(874,1053940181017772170),(875,1121529913046376658),(876,34456821063449881121734662),(877,98967590600800),(878,133605831188693),(879,8486488680434569994374),(882,6936682921528952782988),(883,133605361270931),(896,869295894964707481),(899,133605831123122),(900,29319845686869884500394006),(902,120960977576075),(905,34154552733070276633559054),(908,106115221364764),(912,12147990675),(915,1508723469435748366),(916,69518842685763405895426071),(932,16616688715106468934918845048620662790),(933,134156727763125),(935,819735405792378934),(937,864771402066083904),(938,23879015370781403396653070),(940,80273610948686),(942,963869287847886934),(944,120960977658003),(945,80273610948704),(946,963870386016411671),(947,12953428125),(949,9187573047676253184183),(951,136354006221005),(953,299615645461891771489036132384),(954,133056611680280),(955,1117020815256895700),(957,98967590600828),(959,85770228736025),(961,16926990841650492131713038),(964,34156139369260888915304480),(965,1094495670428213395),(966,129205569691802),(967,616567288431679170618871972040),(968,1117014218253975643),(969,58337349238422802915295372),(971,133056612319334),(993,601708682971479263127449272524),(1048,1035926881885814886),(1061,1589867979603378208),(1070,972895731106586825),(1073,12322934001327489499206),(1074,125359158403281),(1075,3383655),(1076,2941249),(1077,2629919),(1078,19647258425742143007178777),(1079,26599578080260235488075790),(1080,1117019159009239136),(1081,19647258394225192691089440),(1082,12617703571),(1083,129204093075590),(1084,2941215),(1085,1292568830941724704),(1086,1121523864993988761),(1087,3449209),(1088,1042418959786412277015595376678),(1089,1026940026482163865),(1090,3383599),(1091,299615645461932312132019552281),(1092,36574286124865180886564896),(1093,12986944725439260139551),(1094,13872496542763753201752),(1095,2892063),(1096,279803768576604364068803043350),(1097,833262149740863630),(1098,1121523315305357481),(1099,36573843430029008950460454),(1100,121510196510876),(1101,1026940026280878283),(1102,3023183),(1103,569510453225519528251844984854),(1104,3547423),(1105,11142297321521979711530),(1106,1116998823144915064),(1107,16107913328),(1108,11806425149669892284448),(1109,1292558934397468686),(1110,8412683683694915035271),(1111,133602676392070),(1112,11437526296992653131814),(1113,1974499),(1114,118211527385238),(1115,1117024663345430617),(1116,1099011909875818634),(1117,19647258394216945615552526),(1118,103914385932352),(1119,74962366929142210520080558),(1120,963850593868234838),(1121,3514721),(1122,2892097),(1123,1445708812874547232),(1124,75263048690878600000471176),(1125,255041945181199821217651351566),(1126,3449143),(1127,1094498966950027442),(1128,86322065752154),(1129,80273610948732),(1130,2028448957264014187371642338213922),(1131,1094495120471548102),(1132,118761685377159),(1133,3383607),(1134,36574286084320138514333728),(1135,11843201539279130247199),(1136,19647073926779507122053142),(1137,2810167),(1138,1292563883072208918),(1139,3449175),(1140,2810143),(1141,26599578080260235488083990),(1142,3383639),(1143,3088727),(1144,2547999),(1145,1035929630799093894),(1146,1292563332980850710),(1147,963870386218524806),(1148,26599578134329822517215302),(1149,12885540897),(1150,9150548936445525671993),(1151,136905506832565),(1152,8006855301971831169081),(1153,869293696008290350),(1154,14315123807345938333762),(1155,133606032556210),(1156,16309330098),(1157,12617924747),(1158,2892079),(1159,37783248837967956473675808),(1160,986407080079843475),(1161,100616656593031),(1162,19647258394225192422604814),(1163,3383631),(1164,34155733468823776722681870),(1165,29319698112943135964528654),(1166,134156727500975),(1167,2744607),(1168,26599578134303431016529945),(1169,255032272593907155633241767950),(1170,134706416558269),(1171,13208413754460270542886),(1172,19647110820264355939139598),(1173,15369650290),(1174,14508844000472858901004302),(1175,54408192786748712834834463),(1176,16711983288),(1177,1053947873034772511),(1178,792727553399939208),(1179,8486484158686758821927),(1180,65289669010057027776749704),(1181,12416622746),(1182,16624574905800796888285198),(1183,2028448957264014187361744988487686),(1184,2028404384168011861222355525255174),(1185,13872496542212319518776),(1186,13872496542762679066649),(1187,9150639008432972570679),(1188,19647258394225192691040270),(1189,1441255788969918496),(1190,1116976274834137143),(1191,13872496542762075086873),(1192,13208332681418425950255),(1193,864757652734271518),(1194,120410953302163),(1195,19647258430258388293386262),(1196,120960977617043),(1197,981890278393331745),(1198,1693488158186602552),(1199,7416487435123968778406),(1200,963823652342865945),(1201,1094495120404332698),(1202,3449191),(1203,118211594215559),(1204,1026942225639637192),(1205,1116998273120706712),(1206,128655746220065),(1207,9187577558973267247304),(1208,68176231014433),(1209,8486326530506415587462),(1210,118761684787223),(1211,9150620988537844391975),(1212,1121529363693240532),(1213,1049464071731683532),(1214,1035937327380496551),(1215,133602945056918),(1216,133602945089690),(1217,106114483306650),(1218,106115221528736),(1219,1103487474507022492),(1220,116561924137097),(1221,1094495120471548054),(1222,2271889873848535090615370251567138),(1223,1094498968963555482),(1224,12986944727638752886809),(1225,136905573990569),(1226,118211594494102),(1227,19647110851799450076315670),(1228,12953428128),(1229,995408229403050120),(1230,8043645190835213647905),(1231,2535581007851665260734022372622370),(1232,120410617782426),(1233,10551929440923711389721),(1234,133605831098551),(1235,1053963273782313164),(1236,16926990841650492131688462),(1237,11806479192865420607517),(1238,29319698144468883111936022),(1239,106115020071065),(1240,128656552321195),(1241,14832845001),(1242,1292586425275514912),(1243,29319698112917294823981070),(1244,544759208448090440205664985228),(1245,68916704768357243251392650),(1246,134156727894199),(1247,116009685147786),(1248,1117026313418997970),(1249,279803768576604378913216659487),(1250,15704973491),(1251,29319698112943136233275424),(1252,1544765462205054998),(1253,1292563883072307222),(1254,29319698112917294823981078),(1255,13577312604388730871887),(1256,26599578080272879938953242),(1257,1094503914349478027),(1258,75264561576132708304060583),(1259,120410617757835),(1260,3579060207452397232153),(1261,120960977158219),(1262,132504104575136),(1263,106115221397657),(1264,6789122479188201341063),(1265,72544257076032714057302186),(1266,1035946675981140168),(1267,1589788262728417302),(1268,4612122915974116999197),(1269,73148646149317537614151818),(1270,118761685926023),(1271,309521583996816496009782427728),(1272,10551929453568162258970),(1273,828762946549137542),(1274,74962440756647601322213550),(1275,8486331036855090659496),(1276,128655075008566),(1277,819708462857895969),(1278,8043645193034236928064),(1279,119859653066785),(1280,118209849516179),(1281,968389380350853254),(1282,4612122915974116933661),(1283,97866870136875),(1284,8966144560948835467414),(1285,11437373169657520209951),(1286,129204563075226),(1287,9187568547373482696854),(1288,120960976576587),(1289,118211594018951),(1290,8966153565944704819334),(1291,132504104698016),(1292,2908499),(1293,1121528812863414441),(1294,106115154387104),(1295,846853145309220565352855535686),(1296,100059182391311),(1297,4464548965583463874585),(1298,7674768884197953224840),(1299,29319845722916825407619104),(1300,129207382007947),(1301,133053860470958),(1302,1445681871819456526),(1303,12322934001327489499150),(1304,564566249851307184059699069068),(1305,1040450275608019079),(1306,1089971176791556242),(1307,126449676247070),(1308,133603012305062),(1309,136355885252797),(1310,132504104665248),(1311,454634856505781752285016908601761049657410),(1312,972895730502393991),(1313,1121502422705299632),(1314,1089977225380692082),(1315,75263159357832243644145800),(1316,1121521666105114777),(1317,1121502421899804825),(1318,1121514516997619865),(1319,547234786332095281645961289864),(1320,1982695),(1321,1121523865061171353),(1322,12148097178),(1323,1089974476131958954),(1324,1090000867967975594),(1325,100059182276633),(1326,1035933474257379361),(1327,134706416484541),(1328,279803768724178321057532600345),(1329,8412683683695116361863),(1330,9187451419146339950742),(1331,972895730300936330),(1332,133605831155925),(1333,1094498968963309715),(1334,10551785325185745502233),(1335,118211594469399),(1336,1053962723422060682),(1337,133603280740506),(1338,129205234163866),(1339,133603280724138),(1340,869291496448458905),(1341,106115020095641),(1342,133603280502931),(1343,7121294492848293650486),(1344,119311374590104),(1345,73450582456298422295117878),(1346,136905506963637),(1347,7084207325725359611937),(1348,869296444452053046),(1349,222109200965650),(1350,100617327452256),(1351,8412701705241055789210),(1352,864795044317855900),(1353,864795044317896860),(1354,98416425255046),(1355,1035946125889290374),(1356,131947905556510),(1357,1094498968963571890),(1358,1094498968963571893),(1359,16616688737389691836617105506075492358),(1360,136902151053472),(1361,8929093426470473384082),(1363,15369437304),(1364,11031603344631304355874),(1365,132504104665261),(1366,128107534688406),(1367,8670987648569556943002),(1368,131957301805245),(1369,968374537145409671),(1370,85767141990461),(1371,1089992620221554834),(1372,1035927976296177703),(1373,120409476645021),(1374,75264524637600868633862318),(1375,7674741847755574050951),(1376,14631305280),(1377,85221480308832),(1378,1785952),(1379,9187505475537685807239),(1380,1785934),(1381,68176230752281),(1382,12322888959833724805134),(1383,819711762869313590),(1384,12214558774),(1385,12617969311018801094687),(1386,14631223350),(1387,15436824678),(1388,12987070831177165439005),(1389,53199082463666751589662856),(1390,106115221594272),(1391,6789163015433339715732),(1392,1121502421899878560),(1393,7969961829223346929810),(1394,9187577558973266985127),(1395,7121271974300937879709),(1396,106115221553309),(1397,12987016787981905813536),(1398,2810159),(1399,120960977617053),(1400,9150679559526484951190),(1401,1049453073729175692),(1402,14362239062),(1403,1121502422369697965),(1404,8966144543903720997018),(1405,136353804386393),(1406,869298094524932256),(1407,100617327558790),(1408,188030850195478),(1409,8965986918467190055090),(1410,106115490054319),(1411,7121271967153038532638),(1412,1121502422503882782),(1413,9187532497135450030186),(1414,1925166),(1415,85770228736031),(1416,1117026313418735794),(1417,108202698242195238399959087),(1418,126452159406151),(1419,16107069552),(1420,1117019159747502185),(1421,1099011915244781735),(1422,7969961829223347151000),(1423,1094495120404390089),(1424,9150639029324163661929),(1425,1053937981793214605),(1426,819740354534367366),(1427,1974318),(1428,136349643407449),(1429,100949475365906288218857486),(1430,6826088033726422433932),(1431,1117026313418776759),(1432,124805107114118),(1433,16643981427),(1434,8412701705241055862938),(1435,8117288054694580748349),(1436,117656066662489),(1437,124806650757288),(1438,1026921332368310440),(1439,702614320642777113),(1440,8412526040113757872262),(1441,134706416476340),(1442,1094495120471548039),(1443,123615100178952994481725446),(1444,120960977551517),(1445,106115221422110),(1446,12322780866295170981919),(1447,129207314825355),(1448,106115154428028),(1449,8412539549813128274074),(1450,105563317608481),(1451,133603280740522),(1452,896317493198766215),(1453,133603012305031),(1454,8412544060559849742471),(1455,1094498966681591986),(1456,8412710711340798935190),(1457,11409006643),(1458,101167351849095),(1459,136903225057464),(1460,9187451442787450806451),(1461,995408228329308296),(1462,8523422683936205406358),(1463,86441110935733452277014553),(1464,1916958),(1465,11437373169657520111647),(1466,15827815375333176762400),(1467,1917024),(1468,786523),(1469,1094503914685259949),(1470,6442835983),(1471,11806425149670160719904),(1472,11806208974138932191257),(1473,1121502422369714342),(1474,23878056036510077672480790),(1475,869291496448434329),(1476,96218744242310),(1477,134156727763127),(1478,1786031),(1479,124806113878154),(1480,963832449174519889),(1482,29319845686895725909688352),(1483,117660629778465),(1484,122408351372412926619615298),(1485,91284894117780385517895718),(1487,55011733161172517528395823),(1488,128657222770774),(1489,963856642323038294),(1490,963817602411651087),(1491,963856642322964566),(1492,6936696433977169445003),(1495,133605428519059),(1496,8966135553199758000274),(1497,64684652625860011387723862),(1498,1121529912375124149),(1499,64684246671374755394920582),(1500,299615645461932311582263738393),(1503,10588894999310626013198),(1505,14757953769650516557876),(1506,7674714826158548041864),(1508,1292559484488859662),(1509,1085485170021507158),(1511,864790096448290970),(1512,14206428078128464511811598),(1513,134156727541843),(1514,68172875292687),(1516,16644784248),(1518,1917043),(1519,1378170208942186514),(1521,26296202859679909463449626),(1523,108202661326189092844003375),(1524,119858982264886),(1525,9187573052623585460403),(1526,12987052816778924843040),(1529,1067458677488115868),(1530,942110),(1532,12214689846),(1533,134705006960819),(1534,1982698),(1536,9187577548526832779416),(1539,10551893420373096783894),(1540,86441406191725022686732313),(1541,16241590296),(1542,68916815309192502525001883),(1544,1085492866602918065),(1545,35365286378642323902906374),(1546,16242262094),(1547,1080949679992610877),(1548,279803768724178326555694850080),(1549,8412697181297912905884),(1550,123314123386407213708361757),(1551,10588994084000590200861),(1552,100615380738087),(1553,6491118844266153468700924303376398),(1554,1121528813870317752),(1555,240186664156269352916145717279),(1556,37783396393906147640672288),(1558,119857237680263),(1559,6494015110253986824332),(1560,96722920708922994317451296),(1561,15704498254),(1562,120406926213198),(1563,128652659474566),(1564,222849155933965218984551923718),(1565,986373540344283260),(1566,8707655931444491026493),(1567,55617266144289887205113992),(1569,65288783476248604570755222),(1570,86322065752160),(1571,12282388576),(1572,7674566196924746129544),(1575,1121529912375050421),(1576,1121529912375025817),(1577,16108044400),(1578,133603280724122),(1579,7896057738446536679510),(1580,1116992768381034553),(1581,1121498023584800798),(1582,1396214294466838550),(1583,1121529913448792245),(1584,11437828095892047314966),(1587,133056612188246),(1588,1053900590075338767),(1589,16242262112),(1590,10469998625),(1591,1053941280395296893),(1593,132504104665241),(1594,68175022907407),(1597,864774697848676383),(1598,83569393803297),(1599,981883686357368922),(1602,85772108308513),(1604,8855473044873370263623),(1605,1094475325906215047),(1611,85768417288270),(1612,963853891463290969),(1613,128653062021144),(1615,1982705),(1616,136902151053469),(1618,106115221528733),(1619,6789212565475876470904),(1620,75264524430413293931511944),(1621,73147133381172415805235314),(1623,132504104698013),(1624,986403780672282771)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2570493,get4 s2570493 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2570493 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2a9621784391715 0x1e465c688bf0f21 0x2e3642381c90f5d 0x15e64f2857912dd) (w 0x18d4461897115d5 0x15e429c820d047e 0x30624b7c2570ff2 0x25ba4b8c18d05ba)) (q (w 0x7244b8870308f2 0x1f3c426882d0f6a 0x153c2e088a70ff2 0xf341ec87910946) (w 0x122c25f85570106 0x25be2d489b30aaa 0x17044538b9f0ff1 0x155c0d5854f0106))) (q (q (w 0x1e4426084a312de 0x2434575496f8b52 0x3fc43b8538921b 0x50e0a185790d9a) (w 0x14cc5ab815d1301 0x26cc26081430ed6 0x153c2ab83cd07b2 0x15544b78aa5097e)) (q (w 0x30620a1c5a90f22 0x153c3c3881912b6 0x1ef43f384a30aae 0xb7c0a1880f0b52) (w 0x50c40e87a30f7a 0xc144d78c7e82bb 0x298437987670e32 0x155c2a787871032)))) (q (q (q (w 0x1cd440787e7029a 0x16a426084a302ba 0x24520aec1430f46 0x256c04084c30ba6) (w 0x12fe3de82570e6a 0x12fc2bcc54f1031 0x128c2ab87870392 0x16a42aa880f102a)) (q (w 0x50c3d1881f0fce 0x1e1c5308578897f 0x1cd4379880f0aae 0x1e8c0ae84bf0356) (w 0x1f9c2d484c10946 0x18a45cd415d8286 0x28e430b85f10386 0xb9c172869f0a82))) (q (q (w 0x306457584c305aa 0x1bcc4ce857904ae 0x128c3de88bf149a 0x207c3af88110a46) (w 0x1e1c3f3880f0512 0x50c2d4815d0aae 0x203c2ab87870086 0x50e2d4814302ba)) (q (w 0x301a0aec11102cd 0x221c37d42e791ca 0x72c41544bf908a 0x130e4fd87a48397) (w 0x2d5a2a0c9f90f45 0x2dfa02fca7300be 0x3f40d1457990d6 0x1caa30bc2d31566))))) (q (q (q (q (w 0x2d6234ac6950eca 0x20443746cd8066 0x1cd647484468e33 0x200a3afc1c91709) (w 0x1d9639987a11246 0xf9223bc02908ed 0x11b433243e592ea 0x2043fa446988d2)) (q (w 0x133c1e4856488db 0x1dae1f986930d72 0xfea236c46d0e85 0x247c51743fb8796) (w 0x1e460a28b528f0f 0x5da408c1870e85 0x2c08148159792 0x2ac49f481d800a))) (q (q (w 0x7b454f4427884e 0x904057804b003a 0x17c40bb81750486 0x179a43bc29b1142) (w 0x904057801d0096 0x221460381750486 0x2a5a00ec0810c12 0x1ad2025c0070d92)) (q (w 0x21dc1a546b583ee 0x5ca364c659069a 0x2ae06e810b0156 0x308a43bcc210485) (w 0x27a443c6590be2 0x22fe08780d507f2 0x274652826d06e1 0x2396087811101a6)))) (q (q (q (w 0x1932491c2ff06e1 0x51440d493f8912 0x248a49fc71f127e 0x256e5748923860a) (w 0x204027496f80d6 0x2a8c59185230fea 0x217c2cd82b9017e 0x116421988831012)) (q (w 0x291c3378043089a 0x215c1b880d3067e 0x9cc13680970f2a 0x248c4b7824d04ca) (w 0x1d0c41e806b00da 0x9b4617404f8e3e 0x59c1a0833f06e2 0x13e38f804f11ca))) (q (q (w 0xae60b488650259 0x9b41b880d30f25 0x3292219c95b011e 0x10cc035834102ba) (w 0x1bfc38f893f009e 0x5ec3a181850302 0xc7a027c8110f96 0x59c17a80d1051e)) (q (w 0x6ec0358341194a 0xbd61368b8682bb 0x10ce0ae80d306e2 0x4940b3803b1955) (w 0x10ce0ae89230866 0x58c226cafd06e1 0xdc22cdc92301a6 0x49401d809715ce)))))) (q (q (q (q (q (w 0x57449184330b36 0x5ec3a181810e3e 0x57602788110f96 0x55c1a880970249) (w 0x12ec326415782b6 0xf41b8833f02de 0x248c41e81250076 0x564069844c86e3)) (q (w 0x1d9c491815706e2 0x1f2c0bd81810e3e 0x1d0c0ae804f1022 0x1bfc0c28742809f) (w 0x2640b7404f809e 0x5761ea8a5882af 0x1b40b4811f014d 0x13e0278828823f))) (q (q (w 0x4bc249849d1035 0x214452c820d03fe 0x14ec1d6804f0a4a 0x14a424985c886e3) (w 0x228400e824102ea 0x159436186b90be2 0x13c3b887df06e2 0xfc448d437187c6)) (q (w 0x19941c8829e8867 0x11361988b7e853f 0x124e30688cd16e5 0x2692292c6a112e5) (w 0x2f4192452989ba 0x304538453b850e 0x58424e4565828e 0x17262c58bd28b37)))) (q (q (q (w 0x111a350c2ef059d 0xa9c52b479395da 0x1c9e39383e29013 0x1afc2238a1107cd) (w 0x3bc306860f11ce 0xbc5db481184b6 0x21f4105812d0256 0x286c138830b0076)) (q (w 0x128c267481b8a32 0x3840c188e0907b 0x217e0c1886c90a3 0x110a436cc590f71) (w 0x268a071c46501c6 0x5fc38748e58306 0x246e193833d0692 0x24fe4608ba30505))) (q (q (w 0xc1437881890ff9 0x25843fe495b8e22 0xcd41aa82ff0de2 0xce44ad496182f6) (w 0x1d74136835706b2 0x2e5c0bd899912c2 0x258625484cc92b7 0x25be4038bcb014d)) (q (w 0x315a4b8cba71019 0x2445184973867a 0x178431c8bde8123 0xd2414a82270666) (w 0x41430480a90ca2 0xa40bb89a91252 0x4b409382d501b6 0x1e844ad875b0ffe))))) (q (q (q (q (w 0xbd43dd81e9029a 0x1fea31cc0730e66 0x18245a48175091e 0x95c60c85a50946) (w 0x202c1f483f9100e 0x80405387e50f0a 0x21c02e82d50616 0x4140d7812b00ca)) (q (w 0xbd43dd895b1002 0x34406a80730e66 0x63c3fe803b0c72 0x29c1d586708ff7) (w 0x39c2478c388ce3 0x9043048c0702ea 0x95c2d288851832 0x19c41f483f9100e))) (q (q (w 0xc2c10082071016 0x1e143f2812b05aa 0x4c0448029005a 0x1d6c31c80d50ff6) (w 0x1e844ad88010fa6 0xec3fe818f029a 0x1cc39982f50f76 0x109400e8664805b)) (q (w 0x23f41a685ab0ca2 0x2f2c08f8a491016 0xfc41f584a3100e 0x134426683e907de) (w 0x1ffc364869f0da6 0x256c40087d30eb6 0x1eec0db87fd031e 0x7622c897105ea)))) (q (q (q (w 0x6d42b5854f0a95 0x49406a847e81cf 0x39a08fc207074a 0x47c10581210122) (w 0x39e01d818f0ede 0x201c073830b1951 0x1f9400e824d04ae 0x224014802b0f0a)) (q (w 0xbd43dd803b1002 0x29a073c07312e2 0x22a08fc06d07ee 0xfde05380510aa6) (w 0x63c04880d507f1 0xec0c7880107ee 0x1ccc01680e712e2 0x95c487880c87ef))) (q (q (w 0x142440185590f0a 0x10964ad85ab0b5a 0x133419384a302d5 0x1b4432c88c30692) (w 0x202c47e84250da6 0x1b40d78a4901a2 0x63c4ad880100a2 0x25c417a87bb0ffa)) (q (w 0x1ccc01680e708b2 0x1e12028c3f7100e 0x6bc32c808716fe 0x5b4068869f064e) (w 0xfa443280911116 0xfdc4038051014e 0x1ff40c7895b1002 0x25c417a87bb0076))))))) (q (q (q (q (q (q (w 0x1ccc01680e708b2 0x1e1400e87e480a3 0xb4028824d04c6 0x134200ec73300e6) (w 0xb63fe895b1722 0xb434f8ba50d91 0x256c3e9875b0ffe 0x93439982f50f76)) (q (w 0x23f2016c2630f0a 0x1eec4ad88a90b76 0x159c16a850700a3 0x1eec4ad82571152) (w 0xd4088820a8123 0x6bc1d1839903aa 0x39e06a80d106e6 0x6415185710db1))) (q (q (w 0x222415f82c1008a 0xd2440589cd02ee 0x49c16a830b01b6 0x24404180e7025a) (w 0x1e844ad88010fa6 0x1a7c32488a10cb2 0xfa444586990bda 0xd22048c2f50f76)) (q (w 0xdcc47e80d5166e 0x24443283a11492 0x1b4445869f0cb2 0x29404e83e900ca) (w 0x63c4ad8801005a 0xbd43dd803b0ffa 0xb600e873312e2 0x29240b588fd1295)))) (q (q (q (w 0x1eec4ad880110ca 0x36c6038b268123 0x19644508091024e 0x222c06a87e50d3e) (w 0x47c05283e907f2 0x200401688071796 0x6dc3fe818f12b6 0x25c417a87bb0076)) (q (w 0x1d22016c01d0e66 0xb0400c8045052a 0x22843248177057e 0x128c26787090d3e) (w 0xd24193822702d6 0x179c0e64091869a 0x6402280b50276 0x5cc15f82c1099e))) (q (q (w 0x182446d88c302ee 0xfa404886510cae 0x202c052846b08ce 0xb54185820101b6) (w 0x1d6c3ff812d024e 0x5343d0895b0fa6 0xec0f487fd031e 0x1ccc4b882f50f76)) (q (w 0x2d60168459003a 0x6bc1b983990069 0x7ec04e806500da 0xec0c781110402) (w 0x25ea01ac0d101aa 0x39e04e820b00da 0x1f943288609180d 0x98c101878500a2))))) (q (q (q (q (w 0x36c082802f01ce 0xfe440380350256 0xbd40c7895b1002 0x116400e87330076) (w 0x2d406880d5005a 0xdcc01883aa805f 0x194036812b035e 0x29404f82010406)) (q (w 0x2d406a80d1005e 0x200400e802d08b2 0x319a00ec03b031e 0x29d44b9880115f2) (w 0xb64b8801d12e6 0x2302017c2d51831 0x1ac0b380d10922 0x63c4b8801d12e6))) (q (q (w 0x133442580a4806b 0x146251845910ca 0x34c0b38065127d 0x25cc0c789710eba) (w 0x24201ac035003a 0x1a7c32c834d04a6 0x180c3f24091899e 0x2441f480a5049a)) (q (w 0x1ffc16a82ff0f76 0x1e844ad87d30eb6 0x128c06d87850e66 0xd401b806b0eba) (w 0xb44b8816702d6 0x1ff400e8973031e 0x1eec47e80508123 0x291c048866f13be)))) (q (q (q (w 0x59c1ed806b0eba 0x1ff44ad880102d6 0x63c4b8801d12e6 0x1f92048c035006e) (w 0x22fc251880709fa 0x34c3ae806b02da 0x256c40080db0122 0x744b987330ffa)) (q (w 0x63c01689710f0a 0x1f9401787ba8123 0xfe4133812b100e 0x27c04e84a310ca) (w 0x34c3ae806b02da 0x63c4ad880101aa 0xbfc02887ba816b 0x49c03582d50eba))) (q (q (w 0x2d40b58167024a 0x200401a80370122 0x744b987fd12b6 0x63c01689710f0a) (w 0x41405f831e805b 0x744b980291746 0x173c1994035805a 0xd242d6822703ea)) (q (w 0x1a5c32c887f069a 0x1eec266866d0d3e 0xbfc22c82d51016 0x49c0928291148e) (w 0xf6c035808d0eba 0x1ffc0b581670946 0x63c0a6895b0eb6 0xb400e89730ffa)))))) (q (q (q (q (q (w 0xfc44b74035806a 0xfe4403405187d2 0x1b241268257014e 0x1f9402884cf0d3e) (w 0x1ffc01b80890f0a 0x256c40087d30eb6 0x16c190405180e6 0x1d9c3dd80511182)) (q (w 0x1d74035816d0946 0xd406a80d101a6 0x25cc399802d12e2 0x760c787fd003a) (w 0x9d2016c3390641 0x317a01ac1b70376 0xcdc3ae40518602 0xcbc4024091866a))) (q (q (w 0x22a40408a2c816b 0x155405a41af84ae 0x75601581e6839b 0xd520f3c25710a1) (w 0xedc3c240918122 0x246136809084eb 0x2e6c15e81a904f9 0x22a4328888511b6)) (q (w 0x2441ac41a984ae 0x18ac31e81a88123 0x4cc07641a98bca 0x1d6c399876502ea) (w 0x17843d0895b0fa6 0x17bc00e8711065a 0xb6c16b86350de2 0x1c4c121891505ba)))) (q (q (q (w 0x1d6c3ff87bb04ae 0x1e840e484ef12b6 0x29843f2401d8f0a 0x1c44378880d096e) (w 0x1ff40c981950e66 0x1e143d0801d0122 0x12a4575401d84ea 0x3b60e688028123)) (q (w 0x31c147401d803a 0x7360ca8998818f 0xb9a13ac2ff1765 0x1e844ad87330d2a) (w 0x740e68274852b 0x1e840e480ec84eb 0xa543f240ed8f0a 0xb543c2827501da))) (q (q (w 0x5c0d44275803a 0xaf416080470162 0x236c0768713047e 0x19442de85bf110a) (w 0x9d43dd82571152 0x1e1400e82d5101a 0x1e844ad87d30eb6 0x5c2ab80b4802f)) (q (w 0x760fa898c802f 0x2d618f86b70639 0x201c406854f1741 0xecc5a44017802e) (w 0x22cc46780b481db 0x6a614281bb0a9e 0x7d622d845d0cc9 0x9d6208840f051d))))) (q (q (q (q (w 0xd5c1aa82010451 0x89c1508940852b 0x2ac08581f3002a 0xd240bb810d069a) (w 0x14a41fe892083e7 0xaf60c388268543 0x7744df84d91349 0xcbe10b82191472)) (q (w 0x8fa1cccc7b0f7d 0xfb41ac423f84ae 0x2821d5c2f70cee 0xede1b989890742) (w 0x29c21fbc3cb1449 0x109600581470d7a 0x1a7a233c4a314c1 0x20412b8aeb0d92))) (q (q (w 0x1b2433d837088d7 0x20ec3ef87710102 0x60c3c14371809e 0xe9c4b4449185ba) (w 0x7fa254c1250252 0xb2c18e812f041a 0x180e09e81668b4b 0x4bc193857902e9)) (q (w 0xb2e12b82cb0b4a 0xb0204dc09b02ad 0x15e6070815785ba 0x96a2d2c195014d) (w 0x296231cc0ef0e6a 0x1c611b80710766 0x8de24e88990941 0x2da2337c24d014d)))) (q (q (q (w 0x101c28f836b074a 0x1cfa28fc27f0512 0x1c62338c7430b86 0x1be234bc37b030a) (w 0x1a6639e8823030a 0x1bd439b81830731 0x2c5438c439996aa 0x1d1c64c880d0e06)) (q (w 0x2fec60046b7905a 0x106421685b88d7b 0x1c404e44199686 0x6d4101819717fa) (w 0x2d940218a510a3e 0xc6c57784070046 0xa1c13f84190936 0x3dc07f86bd0512))) (q (q (w 0xa2464f82c715fe 0x15246354071988e 0x319c3ba8c1506f6 0x27ac338812f0f2e) (w 0x3dc14382890ab2 0x1c4041855701fe 0x1c6144864d15fe 0xc820aec3cb02b9)) (q (w 0x29240814203864e 0xa2464f43cb88e2 0x15260a08b528833 0x156412582630a3d) (w 0x1c410b82c70592 0x20c03880870832 0xb2622589d6810f 0x15a42aa8af30a3d)))))))) (q (q (q (q (q (q (q (w 0x164030805314b2 0x101c4e2821b0642 0xb1c038827f0512 0x305c1a540538832) (w 0x19442b1851f8f92 0x15a630786090bda 0x19c642d82570f9d 0x152426082c90955)) (q (w 0xf6452c855b0a2e 0x16e42db83cb079a 0xb264988005124a 0x126c1e58b430b71) (w 0x193449880050e1a 0x14c18b83150592 0x1c420c80870476 0xa24143827f058e))) (q (q (w 0x301c48f8b4c80a7 0x21e040873c80e3 0x101a143c3a307f5 0xab2163c2fb0a32) (w 0x65c04e42c996da 0xb1c16482d08797 0x9fc14486a905f6 0xa24515427f80a6)) (q (w 0xb264478ad8858f 0x28e21fdc2810d41 0x175a203c2fb03b2 0x111220cc1fb1276) (w 0x130623084ab81ca 0x28741ac822f1681 0x20c02187e88a33 0x2e0c1d283fe8a93)))) (q (q (q (w 0x1461408bb500a2 0x74c0ed82471681 0x152412e827f059a 0x91e1a782f71262) (w 0x2e0c140c05305a1 0x140450743ff85ee 0x1fe2156c2f7055a 0x15262a785019866)) (q (w 0xc6019803112fd 0x21d2019c02b1915 0x2b22350c53b0456 0x119446e46bd986a) (w 0x142c09b87e68da7 0x1f44398881d02e6 0x241a09bc0db0eae 0x8ac20c86f19676))) (q (q (w 0xabc0fd82891302 0x2d5c43a81a28e1b 0x1a845c789a48e23 0x1c66005853b0182) (w 0xb3c169870d14e5 0x140c2d7470d8512 0xb4c386866709ba 0x16be14480070e32)) (q (w 0x1bbc3f2812314cd 0x5cc04e80dd01d2 0x18a42ef873102fe 0x221411f8b9b008e) (w 0x8bc328870f0c12 0xd1c10f833d0466 0x95c1938b3b0a5a 0x1fcc3dc8b57054e))))) (q (q (q (q (w 0x148c29987d10eae 0x25f429280050026 0x20c47984d9004a 0x152412384dd0a06) (w 0xb3c0fd82d50386 0x1c34097828905a6 0x2ec424b89e2808f 0x8d406f85b108aa)) (q (w 0x269438685af0632 0x13b400481df0062 0xb3c0fd85830566 0x156a06ec28905a6) (w 0x77c00480dd16f6 0xacc27682d303f6 0x37614482cf0b06 0x3740d081491591))) (q (q (w 0xb4c38685af0a92 0x1af2023c289008e 0xb4c386804703b6 0xb545ad40478512) (w 0x19443f3891b186a 0x5fc0b986090b82 0x1ee438787f90e62 0xa2419e8bcf025e)) (q (w 0x37606d82470376 0xaa448e8b1b03c5 0x1d6206fc1b7056e 0x5041a140e98b5e) (w 0x11c06e824701d2 0x156a074c28901be 0x26040d189d3042e 0x3a62a485af01d2)))) (q (q (q (w 0x83409b862303a1 0x5cc03d812f1302 0x60c30488851176 0xbe41a386ef0ca2) (w 0x7a40ec8a3905aa 0x181c398875904ae 0x156404187f30f72 0xaec06f80e909de)) (q (w 0x36c2d78289048e 0x152402380dd064e 0x23742e480e281d3 0x1fdc328846511da) (w 0x95c17d8183068e 0x181c39886ef0fca 0xb5412387f30f72 0x1fda071cb5b0106))) (q (q (w 0x162c17d81830da6 0x181c39886ef0fca 0xabc071891d0f72 0x2d6c07b80ff05aa) (w 0x91c19380dd01d2 0x37602385490512 0x175c071c2fb0491 0x84448e87ed0566)) (q (w 0x1c445ad8b570512 0x3a602380dd00be 0x25ac1898b8f16bd 0x60c43d88e48247) (w 0x1cc437787e504ae 0x3a404187f30f72 0x2d6c07b80ff05aa 0x29cc02f812f0e22)))))) (q (q (q (q (q (w 0x91c2a4804701ba 0x3a604082ca81bb 0x141c0fa83c90ac1 0xb5416b85bb04b2) (w 0x204364413788b2 0x7a614082cc83a3 0x290211ac37b1021 0x7a2124c37308e2)) (q (w 0x15ba12cc1d705f6 0x4aa140c88d0a12 0xbbc09142a7886e 0x17c0db82ed05e2) (w 0xb3a154cbfd16ae 0x2d415482bb865e 0x2d60dd8bfd16ae 0x2d41578b5b01bd))) (q (q (w 0x103c08140b597fa 0x40e5fe85a901bf 0xaa640284fb0885 0x76451c82f90205) (w 0xc64386822b0b96 0xbb6005800517fa 0x40c17d80411191 0x137c0b284bb02c2)) (q (w 0x160c2d4849d130e 0x1c3441a82ed09b2 0x8ac05a85cb17fa 0x1b54031800b000a) (w 0x127c2d440418632 0x269426c840709be 0x18c5fe80411716 0x8ac2e583190daa)))) (q (q (q (w 0x10c4124041816a 0x106041804105db 0x19443048c6902e9 0x1f1a1a3c17f0692) (w 0x2d6c16a83471606 0x51c38d80110e7e 0x20c19381450292 0x2ff40208981025e)) (q (w 0x5242d440418b52 0xb3c29d8011068f 0xf2618c8bfd16b6 0x101e5fe84dd0ccd) (w 0x224c125822f0b95 0x101c008803303b6 0x2ff418c83c9068e 0xaa21e4c041016a))) (q (q (w 0x162c4768b8b07fa 0x13ec1a488dd0ca2 0x1f1c42986fb0306 0xbec17c873f0c2e) (w 0x172c16a841905e6 0x36c1088217065e 0x1041e4870d1302 0x2d441a8bfd064e)) (q (w 0x1cfc0c182a08083 0x214c37d880509f6 0xbec17c87c70c2e 0xaec2e582f303a6) (w 0x2d5c02f80b50422 0x2ff40208a73025e 0x5144d5871a8543 0x182442a85a90ca2))))) (q (q (q (q (w 0x4bc3e388e50306 0x201417686fb05aa 0x1c4439f80ff01ee 0xaa65fe805f14e6) (w 0x2040bd88ab02e9 0xaee1068247052a 0x17ca176cc690489 0xb5449982ed18d2)) (q (w 0x5142d442ed8f8e 0x20d415d82ec85e7 0x70c1068a73025e 0x20c5ab82a912fe) (w 0x2ff405a80410542 0x1c4416740b58e7e 0x10402f80b516b6 0x17c388404197fa))) (q (q (w 0x14ec350821c816b 0x269426c81a703ba 0x2f42150cbfd137e 0x1fe43a3817f0102) (w 0xcd419d87cf0e46 0x83406d81c31676 0x20c5fe80b50456 0xaa60ec82a1042e)) (q (w 0x160c27c84ed0bad 0x1042df81d90552 0x2d411583191472 0xaa65fe8b5b059e) (w 0x58425d847d149d 0xd0c4fa8103093a 0x94115800b0b52 0x2d440dc84f9134a)))) (q (q (q (w 0x13642c187070806 0xa8410b80630552 0x2d6c05a83191472 0x1042df8bfd059e) (w 0x941a38980804b 0x2d6c51c82cf0542 0x30ec2d4402597fa 0xd2458187ce8207)) (q (w 0x5f44d186090ca2 0x2dc4391880d0e06 0xb5402085bf17fa 0x3dc1798327004a) (w 0x14ec097810301fe 0x16fc5fe8b571302 0x38c3bd41038082 0xf2a071c005043a))) (q (q (w 0xd3412680e3045a 0x2ff401982d50f9e 0xd3a150c7030efe 0xbc409142a985ee) (w 0x194415482a1036e 0x5143bf89a30c12 0x16a45b8880d0e06 0x40c01280410b7e)) (q (w 0x3dc07f8bfd000a 0x38a011c12f0046 0x8c539893b0456 0x9402085bf17fa) (w 0x1bc42eb40238206 0x37e20a80de81c7 0x137c36a8063093d 0x16a406f8b8b0a52))))))) (q (q (q (q (q (q (w 0x8ac07182fb05f2 0x8c05a82af0632 0x8e0128bfd0206 0x2a6c17e86b7008d) (w 0x5fc04184d915e2 0x2dc43e781db03be 0x51c15487230342 0x16fc2d481450292)) (q (w 0x1c344bf80250082 0xd42011cbfd0046 0x31ba012c26d060a 0x10611d890304c2) (w 0x16fc38d81811049 0x514023cb7118da 0x11a06fc5a9063e 0x20b2023c0df0672))) (q (q (w 0x1f3c5b880df830e 0x16fc4b640e3808e 0x1f3a023c04701c6 0x2c45c40e381be) (w 0x6862a981a88207 0x1b7a012c1950049 0xda453141a9800e 0xa86005856483b7)) (q (w 0x122a154c5151579 0x138400e42bb86d6 0xbb60c7881a803b 0x1e3a179c1b9076d) (w 0x61c23542fb8b6a 0x4de2638136865f 0x76a064c5a30191 0x3f402541db86da)))) (q (q (q (w 0x115c1c284d88097 0x5c06d840f1536 0x8c5fe89f102e6 0x11e45a24347808e) (w 0xdb656c882486d7 0x156404143b788b2 0x309462982570793 0x101e1bd87f08797)) (q (w 0x21142c483fd088e 0x3bc1db83cb09b2 0xb7c429836b002e 0x1a4c1a5834905aa) (w 0x183430488e70ca2 0xcc442f86fb068e 0x1f1c42a871b0f5a 0x4bc023802317fa))) (q (q (w 0x5240a38c37028a 0x2c5422343318b52 0x13642c483fd076f 0xd1c30688e717fa) (w 0x4bc0a48147186e 0xf2e3da80ef0b52 0x106601183310b7e 0x156404185510ce1)) (q (w 0x106619885bf0832 0x15a42938bd503fd 0xe5450f44378b7e 0xe562898363071a) (w 0x2e456981f51059 0xf1c0e782c304fa 0xe542b38569086e 0x15b42778c2518a6))))) (q (q (q (q (w 0x4c097848917fa 0x1f8c0a48147186e 0x17b430688e7119a 0xb5407785a30c1e) (w 0x6b433e863b0bd2 0xca430a86b10c42 0x514391834b065a 0xb6c3bc88410b52)) (q (w 0x1f3c3048651069a 0x8c1e543958b7e 0x27341c58c1c878f 0x1164475882d099a) (w 0xb6c2f483c7072a 0xd2c1a6832d0652 0xdac00b80ef0832 0x1c8c3f187cf008e))) (q (q (w 0x19444208779028a 0x1ed41a386090d26 0x30dc01183310b7e 0x16a40978149028e) (w 0x2b4085432d97fa 0x18ec5a2827d08b2 0x7ac20c81ad002e 0xafc1a682270652)) (q (w 0xb745c0857901c2 0x2ff42b6832d0e06 0x51439187cf008e 0x23342fe88410ef2) (w 0xd1c30486510c1a 0x8c19885bf0f6a 0x4bc0a48147186e 0x11644ae432d8b52)))) (q (q (q (w 0xe562078b450b0a 0x13c400e8257039d 0x2e4569844708c6 0x1b14310827d0846) (w 0x7ac0d686150c76 0x5c0778b7317c6 0xd241138329072a 0xcb443082df069a)) (q (w 0x21fc46688e70ca2 0x21041a3860d0c12 0x1f3c39187b50ef2 0x15b401183310b7e) (w 0x514097804717fa 0x5240a38c370026 0x10fc59c401d8b52 0xdf20f5c861035b))) (q (q (w 0x13c40e785111122 0x186c20280b90586 0x241431286b30cfa 0x107460e865f06ce) (w 0x20b41c684cd096a 0x162c2d385ab03ee 0x110c47583fd0b0a 0x2ff42b6886103d6)) (q (w 0x21fc0098489008e 0x2c043048693119a 0x30dc1a3860d11ce 0x3bc0978149028e) (w 0x16a40a28723087e 0x32c46a40b99082 0x12d420e81ef071e 0x13cc4c8810d0216)))))) (q (q (q (q (q (w 0x1c0c64c821f0982 0x10fc5808309158e 0x73e42087791086 0x1fe462984590d81) (w 0x136459d8551112a 0x2ff4023858911fe 0x1dec28b8b1483d7 0x11645da81ef8b76)) (q (w 0x7ac1fe8ad3088e 0x2dcc0e781eb8c3e 0x23342fe80ef008e 0x1824349860d11ce) (w 0x5240a38c37068e 0x16a40a28723025e 0x20b400e80b917fa 0x73c16a81ea839f))) (q (q (w 0x745fe80b9105a 0x1a4c30688e701de 0x51c61b83470c12 0x2e62d4812f0292) (w 0x172c28b84071089 0x111c22c8bb50b76 0xd1c30688e715a6 0x73e5fe80ef025e)) (q (w 0x314c22c86c11049 0x2cec2a888950fe2 0xff42c488ff09b2 0x1a4c023861f039e) (w 0x51c61b83470c12 0x16fc2d4812f0292 0x73e00e8bfd0172 0x7ae412813515b1)))) (q (q (q (w 0x7402381cf0612 0xd1c3048693087e 0x4bc0a48147186e 0x51405c85bf0e36) (w 0x117c412401d8b52 0xc1417f8008839f 0x73e0e7885283ef 0x16fc38d801d06da)) (q (w 0xd1c30486930172 0x30dc0a2812f008e 0x762d48149028e 0x26c205ccbf90f59) (w 0x137c2fa849f06de 0x2372113c31f064a 0x162c43083271672 0x89c3e782df063e))) (q (q (w 0x16a40238bfd0b0a 0x89e43080230172 0xca621f8b3915a5 0x282c2d580191825) (w 0x1e62196c04516e6 0x4c03d8c37042e 0x179c363829e8663 0x4c425883310bca)) (q (w 0x1f3c21e83250e46 0x13441e2832d05be 0x1140d6882d099a 0x1a4c36589f104b6) (w 0x1a3447688a10c92 0x89c1fe84150652 0x11c5fe856d10c2 0x2e400e843f0b52))))) (q (q (q (q (w 0x21043bc87e30046 0xfd4639885a835b 0x1c8c2588b470cca 0x21043bc87e3087a) (w 0xeb44314227878a 0x2c5462987f9053f 0x1e642ac85530d0e 0xb5c36c82c3047a)) (q (w 0x134411387cf0696 0x16a45fe856d099a 0x96c02287e301de 0xc7c193804713e2) (w 0xb5401180b9003a 0xe4c0844329905a 0x2644268814f183a 0x22f43918b47105a))) (q (q (w 0x1a4c194870305ba 0x110c34488ed0d7e 0x21043bc87e301de 0xc7c02389f10b7e) (w 0x180401180b9003a 0xf040fa41098c92 0x1dec28d8b4706e6 0x10f419a8a530e46)) (q (w 0x21043bc88430fc6 0x1164192831f0456 0x57a0a7c43f1932 0x1dec104818f01ce) (w 0x24742dd8599179e 0xb0c0e1823d0f32 0xd2c16b824d0db2 0x15b464c814f0f9e)))) (q (q (q (w 0x210c3f180ef087e 0x27c412d804500e6 0xc9418f822b064e 0x424416845905aa) (w 0x16fc0d680470c92 0x16a45fe840d07fa 0x39e01180b9003a 0xc9418f822b03dd)) (q (w 0x2b4c2238459189e 0x3bc16a80e70d1a 0x2ff41fe85bf035a 0x39e01180b9003a) (w 0x4263e7814f1059 0x20b4266822709a1 0x1b6414b810b0e06 0x180432486931416))) (q (q (w 0x424221868d11da 0x1f3c19a877b060e 0x3bc2b680e70692 0x1142df81ad0fc6) (w 0xff402389f104b6 0xc9c2d48bfd081a 0x74192831f0456 0x1b52073c0230172)) (q (w 0x166c49a41098ab2 0xc7c2d4810900c6 0xfc2fb414f864a 0x42403185a9029e) (w 0xda4240403f864a 0x22541ac82f3032a 0x1dec01f8bcf060e 0x16c18f822b1086))))))))) (q (q (q (q (q (q (q (q (w 0x128424e842f00aa 0x16a4192810900c6 0x1f3c5ea82ca807f 0x1544629803f066a) (w 0x11c08482170106 0xc9418f81ad087e 0xfe01180b9003a 0x11740428c1d15d5)) (q (w 0x2b4c0228131168e 0x182447688c313e2 0x194432b8331105a 0xd41a588bb0476) (w 0x1f3c1fe872318a6 0xcd447f833b0cd6 0x3bc5fe82af0b32 0xc9c42087790fc6))) (q (q (w 0x2f5440a4035849a 0x83407780470106 0x8c05c801d064a 0x1dea042c03f049a) (w 0xd6115803504c6 0x85c01a841514e1 0x11c5fe803f010a 0xc9418f81ad0b52)) (q (w 0xd601180b9003a 0x72401fcbd517a1 0x83407780470106 0x7401a884d064a) (w 0x39a042c0230172 0xeda073c6591142 0x30dc00980e70d1a 0xff420a8085042e)))) (q (q (q (w 0x16a401a84d90b12 0xc945fe885501de 0xd601180b9003a 0x31a445d8a071029) (w 0x2e4077801d008e 0x21601a85bf0046 0x18e2073c55118a5 0x21142c483fd080e)) (q (w 0x11c5fe80e709b2 0x21412b80230172 0x31a401a85bf0f8e 0xdb2042c0350b7e) (w 0x73a073c6090d26 0x21140738459112a 0x3bc0bb8bd10392 0xcd4106800d18d2))) (q (q (w 0xc9436a871b066e 0x11c042843d063e 0x20d401180b9003a 0x21611d80350b7e) (w 0x194436c860913e1 0x1c6c16f89ab12ae 0xa44542833b10a6 0x1f6c0778bfd0ada)) (q (w 0xf22084c3270b7e 0x4dc2674131810a 0x17b434983490696 0x1a3434488ed0cb2) (w 0x20941bd8447135a 0xfa458887f118a6 0x2f3c01c815f0aa6 0x2e402381b704c6))))) (q (q (q (q (w 0x1f6c41987690046 0xff43e3831f064e 0x162420a8c370112 0xc9410b85a917fa) (w 0x27c416f8c1e826f 0x2a1438d813310a6 0x4dc2e5833b0212 0x162420a8c370026)) (q (w 0x1f1c09884d9108a 0x3bc2d4804717fa 0xc7c11580350b7e 0x2e400e8325042e) (w 0x42604280830046 0x2c44570819503d5 0x1042df804717fa 0xdec22388ed0d26))) (q (q (w 0x21142c483fd0fe2 0x3bc21f8bfd09b2 0x20d42eb843d0e36 0x8ac19a80350b7e) (w 0x2e400e8325063e 0x42404280830046 0x7604280830ab2 0x16a454d855909b1)) (q (w 0x18c36a403597fa 0x16a45fe8963064a 0x11640734085806a 0x1c6c61b8b45068e) (w 0x4bc0a48145028e 0x16a405c8047010a 0x2ff4011801d002e 0x224462940e790aa)))) (q (q (q (w 0x36c3fc8551105a 0x2d141c2845908ae 0x20c0a48147186e 0x39c2df8035010a) (w 0x5c2078a9b09b2 0x16a40238bfd003a 0x19b200ecb710046 0x1e1c0bb403588be)) (q (w 0x2164a9872a808f 0x249a011c2890045 0x1d143a0873d146e 0x10c416640e78e66) (w 0xbdc2d18aa7194e 0x290c19a8109869e 0x2de2098c34f15ee 0x32c209bc0830086))) (q (q (w 0x29ac16784d90a62 0x27543b1828b095a 0xd3c17b81b703ae 0x53c54689f6829f) (w 0xd3c17b8137101e 0x4de0418043105a 0x4dc0a7ca8d1705 0x20c021882d069e)) (q (w 0x20b40a7834e826f 0x14620a7c0830086 0x5f433b8715067e 0xbdc2d18aa702f6) (w 0x934098415f869e 0x1bd439b815f170a 0xb1c16780db01e6 0x70c0ec81df0ec6)))))) (q (q (q (q (q (w 0x20c0218137029e 0x4de1a782f7048e 0x4220afc3ff069d 0xd3c17b805104ba) (w 0x4dc2ac815f03a6 0x275415b8b0480a3 0x156417b8ae500a2 0x14609b815f069e)) (q (w 0x27542ad8ac313a5 0x78c02181b7105a 0x7a402880050106 0x4c2084c34f05ee) (w 0x7a408481d304ca 0x53a084c34f05ee 0xb3a09bc1090ab2 0x91c5c280db055a))) (q (q (w 0xeac0bd81c305ee 0x17c12681dd0106 0x4dc0ec813107da 0x1cdc028834f0212) (w 0x4dc0ee80830086 0x13542b540518212 0xda45b385510a96 0x17e1a7805105ee)) (q (w 0x290c52f88b30b11 0x112c39b8b85049a 0x16dc21a805f0902 0x8ec15484c9022a) (w 0x70c2a78b5d048e 0x36c1d5817b03d2 0x144134827f059e 0xd3c17b85a3154e)))) (q (q (q (w 0x1462a9805080bf 0x144041804300bd 0xdec0f08acc8087 0x321459f86f480a3) (w 0x1bcc07087a280bf 0x4560ca81288213 0x4a6209828d0b11 0x1c0a098c1f90cb9)) (q (w 0x17043bd41379936 0x57e0e587cc829f 0x2162042c0850e89 0x5f63d787c905be) (w 0xb9a0c7c95f070d 0x2043f941ad81c2 0xb8c5dc41cb8e82 0x7245688936839f))) (q (q (w 0xdec22041d395ae 0x127455b84a083b3 0xb0c471844683bb 0x78664487f283bf) (w 0x78e3d580ef0e79 0x2a5405e81a70b11 0x27b41dc84530936 0x28fa0f5c505081e)) (q (w 0x7be1f083c306ba 0x11045698acf03c5 0x7e62208a370886 0x133426883ef095d) (w 0x89e2ab8b708413 0x180a115cc850e6d 0x22742b3423d81a2 0x49a123c509159a))))) (q (q (q (q (w 0x274212ec12b0562 0x8b45ab426983c2 0x258c0a1427f8466 0xa5e0038a148517) (w 0xc7c19082850529 0x2ff4142801c852b 0x102c23984528553 0xac61c98426855b)) (q (w 0x178c3138001041d 0x103c50940018bc2 0xb1e4578a0c856f 0x29da165c33518a9) (w 0x8c32642cd866a 0xb4c1038b3c8047 0x1d02103c4e905a2 0x93461e42bd857a))) (q (q (w 0x30fa179c34d0692 0xf640b642f785de 0x1c32037c06f0472 0x26945d880c50182) (w 0x170438140c18512 0xf642b543298de6 0x15ec4f6432d87a6 0x19642e783488663)) (q (w 0x231436043478d3e 0x21744f2434f9152 0x1bd4215882a86b3 0xb8c4e5436d8f4a) (w 0x215a1c3c0e114da 0x1004522438f993e 0x6544cc892306aa 0x9541498000872b)))) (q (q (q (w 0x2f4416182c104a2 0x233441d8771125a 0x2122000c1770c1a 0x148c00081c914a2) (w 0x10c3d880e117fa 0x215c1ca87430dfe 0x61441440018f2a 0xe5400087430dfe)) (q (w 0x32ba000c79508da 0x327c00043958672 0xeae0a2843c8003 0xcbc25184b706e1) (w 0x20ec3ef877107e2 0x43e582571052 0x28ba1b8c7f50f2a 0xcbc33d84a313b6))) (q (q (w 0x5143fa808103a2 0x1dc432683710e3e 0x13c414883b0fbe 0x1e5400087cb04ae) (w 0xdec22f84448003 0x6000838e809f 0xeb4251869b07c5 0x12621b8c4a10936)) (q (w 0x18241d68693107a 0xdc409781750e4e 0x155c000874286e3 0x1194255400197fa) (w 0xede17e82ce871f 0x1d4a1e3c4611121 0xf2e02180ff01fa 0xfb621c842f0b09))))))) (q (q (q (q (q (q (w 0xfbe26e85810285 0x21facc7d0de9 0x9b449743ff9536 0x5ec1aa83570566) (w 0x24bc18883508567 0x2b8a188c04302f6 0x102e207878b086a 0xfd437582b30dc5)) (q (w 0x102c2ce44198dea 0xcfc2ae8ca11476 0x1bac02184190682 0x32842ae440b87ea) (w 0xacc1a084df067e 0xfd437586e30816 0x103c3a542b38dea 0xd5a205c2b31816))) (q (q (w 0x10660bd8ca1125e 0x40c05282b70201 0x2bbc25e8b6110ca 0x1bdc2078585163a) (w 0x9b41a882051816 0x10c20584190622 0xfd4375817b0dc6 0x1bac19c82b30dea)) (q (w 0x40e37a8c8507ea 0x183410688cd18c1 0xace0e4817717a2 0x208c413850906d9) (w 0x782188c82b1572 0x7c4121436d9122 0x183446681c516e6 0x20e2c60f0c66)))) (q (q (q (w 0xff43c941f18b12 0x134c2bb81f087eb 0x10c31f440b87fa 0x744578bfc8833) (w 0x2211c00b000e 0x16fc4224297852e 0x14041bd8b150857 0x10d61328a4a885f)) (q (w 0x66c0ce81991279 0x10de590884e833b 0x10fe30380810775 0x2180c30115b9) (w 0xa14000440f881e 0x112e2c28000850b 0x2231c5870001 0x22bc000446b89ae))) (q (q (w 0x11f62bf800088db 0x106a147c56d051d 0x1034000441b8ada 0x105620a8000881b) (w 0x2209c4130001 0xa2400044818afa 0x122e2cb80008513 0x2146c28d0001)) (q (w 0x258c000449f8c22 0x12b62b684da8957 0x2257c56d12f1 0x270400044b1931e) (w 0x131e4bf8000896b 0x2264c6dd0001 0x100c00044d591ae 0x135e37380008807))))) (q (q (q (q (w 0x226dca690001 0x12400044e9953a 0x13c654280008093 0x227cc56d1545) (w 0x15b449244fb9506 0x144653e80008a07 0x2289c5eb0001 0x2c440004515965e)) (q (w 0x14665a280008a2f 0x228dc5810001 0x26f4000452596b6 0x14a65ab80008a4f) (w 0x2296ca390001 0x142c000453b91fe 0x15265bd80008a17 0x21cec39d0001))) (q (q (w 0x2824000454b963e 0x15862b68a588abb 0x327a2b2cbaf0001 0x15b423b45698ada) (w 0x15be353800088ef 0x220bc56d082d 0x141400041438286 0x15de3e180008a0b)) (q (w 0xbea2bcc8810001 0x2fac00042fb8ada 0x15f64c080008af7 0x295a2bfc56d1011) (w 0x2ed400045818ada 0x16162b68b428b07 0x22c3ca730001 0x37400041a18342)))) (q (q (q (w 0x48e091800081bb 0x22c4c70d0001 0x15b40ae40b5816a 0x165e2b68a3482bb) (w 0x22ccc56d0c99 0x15b4605436b86d6 0x16762d780008b37 0x2019c0330001)) (q (w 0xc400045a79212 0x16be36b80008063 0x20eec56d03b9 0xa2c00041eb83d6) (w 0xa5614a80008517 0x2094c1290001 0xb2c000427f84fe 0xb3616680008597))) (q (q (w 0x2163c2c70001 0x262c00045b58d76 0xab615680008b6f 0x2063c56d018d) (w 0x30400043318662 0xade15b80008183 0x21f6c3ed0001 0x314400043ef87de)) (q (w 0x61fd80008adb 0xc821fdc47d0639 0x29c223ec5111712 0x97c00645c9881e) (w 0x23d40bc425f84c6 0x173e1f889c684c7 0x177e38d81810e7d 0x1caa2f0c5bd0f69)))))) (q (q (q (q (q (w 0xda424345eb8302 0x1e6c1848354890f 0x17ce0c281870dd2 0x26d22fac17b1495) (w 0x1e92301cc0908c2 0x12a22f5c70b0bd6 0xec221dc36f0876 0x1ebc3be879f1442)) (q (w 0x130c3cd827304ca 0x4b422c8883002e 0x9343da817b0f52 0x130c3cd42658f4a) (w 0x34c308c63f0763 0x29403682650c2b 0x9962f5817b013e 0x5ec0b183510761))) (q (q (w 0x56c59a41638bd6 0x10b43cd87a306a2 0xe841b984c30b82 0x5ec3d48163025a) (w 0x2642f583d70f6a 0xe8619f863e8133 0x4b4432809b0762 0x18542f5817b0f52)) (q (w 0x5ec1328099013a 0x15542a0409b8bd6 0x1ddc2f0851d0a0a 0x82c09583a3050e) (w 0x17ac53f802b0052 0x5ec261879b06a2 0x17424e8be88057 0x5940ac802b0e9e)))) (q (q (q (w 0x130c3cd83510bea 0x1ed406a80d107f2 0x5ec2f5809b012a 0xa43a7402b8f52) (w 0xae40928059017a 0x5ec3d480990056 0x1b92015c09b0bd6 0x17ac0bd80a70742)) (q (w 0x2540478ae8812b 0x1d3c05e84c30f36 0x494014802b0bd6 0xa2a047c09b02f6) (w 0x16408281690bc2 0x23c005806500ba 0x17ac0bd81250052 0x58c053408f8136))) (q (q (w 0x1844047802b02f6 0xae2f5808f01a6 0x1e8c0a2878d0171 0xac54487b50b82) (w 0xae2f584c30f36 0xdcc3a7805b00dd 0x1ea40b380d501a2 0xec202dc5eb02f6)) (q (w 0x17ac02d806f94fe 0x1b9419f83b080b7 0x17ac02d848501a6 0x112c21c85a080b7) (w 0x5bc3d182ff0b8a 0x4fc0618a7f06a2 0x1d3c3cd80d1018a 0x5ec02d80590986))))) (q (q (q (q (w 0xec01b803d0bd6 0x16e015808d0126 0x24c02d85f50761 0xabc187405b8056) (w 0xec03785ea811b 0x17140a1406f8056 0xd4404b816711ee 0x1e6c01b8117021e)) (q (w 0x1e8c037817b0986 0xf43d485eb0976 0x2cc4264408f8056 0x99c05183d306e6) (w 0x17ac0bd87a91512 0x45421d847e8127 0x17ac0b387a90126 0xdc2f0814302f6))) (q (q (w 0x1e9439585f300b6 0x130c3cd806f02f6 0xf43d485eb0976 0x12a202dc08f0056) (w 0x16c036806b1512 0x1e6c2f5817b0f52 0xd4202dc08f0986 0x5ec069811d0c7e)) (q (w 0x2a241a8408f8bd6 0x16c0b7806b012e 0x1bc261879b011e 0xae2f5817b0056) (w 0xae0158a5b0dd1 0x95428681c70c6d 0x64c19c829480b7 0x9ac03580a680df)))) (q (q (q (w 0xbfc182800c811f 0x25607c87628127 0x2dfc12b80d70ca9 0x1ea423884b4812f) (w 0x103c4d084d90962 0x1ebc60880a08133 0x2e5404dc7a907e2 0x17402b87a50056)) (q (w 0x1d3c1ba839f0f3e 0x152c04c851909aa 0x26841b984a3075a 0x103c258849b0956) (w 0x13641ff828d09d2 0x279c56c40578f52 0x1c2c097872b0f6a 0x36c0158aef0936))) (q (q (w 0x1e9422c840f08ae 0x2d3c02b409989aa 0x11c428c85770e9e 0xffc146840f1342) (w 0x18fc0cb40578f52 0x115c013809f0142 0x5cc0ba80db00e6 0x1a4c304872b0056)) (q (w 0x14641b58459099a 0x131427d83d307b6 0x15c09781450292 0x13a4207802b096a) (w 0x15e3d284c90946 0x1e941e8809b138d 0x136c44d83730f3e 0x14641c1802708b2)))))))) (q (q (q (q (q (q (w 0x5241ba84fb056e 0x141424d8099075a 0xac1ff84e900ae 0x1c2202bc40f0f52) (w 0x1ed43d784b707e2 0x1e94395802b0aa2 0x13641c2845701b6 0x141402b83b30f3e)) (q (w 0x2bbc385849b025e 0x11ac4d34099881e 0x1df429f8c068137 0x26c26c85570f3e) (w 0x116402b802b01b6 0x103c3958aef0e16 0x26e28c80990f4a 0x155c3be8a210ea9))) (q (q (w 0x115c1ba879f134e 0xac39580990136 0x126c0978505075a 0x15943a74099881e) (w 0x141424d80610132 0x155c26c4061881e 0x10cc51083850efa 0x29bc3cf802b06ea)) (q (w 0x5240d3872b0e12 0x1a04145812f09ae 0xfc42518057081e 0x1e7c3d480610f4a) (w 0x1eaa04cc02b08b2 0x16fc3d6855513de 0x1e941f884a30f6a 0x1ecc03084590f3e)))) (q (q (q (w 0x22cc3d7809908ea 0x2d3c3a7409980ae 0x2642db8519017a 0x179c234409b881e) (w 0x13341f5807d00ee 0x1afc34983e107ce 0x1df203bc60f0c12 0x1e9c03b8c07058e)) (q (w 0x128c015879d0e9a 0x1e7c06d837500c2 0x1ba405483ad09aa 0x15c0d3872b01ea) (w 0x16dc04d84ab0772 0x2e43d280990a32 0x18620e81d880af 0x5ac15580bb051d))) (q (q (w 0x15fc1a84077863e 0x6f40a7407d8086 0x83a04cc1bf0372 0x20439d409b844a) (w 0xfc441882571196 0x15543ae87a90106 0x146c29385570fda 0x157c27684e70a42)) (q (w 0x20840de81bf0372 0x26440940a39072 0x16fc42140998146 0x20d204cc099106a) (w 0x28e3bd85bf0a9e 0x6f40df81b90132 0x1a742e689ee8133 0x1fb4418837b07e2))))) (q (q (q (q (w 0x20fc3ae85db0aaa 0x20d41fe857b04ea 0x16fc2d3892b1026 0x26402185210b82) (w 0x6fc0de81b90ef6 0x6e405140999072 0x26604c81bf037a 0x2082051c33906ad)) (q (w 0x2a1c3b140998132 0x2f647785ac8153 0x1692062c19102d1 0xcfc1a0800d04da) (w 0x1a40a081670572 0x44c08d81191106 0x140808191020a 0x402034c0990086))) (q (q (w 0x35e02180050076 0x50a087c0990d1d 0x43c5d441138836 0x14080819101ae) (w 0x19c04940d78086 0x4040c880d7025a 0x2640348043000a 0x3294012800c80cf)) (q (w 0x40403380d30222 0xce404c8043000a 0x11c457140678282 0x9cc08f40698132) (w 0x12f408940d78326 0x2641b9410f86de 0x44e04c889a8223 0x22b208ac0991105)))) (q (q (q (w 0x2644dd41178132 0x3e04c800e8233 0x22006c0990019 0x26423840098132) (w 0x47604c88648237 0x292208fc0990975 0x26435441258132 0x56604c8a8e829f)) (q (w 0xea20b1c0990701 0x2641bc41698132 0x6e604c868082d7 0x2d820dec09916b9) (w 0x2642ae41bf8132 0x76604c8c0c838f 0x17da12ac0990bad 0x26460d42658132))) (q (q (w 0x9ce04c879084d7 0x10c2114c0990451 0x2640fb42878132 0x92604c824883ef) (w 0x1ba12fc09904bd 0x264049406f8132 0x42c158810c8127 0x6f40f44099878a)) (q (w 0x1f8a14ac1bb05e2 0x2d3439742af8b7e 0x137c22542b18cf2 0x1f542e087e28573) (w 0xbc62de87e2858f 0xc3e15785550fb5 0x1f6a158c2b10d59 0xd6c4a842af855e)))))) (q (q (q (w 0x1f643e882b106c2 0x1e041ae835b0aaa 0xe400442b1855e 0xabc2ab82b08683) (w 0xd5e144801c8563 0xeda1b9c2b10f3a 0x2c0437687e101b6 0x23e4473846108be)) (q (w 0xd6c43183f10cea 0xac43ce835f06ba 0x1e7414487d10fa6 0xd7e3ee87d70562) (w 0x1e740d485b50c9d 0x6342e741a98562 0x14641b584590dda 0x10c3db835d06b6))) (q (q (w 0xd7c3eb82b10f3a 0x6a4157418d8fba 0x636187818d06be 0x1f84309830f0fb1) (w 0x218c33a8965031a 0x1f5c1b0835d06b6 0x131a0c6c7d10fba 0x153c1b941a981fe)) (w 0x63617882c7031a 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,824258247879999602),(1,14794586003383372562438),(4,98967590600839),(6,98967590600843),(7,98967590600851),(8,1053922586415644778),(11,14362787926),(14,1917106),(17,15705260215),(18,106115489931417),(21,12214255649),(22,106114281873562),(23,458071970269077539887304269856),(24,109413688991858),(25,100614911615090),(26,36574286124867380379582496),(31,37478434591168510331969558),(32,8633945520192078864556),(33,1581239),(35,279803768244540444497489870862),(36,9187577556224219463794),(37,1035946124077547667),(39,103367622153040725921095702),(40,31435871731116696058249230),(41,136901480046743),(43,986406528108871734),(45,4169428075403597389838),(47,85772107784223),(48,103366958025213128301256783),(51,869281049879920779),(52,75263565316830445381550226),(55,106113409433714),(56,23879015370789649801011222),(59,66497856874319423049252979),(62,7121289985950265639027),(65,1425454),(66,1116998272918429726),(67,1035883994690215951),(70,9150449855604658192552),(71,8892267487368991449224),(72,106390084321065885076414496),(73,869296444452053131),(74,7932789085461021802592),(75,34156139369243294849949728),(76,209530010150096005081521412084636491548285924710367238),(77,1342132619454013450),(81,106114684551325),(84,864771402066083873),(85,708186330525489717430808944659),(89,3813882065134531181969828853543102339344777250),(90,846777345394131058),(92,15704965174),(94,1544801199621603384),(96,1017933376915955826),(98,66498041229166870657138828),(99,950359589014364275),(100,1035928528602734689),(107,1085480223091433608),(108,534854175943384603354314457224),(110,12281856078),(111,68174083268639),(113,105561438035999),(115,108208011521560239841525790),(116,53801368292831764477640735),(118,1058466873409642653),(129,986406526094942232),(132,8043600154838469697559),(135,8154429270511741804690),(136,14228750536),(137,119311240405195),(138,119311441690777),(139,968386083359498375),(140,7933050323380293140618),(141,136903762043084),(142,14832836817),(143,121510733349021),(145,5030513006600086819439224971935858),(146,136903761952921),(148,124259243548786),(152,100617193595030),(154,1053959970750283865),(155,15704719384),(157,222849155601896803509655912454),(161,121510666362994),(167,98968060395688),(171,11437274089914821189654),(172,986407629500252314),(174,1058460825155879027),(175,136352327729185),(177,8523382168583801094294),(180,7121253958802984001682),(181,869293696008708231),(184,1967611635298214628990811881299983),(190,9150666030035837517881),(197,12886179873),(198,67),(199,69520577260741613749321862),(206,247723820377620494),(208,16174719090),(209,94018043199622),(210,98416089710726),(211,124804368777350),(212,968374536339775602),(213,136902150955161),(214,195611453197918226425913270297),(215,279798327561762288056119066655),(216,95117554827398),(217,99515601338502),(220,121510599155912),(222,828762948294205575),(223,995413729243398294),(224,194621209395299),(226,86743637538542289527496718),(227,986406526230118514),(229,131948911910927),(230,12953428121),(231,299615645461932311582196629529),(232,71946493708433412669367604883407241247),(233,1035947773276839975),(234,1035927981531652239),(236,8043591158639566749851),(237,118210990121095),(238,8080637785666051260531),(239,26297162157928486757777430),(240,1080990361923018823),(241,1035927976699158551),(242,55919534564749182701256838),(243,34154552728566677006180377),(244,136901547188390),(245,8670960626972531286130),(247,55497419007054343473973257905663180870),(248,124258908258418),(249,239478555724302879372056982676053456799775627191435274),(250,123314123386405015691821122),(251,869296444452053127),(252,12618608874393092939858),(254,15705047104),(255,14508844018487257410519054),(257,11409768509),(259,1049439330035351702),(260,8276094665860160089353458796740640),(263,1342130966025822218),(270,1053937981860438154),(275,1433630),(276,98967926169768),(277,85772107784222),(282,4462672361673624434188937089769486),(283,986400482137440410),(286,6936696433977102327948),(287,11142342363015744405542),(291,299615645461887276137289482254),(292,9187446939189165613191),(298,98967590625448),(300,136901479964807),(301,10551929453568162258958),(302,7969808679346279465096),(303,98967926202507),(305,16624574865262352122691598),(306,986399382491603098),(308,4868347791147642144683789977378842),(309,981883686357368988),(313,986388935117963421),(314,8080642294215360282803),(316,12953559070),(318,1378164161628233746),(319,100616924930162),(320,931039112868091517959456620582),(321,103366240977043),(322,12148170866),(323,98967590600871),(324,12282388594),(325,995413728706117746),(326,12013690994),(327,819754100241612915),(330,136901480063111),(331,1035946121862733938),(335,12323339334091253866566),(336,128657558528147),(338,13097638680886774136866),(339,3732409073848838952774638649884808),(340,1917109),(342,968391028141899890),(345,465496586640511594948123082766),(346,121508719665298),(347,986406525491798130),(348,9150580471538992431218),(349,126458670014677),(350,131948912058401),(356,10588994101594923728925),(357,106115020046450),(358,106115020177522),(371,195611453197918226425913270294),(374,9187564034976151478425),(377,792352958149339777467081490464),(378,106114214764697),(379,55315034689386229911437448),(381,75264487744115471537471603),(384,136902151151776),(390,105557411618831),(392,614090803521047506708350033967),(404,14630977560),(405,123617277192009961460531234),(406,1085495068377850032),(407,18777373921610477701906416211834716191),(408,9150602992287317287026),(409,307039355139001662269479469084),(416,98967590346887),(419,13023964330318157512736),(423,279803768576604373966018437152),(427,15704973426),(428,1035946675981140177),(434,6494033124652764741768),(435,14794739153262386675778),(437,9187464955233519591538),(438,326709289516591376554363347601991036821526),(440,542281209391555010140188172302),(443,3579060206902842753046),(446,12027736546106405347334),(447,2069018727022511956627962493747206),(451,36572035410387666330664985),(455,12618117929805699014681),(458,16174817437),(460,12886147105),(461,1035945574924869696),(462,1049459124130234482),(469,120409476710557),(471,73752592536779443454320793),(475,1121496924475826326),(477,98967590600734),(483,2292152471877311495547977237471254),(484,1892398),(485,968374535333167168),(487,15906463915),(498,100953275899579284265820174),(502,121510330515570),(503,1098999819543109746),(506,1364706691409035286),(507,923349534779752584),(509,1022433126507692146),(511,1017933926738837618),(512,106115221495961),(513,8486331036854822174834),(514,12470512453668838203410),(515,1053900593833893959),(517,97863179329587),(518,120410819158130),(519,120410953375858),(521,118211661160562),(522,120410684416114),(523,1058458625931321459),(524,106114953125942),(528,819738705199775883),(529,1917075),(530,128657558716563),(531,16617236399593237087901235419493253126),(533,128658296512614),(535,128658296201287),(537,34155733468823776454246414),(538,1121502421832695961),(539,9150666053128802877545),(542,106114818744474),(543,810742502201352207),(548,26296202859679909463449614),(549,134154512908402),(550,96718677764131256539545629),(561,1099002567986659442),(563,547203653097566359689537773593),(564,123314123386405014953541657),(566,98415552807026),(571,981902925864427635),(574,846772947548946546),(576,134704335839346),(577,136354006220952),(579,136354006147224),(581,136905641074802),(582,1069686582993772866731728175118),(584,2398324455051618361358),(585,10588822942266880737311),(591,9187451427393482580082),(597,986406529451376754),(598,15436898419),(599,1121523865061326963),(604,2515266406971510306941989988876316),(607,38884584207287975284874406033407541280),(608,12618009843414642122777),(611,100616455241842),(612,124259646742642),(618,986407080079966322),(620,15705358563),(622,1859759),(623,136355885326525),(626,526949196901974034),(628,1017933926738862194),(629,131957302050988),(632,136904365744242),(633,12618009843415447429145),(636,7121262961052892676211),(638,279803768724178316658479456278),(639,106114483200139),(640,1917006),(641,134705007009907),(642,990912328974811250),(645,986406527370879090),(648,103364428980338),(649,1117016964818419826),(650,1117016964818460786),(651,1117016964482875506),(652,986407080079450226),(653,1099002568590942322),(654,1117024664621465800),(655,96722920871102612439957536),(658,101167351783538),(660,103366375325810),(661,15906685155),(662,101167352037490),(663,864776896872423488),(669,136903292002418),(673,2515308503280075497729613917339700),(674,132506923147421),(676,1058449278807416946),(677,986406529921523826),(678,131957301805228),(688,1062978718233084019),(690,120960977100914),(692,1974387),(694,1121515066619011186),(695,1116972981198831730),(700,1042382087290659613793833115686),(701,9187537010630480781426),(702,100616723710066),(704,846776797584769139),(705,1121515067424546930),(706,134704335847539),(707,103366375194738),(708,100615649935474),(710,1053963273782313099),(712,1058466873409683661),(714,16644915320),(715,819748601005752435),(716,1785971),(717,10201489432),(718,12282126450),(719,136902151110809),(720,136355885252788),(724,1917146),(727,1121520566325100658),(729,1785886),(730,1058466321237368946),(731,986407080079573106),(740,8634062633022300176498),(741,1053941280395296874),(748,14351864145614343323654),(750,14499438098204019736582),(751,1053928081825996833),(753,282280554021248159845097685010),(754,14942159955973048975366),(755,15089733908562725388294),(756,15089887040847405711394),(758,3481969),(759,3514655),(760,3547439),(764,3318037),(766,3449113),(767,3514649),(768,3547417),(769,240186664709775253519741476889),(770,3416349),(771,98967590600782),(772,3383583),(780,107295856132375647535620130),(782,36574286156395326617550880),(790,1080963972637270070),(791,10551974489564368805902),(793,3481903),(795,34155991687194967395319822),(796,26297162157928485549760526),(800,2892087),(801,2548015),(804,3547447),(805,3350841),(812,3547457),(813,1035927975088218151),(816,80273610948638),(817,1035908187906162790),(822,36574286124867380446691360),(823,936836692819640369),(824,1080969472007086127),(825,29319845722928921377816598),(828,3514703),(831,1080944184179867760),(833,810742502202245148),(834,129205234016395),(835,542278793642921171429886263318),(837,3514711),(840,1116972981198831736),(842,117659959230487),(843,255044967790932804961032200217),(844,126454038577185),(853,3481959),(858,297137347494716231541116469282),(863,3481935),(864,12987016787981637378080),(868,71946493676246668789299004826024402958),(870,109413756493959),(871,80273610948699),(876,34456821063449881121734662),(877,98967590600800),(896,869295894964707481),(900,29319845686869884500394006),(905,34154552733070276633559054),(912,12147990675),(916,69518842685763405895426071),(922,1292580927314640918),(935,819735405792378934),(937,864771402066083904),(938,23879015370781403396653070),(940,80273610948686),(943,255039526407083772286255489046),(944,120960977658003),(945,80273610948704),(947,12953428125),(949,15200626076826045120544),(953,299615645461891771489036132384),(957,98967590600828),(959,85770228736025),(961,16926990841650492131713038),(964,34156139369260888915304480),(966,129205569691802),(1034,14508844018487257410486286),(1048,1035926881885814886),(1071,2398346975798534291481),(1073,12322934001327489499206),(1075,3383655),(1076,2941249),(1077,2629919),(1078,1116998272918601785),(1079,26599578080260235488075790),(1080,1117019159009239136),(1081,19647258394225192691089440),(1082,12617703571),(1083,91280651564806763794784270),(1084,2941215),(1085,1292568830941724704),(1086,1121523864993988761),(1087,3449209),(1091,1072111387911702669827462397966),(1096,279803768576604364068803043350),(1098,1121523315305357481),(1099,36573843430029008950460454),(1103,569510453225519528251844984854),(1104,3547423),(1105,11142297321521979711530),(1106,1116998823144915064),(1107,16107913328),(1108,11806425149669892284448),(1112,11437526296992653131814),(1114,118211527385238),(1115,1117024663345430617),(1117,19647258394216945615552526),(1118,103914385932352),(1121,3514721),(1123,1445708812874547232),(1125,255041945181199821217651351566),(1126,3449143),(1128,86322065752154),(1129,80273610948732),(1132,118761685377159),(1133,3383607),(1134,36574286084320138514333728),(1135,11843201539279130247199),(1136,19647073926779507122053142),(1139,3449175),(1140,2810143),(1142,3383639),(1144,2547999),(1149,12885540897),(1152,8006855301971831169081),(1154,14315123807345938333762),(1157,12617924747),(1158,11179235868758369755168),(1160,986407080079843475),(1161,100616656593031),(1162,19647258394225192422604814),(1163,3383631),(1164,34155733468823776722681870),(1172,19647110820264355939139598),(1174,14508844000472858901004302),(1175,54408192786748712834834463),(1180,65289669010057027776749704),(1181,12416622746),(1185,13872496542212319518776),(1186,13872496542762679066649),(1187,9150639008432972570679),(1188,19647258394225192691040270),(1190,1116976274834137143),(1191,13872496542762075086873),(1192,13208332681418425950255),(1194,120410953302163),(1196,120960977617043),(1197,14362001441),(1200,12987070831177367224352),(1202,3449191),(1203,118211594215559),(1206,128655746220065),(1211,9150620988537844391975),(1217,106114483306650),(1218,106115221528736),(1224,12986944727638752886809),(1225,136905573990569),(1226,118211594494102),(1227,19647110851799450076315670),(1228,12953428128),(1229,995408229403050120),(1231,2535581007851665260734022372622370),(1232,120410617782426),(1235,1053963273782313164),(1237,11806479192865420607517),(1238,29319698144468883111936022),(1239,106115020071065),(1243,29319698112917294823981070),(1244,544759208448090440205664985228),(1249,279803768576604378913216659487),(1252,1544765462205054998),(1254,29319698112917294823981078),(1255,13577312604388730871887),(1256,26599578080272879938953242),(1259,120410617757835),(1260,3579060207452397232153),(1262,132504104575136),(1264,6789122479188201341063),(1266,1035946675981140168),(1268,4612122915974116999197),(1270,118761685926023),(1272,10551929453568162258970),(1273,828762946549137542),(1275,8486331036855090659496),(1278,8043645193034236928064),(1279,119859653066785),(1280,118209849516179),(1281,968389380350853254),(1282,4612122915974116933661),(1289,118211594018951),(1291,132504104698016),(1292,2908499),(1296,100059182391311),(1297,4464548965583463874585),(1299,29319845722916825407619104),(1300,129207382007947),(1303,12322934001327489499150),(1305,1040450275608019079),(1307,126449676247070),(1309,136355885252797),(1310,132504104665248),(1312,972895730502393991),(1321,1121523865061171353),(1322,12148097178),(1326,1035933474257379361),(1328,279803768724178321057532600345),(1330,9187451419146339950742),(1334,10551785325185745502233),(1335,118211594469399),(1336,1053962723422060682),(1340,869291496448458905),(1341,106115020095641),(1344,119311374590104),(1348,869296444452053046),(1349,222109200965650),(1352,864795044317855900),(1353,864795044317896860),(1355,1035946125889290374),(1356,131947905556510),(1360,136902151053472),(1364,11031603344631304355874),(1365,132504104665261),(1366,128107534688406),(1367,8670987648569556943002),(1368,131957301805245),(1370,85767141990461),(1372,1035927976296177703),(1373,120409476645021),(1375,7674741847755574050951),(1376,14631305280),(1378,1785952),(1380,1785934),(1381,68176230752281),(1384,12214558774),(1386,14631223350),(1387,15436824678),(1388,12987070831177165439005),(1389,53199082463666751589662856),(1391,6789163015433339715732),(1393,7969961829223346929810),(1396,106115221553309),(1397,12987016787981905813536),(1399,120960977617053),(1402,14362239062),(1405,136353804386393),(1411,7121271967153038532638),(1412,1121502422503882782),(1413,9187532497135450030186),(1414,1925166),(1415,85770228736031),(1417,108202698242195238399959087),(1418,126452159406151),(1419,16107069552),(1420,1117019159747502185),(1422,7969961829223347151000),(1426,819740354534367366),(1427,1974318),(1428,136349643407449),(1429,100949475365906288218857486),(1430,6826088033726422433932),(1433,16643981427),(1437,124806650757288),(1444,120960977551517),(1445,106115221422110),(1446,12322780866295170981919),(1447,129207314825355),(1457,11409006643),(1461,995408228329308296),(1463,86441110935733452277014553),(1464,1916958),(1466,15827815375333176762400),(1467,1917024),(1470,6442835983),(1471,11806425149670160719904),(1472,11806208974138932191257),(1474,23878056036510077672480790),(1475,869291496448434329),(1478,8855473083357954695207),(1484,122408351372412926619615298),(1485,91284894117780385517895718),(1503,10588894999310626013198),(1505,14757953769650516557876),(1506,7674714826158548041864),(1511,864790096448290970),(1512,14206428078128464511811598),(1516,16644784248),(1518,1917043),(1521,26296202859679909463449626),(1523,108202661326189092844003375),(1524,119858982264886),(1526,12987052816778924843040),(1529,1067458677488115868),(1530,942110),(1536,9187577548526832779416),(1539,10551893420373096783894),(1540,86441406191725022686732313),(1555,240186664156269352916145717279),(1556,37783396393906147640672288),(1558,119857237680263),(1560,96722920708922994317451296),(1562,120406926213198),(1563,128652659474566),(1567,55617266144289887205113992),(1569,65288783476248604570755222),(1570,86322065752160),(1572,7674566196924746129544),(1577,16108044400),(1581,1121498023584800798),(1582,1396214294466838550),(1590,10469998625),(1593,132504104665241),(1594,68175022907407),(1602,85772108308513),(1611,85768417288270),(1616,136902151053469),(1619,6789212565475876470904)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2570493 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa5614a825904a9 0xa0a157c4c5134d 0x1341bf42838676 0x26dc057801f071a) (w 0x2044e188910866 0x2200fc18d07e2 0x1b3c468404d84b2 0x30212cc141027a)) (q (w 0x3062cc80230a66 0x3fc16981d70245 0xa5429282890182 0x8c10a85990346) (w 0xbbc12a40c18086 0x85429280c11226 0x8e2cc80230346 0xcc29282011659))) (q (q (w 0xcec19e82590012 0x306294815502b6 0x51409e85990046 0x21ec0ba40238282) (w 0x4f62ab8bdc8247 0x166a0aac55517b9 0x56e416874708ce 0x234c1d980f9093a)) (q (w 0x166420484110222 0x20b212cc5bd17ba 0x8345e88295830a 0x2040f387cf09f2) (w 0x234c07c87470b36 0x36c58b85bd0f6a 0x1d8407a815a8563 0x2c5c2cc87f90562)))) (q (q (q (w 0x2f742ab80830392 0x16f43da8155109a 0xb1e22c845282b7 0x128c636890d0489) (w 0x1274132820d105a 0xe0c08883b3155e 0x11643a3808108aa 0x7241638409162e)) (q (w 0x2f7425685570106 0x16f43da8155109a 0x104446987f90b32 0x16f42cc815b058e) (w 0x5ec01b80d882b7 0x1c8c53681750e06 0x115446c8abe81b3 0x93429c815d07ba))) (q (q (w 0x18cc1228243041a 0x2f741b780d90c1e 0x21340e484ad08b2 0x442132c5bd02aa) (w 0x114c22a84090706 0x1fe4040845904ca 0x155c04185bd0b32 0x2c3c3aa426597ba)) (q (w 0xeb424b845106ea 0x514097845904ca 0x20c3fc8081028e 0x16643a38bdd0aae) (w 0xb542dd42658b7a 0x13d417385071632 0x18342b9877f12ca 0x3e40bc82630b36))))) (q (q (q (q (w 0x1fe4040826501b6 0x5140a388d30e8e 0x20c0e4815b025e 0x2f742cc8b170aae) (w 0x1ed40aa884d08b2 0x56e5ee854f0b7a 0x86c0bcc1490b2d 0x2f742cc815b0016)) (q (w 0xc84558853882b7 0x86c1dc854f155e 0x13417c8b2884cb 0x24ec1d984170012) (w 0x115420486cd0222 0x234c07f8a4113da 0x12b42de8bdd04ca 0x11640ad891102aa))) (q (q (w 0x19c4091404d8b32 0x1b3404082d50ad2 0x3fc09e84550106 0x1c8c469874702fe) (w 0x13409780230292 0x10c48887cf0ff2 0x16f42cc845902b6 0x19c443b8c30809b)) (q (w 0x19442a780430f9e 0x5d430786090c66 0x3fc09e80830102 0x1c8c469874702fe) (w 0x4bc01181470292 0x10c3e78bdd0b32 0x2cca091c5bd0ff2 0x86c174832500a6)))) (q (q (q (w 0x3fc07d88d30b36 0x16f402187cf17ba 0x14e16a8a010246 0x86c10a81bd0345) (w 0x24542a7867081f7 0x70c02187cf0406 0x280402982d101f6 0x48c5ee85bd05aa)) (q (w 0xc9c513882c80a7 0x1f3c51486850946 0x3f40b1413d8086 0xf8a07ec04b0822) (w 0x163c48b84b907d6 0xd2446e8a230ca2 0x15ac1e78321064e 0xc4c58b882d0262))) (q (q (w 0x22d455687730b36 0x444599838903b6 0x17141d683b30492 0x1fe402187cf1082) (w 0x155442680ff029a 0x4f411d80fd11a6 0x16645ee804d00a6 0x634091893b0b7a)) (q (w 0x2ccc151866c82b7 0x9241a482530666 0x1a7c32c8887049e 0x128c087882d099a) (w 0x10c3e788410ef2 0x3f446980ff029a 0x14c09e81230476 0x10242de8bdd009a)))))) (q (q (q (q (q (w 0x75c139414d8b32 0x126a0b1c2d101f6 0x12720bfc4090576 0x5fc0ad84a1029a) (w 0x234c07f855502c6 0x2f742cc813d01fa 0x8ec091804d0b7a 0x2fcc2b0413d80a6)) (q (w 0x8da0a6cbdd0642 0x81c0988b17065a 0x83410a8255035e 0x24ec5e782c5029a) (w 0x1fe402187cf17ba 0x4c62cc849d0b7a 0xb3c16880fb0299 0x4c60218bdd0262))) (q (q (w 0x4f400380ff0a6a 0x16f43fc808100a6 0x25220adcbdd0246 0x65c10783a70cde) (w 0x115c08b862b0232 0xdd41f485e508aa 0x2d341f180af0266 0x182448b8175180e)) (q (w 0xd2410f82330ca2 0xc9419082031522 0x4c41d683b302b6 0x14003801301fe) (w 0x1de42e18bdd0b32 0x14c09180430f9e 0x1fe4040813d0e46 0x234a009c18d0b7a)))) (q (q (q (w 0x534192405381fa 0x4c029821b0772 0x10c5ee8599027a 0x1fe4040823b0246) (w 0x10c3e780df0b7a 0x2c342de87470b7a 0x6fc3b0401397ba 0x29542cb80bf018e)) (q (w 0x16641d98013064a 0x21ac5c0405397ba 0x2c5a057c18316de 0x31b404089190ad2) (w 0x1342ab8083105a 0x1d1c5ee87f9075a 0x166402981450b7a 0x15c443f894e80a7))) (q (q (w 0x4c0bc40df8c1a 0x3f62cc805312aa 0x2040578b630921 0x6ec19b8580815f) (w 0x2bc3e785690a9a 0x1fe42ab80830e8e 0x102408881db0b36 0x1ed407e88d313da)) (q (w 0x2f742b085bd0026 0x2be2cc805312aa 0x1d1c53680df070d 0x166409781450e46) (w 0x2ccc2cb80df8b7a 0x2bc08a811b0b36 0x16f400987b5009a 0x2be2cc805312aa))))) (q (q (q (q (w 0xfc44db80811619 0x1d1c097882d18da 0x2c5c076849d0ff2 0x16f4026854f07b2) (w 0x16640298bdd0ac2 0x37c1584053815e 0xe0c0ed84550b36 0x16644f684090222)) (q (w 0x20c00987b5009a 0x86c2de81a30432 0x73a057c05317ba 0x454416859b1596) (w 0x2c5c2cc8955015e 0x21340e487f90a9e 0x14c10c80830aaa 0x16f400987b517ba))) (q (q (w 0x20463682b2815f 0xac43a381450632 0x4442578aad01b6 0x2ccc08d89ed0812) (w 0x21343fc81c9015e 0x4c3da854f0aaa 0x25540d182190106 0x2f7410d85bd0b32)) (q (w 0x224441640af80a6 0x36c07c859b0efe 0x68c10c8083009a 0x2f7410d859912aa) (w 0x2c5c2de874700a6 0x3645df884c81bf 0x1ed404080df1466 0x864041820d0026)))) (q (q (q (w 0x86c2cc89550346 0x2bc1b7805317ba 0x5142a785bd0e8e 0x2f742cc87f9025e) (w 0x3662cc849d0b7a 0x2c5c12c8a3305f5 0x86404180130f6a 0x27b424a87f906d2)) (q (w 0x16f42cc89550346 0x3640298bdd0436 0x3665ee854f015e 0x37e0e48c750489) (w 0x62425180ed0e45 0x18d446186c10996 0xfc42aa884d01be 0x166c2b48b170ff2))) (q (q (w 0x13406c8479105a 0x20c10680130f6a 0x2f742de85990432 0x2c5a057c0af00a6) (w 0x259443f85690502 0x37e2aa884c81b3 0x2f742de804d01b2 0x13631880af1666)) (q (w 0x134057c1c901bd 0x86404180130f6a 0x1360298bdd0b7a 0x20c00980af0f69) (w 0x14c5ee85bd0432 0x91463a87f88027 0x20c106804d0026 0x14c5ee85bd0432))))))) (q (q (q (q (q (q (w 0x4c29a80528027 0x21c32d401397ba 0x129c2528542809b 0xa543a34053831a) (w 0xe140a481a4810f 0x103c0e384570186 0x10d2057c5a9003a 0x23c40b940d9832a)) (q (w 0xaf43e440df857e 0x51c0a4867e81fb 0x1d040c08826822f 0x61433641198e3a) (w 0x11d442c882705c6 0x209a091c4a308b2 0xc92098c741030a 0x1c23681f10a6e))) (q (q (w 0x2c0a384150942 0x10540a3800b14e2 0x3d40df4133962e 0x53609988a6827b) (w 0x13344b0829900a5 0xe2c43f86930b56 0x27345f1860d0c12 0x61c07789f113a2)) (q (w 0x1ebc41b87c902fa 0x3d4229405390b2 0xe0c6800282b7 0x179a0b1c18d0bc9) (w 0x6341b34179831a 0x60e0c6890482ff 0x17720c4c18d0bb1 0x6344cf4197831a)))) (q (q (q (w 0x6ee0c68b98835f 0x4ea059c18d0165 0x63436c413b831a 0x6fe0c686c8837b) (w 0x109a0ebc18d08d1 0x6340f94203831a 0x81e0c6832e83e7 0x7420fac18d03e9)) (q (w 0x63410441d1831a 0x2660c680988413 0x314a060c0c10af9 0x53433f418d8aaa) (w 0x45c2858324829b 0x1312107c14d114e 0x45c24d89a10576 0x229c1468067081e))) (q (q (w 0x19e0c6820f029a 0x229c0a6c117038d 0x2dac282406780ce 0xadc08a819507ee) (w 0x103c22b80270a32 0x63656c885a804f 0x209c033851908b2 0x1bf453686090d26)) (q (w 0x19c02187af004e 0x1a4c0c68826804f 0x9c06d81730c12 0x52c28c811908b2) (w 0x19c00380050e3a 0x5144534027825e 0xafa013c741004e 0x1a7c225864904ee))))) (q (q (q (q (w 0xb8c09184cd0b16 0x1d0441388590262 0x128c0dc80690dfa 0x268422c80db01f2) (w 0x146425081c70936 0x1c01388a7081e 0x9e02187af00ce 0x7cc317804502e5)) (q (w 0x1a7c32c88a10c02 0x1ebc37e84cd129a 0x3fc07c84a300d2 0x71c24d89a101b6) (w 0x4cc207876d106e 0x19e0c3851908b2 0x1a4c08581510999 0x29b430686090bfa))) (q (q (w 0x61c16e80e110be 0x5f44f4885a80d3 0x1c7403486fd06d6 0x1f24033812f028a) (w 0x146422c8827004e 0x103c4b381a90f5e 0x21f426f40678e82 0x295412f81e507de)) (q (w 0xdd4038808308fa 0xaf40808115089e 0x1742be87f30e82 0xe7406d850b075a) (w 0x19fc250849b1342 0x1f240338117029a 0x229c099840f004e 0x17e02f822a804f)))) (q (q (q (w 0x1a5a033c1850c05 0x1cd44f8406988c2 0x1134382407181de 0x126a07fc72d0e8e) (w 0x6240c14117881e 0x46615f894304f6 0x284c469813f18d9 0x16620781c700b2)) (q (w 0x1414469803707ed 0x454636811f027e 0x1640e385b7132a 0x21c381817b081e) (w 0x1dec0fb8c3e80b3 0x1b404e826d04ce 0x31b40c387cf006e 0x4443a3817b105a))) (q (q (w 0x1c0c15688d303b6 0x30c2254123810e 0x3440b780c51476 0x61c3e7806d0286) (w 0x44423c882d18da 0x30e209899508a6 0xab43a3817b0246 0x31602c80870e06)) (q (w 0xab43a3817b0185 0x2ba2061c0870e06 0x18dc12688bd1372 0x15544268b190392) (w 0x1ed442d83f10b52 0x35c04187f90286 0x1f3c044806d0086 0x11e44168c6d030e)))))) (q (q (q (q (q (w 0x234c46c8021022a 0x16406280730186 0x1d1c0bd80870e06 0x10c07140218026) (w 0x3a42a7885a80b3 0x10c3e782890ff2 0x1d1c1ab8b0d06ae 0xfe106803e8187)) (q (w 0xa2429280b5059d 0x30c02c8746818b 0x54253820280b3 0x42c26684d10726) (w 0x191c2ff88c3021a 0x1e0c15f80df008a 0x262061c0e1030a 0x133426880150272))) (q (q (w 0x230c08681730c5e 0x3840c285ff0bde 0x33c2fc8a8a802b 0x61408580ad0852) (w 0x4640de40998532 0x4e400c84a70722 0x5cc31784cd09a2 0x17ec30086090d3e)) (q (w 0x16b416082990132 0x543688647128a 0x11bc0c280e10186 0x661378a78802b) (w 0x2663a381870f9d 0x2b618581250259 0x204061c3f106e1 0xdec230886e819f)))) (q (q (q (w 0xb8c07080de81a3 0x25607a809481af 0x37e07c803704b9 0x1ba071c5bd010d) (w 0x32142d9806f828a 0x2c1a071c18501c6 0x3a63b38b091942 0x38e07181030651)) (q (w 0x40e071855716ed 0x242a08cc17b0145 0xcfc03281670556 0x194141876280cb) (w 0x99c13686db188a 0x228c32182c08247 0x8742aa88231572 0x1400982cd041a))) (q (q (w 0xc0441582e30246 0x1cdc070824d0086 0x9b437a80830db6 0x38c081811904ce) (w 0x17c0bd80430056 0x2362081c2f501c7 0x1ac0d8816f0242 0x76c1b2811f0233)) (q (w 0x144a090c1b1006e 0x2cec12a814f00fa 0xdc23b83648247 0xce403e82130346) (w 0xd940a1811880fb 0x1c0403e81b1006e 0x8f4090833909fe 0xbfc091806b09fe))))) (q (q (q (q (w 0x38c38081ab0672 0xc7203ec10302f6 0x4661338229029e 0x192090c0f913c1) (w 0x34c09081b30282 0x40c0bd811905fe 0x3a032c0e300fa 0x99c08180650e42)) (q (w 0x1b6a032c33900fa 0x1f634183bb0302 0x40e03e817b1331 0x46603280e3004a) (w 0x1002091c5df1049 0xcdc03e8131860a 0x29ec08c806501c6 0x145a032c0e302f6))) (q (q (w 0x27203ec1a7034a 0x2ba04ec0a507ae 0x76c08f40af8aaa 0x38e03283990316) (w 0x3b44b685bf0041 0xe6407c818b000a 0xe64071811500ca 0xe0c49c40e380ca)) (q (w 0x1b403581110012 0x46646c809e80d7 0x49c09580d500d6 0x3e401b80e301be) (w 0x1940bd83990316 0x5ec01b811881c7 0xe6208cc0650732 0x354035413380ca)))) (q (q (q (w 0xdc06f812b024e 0x5ec08c813301f2 0x208a035c0650316 0x2340b7411994ba) (w 0x2406982f70242 0x11e407c808f04e2 0x1b40bd8037014e 0x194035818b022a)) (q (w 0x5ec019809e811b 0x18c2019c18b00da 0x72456082430af2 0x13aa047c0730a12) (w 0x15541df83df0462 0xcc015808f0232 0x11dc087808d01fa 0x38c00380051426))) (q (q (w 0x29c126847902be 0xdc04f80890106 0x62c08a806d02f6 0x1941cc806b00ca) (w 0x19401b83988067 0x5741fd853880d7 0x1401085bf12da 0x8a41ea83f713da)) (q (w 0x4ac1008009045e 0x76c088809d01be 0x3e409380d511b2 0xcc0c5839900d6) (w 0x27fa035c17b00ca 0x145a480210b82 0x44c08e80f90316 0xcc1cc806b08e6)))))))) (q (q (q (q (q (q (q (w 0x264416402180ca 0x1ae07a82968067 0xf42a5805d1891 0x268409e811f0152) (w 0x51420781170956 0x62c1cc802102f6 0x1704019402180ca 0x86032802113fe)) (q (w 0x25b402ec5bf0065 0x86009802080cb 0x172a044c1c30495 0x1bec3b389af0262) (w 0x25b439f8123030a 0x172c0ca8984811b 0x11e4184856d112a 0x4a40a48010811f))) (q (q (w 0x13642d4836b073a 0x2f7423c8a53011e 0x266400c85ca8023 0x2f742d484e9032a) (w 0x33c3f8408f89b2 0x26604685a9081e 0x23c4278bdd0e7e 0xd6401e8bc4813b)) (q (w 0xdc422c807313ca 0x162c3f883f10c3a 0xaa40b4840f0a36 0x274041801d0b52) (w 0x214c39f808d0252 0x10dc42784d917ba 0xf22008c011011e 0x1544427873f0132)))) (q (q (q (w 0x20a008cbdd0022 0xa6c0a9408f81b2 0xb0c0f682eb053a 0x182c30280ef17c6) (w 0x2664f8860d119a 0x2761f98c73109d 0x172c10e8261170d 0xc840b6822d00aa)) (q (w 0xeac19c8145050a 0x16a425b871b0322 0x15642a84a317ba 0x26404e864b03e9) (w 0x120424d812f0e12 0x6ac38d801d04ee 0x41c1a2808d1066 0x1cfc02187ad01de))) (q (q (w 0x2f742dc80550b52 0x201422f88530612 0x126a04ec4590022 0x27c4221812f07fa) (w 0x1a7c34988a111da 0x3bc046809d099a 0x10c3d68011100a 0x27602a85a90e7e)) (q (w 0x111420385591089 0x234266869311da 0x10c3d680ef00aa 0x27e00888050e7e) (w 0xdf40e48c5d0039 0xd8c04f8083180e 0xc334867d080a 0x11400d80b7032e))))) (q (q (q (q (w 0x96c4f88443088a 0x1a4c450864911da 0x2343b484cd0d3e 0x1eb4008880501de) (w 0x2f74244873f0086 0x262001c0550b52 0x120432589a1025e 0xf0400e81f504ee)) (q (w 0x20cc0d5871b098a 0x10c3d68345011a 0x1542d4873f020e 0x214c18485b90872) (w 0x2f74008880508be 0xe04e800308b2 0x16dc28c81290201 0x116402184dd17ba))) (q (q (w 0x16da008c003026a 0x10c002810117ba 0x276200dc0030016 0x1564427842f07e2) (w 0xc37d87f10aa6 0x1cfc00d8055900a 0xafc32086c08037 0x742a98277109e)) (q (w 0x1bec42982e3011a 0x26602187ad0006 0x2f7404c80db015d 0x154c42783f1097e) (w 0x234429848305c6 0xc37d80430f5a 0x26600d87f10022 0x103c2558b251405)))) (q (q (q (w 0x46c1da8bdd000a 0x26400d80030086 0x6c02a82268037 0xdec1f889ac8037) (w 0x154c422884f0fe2 0x394008808d0ab2 0x1eb400186fb100a 0xc6c12540118086)) (q (w 0x172415b896702d6 0x2f742368285081e 0x4600d8011003a 0x215200dc31b0b91) (w 0x4600888170b82 0x116409a827515c5 0x108c154801d0086 0x46c58585ba80ab))) (q (q (w 0x142c4d0839d1306 0x7413a8bdd0292 0x215204cc2a90086 0x1cfc38d8b6f0592) (w 0x23404c85c9028a 0x20c37d80430f5a 0x1545ee87f10022 0xb2460440998006)) (q (w 0x51404ec73f0e36 0x20c00186fb011a 0x192415f409f8022 0x13cc2dc868d05aa) (w 0xef41fe84811502 0x29e072827714e2 0x29c031802d0139 0x39442a809f0d0e)))))) (q (q (q (q (q (w 0x2f7402a8099100a 0x10c3d6808d003a 0x4404180030df6 0x1cfa016c5a90fe2) (w 0xb8c4198769002a 0xb442980430f5a 0x4ea00ac0030df6 0x1ec2ff85ef0156)) (q (w 0xafc3c18647008a 0x3841d5827701ae 0x20c04687690e7e 0x10c3d682e30022) (w 0x1bec016885308de 0x5440b871b0006 0x1eb4070873e8023 0x5600186fb0086))) (q (q (w 0xe5c1e2817f1785 0x253c2d680cd0196 0x43426884cd15b2 0x17fc46186cb0216) (w 0x9dc15f864711b6 0x11bc171801d17ba 0xb44298011002a 0x10c3d680030df6)) (q (w 0x20a001c833011a 0x9dc20540118422 0x560e48be70586 0x1302016cc070105) (w 0x26b202ac2771392 0xb2031ca371532 0x10342d7402d8aae 0x2761818c428133)))) (q (q (q (w 0x27e0cd81990489 0x1a92053c49304b5 0x133a054c1c102f2 0x822055c3eb0966) (w 0xb942f480b783ae 0x138c4e740cb8156 0x95c0df40cd89c2 0x69c1ff40d58102)) (q (w 0x22404140d7834a 0x3663498bec8113 0x117c1f881710865 0x7c42c681a481bf) (w 0x116425181ea81c7 0x5da07ac6c115d6 0x245c34f88a107ca 0x146407141078d26))) (q (q (w 0x1c244e684a308b2 0x104c080410b881e 0xd42086c455089e 0x234412410f83ee) (w 0xe0018824811b 0x6f2054c19f0151 0x1ec16182c10526 0x5dc022c0450392)) (q (w 0x1ee450864902e6 0x2bac1bd80cd03dd 0x33622e845b07e2 0x17a2089c41102b5) (w 0x8ec10e411d85b2 0x48610b8082823f 0x156a045c23b0115 0x8ec20141238476))))) (q (q (q (q (w 0x4ce11d89f6824f 0x752025c23b0095 0x8ec21241358476 0x10602080828273) (w 0x2ca041c02112b5 0x1b04265808300c2 0x1b4448b88ed1186 0x18628485ad0d96)) (q (w 0x29ba059c5090af1 0x219c160895106ea 0x101209dc1c911b6 0x704075841f1432) (w 0x2f9c22284410b56 0x236c355868b0d96 0x2f209ec6450c8e 0x2f61bd838f08ca))) (q (q (w 0x27604e8a650775 0x103423d83ed075d 0x7ec143413f8916 0x52e1fe84a08283) (w 0x30a089c4790225 0x230c07a414d881e 0x7e00f878882a3 0x1d8a055c0ab016d)) (q (w 0x128c5a440b78192 0x2c345ee40c9875a 0x16fc16f87ce82a7 0x6e00d83fe82b7) (w 0x10bc22f80df13a1 0x2ddc2808b710b2a 0x37e00b80b918a6 0x13640a981210036)))) (q (q (q (w 0x12044c9415d961a 0xc6c4d68a7108b2 0x7421783f101de 0x314c5bb850116e2) (w 0x57427882550172 0x44090801b002e 0x6e0a98b0d09b2 0x4a4274833100f9)) (q (w 0x117c030407d881e 0x1cf43a28a99010a 0x1863a087250e62 0x1632039c0730111) (w 0x103c03e85a10992 0x2b2044c4e90a36 0x58426a814f073e 0xabc08d8111067a))) (q (q (w 0x26840028101056a 0xc842e481c7022e 0xfc408540ad881e 0x2ddc2808b7101c2) (w 0x524236836b026e 0x22404c80ad025e 0x15c09483ff09d2 0x54c58684d9004e)) (q (w 0x1cc16141018036 0x192445080ef04b6 0x22f42df87c680e7 0xc9c1268a930696) (w 0x1ce13b865900e6 0x218c22383ad0295 0xc84039867b0d1a 0xa7c24c407381de))))))) (q (q (q (q (q (q (w 0x183c1fe84a30d7e 0x4bc4f880710e12 0x276409b808f00e6 0x7421783f101de) (w 0x314c5bb850116e2 0x40400b80df0172 0x1c0a00dcb0d0036 0x21c0208315021e)) (q (w 0xaa400e85bf186e 0x2c34046817b0846 0x17400d81210022 0x4600d8b0d011a) (w 0x23455d85bf18d9 0x2c34046801100ba 0x2f741ab40118036 0x4658680110037))) (q (q (w 0x228405c825b16e1 0x2c9c00840418d1a 0x17605b86908023 0x460088b0d0b51) (w 0x251a038c0cd0d81 0x524331407382b6 0x237c1a44087828e 0x105415c8564811b)) (q (w 0x19442b3851e811f 0x2de30786090bda 0x2c52008c3c90021 0x1a5418886730b7a) (w 0x2a5c1f4801715f6 0x81406384a3014a 0x2ba421e887500ee 0x22c19c8193170e)))) (q (q (q (w 0x3c13680070016 0x23644cd400b842a 0x77411b849d090e 0x68c21e80390b32) (w 0x9b429a821b051e 0x3e10a82550262 0x2bec34a86870621 0x17c2cc8955002e)) (q (w 0x954098800f0016 0x48c00882150a6a 0x4c600400b8022 0x1664250849d0b0a) (w 0x95418381310a6a 0x2e5ee800b042a 0x1fe458c82e30179 0x2c5c2cd87b5109a))) (q (q (w 0x5c0988b330b7a 0x1c19280bf152e 0xc940a780c70b2e 0x2b7a007c00b0f1a) (w 0x2f7201cc305032a 0x140c600400f801e 0xc1c01c859912b2 0x31c05d80bf152e)) (q (w 0x165c192814f000e 0x3c5ee878d0b02 0x18e43cd40078016 0x5c186839b0e5a) (w 0x904451804c8017 0x26a007c257047e 0x1d7a026c2251552 0x1d1c42687f901de))))) (q (q (q (q (w 0x2bd42de87b50ce2 0x1de00380110026 0x1dc045c5bd0065 0xfa003c569000e) (w 0x4c57a8a5501de 0x16f442681c90b7a 0x16f43a38011000e 0xd5201fc5bd0f6a)) (q (w 0x1c04583351276 0x181a003c03f02f6 0x98a01fcaa11332 0x3bc04086390aea) (w 0x1ed43fc8b150392 0x5600a844680ef 0x2bd442680770e8d 0x4bc00885bd0026))) (q (q (w 0x1ae40384077800e 0x75a038c6791186 0x298444880470786 0x1de2aa80768137) (w 0x2f7201fc301007d 0x2d24385407780ee 0x2bac25b83ad0946 0x29634f867b145e)) (q (w 0x2caa048c1070121 0x203404081d10cf6 0x1fe43e78671105a 0x21343bc884110b6) (w 0x1dc02180110b7a 0x2f745fa80130aaa 0x32c19583488027 0x1de055824f04a6)))) (q (q (q (w 0x4a05dc6510d26 0x23a402740138ad2 0x24bc36d404f980e 0x40c0d580a304ce) (w 0x2c3a051c17b0602 0x55400381450b7a 0x22a003c5990026 0x1e00380130086)) (q (w 0x28a009c2fd03d1 0xc8a045c17b1542 0x2fd2051c215067a 0x2a840814007800e) (w 0x5ec074817b0602 0x1efc4fe8aea817b 0x11844d640bf8f72 0x2ae45ba865a818f))) (q (q (w 0x95c5bf88730cae 0x2fe05f87c88197 0x33632d81570ddd 0xb9a06fc37b0029) (w 0x1ee43e280e10392 0x79a074c72d0f36 0x1baa080cb6f0cb6 0x20406640e981d2)) (q (w 0x194449488db1442 0x1622066c8a904ae 0x301c0ba80db025e 0x20400380dd0022) (w 0x42e00380dd0022 0x43e37782dd0f3d 0x74c55c80a50f69 0x196404087130e52)))))) (q (q (q (q (q (w 0x4043cf41219152 0x194430481210dde 0x16ca066c0cd1152 0x334398873701ea) (w 0x3a445486571186 0x9c1cc80110aaa 0x51408b40cd800e 0x2984251852f1582)) (q (w 0x1efc3cd87b90dd6 0x1c01380110e5a 0x2ae434980f48203 0x301c5c2860903a6) (w 0x240208bc0070022 0x48620785b70186 0xca408482dd15a1 0x1c08b80db0242))) (q (q (w 0x9c008808104ae 0x1caa084c10f000e 0x424090c6e305ba 0xe642aa80cd0202) (w 0x8842f480aa819b 0x182444f8bd10d26 0xb8416c80e10392 0xc343e280e90c5e)) (q (w 0x1e6c3dc86eb0f9e 0x1cb43a887c10f7e 0x1dc42640ab8732 0x2ae40e486f9105e) (w 0x1944040892905ce 0x3a660386090d26 0x1e9437480770f69 0x1a4c04f80e90f4e)))) (q (q (q (w 0x183c30486330ca2 0x1de0408929180e 0x238416088db0175 0x1ed402b8be881d3) (w 0x3362a780cc8203 0x23434f85d51321 0x196c3f787f900f6 0x1dc3f486ef0f3e)) (q (w 0x3a203bc011000e 0x1cac39e87470392 0x1ce437187310e6e 0x1de00880770e4a) (w 0x4416e80df0df1 0x2364b288e7119a 0x1e9437480690f55 0x44603860d011a))) (q (q (w 0x1a5403b810f0242 0xe6405580cd002e 0x115a03bc5550022 0x103c1e587530062) (w 0x170402587bd0b6a 0x1c06e80d10f76 0x1bac18687c50022 0x164008872d0f7e)) (q (w 0xe6403b8555000e 0x1b8438b80ba8097 0xc9c2c380230e2a 0x19444d58349069a) (w 0x183c319809f0c12 0x1c06e80810216 0x83406040238022 0x6d40e18343048a))))) (q (q (q (q (w 0x49c29680c5036e 0x8a046c011000e 0x183c319808d05aa 0x37402c80810216) (w 0x8e2aa8011000e 0x22a42d981510cad 0x1d0202cc0070022 0x37402c809f8a9e)) (q (w 0x27a02cc737000e 0x1c06e8461069e 0x164399409f8022 0x16639b86e3013e) (w 0x95c060820d10e5 0x70c19387410686 0x3142a781b7036a 0x16416a81270a5a))) (q (q (w 0x1c1cc804b0046 0x8e03b85550022 0x7f2025c0790151 0xa8421040598046) (w 0x124203bc1c70b92 0x2e400e813704ee 0x8c00885010102 0x8c5b8405980b2)) (q (w 0x8e011801b00b2 0x39400e842f00a9 0x1fbc067882280ab 0x4a202cc0110e7a) (w 0x2b8c592828b0a62 0x10c2db851903d6 0x27e003840f0046 0x93419b83410141)))) (q (q (q (w 0x1d8c12182b31426 0x183c266863316fa 0x38403d81730d3e 0x440e480070046) (w 0x99c21f82428143 0x2ae1a9824d04da 0x16c409d84d30091 0x1a4c2f880ab05aa)) (q (w 0x9e439b80f50d3e 0x72429d80430e62 0x15542a7802700b2 0x103c011809f0022) (w 0x33c3774049800e 0x12405080ab8dea 0xf4c09781470946 0x46c0ac859107b6))) (q (q (w 0x16404f845908ea 0x1554207853b169e 0x1c2a780270022 0x16c128811c8093) (w 0x45c0d6809b033a 0x38400883f10102 0x30b40c7810c80b7 0xcdc24f832503b2)) (q (w 0x93416a820d0672 0x45c0d68bd10566 0x2b5c0e98ac90102 0x9c00885550086) (w 0x8c2c180490a9e 0x2c7204dc0e1000e 0x8c021809b0af6 0x2244562409b800e))))))))) (q (q (q (q (q (q (q (w 0x38404d84591592 0x1242d980270022 0x12419480070a9e 0x1c01180430202) (w 0x21c402d87f68093 0x1abc27a84e10a12 0x72400380e100f6 0x1f426980ab0022)) (q (w 0x10c2078b4f00b2 0x153c01380110aaa 0x16e02480070046 0x2b245ec82e305cd) (w 0xca400880e103a6 0x10c2aa804900b6 0x73c39b405b8046 0x1b8c398873d0e8a))) (q (q (w 0x153c013855500b6 0x1c0808049000e 0x1302024c0230086 0x1834473846106da) (w 0x37c411405b9812 0x2334473896500b6 0x16e0088c090c1a 0x1a7c4c8806f192d)) (q (w 0x16c3f787e900f6 0x10c00b80070022 0x128c11a409b8046 0x1be437a808109fa) (w 0x4404d86ef0dfa 0x26e0118043002e 0x26c194805b1591 0x16e0118043002e)))) (q (q (q (w 0x28dc39b8a99018d 0x3443d2409b8dc6 0x28843cf86e90f56 0x442a7809b00b6) (w 0x10c0248695002e 0x42024c5550046 0x5345bb405b81be 0x1c2a880270b52)) (q (w 0x26e02480110102 0x5c62983c716ed 0x12402180110136 0x26e07080230aa2) (w 0x4dc04d80490a01 0x1245b8409b8092 0x116404887a2813f 0x19c00b801f00ae))) (q (q (w 0x1d34003801107e2 0x1eb43d7853d0f4a 0x28843cf86e90f6a 0x13bc2a8809f0136) (w 0x8c00880490086 0xd4c137814e803f 0x2b8c18b85b11556 0x1dc20783ff0a36)) (q (w 0x16a409481a10086 0x7c26c80070246 0x19e01180490022 0x4dc5bb842f0981) (w 0x10c03380170082 0x20400f80490046 0x10ac42640418022 0x124020850080cf))))) (q (q (q (q (w 0x15c06880168083 0x10c3d585c70f46 0x1e7c37487ad0f4a 0x7c02180411442) (w 0x12400880070046 0x2032020c04916e2 0x16fc04482e300aa 0x16a42ca813716ee)) (q (w 0x8c00184d9000e 0x10400f80490172 0x22001c0230086 0x84c4c1401f859a) (w 0x12604580bc8083 0x16cc19480691591 0x155434c831100de 0x10c04180070022))) (q (q (w 0xc02f8049072a 0x61409b40238046 0xc0118b7116ee 0x198427e87588007) (w 0x8e06d80950946 0x44c01381eb169e 0xdac23c840f0b6e 0x15600380030022)) (q (w 0x1d0407f886912a1 0x17e07781e3146e 0x2df441382571259 0x1a639b87bf1572) (w 0x1be3dc852f09f9 0x309c49480810cb5 0x96c43c895080ef 0x1d040e581e1108e)))) (q (q (q (w 0x1c3c50287f88117 0x246037889104ae 0x19441f88ab516fd 0x25612b8609016e) (w 0x1fe455a81af012d 0x141c04a8c070eae 0xb5416d82d70b76 0x95c22e845b00ee)) (q (w 0x231a037c06f0122 0x1c1407f8a99096e 0x1862037c06f0e8e 0x29c49681c105ae) (w 0x1db45c688370116 0x1bc3a087c90396 0x1be008800700d2 0x2a412b80791195))) (q (q (w 0x1cdc3a087311532 0x3ac078805f0e5a 0x1c00880ef03c6 0x18c048826880bf) (w 0x4941d98687025e 0x17c034806f08b2 0x5c29180030022 0x81a02fc55500aa)) (q (w 0x1ed43d7879f096e 0x1e9c3cd870b0f4a 0x4402f872b0e9a 0x2c1fe80c280bf) (w 0x2e008830d0f72 0xfc430785ed0acd 0x134065402d805a 0x1b0c2b185d10ba6)))))) (q (q (q (q (q (w 0x1fe4496807b00ea 0x196c3f787eb0eae 0xb5c2dd8507005a 0x95c03b82d505b6) (w 0x1c29180110016 0x1c2026c555002e 0xba031c6ad10ce 0x141c35185bb0376)) (q (w 0x18c5f38b130382 0x1d1c39e873106ee 0x1a402687390e5a 0x4400384890a46) (w 0xbe2aa8055002e 0x18c465804b17cd 0x1cdc3988a9904ae 0x78c07580f10e5a))) (q (q (w 0x148c003802f01de 0x5c2aa80110912 0xb5c152402f80aa 0x2e1417381c10442) (w 0x3bc12d81c517a2 0x1fcc5c688370116 0x1d043e481cb0eda 0x3b2025c011000e)) (q (w 0xbc025404d897a 0x155402a80170a46 0xc02f804d024a 0x1e7c06a80a4805f) (w 0x1e943da87af1442 0x1cac3a687a70f36 0x27ca017c011005e 0xbf42da859d01ee)))) (q (q (q (w 0x1c0018289076e 0x44c5a780d680ab 0x1c001836b081e 0x1abc466801480bf) (w 0x96c03d860d0d1a 0xc343dc87c50736 0x1be07780070022 0xbe02a854f005d)) (q (w 0x16dc28c802303d5 0x103c5a780030022 0x13345be4023800e 0x228446180ff02ea) (w 0x254435786ad0cb2 0x134c07c845706ea 0x128c097807d0ade 0x45402685911342))) (q (q (w 0x2d3c02c802308b2 0x1c207802700d6 0x1554008802f0006 0xb7c4bb8b8480ab) (w 0x2c12b807710da 0x5c00880ef00d2 0x2c03087368017 0x1c02a80170096)) (q (w 0xbc2aa84890a46 0x18b412380168017 0x1e7c3d58a2104ae 0x1e9402b87b30f5e) (w 0x1c008800b0f36 0x2e2a7802f0aaa 0x30a426683470069 0x1f242978aea806b))))) (q (q (q (q (w 0x194434983490f7e 0x39c207845680ab 0x15430488670216 0x70c0a28549064e) (w 0xbbc26385890012 0x149407b891305aa 0x16742a7805d0062 0xbc00580dd0b6a)) (q (w 0x2e00180070aaa 0x232c017c2230d69 0xb40ce88bb102a 0x3bc04083f106ee) (w 0x27c2016c2d704ae 0x182446d8031808a 0x11607780070022 0x175419581f50999))) (q (q (w 0x114328876b16fe 0x1fe4496807b0d3e 0x196c3f787eb0eae 0x95c03b82db005a) (w 0x3bc025806f00d2 0x168c0088523000e 0x117c01a402d802e 0x744083848c806b)) (q (w 0x207c3fc808107e2 0x12e12b88410ef2 0x74c57585d51229 0x95c04083f1020e) (w 0x11e4008804b1592 0x1c0138ac10006 0x2b52025c5b3158a 0x2c2d9804b005a)))) (q (q (q (w 0x17bc018402d8aaa 0x443188635119a 0x362018c0ef000e 0x14c053848f008a) (w 0x5f44238b8d002e 0x216445b8819104e 0x1c3a080270f5e 0x2cc32940458022)) (q (w 0xb7c45481d315ae 0x2b04003801117b2 0xb42aa804515aa 0x3041a1402d8016) (w 0x4cc07d81b7036a 0x4c07980f7016a 0xc00883b705fa 0x4e2aa80070512))) (q (q (w 0x152419e82f3017d 0x2cec295853304fe 0xb5417c82ef0a2a 0x18cc3288693011a) (w 0x42c040860f0c12 0x155406e80030022 0xb42d980070026 0x2b22005c54f0016)) (q (w 0x2b145ec8ad7009e 0x16a009c01701de 0x1abc3468c0711e2 0x1c00880ef00f6) (w 0x239c4b28014805b 0x19ec33a8649002b 0x23ec186839b1656 0x1efc04180210022))))))) (q (q (q (q (q (q (w 0x155404180ef0232 0x3f2022c00b0056 0x2c022804b8a9e 0x18c44668014808b) (w 0x23ec5be837b0486 0x3bc12b80110106 0x61c55c802b0106 0x2c2aa8119008a)) (q (w 0x56005804b0022 0x83457783f5001d 0x4b418f832502ca 0x4409f8111007a) (w 0xc0268125028a 0x3e0038555146e 0xff435f829f0941 0xf616181df0c8a))) (q (q (w 0x9dc0518c5b001d 0x1cf40e48003007a 0x155451b81450022 0x1abc2f88b9a801f) (w 0x58c10f8be70c56 0x36c075809d0152 0x232c03c807f001e 0x148c07e8a9904ae)) (q (w 0x1cb4392808302f6 0xac2aa873d0392 0x62c02681250022 0x3e00180070016) (w 0x1514176856d0775 0x13409288fb001e 0x2c003818b0006 0x542d980150e6e)))) (q (q (q (w 0x134c4338be6801f 0xa442d585170d96 0x90c12785e309ca 0x9dc00881c9000e) (w 0xff42698462807b 0x16ac0fc8be70b16 0x4443f88e712ca 0x164c2d54045800e)) (q (w 0x18f4433827d0d96 0x44054816317ce 0x1e401e404b800e 0x3c402286310096) (w 0x22c416082770162 0x28dc44b813d0a1e 0xcc291848911f6 0x72439687390e4a))) (q (q (w 0xac00385550e7a 0x57c22f80850022 0x1cdc0058083001e 0x3e00a85b3002a) (w 0xc07980f70345 0xb3c0008140802b 0x86c10a8015098e 0xc00382890182)) (q (w 0x6005818b001e 0x71c00b400b83fa 0x42007c0db01de 0x9c2808015819e) (w 0xba015c007081e 0x22ec40a80b705ae 0xfc4603819d0892 0x244280845d0102))))) (q (q (q (q (w 0x95c00e827701de 0x4427785a318a6 0x15445bb802b002e 0x13f406480468057) (w 0x4462985010102 0x1c0a2800f16ee 0x1312007c5510056 0x30dc07189d7079a)) (q (w 0x264001836b081e 0x2b2015c423000e 0xac468846d0a16 0xc1b5811307fe) (w 0x136404c84f10912 0xb4280402b800e 0x3c015801700ce 0x405c80010016))) (q (q (w 0x2c00085a88017 0x2dc2005c00116e2 0x21b44cb400f8002 0x103c12b80db002a) (w 0x1c0088027015e 0x7f400e8b7704ee 0x9dc12b8996802b 0x165400e8c5305be)) (q (w 0x7f400a801701de 0x405c85a90022 0x1cc2ca40158016 0x562a880148057) (w 0xac02780350ff1 0x3bc2ca8b7700ce 0x5c05c801103fa 0x426c80070112)))) (q (q (q (w 0x42d4800b002a 0x400d400b801e 0x4032400b8016 0x329c00e40018016) (w 0xc241808aa11332 0xc00081950b46 0x524165800c8017 0x7a006c001000e)) (q (w 0x2664006856f023e 0x65400380110262 0xa9a007c0030002 0x9401d80390672) (w 0xb2c020800d0126 0x1c082856f0292 0xc00081950086 0x2c09c800e801b))) (q (q (w 0x20c2005c5550022 0x2d2c00b8419005a 0x2a8401f83011332 0x124184805f0b3e) (w 0x40ca800b0086 0x2dac2c840158006 0x8c15b8037022a 0x153c5a780270ade)) (q (w 0x1c010840f00d6 0xc00081950016 0x23c288401b802a 0x147200ec007051a) (w 0xa4105812b074a 0x10c0018011026a 0x2ba456d401f8002 0x7dc004826d003e)))))) (q (q (q (q (w 0x40ca8005006e 0x7400640058006 0x1c3c682cb000a 0x73400140098002) (w 0xc4451400d8002 0x7fc0408a210fde 0xb341a8820d049a 0x1c0fb8005066a)) (q (w 0x10c00181950022 0x3bc027401d8002 0x30d43b18691003f 0x3400e80870e9e) (w 0x402180170022 0x240a48147025e 0x3600580150036 0x724284806309ed))) (q (q (w 0x1cf43a28741146e 0x122439587370e62 0x4021800b0022 0x5c00a8523001a) (w 0x3600080430036 0x181c418801f0db5 0xbfc5448279114a 0x31cc50b801913ba)) (q (w 0x6540058011001a 0x6c00b80150006 0x40a006c0010086 0x40ca813114f6) (w 0x240a280178006 0x3400d800b002a 0x241ca80168013 0x48a004c001001a)))) (q (q (q (w 0xc0088309147a 0x2409c800f0002 0x40018011032a 0x266413540098016) (w 0x6540d58aa10602 0x9aa005c0030002 0x654098899914f6 0x24006c0030002)) (q (w 0x8542a38238801f 0x5bc069800504ce 0x76c156811100da 0xce4342856f01f2) (w 0x1c0358143001e 0x15540058003032a 0x2b5400980010012 0x2400580110b66))) (q (q (w 0xe00080430aaa 0x74c5ec850900a1 0x4021801115ae 0x2044538ac507e2) (w 0x2b242d980830022 0x1554004800b0006 0xc1ca800c8007 0x242d480090002)) (w 0x0 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1.H3 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z896 := (m.upC 17 0 [21, 49] (by decide))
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
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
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
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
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
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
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
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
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
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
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
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2090 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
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
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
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
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2282 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2286 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2295 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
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
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2709 := (m.upC 52 0 [53, 60, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2931 := (m.upC 56 0 [60, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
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
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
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
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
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
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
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
  intro h55 h59 h61 h72 h79 h93 h95 h97 h103 h112 h119 h123 h126
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u18 := Z883
  have u82 := Z884
  have u29 := (R u93 Z1447 93)
  have u34 := Z1712
  have u98 := Z1713
  have u125 := (R u61 Z3124 61)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u31 := (R u63 (R u61 Z3240 61) 63)
  have u128 := (R u127 (R u119 Z3250 119) 127)
  have u111 := (R u127 (R u119 Z3260 119) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2570493 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),Z4117,(R u1 Z12 1),(R u1 Z12 1)⟩,(R u82 Z1007 82),Z2068,Z3439⟩,⟨Z320,Z1265,(R Z2271 u112 112),Z3706⟩,⟨(R Z559 u79 79),Z1433,(R u119 Z2627 119),Z3938⟩,⟨Z781,Z1780,(R (R Z2959 u123 123) u125 125),Z4020⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4134 u112 112),(R u65 Z115 65),(R u65 Z115 65)⟩,(R u18 Z1077 18),(R u34 Z2128 34),Z3500⟩,⟨(R u72 Z402 72),(R u18 Z1305 18),(R (R Z2328 u111 111) u125 125),Z3765⟩,⟨Z607,(R (R (R u93 Z1497 93) u95 95) u125 125),Z2699,Z3959⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z1836 98),(R Z3017 u126 126),Z4039⟩⟩,⟨⟨⟨Z187,(R Z4151 u126 126),Z187,Z187⟩,(R (R Z1153 u31 31) u55 55),(R (R Z2191 u47 47) u59 59),Z3572⟩,⟨(R u65 Z447 65),(R (R Z1366 u31 31) u59 59),(R (R Z2378 u112 112) u126 126),Z3831⟩,⟨(R u93 Z652 93),Z1540,Z2768,(R Z3977 u79 79)⟩,⟨(R u82 (R Z916 u66 66) 82),Z1905,(R u63 (R u61 Z3127 61) 63),Z4071⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z4167 u126 126),(R u65 Z238 65),(R u65 Z238 65)⟩,Z1213,Z2230,Z3637⟩,⟨Z518,Z1402,(R u34 (R u18 Z2557 18) 34),Z3918⟩,⟨Z713,(R u34 (R u1 Z1669 1) 34),(R (R Z2880 u55 55) u64 64),Z3998⟩,⟨Z965,(R (R Z1979 u47 47) u55 55),Z3323,Z4099⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4121,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u82 Z1012 82),Z2091,Z3460⟩,⟨(R u72 Z332 72),(R u93 Z1274 93),Z2276,Z3721⟩,⟨Z587,Z1439,Z2652,Z3943⟩,⟨Z790,Z1799,(R (R Z2964 u123 123) u125 125),(R Z4025 u112 112)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4138 u112 112),(R u65 Z125 65),(R u65 Z125 65)⟩,(R u82 Z1103 82),(R u34 Z2137 34),Z3521⟩,⟨Z406,(R u82 Z1319 82),Z2332,Z3787⟩,⟨Z614,Z1512,(R u61 Z2720 61),(R Z3963 u79 79)⟩,⟨(R u18 Z894 18),(R u98 Z1841 98),(R (R Z3093 u59 59) u64 64),Z4043⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4155,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u119 Z1168 119),Z2198,Z3579⟩,⟨Z455,Z1381,Z2448,Z3854⟩,⟨(R u93 Z664 93),(R (R Z1629 u31 31) u64 64),(R Z2801 u126 126),Z3981⟩,⟨Z935,(R u34 Z1922 34),(R u61 (R Z3149 u29 29) 61),Z4075⟩⟩,⟨⟨Z282,Z1223,Z2236,Z3644⟩,⟨Z525,Z1413,(R u98 (R u82 Z2583 82) 98),Z3923⟩,⟨Z719,(R u98 Z1735 98),Z2897,Z4007⟩,⟨Z970,Z2011,Z3328,(R (R Z4105 u103 103) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4125,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u93 Z1051 93),Z2103,Z3465⟩,⟨(R u72 Z383 72),Z1288,(R u61 Z2295 61),Z3756⟩,⟨Z594,Z1444,Z2670,Z3950⟩,⟨Z815,(R u34 Z1811 34),Z2977,Z4029⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4142,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u82 Z1115 82),(R u98 Z2151 98),Z3539⟩,⟨(R u1 Z420 1),(R u82 Z1328 82),Z2342,Z3794⟩,⟨Z619,Z1516,(R u119 Z2738 119),(R (R Z3969 u79 79) u103 103)⟩,⟨(R u82 Z902 82),Z1877,Z3113,Z4047⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4159,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1186,(R Z2218 u111 111),Z3614⟩,⟨Z486,(R (R Z1392 u95 95) u123 123),(R (R Z2460 u47 47) u64 64),Z3863⟩,⟨Z690,(R Z1653 u95 95),(R u127 (R u119 Z2837 119) 127),Z3987⟩,⟨Z941,(R u98 Z1938 98),(R u61 Z3185 61),(R Z4079 u103 103)⟩⟩,⟨⟨(R Z298 u66 66),(R u72 Z1227 72),Z2252,Z3670⟩,⟨Z532,Z1424,Z2604,Z3929⟩,⟨Z735,(R u98 Z1740 98),(R u61 Z2919 61),Z4011⟩,⟨(R u18 Z981 18),Z2019,Z3339,(R Z4109 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4129,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u93 Z1064 93),(R Z2114 u97 97),Z3491⟩,⟨(R u72 Z395 72),(R u18 Z1297 18),(R (R Z2323 u111 111) u125 125),Z3761⟩,⟨Z600,(R u93 Z1481 93),Z2691,Z3954⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1826 98),Z2995,(R Z4033 u126 126)⟩⟩,⟨⟨⟨(R u72 Z173 72),Z4146,(R u72 Z173 72),(R u72 Z173 72)⟩,Z1126,(R u98 Z2160 98),Z3553⟩,⟨(R u1 Z426 1),Z1337,Z2354,Z3826⟩,⟨Z633,(R u93 Z1529 93),(R Z2751 u125 125),(R Z3973 u79 79)⟩,⟨(R u82 Z909 82),Z1898,(R (R Z3120 u123 123) u128 128),(R Z4067 u103 103)⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4163,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1197,Z2223,Z3619⟩,⟨(R Z510 u66 66),Z1397,(R Z2537 u97 97),Z3872⟩,⟨Z703,(R (R Z1657 u95 95) u128 128),(R u127 (R u119 Z2850 119) 127),(R Z3994 u103 103)⟩,⟨Z952,(R u98 Z1948 98),Z3317,Z4091⟩⟩,⟨⟨Z316,Z1238,Z2259,Z3686⟩,⟨Z547,Z1428,(R (R Z2620 u55 55) u59 59),Z3934⟩,⟨(R (R Z750 u31 31) u47 47),Z1752,Z2946,(R Z4015 u126 126)⟩,⟨(R u82 Z997 82),(R u72 Z2056 72),Z3418,(R (R Z4113 u103 103) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4118,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u82 Z1009 82),Z2077,Z3445⟩,⟨(R Z321 u8 8),(R u93 Z1267 93),(R Z2272 u112 112),Z3708⟩,⟨(R Z560 u79 79),Z1436,(R u119 Z2633 119),(R Z3939 u126 126)⟩,⟨Z783,Z1781,(R (R Z2960 u123 123) u125 125),(R Z4022 u103 103)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4135 u112 112),(R u65 Z116 65),(R u65 Z116 65)⟩,(R u18 Z1081 18),(R u34 Z2131 34),Z3505⟩,⟨(R u72 Z403 72),(R u18 Z1306 18),Z2329,Z3773⟩,⟨Z610,(R (R u93 Z1498 93) u125 125),Z2700,(R Z3960 u126 126)⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z1837 98),Z3071,Z4040⟩⟩,⟨⟨⟨Z194,(R Z4152 u126 126),Z194,Z194⟩,(R (R Z1154 u31 31) u55 55),(R (R Z2193 u47 47) u59 59),Z3575⟩,⟨(R u65 Z449 65),(R (R Z1367 u31 31) u59 59),(R (R Z2379 u112 112) u126 126),Z3832⟩,⟨Z653,(R Z1552 u126 126),Z2782,(R Z3978 u79 79)⟩,⟨Z917,(R u34 Z1910 34),(R u63 (R u61 Z3135 61) 63),Z4072⟩⟩,⟨⟨(R u65 Z239 65),(R u72 Z1214 72),Z2231,Z3639⟩,⟨Z519,Z1404,(R u34 (R u18 Z2560 18) 34),(R Z3919 u79 79)⟩,⟨Z714,(R u34 Z1720 34),(R (R Z2881 u55 55) u64 64),(R Z4000 u112 112)⟩,⟨Z966,(R (R Z1982 u47 47) u55 55),Z3324,(R Z4101 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4122,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1021,Z2093,Z3462⟩,⟨(R (R Z352 u79 79) u103 103),Z1277,(R u61 Z2282 61),Z3722⟩,⟨Z588,Z1440,Z2653,Z3944⟩,⟨Z793,(R u34 Z1800 34),Z2965,Z4026⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4139 u112 112),(R u65 Z126 65),(R u65 Z126 65)⟩,(R u82 Z1107 82),Z2140,Z3524⟩,⟨(R u1 Z411 1),(R u82 Z1322 82),Z2333,Z3789⟩,⟨Z616,Z1513,(R u119 Z2727 119),(R Z3964 u79 79)⟩,⟨(R u18 Z896 18),Z1850,(R (R Z3094 u59 59) u64 64),Z4044⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4156,(R u1 Z211 1),(R u1 Z211 1)⟩,(R Z1176 u95 95),Z2200,Z3587⟩,⟨Z471,(R Z1388 u95 95),(R (R Z2456 u47 47) u64 64),Z3858⟩,⟨(R Z666 u79 79),(R (R Z1630 u31 31) u64 64),(R Z2804 u126 126),Z3982⟩,⟨Z936,(R u98 Z1932 98),(R u61 Z3182 61),Z4076⟩⟩,⟨⟨(R u72 Z287 72),(R u72 Z1224 72),Z2240,Z3651⟩,⟨Z528,Z1420,(R u98 (R u82 Z2586 82) 98),Z3925⟩,⟨Z720,(R u98 Z1736 98),(R Z2911 u128 128),Z4008⟩,⟨(R u18 Z971 18),Z2013,Z3333,(R Z4106 u103 103)⟩⟩⟩,⟨⟨⟨⟨Z88,Z4126,Z88,Z88⟩,(R u93 Z1057 93),Z2106,Z3467⟩,⟨(R u72 Z385 72),(R u18 Z1290 18),(R u61 Z2296 61),Z3758⟩,⟨Z595,Z1446,Z2671,Z3951⟩,⟨(R u72 Z817 72),(R u34 Z1812 34),Z2978,Z4030⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4143,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u82 Z1119 82),(R u98 Z2154 98),Z3540⟩,⟨(R u1 Z421 1),(R u82 Z1329 82),Z2343,Z3799⟩,⟨Z620,(R Z1525 u29 29),(R u119 Z2739 119),(R Z3970 u79 79)⟩,⟨(R u82 Z903 82),Z1886,Z3117,Z4048⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4160,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1187,(R (R Z2219 u111 111) u123 123),Z3616⟩,⟨Z497,(R (R Z1393 u95 95) u123 123),Z2488,Z3864⟩,⟨Z694,(R (R Z1654 u95 95) u128 128),(R u127 (R u119 Z2841 119) 127),Z3988⟩,⟨Z948,(R u98 Z1942 98),(R u61 Z3186 61),Z4081⟩⟩,⟨⟨Z300,(R u72 Z1228 72),Z2253,Z3680⟩,⟨Z541,Z1425,(R (R Z2615 u55 55) u59 59),Z3930⟩,⟨(R (R Z747 u31 31) u47 47),(R u98 (R (R Z1745 u66 66) u97 97) 98),(R u61 Z2930 61),Z4012⟩,⟨(R u18 Z982 18),Z2025,Z3341,(R Z4110 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4130,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u93 Z1069 93),(R Z2115 u97 97),Z3493⟩,⟨(R u72 Z399 72),(R u18 Z1299 18),(R (R Z2325 u111 111) u125 125),Z3762⟩,⟨Z601,(R u93 Z1490 93),Z2693,Z3956⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1827 98),(R Z3012 u126 126),Z4035⟩⟩,⟨⟨⟨(R u72 Z184 72),Z4147,(R u72 Z184 72),(R u72 Z184 72)⟩,Z1129,(R u98 Z2161 98),Z3559⟩,⟨(R u65 Z440 65),Z1341,Z2362,Z3827⟩,⟨(R Z643 u29 29),(R u93 Z1532 93),Z2753,(R Z3974 u79 79)⟩,⟨(R u82 Z910 82),(R (R Z1900 u97 97) u103 103),(R (R Z3122 u123 123) u128 128),Z4068⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z4164 u126 126),(R u65 Z232 65),(R u65 Z232 65)⟩,Z1200,Z2224,Z3620⟩,⟨Z512,Z1399,(R Z2538 u97 97),Z3874⟩,⟨Z705,(R u34 (R u1 Z1663 1) 34),(R u119 (R Z2855 u103 103) 119),Z3995⟩,⟨Z960,(R u98 Z1949 98),Z3318,Z4093⟩⟩,⟨⟨Z317,Z1251,Z2265,Z3688⟩,⟨Z548,Z1429,(R u119 Z2621 119),Z3935⟩,⟨Z777,Z1763,Z2947,(R Z4016 u126 126)⟩,⟨(R u82 Z998 82),(R (R Z2058 u103 103) u112 112),Z3432,Z4114⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4119,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u82 Z1010 82),Z2089,Z3452⟩,⟨(R Z323 u8 8),(R u93 Z1268 93),(R Z2274 u112 112),Z3716⟩,⟨(R Z564 u79 79),Z1437,(R Z2644 u123 123),(R Z3940 u79 79)⟩,⟨Z784,Z1792,(R (R Z2961 u123 123) u125 125),Z4023⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4136 u112 112),(R u65 Z117 65),(R u65 Z117 65)⟩,(R u18 Z1083 18),(R u34 Z2134 34),Z3506⟩,⟨(R u72 Z404 72),Z1311,Z2330,Z3774⟩,⟨Z612,(R (R (R u93 Z1499 93) u95 95) u125 125),(R u61 Z2708 61),(R Z3961 u79 79)⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z1839 98),Z3091,(R Z4041 u112 112)⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4153,(R u1 Z205 1),(R u1 Z205 1)⟩,(R (R Z1155 u31 31) u55 55),(R (R Z2195 u47 47) u59 59),Z3577⟩,⟨(R u65 Z450 65),Z1369,(R (R Z2381 u112 112) u126 126),Z3847⟩,⟨(R u93 Z654 93),Z1606,Z2783,(R Z3979 u79 79)⟩,⟨Z922,(R u34 Z1916 34),(R u63 (R u61 Z3136 61) 63),Z4073⟩⟩,⟨⟨(R u72 Z275 72),(R u72 Z1216 72),Z2233,Z3641⟩,⟨Z522,Z1406,(R u34 (R u18 Z2561 18) 34),Z3921⟩,⟨Z716,(R u34 Z1723 34),(R (R Z2883 u55 55) u64 64),Z4004⟩,⟨Z967,(R (R Z1983 u47 47) u55 55),Z3325,(R Z4103 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4123 u126 126),(R u65 Z29 65),(R u65 Z29 65)⟩,Z1023,Z2096,Z3463⟩,⟨(R u72 Z380 72),(R u93 Z1280 93),(R u61 Z2284 61),Z3724⟩,⟨Z590,Z1441,Z2654,Z3946⟩,⟨Z796,(R u34 Z1802 34),Z2966,Z4027⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4140 u112 112) u126 126),(R u65 Z127 65),(R u65 Z127 65)⟩,(R u82 Z1108 82),(R u98 Z2145 98),Z3525⟩,⟨(R u1 Z414 1),(R u82 Z1323 82),Z2339,Z3791⟩,⟨Z617,Z1514,(R u119 Z2729 119),(R Z3966 u79 79)⟩,⟨(R u18 (R Z900 u2 2) 18),Z1852,(R (R Z3096 u59 59) u64 64),Z4045⟩⟩,⟨⟨⟨(R u1 Z212 1),(R Z4157 u126 126),(R u1 Z212 1),(R u1 Z212 1)⟩,Z1182,Z2205,Z3602⟩,⟨Z472,(R (R Z1389 u95 95) u123 123),(R (R Z2458 u47 47) u64 64),Z3860⟩,⟨Z671,(R (R Z1631 u31 31) u64 64),(R Z2805 u126 126),Z3983⟩,⟨Z938,(R u98 Z1936 98),(R u61 Z3183 61),Z4077⟩⟩,⟨⟨(R u72 Z288 72),(R u72 Z1225 72),Z2241,Z3661⟩,⟨Z529,Z1421,(R u98 (R u82 Z2587 82) 98),Z3926⟩,⟨Z721,(R u98 Z1737 98),Z2912,Z4009⟩,⟨(R u18 Z972 18),Z2014,Z3335,(R Z4107 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z4127,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u93 Z1058 93),Z2109,Z3488⟩,⟨(R u72 Z389 72),(R u18 Z1293 18),Z2309,Z3759⟩,⟨Z598,(R u93 Z1478 93),Z2678,(R Z3952 u112 112)⟩,⟨(R u72 Z820 72),(R u34 Z1813 34),Z2990,Z4031⟩⟩,⟨⟨⟨Z139,Z4144,Z139,Z139⟩,(R u82 Z1120 82),(R u98 Z2157 98),Z3542⟩,⟨(R u1 Z423 1),(R u82 Z1331 82),Z2344,Z3800⟩,⟨Z622,(R u93 Z1527 93),(R u119 Z2742 119),(R Z3971 u79 79)⟩,⟨(R u82 Z906 82),Z1887,(R (R Z3118 u123 123) u128 128),(R Z4049 u126 126)⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z4161 u126 126),(R u65 Z226 65),(R u65 Z226 65)⟩,Z1189,(R (R Z2221 u111 111) u123 123),Z3617⟩,⟨Z498,Z1394,Z2513,Z3866⟩,⟨Z700,(R (R Z1655 u95 95) u128 128),(R u127 (R u119 Z2843 119) 127),Z3991⟩,⟨Z949,(R u98 Z1943 98),(R u61 Z3187 61),Z4083⟩⟩,⟨⟨Z314,Z1230,Z2257,Z3683⟩,⟨Z542,Z1426,(R (R Z2616 u55 55) u59 59),(R Z3931 u112 112)⟩,⟨(R (R Z748 u31 31) u47 47),Z1746,(R u61 Z2931 61),Z4013⟩,⟨(R u18 Z983 18),Z2028,Z3385,(R Z4111 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4131,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1072,(R u34 Z2122 34),Z3495⟩,⟨(R u72 Z400 72),(R u18 Z1302 18),(R (R Z2326 u111 111) u125 125),Z3763⟩,⟨Z605,(R (R (R u93 Z1495 93) u95 95) u125 125),Z2694,Z3957⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1828 98),(R Z3013 u126 126),Z4036⟩⟩,⟨⟨⟨(R u72 Z185 72),Z4148,(R u72 Z185 72),(R u72 Z185 72)⟩,Z1135,Z2166,Z3560⟩,⟨(R u65 Z443 65),(R (R Z1363 u31 31) u59 59),Z2364,Z3829⟩,⟨(R u93 Z650 93),(R u93 Z1534 93),Z2755,(R Z3975 u79 79)⟩,⟨(R u82 Z912 82),(R (R Z1901 u97 97) u103 103),(R u63 (R u61 Z3125 61) 63),Z4069⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4165,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1210,Z2228,Z3632⟩,⟨Z513,Z1400,(R Z2539 u97 97),Z3875⟩,⟨Z707,(R u34 (R u1 Z1666 1) 34),Z2872,Z3996⟩,⟨Z961,(R u98 Z1950 98),Z3319,Z4095⟩⟩,⟨⟨Z318,(R Z1260 u29 29),Z2269,Z3703⟩,⟨Z554,Z1430,Z2623,Z3936⟩,⟨Z778,Z1769,Z2948,Z4017⟩,⟨(R u82 Z999 82),Z2064,Z3434,(R Z4115 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4120,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u82 Z1011 82),Z2090,Z3458⟩,⟨(R u72 Z329 72),(R u93 Z1273 93),(R Z2275 u112 112),Z3719⟩,⟨Z565,Z1438,Z2647,Z3942⟩,⟨Z787,(R (R Z1795 u97 97) u103 103),(R Z2963 u125 125),Z4024⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4137 u112 112),(R u65 Z118 65),(R u65 Z118 65)⟩,(R u18 Z1087 18),(R u34 Z2135 34),Z3517⟩,⟨(R u72 Z405 72),(R u82 Z1316 82),Z2331,Z3784⟩,⟨Z613,Z1500,(R u61 Z2709 61),(R Z3962 u79 79)⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z1840 98),(R (R Z3092 u59 59) u64 64),Z4042⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4154,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1156,(R (R Z2196 u47 47) u59 59),Z3578⟩,⟨(R u65 Z452 65),Z1370,Z2446,Z3848⟩,⟨(R u93 Z663 93),(R (R Z1628 u31 31) u64 64),Z2789,(R (R Z3980 u79 79) u126 126)⟩,⟨Z924,(R u34 Z1917 34),(R u63 (R u61 Z3138 61) 63),Z4074⟩⟩,⟨⟨Z281,(R u72 Z1222 72),Z2235,Z3642⟩,⟨Z524,Z1411,(R u98 (R u82 Z2577 82) 98),Z3922⟩,⟨Z718,(R u34 (R Z1729 u2 2) 34),(R (R Z2884 u55 55) u64 64),Z4006⟩,⟨Z969,(R (R Z1984 u47 47) u55 55),Z3327,(R Z4104 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4124 u112 112),(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z1048 u29 29),Z2102,Z3464⟩,⟨(R u72 Z382 72),Z1285,(R u61 Z2286 61),Z3745⟩,⟨Z593,Z1442,Z2656,(R Z3949 u103 103)⟩,⟨(R u72 Z814 72),(R u34 Z1803 34),Z2968,Z4028⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4141,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u82 Z1113 82),(R u98 Z2148 98),Z3536⟩,⟨(R u1 Z417 1),(R u82 Z1325 82),Z2341,Z3792⟩,⟨Z618,Z1515,Z2736,(R Z3967 u79 79)⟩,⟨(R u82 Z901 82),Z1867,Z3111,Z4046⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4158,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1184,(R (R Z2217 u111 111) u123 123),Z3613⟩,⟨(R Z484 u2 2),(R (R Z1390 u95 95) u123 123),(R (R Z2459 u47 47) u64 64),Z3861⟩,⟨Z678,Z1643,(R u127 (R u119 Z2834 119) 127),Z3984⟩,⟨Z940,(R u98 Z1937 98),(R u61 Z3184 61),(R Z4078 u126 126)⟩⟩,⟨⟨Z293,Z1226,Z2242,Z3665⟩,⟨Z531,Z1423,Z2594,(R Z3928 u103 103)⟩,⟨Z723,(R u98 Z1739 98),(R u61 Z2917 61),Z4010⟩,⟨(R u18 Z973 18),Z2016,Z3337,(R Z4108 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4128,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u93 Z1063 93),(R Z2112 u97 97),Z3489⟩,⟨(R u72 Z391 72),(R u18 Z1296 18),Z2320,Z3760⟩,⟨Z599,(R u93 Z1479 93),Z2682,Z3953⟩,⟨(R (R Z826 u79 79) u112 112),(R u34 Z1815 34),Z2994,Z4032⟩⟩,⟨⟨⟨(R u72 Z172 72),Z4145,(R u72 Z172 72),(R u72 Z172 72)⟩,(R u82 Z1121 82),(R u98 Z2158 98),Z3543⟩,⟨(R u1 Z424 1),(R u82 Z1332 82),Z2345,Z3823⟩,⟨Z631,(R u93 Z1528 93),Z2745,(R (R Z3972 u79 79) u112 112)⟩,⟨(R u82 Z907 82),Z1888,(R (R Z3119 u123 123) u128 128),Z4065⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4162,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1191,(R (R Z2222 u111 111) u123 123),Z3618⟩,⟨(R Z509 u66 66),Z1395,Z2525,Z3868⟩,⟨Z702,(R (R Z1656 u95 95) u128 128),(R u127 (R u119 Z2847 119) 127),(R Z3993 u103 103)⟩,⟨Z951,(R u98 Z1944 98),(R Z3203 u64 64),(R Z4085 u112 112)⟩⟩,⟨⟨Z315,Z1235,Z2258,Z3684⟩,⟨Z546,Z1427,(R (R Z2619 u55 55) u59 59),Z3933⟩,⟨(R (R Z749 u31 31) u47 47),Z1751,Z2932,Z4014⟩,⟨(R u18 Z985 18),(R u72 Z2053 72),Z3388,(R Z4112 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),(R Z4132 u126 126),(R u1 Z103 1),(R u1 Z103 1)⟩,Z1076,(R u34 Z2125 34),Z3496⟩,⟨(R u72 Z401 72),(R u18 Z1303 18),(R Z2327 u125 125),Z3764⟩,⟨Z606,(R (R (R u93 Z1496 93) u95 95) u125 125),Z2696,Z3958⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1829 98),(R Z3016 u126 126),(R Z4038 u103 103)⟩⟩,⟨⟨⟨(R u72 Z186 72),Z4150,(R u72 Z186 72),(R u72 Z186 72)⟩,(R (R Z1151 u31 31) u55 55),Z2170,Z3566⟩,⟨(R u65 Z446 65),(R (R Z1364 u31 31) u59 59),(R (R Z2376 u112 112) u126 126),Z3830⟩,⟨Z651,Z1538,Z2767,(R Z3976 u79 79)⟩,⟨(R u82 Z914 82),(R (R Z1904 u97 97) u103 103),(R u63 (R u61 Z3126 61) 63),(R Z4070 u112 112)⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z4166 u126 126),(R u65 Z237 65),(R u65 Z237 65)⟩,(R u72 Z1211 72),Z2229,Z3635⟩,⟨Z517,Z1401,(R u34 (R u18 Z2551 18) 34),Z3881⟩,⟨Z711,(R u34 (R u1 Z1668 1) 34),Z2875,Z3997⟩,⟨Z963,Z1955,Z3321,Z4097⟩⟩,⟨⟨Z319,(R u93 Z1262 93),(R Z2270 u112 112),Z3704⟩,⟨Z558,Z1432,(R u119 Z2626 119),Z3937⟩,⟨Z780,Z1770,Z2958,Z4019⟩,⟨(R u82 Z1000 82),Z2065,Z3437,Z4116⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
