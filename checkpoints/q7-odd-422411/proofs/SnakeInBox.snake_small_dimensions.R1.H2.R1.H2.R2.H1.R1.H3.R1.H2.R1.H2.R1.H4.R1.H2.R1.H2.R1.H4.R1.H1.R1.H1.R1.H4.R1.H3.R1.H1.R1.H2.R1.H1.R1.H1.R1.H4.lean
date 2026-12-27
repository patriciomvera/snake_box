import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s1871702 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 1558296054712582170) (lf 141838208024582) (lf 141838208024582)) (node (lf 1302559) (lf 2039929) (lf 1302559) (lf 1302559)) (node (lf 1499191) (lf 3375473) (lf 1499191) (lf 1499191)) (node (lf 1035945575865442438) (lf 136351119769646) (lf 1035945575865442438) (lf 1035945575865442438))) (node (node (lf 13624500363) (lf 1585320401323098144) (lf 13624500363) (lf 13624500363)) (node (lf 106113677910161) (lf 1974497) (lf 106113677910161) (lf 106113677910161)) (node (lf 846779546229620890) (lf 85771570872336) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 7315496973) (lf 123158187999296) (lf 7315496973) (lf 7315496973))) (node (node (lf 14429905049) (lf 62129454243881) (lf 14429905049) (lf 14429905049)) (node (lf 102266125508746) (lf 3178789) (lf 102266125508746) (lf 102266125508746)) (node (lf 139100906021021) (lf 95667712540696) (lf 139100906021021) (lf 139100906021021)) (node (lf 8855446076609906966672) (lf 1753174) (lf 8855446076609906966672) (lf 8855446076609906966672))) (node (node (lf 87421711769739) (lf 64329148555347) (lf 87421711769739) (lf 87421711769739)) (node (lf 106114751783081) (lf 3473751) (lf 106114751783081) (lf 106114751783081)) (node (lf 12953526449) (lf 138548935098396) (lf 12953526449) (lf 12953526449)) (node (lf 16443416787) (lf 136354475212896) (lf 16443416787) (lf 16443416787)))) (node (node (node (lf 4764852231) (lf 1810525) (lf 4764852231) (lf 4764852231)) (node (lf 53330676293663) (lf 1121530463204868280) (lf 53330676293663) (lf 53330676293663)) (node (lf 101167352135846) (lf 3359091) (lf 101167352135846) (lf 101167352135846)) (node (lf 14027399367) (lf 117660227125306) (lf 14027399367) (lf 14027399367))) (node (node (lf 114910844690577) (lf 1013430876934635680) (lf 114910844690577) (lf 114910844690577)) (node (lf 160532187676712) (lf 3162371) (lf 160532187676712) (lf 160532187676712)) (node (lf 102816283967642) (lf 105562780467216) (lf 102816283967642) (lf 102816283967642)) (node (lf 1504246261309063182) (lf 133053792796736) (lf 1504246261309063182) (lf 1504246261309063182))) (node (node (lf 14429708423) (lf 1117024664621465768) (lf 14429708423) (lf 14429708423)) (node (lf 12685025453) (lf 3211569) (lf 12685025453) (lf 12685025453)) (node (lf 532527) (lf 123155503644696) (lf 532527) (lf 532527)) (node (lf 50033483997203) (lf 138552827412566) (lf 50033483997203) (lf 50033483997203))) (node (node (lf 102814874558603) (lf 134156727763122) (lf 102814874558603) (lf 102814874558603)) (node (lf 132504104607919) (lf 3375457) (lf 132504104607919) (lf 132504104607919)) (node (lf 1679561) (lf 1294366) (lf 1679561) (lf 1679561)) (node (lf 188022394642502) (lf 133056342933606) (lf 188022394642502) (lf 188022394642502)))) (node (node (node (lf 22541666230281) (lf 53332555767837) (lf 22541666230281) (lf 22541666230281)) (node (lf 53330676293661) (lf 1711436585126035516) (lf 53330676293661) (lf 53330676293661)) (node (lf 66524279136281) (lf 3449251) (lf 66524279136281) (lf 66524279136281)) (node (lf 14564270217) (lf 1523770) (lf 14564270217) (lf 14564270217))) (node (node (lf 1466515) (lf 1884387) (lf 1466515) (lf 1466515)) (node (lf 100617059360903) (lf 3293443) (lf 100617059360903) (lf 100617059360903)) (node (lf 68723839311901) (lf 123154966773776) (lf 68723839311901) (lf 68723839311901)) (node (lf 13893189830) (lf 126457662455886) (lf 13893189830) (lf 13893189830))) (node (node (lf 10330573028833030774792) (lf 68727060930605) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 11812593830) (lf 3547567) (lf 11812593830) (lf 11812593830)) (node (lf 483359) (lf 136349643374616) (lf 483359) (lf 483359)) (node (lf 63228026183699) (lf 131956025983066) (lf 63228026183699) (lf 63228026183699))) (node (node (lf 120407194820747) (lf 68727597867123) (lf 120407194820747) (lf 120407194820747)) (node (lf 102816619602099) (lf 3490145) (lf 102816619602099) (lf 102816619602099)) (node (lf 47834058006599) (lf 113261375242286) (lf 47834058006599) (lf 47834058006599)) (node (lf 66526426882073) (lf 1982578) (lf 66526426882073) (lf 66526426882073)))) (node (node (node (lf 1138699) (lf 139103053766861) (lf 1138699) (lf 1138699)) (node (lf 53330676293649) (lf 2072801) (lf 53330676293649) (lf 53330676293649)) (node (lf 94298575369917379513745432) (lf 3391869) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 50033081278475) (lf 138550948364346) (lf 50033081278475) (lf 50033081278475))) (node (node (lf 46731190542357) (lf 127558852821158) (lf 46731190542357) (lf 46731190542357)) (node (lf 11879653543) (lf 3383707) (lf 11879653543) (lf 11879653543)) (node (lf 106115557187757) (lf 133050571571216) (lf 106115557187757) (lf 106115557187757)) (node (lf 62127843434513) (lf 136353267253326) (lf 62127843434513) (lf 62127843434513))) (node (node (lf 32437539397651) (lf 1657386792527724592) (lf 32437539397651) (lf 32437539397651)) (node (lf 91880723694654925561987088) (lf 3359055) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 4362575929) (lf 123155772080156) (lf 4362575929) (lf 4362575929)) (node (lf 981902380739747986) (lf 126458870415456) (lf 981902380739747986) (lf 981902380739747986))) (node (node (lf 33537051025429) (lf 68727329169461) (lf 33537051025429) (lf 33537051025429)) (node (lf 7852204085) (lf 3342691) (lf 7852204085) (lf 7852204085)) (node (lf 47834057990151) (lf 126455514972206) (lf 47834057990151) (lf 47834057990151)) (lf 9150593986187843141784)))) (node (node (node (node (lf 1138823) (lf 120960977617050) (lf 1138823) (lf 1138823)) (node (lf 10805829787) (lf 1693419988130267224) (lf 10805829787) (lf 10805829787)) (node (lf 3825655859) (lf 3441009) (lf 3825655859) (lf 3825655859)) (node (lf 7047028807) (lf 1490998) (lf 7047028807) (lf 7047028807))) (node (node (lf 43431850270727) (lf 1585320401323032608) (lf 43431850270727) (lf 43431850270727)) (node (lf 123705863954577) (lf 1974465) (lf 123705863954577) (lf 123705863954577)) (node (lf 103366643826858) (lf 86871082516496) (lf 103366643826858) (lf 103366643826858)) (node (lf 14027432139) (lf 126456722931776) (lf 14027432139) (lf 14027432139))) (node (node (lf 12282224787) (lf 66528037642313) (lf 12282224787) (lf 12282224787)) (node (lf 7315267629) (lf 3195173) (lf 7315267629) (lf 7315267629)) (node (lf 9298023808193998979228) (lf 102264782405656) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 8855446076609906933904) (lf 131955757547606) (lf 8855446076609906933904) (lf 8855446076609906933904))) (node (node (lf 102815008792731) (lf 1666395641519816786) (lf 102815008792731) (lf 102815008792731)) (node (lf 97318524493969) (lf 3359067) (lf 97318524493969) (lf 97318524493969)) (node (lf 12953460897) (lf 95668115193886) (lf 12953460897) (lf 12953460897)) (node (lf 1761367) (lf 138553498501216) (lf 1761367) (lf 1761367)))) (node (node (node (lf 1368199) (lf 68725987057755) (lf 1368199) (lf 1368199)) (node (lf 18143888220177) (lf 2072701) (lf 18143888220177) (lf 18143888220177)) (node (lf 1515577) (lf 3342709) (lf 1515577) (lf 1515577)) (node (lf 14564270279) (lf 119859250413626) (lf 14564270279) (lf 14564270279))) (node (node (lf 936836693155217544) (lf 1859683) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 12081004712) (lf 3187075) (lf 12081004712) (lf 12081004712)) (node (lf 35738222026781) (lf 113259361976336) (lf 35738222026781) (lf 35738222026781)) (node (lf 1504246261309030414) (lf 136352327729216) (lf 1504246261309030414) (lf 1504246261309030414))) (node (node (lf 14429905055) (lf 1080992019110232232) (lf 14429905055) (lf 14429905055)) (node (lf 97318524510375) (lf 3162419) (lf 97318524510375) (lf 97318524510375)) (node (lf 532511) (lf 126454038577176) (lf 532511) (lf 532511)) (node (lf 63227623530515) (lf 123159932829786) (lf 63227623530515) (lf 63227623530515))) (node (node (lf 102815008776339) (lf 1099011914909499570) (lf 102815008776339) (lf 102815008776339)) (node (lf 132503030849681) (lf 3408225) (lf 132503030849681) (lf 132503030849681)) (node (lf 1745097) (lf 136350046027806) (lf 1745097) (lf 1745097)) (node (lf 188022327492678) (lf 136354877866086) (lf 188022327492678) (lf 188022327492678)))) (node (node (node (lf 40133852274697) (lf 53332555702301) (lf 40133852274697) (lf 40133852274697)) (node (lf 35736342700049) (lf 139104664395965) (lf 35736342700049) (lf 35736342700049)) (node (lf 66524279119897) (lf 3506553) (lf 66524279119897) (lf 66524279119897)) (node (lf 8560262142083443769480) (lf 131953878499386) (lf 8560262142083443769480) (lf 8560262142083443769480))) (node (node (lf 14161240211) (lf 1982691) (lf 14161240211) (lf 14161240211)) (node (lf 127005875364007) (lf 3326211) (lf 127005875364007) (lf 127005875364007)) (node (lf 68723570810909) (lf 126453501706256) (lf 68723570810909) (lf 68723570810909)) (node (lf 1712209) (lf 1687630) (lf 1712209) (lf 1712209))) (node (node (lf 84628054252200188107194376) (lf 1974385) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 11745444006) (lf 3178821) (lf 11745444006) (lf 11745444006)) (node (lf 450607) (lf 105563585773596) (lf 450607) (lf 450607)) (node (lf 133605361361107) (lf 133055537627226) (lf 133605361361107) (lf 133605361361107))) (node (node (lf 120409073901723) (lf 66528306159701) (lf 120409073901723) (lf 120409073901723)) (node (lf 133602945179827) (lf 3514795) (lf 133602945179827) (lf 133602945179827)) (node (lf 56630151028807) (lf 117659421818926) (lf 56630151028807) (lf 56630151028807)) (node (lf 53332287234073) (lf 2031736) (lf 53332287234073) (lf 53332287234073)))) (node (node (node (lf 10403029131) (lf 9298154428528259072156) (lf 10403029131) (lf 10403029131)) (node (lf 88521357631633) (lf 2072769) (lf 88521357631633) (lf 88521357631633)) (node (lf 106115288719541) (lf 3416479) (lf 106115288719541) (lf 106115288719541)) (node (lf 120410282221707) (lf 113262583201856) (lf 120410282221707) (lf 120410282221707))) (node (node (lf 10671562899) (lf 127008761233574) (lf 10671562899) (lf 10671562899)) (node (lf 102816082665643) (lf 3522833) (lf 102816082665643) (lf 102816082665643)) (node (lf 103916399665309) (lf 138548129792016) (lf 103916399665309) (lf 103916399665309)) (node (lf 53331750363153) (lf 138552290541646) (lf 53331750363153) (lf 53331750363153))) (node (node (lf 50029725442067) (lf 1657386792259289136) (lf 50029725442067) (lf 50029725442067)) (node (lf 106114751783085) (lf 3359063) (lf 106114751783085) (lf 106114751783085)) (node (lf 106115557105825) (lf 126454307012636) (lf 106115557105825) (lf 106115557105825)) (node (lf 1089988771796639890) (lf 1835104) (lf 1089988771796639890) (lf 1089988771796639890))) (node (node (lf 85835946946058649289785356) (lf 13724918087124272185396) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 12685058227) (lf 3359079) (lf 12685058227) (lf 12685058227)) (node (lf 56630151012359) (lf 1425454) (lf 56630151012359) (lf 56630151012359)) (lf 1794139)))) (node (node (node (node (lf 1204363) (lf 120960977551514) (lf 1204363) (lf 1204363)) (node (lf 10738720922) (lf 1693419988130136120) (lf 10738720922) (lf 10738720922)) (node (lf 12416639143) (lf 3457393) (lf 12416639143) (lf 12416639143)) (node (lf 7047028745) (lf 105565599039546) (lf 7047028745) (lf 7047028745))) (node (node (lf 43433863553039) (lf 1585320401054597152) (lf 43433863553039) (lf 43433863553039)) (node (lf 123708011454623) (lf 1843393) (lf 123708011454623) (lf 123708011454623)) (node (lf 103366643826842) (lf 95667175669776) (lf 103366643826842) (lf 103366643826842)) (node (lf 1695823) (lf 1572928) (lf 1695823) (lf 1695823))) (node (node (lf 14429905043) (lf 66528037642281) (lf 14429905043) (lf 14429905043)) (node (lf 7315365933) (lf 3309861) (lf 7315365933) (lf 7315365933)) (node (lf 532539) (lf 105563317338136) (lf 532539) (lf 532539)) (node (lf 1728595) (lf 133055269191766) (lf 1728595) (lf 1728595))) (node (node (lf 102814874558611) (lf 1666395641519816754) (lf 102814874558611) (lf 102814874558611)) (node (lf 132503030849705) (lf 3391835) (lf 132503030849705) (lf 132503030849705)) (node (lf 869298094524989600) (lf 105563719991326) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 1540279456911474758) (lf 1884262) (lf 1540279456911474758) (lf 1540279456911474758)))) (node (node (node (lf 1630343) (lf 53332555816989) (lf 1630343) (lf 1630343)) (node (lf 53328528777241) (lf 1711436585663037532) (lf 53328528777241) (lf 53328528777241)) (node (lf 31339772813337) (lf 3375481) (lf 31339772813337) (lf 31339772813337)) (node (lf 15638012103) (lf 123157785346106) (lf 15638012103) (lf 15638012103))) (node (node (lf 5570256915) (lf 23757373539) (lf 5570256915) (lf 5570256915)) (node (lf 1368103) (lf 3195139) (lf 1368103) (lf 1368103)) (node (lf 68723839311931) (lf 117657408552976) (lf 68723839311931) (lf 68723839311931)) (node (lf 13960339658) (lf 117661569302606) (lf 13960339658) (lf 13960339658))) (node (node (lf 10330573015638421438472) (lf 1117024664621220008) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 96768768688294) (lf 3211577) (lf 96768768688294) (lf 96768768688294)) (node (lf 483383) (lf 1245208) (lf 483383) (lf 483383)) (node (lf 63228026216531) (lf 126458467762266) (lf 63228026216531) (lf 63228026216531))) (node (node (lf 120407194820755) (lf 133605831098546) (lf 120407194820755) (lf 120407194820755)) (node (lf 8855301943827363070096) (lf 3440993) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 14228750536) (lf 102266258800686) (lf 14228750536) (lf 14228750536)) (node (lf 66526963769431) (lf 138553901154406) (lf 66526963769431) (lf 66526963769431)))) (node (node (node (lf 756688309946753158) (lf 68725987057693) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 53328528744465) (lf 2072825) (lf 53328528744465) (lf 53328528744465)) (node (lf 66524816023577) (lf 3187075) (lf 66524816023577) (lf 66524816023577)) (node (lf 1663051) (lf 133053390143546) (lf 1663051) (lf 1663051))) (node (node (lf 15944596496403) (lf 1612345848116297766) (lf 15944596496403) (lf 15944596496403)) (node (lf 3825606697) (lf 3350935) (lf 3825606697) (lf 3825606697)) (node (lf 68723570745373) (lf 1179664) (lf 68723570745373) (lf 68723570745373)) (node (lf 62128917192783) (lf 131955220676686) (lf 62128917192783) (lf 62128917192783))) (node (node (lf 1269787) (lf 62129722695729) (lf 1269787) (lf 1269787)) (node (lf 1450033) (lf 3342661) (lf 1450033) (lf 1450033)) (node (lf 450591) (lf 113260167282716) (lf 450591) (lf 450591)) (node (lf 133605361377491) (lf 136354072559706) (lf 133605361377491) (lf 133605361377491))) (node (node (lf 120409073868947) (lf 68727597867093) (lf 120409073868947) (lf 120409073868947)) (node (lf 102816619585683) (lf 3539297) (lf 102816619585683) (lf 102816619585683)) (node (lf 56630687899719) (lf 119858445107246) (lf 56630687899719) (lf 56630687899719)) (node (lf 66526963769369) (lf 2064508) (lf 66526963769369) (lf 66526963769369)))) (node (node (node (lf 11476885643) (lf 1843297) (lf 11476885643) (lf 11476885643)) (node (lf 106113677910173) (lf 2040033) (lf 106113677910173) (lf 106113677910173)) (node (lf 106115288719529) (lf 3383707) (lf 106115288719529) (lf 106115288719529)) (node (lf 120410416439435) (lf 117660629778496) (lf 120410416439435) (lf 120410416439435))) (node (node (lf 10671562887) (lf 66528037642343) (lf 10671562887) (lf 10671562887)) (node (lf 102815948431499) (lf 3522841) (lf 102815948431499) (lf 102815948431499)) (node (lf 139100906021045) (lf 85772107743256) (lf 139100906021045) (lf 139100906021045)) (node (lf 62128917192721) (lf 123159664394326) (lf 62128917192721) (lf 62128917192721))) (node (node (lf 50029725442059) (lf 132506789224625) (lf 50029725442059) (lf 50029725442059)) (node (lf 97318524526737) (lf 3408215) (lf 97318524526737) (lf 97318524526737)) (node (lf 12953559217) (lf 1277980) (lf 12953559217) (lf 12953559217)) (node (lf 7852433491) (lf 131956428636256) (lf 7852433491) (lf 7852433491))) (node (node (lf 85837127537679366701088780) (lf 136905641320629) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 16443154611) (lf 3457383) (lf 16443154611) (lf 16443154611)) (node (lf 963883583378350214) (lf 131953073193006) (lf 963883583378350214) (lf 963883583378350214)) (lf 1558296054712647754)))) (node (node (node (node (lf 9799024774) (lf 120410617757850) (lf 9799024774) (lf 9799024774)) (node (lf 1318945) (lf 1693419987324829752) (lf 1318945) (lf 1318945)) (node (lf 12282388647) (lf 3506545) (lf 12282388647) (lf 12282388647)) (node (lf 99135754527527676485877768) (lf 113262180548666) (lf 99135754527527676485877768) (lf 99135754527527676485877768))) (node (node (lf 82209907429036952849072136) (lf 12986944727638820388896) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 8265006124671490523280) (lf 1135043461647171776) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 103366643761306) (lf 102264245534736) (lf 103366643761306) (lf 103366643761306)) (node (lf 1504246261309063238) (lf 131954281152576) (lf 1504246261309063238) (lf 1504246261309063238))) (node (node (lf 12282224775) (lf 13282196222757367775272) (lf 12282224775) (lf 12282224775)) (node (lf 12684992683) (lf 3326245) (lf 12684992683) (lf 12684992683)) (node (lf 532535) (lf 117657945423896) (lf 532535) (lf 532535)) (node (lf 50033618231379) (lf 136353804124246) (lf 50033618231379) (lf 50033618231379))) (node (node (lf 120407060603027) (lf 134156727894194) (lf 120407060603027) (lf 120407060603027)) (node (lf 106114751783057) (lf 3318163) (lf 106114751783057) (lf 106114751783057)) (node (lf 178126521466952) (lf 123155906297886) (lf 178126521466952) (lf 178126521466952)) (node (lf 188022394642514) (lf 131956831289446) (lf 188022394642514) (lf 188022394642514)))) (node (node (node (lf 13745036271623) (lf 68725718605853) (lf 13745036271623) (lf 13745036271623)) (node (lf 53328528777233) (lf 1711436585662906428) (lf 53328528777233) (lf 53328528777233)) (node (lf 31339772715033) (lf 3424633) (lf 31339772715033) (lf 31339772715033)) (node (lf 15638077641) (lf 126456320278586) (lf 15638077641) (lf 15638077641))) (node (node (lf 1269907) (lf 23757471843) (lf 1269907) (lf 1269907)) (node (lf 100617059377319) (lf 3219847) (lf 100617059377319) (lf 100617059377319)) (node (lf 68723570860061) (lf 119856431841296) (lf 68723570860061) (lf 68723570860061)) (node (lf 13960339654) (lf 123159127523406) (lf 13960339654) (lf 13960339654))) (node (node (lf 10330573028833030774804) (lf 68727060930637) (lf 10330573028833030774804) (lf 10330573028833030774804)) (node (lf 11812593834) (lf 3350935) (lf 11812593834) (lf 11812593834)) (node (lf 483375) (lf 133051108442136) (lf 483375) (lf 483375)) (node (lf 50033618214931) (lf 1785946) (lf 50033618214931) (lf 50033618214931))) (node (node (lf 102815008776331) (lf 2007157) (lf 102815008776331) (lf 102815008776331)) (node (lf 11289668611578937106450) (lf 3473761) (lf 11289668611578937106450) (lf 11289668611578937106450)) (node (lf 1630279) (lf 105564793733166) (lf 1630279) (lf 1630279)) (node (lf 53332287348761) (lf 1966192) (lf 53332287348761) (lf 53332287348761)))) (node (node (node (lf 900812294652502150) (lf 139103053766869) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 53330676293657) (lf 2072817) (lf 53330676293657) (lf 53330676293657)) (node (lf 66524279021593) (lf 3219847) (lf 66524279021593) (lf 66524279021593)) (node (lf 50033081294923) (lf 136351925076026) (lf 50033081294923) (lf 50033081294923))) (node (node (lf 29139004497941) (lf 1612345848116068390) (lf 29139004497941) (lf 29139004497941)) (node (lf 7046832169) (lf 3482023) (lf 7046832169) (lf 7046832169)) (node (lf 106115557187765) (lf 131951059927056) (lf 106115557187765) (lf 106115557187765)) (node (lf 53331750412305) (lf 133054732320846) (lf 53331750412305) (lf 53331750412305))) (node (node (lf 50029859676187) (lf 1657386792527921232) (lf 50029859676187) (lf 50029859676187)) (node (lf 62125695688721) (lf 3424585) (lf 62125695688721) (lf 62125695688721)) (node (lf 385055) (lf 119857237147676) (lf 385055) (lf 385055)) (node (lf 133605361344659) (lf 138553095848026) (lf 133605361344659) (lf 133605361344659))) (node (node (lf 120409073868939) (lf 68727597867061) (lf 120409073868939) (lf 120409073868939)) (node (lf 133603213631667) (lf 3162467) (lf 133603213631667) (lf 133603213631667)) (node (lf 56630687948871) (lf 123156980039726) (lf 56630687948871) (lf 56630687948871)) (node (lf 9150593986187843240088) (lf 138554572243056) (lf 9150593986187843240088) (lf 9150593986187843240088)))) (node (node (node (lf 13624369291) (lf 1585320401323098192) (lf 13624369291) (lf 13624369291)) (node (lf 106113677910169) (lf 2040001) (lf 106113677910169) (lf 106113677910169)) (node (lf 102816351084699) (lf 83572547584016) (lf 102816351084699) (lf 102816351084699)) (node (lf 119860459298954) (lf 119859653066816) (lf 119860459298954) (lf 119860459298954))) (node (node (lf 12282224793) (lf 62129454243913) (lf 12282224793) (lf 12282224793)) (node (lf 102816082649227) (lf 3522845) (lf 102816082649227) (lf 102816082649227)) (node (lf 139100906021037) (lf 86871619387416) (lf 139100906021037) (lf 139100906021037)) (node (lf 132505178595473) (lf 126458199326806) (lf 132505178595473) (lf 132505178595473))) (node (node (lf 50031738724379) (lf 1990771) (lf 50031738724379) (lf 50031738724379)) (node (lf 132503030849709) (lf 3424599) (lf 132503030849709) (lf 132503030849709)) (node (lf 12953559201) (lf 136349911810076) (lf 12953559201) (lf 12953559201)) (node (lf 14832804051) (lf 133055940280416) (lf 14832804051) (lf 14832804051))) (node (node (lf 85837127663781805736280084) (lf 1135043461982617780) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 16443220149) (lf 3211625) (lf 16443220149) (lf 16443220149)) (node (lf 1035945575462789254) (lf 133052584837166) (lf 1035945575462789254) (lf 1035945575462789254)) (lf 1558296054712647706)))))
set_option maxRecDepth 65536 in
private def p1871702 : Prog := (q (q (q (q (q (q (q (q (w 0xfe60d881890359 0xf8217dc31d05f5 0xc3a1fdc3d9047a 0xc4418143fd8622) (w 0xc4417643ff861e 0x894187c30f0803 0x101611e82828807 0xbf2203c2fb0619)) (q (w 0xb6c0f442fd856e 0x89415cc2e90572 0x6f404a82248813 0x10360a7836e8817) (w 0xdb60a4814506d9 0x1a165c3150595 0x49c07a840f817e 0xc6c1754411824a))) (q (q (w 0xbcc17844138632 0xb8e18e82e2882b 0xad416a441785d2 0xe6a20cc2c702ce) (w 0x1c4003441b833a 0xc4416f406d80da 0xb6e18e82da883b 0x5441b2441f861a)) (q (w 0x8640b64421828a 0x108e16d82e88433 0x1a18cc31b0631 0xb1a212c08500de) (w 0x1a15ac0a9056a 0x2aa163c06f00d6 0xb0c0544137826e 0x7409142af855e)))) (q (q (q (w 0x67400342c3824a 0x10a607a8006884f 0xba416cc31d05b1 0xb7418d82e48857) (w 0x8dc17e82e085bb 0x2cc06942e183d2 0x6b40bf802105cb 0x7341e642fd835e)) (q (w 0x4ac1b0431b87d2 0x2fc069412b825a 0xeac11e83a6825b 0xd8a216c29d0542) (w 0xdba1b1c3650292 0xd8e1b1814b02ae 0x33a217c23d046d 0xadc1824431817e))) (q (q (w 0xdcc0f68380856f 0xf8c10783ca860b 0xffc143420f86b2 0x67e0d1819e8797) (w 0x89a0d1c31d0611 0xc541544227861e 0xc760fa82848613 0xaa615582a90001)) (q (w 0x1a0c4c18902fd 0xf8e02382ab8086 0x6260d881890359 0xc721ffc02f000d) (w 0x89e0fa82270222 0x86218ec3cb04b5 0x3240674217842e 0x2e406740c7818e))))) (q (q (q (q (w 0x33c00e80848173 0x418482d28433 0x4c00782d382ce 0x13c0288039006a) (w 0x106405440398116 0xc260518084809f 0xc1a1e5c1bd0449 0x3dc13642f385e6)) (q (w 0x6a4215821e8833 0x71c169421f836a 0x3fc09141c7839e 0x100c14340fd81fa) (w 0x34a0e7c23d03ea 0x105c11040b98172 0xbcc17842d383fe 0xbce07b826685e3))) (q (q (w 0x69e112842b034d 0xb7e16f84010441 0x59a200c1f50441 0x21c042416785aa) (w 0x100e20b822285ab 0x1076176841d03cd 0x9f613e80f304cd 0x81a215c30f0505)) (q (w 0xa94216420780ee 0xac61588000885b 0x2159c2b30001 0xb040544001855a) (w 0x2a616280a8855b 0x61e18882d7030d 0xaf215dc2d10575 0xb4415f42bd85a2)))) (q (q (q (w 0xb0618a82f6857f 0xac2000c3170001 0xb3c15942b185ce 0xb1600182fc8567) (w 0x79a0cdc19b0409 0x9b2167c285083e 0x2120f0c26703c2 0x71413442d180c2)) (q (w 0xb5e0e281e684d3 0x6aa173c1c50405 0xb3a0bdc02302f6 0x93c02742cf8222) (w 0x104c11042f784a2 0x8e2188c28f05fb 0x88218ac23b031a 0x5dc0f24317883a))) (q (q (w 0xa46209829083cb 0x104e11084170401 0xab20f2c1cd03c9 0x88a117c22f0582) (w 0x492111c1bd011e 0x3fc09242c18062 0x966178825881ff 0x212187c30f0441)) (q (w 0x89220ec1b1003e 0x89220fc25705e2 0x3c026442b8856 0xf2c178825a8867) (w 0x7340f342f1837a 0x9c40e682ce886b 0x7f416e81ea859f 0x854148822083d7)))))) (q (q (q (q (q (w 0x6f412c83ca8523 0xb7610a831084b3 0x23e10a808f0621 0x9940e5810301dd) (w 0xbe4165822d04c6 0x3be17b82b5055a 0x40e13b827505ed 0x4bc122824301dd)) (q (w 0xa0c20281350266 0x9c4147828d050a 0xbac18c82e90346 0xa1a077c2ed07fa) (w 0x7fa0d1c245022e 0x83416941cb80be 0x9161fe8282845b 0x7f6110841703f9))) (q (q (w 0x7de0fb816b03f1 0x254112818705d9 0x101c11b40138026 0x61e08a823d050e) (w 0x80a09bc139026d 0x3ec0a14139842e 0x41c09440c98192 0xc6018800681f7)) (q (w 0x50e0d8819f035d 0x81c0ed81df0409 0x4240238030833f 0x5b40e9813883b7) (w 0x6360c6817e82db 0x1fa0c5c18b02fd 0x107a03fc05b006a 0x100c10041d3836a)))) (q (q (q (w 0x1cc09441df841a 0x81e0e682d283f3 0x8de1bd81530705 0x2ee05580bb019d) (w 0xda4131c14b0749 0x9d606f80d084cb 0xe12141c30f0509 0xc540be4285881a)) (q (w 0x6dc0de83b482fb 0x82c10683608597 0xc3e037839085f3 0xc3c003806b0721) (w 0xf2e0a4837a861f 0xa12201c14f06f5 0x6f40e7428586da 0xddc1be8095812a))) (q (q (w 0xe041a0832506f2 0xdb60a68382864b 0xe061c181470749 0xe92203c3cb0749) (w 0x54c1bd440d8292 0xd5c10a83d682a7 0x7c416742f985f2 0xb7e16f8434859f)) (q (w 0x71a01ec03d0699 0xda20e3c199032e 0xf40aac38302aa 0x105e1638084807b) (w 0x5541a6803b0849 0x18c042403b807a 0xfc41378268807b 0x854167822705a6))))) (q (q (q (q (w 0xfcc1fa83db03e2 0x6e414f829b054a 0x3a419a83ef0116 0x50c06883b301ce) (w 0x2c1e080d3023e 0x1c1e78049001a 0xec11b835d0706 0x1cc0378055007a)) (q (w 0x212006c381010a 0x86a006c00d00d6 0x83a01dc16902d6 0x340aa403d85f2) (w 0x2e00580d0801b 0x1260e081690385 0xdda045c1cd03d5 0x11c003411f860a))) (q (q (w 0x7b40f883488287 0xd440f783e082d3 0x7d41a3416982d2 0x5141d241c1877a) (w 0x92c12e80ce8387 0x7041e3418f831e 0x114003416982d2 0x7060a88368808b)) (q (w 0xa941b581f506cd 0x7ae1b2833f053e 0x5a2107c163019d 0xe7210dc29f0096) (w 0xe840f782278096 0x89a10dc21b068a 0xa741a283ab03e2 0x5140f5821b054a)))) (q (q (q (w 0xe0a0f5c36d02a2 0xda40a681eb007e 0x63c0d741eb82a2 0x5dc204418d831a) (w 0x49c05f8030831f 0x80c01e4031824a 0x6ec009421b8412 0x2e40c6401383e6)) (q (w 0x78413f8266831b 0x7ce0e6822c8377 0x5e601181790355 0x13a0e3c1c70401) (w 0x1ec1088213018a 0x13e02c803500fa 0x81a02cc0210181 0xcea03dc1eb00be))) (q (q (w 0xd5203ec3bb036e 0xa42060c321036e 0x71a062c1eb025e 0xfb20e3c05f041a) (w 0x70a100c3bb02ee 0xa7c1d242078546 0x840c44211828a 0x1ee106807a8427)) (q (w 0x8e611c83150499 0x7ac025818f0785 0x92e0db808706da 0x1a126c1b5031d) (w 0x34405880430432 0xf9210cc1c106da 0x9761b680d10166 0xaaa133c2a50779))))))) (q (q (q (q (q (q (w 0x9a60d680cf0042 0x2c419881b9075e 0x284052836d01a2 0x9fe0d982190386) (w 0x6d40de82690655 0xdb406880b104fe 0x6cc10c81c30142 0xcdc13482ca84ff)) (q (w 0x81c0d9827f07ba 0x2941b680d10162 0x9a610c81c30142 0xed213fc04306d9) (w 0xdb405983e70496 0x5fa125c33707ba 0x840d883f90096 0x1c12580cf02ff))) (q (q (w 0x2cc058820704fe 0x284052836d01a2 0xaaa125c2190386 0x2cc05880cf02fe) (w 0xb8214ec36d01a2 0x9c404742cf82ee 0xeca182c1eb025e 0x684027431582ee)) (q (w 0x6413982b102ce 0x5cc0bd8007078a 0x36408c804b075a 0xad415782c9059a) (w 0x30c05a80f90152 0x10bc12d8257050e 0xb6417d82b707fa 0xba417782ed057e)))) (q (q (q (w 0x53c112842b05ea 0x2b40a6814503d6 0x6611e836d0162 0xf1a027c04b0779) (w 0x97400c80d98096 0xdb40688211009e 0x8640e180a5010e 0x9fc14e824b04d2)) (q (w 0xee40c783e08033 0x2cc0f5804f87d6 0x9840f340f986da 0x101411a8177076e) (w 0xbec16d823d085e 0x46617683fd05d2 0xfb403682d70271 0xfa403d8305079a))) (q (q (w 0xba416d81190666 0x2c405681eb044a 0xeba03dc36d0166 0x4661fd83d9059e) (w 0x7dc0c980f900f6 0x7ac00c81e30302 0x8440598249015a 0x27c0588015010e)) (q (w 0x9a41b680d1015e 0x28414e80490496 0x8640e180a5040e 0x40c14d83ba8033) (w 0xa1c0ba8177016a 0x10bc202825b04ae 0x71c0e5407b847a 0x85c0cd40b5841a))))) (q (q (q (q (w 0x40c06240f982da 0x3e41f6812f011e 0x7ac05a83cd00da 0x90c0b8801280db) (w 0xccc0d1817900da 0x1ec003834b0762 0xb8c17d82b707fa 0xba417782ed05b2)) (q (w 0x2b40f58119044a 0x9fc1258269010e 0x1240fb81930032 0x8441038249014a) (w 0x86404f80a1002a 0x78c0c080af0386 0x344058829d0166 0x8440f5804f06da))) (q (q (w 0x21c1b680d10166 0x9a410c81c3014a 0x3641b64013853a 0x126025836c802b) (w 0x8d412d80c3045d 0x45c08982fb056e 0x74c0e782e905de 0xef41a383ad044a)) (q (w 0x27c05681eb0092 0x5411e825f04d2 0x70c052829d0032 0x8440688219010e) (w 0x4e125801304ba 0x5cc081829b06c1 0x45c17482fb085e 0x73c112842b03a6)))) (q (q (q (w 0xd6c1aa8359047a 0xa74009835f067a 0x27404f82690496 0x70c10881eb014a) (w 0xdb406880b3015a 0x5441b48219010e 0x9a009c14f06f6 0x7c0a140158046)) (q (w 0x2c40034019810a 0x834209402783b6 0x6741cf804980be 0x21c04d8353004e) (w 0xdb40f580430032 0x51420184210736 0x414069404f832a 0xdb202fc1ad0042))) (q (q (w 0xdb41558421008e 0x100c1b6805f0842 0xca41cd81ad009e 0x124197404f828a) (w 0x21c04e819d0642 0x7ac0218019004e 0x39c191832b06da 0x6540a884030026)) (q (w 0x6402f83e28033 0x39c191832b035a 0x5440de81b5009e 0x6cc201801306da) (w 0x9e1f1836c8033 0x64411482990075 0xca4071802b002e 0xfc0d6839b0372)))))) (q (q (q (q (q (w 0x7c03880610036 0xe00181b3010a 0xe8c056842d05c1 0x12c17280d3073a) (w 0x6bc0d6816f0042 0x28c19481b90736 0x5140f583a10006 0x640d9801306da)) (q (w 0x9c15280038806 0xb8414f83fa802f 0x34c1de83d9015a 0x5bc010804b05ca) (w 0x6e41d781af035a 0xc07380170662 0x4c1b681eb004e 0xe00c81b30806))) (q (q (w 0x5e19881b9075d 0xe0a8800306d1 0x42400cc0f30465 0x96c12283028037) (w 0xc00980d503d6 0x3540f5831c804f 0x8ea015c0030026 0x8441f9403b82fa)) (q (w 0x102c05283de8093 0xd3c1db8339083a 0x1c115826104d6 0x10c01f8177046a) (w 0x70c07381c1008e 0x41c2018013015a 0xc1c20a82fb06da 0x7a40b781e7038a)))) (q (q (q (w 0x9bc0f5830105b6 0xf62027c049004e 0xccc1a5840b054a 0x39c0e0803f009e) (w 0x100c00980b30386 0x7ac183841506da 0x102c15283fa809f 0x13c11e83330696)) (q (w 0xa040f58307082a 0x39c0e0803f0092 0x100c00980b30386 0x8f41f2404f86da) (w 0x354027825b00bf 0x4c05980490006 0x99a027c36d0806 0x96c18384150816))) (q (q (w 0xcb41a383bf047a 0x3540f580b3009e 0x12c01f80490006 0x70c07381c106da) (w 0xf22027c0130806 0xeda036c3c504e2 0xfa40bb80d302fe 0x5fc069407b800e)) (q (w 0x1ec13880070402 0x100c0f5806d03d2 0xdb402580470086 0x124013804f0382) (w 0x35412d830105b6 0x3cc14d80030026 0xac08581090386 0x2ac027836d0092))))) (q (q (q (q (w 0x100c0e180e101b6 0x6405540038026 0xa0412980030472 0x100c0e180e101b6) (w 0xac08581090026 0x17c027836d0092 0x46c00d40038092 0x13c00182390156)) (q (w 0xa040e180db01c2 0x4c1b682530092 0x6dc0c740038806 0x70c07483ee8033) (w 0xe00180130806 0x342009c1f50505 0xc1c8401b815e 0xae0ab8368804f))) (q (q (w 0x33a024c0f10155 0x3c4090404f81d6 0x2c003405f8276 0x1ee0e882a880db) (w 0x17a047c1f10869 0x4f4092405f80d2 0x2d607f82f28147 0x2aa061c14b06d1)) (q (w 0x342062c0dd01c6 0x7840ec40b18162 0x17c05540d584da 0x1d603a800680bf) (w 0xa3a06cc1bd07ed 0x4c41ae40e78416 0x3ae165833481d3 0x3e61a281490681)))) (q (q (q (w 0xde2071c0e30035 0xdd41b8837f03ca 0xcec105832e81ff 0x12405180aa8207) (w 0x1d603b80748147 0xf3a03bc1b507dd 0x8341a9410b8416 0x45e0fa83968227)) (q (w 0xd0a012c0250669 0x3bc1e94117822e 0xf541ab83d707a2 0x46614f83f281df) (w 0x884081810b01b1 0x7d408c40d9844a 0xe4c04a83268207 0xfba04ac397071e))) (q (q (w 0x7b41e0410b8546 0x35e06b82f0825f 0x1f603e82150181 0x3061a181ef0711) (w 0xc6a04ac0950685 0xf0418b81e9062a 0x4c611082e905b6 0x2d204dc09b05a1)) (q (w 0xc18740b581e2 0x89403e822081e3 0x20c0af812480fb 0x67c003413981ee) (w 0x940d4413b884e 0x1c0cf81950766 0x9c151813901d6 0x5a403e82e905b2)))))))) (q (q (q (q (q (q (q (w 0x28410e809f053e 0x10c0238087013a 0xae406c40258056 0xec11d813b02de) (w 0x49411980f5020e 0x21c1e0815f008e 0xa7c04f81690142 0xac01382a30272)) (q (w 0x4ec012403b843a 0xf8c1098130804b 0x49c012821d007a 0x57c09280f5008e) (w 0x27c0b48087013a 0x9c09c829f0076 0xfc2012c21d0056 0x88407782d3039a))) (q (q (w 0x21c14f83c102d2 0xa8c09c8055013e 0x9c0128073007a 0x9610e802b013a) (w 0x9c0158047082d 0x96015804b004a 0xae1ae820d079d 0x9201dc23d01ad)) (q (w 0xb7a012c3db0536 0x7b41c640558416 0x941bd40738712 0x1ce0398396804b) (w 0xd3203ec09f0699 0x9204fc1f50082 0xb0c1ff4025854a 0x103c10740d7824a)))) (q (q (q (w 0x2ea06cc1630162 0x2ee08e81610236 0x12408480cb0245 0x35a024c0db01c2) (w 0x59405880d901ea 0x6c09b40498092 0x9405d804902ba 0xec194401b804e)) (q (w 0x960a483a3074e 0x941b781150649 0xd0a012c0f9043a 0x6ea01dc385012e) (w 0x12607b8231016a 0x2c600d821d054d 0xe9c0a5803f06d1 0x2ee0f483c0816b))) (q (q (w 0x32e10582fd01cd 0x1c16f809b0225 0x35e0258043073a 0xe7c126841b033d) (w 0x10c06b839d000e 0xea41d180250096 0xb5400d8363058e 0xfc00d8363058e)) (q (w 0x89a012c01b06c6 0x6c1b1802503da 0x1bc1738374804b 0xdcc1f1808f03ce) (w 0x105420082090096 0xa1c186831305b6 0xd8c07c8097022a 0xde411e837f0036))))) (q (q (q (q (w 0xd8a047c0250292 0x23e00d808f007e 0x524047804b023d 0x6c1b1821d004a) (w 0x3541498204804b 0x4a4118802105e6 0x1c037808f824a 0x9407b804b0086)) (q (w 0x96058801b06c6 0x35e093813f0145 0x33206cc01b0749 0x4f408380a7018a) (w 0xc409480850282 0x874062c0bf00de 0x52c1b4803f0556 0x2c400d802501b2))) (q (q (w 0x34c06e8058804b 0x5bc0c380ad01a2 0x6d41c381af035a 0x45404a81cf0366) (w 0xfc001838f0686 0xe140a58369050a 0x16600d8003004a 0xda4001803f022d)) (q (w 0xfc01d40958296 0x52c1b4809500b2 0xc00d8025070a 0x10c0628006804b) (w 0x52c1be8369016a 0x941d383930292 0x2c410e801b0006 0xee07b808e804b)))) (q (q (q (w 0x16606b80bd0145 0x36201dc0050075 0x2141b4408f8796 0x25604383a50112) (w 0xd4c01f808d0689 0x54408b408d80c2 0xf02051c041067e 0xe9204fc1ed013e)) (q (w 0x252044c3690112 0x25c19e40958036 0xfc04680610122 0x9601283f280c3) (w 0x2ea01dc03b0091 0xba40d782db02de 0x5a40538221037e 0x87400d8085007e))) (q (q (w 0x88421180fe811b 0x52410e811f06e6 0xfc053408d811a 0x24605f8085009e) (w 0x24401d802b0119 0x17a015c01b043a 0x2fc21880b901be 0x6c1d2802b0796)) (q (w 0xda2015c369004a 0xae015803b8096 0xd4c0f6805703e5 0x15e0a583a9073a) (w 0xac046c01b04c5 0x24601081ac8057 0xe940a582ab06d1 0x28a015c02b0036)))))) (q (q (q (q (q (w 0xac01340a38096 0x9d407280aa8057 0x9ac079810701a2 0x45400981c504de) (w 0xf040398343062e 0x52c1b4804b007e 0xa0a009c385043a 0x9c410580cb02b2)) (q (w 0xc1c283950732 0x8407d80d280e7 0xf2c1f18005033e 0x364015814b06d2) (w 0x3640a5803a8163 0x9c4188403b8162 0x9a058c3f107ea 0x64193403b8076))) (q (q (w 0x840ce804f070e 0xf04001838f000e 0x7b414280250092 0x75c0ea80490782) (w 0xec00d8203040a 0x6c14240198056 0x4a015c03b0092 0x12400182090462)) (q (w 0x64015801b004a 0x4e01282970076 0xe7a00cc2970049 0xae061836900ae) (w 0x2c41fa80e90749 0x4c00d806905f2 0x1ac032802a8077 0x6c01d8045000e)))) (q (q (q (w 0x52c1a2402b8026 0x1bc09783690082 0xac0fa80130036 0xf3a015c01307fe) (w 0xee015801b00e6 0x7b40fa80a30781 0xe12015c02b0076 0x1c401dc0030186)) (q (w 0x9c409582dc8083 0xfd41c883a506ba 0x104003806707e2 0x6c015809f00ea) (w 0x62200cc0190026 0xa5c0dd401f803e 0xcc003801d01fa 0x9407b841905e6))) (q (q (w 0x1e11880190026 0x4c00d80f10075 0x25c18f4007800e 0x1841f140138132) (w 0x6c04440198036 0xae04a8006804b 0xac00c8025000d 0xcc2003c3f3000e)) (q (w 0x4e00983490126 0x33200cc0770355 0x1bc02c40258192 0xe54045838a8057) (w 0x4cc09a82ac8067 0xbe01782c08077 0x1060d9816f0811 0x10a4023801b04c9))))) (q (q (q (q (w 0x12600d840c808b 0x41c022812d011d 0x3ac00b83dc808b 0xc40b1800a802f) (w 0x10c4036400b8106 0xc40ad800a8063 0x2c0af802e8017 0xe94080800b801a)) (q (w 0x54c1b48027028e 0xdec0248236805f 0xbe01783828093 0x41c09080c701d9) (w 0x1bc05f812d0172 0xa84002c0050062 0xbc00d83e3004e 0x29a018c04906d2))) (q (q (w 0x21406f80b900be 0x1bc21880bf000a 0xbc1f1803f0062 0x6b2002c04906d2) (w 0xe62020c1b10082 0x35414a839500aa 0xe2c0838231000e 0x840ce80d305ca)) (q (w 0xe341e080c10082 0xfc1f18013000a 0xc02380430096 0xc40248369005e) (w 0x16017801b074a 0x4e00e82e5003d 0x2cc048802901a1 0x3f4019401d85ca)))) (q (q (q (w 0xa5414483c10436 0xb82001c00304fa 0xef41ec83dd07f6 0x2ac0018169000e) (w 0x5bc0c5816b03b2 0x2b408281af058a 0x63402780dd0052 0x840ce80cf01a6)) (q (w 0x741188189032a 0x26c00980850612 0x10c025803f07c6 0xda400280e3008e) (w 0xe1d9802f0092 0xc0408155011a 0x99400d81548007 0x1e00482a8800b))) (q (q (w 0x18c05f80450251 0x4e1f180048013 0x14013800907c5 0x41c01240098702) (w 0x2fc03784110252 0x141f18005008e 0x261c080090516 0x9040b382790151)) (q (w 0x24013401d847e 0x440284009880e 0x29408183da8023 0x1400d8027001a) (w 0x1f4006401f8012 0x24002801b004e 0x9621982a88043 0x7f4016805d000d))))))) (q (q (q (q (w 0xc0ef81a7043e 0x9ec011807a800f 0x59c0c182430032 0x66185825303ba) (w 0x8b402d80790049 0x1c0cb81990032 0x4cc05b82ad056a 0xa4412c828d026a)) (q (w 0x6941298017010e 0xaf4010801f0006 0xc6417482d905ea 0xcd41ae822305d6) (w 0x27401e83db0142 0x6c013800d014a 0x7ec004828b000a 0x3e0078014800f))) (q (q (w 0x7413b8185048d 0x43401b80cb00a6 0xacc17f82ad0076 0x600082a90562) (w 0x1340e4818505ed 0x1fc01a81ff0266 0x8400f808700b6 0xb8c17a82bf057a)) (q (w 0xcd41ae822305d2 0x27401e83db0142 0x6c013800d014a 0x7ec004828b000a) (w 0x1740ef4015800e 0x200cc0030332 0xaf41c1801f002a 0x954007824f04a2)))) (q (q (q (w 0x88c17a82bb000e 0x8419a81fb007a 0x2741ae83db0032 0x6940508253002e) (w 0xa2c00280a50006 0x6c013800d010e 0x43c00840018012 0x88c17a82bd0002)) (q (w 0xe0c1ae83db066a 0x7ec04e803d010e 0x9c00680a50142 0x2414580050036) (w 0x462000c021003e 0x93c15e80390222 0x88c0e9801905ea 0xe0c1ae83db066a))) (q (q (w 0x5c010801f0002 0x21c00181a504a6 0x29404e803d0142 0x1400d8027001a) (w 0x42c0fd80090516 0x6c1c140018012 0xf3c00083f48007 0xe0a980028003)) (q (w 0xc002801b0015 0x7e40004003804e 0x9c00980bf0056 0x124057800304ca) (w 0x4b40094001820e 0x602480270002 0x80030701 0x0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok1871702 : (runProg 5 (evenMask 217) (s1871702,get4 s1871702 0) p1871702).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.H4 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2071 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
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
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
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
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  intro h31 h53 h55 h59 h61 h71 h75 h95 h117 h128
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u71 := negOk (f:=f) (i:=71) (fun eq => h71 ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u11 := (R u75 Z512 75)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u31 Z3236 31) 63)
  have u47 := (R u63 (R u31 Z3246 31) 63)
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z4007 u53 53) u117 117)
  have u81 := (R (R Z4008 u53 53) u117 117)
  have u33 := (R (R Z4093 u53 53) u117 117)
  have u97 := (R (R Z4094 u53 53) u117 117)
  have u50 := (R (R Z4143 u53 53) u117 117)
  have u114 := (R (R Z4144 u53 53) u117 117)
  have good : Claims4 f s1871702 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R Z2300 u47 47) u61 61),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,⟨Z724,Z3071,Z724,Z724⟩,⟨Z1341,Z3826,Z1341,Z1341⟩,⟨(R Z1798 u97 97),Z4032,(R Z1798 u97 97),(R Z1798 u97 97)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z2458 u47 47) u64 64),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z811,(R u128 (R u127 Z3298 127) 128),Z811,Z811⟩,⟨(R Z1494 u95 95),Z3896,(R Z1494 u95 95),(R Z1494 u95 95)⟩,⟨(R u34 Z1924 34),Z4070,(R u34 Z1924 34),(R u34 Z1924 34)⟩⟩,⟨⟨(R u75 Z548 75),Z2654,(R u75 Z548 75),(R u75 Z548 75)⟩,⟨(R (R Z1074 u81 81) u117 117),Z3488,(R (R Z1074 u81 81) u117 117),(R (R Z1074 u81 81) u117 117)⟩,⟨Z1536,Z3922,Z1536,Z1536⟩,⟨Z2061,(R (R Z4119 u53 53) u117 117),Z2061,Z2061⟩⟩,⟨⟨Z646,Z2920,Z646,Z646⟩,⟨Z1213,Z3721,Z1213,Z1213⟩,⟨(R u128 Z1650 128),Z3960,(R u128 Z1650 128),(R u128 Z1650 128)⟩,⟨(R u98 Z2151 98),Z4139,(R u98 Z2151 98),(R u98 Z2151 98)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z2329,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z787,(R Z3121 u123 123),Z787,Z787⟩,⟨(R (R Z1389 u95 95) u123 123),Z3833,(R (R Z1389 u95 95) u123 123),(R (R Z1389 u95 95) u123 123)⟩,⟨(R u98 Z1826 98),Z4054,(R u98 Z1826 98),(R u98 Z1826 98)⟩⟩,⟨⟨Z399,(R Z2483 u111 111),Z399,Z399⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z3317,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨(R (R Z1499 u95 95) u125 125),Z3903,(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩,⟨(R (R Z1982 u47 47) u55 55),Z4076,(R (R Z1982 u47 47) u55 55),(R (R Z1982 u47 47) u55 55)⟩⟩,⟨⟨(R u75 Z556 75),(R Z2695 u114 114),(R u75 Z556 75),(R u75 Z556 75)⟩,⟨(R u82 Z1113 82),Z3546,(R u82 Z1113 82),(R u82 Z1113 82)⟩,⟨(R u63 (R u31 Z1562 31) 63),Z3931,(R u63 (R u31 Z1562 31) 63),(R u63 (R u31 Z1562 31) 63)⟩,⟨Z2071,Z4123,Z2071,Z2071⟩⟩,⟨⟨Z652,(R (R Z2961 u123 123) u125 125),Z652,Z652⟩,⟨Z1217,Z3758,Z1217,Z1217⟩,⟨(R u98 Z1735 98),(R (R Z3976 u53 53) u117 117),(R u98 Z1735 98),(R u98 Z1735 98)⟩,⟨(R (R (R Z2195 u11 11) u47 47) u59 59),Z4155,(R (R (R Z2195 u11 11) u47 47) u59 59),(R (R (R Z2195 u11 11) u47 47) u59 59)⟩⟩⟩,⟨⟨⟨Z158,Z2342,Z158,Z158⟩,⟨Z793,(R (R Z3201 u61 61) u64 64),Z793,Z793⟩,⟨Z1404,Z3861,Z1404,Z1404⟩,⟨(R u98 Z1840 98),(R (R Z4060 u53 53) u117 117),(R u98 Z1840 98),(R u98 Z1840 98)⟩⟩,⟨⟨(R u75 (R u65 Z446 65) 75),(R (R (R (R Z2537 u81 81) u97 97) u114 114) u117 117),(R u75 (R u65 Z446 65) 75),(R u75 (R u65 Z446 65) 75)⟩,⟨Z960,Z3325,Z960,Z960⟩,⟨Z1516,Z3909,Z1516,Z1516⟩,⟨(R (R (R Z2010 u71 71) u111 111) u119 119),Z4108,(R (R (R Z2010 u71 71) u111 111) u119 119),(R (R (R Z2010 u71 71) u111 111) u119 119)⟩⟩,⟨⟨(R Z590 u11 11),Z2768,(R Z590 u11 11),(R Z590 u11 11)⟩,⟨(R (R (R Z1180 u71 71) u95 95) u119 119),Z3620,(R (R (R Z1180 u71 71) u95 95) u119 119),(R (R (R Z1180 u71 71) u95 95) u119 119)⟩,⟨(R u63 (R u31 Z1569 31) 63),Z3938,(R u63 (R u31 Z1569 31) 63),(R u63 (R u31 Z1569 31) 63)⟩,⟨Z2083,Z4129,Z2083,Z2083⟩⟩,⟨⟨Z659,Z2966,Z659,Z659⟩,⟨Z1262,Z3762,Z1262,Z1262⟩,⟨Z1751,Z4022,Z1751,Z1751⟩,⟨Z2233,(R (R Z4159 u53 53) u117 117),Z2233,Z2233⟩⟩⟩,⟨⟨⟨Z194,Z2363,Z194,Z194⟩,⟨Z797,(R u128 (R u127 Z3293 127) 128),Z797,Z797⟩,⟨Z1415,Z3874,Z1415,Z1415⟩,⟨Z1867,Z4064,Z1867,Z1867⟩⟩,⟨⟨Z472,(R (R Z2642 u119 119) u123 123),Z472,Z472⟩,⟨(R u82 Z997 82),Z3341,(R u82 Z997 82),(R u82 Z997 82)⟩,⟨Z1528,Z3915,Z1528,Z1528⟩,⟨Z2021,Z4112,Z2021,Z2021⟩⟩,⟨⟨Z624,(R (R Z2883 u55 55) u64 64),Z624,Z624⟩,⟨Z1203,Z3680,Z1203,Z1203⟩,⟨(R u31 Z1607 31),Z3952,(R u31 Z1607 31),(R u31 Z1607 31)⟩,⟨(R Z2112 u97 97),Z4135,(R Z2112 u97 97),(R Z2112 u97 97)⟩⟩,⟨⟨Z677,Z2984,Z677,Z677⟩,⟨(R u18 Z1303 18),Z3774,(R u18 Z1303 18),(R u18 Z1303 18)⟩,⟨Z1764,Z4028,Z1764,Z1764⟩,Z2274⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z2325 u111 111) u125 125),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u75 Z751 75),(R (R Z3092 u59 59) u64 64),(R u75 Z751 75),(R u75 Z751 75)⟩,⟨(R u31 Z1342 31),Z3828,(R u31 Z1342 31),(R u31 Z1342 31)⟩,⟨(R u34 Z1802 34),(R (R Z4045 u53 53) u117 117),(R u34 Z1802 34),(R u34 Z1802 34)⟩⟩,⟨⟨Z307,(R (R Z2459 u47 47) u64 64),Z307,Z307⟩,⟨Z812,(R u128 (R u127 Z3299 127) 128),Z812,Z812⟩,⟨(R (R Z1495 u95 95) u125 125),Z3897,(R (R Z1495 u95 95) u125 125),(R (R Z1495 u95 95) u125 125)⟩,⟨(R u98 Z1932 98),Z4073,(R u98 Z1932 98),(R u98 Z1932 98)⟩⟩,⟨⟨(R u75 Z550 75),Z2664,(R u75 Z550 75),(R u75 Z550 75)⟩,⟨(R u18 Z1089 18),Z3489,(R u18 Z1089 18),(R u18 Z1089 18)⟩,⟨Z1552,Z3924,Z1552,Z1552⟩,⟨Z2062,Z4120,Z2062,Z2062⟩⟩,⟨⟨Z647,(R (R Z2933 u59 59) u61 61),Z647,Z647⟩,⟨Z1214,Z3733,Z1214,Z1214⟩,⟨(R u128 Z1652 128),Z3963,(R u128 Z1652 128),(R u128 Z1652 128)⟩,⟨Z2170,Z4140,Z2170,Z2170⟩⟩⟩,⟨⟨⟨(R u75 (R u65 Z128 65) 75),Z2332,(R u75 (R u65 Z128 65) 75),(R u75 (R u65 Z128 65) 75)⟩,⟨Z788,Z3177,Z788,Z788⟩,⟨Z1394,Z3849,Z1394,Z1394⟩,⟨(R u98 Z1827 98),Z4055,(R u98 Z1827 98),(R u98 Z1827 98)⟩⟩,⟨⟨(R Z401 u71 71),Z2488,(R Z401 u71 71),(R Z401 u71 71)⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z3318,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨Z1503,Z3906,Z1503,Z1503⟩,⟨(R (R Z1983 u47 47) u55 55),Z4077,(R (R Z1983 u47 47) u55 55),(R (R Z1983 u47 47) u55 55)⟩⟩,⟨⟨(R u75 Z557 75),(R Z2696 u114 114),(R u75 Z557 75),(R u75 Z557 75)⟩,⟨Z1156,Z3553,Z1156,Z1156⟩,⟨(R u63 (R u31 Z1563 31) 63),Z3934,(R u63 (R u31 Z1563 31) 63),(R u63 (R u31 Z1563 31) 63)⟩,⟨Z2074,Z4124,Z2074,Z2074⟩⟩,⟨⟨Z656,(R Z2962 u123 123),Z656,Z656⟩,⟨Z1218,Z3759,Z1218,Z1218⟩,⟨(R u98 Z1736 98),Z3979,(R u98 Z1736 98),(R u98 Z1736 98)⟩,⟨(R (R (R Z2196 u11 11) u47 47) u59 59),Z4156,(R (R (R Z2196 u11 11) u47 47) u59 59),(R (R (R Z2196 u11 11) u47 47) u59 59)⟩⟩⟩,⟨⟨⟨Z159,Z2344,Z159,Z159⟩,⟨Z794,Z3222,Z794,Z794⟩,⟨Z1410,Z3863,Z1410,Z1410⟩,⟨Z1850,Z4061,Z1850,Z1850⟩⟩,⟨⟨(R u65 Z450 65),(R (R (R (R Z2539 u81 81) u97 97) u114 114) u117 117),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z961,Z3327,Z961,Z961⟩,⟨Z1519,Z3912,Z1519,Z1519⟩,⟨Z2011,(R (R Z4109 u53 53) u117 117),Z2011,Z2011⟩⟩,⟨⟨Z591,Z2859,Z591,Z591⟩,⟨(R (R (R Z1181 u71 71) u95 95) u119 119),Z3632,(R (R (R Z1181 u71 71) u95 95) u119 119),(R (R (R Z1181 u71 71) u95 95) u119 119)⟩,⟨(R u63 (R u31 Z1571 31) 63),Z3946,(R u63 (R u31 Z1571 31) 63),(R u63 (R u31 Z1571 31) 63)⟩,⟨Z2096,Z4130,Z2096,Z2096⟩⟩,⟨⟨Z660,Z2968,Z660,Z660⟩,⟨Z1265,Z3763,Z1265,Z1265⟩,⟨Z1752,Z4023,Z1752,Z1752⟩,⟨Z2241,(R (R Z4160 u53 53) u117 117),Z2241,Z2241⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z2380,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z805,(R u128 (R u127 Z3294 127) 128),Z805,Z805⟩,⟨Z1421,Z3875,Z1421,Z1421⟩,⟨Z1887,Z4067,Z1887,Z1887⟩⟩,⟨⟨(R u75 Z539 75),(R (R Z2646 u119 119) u123 123),(R u75 Z539 75),(R u75 Z539 75)⟩,⟨Z1051,Z3399,Z1051,Z1051⟩,⟨Z1532,Z3917,Z1532,Z1532⟩,⟨Z2029,Z4113,Z2029,Z2029⟩⟩,⟨⟨Z625,(R (R Z2884 u55 55) u64 64),Z625,Z625⟩,⟨Z1210,Z3716,Z1210,Z1210⟩,⟨Z1646,Z3955,Z1646,Z1646⟩,⟨(R Z2114 u97 97),(R (R Z4136 u53 53) u117 117),(R Z2114 u97 97),(R Z2114 u97 97)⟩⟩,⟨⟨Z692,(R Z2989 u50 50),Z692,Z692⟩,⟨(R u82 Z1319 82),Z3784,(R u82 Z1319 82),(R u82 Z1319 82)⟩,⟨Z1765,(R (R Z4029 u53 53) u117 117),Z1765,Z1765⟩,Z2276⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z2326 u111 111) u125 125),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R (R Z774 u71 71) u95 95) u111 111),(R (R Z3094 u59 59) u64 64),(R (R (R Z774 u71 71) u95 95) u111 111),(R (R (R Z774 u71 71) u95 95) u111 111)⟩,⟨(R u75 Z1375 75),Z3829,(R u75 Z1375 75),(R u75 Z1375 75)⟩,⟨(R u34 Z1815 34),Z4050,(R u34 Z1815 34),(R u34 Z1815 34)⟩⟩,⟨⟨Z310,(R (R Z2460 u47 47) u64 64),Z310,Z310⟩,⟨Z813,(R u128 (R u127 Z3300 127) 128),Z813,Z813⟩,⟨(R (R Z1496 u95 95) u125 125),Z3900,(R (R Z1496 u95 95) u125 125),(R (R Z1496 u95 95) u125 125)⟩,⟨Z1958,(R (R Z4074 u53 53) u117 117),Z1958,Z1958⟩⟩,⟨⟨(R u75 Z554 75),Z2665,(R u75 Z554 75),(R u75 Z554 75)⟩,⟨(R u18 Z1094 18),Z3495,(R u18 Z1094 18),(R u18 Z1094 18)⟩,⟨(R u63 (R u31 Z1557 31) 63),Z3925,(R u63 (R u31 Z1557 31) 63),(R u63 (R u31 Z1557 31) 63)⟩,⟨Z2064,Z4121,Z2064,Z2064⟩⟩,⟨⟨Z650,(R (R Z2934 u59 59) u61 61),Z650,Z650⟩,⟨Z1215,Z3735,Z1215,Z1215⟩,⟨(R Z1653 u95 95),Z3966,(R Z1653 u95 95),(R Z1653 u95 95)⟩,⟨(R (R Z2191 u47 47) u59 59),(R (R Z4153 u53 53) u117 117),(R (R Z2191 u47 47) u59 59),(R (R Z2191 u47 47) u59 59)⟩⟩⟩,⟨⟨⟨(R u75 (R u65 Z129 65) 75),Z2333,(R u75 (R u65 Z129 65) 75),(R u75 (R u65 Z129 65) 75)⟩,⟨Z790,(R (R Z3198 u61 61) u64 64),Z790,Z790⟩,⟨Z1397,Z3858,Z1397,Z1397⟩,⟨(R u98 Z1828 98),Z4056,(R u98 Z1828 98),(R u98 Z1828 98)⟩⟩,⟨⟨(R u1 Z424 1),(R (R (R (R Z2511 u17 17) u33 33) u50 50) u53 53),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z917,Z3319,Z917,Z917⟩,⟨Z1504,Z3907,Z1504,Z1504⟩,⟨(R (R (R Z2008 u71 71) u111 111) u119 119),Z4103,(R (R (R Z2008 u71 71) u111 111) u119 119),(R (R (R Z2008 u71 71) u111 111) u119 119)⟩⟩,⟨⟨(R Z587 u11 11),(R Z2699 u114 114),(R Z587 u11 11),(R Z587 u11 11)⟩,⟨(R (R Z1176 u71 71) u95 95),Z3582,(R (R Z1176 u71 71) u95 95),(R (R Z1176 u71 71) u95 95)⟩,⟨(R u63 (R u31 Z1566 31) 63),(R (R Z3935 u53 53) u117 117),(R u63 (R u31 Z1566 31) 63),(R u63 (R u31 Z1566 31) 63)⟩,⟨Z2076,Z4127,Z2076,Z2076⟩⟩,⟨⟨Z657,(R (R Z2964 u123 123) u125 125),Z657,Z657⟩,⟨Z1234,Z3760,Z1234,Z1234⟩,⟨(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z4018,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114)⟩,⟨Z2229,Z4157,Z2229,Z2229⟩⟩⟩,⟨⟨⟨(R Z188 u66 66),Z2345,(R Z188 u66 66),(R Z188 u66 66)⟩,⟨Z795,(R u128 (R u127 Z3291 127) 128),Z795,Z795⟩,⟨Z1413,Z3866,Z1413,Z1413⟩,⟨Z1852,Z4062,Z1852,Z1852⟩⟩,⟨⟨Z460,(R (R Z2616 u55 55) u59 59),Z460,Z460⟩,⟨(R u18 Z981 18),Z3328,(R u18 Z981 18),(R u18 Z981 18)⟩,⟨Z1520,(R (R Z3913 u53 53) u117 117),Z1520,Z1520⟩,⟨Z2019,Z4110,Z2019,Z2019⟩⟩,⟨⟨Z618,Z2872,Z618,Z618⟩,⟨Z1182,Z3641,Z1182,Z1182⟩,⟨(R u63 (R u31 Z1572 31) 63),Z3949,(R u63 (R u31 Z1572 31) 63),(R u63 (R u31 Z1572 31) 63)⟩,⟨Z2102,Z4131,Z2102,Z2102⟩⟩,⟨⟨Z663,Z2977,Z663,Z663⟩,⟨Z1273,Z3764,Z1273,Z1273⟩,⟨Z1754,Z4024,Z1754,Z1754⟩,⟨Z2242,(R (R Z4161 u53 53) u117 117),Z2242,Z2242⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),Z2435,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z806,(R u128 (R u127 Z3296 127) 128),Z806,Z806⟩,⟨Z1425,Z3881,Z1425,Z1425⟩,⟨Z1893,Z4068,Z1893,Z1893⟩⟩,⟨⟨(R u75 Z543 75),Z2652,(R u75 Z543 75),(R u75 Z543 75)⟩,⟨Z1057,Z3439,Z1057,Z1057⟩,⟨Z1533,Z3918,Z1533,Z1533⟩,⟨Z2031,Z4115,Z2031,Z2031⟩⟩,⟨⟨Z627,Z2904,Z627,Z627⟩,⟨Z1211,Z3718,Z1211,Z1211⟩,⟨(R u128 Z1647 128),(R (R Z3956 u53 53) u117 117),(R u128 Z1647 128),(R u128 Z1647 128)⟩,⟨(R u34 Z2125 34),Z4137,(R u34 Z2125 34),(R u34 Z2125 34)⟩⟩,⟨⟨Z693,Z2995,Z693,Z693⟩,⟨(R u82 Z1323 82),Z3789,(R u82 Z1323 82),(R u82 Z1323 82)⟩,⟨(R Z1794 u97 97),Z4030,(R Z1794 u97 97),(R Z1794 u97 97)⟩,(R (R Z2297 u47 47) u61 61)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R Z2328 u111 111) u125 125),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨Z777,(R (R Z3096 u59 59) u64 64),Z777,Z777⟩,⟨(R u75 Z1381 75),Z3831,(R u75 Z1381 75),(R u75 Z1381 75)⟩,⟨Z1824,Z4053,Z1824,Z1824⟩⟩,⟨⟨Z378,(R Z2461 u64 64),Z378,Z378⟩,⟨Z829,(R u128 Z3316 128),Z829,Z829⟩,⟨(R (R Z1497 u95 95) u125 125),Z3902,(R (R Z1497 u95 95) u125 125),(R (R Z1497 u95 95) u125 125)⟩,⟨(R (R Z1979 u47 47) u55 55),Z4075,(R (R Z1979 u47 47) u55 55),(R (R Z1979 u47 47) u55 55)⟩⟩,⟨⟨(R u75 Z555 75),(R Z2671 u50 50),(R u75 Z555 75),(R u75 Z555 75)⟩,⟨(R u82 Z1107 82),Z3496,(R u82 Z1107 82),(R u82 Z1107 82)⟩,⟨(R u63 (R u31 Z1560 31) 63),Z3929,(R u63 (R u31 Z1560 31) 63),(R u63 (R u31 Z1560 31) 63)⟩,⟨Z2065,Z4122,Z2065,Z2065⟩⟩,⟨⟨Z651,(R (R Z2960 u123 123) u125 125),Z651,Z651⟩,⟨Z1216,Z3756,Z1216,Z1216⟩,⟨(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z3972,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50)⟩,⟨(R (R (R Z2193 u11 11) u47 47) u59 59),Z4154,(R (R (R Z2193 u11 11) u47 47) u59 59),(R (R (R Z2193 u11 11) u47 47) u59 59)⟩⟩⟩,⟨⟨⟨Z146,Z2339,Z146,Z146⟩,⟨Z792,(R (R Z3200 u61 61) u64 64),Z792,Z792⟩,⟨Z1402,Z3860,Z1402,Z1402⟩,⟨(R u98 Z1837 98),Z4059,(R u98 Z1837 98),(R u98 Z1837 98)⟩⟩,⟨⟨(R u75 (R u65 Z443 65) 75),(R (R (R (R Z2513 u17 17) u33 33) u50 50) u53 53),(R u75 (R u65 Z443 65) 75),(R u75 (R u65 Z443 65) 75)⟩,⟨Z948,Z3320,Z948,Z948⟩,⟨Z1510,Z3908,Z1510,Z1510⟩,⟨(R (R (R Z2009 u71 71) u111 111) u119 119),Z4105,(R (R (R Z2009 u71 71) u111 111) u119 119),(R (R (R Z2009 u71 71) u111 111) u119 119)⟩⟩,⟨⟨(R Z588 u11 11),Z2767,(R Z588 u11 11),(R Z588 u11 11)⟩,⟨(R (R (R Z1179 u71 71) u95 95) u119 119),Z3613,(R (R (R Z1179 u71 71) u95 95) u119 119),(R (R (R Z1179 u71 71) u95 95) u119 119)⟩,⟨(R u63 (R u31 Z1568 31) 63),Z3937,(R u63 (R u31 Z1568 31) 63),(R u63 (R u31 Z1568 31) 63)⟩,⟨Z2077,(R (R Z4128 u53 53) u117 117),Z2077,Z2077⟩⟩,⟨⟨Z658,Z2965,Z658,Z658⟩,⟨(R Z1256 u17 17),Z3761,(R Z1256 u17 17),(R Z1256 u17 17)⟩,⟨Z1746,Z4019,Z1746,Z1746⟩,⟨Z2230,(R (R Z4158 u53 53) u117 117),Z2230,Z2230⟩⟩⟩,⟨⟨⟨(R Z191 u66 66),Z2361,(R Z191 u66 66),(R Z191 u66 66)⟩,⟨Z796,(R u128 (R u127 Z3292 127) 128),Z796,Z796⟩,⟨Z1414,Z3868,Z1414,Z1414⟩,⟨Z1854,Z4063,Z1854,Z1854⟩⟩,⟨⟨Z471,(R (R Z2619 u55 55) u59 59),Z471,Z471⟩,⟨(R u18 Z983 18),Z3335,(R u18 Z983 18),(R u18 Z983 18)⟩,⟨Z1527,Z3914,Z1527,Z1527⟩,⟨Z2020,Z4111,Z2020,Z2020⟩⟩,⟨⟨Z622,(R (R Z2880 u55 55) u64 64),Z622,Z622⟩,⟨Z1192,Z3654,Z1192,Z1192⟩,⟨(R u63 (R u31 Z1573 31) 63),Z3951,(R u63 (R u31 Z1573 31) 63),(R u63 (R u31 Z1573 31) 63)⟩,⟨Z2109,Z4132,Z2109,Z2109⟩⟩,⟨⟨Z664,Z2978,Z664,Z664⟩,⟨Z1274,Z3765,Z1274,Z1274⟩,⟨Z1763,Z4025,Z1763,Z1763⟩,⟨Z2272,Z4164,Z2272,Z2272⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),(R (R Z2456 u47 47) u64 64),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z809,(R u128 (R u127 Z3297 127) 128),Z809,Z809⟩,⟨Z1490,Z3895,Z1490,Z1490⟩,⟨(R (R Z1903 u97 97) u117 117),Z4069,(R (R Z1903 u97 97) u117 117),(R (R Z1903 u97 97) u117 117)⟩⟩,⟨⟨(R u75 Z544 75),Z2653,(R u75 Z544 75),(R u75 Z544 75)⟩,⟨Z1063,Z3458,Z1063,Z1063⟩,⟨Z1535,Z3919,Z1535,Z1535⟩,⟨Z2047,Z4118,Z2047,Z2047⟩⟩,⟨⟨Z628,Z2912,Z628,Z628⟩,⟨Z1212,Z3719,Z1212,Z1212⟩,⟨(R u128 Z1648 128),Z3959,(R u128 Z1648 128),(R u128 Z1648 128)⟩,⟨(R u98 Z2148 98),Z4138,(R u98 Z2148 98),(R u98 Z2148 98)⟩⟩,⟨⟨Z694,(R Z3017 u114 114),Z694,Z694⟩,⟨(R u82 Z1332 82),Z3794,(R u82 Z1332 82),(R u82 Z1332 82)⟩,⟨(R Z1796 u97 97),Z4031,(R Z1796 u97 97),(R Z1796 u97 97)⟩,(R (R Z2299 u47 47) u61 61)⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p1871702 ok1871702)
