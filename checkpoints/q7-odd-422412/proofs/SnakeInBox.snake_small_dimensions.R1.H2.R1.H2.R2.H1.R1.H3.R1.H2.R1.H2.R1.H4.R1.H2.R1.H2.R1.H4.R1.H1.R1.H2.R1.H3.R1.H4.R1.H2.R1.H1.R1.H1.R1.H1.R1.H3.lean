import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s2576997 : Store4 := (node (node (node (node (node (lf 155655) (lf 1515577) (lf 1657386792527921200) (lf 119859250413626)) (node (lf 119309428007063) (lf 1441187618644951072) (lf 3350935) (lf 119309428007063)) (node (lf 106113677893785) (lf 7852499029) (lf 3342661) (lf 106113677893785)) (node (lf 35737416622125) (lf 138553499295900) (lf 85771570872336) (lf 35737416622125))) (node (node (lf 17043571204103) (lf 106115288719513) (lf 68727597867123) (lf 1785946)) (node (lf 120409073885339) (lf 7047094345) (lf 3490079) (lf 120409073885339)) (node (lf 56628540137479) (lf 53332287348821) (lf 3244381) (lf 56628540137479)) (node (lf 132504104607919) (lf 12986944728738600452128) (lf 102264782405656) (lf 132504104607919))) (node (node (lf 7674638256168252850316) (lf 1548349) (lf 1693419988130267224) (lf 138553095848026)) (node (lf 10551960966121102950414) (lf 5436399631) (lf 3522863) (lf 10551960966121102950414)) (node (lf 12416524455) (lf 136354476007638) (lf 3391851) (lf 12416524455)) (node (lf 11289668611578937106450) (lf 66528037642343) (lf 123155772080156) (lf 11289668611578937106450))) (node (node (lf 47830836387863) (lf 106115557187741) (lf 2072817) (lf 47830836387863)) (node (lf 53328528777241) (lf 62128917192721) (lf 3522875) (lf 53328528777241)) (node (lf 7315267629) (lf 53332555817037) (lf 3375481) (lf 7315267629)) (node (lf 12416622771) (lf 199018852991018) (lf 1425454) (lf 12416622771)))) (node (node (node (lf 4764852231) (lf 35737953558553) (lf 1990771) (lf 136351925076026)) (node (lf 32437673631771) (lf 5839069255) (lf 3547567) (lf 32437673631771)) (node (lf 160532187676712) (lf 48934106488855) (lf 3457359) (lf 160532187676712)) (node (lf 35737416622097) (lf 6376087639) (lf 105562780467216) (lf 35737416622097))) (node (node (lf 3154255887) (lf 1531963) (lf 68727597867093) (lf 1982578)) (node (lf 85837127663781805736280084) (lf 745547) (lf 3260709) (lf 85837127663781805736280084)) (node (lf 127005875314855) (lf 53332287348761) (lf 3473761) (lf 127005875314855)) (node (lf 132504104607889) (lf 7718363235) (lf 123155503644696) (lf 132504104607889))) (node (node (lf 5570224147) (lf 68723839311931) (lf 16712016089) (lf 138553498501216)) (node (lf 87971601793174) (lf 1504253957957533710) (lf 3309875) (lf 87971601793174)) (node (lf 32438747504683) (lf 51133398212635) (lf 3342701) (lf 32438747504683)) (node (lf 133603213631667) (lf 66527500754985) (lf 136349911810076) (lf 133603213631667))) (node (node (lf 30238650327047) (lf 106115557138589) (lf 2040033) (lf 30238650327047)) (node (lf 35736342700049) (lf 63227623530515) (lf 3350935) (lf 35736342700049)) (node (lf 26941189349415) (lf 68725718605901) (lf 3219847) (lf 26941189349415)) (node (lf 1499191) (lf 7584194637) (lf 105565330604086) (lf 1499191)))) (node (node (node (lf 1812062219) (lf 35737953542169) (lf 63228563054643) (lf 119859653066816)) (node (lf 32437673615379) (lf 5839052807) (lf 3162395) (lf 32437673615379)) (node (lf 12081004712) (lf 12617996333166656798742) (lf 3277139) (lf 12081004712)) (node (lf 62126769446957) (lf 6376054815) (lf 123154966773776) (lf 62126769446957))) (node (node (lf 25840603750407) (lf 32439015923739) (lf 13724936101522781667380) (lf 123159664394326)) (node (lf 8117414157133615890572) (lf 5436448843) (lf 3211559) (lf 8117414157133615890572)) (node (lf 126456052383911) (lf 53332287332377) (lf 3162467) (lf 126456052383911)) (node (lf 63225610018867) (lf 1612345848116297766) (lf 136349643374616) (lf 63225610018867))) (node (node (lf 82814444134824463330082835) (lf 35738221977629) (lf 1711436585663037532) (lf 138553901154406)) (node (lf 35736342749213) (lf 7583965261) (lf 3522871) (lf 35736342749213)) (node (lf 3959808043) (lf 12765570287405265141786) (lf 3482023) (lf 3959808043)) (node (lf 1482805) (lf 13282196222757367775272) (lf 105563719991326) (lf 1482805))) (node (node (lf 84023517546404981246148614) (lf 1581121) (lf 1843393) (lf 84023517546404981246148614)) (node (lf 88521357631641) (lf 63228026183699) (lf 3506497) (lf 88521357631641)) (node (lf 1360113478899384334) (lf 68725987057741) (lf 3359103) (lf 1360113478899384334)) (node (lf 1396146674501828630) (lf 68727060930605) (lf 123157516910646) (lf 1396146674501828630)))) (node (node (node (lf 5033385995) (lf 66524816023577) (lf 1666395090623021106) (lf 133053792796736)) (node (lf 50031738740763) (lf 5436416071) (lf 3359007) (lf 50031738740763)) (node (lf 56628540153895) (lf 14497276054) (lf 3211609) (lf 56628540153895)) (node (lf 91882494582086001678942224) (lf 53332555735073) (lf 136349106503696) (lf 91882494582086001678942224))) (node (node (lf 96217938927759) (lf 1414162721943142426) (lf 2039929) (lf 123159932829786)) (node (lf 18144022421519) (lf 7315529805) (lf 3309867) (lf 18144022421519)) (node (lf 3825606697) (lf 103972048106303450790821912) (lf 3457383) (lf 3825606697)) (node (lf 32439284424723) (lf 15571148966) (lf 105563585773596) (lf 32439284424723))) (node (node (lf 1237015) (lf 95509714816837451367415836) (lf 16980549853) (lf 136355683172466)) (node (lf 35736342749201) (lf 6510223377) (lf 3326265) (lf 35736342749201)) (node (lf 3288703019) (lf 14765744282) (lf 3277173) (lf 3288703019)) (node (lf 4094107701) (lf 7315480619) (lf 126454441230366) (lf 4094107701))) (node (node (lf 118209782210711) (lf 35737953509409) (lf 3260675) (lf 118209782210711)) (node (lf 88521357598865) (lf 6241820755) (lf 3195205) (lf 88521357598865)) (node (lf 11812593806) (lf 139103322218715) (lf 3473791) (lf 11812593806)) (node (lf 101167352135846) (lf 62129722695729) (lf 138550679928886) (lf 101167352135846))))) (node (node (node (node (lf 141838208024582) (lf 35737953558581) (lf 1657386792527724592) (lf 123157785346106)) (node (lf 6789122479188201341064) (lf 869298094524989600) (lf 3449251) (lf 6789122479188201341064)) (node (lf 106113677893777) (lf 7852433429) (lf 3162439) (lf 106113677893777)) (node (lf 62125695688749) (lf 6510338139) (lf 86871082516496) (lf 62125695688749))) (node (node (lf 1140973575) (lf 136902151184567) (lf 66528306159701) (lf 1835104)) (node (lf 120409073901723) (lf 7047159881) (lf 3522847) (lf 120409073901723)) (node (lf 10846928735012546469894) (lf 66526426882133) (lf 3318163) (lf 10846928735012546469894)) (node (lf 132503030849681) (lf 12986944728738332016672) (lf 105563317338136) (lf 132503030849681))) (node (node (lf 1543675923) (lf 35738222026805) (lf 1693419988130267192) (lf 126458870415456)) (node (lf 10551960965571011592206) (lf 5033746447) (lf 3211569) (lf 10551960965571011592206)) (node (lf 15637749927) (lf 136354476007576) (lf 3457387) (lf 15637749927)) (node (lf 11289920813158069854226) (lf 62129454243913) (lf 126454307012636) (lf 11289920813158069854226))) (node (node (lf 30238650327059) (lf 139101174472891) (lf 2072801) (lf 30238650327059)) (node (lf 35736342732817) (lf 50033618231379) (lf 3178813) (lf 35736342732817)) (node (lf 7315365933) (lf 68725987057755) (lf 3424633) (lf 7315365933)) (node (lf 12685058227) (lf 199018181902378) (lf 131953073193006) (lf 12685058227)))) (node (node (node (lf 2617434119) (lf 66524816023607) (lf 64329148555347) (lf 138550948364346)) (node (lf 50029859676187) (lf 6912811079) (lf 3383707) (lf 50029859676187)) (node (lf 1417385) (lf 47834326425623) (lf 3490127) (lf 1417385)) (node (lf 62126769446959) (lf 778331) (lf 1179664) (lf 62126769446959))) (node (node (lf 25840603750411) (lf 33539064487979) (lf 68727597867061) (lf 2031736)) (node (lf 85837127663781805736280076) (lf 6107521035) (lf 3309861) (lf 85837127663781805736280076)) (node (lf 127005875364007) (lf 66526426882121) (lf 3490145) (lf 127005875364007)) (node (lf 8855234388183685070992) (lf 194621209362531) (lf 126454038577176) (lf 8855234388183685070992))) (node (node (lf 3422773267) (lf 68723570860085) (lf 1121530463204868280) (lf 131956831289446)) (node (lf 87971601793166) (lf 1504253957554880526) (lf 3326259) (lf 87971601793166)) (node (lf 3154485291) (lf 12765570287955625001034) (lf 3285391) (lf 3154485291)) (node (lf 102266796671155) (lf 66528037642313) (lf 138548935098396) (lf 102266796671155))) (node (node (lf 47830836371463) (lf 106115557073053) (lf 2040001) (lf 47830836371463)) (node (lf 53328528744465) (lf 63228026216531) (lf 3375425) (lf 53328528744465)) (node (lf 25841409253391) (lf 68725718605853) (lf 3375485) (lf 25841409253391)) (node (lf 31339772796967) (lf 7584194605) (lf 1490998) (lf 31339772796967)))) (node (node (node (lf 2885804043) (lf 66524816023605) (lf 1666395641519816786) (lf 123158187999296)) (node (lf 50029859659795) (lf 6912794631) (lf 3277083) (lf 50029859659795)) (node (lf 1368103) (lf 12617996332616565440534) (lf 3342675) (lf 1368103)) (node (lf 35737416572945) (lf 778271) (lf 126453501706256) (lf 35737416572945))) (node (node (lf 2080497671) (lf 1414163272303001642) (lf 13724936103172250435636) (lf 126458199326806)) (node (lf 1302559) (lf 6241755211) (lf 3309863) (lf 1302559)) (node (lf 1384489) (lf 66526963769417) (lf 3309923) (lf 1384489)) (node (lf 32439150206995) (lf 1612345848116068390) (lf 138548666662936) (lf 32439150206995))) (node (node (lf 29138736029715) (lf 68723839311925) (lf 1711436585663037500) (lf 133057014022256)) (node (lf 53328528793629) (lf 6510223433) (lf 3211577) (lf 53328528793629)) (node (lf 3154468875) (lf 1802459) (lf 3391859) (lf 3154468875)) (node (lf 3825639475) (lf 13282196226605859799080) (lf 1294366) (lf 3825639475))) (node (node (lf 100615985504407) (lf 35738222010417) (lf 3162371) (lf 100615985504407)) (node (lf 88521357631633) (lf 12470404365078758055954) (lf 3522881) (lf 88521357631633)) (node (lf 1360112928808026126) (lf 53332555702301) (lf 3383707) (lf 1360112928808026126)) (node (lf 1396146674501730326) (lf 13429788193594314162220) (lf 126456051843126) (lf 1396146674501730326)))) (node (node (node (lf 5033517067) (lf 94298575369917379513745432) (lf 1999091) (lf 136352327729216)) (node (lf 85232590831888008332066826) (lf 5973286983) (lf 3408159) (lf 85232590831888008332066826)) (node (lf 30239724199943) (lf 14497276054) (lf 3359067) (lf 30239724199943)) (node (lf 106114751783085) (lf 53332287299617) (lf 138548129792016) (lf 106114751783085))) (node (node (lf 11678122127) (lf 12617998514) (lf 66528306077785) (lf 126458467762266)) (node (lf 17044242358287) (lf 5436448781) (lf 3359023) (lf 17044242358287)) (node (lf 7046832169) (lf 136904298930391) (lf 3211625) (lf 7046832169)) (node (lf 63225878470707) (lf 15571148966) (lf 1277980) (lf 63225878470707))) (node (node (lf 17044108140563) (lf 95509714830349899516968988) (lf 1139544861982818492) (lf 138554706460786)) (node (lf 53328528793617) (lf 7583965201) (lf 3359035) (lf 53328528793617)) (node (lf 4094009387) (lf 1794202) (lf 3309941) (lf 4094009387)) (node (lf 7852204085) (lf 6644391979) (lf 131951999451166) (lf 7852204085))) (node (node (lf 100066162573463) (lf 1441187618913452080) (lf 3285391) (lf 100066162573463)) (node (lf 106113677910169) (lf 7852433491) (lf 3227973) (lf 106113677910169)) (node (lf 96768768655502) (lf 123709890977949) (lf 3506559) (lf 96768768655502)) (node (lf 101167352135830) (lf 62129722499121) (lf 105565599039546) (lf 101167352135830))))) (node (node (node (node (lf 1543626759) (lf 66524279136309) (lf 1657386792259289136) (lf 126456320278586)) (node (lf 7969822190145161576596) (lf 630857) (lf 3482023) (lf 7969822190145161576596)) (node (lf 106113677861009) (lf 1761367) (lf 3211591) (lf 106113677861009)) (node (lf 35737416622121) (lf 794719) (lf 100065222246416) (lf 35737416622121))) (node (node (lf 25840603766799) (lf 136901614297241) (lf 66528306159669) (lf 1884262)) (node (lf 102265185861787) (lf 6107537483) (lf 3178789) (lf 102265185861787)) (node (lf 10847144907794660253702) (lf 53332287348809) (lf 3375457) (lf 10847144907794660253702)) (node (lf 106114751766673) (lf 15101272273) (lf 1245208) (lf 106114751766673))) (node (node (lf 1812127763) (lf 35738222026797) (lf 1693419988130136120) (lf 131956428636256)) (node (lf 87421577519247) (lf 1504253957957566534) (lf 3162419) (lf 87421577519247)) (node (lf 15637815465) (lf 1794139) (lf 3178861) (lf 15637815465)) (node (lf 11289920815357093109778) (lf 62129454243881) (lf 131951865233436) (lf 11289920815357093109778))) (node (node (lf 47830836371475) (lf 103916399599773) (lf 2072769) (lf 47830836371475)) (node (lf 53328528777233) (lf 63227757764691) (lf 3277117) (lf 53328528777233)) (node (lf 12684992653) (lf 53332555816989) (lf 3449251) (lf 12684992653)) (node (lf 12148170901) (lf 1941613) (lf 136351119769646) (lf 12148170901)))) (node (node (node (lf 4765048839) (lf 66524279136297) (lf 64329148555315) (lf 1572928)) (node (lf 50029725442067) (lf 56630687899719) (lf 3424531) (lf 50029725442067)) (node (lf 1482921) (lf 12617996333166656897094) (lf 3539279) (lf 1482921)) (node (lf 62125695688721) (lf 6376087583) (lf 117657408552976) (lf 62125695688721))) (node (node (lf 2080497675) (lf 33539064487963) (lf 66528305913909) (lf 2064508)) (node (lf 121508719730843) (lf 614411) (lf 3326245) (lf 121508719730843)) (node (lf 100067236446375) (lf 66526426882073) (lf 3514795) (lf 100067236446375)) (node (lf 1466419) (lf 1892455) (lf 131951596797976) (lf 1466419))) (node (node (lf 5570256915) (lf 68723570860077) (lf 2072701) (lf 133056342933606)) (node (lf 87971601760398) (lf 1712209) (lf 3391797) (lf 87971601760398)) (node (lf 3959791659) (lf 12765570287955625000986) (lf 3375473) (lf 3959791659)) (node (lf 133053122248883) (lf 66528037642281) (lf 100066161770526) (lf 133053122248883))) (node (node (lf 47832447049751) (lf 139101174472861) (lf 1974497) (lf 47832447049751)) (node (lf 53330676293657) (lf 50033618214931) (lf 3408193) (lf 53330676293657)) (node (lf 1360113478899417126) (lf 68725987057749) (lf 3391869) (lf 1360113478899417126)) (node (lf 31339772796951) (lf 8389500973) (lf 117659958689846) (lf 31339772796951)))) (node (node (node (lf 5033287691) (lf 35737953443865) (lf 1666395641519816754) (lf 126456722931776)) (node (lf 32437673615371) (lf 56630687883271) (lf 3293467) (lf 32437673615371)) (node (lf 30239724216359) (lf 1769687) (lf 3424599) (lf 30239724216359)) (node (lf 62126769446953) (lf 1843297) (lf 131951059927056) (lf 62126769446953))) (node (node (lf 3154239495) (lf 1414163272303001626) (lf 139104933028083) (lf 131955757547606)) (node (lf 18144022454295) (lf 7315497035) (lf 3162411) (lf 18144022454295)) (node (lf 3288670247) (lf 53332287234073) (lf 3342691) (lf 3288670247)) (node (lf 63225878454323) (lf 1612345298024710182) (lf 86871887822876) (lf 63225878454323))) (node (node (lf 46732801122323) (lf 68723839311917) (lf 1711436585662906428) (lf 136355548954736)) (node (lf 35736342749209) (lf 7583965257) (lf 3277113) (lf 35736342749209)) (node (lf 3959775243) (lf 14765744282) (lf 3424627) (lf 3959775243)) (node (lf 4094074931) (lf 136905372803303) (lf 119857371365406) (lf 4094074931))) (node (node (lf 118208171548823) (lf 35738222010401) (lf 3187075) (lf 118208171548823)) (node (lf 106113677910173) (lf 12470512451469814947858) (lf 3547567) (lf 106113677910173)) (node (lf 96768768655502) (lf 68725987057693) (lf 3408255) (lf 96768768655502)) (node (lf 1396146124410372118) (lf 1974385) (lf 131953610063926) (lf 1396146124410372118)))) (node (node (node (lf 1171471) (lf 94300641405253634983526424) (lf 1990834) (lf 138551351017536)) (node (lf 102815008792731) (lf 7047028807) (lf 3440927) (lf 102815008792731)) (node (lf 56628540203047) (lf 1761430) (lf 3391835) (lf 56628540203047)) (node (lf 106114751783081) (lf 12986944728738600517712) (lf 86871619387416) (lf 106114751783081))) (node (node (lf 1187857) (lf 12617998490) (lf 66528305946681) (lf 131956025983066)) (node (lf 10551960966121102983190) (lf 7315628109) (lf 3457327) (lf 10551960966121102983190)) (node (lf 7046897705) (lf 123709622509721) (lf 3309929) (lf 7046897705)) (node (lf 63225610002451) (lf 1892518) (lf 117658213859356) (lf 63225610002451))) (node (node (lf 17044108140551) (lf 106115557187765) (lf 3129438) (lf 138555109113976)) (node (lf 53330676293663) (lf 62128917192781) (lf 3391803) (lf 53330676293663)) (node (lf 7315234859) (lf 1810525) (lf 3342709) (lf 7315234859)) (node (lf 7852236853) (lf 199018853187658) (lf 136350046027806) (lf 7852236853))) (node (node (lf 1253401) (lf 1441187618913452064) (lf 3293443) (lf 1253401)) (node (lf 106113677910161) (lf 6241853525) (lf 3260741) (lf 106113677910161)) (node (lf 11745411214) (lf 139103053766813) (lf 3539327) (lf 11745411214)) (node (lf 101167352037526) (lf 62129454063665) (lf 1523770) (lf 101167352037526))))) (node (node (node (node (lf 2617368583) (lf 35737953558569) (lf 16175145137) (lf 131953878499386)) (node (lf 1269787) (lf 178126521466952) (lf 3514795) (lf 1269787)) (node (lf 368681) (lf 48934106587159) (lf 3359055) (lf 368681)) (node (lf 62125695688745) (lf 6510338079) (lf 102264245534736) (lf 62125695688745))) (node (node (lf 2080514063) (lf 106115288604825) (lf 68727329415221) (lf 1966192)) (node (lf 1286173) (lf 630859) (lf 3195173) (lf 1286173)) (node (lf 10847144912192706764806) (lf 66526963769431) (lf 3408225) (lf 10847144912192706764806)) (node (lf 106114751733905) (lf 1013430876934635680) (lf 119856968712216) (lf 106114751733905))) (node (node (lf 3422740499) (lf 35738222026781) (lf 1693419987324829752) (lf 136354475212896)) (node (lf 720663361889681550) (lf 1504253957957566478) (lf 3277107) (lf 720663361889681550)) (node (lf 15637881001) (lf 51133398278219) (lf 3244397) (lf 15637881001)) (node (lf 102816619602099) (lf 66527500755017) (lf 133051376877596) (lf 102816619602099))) (node (node (lf 47832446984211) (lf 139100906021021) (lf 2040049) (lf 47832446984211)) (node (lf 53330676293661) (lf 63228026200147) (lf 3326269) (lf 53330676293661)) (node (lf 1433647) (lf 68725718605909) (lf 3187075) (lf 1433647)) (node (lf 16443154611) (lf 8389533805) (lf 102266795671606) (lf 16443154611)))) (node (node (node (lf 1006739467) (lf 66524279136281) (lf 64329148424243) (lf 117660629778496)) (node (lf 50031738724379) (lf 6912925767) (lf 3211543) (lf 50031738724379)) (node (lf 1482925) (lf 12617996333166656897046) (lf 3162451) (lf 1482925)) (node (lf 35737416605713) (lf 778327) (lf 119856431841296) (lf 35737416605713))) (node (node (lf 3154239499) (lf 33539064422427) (lf 13724918087124272185396) (lf 119861129461846)) (node (lf 8117414157133615939732) (lf 6107521035) (lf 3162407) (lf 8117414157133615939732)) (node (lf 126455515512999) (lf 66526963769429) (lf 3539297) (lf 126455515512999)) (node (lf 32439284441139) (lf 1612345848116297798) (lf 133051108442136) (lf 32439284441139))) (node (node (lf 5570453523) (lf 68723570860061) (lf 68727329366109) (lf 136354877866086)) (node (lf 1318945) (lf 6510223437) (lf 3424567) (lf 1318945)) (node (lf 32438747488267) (lf 12765570287955624935450) (lf 3457393) (lf 32438747488267)) (node (lf 133053390684339) (lf 13282160193960348811304) (lf 102265185058846) (lf 133053390684339))) (node (node (lf 47832446984199) (lf 9298010295745849426076) (lf 1974465) (lf 47832446984199)) (node (lf 53330676293649) (lf 63227757748243) (lf 3440961) (lf 53330676293649)) (node (lf 1360113478899417102) (lf 53332555767837) (lf 3416479) (lf 1360113478899417102)) (node (lf 1396146674501828646) (lf 68727060930637) (lf 119858981978166) (lf 1396146674501828646)))) (node (node (node (lf 2885902347) (lf 66524816023593) (lf 1666395641519685682) (lf 131954281152576)) (node (lf 50029859659787) (lf 12027736550504451858438) (lf 3490077) (lf 50029859659787)) (node (lf 56628003282983) (lf 14497276054) (lf 3490135) (lf 56628003282983)) (node (lf 62126769446929) (lf 53332555800657) (lf 133050571571216) (lf 62126769446929))) (node (node (lf 3154370575) (lf 1414163272302936090) (lf 138555110105268) (lf 138552827412566)) (node (lf 18144022454287) (lf 6241787981) (lf 3244331) (lf 18144022454287)) (node (lf 3825541159) (lf 66526963769369) (lf 3424615) (lf 3825541159)) (node (lf 63225475784723) (lf 1900775) (lf 102265050841116) (lf 63225475784723))) (node (node (lf 99516339658901) (lf 68723839311901) (lf 1711436585126035516) (lf 138554572243056)) (node (lf 53328528793625) (lf 7584096337) (lf 3309881) (lf 53328528793625)) (node (lf 10994520702001000833034) (lf 14765744282) (lf 3506547) (lf 10994520702001000833034)) (node (lf 7852171315) (lf 136355549880488) (lf 123155906297886) (lf 7852171315))) (node (node (lf 118209782161559) (lf 35738221944865) (lf 3195139) (lf 118209782161559)) (node (lf 123705863954589) (lf 5973385299) (lf 3178821) (lf 123705863954589)) (node (lf 11812593830) (lf 105181121517887267174711324) (lf 3441023) (lf 11812593830)) (node (lf 100617327796375) (lf 62129722695761) (lf 136351656640566) (lf 100617327796375)))) (node (node (node (lf 1140973579) (lf 94300641436780481642561560) (lf 2007157) (lf 1753174)) (node (lf 120407194837147) (lf 5973352521) (lf 3473695) (lf 120407194837147)) (node (lf 56628003266567) (lf 1777753) (lf 3490139) (lf 56628003266567)) (node (lf 106114751783057) (lf 12986944728738600517664) (lf 100065759117336) (lf 106114751783057))) (node (node (lf 97316510998665) (lf 12550815898) (lf 66527500640313) (lf 136354072559706)) (node (lf 10551960966121102983182) (lf 5436432399) (lf 3506479) (lf 10551960966121102983182)) (node (lf 11879653543) (lf 136903762043033) (lf 3342697) (lf 11879653543)) (node (lf 63225878437907) (lf 1908841) (lf 119857237147676) (lf 63225878437907))) (node (node (lf 30238650343447) (lf 106115557187757) (lf 2072825) (lf 30238650343447)) (node (lf 35736342732825) (lf 62128917192777) (lf 3506491) (lf 35736342732825)) (node (lf 4094042157) (lf 53332555817045) (lf 3252619) (lf 4094042157)) (node (lf 93091568025198314593337364) (lf 199018853187626) (lf 138549069316126) (lf 93091568025198314593337364))) (node (node (lf 48932092846103) (lf 1441187618913386528) (lf 3326211) (lf 48932092846103)) (node (lf 123705863954577) (lf 7852466261) (lf 3293509) (lf 123705863954577)) (node (lf 1450033) (lf 138553499295962) (lf 83572547584016) (lf 1450033)) (node (lf 100617260679318) (lf 1657386792527921232) (lf 117660227125306) (lf 100617260679318))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x197e16b83850589 0x13ac330c5730931 0x19962b984ea8cc7 0x195432283370b59) (w 0x13ce24484f28ccf 0x13bc2b1c5650ac5 0x19a604c860289df 0x110225dc5730975)) (q (w 0x1984292466b8782 0x122c2b8845c8cdb 0x19be2b985248917 0x1494338c5730ae1) (w 0x19d61d1867388ba 0x164a26dc57309b5 0x14e233bc64b05c2 0x19e61da8539890a))) (q (q (w 0x1174338c6710ac1 0x19f610081fa8cf7 0x153233fc14307ad 0x1a0e2b886818ae6) (w 0x5b2251c4890945 0x12ec2a64685823a 0x1a260c582808d0f 0x121c345c57b08b9)) (q (w 0x1640fd468d8942 0x1a4604c80be8d1f 0x1012349c15102dd 0x3fc066443f887e) (w 0x12942b384c48d2b 0x7ba0e1c1090386 0x92413d44c58416 0x10ac12584528d2f)))) (q (q (q (w 0x1a6e26d84ea8d33 0x13c434ec52d0a55 0x1544284469f8742 0x142e296850a8a13) (w 0x120c26744bf897e 0x133e33683a08907 0x13b62b6856f09d9 0x146e29285730a35)) (q (w 0x1372350c0a10c41 0x1a842fe44dd8ade 0xa1c24085008d43 0x15dc22e46a3895a) (w 0x1a9609581768aef 0x187a353c4850979 0x13bc22246a9871e 0x14562b285148d57))) (q (q (w 0x15e224cc6810931 0x12f622e84bd0aa2 0x1224260468182e2 0x17b419385f68983) (w 0x15bc2b645ed8be2 0x128624384a08d5b 0x17c4309820b0c8d 0x134c2b484a68d5f)) (q (w 0x14ac1d044d38212 0x66c0884487890e 0x71423d84c68337 0x13dc143447b8952) (w 0x42424084ac898f 0x66e0ce819a8903 0x12b60b884bb0a49 0x141a295c0a30c41))))) (q (q (q (q (w 0x15bc28e45078ae6 0x1ac6095817c8ae7 0x1ace12482470b95 0x117413f86650ae1) (w 0x1ad61e083b28ccb 0x15ea35bc4d30439 0x1a34060457b8a5a 0x9740e3823a8d1b)) (q (w 0x1216242854e8d73 0x1704324836b0c71 0x93c0a882368a9f 0x15562b285548d77) (w 0x1d435ec0f10191 0xd6c04f83808d7f 0x158422346c186a6 0x1b161c286228d87))) (q (q (w 0x1a6e13e869b0469 0x1294363c56708e5 0x54c364c1090006 0x108c222414b8296) (w 0x1b2e21085dc82a7 0x5ca2a9c56f0aa5 0x90422946cd82a2 0x1b2e36585de8d9f)) (q (w 0x11ce23a84730005 0x16c220bc421082d 0x179223ac2090416 0x13822f2c60902a2) (w 0x4741da44898912 0x1b4626d856a89c3 0x18aa369c20b0ba1 0x1b5e30686d58416)))) (q (q (q (w 0x4c22a1c5510a85 0x4c60bc817d027e 0x15022a8c1bb0469 0x122411945418ade) (w 0x1a1e343816e8db3 0x143e27b85670a1d 0x62c2f181890b29 0x44c0f945e382ce)) (q (w 0x1b761f384568db7 0x100a36fc20f0c35 0x159429b46e187ce 0x1b8e12785b88a6f) (w 0xf82372c3a90c29 0xe2c31046e78a86 0xc36384f68dd3 0x6e436444f7850e))) (q (q (w 0xcec18a46c7835e 0x1bb609781f88dd7 0xd4a351c6a30211 0xb841d146ef86f2) (w 0x11ee23d81088de3 0x126a379c1c90839 0x4ac1de46f58ade 0x117433884448def)) (q (w 0xe7a338c421088b 0x15cc2ba46738ce6 0xd2e22e834b0df3 0x1bee15282ab09ed) (w 0xf72355c6ab04f9 0x26405e46fd87ce 0x1bfc37a851c8dff 0x13da28ec099069e)))))) (q (q (q (q (q (w 0xd3a37ac2ed05c6 0xe8a045c2a90116 0xb6405f866d8cda 0x22405e4701804e) (w 0x1c161b1834e8e07 0xffa383c0f90199 0x32a384c3c305be 0x19b405e470b813e)) (q (w 0x1c3616983a28cdb 0x15ee22e857b0a2d 0x15d422e470f8622 0x1c4e1b186728e23) (w 0x15b62b6856f0ae9 0x1c56228857588ba 0x114a280c501050d 0x19bc1ce47178ad6))) (q (q (w 0x14b428b45718ae2 0x19be036870e8a2f 0x8e4387c4890af9 0x13d4268471988ba) (w 0x11740f8857d09a3 0x11742b6845289eb 0x1c6e26881f48adb 0x2f238ec31f0629)) (q (w 0x1a0c22e471f80da 0x1c861e083ae8d07 0xa1a391c1290771 0x19fc1de44fb89f6) (w 0x26411c467f876e 0x1c9604c834e8473 0xc5418e80770685 0x13fe27f82868687)))) (q (q (q (w 0x106c20e81e7086d 0x15c62b8845c886f 0x147a287c50f050d 0x1c3c22e451f8a5a) (w 0x1c9e03681f08e1f 0xd32394c70f0469 0xb1237cc45d0df2 0xa3c32f472b851e)) (q (w 0x1cb601380be8cbf 0x1c1237fc38d0dfd 0xe4c38047058706 0x1c4e1c187128e03) (w 0xa336c3870cd9 0x11fc001447d88fa 0x11de23b800288ff 0x142001c4790005))) (q (q (w 0x12940844051891a 0x1236253810888f3 0x422252c4a90211 0x13340ef41098956) (w 0x129e27c828683bf 0x1172143c4fd050d 0x15e422e44a98afa 0x77e2b781de88bb)) (q (w 0x125a028c56500a1 0x159c29844978a5a 0x13362b385028957 0x12ba248c5670921) (w 0x159c25a44af8ace 0x11de2b48476896b 0x129a246c5690919 0x157c27d44a78ad2))))) (q (q (q (q (w 0xe2a5800289f3 0xa1a252c54b0949 0x148c24a42878a96 0x11f6291847c892b) (w 0x132a27dc52309fd 0x13a426c44cb89d2 0x139e27484e689b3 0x1c7a23fc4e908fd)) (q (w 0xe3428e44e98722 0x13fe06d870089fb 0x13ea281c3910cdd 0xb2a28ec32b0646) (w 0x14241a883130176 0x15dc22e85730a2a 0xaa439545238e22 0x114c13984428a5b))) (q (q (w 0x121435685610802 0x14c622e87110916 0x1a8a2a5c24704f9 0x13aa2afc3c70792) (w 0x1a0c20145658916 0x132623e84c88acf 0x13da2b4c2550901 0xa022b7c2910512)) (q (w 0x53435145798aca 0x19be0d6867c8afb 0xc5a2b3c3e70acd 0x21c1ab467d80ee) (w 0x1a2c25080bc8e03 0x8c14982c88e3f 0x1cbe17886fa8e57 0x1152398c4f304f9)))) (q (q (q (w 0x159413e47338ad6 0x1cd620784548acb 0x1a3a39bc0590635 0xa2437d468f835a) (w 0x14ec1e747398522 0xf9c2b6473b891a 0xfc41f786a28adb 0x1a0e34183fe8e7b)) (q (w 0xbd239fc3e707fd 0xaa41a5450f8a1e 0x15c616b85708697 0x11423a0c4810a91) (w 0x76c218445187ce 0xb12218c441088e 0x11fa3a1c2b70566 0xb241628015000a))) (q (q (w 0x1d1e04f83588e8b 0x1d26201815f08a5 0xdde27c852106ed 0x148615e82b307b9) (w 0x11423a5c4810a7d 0x12cc09244518842 0x98e131823c8e9b 0x2f23a6c47d0e99)) (q (w 0x13ac14044cf899e 0x1d4612486648e9f 0x11523a9c28f0619 0xfbc1ff4755887a) (w 0x121e243868a8eaf 0x7fc0fe81e1039d 0xbbc032831283c3 0x1d6e124827c8eb3))))))) (q (q (q (q (q (q (w 0x4923aec24904fd 0x12d40ab475f8962 0x155420944b588f2 0xb9c39744138aee) (w 0x15ec17587528e5f 0x1cfe16b873e8af7 0x6660cc848d0985 0x112e20f82010895)) (q (w 0x1412261c42108a9 0x6542404505894e 0x4641d847538322 0x1b406041198792) (w 0x13ec2ad842e8793 0x1bfa17fc2ff0ec3 0x4d43af476380da 0xf561ea83b68ebf))) (q (q (w 0xeba3b2c4fb0ab5 0x5541f147678542 0x155e28b85568ed3 0xe8c22383fd0501) (w 0x122c34e856309d6 0xc3a3b5c68b0aee 0xbac186476d85d6 0x1dc624482368edf)) (q (w 0x3323b9c1cf03f1 0xb5c202477580e6 0x1de60a283d68eef 0x1dee21584290e79) (w 0xea3bec2d70741 0x8642fb403b82ce 0xd8c34f875c8eff 0x1d7612784568d3f)))) (q (q (q (w 0x1cf61e583cd0e79 0x1e06048809508fd 0x1e0e109825304f9 0x94c13e81db08a9) (w 0x6040c284788f0b 0x24c04b847c8f0f 0x6040c281088f13 0x28e051835a8f17)) (q (w 0x32a3c6c1a102ed 0x10c23c7c09d01ee 0xaa41a744318eca 0x1abc19f85a88f23) (w 0x3942da47938412 0x1aec36886dc8f2b 0x44c1de4797849e 0x1e6e0dd84148f33))) (q (q (w 0x1a1a3cec54d0809 0x1922343c6e102a2 0x79c0e5479f8dfa 0x114a0e5c41d0836) (w 0x56c36441e787da 0x1e8e09581fc8f43 0xedc1de81430259 0x1e4e3c985f08287)) (q (w 0x8f411f825d0399 0x9760e781fa839b 0x784097810d0282 0x47c08b86c8825f) (w 0x47e260816c822f 0x8ca0a0c1bb03dd 0x114a0f0c1af0496 0x12c409347a587ce))))) (q (q (q (q (w 0xea420a47a788ee 0x10d621a841a8f53 0x1a323d5c2db0809 0x1b418747ad806e) (w 0x1ec61ba839e8f5f 0x12a23d9c2d7058d 0x1ed612486d98db2 0x12e60ab847d0971)) (q (w 0x1ede1b183650b95 0xc723dcc2d70745 0x1ef62f587bb80f2 0x5e23dfc2a90589) (w 0xe42c547c1833e 0x16fc1ba86408f87 0x10842cb47b78f6e 0xea42f947c58b36))) (q (q (w 0xaac15286f48f8f 0x153e3db854e8557 0x10623e4c3c10801 0x2841ab47cb8aaa) (w 0x1a0e1f386828f9b 0x17523e7c15107bd 0x12fc0b847d186c6 0x3b41048578897f)) (q (w 0xea433c845c8fa7 0x1694196862a8cf3 0x1f5e18e861e8fab 0xd521d9c28f0765) (w 0x155c20c47d986ba 0x1f5a2abc2eb0eda 0x71c08847db80f2 0x19ee33d866a8fbb)))) (q (q (q (w 0x187a3efc2d70be9 0xe3439247e180f2 0x1ebe1c887ae8e4b 0x22a3b6c3890ed9) (w 0xe2c296408b8716 0x1cb61c9872c8a5b 0x1d62348c38d0d21 0xe441e447598722)) (q (w 0xf2613887928723 0x15ea3c9c3870d15 0xe0c34f457b8716 0x148e1c985228d3f) (w 0x1eca3b7c3890edd 0xe143be47b3870a 0x15c61c285708efb 0x17821a5c38b0695))) (q (q (w 0x91c33241a18342 0x192406985ca8fc7 0x1f9e1d483b08fcb 0x16e23f4c28f0ca1) (w 0xf5c1dc47eb81c2 0x19441e0865c87af 0x9a413581108fdb 0x1fc616d85908fdf)) (q (w 0x1a523a5c74b07a1 0x1f6c30f47f38072 0x18a4210862c8fb7 0x1fde15483e28feb) (w 0xd4a3fcc07703f5 0x1fd431547fb86ba 0x195c21086528feb 0x1ffe0ad84b48ffb)))))) (q (q (q (q (q (w 0x110a272c4a509c9 0xc24948018782 0x200e02c831c8927 0x5e2402c05d08fd) (w 0x9943ee48078346 0x1f72132c23f047a 0x7e23eec1a5034e 0x15d426148098256)) (q (w 0x1cce24587328aeb 0x1a4a405c1bb03e1 0xaa431c480d8982 0x13f615484fc901f) (w 0x179a408c11302ed 0xd94310481382a2 0x162a40ac5bb0c46 0x17f2072c5bb01ca))) (q (q (w 0x47c254481782a2 0x206603681f2823f 0x9fa40dc2010505 0x76c084481d8316) (w 0xf9c3e7481f826e 0x15e610585789043 0xb22411c039100d 0x44c1eb4825851e)) (q (w 0x20a61b684fa904f 0x1d5a2b4c2530ad1 0xdb4280475785ba 0xccc386482b86e2) (w 0x20a61b888288e1b 0x1d2a299c5330755 0x20be16f882d827a 0x1202418c00b0249)))) (q (q (q (w 0x1dda419c20d040a 0xe406547778a9a 0x11e42578124906b 0x20e62a183de906f) (w 0x1a3241dc09508e5 0xefc1dc483d80b2 0xf9c41c845c907f 0x1dc63b884a89083)) (q (w 0x15961c380dd0ac9 0xd6a3d5c1970f55 0xf641a74843810e 0x740bc43d988ae) (w 0xb841ba8486908b 0x11ca318c6c50c62 0xa7c27b484780d2 0x3c1818043000a))) (q (q (w 0xe7c1d084550576 0x2ac05480bf017a 0x125c250869d0ad6 0xdd411a84df09b6) (w 0x3e1c3824f0112 0xe1c04c8363099d 0x2a617d84328087 0xf4a055c4af08f1)) (q (w 0xaee1d883b5053a 0xc0e0b980bb03e9 0x20ea1dac1150d91 0x10ce23c83d38122) (w 0xc0c126811b022a 0x130438c823303c2 0x456254848909a2 0x115224bc063108d))))) (q (q (q (q (w 0x54436c445586c6 0x1054054841889b7 0xc4015847c8153 0x100415083d08057) (w 0x1b660af81630806 0xce2392c2a90e49 0x210219cc4a70a32 0xea420c45198752)) (q (w 0x211e1ae86729077 0xfca0a3c1470e45 0xad41f947238e82 0x21262ae80a88e83) (w 0x1304349801d0199 0x21360c587509097 0x1e2a427c0370d21 0x1640fe478b8056))) (q (q (w 0x21460b980c10226 0x171e2e384210b95 0x7122e5c02902dd 0xd8c31f41c58992) (w 0x5e42f044c98cba 0x21561b1862090a7 0x195242bc3270c55 0x12c0e248598efa)) (q (w 0x7160bb85e08097 0x96242dc1930501 0x1c7a272c1d509ca 0xa3c270485d80b2) (w 0x2186101847890bf 0x1652431c0370bc1 0x1cca432c2d905ae 0x1dfc2cf473386c6)))) (q (q (q (w 0x1b7c2d1459f88ea 0xdc060447588ea 0x1dfe0c586648dbf 0x219e28f83070699) (w 0x123a340c11d0d01 0x1c7a038c07108ee 0x123e339868b10ce 0x219e2cd83630b1d)) (q (w 0x14023e8c7d10bbd 0x131a1b7c37306de 0x2642474373865e 0x21a604c871e891f) (w 0x12fe08e84bf1049 0x7f2435c1290ee5 0x5ba436c1130402 0x21b4140422f845e))) (q (q (w 0x24c27b486d82e2 0x15cc158834e90df 0x21c61b08711090e 0x17aa439c5691055) (w 0x1643d6487580da 0x21e604c85e690ef 0x15e23b0c2a10ec1 0x6ec394487b8316)) (q (w 0x21fe04e823c90fb 0x1cbe1a7872f0699 0x10621d9c11d0765 0x18b2440c1bb05d6) (w 0x15c0e748838492 0x87e269821e910b 0x16e2172c2e509ed 0x54411c44d381a6)))))))) (q (q (q (q (q (q (q (w 0x22e1b2808a8473 0xabe04b82af06a1 0x1f9a045c08b0b6d 0xdc2e94887823a) (w 0x34c06d85809113 0x177404486ba9117 0x1aee304865d0b92 0x181a3f2c7e50bbd)) (q (w 0x1a442ef488d82a2 0x1e542c1488f8c16 0xdc2e745839116 0x222e1d487ce8f2b) (w 0x224606e80d70b45 0x167606e80ed0b39 0x1822030c0610f59 0x162a449c63f0132))) (q (q (w 0x3842dd40eb81d6 0xdd42e440e18b4a 0x195c1ba85c4912b 0x225644a865c912f) (w 0xe7c1d082d70ccd 0x98443f4899872a 0x40c0d2828290ff 0x69606b85d28207)) (q (w 0x158c38a83f70881 0x35c03043f78aee 0x10c6180843080c3 0x10da06bc0d70f59) (w 0x88c21b489b88d6 0x227e16b8674913b 0x94170818d0d0d 0x223e44786408d0f)))) (q (q (q (w 0x1902081c26b0205 0x1e5a135c60b0132 0x35a3cbc3750112 0x1843eb40d780b2) (w 0x3c2e4406181ae 0x194a06bc6090cba 0x1952450c6570ce2 0x182432e85990d0e)) (q (w 0x171c33585c29147 0x229e0a8860a914b 0x193c2f285190ca9 0xc6a28cc65d0cb2) (w 0x4344354659863e 0x161c1f3888a90d7 0x165e2ca85970b36 0x19dc2ca87c50cd5))) (q (q (w 0x1a841ab46778b32 0x1a8624586c286af 0xfdc1ce46c38782 0x10c21fbc68b0d3a) (w 0x19ec2b082dd05be 0xf0424586750ce6 0x18603085d28863 0x36c2c5488b8b4a)) (q (w 0x1bc40c684ac9153 0x3c2e244ad804a 0x44c25686570c0e 0x20f40fd81fd035a) (w 0x1e5c2e4400f804a 0x209c08f44ad8caa 0x9bc14146f182a2 0x78c43b81fa904f))))) (q (q (q (q (w 0x225644a867290ef 0x135c10d83e70d31 0x11041e583cd1052 0x122c1fb85610ad6) (w 0x16bc2d884210ce2 0x16be2d085b30b5a 0xfc043885d0105 0x18aa01fc0b1015e)) (q (w 0xdd41fb408388d6 0x16042ca859b0f8a 0x3e2c18895001e 0x47a057c0d30b75) (w 0x44c141817f102e 0x16bc080886b07ae 0x18444d846f08d6 0x21ac3f781e904e2))) (q (q (w 0x1bc42db40b19136 0xfde08f88a706ea 0x10400e883d04b9 0xa0c43b826f02ca) (w 0x19d416683f702fe 0x21ac1eb81130ce6 0x16bc058800f020a 0x18444d846f08d6)) (q (w 0xa0a020c1e904e2 0x122c0bf856b0d9e 0x16dc2e383e70de2 0x34c3f285c50b92) (w 0x2c400781050082 0x21ac237846b0b5e 0x9c41ca81e91136 0x94428400f80c2)))) (q (q (q (w 0x1c3c35d404181b6 0x1fe444280848163 0x215c30f407780ee 0x19f430f407780ee) (w 0x17fa12ec32702cb 0x15fa137c6370d0e 0x16842d985ad0d0e 0x16341378634859b)) (q (w 0x228c19382cd0cfa 0x12b4304426f863e 0x1e5c2ff42cd8cba 0xc9c31a85bd0c6e) (w 0x1da166c67d059a 0x16941668105063e 0x11bc235889b04de 0x3e030800f063e))) (q (q (w 0xf04170818d0809 0x6b412e80d680ef 0x1c22137c31f0dda 0x1354252828707e2) (w 0x1a84214842b0436 0xf043ab85610cd6 0x35a143c48b0a9a 0x209a06bc5c901a6)) (q (w 0x42e086810b034e 0x164a166c1cf0dd9 0x192c30286510d0e 0x16541f387c887ef) (w 0x2234020442b8b36 0x9441e404180ee 0x4fc21581fd01b6 0x1de245854d02fe)))))) (q (q (q (q (q (w 0x181432887970b85 0xe6401f44ad8c96 0x193422886e106ba 0x15ac2a6864b0ca2) (w 0x97226ac17f0916 0x211c01f425d863e 0x194c3fe87a8807f 0x1a4c05b87188aff)) (q (w 0x229c30584a90982 0xfc2bf87c907ce 0x5fc0d584d504ba 0x15c23782830a32) (w 0xb340d6810f04d2 0x153408081670dda 0x11ac38885530916 0xfdc0208596807f))) (q (q (w 0x193421087a48083 0x196a02bc64b0ca2 0x19ac1d882870816 0x15842bb85370782) (w 0x135c10d410f8916 0x15fc261882903a6 0x43c32b86531142 0x187c1878311051a)) (q (w 0x7a40fd87f900b2 0x1a2c28b856b04e2 0x122c23787110aa6 0x146412e8057039e) (w 0x4fc141846f0482 0x43409987730226 0x11ac245856b007e 0x3c03081670202)))) (q (q (q (w 0x10201fc89b1116 0x1284260854108de 0x1a2c25487110a9a 0x3c23580b10916) (w 0x1ee2020c03f1136 0x15e245852504de 0x15c069839b1149 0x154c2bf83c1080a)) (q (w 0x122c388854d0ac2 0xa0c06b84ad02fe 0x6b40f1846b08de 0x41408586ed059a) (w 0x222c44d803f0082 0x1b82007c00f02ce 0x3c2e9403f85c2 0x3c11085a4801f))) (q (q (w 0x19f2007c46500c2 0xf9c38a4041863e 0x4a40a283b880af 0x5c4012858a80c3) (w 0x12a426081110206 0x1ae4130828302fe 0xa0c03083d70226 0x88421c82610202)) (q (w 0x16ec1ba845080c3 0x2c631686270c52 0x10dc030848b0ad6 0x20c445846f0872) (w 0x10ac2c940d7801e 0x21c05f80250217 0x19dc1708896804b 0x122c2b086730cea))))) (q (q (q (q (w 0x16f43188636821b 0x434193858d0c6a 0x10da087c439072a 0x40414141298872) (w 0x104086410184c2 0x941324041821e 0x104110810102fe 0x1a2c250848b0a9a)) (q (w 0x35c094843908de 0x9600780831116 0x88408080770c49 0x3c04180d708de) (w 0x10e4020888b004a 0x222c06b812908de 0x97c14140258106 0x1bb40e381110fba))) (q (q (w 0x1de08282210083 0x1dc0d381010161 0x884245856b004a 0x3c445812908de) (w 0x9604180d702ce 0x1534085846f00c1 0x404237817f0916 0x9406d82210b06)) (q (w 0x18600780831116 0x59c00780cf0081 0x1714120856c8083 0x40414187e50b8e) (w 0x35c2378041034e 0x33c069843700c2 0x10e44458221004a 0x119400783950106)))) (q (q (q (w 0xefc1db400f8ba6 0x108433d84410c4a 0x15dc2b1846b0c56 0x18a43dd861f0652) (w 0x19ea012c46f0c4e 0x942d240418842 0x9644d800f0c5a 0x73c0f283410109)) (q (w 0x11ac03981fb0f76 0xe54012889b01f6 0x18644e8025801e 0x189431586c30c4d) (w 0x1fd419b844480ef 0x88410085a50c56 0x96012822300c2 0x1692030c0750b49))) (q (q (w 0xe3c412408380e6 0x2c61c587be810b 0x1c32069c38d055d 0xe1c26740d7870a) (w 0x43608386d88217 0x1e42087c3930f59 0xe242ab41298716 0x4fe1c187328267)) (q (w 0xb1a0a2c38b0e5d 0x15fc32541ab85b2 0x98411e41c78caa 0xf9c2108714839f) (w 0x18ac313862d0c52 0xe5443f80a30a9e 0x11bc012800f08d6 0x3e23280250de6))))))) (q (q (q (q (q (q (w 0x19ca012c3a90c49 0x3c31141d38ff6 0x79614785d883c7 0x188a0fdc37b0f99) (w 0x11c40f1421b88e2 0x1db4147863a83c7 0xb6c04242218622 0x97609583d68447)) (q (w 0x97e2ff83270c05 0x996319832d0b55 0x18da137c6f70bc1 0x8d2143c649064e) (w 0x409342af8112 0x4d424681c30962 0x8dc0b9815f03aa 0x1a9c0a886930472))) (q (q (w 0x26424d849f09ba 0xea414787208003 0x18d419386448387 0x97c30442cd8caa) (w 0xdc000884e84bf 0xb8642785d68003 0x1020f1c1e30bc1 0x18a43128627064e)) (q (w 0x1194237862b0c5a 0x10dc23883430c3e 0x78c37b821b08ca 0x78e16b80848083) (w 0x86e30682190b49 0xd06448859d0ba1 0xe0e30680ef0f85 0x18341c2c0ed0b49)))) (q (q (q (w 0x1cc1c180cc870f 0x3742e94389819e 0xe4383438b8c1a 0xf042458776871b) (w 0xe1a1c7c18b0c4a 0x1cc2e943898712 0xee604e85ba8763 0xc9c1fbc3430c3d)) (q (w 0x174c1d880c88817 0x1742228c0ed0b4a 0xec42d2449f89a6 0x18341c785e08763) (w 0x1f221c7c6270082 0x1d4c240866502c6 0x85c10983010a02 0x122c2a686c30cf6))) (q (q (w 0x19d433982dd05be 0xe54020860d0816 0x3742da44ad8c4a 0x176224fc49f01ce) (w 0xe2a267c61501ba 0xe3c02084ad0712 0x20ea1c4c62b0c4e 0x85c42d438f85d6)) (q (w 0x18741ba85b8895b 0xc9c1ca83f689a7 0x18942bd83f689ab 0x13541ca86210c52) (w 0x74e1ca840b03a6 0xe240e98461086d 0x2cc228860c83a7 0x39c1dc440b819e))))) (q (q (q (q (w 0xaa416544518c1a 0x334284801d051e 0x188407683b108ba 0x2cc1fb860d0c4a) (w 0xe5606783950082 0xe54020838b03a5 0x39c2dd439583a6 0x102c306809f0763)) (q (w 0x1040e983950716 0xb9617782e483a7 0x137c13e866f0469 0x11c4362439589e2) (w 0xe4e1c985d287ef 0xe4e1c987bb0d51 0x21aa205c18b0801 0xcec3154147828e))) (q (q (w 0x135e1a986e889ab 0x1aaa1c9c3930bd5 0x16ec210825701be 0xde418f86290c5a) (w 0x10da26fc6c506f6 0xfdc30644f186f2 0x169410784f109be 0x1ba436284d5067a)) (q (w 0xe4e18a84d70726 0x1aa21fbc0750719 0x95c36e43938726 0x1b14234839289ab) (w 0x135e08981408727 0x5260a781490d8d 0x19020a7c4750bd1 0x2641a644758252)))) (q (q (q (w 0x1c942ed434d8726 0x1ab43aa44df8c7a 0xe4c38886730aca 0x47425e817289e3) (w 0x10ec34144bd8726 0xe4c16b857100ae 0x14661f3864480af 0x18f22abc0290b15)) (q (w 0xaa437e456385ae 0xb8617086388adb 0x175a2bdc3c10f55 0x127c30985c101a2) (w 0x15fe16b85da893f 0x9ea2c1c21308f1 0x1bac1bf458d8316 0xdfe20d8459086e))) (q (q (w 0x11662dd80df0b49 0x1afa276c4ed1039 0x14643244595813a 0x13b627686dc8a33) (w 0x17d2080c2270201 0x11fa2cbc64b023a 0x1d4383459d80c6 0x191c06e85dc8b57)) (q (w 0x16be1c986f88b5b 0x130e11a86d10985 0x7fc10081ad0d35 0x2f2095c12b0f46) (w 0xe4c06040bd8726 0x7fe1c9830c8183 0xe7a186c3930745 0xe4c05f439f8726)))))) (q (q (q (q (q (w 0x30e1c980c2817f 0xe821a7c393069d 0xe4c1ce43a18726 0xc461c98310873b) (w 0xc3a189c3930625 0xe4c1a8430f8726 0xb1e1c982c686a3 0xb12164c3930591)) (q (w 0xe4c16542c58726 0xe8e1c9868c8597 0x19c22d8c3930ce5 0xe4c38145b58726) (w 0x13d61c984f48b7b 0x1112245c3930915 0xe4c29844458726 0x12a61c984a88a63))) (q (q (w 0x1c422bbc3930aed 0xe4c34545c38726 0x11761c9845c8b8f 0x1c622ffc3930e89) (w 0xe4c38f46318726 0x18de1c9872a8c67 0x1d42326c3930e85 0xe4c33a465b8726)) (q (w 0x19be1c987b48cd7 0x19e2338c3930d05 0xe4c20946738726 0x19d61c987d28827) (w 0x121a33bc3930fc5 0xe4c33d44878726 0x15d61c985748cf3 0x15e233dc3930e51)))) (q (q (q (w 0xe4c42045798726 0xf661c983d88d07 0x159a26dc39309b5 0xe4c42645678726) (w 0x19961c986648d0f 0x47a08ac3930229 0xe4c247411f8726 0x1a061c98680891f)) (q (w 0x21c225fc393097d 0xe4c3b8468b8726 0x1a6e1c988988d1b 0x1dfa354c39310f5) (w 0xe4c43e46ab8726 0x10c61c984308d73 0x1b0a007c393001d 0xe4c11046bb8726))) (q (q (w 0x6ae1c981aa8443 0x1ec203bc39300ed 0xe4c35046bf8726 0x1061c980408d43) (w 0xe220e9c39303a5 0xe4c44f43898726 0x1b161c9876a8d87 0x1b7a367c39310d1)) (q (w 0x147c2e343938726 0x1b660be85e08da3 0x1b7e00e802910a5 0xd6a374c5170621) (w 0xd4c1bd86ed814a 0x1be601380c08de3 0x1c0e19883350a01 0x15341d082bd0805))))) (q (q (q (q (w 0xb2216ec2dd0a4a 0xd841d04707806e 0x22405f470d859e 0x1c4602d847e8e1f) (w 0x1c5633085250619 0x1c6617c804d09ed 0x5c00581370f41 0x2fc0b8816f008a)) (q (w 0x76425184c10182 0x27407980c8808b 0xa04022827e8e3f 0x1304436404589e6) (w 0xcfc18d472589e6 0x171c34e839c8637 0x128c254439d864e 0x170a395c0c30e53))) (q (q (w 0x544318472f8d5a 0x3ee07d80c88e67 0x1dba3a1c57306a1 0xbac1a847458a2e) (w 0x1d560dd86068ea3 0x7d20a7c59f029d 0xc5430f459f8376 0xb1c15486208ed7)) (q (w 0x1dce04c85fc8ee3 0xc4a3a7c48b0e9d 0x152c2e0477785d6 0xe823bfc6130c06) (w 0x121421f479186ba 0xc4a21fc45d0e9e 0xc2c16547978a2e 0xb1a3d0c50b0186)))) (q (q (q (w 0x34c43747a38552 0x15cc1b4836706a2 0x170c1a582910512 0xda617582a90a46) (w 0xc4a291c0370185 0x1e961a880c30586 0x1172398c7310951 0xd8c1cf46e78dce)) (q (w 0x1eb62a1845c8f57 0x1c5e1f3848b0e2d 0x11ea3d8c3630ef9 0xb5c186447b83aa) (w 0xfe0cb803e8f6b 0xaea39dc13b0e75 0x142c2e342bb83d6 0x1b9e15486e68f73))) (q (q (w 0x115a3dfc2a906a1 0xc9428047c38e5e 0x1ee429647c58642 0xb5416885008a5b) (w 0x1f360af873a8f93 0x19da3e9c375090d 0x1ba42e347dd81c6 0x196a3f1c28f0dd3)) (q (w 0x9243e147e5832e 0x63c0c985828f87 0x7fa0c7c27f04fa 0x3442a541938dea) (w 0xf8e3d683e283ff 0x152e304820b0bf5 0x1eb631e80990c0d 0x184a020c46b0081))))))))) (q (q (q (q (q (q (q (q (w 0x1c6c25447ef9122 0x1fd60dd86308e37 0x10ba0b6c18b02d9 0x9243e184530602) (w 0x2fa217c48b0ad6 0x80c10382450866 0x1d3c33284a300d2 0x11e2219c4a90746)) (q (w 0x2ec24b82350486 0x1fe61e988608177 0x1b1c05d863309ea 0xcc05dc4a90912) (w 0x91410386c7805a 0x13ac13f82810866 0x99c11e44338916 0xdc1654267813a))) (q (q (w 0x1ff61d185d28ff7 0xe2c412c4690c45 0x16402087fd104f 0xca409947fd803a) (w 0x11a41ad86230c42 0x6b41de86250752 0x72431481f700b2 0x1ff43f08083018a)) (q (w 0x11c400786228267 0x164413810e8393 0x7262f081c90ba6 0x5fc3fec2d70acd) (w 0x5ec31386230c5a 0x724233846908be 0x19aa0e4c13303ee 0xb5c194860d01da)))) (q (q (q (w 0x1f840418825001e 0x189a007c1c90bc2 0x7dc0be800f08ce 0x3543f7400f8266) (w 0x4ce1a085a90bae 0x177a0e4c3a90c85 0x1b820fbc5db0e7e 0x11fc3e243418316)) (q (w 0x1dde14787768e7f 0x1fbe32b818b0c39 0x19123e8c7d10bad 0x171a3f8c8650fe2) (w 0x10dc31448278d3a 0x20ee3948690886f 0x189a41ec363091d 0x103c22a484187aa))) (q (q (w 0x15cc3568235069a 0x1a4404c849b09ba 0x1a3c33d434d86c6 0x3c0fe440f8c66) (w 0x18641c78610801f 0xe7a307c6150c1e 0x3c0fc4619864e 0x7e60c5888c801f)) (q (w 0x4140d382270505 0x89e2d5861e820b 0x1af20e9c43903a5 0x1b4c2e645ab813e) (w 0x79e12681e68d1f 0x163c31e82230c75 0x1ee4111424d8c5e 0x18b435f85ba8447))))) (q (q (q (q (w 0xd6c05680a48c5f 0x17c2f740a586a6 0x82c27a40ad8b4e 0x177c13584748d7b) (w 0x168410c860888eb 0x1afe04c87be8b43 0x2fa369c18b0e9d 0xb6424347298e52)) (q (w 0xbdc28747bf81b6 0x16b430d42f7809a 0x211e34785dc8b5b 0x19522a5c54b0bcd) (w 0x21362fa86170416 0x1d6a34dc8270d35 0x214631f88278416 0x175a38ac715017d))) (q (q (w 0x95c3054857806e 0x13c2359c6b30b6e 0x1b42ec485b8492 0xb5c30b485d8be6) (w 0x219616b860690c3 0xe7c18682d31055 0x1e140b08478873f 0x9fc13e813908ae)) (q (w 0xa40c684be90d3 0x636245879c8053 0xa0225fc6d10251 0x201c2f046d181a2) (w 0x183406885ba8f3b 0x1e8625087a0900f 0x1882435c1510d19 0x1042f5486d8132)))) (q (q (q (w 0x21c643c85ee90df 0x17ac0d6806d0d79 0x174c31586f3083a 0x1d0a35ec61f0c1a) (w 0xaa42e185c70f42 0xe3c3254743806e 0x18d631a86530c7a 0x194e04782470d19)) (q (w 0x14023d0c0cf0191 0xae41ee48778536 0x7ac34b42b18562 0x122c26d811f09d6) (w 0x17020f5c24902a2 0xea430240df81be 0x21e6193866a8573 0xb2a43dc1510d09))) (q (q (w 0xa4c27b487d8a16 0xbc417387f7002e 0x4a416582b10532 0xaa43d1834b0752) (w 0x147c22e85430a12 0x3642c5487f8b8e 0x112433f40d98c1a 0xd8c1ce4449876e)) (q (w 0xbac04c8350910b 0x19140e4879e9117 0x22461c785928f3f 0x17562ec838f0ba9) (w 0x180c32286870c91 0xc3e28b830e912b 0x198e3ad86630dfd 0x196c24383fb0f85)))))) (q (q (q (q (q (w 0x62c21f866a912f 0xdb419785709133 0x16c421e813e9137 0x1d24419413f8e62) (w 0x15c444d882b0e7a 0x15ac2a6820505ae 0x122c2b084410796 0x1a1401585328e7b)) (q (w 0xeaa299c1510d26 0x424255802b097a 0x14cc0c1818708f2 0x3ea015c1511042) (w 0x18207dc08700ea 0x3fc41a40eb81d6 0x61e2ae842e8307 0xf7c3378753081a))) (q (q (w 0x11742a183e703c2 0x92438b84a90912 0x61e3a98186885f 0x1d6c33d80b503e1) (w 0x13442798203035e 0x1002299c2490952 0x19bc217840d0ec2 0x150c24281e107be)) (q (w 0xc04254848908ba 0x1f0c15b82490e2e 0xa842be440d87ce 0x100410382b7081a) (w 0x117424286970ace 0x1c5c18084a909e6 0xade1f387c30492 0x103628583db0589)))) (q (q (q (w 0x11f416480050621 0x1bf41a3804d05e6 0xa74151840d0832 0x171c28b850b0a02) (w 0x170c2a9845d0a86 0x1f0c12487170602 0x144c304815507ce 0x14841d4874a868f)) (q (w 0x150c1fe8347050a 0x61c3a987c308ba 0x644084860907ce 0x1f243384285832a) (w 0x61c0dd8551050a 0x122415b842f0ea6 0x92438b83010952 0x61e30483e70f86))) (q (q (w 0x177402c80870f41 0x14cc3ad81f10cf6 0x13cc0c38203035e 0x182412484a909a2) (w 0x2f401083d2830f 0xb8c1a540218182 0xb4c280428586ce 0x1c0c2d8866b06be)) (q (w 0xb8e2e3869d0e1a 0x8560c282150e9d 0x24c319804906a1 0xd4a180c5c70a3e) (w 0x2fc33085250f22 0x1e921a3c35b010e 0xb22176c2ed00ca 0xd9e36182d70612))))) (q (q (q (q (w 0x1cc2206c7110e05 0x1d4c2b4871703b6 0x1cc411684f4885f 0x104306422d8c66) (w 0x6dc17484188a67 0x15142a3847309f2 0x4ec1fc83f30e46 0xa7400a800902c2)) (q (w 0x13043f38173023e 0x154c22e85390952 0xea41f182b50b86 0xa762108716836f) (w 0x2c215ac1ad1011 0xea42b642e98f72 0x151639b86f887e7 0x151e26888110281))) (q (q (w 0xc941cd82ab0589 0x142c14787e30626 0x131a155c5c70a2e 0x18a21cdc35f06c2) (w 0x54408a4435886a 0x6bc0dc802a822b 0x45426085430376 0x1fd2015c4a908ba)) (q (w 0x9c2c241af8e02 0x159e01385988a87 0xbac2d3832d0c7d 0x1692188c3110626) (w 0x1074314432d80be 0xb6c01444118822 0x10760cf85988053 0xa4c27c876705d1)))) (q (q (q (w 0xf8c0ab84b9096e 0x55e2bb85370552 0x19ec2d7856b0e69 0xcf43b544b78916) (w 0x9e435044f9860a 0x15341e582d5080a 0xdc39443cb8916 0x3be077860c8ad3)) (q (w 0x8d21d8c3b10c19 0xbb22b6c0990492 0x1ce416342ed8126 0x169e01b87070afb) (w 0x1c6a0e5c1cb0c51 0x5ae3fa81bb02d6 0x18a220dc41b0c51 0x102409745af8de6))) (q (q (w 0x73620481cc825f 0x51a0e3c409038d 0xdfc31441478812 0x183e204860e86ff) (w 0x18a2204c4090c69 0x225430946298d7a 0x174411c85fa8c6b 0x205c0b946858c22)) (q (w 0x1fda34bc0cd003a 0x98c21b46bd8752 0x1be6407879e8de7 0x188a0e6c0410399) (w 0x1bca380c54f090e 0x1f4c2dd41cd839a 0x121a11ec23d04c2 0x1fc411e426186c6))))))) (q (q (q (q (q (q (w 0x20d4316862301d6 0x98c0e686eb0192 0xd6c38040eb88de 0x33c07a80fd0fe2) (w 0x98c23786eb01d6 0xdac25f40eb839a 0x3d4232862c81eb 0x3ac29583b9010e)) (q (w 0x316062831c81d7 0xedc18a84070891 0x1eec06281790262 0x18410484f4818b) (w 0x8fc0d6831d00b2 0x1ef4075860d018a 0x93c1ec8236818b 0x1692047c08f06d6))) (q (q (w 0x13d2075c0750412 0x3ac2fe80fd8376 0x20e2075c0c500b2 0x18fa0e6c45d0752) (w 0x181211bc639064e 0xf043f3423d8ce6 0x93e3a98848847f 0x98e30288870bcd)) (q (w 0x188a1b5c8030d9d 0x17a21c2c60d070a 0x156405443d9910e 0xf661ec8614880f) (w 0x112630386c30c05 0x30a379c1bb0e65 0x14542bb40c38066 0x543a845158eda)))) (q (q (q (w 0xe6c2398097017e 0x1ac33585b10532 0x147c250851500ca 0x6ec26d42998b8e) (w 0x183406e86228e03 0xc7238dc5d30e23 0x1164306472380ea 0x1cce1d886228e53)) (q (w 0x1cd640c81410b9d 0x156429f82bb0151 0x80c10384a50902 0x156612386b88577) (w 0x9f239cc6af0efd 0x13be105844309de 0x7ba3a4c5250741 0x188a0f8c1f11062))) (q (q (w 0x1d2e2e980af815e 0x1aea3b0c8a90c45 0x5ac39546bb864e 0x37e07680de82d7) (w 0x169406f87eb0c25 0xc6619e831881bf 0x62c306476780ea 0xe0e1c186228edb)) (q (w 0x17aa107c20f0b69 0x3bc31147918dae 0x16439240ef8b16 0x1e7e38985b28e4b) (w 0x9f2264c4c90c8d 0x13cc13d427d8416 0x1b8c30e47a58952 0x1cbc36e46e38d66))))) (q (q (q (q (w 0x1ee61f381cc8e5f 0x1b12207c201081d 0x17ea3e9c20b064e 0x171a3f5c6070da6) (w 0x37430b47978f2e 0xa1e143865c9013 0x204630988790c35 0x1ace37186b30bf5)) (q (w 0x1f2a371c7610ba5 0x17f41d485770376 0x1cc42fd47618c4a 0x174442386d28f97) (w 0x54425e48178bb6 0x111c21082869043 0x15f416442878886 0xabe12382ae888f))) (q (q (w 0x15f60168097017d 0x174a02dc05b1009 0x20162d2860d01aa 0x1202418c3910bd5) (w 0x1cc410a818103aa 0x82433a82e309ea 0x209c303421581da 0x195c30b85f50caa)) (q (w 0x207442687309067 0x1b4a41cc48b09d6 0x11ca3c8c2710f22 0x181a424c035005e) (w 0x21240b9822b0476 0x6b402381d50f0e 0x21340f981ef0af2 0x1e442fa85970caa)))) (q (q (q (w 0x117435385770906 0x75613888390482 0xf1c1d7829b0881 0x5760ae84b88477) (w 0xc321e3c40f0e61 0x125c1cd440f8652 0xb4c2cbc57d0973 0x171c33585b10942)) (q (w 0xe6c14d82e88f23 0xb043354887872e 0x48423e42c18dd2 0x1b439381f5103e) (w 0x1b343c5811e8dd3 0x8ca08fc45d0d4e 0x142c223478b8482 0x3cc41a44478b8e))) (q (q (w 0xe2e228838a906b 0x130405f822f04fd 0x171c25484a109e6 0x1d26330874888a3) (w 0x1d3c16981dd0f99 0x21e422286a10aca 0x5741ee456581ba 0x172a0aec2a90fee)) (q (w 0x14e422e41898312 0x19343e245cb8fce 0x1f3603383090bfe 0x77a3b4c2ad0ed1) (w 0x84c21680550366 0x11dc253848d0486 0x8d202ac1230962 0x18ca0d9c233002e)))))) (q (q (q (q (q (w 0xaea0efc67b03da 0xea412285390aaa 0x199422e85770e9e 0x17820f6c5790cb6) (w 0x20242ed442d9046 0x17ec06e85ce8fcf 0x177c06e861c8fef 0x202c13a82329013)) (q (w 0x15dc25484830912 0xb5c1a342338376 0xcf619e807a868f 0x732411c31d062a) (w 0x1d2434841b7836e 0x3dc066474986c6 0xd4c1be86ec81ef 0xa3c43e85c6912b))) (q (q (w 0x1d563aa85f490fb 0x1ed40ec82a31059 0x13ac292827f0502 0x15f406b84b88547) (w 0x110a25cc4a10d3a 0xacc243482d8e76 0x171c28582cf058e 0x2fc01981449137)) (q (w 0x1741b0840c913b 0xa5c1528504913f 0x149428382c9058e 0x30402e889f0742) (w 0xcd419884a30afa 0x58c151405d85ae 0x1e8a0b1c4050806 0x17616b805d0a1a)))) (q (q (q (w 0x962058c50d0161 0xa04108807f0dfe 0x2c427984a304fe 0x101424c80bc80ff) (w 0x16c23f83d10126 0x14ec14b807f020e 0x1c0c25384cd09ce 0xd8c1b283610736)) (q (w 0xb416b83350662 0x51203fc05d0066 0x1272058c3a10a36 0x2f2028c05300a2) (w 0x2272029c57d00b6 0xe6a02dc6330b2e 0xb1c004829b08e6 0x15f40498349058a))) (q (q (w 0x1bfc0198070820f 0x16c20a2c57d0d22 0x1e4212cc4c7065e 0x12842be849706e6) (w 0xb4c02d42978b8e 0x16e2e3851f0942 0x90c12281350331 0xa6e13e8579098a)) (q (w 0x18b2152c18b0bc1 0x99c0e542c590aa 0x694020843701c2 0x18b419b820e81c3) (w 0x1042f584650c56 0x188c2d2846b01c2 0x52434640e188e2 0x5262548489046a))))) (q (q (q (q (w 0x6960b587950e55 0x47423285cb086d 0x4b41dd86250782 0x67c3bc86270bc2) (w 0x44413482830352 0x40c19f862b0082 0xc74182876b0102 0xd8c04c84c28103)) (q (w 0x72c31681bb0c42 0x90413685fd014a 0x2040d381050202 0x188c3b5833f0c56) (w 0x11c402083050ba6 0x33c02085eb01c2 0x12a2040c4710e96 0x1b8a052c603101a))) (q (q (w 0x38439184710102 0x38626786428103 0x1c6a080c7f70c05 0x202432441038102) (w 0x4463788102820b 0x1ca4096c37b06a9 0x20406780c900ea 0x17ac2ac81ca834f)) (q (w 0x1eec30685fd0b76 0x2040d38087013e 0x3b403080c8834f 0x33c04086230c1a) (w 0x1cca0d4c111034e 0x4440d381a9013e 0x1acc35c41118102 0x20403a8386834f)))) (q (q (q (w 0x15d20d4c623063a 0x18ac2fe820f8492 0xd741bf860d0c5a 0x33c1d3846908c6) (w 0x16d40e542358102 0x18ac0a784630c5a 0xcec18f808100f2 0x1e63b38235063a)) (q (w 0xc5211ac4630c59 0x6a40888079074a 0x4460c3865c80f3 0x1e404084f91009) (w 0x1ae413a80fc830f 0x9a63f386448353 0x1c6a136c1750bc1 0x1e60408079030e))) (q (q (w 0x40a0c3c3050ed5 0x40e040880509f2 0x50c31242758ece 0x17840c587bb0d02) (w 0x743de8627018a 0x183413a84590f1e 0x11b408180790102 0x188c1c580c884eb)) (q (w 0x20406780df00ea 0x1d613a80790206 0x9d403a85950709 0x1d604080790206) (w 0x178403cc2150c41 0x16542d28059018a 0x2741ad87bb0bd6 0x73c30640818e3e)))))))) (q (q (q (q (q (q (q (w 0x20604e86230102 0x1df41ae87470589 0x189c2e3869d00ea 0x18206fc46508de) (w 0x334385805900f2 0x1e6410862480c3 0x17f403c801d00c1 0x18342f585e10286)) (q (w 0x1863dd80f301be 0x7cc0bf811302e9 0x82433a805909a2 0xe42d280cd0952) (w 0x37c306806107ee 0x1eec07986230bd6 0xb4c17f40618102 0x115425b813f0f0a))) (q (q (w 0x9241b182610e26 0x13ac2e186ad0d16 0x11425440798916 0x57c22b40818316) (w 0xffc20081090732 0x10a43ab877b09f6 0xe7422783fe81bf 0x81422080df05be)) (q (w 0x1ab42a68561041a 0xc9c2e1848b0d42 0x3ce39b863281bf 0x3ca081c20d0885) (w 0x1c3414b40f3863e 0x4fe24585250d9e 0x18ca0afc0330f01 0x2433941758126)))) (q (q (q (w 0x641f14009800e 0xc242ff4017802e 0x1641ca41cf80ca 0x21243c342058a3e) (w 0x7d40d68410842b 0xe8a0d6c11d10be 0x91413f42758582 0xb061be85c084ff)) (q (w 0x1d12164c73d0b69 0x195a14cc7930532 0x7435842df8d86 0xcde23e84b285ff) (w 0x1caa19dc6690c71 0x12c423b802d012a 0x202c0fa820d024a 0x83625484d10376))) (q (q (w 0x11cc0848245031d 0x12b4060806b08fa 0x25429784f30946 0xb6427f830d0122) (w 0x9720c7c5430b0a 0x1b42cf4147828e 0x211c36285da84bb 0x192a1a4c5d10bba)) (q (w 0xcc27b43558d86 0x19343ac82ad010a 0x1df4147865f05ae 0x154c3aa840886e7) (w 0x1ddc310437b8b86 0x17e43b1860a86ff 0xb943cb43858c82 0x37e1e080de85cb))))) (q (q (q (q (w 0x4143e882490e5d 0xb5c29643878ba2 0xe2e31f86550c9e 0x179c2f6818f0bed) (w 0x9d20c7c61f0bd2 0x1b41c88567064e 0x187c2e384a1031e 0x17dc2b38390831f)) (q (w 0x171c250818f0f06 0x174c30f84a909e6 0x162416c8810831f 0x7c20c7c61f031e) (w 0x73c3e240ab8156 0x7e40b841cf8a16 0x25c37a417382e6 0x121c15f834e83f3))) (q (q (w 0x128417f80be873b 0x35c14b43a58b8e 0x1a7438686090bce 0x125c44342978b8e) (w 0x15f42fb83a78f22 0xa6a1ddc5c70942 0x95441643d18376 0xd8c25c85f887ff)) (q (w 0x2fc319839d0992 0x1922200c5c70942 0x191c201c5f1104e 0x102620086130c06) (w 0x49a208c31f0a89 0xf3c211824309de 0x14fc28087870962 0x2c23f847308ee)))) (q (q (q (w 0xf3e3668127830a 0x11ca14bc2970c05 0x15f426382a90602 0xd7c06b85c70942) (w 0x1a74386839d0776 0x128405f80330c66 0x1dcc20443bb8b8e 0x13cc2e185730dee)) (q (w 0x97a204c4610952 0xcec02c8713063a 0x15a4087884f111e 0x128420485e1006e) (w 0x102605984610b8e 0xafe38282bf1109 0x9243d2875f03e5 0xafc30986af08ee))) (q (q (w 0x1b439580c3005a 0x12a426880990bd6 0x12842e1857305da 0x2cc2d685c70a2e) (w 0x68c35280750c3e 0x30e06c83ad02ce 0x30c06cc7430bc1 0x40404c8461020a)) (q (w 0x2cc20480750c3e 0x9242a840c38c42 0x68e30d85f70cba 0xbd2095c0590255) (w 0xbe4001851110ea 0xaa435f81290602 0x30e23680c2857f 0x198c2b682010569)))))) (q (q (q (q (q (w 0xad637f849b09ba 0xad217ac1350155 0x4ae04c82490256 0xad602c806d0fad) (w 0x18242a585b50c15 0x15a41d285e08813 0x65424b8478874b 0x1b3c12282430026)) (q (w 0x19ec31884331076 0x2642fb86550376 0x4fc19987908853 0x11060618626827f) (w 0x113e2fe80990749 0x17ac36b84d702f9 0x12a441d84d1003a 0x17f404c85690bc2))) (q (q (w 0x148a0bec621089e 0x1a4a22ac4a90946 0x17840c584550172 0x30c25484c1028e) (w 0x5f422085fd0132 0x2640d440c38c42 0x1d430f806d0bfa 0x18fc10580fc88ab)) (q (w 0x17ac03684550c02 0x5f403a861f0186 0x4fc36740c38c1a 0xb5c1518404827f) (w 0xa8e38e866c82fb 0xcda202c44f0c41 0x11ec27a81f100d2 0xaa40c881950602)))) (q (q (q (w 0x152c2bc827d0d52 0x134427986090bce 0xcde25484a30afa 0x20ec3678033057d) (w 0x128c2be83370132 0x18842e3851f0952 0x30c1d68441080a 0xcde15a86ce857f)) (q (w 0x17ec30885330bd2 0x1bdc06c42bf857e 0x1d430f85fd0132 0x72a06cc621057e) (w 0xe82061c0d90186 0xe7a06cc2cf06e2 0x36410884810e06 0xafe0da86b70423))) (q (q (w 0x101632d85790bf1 0x1042010c4970041 0x1046254866b0946 0x63e16c80b3031e) (w 0x1584199825307fd 0x152c24584090e62 0xffe304860b0842 0x2aa220c54d02f9)) (q (w 0x2ae1228243032a 0x6042b283d30b05 0x15a4228806b030a 0x1b0c193803704ea) (w 0x654363444f864e 0x115621983a30322 0x9fe275827f0881 0x180c30382d7090d))))) (q (q (q (q (w 0x30c05986ec8883 0x188c42d862c88af 0x102222cc5fd0c56 0x186442c447b84be) (w 0x115c1be84588933 0x192222bc35d0186 0x127c06e837d041e 0xd7422b81010b5a)) (q (w 0x1e9a107c0c30166 0x24434981350016 0xdc08786cd012a 0x13040f483ad074a) (w 0x17f437b85e10952 0x17240dd82ae8017 0x63a157c6090bee 0x80c0a68199007a))) (q (q (w 0x1d6c26d866f0272 0x19740dd84330492 0xfd430485f70c8e 0xf6005848b09d6) (w 0x180c2f383ff0af1 0xffe16c8410831f 0x6621e8c3d10bf1 0x1d6c3c181e7042e)) (q (w 0x49a1e8c3d10842 0x15a444d80950122 0xf4401b810f0d9a 0x149427580d707fe) (w 0x15dc241848b0ad6 0x100c20284a90982 0x2cc44a803d031e 0x13ac1fa80c3075a)))) (q (q (q (w 0xf42093c00b0916 0x13ac227887905b2 0x15dc241848b0ad6 0xf423d8403080a) (w 0x13ac093861f112a 0x2cc1fa800b0916 0x5ba005c0c3075a 0xdc0c5827f0976)) (q (w 0x182432386550bca 0xb5c44c403d8bc2 0xf3a093c6030c0e 0x226c04a80910316) (w 0xe9408780d708a2 0x12a426083ad006e 0x2020b7c48b0a4a 0x5bc322818f90ae))) (q (q (w 0x51c2f0803d024e 0xf600583ad0166 0x49e1b782510ea5 0x9f409383570b6d) (w 0x179c22080d70af2 0x13ac1a286030c0e 0x7c2093c48b0a4a 0x11e425783d30ad2)) (q (w 0x9141218069026a 0x15e413e822d0282 0x13ac2fa884d0eaa 0x51e2bb84830916) (w 0xc9c30f871d0d85 0x5be1d681470d86 0x6ec055c0ab04f9 0x17c435786a90af2))))))) (q (q (q (q (q (q (w 0x18ac093814702de 0x122c2bb84eb0906 0x30c1d6800b007a 0x20fc143400b841e) (w 0x29436682790226 0x1bdc44a85e1006e 0x122c2b080dd0166 0xf603a84a90982)) (q (w 0x17ac357806d01f9 0x1d405981010c3e 0x4042d680dd007a 0x2e06180b30016) (w 0x35c280832f073d 0xb424b403d81b2 0xddc263870f0b7a 0x2e005860c814b))) (q (q (w 0x22412381df03fd 0x11206ec48b09d6 0x1162f080370316 0x30207ec73b0d41) (w 0x225421b40c180d2 0x2cc061800b024f 0xe8c0af86328017 0x51c034859c828f)) (q (w 0x181c3ca808082bf 0x2cc378416f8166 0x2e00580c303e3 0x30e426820b0221) (w 0x22e300808b0c05 0x16fa0ffc4bf0c71 0x1ce415780dd027e 0x122c27581e90116)))) (q (q (q (w 0x12a424485c70a3e 0x13d40ac84e48117 0x15e413e86bd0232 0x152c30282b9052e) (w 0x13ac0f486010c12 0x15042bb85370916 0x22c053800b0b86 0x147c04c83ba8117)) (q (w 0x226c05240dd8b8e 0x35c21180270f7e 0x18fc31d87a90536 0x149427581e901ba) (w 0x120c2e384a10916 0x2960dd85770aaa 0x29431d80371041 0xa6a052c1e901ba))) (q (q (w 0xcec32382e10e5a 0x13ac04581bb014a 0x120c2e384a10916 0x29600580b30aee) (w 0x20ec11c801d04d9 0x37625484890376 0x2fa09fc4290c7d 0x90c41b4159805a)) (q (w 0x13140c8819500d2 0x6ec2bc845504fa 0x120c24584eb0be6 0x2cc0c7420f8aee) (w 0x11840058388831f 0x4fe09f8608845b 0x22e226808b0bcd 0x118422680a50be9))))) (q (q (q (q (w 0x15424b8146814b 0x148414984c70a02 0x6440ca8769075e 0x10fc19783c10752) (w 0x1b0c3be820f047e 0x35c04580a505ae 0x149411681d5027e 0x15042bb85370916)) (q (w 0x15600584610b86 0xc0423982e7098d 0x1da435f828b0a42 0x171c28f81ff101e) (w 0x1c8411f800d0c72 0x180c32386430c8a 0x14dc02a81c90676 0x11842e185410aee))) (q (q (w 0x1aa4055400d8016 0x17cc0dd85790416 0x120c24584eb0c96 0x225400640558aee) (w 0x264200400d8166 0xf2045c5c70a3e 0xac424340a58996 0x954439832f0abe)) (q (w 0x9f408c84090886 0x2940e081e90416 0x1e0c11d8415009e 0x158429b85550a82) (w 0x15dc2e184f30d3a 0x10842e384130916 0x182c30282b90952 0x144c179404f8c12)))) (q (q (q (w 0x18c17d848101ba 0x105412182450226 0x5fc27a87270832 0x82c13e81410232) (w 0x74c2fc84050376 0x13cc26885370aaa 0x197425483a90aee 0x2c006804f0ca2)) (q (w 0x79c15f8414814b 0x5341f683de8157 0x84421386b681bb 0x45c08f40ab8156) (w 0x136c04a8091036a 0x45e2f085e510d6 0x15dc2aa81e90155 0x196c12487310272))) (q (q (w 0x11e401081988157 0x17dc0d18203012a 0x37408b81670156 0x15ac24485410272) (w 0x196c39884a10d3a 0x122c1d484a90b86 0x9241fa864f0b8e 0x2c006804f014a)) (q (w 0x17cc11d86a28043 0x84c10b81e70f8e 0x14dc1b8836d0416 0x13c439885610ad6) (w 0x1084124848b0aee 0x13c052802103a6 0x1972010c00b001a 0x16432c40a583a6)))))) (q (q (q (q (q (w 0x82c27a86c5050e 0x1fb405285f90376 0x122c2b0865d0cae 0x2ae384882a814b) (w 0x195436e842f07ce 0x122c2b5854d0c9e 0x1a8c1d4823a822f 0xdb40b0829d0c96)) (q (w 0x1e0c278845306e2 0x1d6c09c81170842 0x14dc05282490cb6 0x15dc27585610ad6) (w 0x2c02780210916 0xbe43514021801a 0x79c09c8521009f 0x1cc42ba87830476))) (q (q (w 0x15842b585370a82 0x92432d841309d6 0x108424585770b86 0x180c32386430c92) (w 0x2c00680210392 0xf7c3a083e2801b 0x15242ae80a90456 0x155412182450902)) (q (w 0x5841ef40218aee 0x4d42e540a5829a 0x1cc43a780210276 0x118c00640218752) (w 0x11b400641178c5a 0x42428e8164801b 0x168410b83ef07e2 0x110c29887830a96)))) (q (q (q (w 0xf0418f84eb0ac2 0x181430386790916 0x8ec027411f8842 0xf9c32583a90826) (w 0x84c22982bd02c2 0x15842b585370272 0x15dc32d87310aea 0x47c12484210916)) (q (w 0x45c005800d0c56 0x41c3be400d8c1a 0x41e43685fc809f 0x41a08bc3790581) (w 0xe72083c08706b6 0x4d62e3851f06ca 0xb40ca81910175 0x200c31941398866))) (q (q (w 0x4fe27485ea8277 0x171c250813b0c3e 0x4ee083813a828f 0xa3c10b81230d69) (w 0x12c431386251002 0x7a4005802d08ee 0x15dc29b848b0ac2 0x2fc319806500d6)) (q (w 0x106c20f85c70942 0x3409d861f0ad2 0x51c083862b08c2 0x12a083c62d020e) (w 0x206439380970242 0x18042f3854b09d2 0x12e006800b0c0a 0x17f4124886d078d))))) (q (q (q (q (w 0x3cc3894123820e 0x21c404c885081e7 0x11c0a285ee8277 0x4ec319867b03be) (w 0x9243ad814f00fa 0x171c25083050bfa 0x48c083848b09d6 0x18243c1804a808f)) (q (w 0x12c09d813e8097 0x128424180470c3e 0x122c2e3857709d6 0x49a023c1070246) (w 0x360598047001a 0x1832023c0d3092d 0x1ddc31f400d801a 0x2c312404b8c9e))) (q (q (w 0x48e154887c820f 0xb43f1832b0de9 0xd4443e80b90066 0xaa432680750c3e) (w 0x1d430f828f0252 0x4ee388800c8173 0x1d430f832b0795 0x147c28580b8827f)) (q (w 0x41c31587730b8e 0x4ea006c621001a 0xf54006c00d03e2 0x158c3d6805a8173) (w 0x20ec002813880b7 0x4e62f88455020f 0x16e3ef82d700b5 0x191209dc45f0019)))) (q (q (q (w 0x4e43224145831e 0x1c1a09cc6030c72 0xe4c285866b0612 0x51430f85c70942) (w 0x6fc028414584de 0x11cc029875305e2 0xd841cd8501081a 0xb401980b100fe)) (q (w 0x14619a805d0662 0x92409588630699 0x158c16b86570c0e 0x1760ca828080a7) (w 0xe8429786f70089 0x1804305860706c6 0x1d240958862808b 0x1c5203fc63d0cae))) (q (q (w 0x19f42d940b185fe 0x4ac058831f00a2 0x26418283ad0872 0x213c330827e80a3) (w 0x10e402885e10316 0x11403f8621075a 0x1163118053028a 0x181c2fa82490d71)) (q (w 0x182a028c7ad0cae 0x1fe300805384c2 0x17e413581070c65 0x1ae42f540b18c82) (w 0x1a43fc41078132 0x115439881950322 0x41c2f786b90866 0x14403f80b10492)))))))))) (q (q (q (q (w 0x4ec022813900b6 0x1782022c0b9001a 0xeb432b812b0002 0x219416b800183d2) (w 0xa9434f40518ac6 0x17f4000862d0256 0x10d431180510c42 0x600680b9008a)) (q (w 0x26416b80790cad 0x172028c56310ca 0x434434405b840e 0x1e24239853d0212) (w 0x30202ec0930f0a 0xad408540798066 0x15f402d807900ba 0x13cc25184850d5a))) (q (q (w 0xe8429785290a4e 0x182c30385e706c6 0x264151405d875a 0x17c18d85b280ff) (w 0x1fe130807f00b2 0x1fc30f806d08a9 0x1742f582610cae 0x188421a80510872)) (q (w 0x400680b9008a 0x18e419b85f0808b 0x600080450c06 0xe52022c4670019) (w 0x1df402180590d3a 0x15f4239404385ae 0x128444382930602 0x19ac17484870552)))) (q (q (q (w 0x14630288650b8e 0x17633088030dfd 0x114000836b00a1 0xd54146876e80ff) (w 0x19423f85010f8a 0x1a2c1af8015000a 0x123c44586cf1076 0x145c28f80510132)) (q (w 0x403f861f0b8e 0xefc2254005808a 0x92433887170eb6 0x187c192837280a3) (w 0xbf42858517030e 0x121c2e38525063e 0x158c31e848b0cd6 0x11400080050c76))) (q (q (w 0x1b3c0e786c28003 0x20f432b82d70b8e 0x14a002c48f06c2 0x1ed2029c865086a) (w 0x195c02e85250e3a 0x137c10284fc80bb 0xd8c02180990166 0x26421a805d0492)) (q (w 0x10d4002404380a6 0x3402980430c3e 0x188c3108001008a 0xb5416886f4800b) (w 0x11d42be83a68087 0x3cc250851f0bf2 0x2cc21a85c70d9e 0x22c5fd0132))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,4543799551110404649028948469219359),(1,220453289410566),(2,554663031141406854889664151583),(4,63228830932999),(5,1117019714067316767),(6,136352328269855),(7,1121499123901980838),(11,6576889867),(16,60150082125198666234369604512054181920),(18,15435980899),(20,4169428079252425007121),(21,4612194957624565162015),(29,9664847919),(30,15054128499943426236448),(31,13577366650332568363025),(32,1581239),(33,34155512103393492073529350),(34,41376643466469541266737320235471470623),(35,117580801514294344008589335),(37,846825948758500339643409162262),(39,479173073694554327207190252340259489832987),(40,6490987632594705109199165717962784),(42,4868347812305061599175295669592096),(43,563016481458888796),(45,11806425149669825126432),(48,1008924524702572689),(56,25993897478173524536410118),(58,1761313),(59,1117024664418975800),(60,1288059732145463303),(64,4169256920474808737806),(65,100615985487896),(66,1504258906229702670),(69,41875712459469586382806163787849400351),(71,114860719424487787185266717),(81,14698373279),(82,1630356945137705005),(84,921139219441970303187357696050),(85,1010270297844469834767580012637),(86,8043600154838469697559),(87,123155771564063),(93,10801174264105760897189694540706037766),(94,1288047087694594070),(95,1288047087694594062),(97,5111781310922340059822702851465271),(98,118210050777247),(105,1558295504352436235),(107,1585333595798052896),(108,1585335794821341216),(110,1630371791162007597),(111,309521583996816496009446613025),(112,8486511185786645037089),(114,85771571437601),(117,64986219880867478081380407),(119,123158188392481),(121,64984374927203939310100506),(122,68725583880218),(123,1013397337870090382),(125,968380033428299803),(126,2454448891441507397899174631841836),(128,8265006138415519318049),(129,13872496542763148828713),(130,9298167925029865488417),(132,222104838832168),(135,25840670990358),(136,76171477058517706916503607),(138,4611951761045328355359),(139,1139532216457232412),(140,13208413748962376736809),(143,337599989490874137266487351415016740306976),(145,56630956449806),(147,1117013116594667634),(148,190221686366234),(150,123709756252314),(151,8486340044054076768371),(152,126456052441230),(153,1008911880251703329),(154,3579078195459876143119),(159,544997682218278945),(160,11437499272096421175334),(161,15503638702),(164,18136064257743956060880902),(165,1918673076490464280582),(169,13872496542212319518776),(171,17115798347202427123655513250004615178),(172,1288047087694594059),(174,896298210482764532925247602694),(175,15089702394911145582602),(177,560846487607681651636061303835176284323872),(181,34758794277445106609111062),(182,11142342363015744405542),(183,72542411658439035206238239),(185,91282754655765151248334862),(186,409845160357314579),(190,68462706006797076615730131380839219232),(193,1013406134097363089),(195,1769687),(196,1360122824748253201),(198,62129386946608),(201,6936809416135599331503817682403334),(204,33851841631294956146851856),(205,106114953126063),(208,132504104607790),(210,460561451427035100888181194774),(211,623979815102064580937245974554),(212,34759015656392787813941270),(213,1504255606821888014),(214,886458763679773548573985464342),(215,8117553743976475320362),(217,1414163272303001611),(219,37480943623100255049170982),(225,13208413755560453529687),(226,11812519982),(227,916151800548483175985420566578),(228,1035951067315855456),(229,12483739762),(230,63229167198250),(233,126456119107681),(240,11585118260682304167978),(241,12322934004627232448526),(242,1035914781552861214),(243,1711436585662636077),(245,4611978784842451386415),(246,284760062758908718442921459744),(251,111230473644509812654612510),(252,225331384349017657608155389958),(253,123709756498077),(262,20106906165908874219174758315202854918),(266,2398310943704054120463),(269,105563317805113),(271,36270136028414079079350296),(272,103371644061172647422779414),(273,508963388580306958),(275,716156463123382358),(279,91276150149420264703877134),(281,34759015656392788417978390),(282,1843324),(283,9150593986729276547159),(286,8486340006663701348390),(294,827016490278295077665666449422),(295,61479310120983582144144381721146966065),(300,117270269051584614148669472),(302,93695994163116321102151711),(303,9150593984536695742522),(304,563003285842821152),(305,886434588225968631786351575087),(306,8486466127797655748697),(307,139100771573917),(308,8855446067260836151329),(309,9298140900131283918875),(311,15503646766),(314,3579064714897765163030),(318,11806461178467179749408),(319,8356649896469834682721456196288544),(322,68725584355413),(331,5030592235064979752284614102867991),(332,34760196392146838866886687),(334,563016481593237564),(341,31133418933302397962993670),(344,199018181959757),(346,3691241495),(347,309521281765190434673444421680),(348,1035930176594927674),(349,4126125166683064173642484422395012804478689324),(354,138553095626845),(355,183623811153934),(356,309521584107551012443996749879),(357,183623408467982),(358,9150666047630171045977),(366,15200626076826045120544),(367,9298239945236414136352),(369,1837521980388278297),(370,284752505976443478272754401286),(372,6107562054),(374,104584702257691367991140371),(378,51509653781110971594074648733632790567),(379,34457669766817254566592539),(384,409868250168680467),(385,6288294709540321106910483858055195),(390,1585320401054597152),(391,1932092624492707862),(392,846825948315481241548315213846),(393,1540278906820018198),(396,123709487784086),(406,83566574952471),(412,36271058496239748084465688),(413,8265123232001669980187),(414,8302012232498152718487),(416,13577366650331427512367),(417,136354475991223),(419,8080182864371138158606),(420,5030631850959625915637973905571870),(421,6174761042),(423,1558296054712582170),(424,1558295504352788506),(426,8855473039376483287072),(435,100949475338879189205049358),(436,563013181447528479),(445,594280740135354661853543161968),(447,12618554794364931596310),(449,8265006132368273170465),(450,5801393134317497750423480742182943),(451,5111721883151362227550324112236574),(452,1117024664419754081),(453,74962256289210158533058647),(454,788217356233130129),(455,13651108585133172252722),(456,10551929453568162258958),(457,1288055334098952214),(461,1747449987975569480),(463,15054128499941815549984),(465,17594266599438),(472,105563586043937),(473,13208337187767973240879),(474,136189122091238943172161781766),(476,102815008776220),(484,67707852753721205614714937),(490,16712081639),(491,1117024664486740134),(492,886434588447329560670866243631),(497,6577274922),(505,13356005722548639424603),(507,968370137823649937),(515,990463861641951598581708652594),(517,13577312604388730609711),(518,240187269024894923367306575878),(519,12986944724889504055321),(521,63779392733266),(523,13651153631026661179442),(526,9150454352606544199696),(533,911200040095761344218054131728),(534,132501822644270),(535,123617277250556755811041312),(536,307045703955184262902547415072),(538,16980582514),(539,16913465458),(546,66528238829624),(547,3357699280767576850446),(548,8855446063957603205152),(558,424),(569,213856219643910),(571,216055242899462),(572,213308745809960),(574,222652312666118),(575,224851335921670),(576,224853617901608),(577,3449143),(578,3481969),(579,53332488618016),(580,3547451),(581,413),(582,216057524879400),(584,3186971),(585,155582103371782),(586,3318043),(587,1751930493697449994),(588,106394622792065170369339424),(591,1008911880251736097),(592,3514655),(593,3547423),(594,220455571390504),(596,432),(597,3187043),(602,17531343052985563827470346),(606,463901001343385614),(608,3547439),(611,213310893555784),(612,9298276029017134923869),(616,3547447),(617,9298023790046486437952),(618,14020088508101262057501),(620,3350841),(621,32989308665903),(622,3416379),(624,13208332681418425950255),(628,10551929453568162258970),(630,37783101241484723941138464),(633,3547457),(634,30790016974870),(637,222656742391880),(641,396364600662482975),(644,3481935),(645,3514703),(647,34457559077345613054541842),(650,517963990832963606),(651,3514711),(652,1135039062525976672),(655,3514715),(656,199018182058061),(661,102815008776282),(662,56630956449872),(665,1499200),(667,3449191),(668,3481959),(672,3416427),(675,130872714015390714592428087),(679,1135030266030686301),(681,3416435),(682,3449203),(683,9664061455),(684,4243043903368260198426),(689,1080983763846643793),(692,25840670990362),(695,3210111812980367835146),(696,62128917282904),(699,420),(700,544971292731113504),(701,13577348635934461534225),(702,1288079523354763275),(703,1080950778497736734),(710,11806425149670160793647),(723,826971452515142071624120131602),(725,986375740105891990),(726,9150593972440189042721),(727,12550856818),(728,53332488683552),(737,416),(739,428),(746,916145150349301292709144051742),(753,1080943079768596527),(775,916145150349553536621353631794),(780,12987052816778924843040),(788,9150548936445861806194),(791,12987642820766038949920),(793,17594266632214),(794,623994323614014674710999457824),(795,1504258905759424519),(806,183624683593798),(809,409863304178384925),(813,562985691509030944),(815,12322934004627232448586),(818,35738154827808),(819,9150666047626010296409),(821,53332220182560),(823,562985691509047338),(825,63228831383590),(827,292766414593589277),(829,32989308665882),(831,16644964583),(832,463901001410535438),(833,68727060840490),(834,777492238212775290627544203311),(835,4612194960923368480800),(836,11806425149669892284448),(837,436899196801646618),(839,7084369466306188484638),(841,1360119526280519694),(842,1013397337400287374),(843,91280762290363284263919654),(844,14020088512500382261301),(845,9150666008039900545056),(846,3514721),(848,66527433523256),(849,3099395317540793450536),(851,3481903),(852,4464621008333423632416),(853,508942496047685664),(854,3416445),(855,9150593972441799458873),(858,13208413754460270542886),(859,36269877760486248263516184),(860,517946946456313882),(861,4464621029226963460152),(862,1630366293939675178),(864,138553499279519),(865,62128917250080),(868,1918659564040838266886),(869,9298275992726473170974),(871,409860003831472150),(872,11806208971939439173661),(873,508942495779250208),(874,136343804387383),(875,136352327213111),(876,11141234734),(877,1396207697464320022),(878,1711436585461579836),(879,11811299343),(880,1657393389933035568),(882,1035933475129811008),(883,7248502826),(884,51509958133631061579194132508788801546),(885,16711950551),(887,16980386011),(889,517946396431999002),(890,27506272503542194532073478),(892,896344759624724147119785402464),(893,3357685765020355543046),(894,1630371792168960074),(895,10551947470165694996502),(896,517946946456313903),(898,12765709902292852490266),(900,13577312604388663763017),(902,1585320401255899168),(905,563003285842886688),(907,68727262289980),(908,28110587807869520008265734),(909,123158188507169),(910,1761369),(914,1072111384775679615552410804238),(915,11437373169657520209951),(917,17044175241230),(920,35738154893344),(922,767579045237236939775961128998),(923,14497275927),(924,6490985159134950370192605347315744),(927,29319735037954828017942534),(931,120960977199261),(934,30829305680793252013359110),(935,35737886392352),(936,12765664862997775466522),(937,1842034374364004401),(941,11806479192865622130720),(942,14020088505352482938909),(944,1035930176594788407),(946,205064556347464),(948,199018181779467),(949,1769558),(950,105560699969583),(952,183633072226318),(954,824246703410585742),(955,12618090917005437362198),(958,1585329197751697440),(959,792349332072929274772731658272),(960,1842004685268148230),(963,1747432393037717551),(965,1414234190802993194),(966,132504104591526),(970,837756396002205711),(971,47834259308566),(972,1892391),(973,13651113095330338922551),(974,132500883095598),(975,76167934882819243250024472),(976,87421510402081),(977,183624549400590),(978,35738154893360),(981,12987070831177367224352),(982,8855419042361449373723),(983,12617969311018801094687),(984,12987070839973862924320),(985,1504264404458881038),(986,1585329197751664672),(987,1135026963334570077),(988,563013182924054570),(989,14429905055),(990,14429708342),(992,106114617319566),(993,563009333223759931),(994,1837521980254511180),(995,1035927977571672118),(996,224307956056145),(997,7084387426824400338976),(998,826973266125254944301039149079),(999,1630362445313171503),(1001,36574175444400187866800160),(1002,136349643120727),(1004,14698102877),(1005,12282224726),(1006,292766414593564689),(1008,100615985487958),(1009,56630755123222),(1010,4612194960923368357905),(1012,1135033558256771143),(1013,72542633564303475236790304),(1015,9298239982621621100591),(1016,131956428898385),(1017,1013406134097330321),(1018,517946396431958042),(1021,1504242962169978911),(1022,68727060832304),(1023,18438258805648117498970122),(1025,1761303),(1026,105563720712225),(1027,105563585519647),(1029,11437499272096421175318),(1033,837769589873303595),(1034,123159933321309),(1035,614090802119094960401670209566),(1036,11437373169657520111647),(1037,869298093987987513),(1038,11806425149670160719904),(1039,1819518574713471015),(1041,123709488021662),(1042,2039904),(1044,1824026575072108616),(1045,1837537373954220104),(1047,2434168958625145284384547842457644),(1048,10552357313124948500494),(1049,6490995069910590485377454237941792),(1050,788217356501598353),(1052,614090802119094909275252056096),(1053,409860003831472142),(1054,37782510941182860168790047),(1056,16711999600),(1057,1794075),(1058,11812593679),(1059,9150449851754554531870),(1061,130872123647542003302268975),(1063,10551947470166701637663),(1065,11812323374),(1070,8486322015906839584791),(1071,13208332681419566800943),(1072,1080969470195408960),(1074,1080966171660525626),(1075,9298140877039728304144),(1077,32989308641306),(1079,1581110),(1083,1837517581872365639),(1084,544988887064903712),(1085,11142297323721472737327),(1086,56630687907854),(1087,517970588171198478),(1088,111829881506892948957519927),(1089,138542827675707),(1090,4612231007314721300560),(1091,1747449987975569497),(1092,10603585551),(1094,1080966172666880043),(1096,916145147618989501822013947920),(1097,9150566947541339070491),(1098,139102919278750),(1099,37783101264017565820608544),(1100,36574175444396339576037408)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2576997,get4 s2576997 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2576997 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x171c25084350709 0x17f4022861f107a 0x1400680010c42 0xd7444b40018c46) (w 0xd4c44a86270c5a 0x3405984670bfa 0x1631180018002 0xea401080a50575)) (q (w 0xc5419f807a8043 0x19bc3284045863a 0x15340b1866480a7 0x91405d405d8916) (w 0x20435580950062 0x122c275805b0de6 0x8601081ec8063 0x142032c71d0891))) (q (q (w 0x1d32028c48b09d6 0x1eac2b1407b826e 0x1bfc310407f861a 0x16a2058c5c70942) (w 0xc7c19f80ad0f3e 0x17c05cc317015b 0x10d42fe80b100b2 0x1cfa05dc4710082)) (q (w 0x9d403c81750e1a 0x4429284a10c02 0x122c2e380b10676 0x187c03683a30c66) (w 0x17f205dc4710176 0x1e040ac40b18162 0x18fc320803d02be 0x128424585250116)))) (q (q (q (w 0x200c058403d8b8e 0x18e411b82748117 0x9d430140b18d9e 0x187c03680b104be) (w 0x21bc23880bb0116 0x16402080b88117 0x66c0e8825a8163 0x125c0bc813509c6)) (q (w 0x742f0815b0c46 0x15f442787f50d72 0x128413880991076 0x83205cc44d0b8e) (w 0x7d44498091000e 0x12841d186330726 0x6ec2bb84830b8e 0x2e401e86228177))) (q (q (w 0xf205cc0690082 0x1a405c863908ca 0x11c41d680410176 0x96201ec46b0116) (w 0xa5c0ba84730736 0x35c38680790afa 0xf430486030c02 0x171c29284a108d6)) (q (w 0x17ac23880410916 0x83420e403d8082 0x17840fa811302f6 0x7401380330122) (w 0xe8c319810f0906 0x17f41d681bb0aee 0xf40598127056a 0x1ec0fa403d88d6))))) (q (q (q (q (w 0x1e60dd880b0122 0x21ba03dc0410395 0x1e2c141403d807a 0x1a4c045c17f02d2) (w 0x1304244820104ba 0x12a427a80b70906 0x2cc0dd81a50aee 0x1042f5806d019e)) (q (w 0x2e601e80750c3e 0xa443d782b30e31 0x145c28185710512 0x97a05dc0190b8e) (w 0x142c3d980bb08d6 0x1e5430181a50b8e 0x1b405980b90c0e 0x1d430f80410bd6))) (q (q (w 0x6741eb40b9807a 0x120c12e811302ee 0x187c02085eb0aee 0x108416440c180ea) (w 0x182412f84650c16 0x1d406086070c06 0x11ac020803d0bd6 0x2e623880b90bc2)) (q (w 0x5ac05bc0b7045d 0x1304067808b0e02 0x13d410084a90912 0x120c12e81bb00da) (w 0x17ac03a861f0aee 0x1e342f0408b8082 0x120c12e81130116 0x17ac03a861f0aee)))) (q (q (q (w 0x17f405c803d0082 0x1b4422872a807b 0x1042f580750c3e 0xf601e807a8117) (w 0x1ecc2d383210175 0x171c395850b0126 0x1a0c2fc407b80da 0x2e63e385f51026)) (q (w 0xc0c08e81150ca1 0x54405c81bb0de6 0x12a426085770906 0x72c020803d08ca) (w 0x7ca05cc0410bc2 0x21ec08e817f1036 0x195c079863c8177 0x41e01e86248183))) (q (q (w 0x106420a82fb05e5 0x144c08383a90217 0x155403680690f02 0x6ec04880990aee) (w 0xfac0a681cc821b 0x1e41d48415103e 0x202c0fa800708fa 0x120c0b3810d0746)) (q (w 0x24404a85770aaa 0x11ac0e340918376 0x15dc2aa81bb0122 0x2e402081cb007a) (w 0x20ac3be409190de 0x49e235864e821b 0x49c21083cd0205 0x192c328824b08f2)))))) (q (q (q (q (q (w 0xc288810b0752 0x1fd40ad815508e6 0xd140e586b90376 0x155424585610082) (w 0x3cc32840038aee 0x13242d840f38c76 0x11e418f80ad0232 0x105424b81dd0e6e)) (q (w 0x1fd41d4815b02aa 0x155429b86b90376 0x2b6319805f0aee 0xf82081c47f0219) (w 0x1c2408180150026 0x122c2a6852507ce 0x128405f85c30a82 0x11c26340158b8e))) (q (q (w 0x10c4199832f0a1e 0x190434580b10cba 0x188c02080ad002a 0x171c25084e90a3e) (w 0x18cc02f806900c6 0x1a400180f30182 0x13a4319861f00c6 0x171c25086230122)) (q (w 0xe232803d10de 0x9ac23580df1125 0x187c08388430f5a 0xc03a86230bd6) (w 0x166200ac4650082 0x22c0bf819f0856 0x1894245854d08d6 0xc00a862301b6)))) (q (q (q (w 0xe232803d0172 0x5603a80df0c3d 0x1c2001c46f0005 0xc2fe403d881a) (w 0x11e3dc81b68007 0x6c402382950295 0x7d411e83c5037a 0x179c302811d04c6)) (q (w 0x11e2bb85370906 0x1eca02fc0150c15 0x6601680bf0032 0x18e19683190c3d) (w 0x224310812d0b75 0x18a034c0870132 0x128431984e900b2 0x18e2fe80690b8e))) (q (q (w 0x174c001c4710005 0x121c1fb87f080e3 0xc9c361408b8d36 0xc9c03f82de8123) (w 0xb9203fc4990992 0x1f3432682ad0012 0x197c0f1877d064a 0x181c2248865051e)) (q (w 0x171c34e850b0c0a 0x1a640f381088133 0xf9c1e6843b1052 0x7dc36180d70efa) (w 0x173c2ed85dd0bbe 0x15ac2a685c70d3a 0xb143be40ad8916 0x1c12058c5c70d3a))))) (q (q (q (q (w 0x1c4c154866701f6 0x187c05886570c7a 0x2b428f869d00fe 0x1712001c0030b8e) (w 0x21942b18657011e 0x147c3db84870efa 0x12a424485c70d3a 0xa03fc48b0ad6)) (q (w 0xd74232835308d6 0x189c2e3869d0efa 0x1d72001c46f0c46 0x202a047c3e706ea) (w 0x2b625484d10e6e 0x17641d486cb0f35 0x67c2f040b18b9e 0x190416d82e88173))) (q (q (w 0x30632b859b0fd2 0x4ba01cc0390bc1 0x59c0a140db82ce 0x3ce3f985e081bf) (w 0x178207dc38d0bc1 0x60c2f041038262 0x4262a385e0820f 0x1782075c0eb0bc1)) (q (w 0xe0c2f040c5818a 0x43641a85e08217 0x1782045c08b0bc1 0x1d430f41278f82) (w 0x4b640a834e8257 0x180c304805f0c0d 0x4be04f835a80bf 0x392093c039024d)))) (q (q (q (w 0x1c43118127025e 0x5431e40e58006 0x3043f888850c76 0x11bc235838b024e) (w 0x4ac31180e508ca 0x181200ac0710006 0x90405d405f80be 0x334043805910d6)) (q (w 0x130425e801d0196 0x2ee0a884a909a2 0x15c31d835d0e8d 0x23c2dd83e70dce) (w 0x190c32786510c96 0x15ac02f81510176 0x11bc23584650916 0xc0678071002a))) (q (q (w 0x11bc235867e8007 0x11c402085eb0006 0xc00685d28007 0x15e001860c802b) (w 0x12f202fc2410cc9 0x21c11880c7003a 0x23e21680ee80e3 0x1bc0c280710291)) (q (w 0x7cc3d281ef00b2 0x177a038c4a909a2 0x40a05dc5db0d0e 0x1643d040c18216) (w 0x9ac03681a8818f 0x174a072c12b0bbe 0x1a612486b900d2 0x187443082610c21))))))) (q (q (q (q (q (q (w 0x1bc249809a81df 0x13d433d81b300ce 0x1812081c4a90912 0xc9c1a4412790be) (w 0x175a097c5dd0bae 0x24430b41318692 0xbd2048c61b0c26 0x1d3c0a082450486)) (q (w 0x6ec25484d10e62 0x123412281b28273 0x1cd409284b108ee 0x1bc03383cd084a) (w 0x1a8422284dd09a2 0x6ec2e184a909ea 0x105c23185de824b 0x13d40928553060e))) (q (q (w 0x7a4347812b0b86 0x173c0dd80030ba2 0x4240bf827a824b 0x46c0fa410989e6) (w 0x90c07e411b80de 0x15e439882cd0302 0x1a8207ec20b0da6 0x191416688790542)) (q (w 0x82c30f86d301fa 0x17ec00285ce81fb 0x40600181010006 0x57a077c0ef0c25) (w 0x142c25484a30032 0xc7c05640198b8e 0x211c09781310c3e 0x7a4001800d0b9e)))) (q (q (q (w 0x1df2097c45f015b 0x17441f380190156 0x1854309861d0c2e 0x66245854d0a4a) (w 0x142055c0030009 0x15fc2ef86c3063e 0x6405585d70bb6 0x2b40018101025e)) (q (w 0x87c04a81a88033 0x97439381370dd2 0x4ac25484d100da 0x9e408140518376) (w 0x17442ed8249056e 0x108406e842700a2 0x105444085c30a82 0x15541d4841905de))) (q (q (w 0x2ae09581bb0aee 0x211c2eb86bb0bb5 0x41422f800d0b5a 0x4cc053807d0156) (w 0x4ac07085fd093e 0x660f480030032 0x180c04c80650c3d 0x27c2ac85ba80cb)) (q (w 0x187a04cc359010e 0x193a045c08b0932 0x22c39c405580aa 0x7a404c835d06fa) (w 0x1834245852509d6 0x2b6001801900ca 0x2a418381db1015 0x13ec18a855b0c3e))))) (q (q (q (q (w 0x16c4158829f063e 0x26417d835d090e 0x12a42688419082a 0x15540dd85c30a82) (w 0x9421c844d0aee 0x19dc101824e804b 0x2641be81170efe 0x10e401286450392)) (q (w 0x13ac001860d015a 0x15dc2aa81bb0916 0x9600c8065089a 0x1240c882430d91) (w 0x202c3a787310242 0x16c25484d10282 0xba2024c48b09d6 0x82431f83390516))) (q (q (w 0xb5c3b48049087a 0xbec24585250f6a 0x15dc2aa84150832 0x170c2a085210376) (w 0x2660f480550752 0x26604c87d30715 0x109406b80a50d45 0x26432a81ed0232)) (q (w 0x122c292808b0a42 0xbec2e185410a6e 0x1541d484150832 0x6ec2bb855503d2) (w 0x2663b480488117 0x106404586af0c8a 0x15540f480550752 0x6ec2e185410aee)))) (q (q (q (w 0x2b603087f08117 0x187c05483250ec9 0x148402483150406 0x1ed43be8769063e) (w 0xea420c841505f6 0x170c2a0848b0a4a 0x10e42bb85550376 0xba41af88768153)) (q (w 0xb5c3be87530e1a 0xd5413f863b0406 0x122c29280a90272 0x8432540a98872) (w 0x15542e185410a6e 0xf2418a40218aee 0x10643b4861f0092 0x190c31c81c9071e))) (q (q (w 0x22c21c80210152 0xc22680250c1a 0x15042bb855503d2 0x1940dd80190b86) (w 0x21c04f81a68043 0x1f643be40258006 0x149430986170093 0x1494024408b8916)) (q (w 0xa7c31b40498916 0x1a8c0cc8473073e 0x11e424082fb009a 0x1da435c8203040e) (w 0x29406c8419082a 0x7b41d482490eb6 0x13ac024864b0cae 0x171c285848b0a4a)))))) (q (q (q (q (q (w 0x15dc2aa85c30a82 0x6ec00c80250116 0x12603280210006 0x146432487d90f85) (w 0xc012808b0092 0x12601080650032 0x1ae42a780870219 0xfc124889710ce)) (q (w 0x64245854d0c5a 0x84001804901de 0x2b4130403f80ca 0xdec32b863d00fe) (w 0x12400c81e9007e 0x8402486f90042 0x1832010c5c30a82 0x33404380590352))) (q (q (w 0xfe067810b06b6 0x32c02c80870351 0x1dc2024c0cf019a 0x12400e80390fe2) (w 0x15542e3850b0c1e 0xfc0dd80750aee 0xc00c80210bfa 0x1ffa010c6ef0033)) (q (w 0x64425a403f84a6 0xfc3e586650406 0x182c3dc86fd0036 0x17ec303805b0042) (w 0x13ac00186050572 0x6e2e185410916 0xfe00c80630ba5 0x18e32887e50b25)))) (q (q (q (w 0x7a400180c30131 0xea420c85c30a82 0x1960dd85770aaa 0x41c306806308d2) (w 0xc01f8019004a 0x20ca00dc01b0042 0x8400d803f88d2 0x122c27581e90006)) (q (w 0x17c22d401b8032 0x4a4163835d07f6 0x107c0ab80170026 0x106420a82fb05e2) (w 0x15542e3851f0a16 0xfac1f286bd0aee 0x150415483dd07d2 0xbe43e440218b86))) (q (q (w 0x4c0948351058e 0x6c425a8481002e 0xaa41ee83eb0042 0x171c28f850b0d7a) (w 0xae430285c30a82 0x181c02d801b0c02 0xc2fd848b09d6 0x4c1f9860a8027)) (q (w 0x150430286070c02 0x18aa009c01b0b86 0x8624584eb04fa 0x184202dc4630031) (w 0x185430e861707e6 0x7a4032805480bf 0x6c02f801908d2 0x16c00185c30a82))))) (q (q (q (q (w 0xc02d803f0026 0x6424584eb03d2 0x93416d88908027 0x12400e80390ee2) (w 0x202c01280c68037 0x3406180b1007f 0x183425484d103d2 0x16c2fe85770aaa)) (q (w 0x18b202fc0030026 0x19606880d50156 0xa9c09083c30e31 0x19cc1d786b90dba) (w 0x7943b482490dfa 0xea420c80650bbe 0x150429b848b0ad6 0x15540dd812b0b86))) (q (q (w 0x183431286270aee 0x1944111859a80cb 0x202c13c8203056e 0x32400e80590c4e) (w 0x1940128049020e 0x12a4268805f0872 0x17f400c860d019e 0xc009812b00b6)) (q (w 0xda4055863a8033 0x3942ea80d101aa 0x6ec001812b0c1a 0x17f42bb855500b6) (w 0xdec00d80130032 0x17f40dd860d0032 0xc00980750256 0x15542e3850b03d2)))) (q (q (q (w 0x6f420340138aee 0x56c004814b094a 0x2074101817302da 0x1fac08e83c1078a) (w 0xae413185fb0c0e 0x13ac0f480030c0a 0x14dc25484c10916 0x2600985770aaa)) (q (w 0xf6443d83f90f9d 0x7a430a86170dca 0x21ec13981408033 0x6e0dd84db023a) (w 0x6400d845f00a9 0x13040f480030012 0x15dc29b84a909a2 0x113400985c30a82))) (q (q (w 0xc00c85fa8013 0x15dc29b84a90982 0x6600985c30a82 0x52c20c81d70825) (w 0x1bc033816d0616 0x11c08e84e1078a 0x181415c82630c0e 0x14dc25484c103d2)) (q (w 0x6400985770aaa 0x21c063885c804b 0x544379801b0466 0x7a4004812b004a) (w 0x4c25484d10982 0xb0c0b940098032 0x182c08e84e10dfa 0x130430282b90c0e)))))))) (q (q (q (q (q (q (q (w 0x15042bb85370952 0x2400c80130b86 0x54400d8052804b 0x24012801b8376) (w 0x130426880130032 0x1c03c40098952 0x1b41c884e9012a 0x1b5409c400784ba)) (q (w 0x7a40224013875a 0x2402b85fd0026 0x187c00385d28033 0x12a426884a30032) (w 0x1e00485fd075a 0x242fe845f0025 0x4942ee401980ae 0x1c6a012c6270016))) (q (q (w 0x11e23180190006 0x6ec06386d509e9 0x1fd41ed875080a7 0x4ac44085c70a3e) (w 0x14a02ac5770aaa 0x14e3108055010e 0x11c02484630215 0x6402b80030bfa)) (q (w 0x11e075831c8033 0xe40fa83670b21 0x7144298113003a 0x18b432d817f032e) (w 0x171c28584a909a2 0x11c30f86270376 0x1c00c80030c1a 0x11a400940078bfa)))) (q (q (q (w 0x242fe800700ae 0x17443cc825c800f 0x12a4268812b0006 0x189c14e81108027) (w 0x1c08285fd0492 0xe1a023c0190006 0x9e43938103068a 0x4ac38b8427056e)) (q (w 0x127c05384a909a2 0x9a40dd81050492 0xc00980470872 0x1c2fe80190012) (w 0xeb400180248027 0x11a400980070012 0x12430640138026 0x9600185fd0216))) (q (q (w 0xc061803f00a5 0x15c25484d103d2 0x642fe80070026 0x1c009802508d2) (w 0x16e41be81ae800f 0x1bcc04486850c3a 0x17440dd802b02a2 0x122400185fb0c2e)) (q (w 0x205a009c0070952 0x20ba005c0030016 0xd04205820304aa 0x182c1f386890d56) (w 0x153427583ad0c0e 0x2c21c80130916 0x4bc31a81e90012 0x195a005c003000e))))) (q (q (q (q (w 0x6ec05d8031022a 0x1c097800b0033 0x173a005c4630026 0x64009800702de) (w 0x2e00380130016 0x1a24354817d0d5d 0x153427583ad0316 0x7a441c82450916)) (q (w 0x3f403085e28027 0x4c2e286550af2 0xeb40f48839048e 0x15c231845f0027) (w 0x2c00380090006 0x10e40be40198bfa 0x241d686350026 0x122c32b800b0a9a))) (q (q (w 0x19bc3f784db048a 0x15c00181bb02a2 0x2600385fd0032 0x1a2400484690185) (w 0x15c0a8866f0cae 0xc2fe81bb0032 0x1c24584eb03d2 0x91403383b48013)) (q (w 0x44119816d0486 0x1a4c0a886f309b6 0x13440dd811b0982 0x2e0c5812b0952) (w 0x9dc05b80c70bb5 0x1bcc26d8233010e 0x17f40dd800b111a 0x1c25484c100ae)))) (q (q (q (w 0x1b6c36c40078012 0x7a40e5400980b2 0x44c36c4007800e 0x42c00480cc8017) (w 0x171a004c0cf0006 0x1aa43154011861e 0x118400340138c4e 0xae15c81268033)) (q (w 0x82018c04d0135 0xc2fe860d1106 0x6c30640218032 0x8423380068037) (w 0x207c24a809a807f 0x14408186730d72 0xbbc3b4828f0492 0x10643068421084e))) (q (q (w 0x29c03e80dd082a 0x127c09983a9071e 0xc012810501c2 0x15dc2aa803f0256) (w 0x6ec00c85c30a82 0x13442fe801b0bfa 0x6400184a90982 0x94034862c804b)) (q (w 0x962fe80570032 0x1d843bb80e30061 0x11e424886250b16 0x80c10380c7029a) (w 0x1ae40d98109010e 0xe431682490cde 0x6ec01280b30092 0x15c01f812b0bfa)))))) (q (q (q (q (q (w 0x171c28b84a90912 0x14dc01540258032 0xfc09580250aee 0x130426880250036) (w 0x6e00c80030952 0x22012c1b90429 0x47403840098dae 0x1c6a015c12b019e)) (q (w 0xfc0f480030182 0x78401284bc8063 0x41407081eb0cde 0x960a884a90912) (w 0x47413b827900e1 0x4ac067865110f6 0xf8c154809a8073 0x190c1d580e7002e))) (q (q (w 0x1e1c01584ab0922 0x78443582790372 0xe412481eb0cde 0xc40a880250166) (w 0x6c00180570bfa 0x6425484890982 0x5e003846d007e 0x134423680030011)) (q (w 0x1c01080150952 0x660f480de8013 0xfd442080170012 0x1732003c007002e) (w 0x1c00185e9000a 0x142e940098a66 0x17aa002c0090006 0x9bc1c44009800e)))) (q (q (q (w 0x1eec00240178012 0x1cc07d401b8012 0x20ac0ca842e8043 0xc9422f862d0ffa) (w 0x122c29286c30efa 0x5c02b801b0c3e 0x2200bc6230c4e 0x16ac26940258f76)) (q (w 0x168c039845f01de 0x1b0c04884870652 0x14004800310c2 0x1ada002c01b0c3e) (w 0x76412f8329048a 0x1b0c44c818d027a 0x1c16b86d30d56 0x140c5801b0c3e))) (q (q (w 0x136410e402b802e 0x103c02e87c5078a 0xb7416b86c3031a 0x122c36986ab03b2) (w 0x10e42e3869d0316 0x6c30f80050056 0x188c3138017000e 0x117429c81c2800b)) (q (w 0xc30a861b002f 0x1bbc305401b8c3e 0x140018609023e 0x16643f2865c8057) (w 0xac3778063002e 0x1eec30f80050036 0x1f8a015c009002a 0x8402c86250faa))))) (q (q (q (q (w 0x1eec30f802b01e6 0xae00a8009000a 0x161a012c0250029 0xc630486050af6) (w 0x1f7400e80f70b91 0x5c2cc81970446 0x3cc018862501e6 0x88200bc45d090a)) (q (w 0xc44147804b04ca 0x6c00b805900e6 0x171c28b80250c3e 0x5400480050056) (w 0x11a400240178c4e 0x11a400a4017802e 0x1bbc21b4015800a 0x142348005002e))) (q (q (w 0x1ad400e800a802f 0x188414782a90596 0x1f6c313862b0c4a 0x5422e85090a72) (w 0x142348009002e 0x189c34382348013 0xc004860d0bfa 0x14234867f000a)) (q (w 0x174c234800c800b 0x2600280030e36 0x2e311867f0711 0x843b6884b0951) (w 0x17f400180cf00e6 0x1c2f580090c4e 0x1634137400d800a 0x122c03b824909d6)))) (q (q (q (w 0x1f5410d84630c5a 0x18ac313860d001a 0x17ac2fe800b0256 0x2e0018005000e) (w 0xec111826f0c49 0x3a42d28775003a 0x3609580cf0b16 0x44c0b886a708b9)) (q (w 0x1dd43b681fd003a 0x5611280730042 0x542d280ed1049 0x189c004800d0016) (w 0x183406780070bd6 0x1602002c0050006 0x13040c4858f0ca6 0xca43f140098952))) (q (q (w 0x174a005c5a50c4a 0xc306871b0002 0x1b7c04240018c46 0x19942c5817f05b2) (w 0x4047842d0fb6 0x1184284862d0492 0x14137862508ba 0xc30680070bd6)) (q (w 0x2a006c6230bfa 0x1eec30f805900e6 0x1b02005c0070bd6 0x18ac00580db086a) (w 0x34000862303a6 0x18ba005c0070bd6 0x149404185ab0762 0x1a8424582190436))))))) (q (q (q (q (q (q (w 0x118431583bf064e 0x187c00583d5076e 0x17ac00280010f76 0x188c001860d000e) (w 0x18ac23380048017 0x1c2f5862303a6 0x3c407c8008801b 0x1304041869702a2)) (q (w 0x1a8425482190436 0x18ac08983bf064e 0xf5413783bd076e 0x43dd861f001a) (w 0x17ac00286230016 0x17f4001860d000e 0x423680048003 0x2001c2290003))) (q (q (w 0x27400040058142 0x262958000800f 0x2005c5af0001 0x99c000400d8772) (w 0x5e0518000802b 0x2007c00f0001 0x7ec000401b8c52 0x606280008043)) (q (w 0x1b0a001c00302b9 0x12a425182d7009e 0x171c285848b0a4a 0xae1938298804b) (w 0x21c00680f50011 0x1f841bf86248013 0x6b4189400d80b2 0x12a4392810e8063)))) (q (q (q (w 0xb442b74039806e 0x15bc16884468077 0xdc3cb80d30646 0x1974175851505da) (w 0x145c25086410cae 0x3a01bc5c70a3e 0xc8c0a9400f844a 0x7f41a886fb0402)) (q (w 0x16405a806b0226 0xbac176813f02e2 0x195c32e87ef006e 0x147c28b84a10c82) (w 0x130424585610b8e 0xde09580410952 0x188a01fc25709d9 0x188431686270f62))) (q (q (w 0x26004862c808f 0x1431180af068d 0x4ac2b4404986b6 0x12e1ad80870ba6) (w 0x174c025806d0e55 0xfa025c35b010e 0x17ac020860d100e 0x124377862d0096)) (q (w 0xd742e986271112 0xd6c00285bb06a6 0x13cc0bf86d0807f 0x14bc36b860d10a6) (w 0x1df422f8465003a 0x188c05783810092 0x142dd835306ba 0x12e13785eb06b6))))) (q (q (q (q (w 0x11613780450cfd 0x1b43198471100d 0x17ac02580450c3e 0x21c002803f04de) (w 0xfe2e9862706b6 0x187c0c3831f0cd5 0xb5c2e9807b0256 0x18340c580388097)) (q (w 0x12c2f580410e36 0x18842e986270c46 0x1fea025c889007e 0xaa43d182850076) (w 0x24c04b84630c5a 0x1b42e3872b0a16 0x189c0f488230c3e 0x20201dc6210ba6))) (q (q (w 0x118c01b404d8256 0x5c4089800f06d2 0x12a401c84c1100a 0x2c306818b009a) (w 0x12c01d85eb0082 0x18842e986271112 0xbf4008400f807e 0xa442b781f90696)) (q (w 0xb2c04b82d505a2 0x1b4154872b0f46 0x145c25082ed0a16 0x18b2008c5c70a3e) (w 0xeac36b836908be 0x2e408985351032 0x1b642c5800308fe 0x9c016803310a6)))) (q (q (q (w 0x15041768011003a 0x128428b851f09a2 0x187c2e384a90b86 0x3c13780450bd6) (w 0x189c2e9803f0c42 0x11c43064003875a 0x13043cc8170801f 0x10430684a90316)) (q (w 0xde31380190bd6 0x121c02380151029 0x189c31182d70073 0xc00b85c70d3a) (w 0x21c003812c8077 0x3fc01d403f8196 0x1d4404380cb019e 0x187c00585c70a3e))) (q (q (w 0x155c00c87bd0bd6 0x18841548037003a 0xfa00cc003002e 0xec3d980cf003a) (w 0x188415486270c46 0x5c2e3851f0a16 0x118c00440378006 0x1b8411a4009820e)) (q (w 0xb6c3d186df02fe 0x121401b80090b16 0x642e3845d0a16 0x189c00180170c42) (w 0xb5c02487708007 0x2bc24340198c46 0xd6c1a9800506ba 0x125c01e40378c46)))))) (q (q (q (q (q (w 0x9405e8301110e 0x4ac36184870e1a 0xdc31082a90a5a 0x1a7400c802d0066) (w 0xb5c2e384a10a16 0xc31286270c46 0x135400740198ba6 0xd4c2dd862d06ba)) (q (w 0xcb2010c0210dde 0x187c1d180590632 0x1daa008c0110256 0x9630f831d067a) (w 0xa3c29680430f2d 0xb4019802500da 0x8431081e90022 0x462e985c30d5a))) (q (q (w 0x17ac00583f30469 0x1ab401086210022 0x189c00c85c30a82 0xe2008c0030c4a) (w 0x1a7431182d7002e 0x6631380110b8e 0xd406680590555 0x33c09581e3003a)) (q (w 0x188c2e3850b0032 0x188400186250c4e 0x3a00cc011002e 0x4ac30f86eb0026) (w 0xff4340400f8032 0x1640184013810a 0x3fc009801d019a 0xecc14780290b16)))) (q (q (q (w 0x640088627001e 0x13442e385170a16 0x18942bb85370952 0x48c310400f8006) (w 0x1a542ab4013802e 0x2c0068013003a 0x3c3de85eb0c3e 0x189400c85c70a2e)) (q (w 0x2e00880170006 0xb6c31180090b15 0xaa4296850b0cbe 0x2c000861f0b8e) (w 0x189400880170c42 0x37a001c6270006 0x162a004c3d50686 0x200c087400b8f3a))) (q (q (w 0x15a2006c12b0c3e 0xd6c0438005015e 0x1c6c015801a801f 0xc1ea862b08de) (w 0x188400683050c46 0x1892008c5d3001e 0x3c00886210246 0x362e98889001a)) (q (w 0x4ac2e988030745 0x9c005400f8c3e 0x2fa005c003003a 0xd6c0438005015e) (w 0x1c6c1378830800b 0xaa443e846f0c4a 0x171c25080050c42 0xc006800b001e))))) (q (q (q (q (w 0x16001846d0ba6 0xd2c1a782f70b61 0x184312881510fe 0x147c095861f0012) (w 0x162c3d182cf05a6 0xaa42e3850b0356 0xc00280170c42 0x5431640098c46)) (q (w 0x188430c8713102a 0x171c34e8005002e 0x10da005c623064e 0xe641a582eb08c2) (w 0x18941ea862b0016 0x142c3d1800910fa 0x5c31082a90b8e 0x263118003000a))) (q (q (w 0xb8c09a808d08fd 0x89c03085a50b76 0x5c310812b0c3e 0x3600e8623000a) (w 0x1bd40c983970695 0x1894147852d05a6 0x1c34005862b07aa 0x145c00280170c42)) (q (w 0x188c00185c70d3a 0x1c40a81288017 0x2c06780cb010e 0x155c0178035001a) (w 0x5c3108009003a 0x11b42e3851f000a 0x23c00540078006 0x1b7c011801f0342)))) (q (w 0x188415486230356 0x142c216858b002e 0x1c000861f0b8e 0xc2368003000a) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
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
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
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
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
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
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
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
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h31 h55 h59 h61 h67 h85 h95 h97 h101 h103 h105 h128
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := posOk (f:=f) (i:=97) ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mpr h97)
  have u101 := negOk (f:=f) (i:=101) (fun eq => h101 ((cell (p:=z) (x:=36) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u69 := (R u97 (R u65 Z30 65) 97)
  have u73 := (R u97 (R u65 Z32 65) 97)
  have u18 := Z883
  have u82 := Z884
  have u33 := (R u97 Z1659 97)
  have u34 := Z1712
  have u98 := Z1713
  have u100 := (R u98 (R u97 Z1730 97) 98)
  have u102 := (R u98 (R u97 Z1731 97) 98)
  have u106 := (R u98 (R u97 Z1732 97) 98)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R u97 Z3990 97)
  have u81 := (R u97 Z3992 97)
  have u39 := (R (R u97 Z4080 97) u103 103)
  have u50 := (R u97 Z4089 97)
  have u114 := (R u97 Z4090 97)
  have u99 := (R u98 (R u97 (R u65 Z1689 65) 97) 98)
  have u113 := (R u98 (R u97 (R u65 Z1695 65) 97) 98)
  have u117 := (R (R (R (R (R Z2752 u85 85) u101 101) u113 113) u119 119) u125 125)
  have u53 := (R (R u97 Z4094 97) u117 117)
  have good : Claims4 f s2576997 := ⟨⟨⟨⟨⟨(R u1 Z9 1),Z1394,(R (R Z2881 u55 55) u64 64),Z4055⟩,⟨Z601,(R (R Z1631 u31 31) u64 64),Z3328,Z601⟩,⟨Z815,(R u34 Z2134 34),Z3641,Z815⟩,⟨Z1184,(R (R Z2381 u102 102) u106 106),Z3896,Z1184⟩⟩,⟨⟨Z305,Z1426,Z2966,(R u97 Z4084 97)⟩,⟨Z654,(R u34 Z1811 34),Z3465,Z654⟩,⟨Z937,Z2224,Z3745,Z937⟩,⟨Z1217,(R Z2459 u64 64),Z3924,Z1217⟩⟩,⟨⟨Z403,Z1500,(R (R Z3092 u59 59) u64 64),Z4132⟩,⟨(R Z749 u31 31),(R u39 Z1965 39),Z3543,(R Z749 u31 31)⟩,⟨(R u82 Z998 82),(R (R Z2270 u100 100) u106 106),Z3803,(R u82 Z998 82)⟩,⟨(R Z1256 u17 17),Z2652,Z3952,(R Z1256 u17 17)⟩⟩,⟨⟨Z519,Z1529,(R u128 (R u127 Z3292 127) 128),Z519⟩,⟨Z790,Z2031,Z3596,Z790⟩,⟨(R u18 Z1089 18),Z2331,Z3858,(R u18 Z1089 18)⟩,⟨(R u82 Z1316 82),(R (R (R u53 Z2724 53) u55 55) u61 61),(R u97 Z4021 97),(R u82 Z1316 82)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1400,Z2912,Z4063⟩,⟨Z621,(R u39 Z1751 39),Z3339,Z621⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z2179,Z3684,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨Z1190,(R u63 Z2394 63),Z3903,Z1190⟩⟩,⟨⟨(R u39 Z310 39),Z1447,Z2977,(R u97 Z4098 97)⟩,⟨Z694,(R u53 (R u39 Z1866 39) 53),Z3493,Z694⟩,⟨Z952,Z2230,Z3761,Z952⟩,⟨Z1228,(R u53 Z2499 53),Z3931,Z1228⟩⟩,⟨⟨(R u1 Z421 1),Z1504,(R u128 Z3114 128),Z4140⟩,⟨(R (R Z773 u95 95) u111 111),(R (R u39 Z1983 39) u55 55),Z3560,(R (R Z773 u95 95) u111 111)⟩,⟨Z1025,Z2285,Z3817,Z1025⟩,⟨Z1274,Z2656,Z3959,Z1274⟩⟩,⟨⟨Z529,Z1538,(R u128 (R u127 Z3296 127) 128),Z529⟩,⟨Z794,Z2074,Z3613,Z794⟩,⟨Z1130,Z2337,Z3868,Z1130⟩,⟨Z1341,(R u53 Z2756 53),Z4035,Z1341⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),Z1406,Z2932,Z4069⟩,⟨Z630,(R u39 Z1764 39),Z3441,Z630⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R Z2195 u59 59),Z3703,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨Z1197,(R u63 Z2401 63),Z3909,Z1197⟩⟩,⟨⟨Z317,Z1464,(R Z2990 u50 50),Z4115⟩,⟨Z723,(R u34 Z1906 34),Z3500,Z723⟩,⟨(R (R Z967 u67 67) u81 81),Z2236,Z3765,(R (R Z967 u67 67) u81 81)⟩,⟨Z1239,(R (R Z2616 u55 55) u59 59),Z3938,Z1239⟩⟩,⟨⟨Z429,Z1512,(R (R Z3198 u61 61) u64 64),Z4157⟩,⟨Z780,(R u39 Z2014 39),Z3579,Z780⟩,⟨(R u53 Z1038 53),(R Z2302 u61 61),Z3830,(R u53 Z1038 53)⟩,⟨Z1288,(R Z2671 u50 50),Z3966,Z1288⟩⟩,⟨⟨Z536,Z1606,(R u128 (R u127 Z3300 127) 128),Z536⟩,⟨Z804,Z2083,Z3618,Z804⟩,⟨(R (R Z1154 u31 31) u55 55),Z2343,Z3880,(R (R Z1154 u31 31) u55 55)⟩,⟨(R (R Z1364 u31 31) u59 59),Z2768,Z4041,(R (R Z1364 u31 31) u59 59)⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),Z1413,(R (R Z2938 u59 59) u61 61),Z4076⟩,⟨Z634,(R u34 Z1800 34),Z3460,Z634⟩,⟨Z926,(R (R (R Z2220 u99 99) u105 105) u123 123),Z3726,Z926⟩,⟨Z1205,Z2450,Z3916,Z1205⟩⟩,⟨⟨Z334,(R (R Z1473 u31 31) u61 61),Z3071,Z4124⟩,⟨Z729,(R u34 Z1917 34),Z3524,Z729⟩,⟨(R u18 Z981 18),Z2247,Z3789,(R u18 Z981 18)⟩,⟨Z1247,(R (R (R Z2642 u113 113) u119 119) u123 123),Z3946,Z1247⟩⟩,⟨⟨Z512,Z1525,(R u128 Z3215 128),Z4165⟩,⟨Z785,(R u39 Z2020 39),Z3587,Z785⟩,⟨(R u18 Z1077 18),(R (R (R Z2326 u101 101) u111 111) u125 125),Z3847,(R u18 Z1077 18)⟩,⟨(R u18 Z1299 18),(R u53 Z2710 53),Z3975,(R u18 Z1299 18)⟩⟩,⟨⟨Z557,Z1623,Z3323,Z557⟩,⟨Z808,(R u34 Z2122 34),Z3633,Z808⟩,⟨(R (R (R Z1179 u85 85) u95 95) u119 119),Z2358,Z3884,(R (R (R Z1179 u85 85) u95 95) u119 119)⟩,⟨(R (R Z1389 u95 95) u123 123),Z2872,Z4049,(R (R Z1389 u95 95) u123 123)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z1395,(R (R Z2883 u55 55) u64 64),Z4056⟩,⟨Z612,(R Z1653 u95 95),Z3333,Z612⟩,⟨Z817,(R u34 Z2137 34),Z3642,Z817⟩,⟨Z1186,(R u63 Z2385 63),Z3897,Z1186⟩⟩,⟨⟨(R u39 Z307 39),Z1427,Z2968,(R u97 Z4086 97)⟩,⟨Z660,(R u34 Z1813 34),Z3467,Z660⟩,⟨(R Z938 u17 17),Z2226,Z3756,(R Z938 u17 17)⟩,⟨Z1218,(R Z2460 u64 64),Z3925,Z1218⟩⟩,⟨⟨(R u1 Z408 1),Z1501,(R (R Z3093 u59 59) u64 64),Z4135⟩,⟨(R Z750 u31 31),(R u39 Z1971 39),Z3546,(R Z750 u31 31)⟩,⟨(R u82 Z1000 82),(R (R Z2275 u100 100) u106 106),Z3806,(R u82 Z1000 82)⟩,⟨(R Z1259 u17 17),Z2653,Z3955,(R Z1259 u17 17)⟩⟩,⟨⟨Z524,Z1530,(R u128 (R u127 Z3293 127) 128),Z524⟩,⟨Z791,Z2065,Z3598,Z791⟩,⟨(R u18 Z1094 18),Z2332,Z3860,(R u18 Z1094 18)⟩,⟨(R u82 Z1319 82),(R (R (R u53 Z2726 53) u55 55) u61 61),Z4030,(R u82 Z1319 82)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1401,Z2920,Z4064⟩,⟨Z622,(R u39 Z1752 39),Z3341,Z622⟩,⟨(R u82 Z906 82),Z2185,Z3686,(R u82 Z906 82)⟩,⟨Z1191,(R u63 (R u39 Z2396 39) 63),(R u97 Z3905 97),Z1191⟩⟩,⟨⟨Z314,Z1452,Z2978,(R u97 Z4100 97)⟩,⟨Z695,(R u39 Z1867 39),Z3495,Z695⟩,⟨Z961,Z2231,Z3762,Z961⟩,⟨Z1231,(R (R (R Z2512 u17 17) u33 33) u50 50),Z3934,Z1231⟩⟩,⟨⟨(R u1 Z423 1),Z1507,(R Z3121 u123 123),Z4154⟩,⟨(R (R Z774 u95 95) u111 111),(R (R u39 Z1984 39) u55 55),Z3561,(R (R Z774 u95 95) u111 111)⟩,⟨(R u53 Z1027 53),(R Z2297 u61 61),Z3823,(R u53 Z1027 53)⟩,⟨(R (R Z1282 u73 73) u81 81),Z2664,Z3960,(R (R Z1282 u73 73) u81 81)⟩⟩,⟨⟨Z530,Z1540,(R u128 (R u127 Z3297 127) 128),Z530⟩,⟨Z795,Z2076,Z3614,Z795⟩,⟨Z1141,Z2339,Z3873,Z1141⟩,⟨Z1343,(R u53 Z2757 53),(R u97 Z4037 97),Z1343⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),Z1407,(R (R Z2933 u59 59) u61 61),Z4070⟩,⟨Z631,(R u39 Z1765 39),Z3446,Z631⟩,⟨Z917,(R Z2196 u59 59),Z3706,Z917⟩,⟨Z1199,(R u63 (R u39 Z2402 39) 63),Z3912,Z1199⟩⟩,⟨⟨(R u39 Z318 39),(R (R Z1469 u31 31) u61 61),(R Z2991 u50 50),Z4118⟩,⟨Z724,(R u34 Z1910 34),Z3505,Z724⟩,⟨Z970,Z2240,Z3773,Z970⟩,⟨Z1241,(R (R Z2619 u55 55) u59 59),Z3939,Z1241⟩⟩,⟨⟨Z462,Z1513,(R (R Z3199 u61 61) u64 64),Z4162⟩,⟨Z781,(R u39 Z2016 39),Z3582,Z781⟩,⟨(R u53 Z1039 53),(R (R (R (R Z2323 u101 101) u105 105) u111 111) u125 125),Z3835,(R u53 Z1039 53)⟩,⟨(R u18 Z1290 18),(R Z2673 u50 50),(R u97 Z3968 97),(R u18 Z1290 18)⟩⟩,⟨⟨Z544,Z1617,Z3317,Z544⟩,⟨Z805,(R Z2086 u33 33),Z3619,Z805⟩,⟨(R (R Z1155 u31 31) u55 55),Z2344,Z3881,(R (R Z1155 u31 31) u55 55)⟩,⟨(R (R Z1366 u31 31) u59 59),(R Z2779 u50 50),Z4044,(R (R Z1366 u31 31) u59 59)⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z1415,(R (R (R (R Z2959 u105 105) u113 113) u123 123) u125 125),Z4077⟩,⟨Z640,(R u34 Z1801 34),Z3462,Z640⟩,⟨Z934,(R (R (R Z2221 u99 99) u111 111) u123 123),Z3733,Z934⟩,⟨Z1210,Z2453,Z3917,Z1210⟩⟩,⟨⟨(R (R (R Z349 u67 67) u69 69) u103 103),(R (R (R Z1495 u85 85) u95 95) u125 125),Z3085,Z4127⟩,⟨Z735,(R u34 Z1918 34),Z3536,Z735⟩,⟨(R u18 Z983 18),Z2255,Z3794,(R u18 Z983 18)⟩,⟨Z1248,(R (R (R Z2644 u99 99) u113 113) u123 123),(R u97 Z3948 97),Z1248⟩⟩,⟨⟨Z513,Z1526,(R Z3228 u125 125),Z4166⟩,⟨Z786,(R u39 Z2021 39),Z3589,Z786⟩,⟨(R u18 Z1081 18),(R (R (R (R Z2328 u101 101) u105 105) u111 111) u125 125),Z3848,(R u18 Z1081 18)⟩,⟨(R u18 Z1303 18),(R u53 Z2719 53),Z3977,(R u18 Z1303 18)⟩⟩,⟨⟨(R (R Z559 u67 67) u73 73),(R (R Z1628 u31 31) u64 64),Z3324,(R (R Z559 u67 67) u73 73)⟩,⟨Z809,(R u34 Z2125 34),Z3635,Z809⟩,⟨(R (R Z1180 u95 95) u119 119),Z2359,Z3885,(R (R Z1180 u95 95) u119 119)⟩,⟨(R (R Z1390 u95 95) u123 123),Z2875,Z4050,(R (R Z1390 u95 95) u123 123)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z1398,(R (R Z2884 u55 55) u64 64),Z4059⟩,⟨Z614,(R u34 Z1719 34),Z3335,Z614⟩,⟨Z820,Z2170,Z3644,Z820⟩,⟨Z1187,(R u63 (R u39 Z2390 39) 63),Z3901,Z1187⟩⟩,⟨⟨Z308,Z1430,Z2969,(R u97 Z4092 97)⟩,⟨(R (R Z665 u69 69) u73 73),(R u39 Z1854 39),Z3488,(R (R Z665 u69 69) u73 73)⟩,⟨(R Z940 u17 17),Z2228,Z3758,(R Z940 u17 17)⟩,⟨Z1222,(R u128 Z2478 128),(R u97 Z3927 97),Z1222⟩⟩,⟨⟨(R u1 Z417 1),Z1502,(R (R Z3094 u59 59) u64 64),Z4137⟩,⟨Z761,(R (R u39 Z1979 39) u55 55),Z3553,Z761⟩,⟨(R u82 Z1009 82),Z2276,Z3810,(R u82 Z1009 82)⟩,⟨(R Z1260 u17 17),Z2654,Z3957,(R Z1260 u17 17)⟩⟩,⟨⟨Z525,Z1534,(R u128 (R u127 Z3294 127) 128),Z525⟩,⟨Z792,Z2067,Z3602,Z792⟩,⟨(R u82 Z1119 82),Z2333,Z3861,(R u82 Z1119 82)⟩,⟨(R u82 Z1322 82),Z2753,Z4032,(R u82 Z1322 82)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z1403,Z2921,(R u97 Z4066 97)⟩,⟨Z625,Z1754,Z3405,Z625⟩,⟨(R u82 Z907 82),(R Z2191 u59 59),Z3688,(R u82 Z907 82)⟩,⟨Z1192,(R u63 Z2398 63),Z3907,Z1192⟩⟩,⟨⟨(R u39 Z315 39),Z1453,Z2981,(R u97 Z4102 97)⟩,⟨Z707,(R u53 (R u39 Z1868 39) 53),Z3496,Z707⟩,⟨(R (R Z964 u67 67) u81 81),Z2233,Z3763,(R (R Z964 u67 67) u81 81)⟩,⟨Z1235,Z2594,Z3936,Z1235⟩⟩,⟨⟨(R u1 Z424 1),Z1509,Z3177,Z4155⟩,⟨(R (R Z775 u95 95) u111 111),Z2011,Z3564,(R (R Z775 u95 95) u111 111)⟩,⟨(R u53 Z1032 53),(R Z2299 u61 61),Z3826,(R u53 Z1032 53)⟩,⟨(R (R Z1285 u73 73) u81 81),Z2665,Z3964,(R (R Z1285 u73 73) u81 81)⟩⟩,⟨⟨Z531,Z1542,(R u128 (R u127 Z3298 127) 128),Z531⟩,⟨Z796,Z2077,Z3615,Z796⟩,⟨(R (R Z1151 u31 31) u55 55),Z2341,Z3874,(R (R Z1151 u31 31) u55 55)⟩,⟨Z1344,(R u53 Z2762 53),Z4039,Z1344⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z1411,(R (R Z2934 u59 59) u61 61),Z4073⟩,⟨Z632,Z1766,Z3447,Z632⟩,⟨Z922,(R (R (R (R Z2217 u99 99) u105 105) u111 111) u123 123),Z3719,Z922⟩,⟨Z1200,Z2435,Z3914,Z1200⟩⟩,⟨⟨(R u39 Z319 39),(R (R Z1470 u31 31) u61 61),Z2992,Z4120⟩,⟨Z725,(R u34 Z1911 34),Z3517,Z725⟩,⟨(R u18 Z971 18),Z2241,Z3774,(R u18 Z971 18)⟩,⟨Z1242,(R (R Z2620 u55 55) u59 59),Z3940,Z1242⟩⟩,⟨⟨Z469,Z1515,(R (R Z3200 u61 61) u64 64),Z4163⟩,⟨Z783,(R u39 Z2017 39),Z3585,Z783⟩,⟨(R u53 Z1043 53),(R (R (R Z2324 u101 101) u105 105) u111 111),Z3837,(R u53 Z1043 53)⟩,⟨(R u18 Z1293 18),Z2678,Z3971,(R u18 Z1293 18)⟩⟩,⟨⟨Z545,Z1618,Z3318,Z545⟩,⟨Z806,(R Z2088 u33 33),Z3620,Z806⟩,⟨(R (R Z1176 u85 85) u95 95),Z2345,Z3882,(R (R Z1176 u85 85) u95 95)⟩,⟨(R (R Z1367 u31 31) u59 59),Z2859,Z4046,(R (R Z1367 u31 31) u59 59)⟩⟩⟩,⟨⟨⟨Z300,Z1418,(R (R (R (R Z2964 u105 105) u113 113) u123 123) u125 125),Z4078⟩,⟨Z647,(R u34 Z1802 34),Z3463,Z647⟩,⟨Z935,(R (R (R (R Z2222 u99 99) u105 105) u111 111) u123 123),Z3735,Z935⟩,⟨Z1213,(R Z2456 u64 64),Z3919,Z1213⟩⟩,⟨⟨Z353,(R (R (R Z1497 u85 85) u95 95) u125 125),Z3087,Z4129⟩,⟨(R Z747 u31 31),(R u34 Z1922 34),Z3540,(R Z747 u31 31)⟩,⟨(R u18 Z985 18),Z2256,Z3799,(R u18 Z985 18)⟩,⟨Z1251,(R (R (R (R Z2646 u99 99) u113 113) u119 119) u123 123),Z3950,Z1251⟩⟩,⟨⟨Z517,Z1527,(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64),Z4167⟩,⟨Z787,Z2025,Z3591,Z787⟩,⟨(R u18 Z1083 18),Z2329,Z3849,(R u18 Z1083 18)⟩,⟨(R u18 Z1306 18),(R (R (R u53 Z2721 53) u55 55) u61 61),Z3979,(R u18 Z1306 18)⟩⟩,⟨⟨Z565,(R (R Z1629 u31 31) u64 64),Z3325,Z565⟩,⟨Z811,(R u34 Z2128 34),Z3637,Z811⟩,⟨(R (R (R Z1181 u85 85) u95 95) u119 119),Z2365,Z3886,(R (R (R Z1181 u85 85) u95 95) u119 119)⟩,⟨(R (R Z1392 u95 95) u123 123),Z2878,(R u97 Z4052 97),(R (R Z1392 u95 95) u123 123)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z1399,(R u128 Z2903 128),Z4061⟩,⟨Z618,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z3337,Z618⟩,⟨(R u18 Z890 18),Z2174,Z3680,(R u18 Z890 18)⟩,⟨Z1189,(R u63 Z2392 63),Z3902,Z1189⟩⟩,⟨⟨(R u39 Z309 39),Z1437,Z2972,(R u97 Z4096 97)⟩,⟨Z671,(R u53 (R u39 Z1855 39) 53),Z3489,Z671⟩,⟨(R Z941 u17 17),Z2229,Z3759,(R Z941 u17 17)⟩,⟨Z1225,(R Z2483 u111 111),Z3930,Z1225⟩⟩,⟨⟨(R u1 Z420 1),Z1503,(R (R Z3096 u59 59) u64 64),Z4139⟩,⟨(R Z772 u111 111),(R (R u39 Z1982 39) u55 55),Z3559,(R Z772 u111 111)⟩,⟨(R u82 Z1011 82),Z2281,Z3813,(R u82 Z1011 82)⟩,⟨Z1262,Z2655,Z3958,Z1262⟩⟩,⟨⟨Z528,Z1536,(R u128 (R u127 Z3295 127) 128),Z528⟩,⟨Z793,Z2070,Z3604,Z793⟩,⟨Z1129,Z2335,Z3866,Z1129⟩,⟨(R u82 Z1323 82),(R u53 Z2755 53),Z4034,(R u82 Z1323 82)⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z1404,Z2922,Z4068⟩,⟨Z628,(R u39 Z1763 39),Z3424,Z628⟩,⟨(R u82 Z910 82),(R Z2193 u59 59),Z3697,(R u82 Z910 82)⟩,⟨Z1196,(R u63 (R u39 Z2399 39) 63),Z3908,Z1196⟩⟩,⟨⟨(R u39 Z316 39),Z1455,(R Z2989 u50 50),Z4114⟩,⟨Z720,(R u53 Z1872 53),Z3498,Z720⟩,⟨(R (R Z966 u67 67) u81 81),Z2235,Z3764,(R (R Z966 u67 67) u81 81)⟩,⟨Z1236,(R (R Z2615 u55 55) u59 59),Z3937,Z1236⟩⟩,⟨⟨(R u1 Z426 1),Z1510,Z3194,Z4156⟩,⟨Z777,(R u39 Z2013 39),Z3575,Z777⟩,⟨Z1037,(R Z2300 u61 61),Z3829,Z1037⟩,⟨(R (R Z1286 u73 73) u81 81),(R Z2670 u50 50),Z3965,(R (R Z1286 u73 73) u81 81)⟩⟩,⟨⟨Z532,Z1551,(R u128 (R u127 Z3299 127) 128),Z532⟩,⟨Z797,Z2080,Z3616,Z797⟩,⟨(R (R Z1153 u31 31) u55 55),Z2342,Z3875,(R (R Z1153 u31 31) u55 55)⟩,⟨(R (R Z1363 u31 31) u59 59),Z2767,Z4040,(R (R Z1363 u31 31) u59 59)⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),Z1412,(R (R Z2935 u59 59) u61 61),Z4075⟩,⟨Z633,(R Z1770 u33 33),Z3456,Z633⟩,⟨Z924,(R (R (R Z2219 u105 105) u111 111) u123 123),Z3722,Z924⟩,⟨Z1202,Z2446,Z3915,Z1202⟩⟩,⟨⟨(R u39 Z320 39),(R (R Z1471 u31 31) u61 61),(R (R Z3017 u106 106) u114 114),Z4123⟩,⟨Z726,(R u34 Z1916 34),Z3521,Z726⟩,⟨(R u18 Z972 18),Z2242,Z3787,(R u18 Z972 18)⟩,⟨Z1245,(R (R (R (R Z2641 u99 99) u113 113) u119 119) u123 123),Z3945,Z1245⟩⟩,⟨⟨Z497,Z1516,(R (R Z3201 u61 61) u64 64),Z4164⟩,⟨Z784,(R u39 Z2019 39),Z3586,Z784⟩,⟨(R Z1044 u17 17),(R (R (R Z2325 u105 105) u111 111) u125 125),Z3840,(R Z1044 u17 17)⟩,⟨(R u18 Z1297 18),(R (R Z2699 u100 100) u114 114),Z3972,(R u18 Z1297 18)⟩⟩,⟨⟨Z548,Z1620,Z3319,Z548⟩,⟨Z807,(R u34 Z2119 34),Z3632,Z807⟩,⟨(R (R (R Z1177 u85 85) u95 95) u119 119),Z2354,Z3883,(R (R (R Z1177 u85 85) u95 95) u119 119)⟩,⟨Z1381,Z2871,Z4048,Z1381⟩⟩⟩,⟨⟨⟨(R u39 Z304 39),Z1420,Z2965,(R u97 Z4082 97)⟩,⟨Z648,(R u34 Z1810 34),Z3464,Z648⟩,⟨Z936,Z2223,Z3739,Z936⟩,⟨Z1216,(R Z2458 u64 64),Z3923,Z1216⟩⟩,⟨⟨Z391,(R (R (R Z1499 u85 85) u95 95) u125 125),Z3091,Z4131⟩,⟨(R Z748 u31 31),(R u39 Z1962 39),Z3542,(R Z748 u31 31)⟩,⟨(R u82 Z997 82),Z2259,Z3800,(R u82 Z997 82)⟩,⟨Z1254,Z2647,Z3951,Z1254⟩⟩,⟨⟨Z518,Z1528,(R u128 (R u127 Z3291 127) 128),Z518⟩,⟨Z789,Z2028,Z3595,Z789⟩,⟨(R u18 Z1087 18),Z2330,Z3854,(R u18 Z1087 18)⟩,⟨Z1311,(R (R (R u53 Z2722 53) u55 55) u61 61),Z3980,Z1311⟩⟩,⟨⟨Z575,(R (R Z1630 u31 31) u64 64),Z3327,Z575⟩,⟨Z812,(R u34 Z2131 34),Z3639,Z812⟩,⟨Z1182,(R (R Z2376 u102 102) u106 106),Z3895,Z1182⟩,⟨(R (R Z1393 u95 95) u123 123),(R (R Z2880 u55 55) u64 64),Z4054,(R (R Z1393 u95 95) u123 123)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
