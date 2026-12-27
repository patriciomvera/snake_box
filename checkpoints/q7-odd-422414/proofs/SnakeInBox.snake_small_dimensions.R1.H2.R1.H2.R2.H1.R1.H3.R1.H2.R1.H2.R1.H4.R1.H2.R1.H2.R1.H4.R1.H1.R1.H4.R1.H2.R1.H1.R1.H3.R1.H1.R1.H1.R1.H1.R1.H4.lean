import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def s2076481 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 16241279066) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 32439284424723) (lf 66526963769431) (lf 3440961)) (node (lf 11745239183) (lf 101717107875993) (lf 1908965) (lf 3506545)) (node (lf 7969822190145161576596) (lf 630857) (lf 909393) (lf 10940022812)) (node (lf 1482921) (lf 15906513101) (lf 139104664527069) (lf 12214517814))) (node (node (node (lf 4764917767) (lf 16643981413) (lf 4764917767) (lf 4764917767)) (lf 8929061901273753084066) (lf 136354006204568) (lf 3440975)) (node (lf 10403094675) (lf 11584834534455804051482) (lf 127558852591782) (lf 3375485)) (node (lf 12550627475) (lf 56630687948871) (lf 134156727763122) (lf 138548935098396)) (node (lf 127005875364007) (lf 53331750412365) (lf 3293443) (lf 12483076154))) (node (node (lf 900812294115631238) (lf 12685090997) (lf 68725987057749) (lf 3473755)) (node (lf 954862087250813074) (lf 8389107765) (lf 13355938164705535475786) (lf 12214992950)) (node (lf 10805764239) (lf 15638012103) (lf 136905641320661) (lf 786467)) (node (lf 1342130965958639626) (lf 102158438020455122562727954) (lf 3244315) (lf 1876163))) (node (node (lf 13624500363) (lf 101717107859607) (lf 1585320401323032608) (lf 3457383)) (node (lf 12282159239) (lf 4228325409) (lf 139104127639757) (lf 100065759117336)) (node (lf 88521223381137) (lf 129206375243915) (lf 1693419988130267192) (lf 1597614)) (node (lf 11611234445) (lf 16443449557) (lf 3309867) (lf 16643981390)))) (node (node (node (node (lf 1597575) (lf 1876064) (lf 1597575) (lf 1597575)) (lf 92484965266054652776169490) (lf 66526426882073) (lf 3178821)) (node (lf 7674566190327676371080) (lf 136901614182553) (lf 57731273482311) (lf 3506547)) (node (lf 1269787) (lf 1745091) (lf 1990771) (lf 10469531676)) (node (lf 1876149) (lf 15906480269) (lf 139104597409980) (lf 15369420854))) (node (node (node (lf 10134610055) (lf 128658296356966) (lf 10134610055) (lf 10134610055)) (lf 3825639475) (lf 50033349713947) (lf 3359063)) (node (lf 12013723795) (lf 103916399583387) (lf 7047274569) (lf 3506557)) (node (lf 85837127663781805736280084) (lf 98531217821732469624815622) (lf 68727597867123) (lf 12215148598)) (node (lf 8486285992611741450374) (lf 6510223439) (lf 3482023) (lf 133053390143546))) (node (node (lf 1812062219) (lf 16443220149) (lf 68725987057693) (lf 3375457)) (node (lf 47830433718291) (lf 139100906021045) (lf 130307900334283) (lf 1179734)) (node (lf 1269911) (lf 14027399305) (lf 134706483601589) (lf 15436374118)) (node (lf 102815948431499) (lf 5973385299) (lf 3522845) (lf 16241942642))) (node (node (lf 112709673787531) (lf 101167352037526) (lf 106993846205060452603936802) (lf 3391851)) (node (lf 31338296188951) (lf 499745) (lf 1135037413930598604) (lf 10201186328)) (node (lf 352291) (lf 5436448843) (lf 136905641238713) (lf 1425504)) (node (lf 15906218125) (lf 48934106587207) (lf 3424567) (lf 827478)))) (node (node (node (node (lf 1335443) (lf 16643981408) (lf 1335443) (lf 1335443)) (lf 133602945179827) (lf 53332287234073) (lf 3293509)) (node (lf 936836693155217544) (lf 1116994424628641944) (lf 13208364209916567371814) (lf 3252619)) (node (lf 50031738707987) (lf 1745101) (lf 1666395641519816786) (lf 10469720092)) (node (lf 1324087979878400006) (lf 61028331806791) (lf 909375) (lf 136351656640566))) (node (node (node (lf 13355901063) (lf 133056611369066) (lf 13355901063) (lf 13355901063)) (lf 3825639445) (lf 1558295504352788506) (lf 3490135)) (node (lf 14161436819) (lf 103366643761306) (lf 136904835915977) (lf 3441023)) (node (lf 121506572230797) (lf 5973286983) (lf 68727329415221) (lf 1335363)) (node (lf 15637749927) (lf 1728595) (lf 3162383) (lf 1597518))) (node (node (lf 5033385995) (lf 31339772796967) (lf 138553297895628) (lf 3514795)) (node (lf 47832446984211) (lf 139100905971869) (lf 129758144315562) (lf 15704653930)) (node (lf 1318945) (lf 1663051) (lf 9298276040563618513076) (lf 16241680498)) (node (lf 129205167055019) (lf 7852466261) (lf 3309861) (lf 704590))) (node (node (lf 918828891648401546) (lf 3825655833) (lf 8634112179769926238370) (lf 3244397)) (node (lf 84628054252200188107210772) (lf 581699) (lf 909419) (lf 10201374744)) (node (lf 1400995) (lf 7315529805) (lf 136905573990584) (lf 15704899690)) (node (lf 11745444006) (lf 1540279456911474710) (lf 3391803) (lf 16241279062)))) (node (node (node (node (lf 1543626759) (lf 15704342629) (lf 1543626759) (lf 1543626759)) (lf 133603213631667) (lf 136903762026649) (lf 3162443)) (node (lf 3422740499) (lf 33539064487963) (lf 128108608413863) (lf 3449251)) (node (lf 10537361547) (lf 1630279) (lf 134706483716275) (lf 126454307012636)) (node (lf 127005338443943) (lf 12322920481182758551566) (lf 3195139) (lf 12482887738))) (node (node (node (lf 84122371432583) (lf 138555109113976) (lf 84122371432583) (lf 84122371432583)) (lf 12416622771) (lf 68725987057755) (lf 3293529)) (node (lf 86321931657363) (lf 4094124061) (lf 1117020815994978472) (lf 10201727000)) (node (lf 8117414157133615939724) (lf 5436416009) (lf 112434528969722038816768052) (lf 704547)) (node (lf 1044936279962468488) (lf 63228026216531) (lf 3277077) (lf 1597530))) (node (node (lf 11476787339) (lf 11437260579666835849238) (lf 53332555735073) (lf 3342691)) (node (lf 10268893319) (lf 1135011022027194524) (lf 7315742797) (lf 85772107743256)) (node (lf 6509830169) (lf 58829979639883) (lf 2039929) (lf 16912769148)) (node (lf 8633859947400709554314) (lf 14832804051) (lf 3309863) (lf 1876046))) (node (node (lf 9731956875) (lf 8120639541) (lf 860261) (lf 3408241)) (node (lf 119307280507017) (lf 1630403) (lf 7449960527) (lf 133051108442136)) (node (lf 1384611) (lf 14832738507) (lf 1711436585663037532) (lf 102266795671606)) (node (lf 96218677297294) (lf 53332287348821) (lf 3277117) (lf 827482))))) (node (node (node (node (node (lf 1138823) (lf 16643981402) (lf 1138823) (lf 1138823)) (lf 63225878470707) (lf 53332287348761) (lf 3506497)) (node (lf 11745222795) (lf 136901614297257) (lf 1941733) (lf 3359091)) (node (lf 7969822186296669536392) (lf 11953940565911115726914) (lf 893009) (lf 11678220316)) (node (lf 1876137) (lf 14027432077) (lf 139104664527037) (lf 12214550582))) (node (node (node (lf 4765048839) (lf 16644874360) (lf 4765048839) (lf 4765048839)) (lf 8929043885775664726162) (lf 136354006106264) (lf 3457359)) (node (lf 12013707411) (lf 11584834534455803985946) (lf 127008761233574) (lf 3391869)) (node (lf 12550627467) (lf 47834057990151) (lf 1099011914909499570) (lf 1425443)) (node (lf 127005338427527) (lf 5436465229) (lf 3326211) (lf 15369453626))) (node (node (lf 900812294652502150) (lf 12416622741) (lf 53332555767837) (lf 3490139)) (node (lf 954862087519248530) (lf 8389107741) (lf 13355938164705535475754) (lf 12483428410)) (node (lf 1319063) (lf 13490512009) (lf 136905641320629) (lf 1335392)) (node (lf 102816082665643) (lf 133055135768770) (lf 3326235) (lf 15436636262))) (node (node (lf 7453250302387237781643) (lf 100617327796375) (lf 1585320401054597152) (lf 3506535)) (node (lf 819738705199775878) (lf 516129) (lf 139104127639725) (lf 102264782405656)) (node (lf 88521156264080) (lf 128656552321218) (lf 1693419988130136120) (lf 1425486)) (node (lf 15906218155) (lf 14564368533) (lf 3277107) (lf 16912449614)))) (node (node (node (node (lf 1204363) (lf 15435874400) (lf 1204363) (lf 1204363)) (lf 92487031319405306755432466) (lf 66526963769429) (lf 3195205)) (node (lf 936828446616682632) (lf 833265998702641304) (lf 61029808365639) (lf 3277173)) (node (lf 50029725442067) (lf 1679561) (lf 64329148555347) (lf 13087506460)) (node (lf 1026919682631073954) (lf 44535523139655) (lf 139104597278908) (lf 126456051843126))) (node (node (node (lf 11208351879) (lf 133056342933606) (lf 11208351879) (lf 11208351879)) (lf 4094074931) (lf 1558296054712647754) (lf 3408215)) (node (lf 14161207443) (lf 102816351084699) (lf 66527500755017) (lf 3359103)) (node (lf 85837127663781805736280076) (lf 126457260597442) (lf 66528306159701) (lf 12482723875)) (node (lf 8486322021408760414342) (lf 6510223437) (lf 3514795) (lf 136351925076026))) (node (node (lf 2885804043) (lf 16443154581) (lf 68725718556701) (lf 3408225)) (node (lf 30238247673863) (lf 103916399599773) (lf 130307900334251) (lf 1179738)) (node (lf 1269903) (lf 15638143177) (lf 139104933028053) (lf 15704342563)) (node (lf 129205167038635) (lf 6241820755) (lf 3178789) (lf 16643981379))) (node (node (lf 95118293049483) (lf 100617260679318) (lf 106994141352965631956762658) (lf 3457387)) (node (lf 48930482233367) (lf 466977) (lf 1135037413930598572) (lf 10201251864)) (node (lf 417827) (lf 6241755211) (lf 136905641107641) (lf 1425509)) (node (lf 1062952877763674252) (lf 48934106587159) (lf 3506487) (lf 1876054)))) (node (node (node (node (lf 1597587) (lf 16912449632) (lf 1597587) (lf 1597587)) (lf 102816485367955) (lf 66526963769369) (lf 3342661)) (node (lf 1204243) (lf 1116994424494424216) (lf 13208364209916567142438) (lf 3375481)) (node (lf 50031738707979) (lf 1876173) (lf 1666395641519816754) (lf 10469769244)) (node (lf 1324114368157466630) (lf 61028197556295) (lf 25636487230) (lf 138550679928886))) (node (node (node (lf 13356032135) (lf 136355146301546) (lf 13356032135) (lf 13356032135)) (lf 7852204085) (lf 1810525) (lf 3539287)) (node (lf 7748434236364146507923) (lf 102816283967642) (lf 136904835915945) (lf 3473791)) (node (lf 6936696433977169445004) (lf 7047028807) (lf 68727597867093) (lf 1597603)) (node (lf 12416524425) (lf 50033618231379) (lf 3211535) (lf 704579))) (node (node (lf 11476770955) (lf 34638441930775) (lf 121510263619740) (lf 3539297)) (node (lf 47832446984199) (lf 139100905906333) (lf 129207784521898) (lf 16241524850)) (node (lf 2214830105) (lf 50033081294923) (lf 9150688575524852891828) (lf 16643981347)) (node (lf 129204361715851) (lf 5973385237) (lf 3326245) (lf 737358))) (node (node (lf 918828892453707914) (lf 8120639543) (lf 8929260084949279064226) (lf 3342701)) (node (lf 84628054252200188107210760) (lf 614467) (lf 909415) (lf 15369175064)) (node (lf 1466531) (lf 5436448781) (lf 136904768684216) (lf 16241770610)) (node (lf 96218677297294) (lf 1540279456911376406) (lf 3440955) (lf 16643981398)))) (node (node (node (node (lf 2617368583) (lf 15705350250) (lf 2617368583) (lf 2617368583)) (lf 133602945163411) (lf 136903761928345) (lf 3342667)) (node (lf 5570224147) (lf 33539064422427) (lf 127558852821190) (lf 3506553)) (node (lf 12550643867) (lf 47834058006599) (lf 134706483585203) (lf 128653330300956)) (node (lf 100616656707719) (lf 12322920481182758518798) (lf 3227907) (lf 12482953274))) (node (node (lf 92919001391241) (lf 12685058227) (lf 53332555816989) (lf 3359067)) (node (lf 99516071190675) (lf 8389107771) (lf 1925227) (lf 10470162460)) (node (lf 8117414155484147122316) (lf 7047159881) (lf 112434676543674628493180980) (lf 1335382)) (node (lf 1400875) (lf 50033618214931) (lf 3293461) (lf 786499))) (node (node (lf 13624270987) (lf 11437260579116744491030) (lf 53332287299617) (lf 3359079)) (node (lf 12282175639) (lf 516155) (lf 68726792478797) (lf 10200834072)) (node (lf 10805813401) (lf 50033081278475) (lf 66528306077785) (lf 12215238710)) (node (lf 8633913990596238000266) (lf 16443416787) (lf 3326247) (lf 15435874382))) (node (node (lf 96216999387275) (lf 8120639513) (lf 893029) (lf 3441009)) (node (lf 101715631349897) (lf 1663171) (lf 7449927759) (lf 136349643374616)) (node (lf 1417379) (lf 15906480331) (lf 1711436585663037500) (lf 12214362166)) (node (lf 1466419) (lf 66526426882133) (lf 3350935) (lf 1876058))))) (node (node (node (node (node (lf 1204359) (lf 16912449626) (lf 1204359) (lf 1204359)) (lf 63225610002451) (lf 66526426882121) (lf 3522881)) (node (lf 11745222791) (lf 136901614297241) (lf 2007269) (lf 3391859)) (node (lf 7969822190145161576584) (lf 1646787) (lf 860241) (lf 100066027552796)) (node (lf 1482925) (lf 15906611405) (lf 139104664395965) (lf 12214599734))) (node (node (node (lf 9597689991) (lf 16912449637) (lf 9597689991) (lf 9597689991)) (lf 8929061900174174208146) (lf 51133398278219) (lf 3490127)) (node (lf 14161191059) (lf 11584834533905444192282) (lf 1908841) (lf 3416479)) (node (lf 837755303000948874) (lf 56630151012359) (lf 133605831098546) (lf 1425571)) (node (lf 127005875298439) (lf 53331750412361) (lf 3350935) (lf 126456320278586))) (node (node (lf 1138699) (lf 16443187381) (lf 68725987057741) (lf 3539291)) (node (lf 1237015) (lf 11658900734477227950108) (lf 13355938164705535279146) (lf 1597584)) (node (lf 1319055) (lf 14564335817) (lf 139104664576213) (lf 1335397)) (node (lf 96218878664843) (lf 116562394103954) (lf 3375389) (lf 15705071722))) (node (node (lf 86321394720907) (lf 101167352135846) (lf 1859683) (lf 3309929)) (node (lf 1253401) (lf 499769) (lf 130307900154029) (lf 10201096216)) (node (lf 1335331) (lf 112163810721930) (lf 1693419987324829752) (lf 1425494)) (node (lf 12684992653) (lf 16443482325) (lf 3359031) (lf 737366)))) (node (node (node (node (lf 1335435) (lf 15704342624) (lf 1335435) (lf 1335435)) (lf 102816619602099) (lf 53332287332377) (lf 3227973)) (node (lf 936836693155233932) (lf 1116994424628740264) (lf 56631493189671) (lf 3309941)) (node (lf 50029725442059) (lf 1745097) (lf 64329148424243) (lf 10469621788)) (node (lf 1368103) (lf 61028331806795) (lf 139104060407996) (lf 128655075131446))) (node (node (node (lf 13355835527) (lf 136354877866086) (lf 13355835527) (lf 13355835527)) (lf 7852171315) (lf 1558296054712647706) (lf 3424599)) (node (lf 12013756563) (lf 103366643826858) (lf 8121032777) (lf 3383707)) (node (lf 121506840682651) (lf 109964519030918) (lf 66528306159669) (lf 12483584058)) (node (lf 12416524455) (lf 6510223433) (lf 3547567) (lf 138550948364346))) (node (node (lf 5033287691) (lf 9002857885867424759956) (lf 139103053717661) (lf 3440993)) (node (lf 47830433718279) (lf 139100906021037) (lf 129758144512202) (lf 1179744)) (node (lf 1237135) (lf 14564270217) (lf 139104933028021) (lf 15704809578)) (node (lf 129204227498123) (lf 7852433491) (lf 3195173) (lf 16644595832))) (node (node (lf 95118293082253) (lf 1515577) (lf 106994141370980030466244642) (lf 3506539)) (node (lf 48932092846103) (lf 1441185969646010400) (lf 1067481769849749676) (lf 10201284632)) (node (lf 811043) (lf 5167996941) (lf 136905574121688) (lf 1876142)) (node (lf 96218744414351) (lf 48934106488855) (lf 3522871) (lf 15435874390)))) (node (node (node (node (lf 873787397950750854) (lf 15435874405) (lf 873787397950750854) (lf 873787397950750854)) (lf 133603213615283) (lf 103972048106303450790821912) (lf 3211591)) (node (lf 5570207763) (lf 1531963) (lf 13208364209366475784230) (lf 3408249)) (node (lf 10404224881745549475850) (lf 1876181) (lf 1666395641519685682) (lf 10469810204)) (node (lf 100617059377319) (lf 43435743043599) (lf 3162371) (lf 12482797626))) (node (node (node (lf 7305658333200028598407) (lf 138554169589866) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 4094074901) (lf 53332555817045) (lf 3178841)) (node (lf 29139004497941) (lf 1548349) (lf 136904835670185) (lf 3506559)) (node (lf 8117288054694580748428) (lf 5973352521) (lf 68727597867061) (lf 639011)) (node (lf 15637881001) (lf 63227757764691) (lf 3326223) (lf 1597526))) (node (node (lf 13624254603) (lf 11437260579666835947558) (lf 53332555800657) (lf 3162467)) (node (lf 10268893331) (lf 851282596235411612) (lf 1941613) (lf 16644178040)) (node (lf 53328528777241) (lf 58829174317131) (lf 9298262528114529304756) (lf 16644333688)) (node (lf 129205167022219) (lf 7852499029) (lf 3162407) (lf 786510))) (node (node (lf 1171471) (lf 66524279136281) (lf 8929278099347788546210) (lf 3285391)) (node (lf 84122774184073) (lf 680003) (lf 909391) (lf 126454038577176)) (node (lf 1859747) (lf 7315628109) (lf 2072701) (lf 16644423800)) (node (lf 11745443982) (lf 1540278906820018198) (lf 3506491) (lf 16912449622)))) (node (node (node (node (lf 4764852231) (lf 16241279077) (lf 4764852231) (lf 4764852231)) (lf 133603213598867) (lf 136354006204616) (lf 3359055)) (node (lf 3422773267) (lf 32439015923739) (lf 127558852821158) (lf 3187075)) (node (lf 102814874558611) (lf 56630151028807) (lf 134156727894226) (lf 133051376877596)) (node (lf 127005875314855) (lf 12322920480632667160590) (lf 3260675) (lf 12482986042))) (node (node (lf 110511187435657) (lf 12148170901) (lf 68725718605901) (lf 3391835)) (node (lf 99516339658901) (lf 68723570860061) (lf 61030211084363) (lf 1335440)) (node (lf 10805797015) (lf 14027399367) (lf 112434676557187076642734132) (lf 737315)) (node (lf 58827831861259) (lf 63227757748243) (lf 3375385) (lf 1597536))) (node (node (lf 11476885643) (lf 101717107957927) (lf 1585320401323098192) (lf 3408231)) (node (lf 100615582834823) (lf 516151) (lf 8389501005) (lf 10939990040)) (node (lf 10805813393) (lf 58829174300683) (lf 66528305946681) (lf 12483674170)) (node (lf 8633913991695749628042) (lf 14295916693) (lf 3162411) (lf 15704342606))) (node (node (lf 9731956871) (lf 101717107974297) (lf 958565) (lf 3457393)) (node (lf 6789122479188201341064) (lf 1728707) (lf 909421) (lf 138548666662936)) (node (lf 1482915) (lf 13758980237) (lf 1711436585662906428) (lf 13087719478)) (node (lf 32439284441139) (lf 48934106603545) (lf 3375425) (lf 15435874394))))) (node (node (node (node (node (lf 1335431) (lf 827488) (lf 1335431) (lf 1335431)) (lf 63225878437907) (lf 48934106505241) (lf 3547567)) (node (lf 720655664502898824) (lf 136901614280857) (lf 1892455) (lf 3424627)) (node (lf 7969822190145161560200) (lf 1679555) (lf 1657385143260479568) (lf 102265050841116)) (node (lf 1876141) (lf 14832738445) (lf 139104597410012) (lf 12214640694))) (node (node (node (lf 11208302727) (lf 16913309820) (lf 11208302727) (lf 11208302727)) (lf 8929061901273685835922) (lf 51133398212635) (lf 3162451)) (node (lf 10403111059) (lf 103916399648939) (lf 8121032807) (lf 3473789)) (node (lf 1286173) (lf 98531217785703672605851654) (lf 2007157) (lf 12214255651)) (node (lf 6715398561535624495238) (lf 5436465225) (lf 3449251) (lf 128655343566906))) (node (node (lf 5033271307) (lf 12685058197) (lf 53332555702301) (lf 3318163)) (node (lf 30238247673875) (lf 103916399665309) (lf 13355938164155175485482) (lf 1179726)) (node (lf 10403111055) (lf 15638077641) (lf 139104664576181) (lf 15435874339)) (node (lf 129204361732267) (lf 1744981) (lf 3490077) (lf 16241279043))) (node (node (lf 95117487743115) (lf 101167352135830) (lf 63229100089443) (lf 3359083)) (node (lf 48929945346069) (lf 4094107681) (lf 139104127393965) (lf 13087473688)) (node (lf 319523) (lf 1679437) (lf 136905641238745) (lf 1425498)) (node (lf 15906349229) (lf 16443416725) (lf 3408183) (lf 786518)))) (node (node (node (node (lf 1597579) (lf 16241279072) (lf 1597579) (lf 1597579)) (lf 100617462112403) (lf 66526963769417) (lf 3260741)) (node (lf 936836693155233928) (lf 1116994424628740248) (lf 13208364209916567371846) (lf 3342709)) (node (lf 50031738724379) (lf 1876169) (lf 63228563054643) (lf 10469687324)) (node (lf 56628540137479) (lf 44535523139599) (lf 1139544861982818492) (lf 133053121708086))) (node (node (node (lf 11208417415) (lf 138553901154406) (lf 11208417415) (lf 11208417415)) (lf 4094107701) (lf 1558296054712582170) (lf 3473751)) (node (lf 14161240211) (lf 103366643826842) (lf 13282196222757368004680) (lf 3408255)) (node (lf 121506572230805) (lf 1646665) (lf 68727329415253) (lf 1597475)) (node (lf 11342766217) (lf 14027423944) (lf 3383707) (lf 639043))) (node (node (lf 2885902347) (lf 1499191) (lf 139103053652125) (lf 3490145)) (node (lf 47832447000599) (lf 139100906021021) (lf 129758144512170) (lf 15436218470)) (node (lf 87971266216078) (lf 15638012041) (lf 136905641074869) (lf 16241279011)) (node (lf 102816082649227) (lf 6241853525) (lf 3260709) (lf 16913031292))) (node (node (lf 112710479126669) (lf 3825655861) (lf 133606435250403) (lf 3178861)) (node (lf 48932092846101) (lf 1597507) (lf 1135037413527748780) (lf 10201333784)) (node (lf 1368227) (lf 6241787981) (lf 136905574121656) (lf 15436464230)) (node (lf 96218677297294) (lf 1540279456911474758) (lf 3359035) (lf 15704342614)))) (node (node (node (node (lf 1105927) (lf 15436914790) (lf 1105927) (lf 1105927)) (lf 102816619585683) (lf 103972048137830297449857048) (lf 3342663)) (node (lf 1812127763) (lf 33539064487979) (lf 128108608643239) (lf 3424633)) (node (lf 10537361555) (lf 1026937276964864194) (lf 1666395090623021106) (lf 15369207836)) (node (lf 96218610196615) (lf 12322920481182758551622) (lf 3187075) (lf 13087752250))) (node (node (node (lf 1122313) (lf 138554706460786) (lf 1122313) (lf 1122313)) (lf 7852236853) (lf 53332555817037) (lf 3211609)) (node (lf 10182981059645284720658) (lf 4094124085) (lf 1049465172316979368) (lf 3539327)) (node (lf 8117414157133615939732) (lf 7047094345) (lf 112434676557187077582389332) (lf 1335374)) (node (lf 15637749897) (lf 63228026200147) (lf 3178773) (lf 737347))) (node (node (lf 10403045515) (lf 11437260579666835947542) (lf 53332555800609) (lf 3309923)) (node (lf 100615582834835) (lf 1135011022429913260) (lf 8389501035) (lf 16912613500)) (node (lf 6509830173) (lf 58829979623499) (lf 9298276040562678857908) (lf 16912449571)) (node (lf 6862972516324592599178) (lf 14564368595) (lf 3211559) (lf 827470))) (node (node (lf 148435076464646) (lf 3825639449) (lf 827491) (lf 3375473)) (node (lf 119307817394327) (lf 811075) (lf 7449960551) (lf 128653061865496)) (node (lf 160535408967714) (lf 14027432139) (lf 68727329366109) (lf 16912859260)) (node (lf 11745411214) (lf 1777753) (lf 3522875) (lf 786522)))) (node (node (node (node (lf 2617434119) (lf 16242221170) (lf 2617434119) (lf 2617434119)) (lf 6863008549520194945170) (lf 119311240331416) (lf 3408207)) (node (lf 10134659219) (lf 11584834534455804051498) (lf 1044962122311188646) (lf 3219847)) (node (lf 102814874558603) (lf 56630687899719) (lf 134156727894194) (lf 136349911810076)) (node (lf 100617059360903) (lf 1712209) (lf 3285391) (lf 12483035194))) (node (node (lf 900803498022609030) (lf 16443154611) (lf 68725718605853) (lf 3440987)) (node (lf 117108525703317) (lf 4094074909) (lf 61030076801099) (lf 1425552)) (node (lf 1319067) (lf 14564270279) (lf 139104933028083) (lf 1335386)) (node (lf 1342104577679573002) (lf 63228026183699) (lf 3522841) (lf 1597541))) (node (node (lf 13624369291) (lf 101717107957911) (lf 1585320401323098144) (lf 3424615)) (node (lf 12282159251) (lf 4228341815) (lf 13429788191944845590604) (lf 11678187544)) (node (lf 10805780625) (lf 99740291179273090748661770) (lf 1693419988130267224) (lf 1425475)) (node (lf 12684992683) (lf 14832836821) (lf 3244331) (lf 16241279054))) (node (node (lf 96216999387271) (lf 136901614297269) (lf 1876195) (lf 3482023)) (node (lf 7969714099905612644488) (lf 1859779) (lf 909417) (lf 10469269532)) (node (lf 1417385) (lf 14832771277) (lf 1711436585126035516) (lf 12214452278)) (node (lf 63225878454323) (lf 53332287348809) (lf 3408193) (lf 15704342618))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe5a41dc47b09bd 0x1f8441ec3a909ea 0x13d43ed483f9022 0xd1418b484189e6) (w 0x2116279876e9087 0x2042423c6ad0cb5 0x17f2424c80b094e 0x16b4302484b8d5a)) (q (w 0x213634c86968c0b 0x1a6433d484f8c02 0x11bc24d467b8d2e 0x1da40e8879e90a3) (w 0xb743ad485385b6 0x215e34c864c90ab 0x216623186978d2e 0x129c2af485b8ac6))) (q (q (w 0x16bc355859290bb 0x1a4a430c69310bf 0x1ab432448638d5a 0x219e35686aa90cb) (w 0x118c434c5930c92 0x21b6423869290d7 0x13cc253885d091e 0x17be35685ee90df)) (q (w 0x1254330c5a90cc1 0x9ac0d6826690e3 0x219e433869290e7 0x21d642e84f310c1) (w 0x1c3a43bc8630bc9 0x36c133487982b6 0x21f60d884b890f7 0x19c243fc6ad0ced)))) (q (q (q (w 0xc0c26f860d0d22 0x22060e881f88ce3 0x220e06e819f04d1 0x118a442c2190559) (w 0x218442e48878a02 0x222e35a85929113 0x22362c985ad0d6d 0x223e16d82dd0ef1)) (q (w 0x21e2448c2db0eb9 0x104c3f286eb0876 0x54423184610802 0x5cc10e801490f3) (w 0x225613982549127 0x10a44bc2450aad 0x21fc32d4899804e 0x16c268487f8a0e))) (q (q (w 0x8e410f489b83ea 0x77c0f18588913b 0x228629f8520913f 0x228e35186a50c95) (w 0x22963da873b0029 0x1df439480830029 0x16bc35048a78eb6 0x22ae328864e9153)) (q (w 0x19fc31148ad8c06 0x18963288624915f 0x17fa458c5a70bd1 0x18ea459c6a30d4a) (w 0x22de32488b58d5a 0x17c245cc5ab0be9 0x22e432148bb8d4a 0x1ee439f80149173))))) (q (q (q (q (w 0x1d643e780148e7f 0x1d0c3de80148eb3 0x1e5c39680148e87 0x22f608b81190e5b) (w 0x5dc2dc86750b9d 0x169430945b9816e 0x164a45fc5d30606 0x22342f648c18d62)) (q (w 0x230e0d081f0911b 0x158a2f2c6ad0bc9 0x17942fe484f909e 0x16ae2d585ea918b) (w 0x231e24184850b0d 0x18a2464c6990c59 0x1ca400a48cb8d5a 0x232431047298efa))) (q (q (w 0x233e0e281f4919b 0x23463c082730fe5 0x1e42469c1a104d5 0x23563c287810802) (w 0x1a8a46bc8cb0c91 0x6c40c548d98d4a 0x1e14139881091b7 0x82c2cf85e291bb)) (q (w 0x1cec0c5420b8b9e 0x1824181459f8fd6 0x120c24285888e77 0x1d84091889291bf) (w 0x5dc2d285d291c3 0x174e29f85708b4b 0x15cc242854311b5 0x147a46dc16f0ae2)))) (q (q (q (w 0x239623f88e3890a 0x239e157805d0559 0x23a63b481cf0e85 0x1cfa475c0830ec5) (w 0x7c2476c1230242 0x48400a48ef83a2 0xb743c248f18246 0x23d645d85e691e7)) (q (w 0x133a47bc53f0a3d 0x6840fb48f988de 0x23f6356861c91f7 0x1a9431e48ff8c92) (w 0x10b4480c62b0c7b 0x241629f856c9207 0x1f0a483c6610c5d 0x684250490989e6))) (q (q (w 0x24360d081f89217 0x243e15d82b90e41 0x244638182c30eed 0x244e17c82ff0945) (w 0x245639287610029 0x245e3e884fb0fd9 0x1cde3d887370029 0x30a48cc4671019)) (q (w 0x121428e491b847a 0x73c0fa491d88fe 0x6a60b781a8923f 0x15ba490c6510d69) (w 0x99a491c481090a 0x249e06b8925842e 0x1dc22d4c5a90cf9 0x10043ba467d89e2)))))) (q (q (q (q (q (w 0x10fc3fb49298eca 0x1342495c7131026 0x13ba496c1df03ce 0x199a497c4830702) (w 0x60414746678d5a 0x1a64343428f8522 0x14c02c80868523 0x24c635686828d0f)) (q (w 0x24ce0bf81850519 0xbb249ac4d70afd 0x179a459c57d1166 0xab249bc6850d4a) (w 0x22a4341493983f6 0x8e412082ae9153 0x24f60e181f49277 0x165249fc5fd05d9))) (q (q (w 0x42e589418d3a 0x14ac2b1494382ee 0x251635286848a57 0x19724a3c18d0929) (w 0x1254342c6850d4a 0xd3402049498a2e 0x165c2ca80009297 0x38406f80148b2b)) (q (w 0x253646c86788b2f 0x96a4a7c5290a29 0x159247ac29f11ea 0x24d243bc25910ee) (w 0xad417649518d42 0x9c413986fa92a7 0x255e139875a92ab 0x13024acc4d70af1)))) (q (q (q (w 0x16b42fb495b89ae 0x17de294857c8b5b 0x11ca4aec2730fc1 0x1a82239c17508fe) (w 0x204366495f8bde 0x16402d84d292c3 0x259604086c692c7 0x162a4b3c4a70ac9)) (q (w 0x1f324b4c527056a 0x149c2c5496b84e6 0x19aa4b7c43312db 0x9242c349718cfe) (w 0x77c0fa49738b1a 0x25de10182a092eb 0x1632334c6a50cd1 0x16b414f497989aa))) (q (q (w 0x169c2f4825492f7 0x17a61f2858c8b4f 0x158a313c69d0c4d 0x1a7430c497d8a4e) (w 0x25fe46586768c33 0xc5a4c0c6990cbd 0x218c30e498387be 0x26160fd826a90c7)) (q (w 0x14424c3c17f0525 0xc5a341c5af0d06 0x9142aa498987b2 0x18aa4c5c56d0ae6) (w 0x10242b1498d8d4a 0x15c40da84b6931f 0x74c0fc49918ada 0x26564b884c49327))))) (q (q (q (q (w 0x6a613381ad0351 0x1b7637386dd0029 0x16be2d786a10afd 0xc0c00089410c11) (w 0x7f410089428c13 0x1614124855683fb 0x5e60bc80148b0b 0x25062b684851315)) (q (w 0x9aa4cbc4650a3d 0x86415949998432 0x22fe45f81769337 0x1c3a4cec3e10b0d) (w 0x11c24cfc7e5021e 0xcfc196447188fe 0x1a0632886809343 0x15c24d1c3e50a39))) (q (q (w 0x1dda4d2c56d036a 0x82c0bb49a78b16 0x26a610c85248417 0x158a107c20f04cd) (w 0x14a4433c59310ce 0x26b6434845e9357 0x10ac4d7c63d0d5d 0x26ce21c89b18b26)) (q (w 0x26d61a9835b0c11 0x26de1a3833d0941 0x62a4dcc46f0a39 0x26942c3824103ce) (w 0xb0c17649bb8ae2 0x213e42782ec937b 0x145a4dfc8550b25 0x18ea4e0c4c7053a)))) (q (q (q (w 0x1e022d7c42b0b5e 0x11724e1c7830772 0x13c44ad49c591fe 0xfcc46b846292b7) (w 0xeec1d98608938f 0x19ac33f86409393 0xd64335c4c70856 0x540e2818a9397)) (q (w 0xab24e6c1a30332 0x15924e7c23f0492 0x2166253841310b2 0x117a4e8c439085d) (w 0x275621689d3916e 0x190c28886510d11 0x168c2fd861a93af 0x193a30dc00106be))) (q (q (w 0x17440bb46818d02 0x12a41d6850693b3 0xac42c184ee93b7 0x8fc0d3821f02fe) (w 0x277627185568b07 0x67412e818b0ae6 0x1474292823f0b06 0xc341a083c5093a)) (q (w 0x11bc267832d1342 0x277e2a084b88b07 0xf5c12e85710971 0xc5c4ef851d0a3e) (w 0x1d841e249e18362 0x8fc4ee818a93c7 0x12c44f1851d0a4a 0x6c40d389e1061a))))))) (q (q (q (q (q (q (w 0x1db4392849b0946 0x17c2c1846f0ec2 0x1c9426984cf06c2 0x2c23787610eda) (w 0x7542a4821e86c3 0x11bc1b0851d0a4a 0x62a2c1c00b0e4a 0x132c2a4806300ce)) (q (w 0x95a4eec5250a42 0x16f407949e1911a 0x53c31481510d5a 0x9d4067807907e6) (w 0x2c36f80e3007e 0xde3b280370eb6 0x1e401fc15f029d 0x118c47f839693c7))) (q (q (w 0x95c2d5863093cb 0x255c0fd83f310aa 0xec4f189dd018a 0x1d6c3b6872500f2) (w 0xc8401b86bf0eca 0x1dbc3b487651252 0xde2ac87630b06 0x1ab42d5c69312cd)) (q (w 0x27761f989678c52 0x1d941908409019e 0x160c3b786df04ea 0x129c24749e78eb6) (w 0x11944f5c66313d3 0x14c31884d30ca2 0x1e4062808707e6 0xc8427d815f13c6)))) (q (q (q (w 0x24a401b86bf0ec6 0x15644f387650ed2 0xde2c187630ede 0x15bc13682dd04ad) (w 0x17ac331848f094a 0x1d6c1f986310ca2 0x33c36f49e783f6 0x1d9419089e70832)) (q (w 0x1484232899107ee 0x1d6c3b685410a3a 0x117a4f3c76f09f6 0x1dd242bc62d10ae) (w 0x160c3b189e7006e 0x6dc0d9856e806f 0xea428349ed8086 0x15bc470889c93df))) (q (q (w 0x1944331848f094a 0x1b7c06783f30c62 0x14844c883f70832 0x1dbc3b687250a82) (w 0x10ec4d648e18eb6 0x1d9c3ae870305be 0x1d8439288f10232 0x27ce0ab870293e3)) (q (w 0x46438149f58232 0x27d44f849f782aa 0xc8447087691252 0x11943ad800b0eca) (w 0x13ec01b805d09a6 0xde2c1876f0ec6 0x13ba2c1c1d51335 0xd8428e81cd0a8a))))) (q (q (q (q (w 0x736188876d08de 0x118a470c3a508c5 0x27e632489f18752 0x27ee2c986ab0d5a) (w 0x21a4fec4fb1122 0x1c0c03c89ff80ca 0x27f40a881550d7e 0x10643b486df13da)) (q (w 0x1db42a0899107ee 0x7343b185830ede 0x27f43b149ed806e 0x280e3b489291403) (w 0x53c502c0790d7d 0x1a6431683f3018a 0x22442c94a078d62 0x1d8c19084fb140e))) (q (q (w 0x281e0a8876f0eca 0x11b42474a099252 0x28243b44a0b8cae 0x1dbc2c189ed1406) (w 0x27f24f6c037039a 0x10643b486df13ee 0x14844c8821907ee 0x7343b7876d0a82)) (q (w 0x7c25589b493ef 0x125424783f3085e 0x1ab433186290c76 0x193c32483bb0ca2) (w 0x1c0c21d845f13aa 0x1d7c49481190ece 0x13ec084876b0e46 0x1dd43b287630642)))) (q (q (q (w 0x168432385d89407 0x176624a80010322 0x11941e38a030ed1 0x7343b7805d09a6) (w 0x7344fa8768839b 0xdc4f6876313ee 0x158c12983f2806f 0x1d943b483211252)) (q (w 0x1a54357862b0b26 0xad42bd86a30d4a 0x1c943ad821f0562 0x28020e6c77509f6) (w 0x1da43b78929140e 0x15143bb81cd0b06 0x1dbc29385490a82 0x1d8c1b0851d0a4a))) (q (q (w 0xdc030805f0992 0x18c201bc4d50016 0xfcc0e6c5931242 0x1d8c129c32109f6) (w 0x106416f86df019e 0x26443b7875d07ee 0x14843b2846f1126 0xdc3b685410a3a)) (q (w 0x132c15943618ec2 0x26d2264c8930a4a 0x1d41cd839d074a 0xfcc06280d3029e) (w 0x1a6433f862d0c46 0xb7c2c986b10d66 0x24a44fd81510ece 0xf1c3b587230ebe)))))) (q (q (q (q (q (w 0x1da43b182df0eca 0x1d743b1832109f6 0x1d8400a80930992 0x13263b2876f0e4a) (w 0xb7c2c1c6af0b25 0x23c4351875d0d4a 0x1d8439284390af2 0x1d8c27d87690ece)) (q (w 0x148429385450eee 0x13543b784c9015a 0x1c943b08037002a 0x78c0eb436186c2) (w 0x132629284d31126 0x1a8c352869510b9 0x1d9c3b784390af2 0x1ddc3b487751252))) (q (q (w 0x148429385410a8a 0x11bc1b0875b0436 0xdc00a84d50992 0xd921b0c7250ec2) (w 0xc441b084c98ec2 0xb3c3814037806e 0xd8621c843b0eee 0x1da2478c439134e)) (q (w 0x8640ac876313fa 0x1d8c4f387690a42 0x26441fb84190dbe 0x24863b7876d0a82) (w 0x23c24d3c4391359 0x22c35f48f18866 0x279e27d89fa8117 0x164c35186a50d5d)))) (q (q (q (w 0x10e44fac57913db 0x27de29385450eee 0x62a4fec3a908c1 0x66c1568549125a) (w 0x8644cc84cb0a42 0x184c1814a019352 0xe5c2fd83a10c27 0x12ac0c889b50bb6)) (q (w 0xfbc24784950776 0x19fc316865f0c46 0x1ac435984650d32 0x1d7c4fb85930a3a) (w 0x13ec1e3876b0e46 0x40436f43c78642 0xfcc13680e902a2 0x192c315856308be))) (q (q (w 0x15e435186a50d2a 0x15141f387770872 0xf1a074c52707c2 0x1d9c2cb8a011122) (w 0x13543b0876d0e4a 0x1d8c3b280170006 0x26341f943c78eb6 0x3a42bc80c50d46)) (q (w 0x149c2a287770872 0x193c1d4845c81d3 0xc8427d89eb0ca2 0x135419080e911e2) (w 0x1b7c01c80fc8957 0xfcc0ac80c50d7e 0x27ac0a886510c62 0x227416f823d13ce))))) (q (q (q (q (w 0x1194255875d043e 0x1d9c074851d0a42 0x13ec00284d50e4a 0x93c3b187650642) (w 0x1da43ba8929078e 0x3a63b780371242 0xc07483110991 0xcc24e40e9806e)) (q (w 0x5fc4ef849b05bf 0x11bc28e854509de 0x1db401b80e90622 0x123c4368564806f) (w 0x3a63b78845094e 0x15e21e3c87f091d 0x5644e344ab9146 0x219422e4597819e))) (q (q (w 0xea41e346958d56 0x18c2432c4fb094e 0x75444946318ca2 0x87c00581d690ff) (w 0xa942d686b691e3 0x19ec28349218b26 0x1dbc42284a710ba 0x17b630385ec8cf7)) (q (w 0x15fa4c6c1591359 0x117c32786510d52 0x279e15e82a093bf 0x117233dc3a90cf5) (w 0x164a4f5c5070d02 0x17b412d49f78d66 0x12941fb85729403 0x1d8c1d4850708ba)))) (q (q (q (w 0x54404686be9407 0x1abc4df4a0780ea 0x149c2bc86a30d4a 0x26fa504c7770a3a) (w 0x117432786510d6a 0x21143b6899107ee 0x129c49489ea8d6b 0xea435a8a0d8eea)) (q (w 0x1dbc50485190ec6 0x1ad63bb8439108a 0x1a9432586791405 0x155c2bc82830d46) (w 0x62c3bb851d0a4e 0x27aa501c76d0e4a 0xa0c2b783f7094a 0x1d8c1d48a0d1322))) (q (q (w 0x8440c58a030a32 0x139426a87250d6a 0x1ddc21c88450ede 0x1d8401b831709c2) (w 0x24435f46b58eda 0x15cc0c581b30123 0x129425387750a86 0x1174283815107ee)) (q (w 0x19e43b183a908c2 0x15e435186a50c96 0x10e435a85210a4e 0x13941c084d50e4a) (w 0x1ddc422876f0712 0x1d8401b831709c2 0xf1a33cc7690eda 0x19e43b343c7894a)))))))) (q (q (q (q (q (q (q (w 0x67443f88f08cf3 0x12cc24d849d0066 0x134c11f818b0aae 0x19e4237851d0a4a) (w 0xc5c1bd84e109ca 0x1d843b68725006e 0x19e645b8460806f 0xc84283897f07dd)) (q (w 0x86444846b58752 0x118c503839a90ff 0x1ab434c86490c42 0xea41f786290c5a) (w 0x15cc23683c691e3 0x62c32382890cae 0x1b7c18185430c22 0xffc20183f91322))) (q (q (w 0xc8447883f71252 0x13941c487630752 0x1c8c3af83670702 0x14243b6876b0e4a) (w 0xdc1d884d50976 0xf1e3b288450ede 0x24a425386b50ec5 0xf5c1ed89910eea)) (q (w 0x1db43b283c7062e 0xdc1d884d50ec2 0xf1e3b488450ede 0x1ad632688c907e1) (w 0x15ca478c0ab04cd 0x12cc24e897f835a 0xc5c272818a9407 0x15c4503c3db0a86)))) (q (q (q (w 0x1272504c46f1406 0x147a506c4b3033a 0x162a507c5430422 0xc5c1eb83d91376) (w 0x2424ddc4e10a7e 0x1a94325845f02a2 0x24621c85790d46 0x1d8a306c60d0605)) (q (w 0x1abc4df8a1189ea 0x15e450686a30d4a 0x11bc26a8527140e 0x26ec3bb8439078e) (w 0x1c943b68761006e 0x12740d780908d47 0xc5c25983810712 0x135429383db140e))) (q (q (w 0x26ec3bb83c708de 0x1c943b68761006e 0x11741d487628123 0x10ac31d86ad0c92) (w 0x13bc0f184d306a2 0x147c05883c50622 0xf1c23783b10122 0xdc4dd87770872)) (q (w 0x246392876d0ec2 0x2274158811b1221 0x1d9420186df050a 0x79c26983510b5e) (w 0x8e4058818b03c6 0x1a8c5018a090a3e 0x135421c809107ee 0x1ddc1e3846f0762))))) (q (q (q (q (w 0x1db43b080371376 0x2463b387690e4a 0x1a8e283894d0af1 0x126c24e80330659) (w 0x126c43e84a28d5f 0xea4252850690fb 0x19dc3b186af09ea 0x24a41f786290d5a)) (q (w 0xec426a87610eca 0x24443e8319006e 0xde3b683c708de 0x2462f886a50b05) (w 0xdc3b443c78546 0x17c629f8586806f 0x27244da80d107e9 0x195c2368495031e))) (q (q (w 0xd6c18186110c8e 0x117441e83ff07f2 0x1924316865f0c46 0x1acc35686990cfe) (w 0xea419086ab0d62 0x191c5054623937e 0x44e485a10952 0xfcc1ad83bb0032)) (q (w 0x18a441e839b07de 0x194435686630c3a 0xc8422e864f0c92 0x6c425b461d8752) (w 0x18b6293857c8c53 0x19fe2a182110a41 0x1c8c3af86230eb5 0x18a413446238ed6)))) (q (q (q (w 0x188c14280db0ae6 0x18741fb84030dbe 0x1c8c3af87690872 0x21143b7876d0ed6) (w 0x1424311c7630eca 0x1d8418b83670976 0x1d8a352c7670eda 0xfdc3b387690c3a)) (q (w 0x14fc2f889910866 0x1d7c3b286a50eee 0x12ec284876b0e46 0xc5c1b3876f006e) (w 0x1876422876d0ec2 0xc74308c6110605 0x11942e8848f0c8e 0x14cc29a851d02ee))) (q (q (w 0x1a6c331885d0a4e 0x129c22e864f0ca2 0x119428e431d8752 0x197c42e848f0a4e) (w 0x1ac435686990d26 0x155a299c4a70d56 0x14d628e8525047e 0x1a7433d866f09bd)) (q (w 0x11b428e86550a4e 0x1dac391875f08ca 0x118a26fc4bb0a12 0x1ab42c9864905c2) (w 0x14cc24780e90cb6 0xea43b784a7108a 0x1d8c19084df01d3 0x10e418e876285c3)))))) (q (q (q (q (q (w 0x1dbc3b587230ebe 0x24a4170877506ce 0x1dd442283670ede 0xc5c30e87690eca) (w 0xb863b3876d0ec2 0x190a26fc6950b25 0x21fc42a45338ca2 0xd4c4e2883c8ba3)) (q (w 0x1d8c31183210752 0x14243b6899107ee 0x10e43b285410ede 0x18763b482e10976) (w 0x10bc176884b0c75 0xd44087889102ae 0x9b4166892d0eba 0x26942b887030316))) (q (q (w 0x113415a823b0ed2 0x17c42c4843307be 0x1db4392861d0eee 0xb842a08521006e) (w 0x2114444461d8ece 0x218c42e46238ede 0x13744f5463b907a 0x133403083648c87)) (q (w 0x244150464f899e 0xc741d486428123 0x15dc437431d894e 0xc76190831d10ca) (w 0xc8428e846501d1 0x161c3bb40e98ede 0x196e21984390c87 0x1d8c3b4892901d1)))) (q (q (q (w 0x3a630e87650eea 0x18ec23283510999 0x1d8c19084fb063a 0x1dbc3b587230ebe) (w 0x15143bb87691252 0x1dd43b280e90a4e 0x3a630e803705c2 0xb862c989af0859)) (q (w 0x20f218ec321072d 0x77c0eb461d8642 0x12942af463b854e 0x1dd43b086af1252) (w 0xc4403084c88cbf 0xdc23784cd11f2 0x257c2be44c981d2 0x1d7415d85d1053e))) (q (q (w 0x1c94259818b0396 0x7ec29381bb0eda 0x14d421c86af047e 0x18ec28e858d0eee) (w 0x1c9447c852500c2 0xc5c3b383790ed2 0x13343b687610992 0x3a6074803708de)) (q (w 0x1326133802f04c9 0x2262239c2ff08e5 0x28c48d463b835e 0x11c60ba84708cdf) (w 0x69a112c1730449 0xbf41e241a782de 0x154e2428552878b 0x11d22aac4850aa9))))) (q (q (q (q (w 0xbe4195447582ea 0xcb617c832c8657 0x75a111c1730445 0x5c40ed41d782e2) (w 0x7660b881d883b7 0xf0a1b2c2fb06c9 0x5bc0d543c385fa 0x89e0b982268357)) (q (w 0x8822a8c4850aa1 0x5cc10f422182e6 0x19ee2428896843f 0x7722abc4850aad) (w 0x120c27641dd82e2 0xd8e17d836289db 0x12e225bc481096d 0x120c27744b98902))) (q (q (w 0x13a624184e889df 0x2272275c48309d5 0xbe44d0469582e6 0x16161f285848d33) (w 0x14ea0e0c1690381 0xbc4194453b88fa 0xd7e179835e8653 0x14f2257c479095d)) (q (w 0x11f429c453d88fa 0x14de23e85368a73 0x642104c16b0411 0xbd41e0419182ce) (w 0x6fe0b481be8783 0xc9a0c9c1670325 0x5b4235432785e2 0x11a60b6846888d7)))) (q (q (q (w 0x264a236c16d08d9 0xb7444a469b8106 0x1aae0b889cc8d4b 0x26d230dc2f30c35) (w 0xbd44e446ad85e6 0x165e20185968d63 0x22d0c5a10001 0x166400045a38b46)) (q (w 0x166e2cd80008b33 0x5da000c59d0001 0x17340bb459d8b96 0x5de2e781768b97) (w 0xc0a2e6c60b0605 0x1adc2c943038c1e 0x171e32885c68b27 0x17222dfc6070b7d))) (q (q (w 0x1a7432a45c98c0e 0x16c634e85b08b9f 0x17722eac69d0ba9 0x1a7c2cc45dd8d3a) (w 0x172e34f85ca8b33 0x166a2e6c69f0b99 0x1a44306459b8d22 0x633a80008c0f)) (q (w 0xc0a0bbc67502ed 0x191c2dd43038cea 0x182e32386388b77 0x18422d0c6470b41) (w 0x17ec2da460d8c8e 0x170e2fd85c28b6b 0x168a2edc5fb0bb5 0x5bc00a45a38bf6))))))) (q (q (q (q (q (q (w 0x5f60be801482df 0x520bac1750029 0x5c400a416582ca 0x5ce0b9801482e3) (w 0x520bdc17b0029 0x1d1400a45fb8e62 0x18463a480148c1f 0x5231cc7510029)) (q (w 0x1d5400a46478e02 0x19563a680148ca3 0x62a00ac6bd0029 0x340c54007800e) (w 0x46008818a801b 0x11aa0c5c7330315 0xbdc234446b85ee 0x11b617b846c88d3))) (q (q (w 0x11a2235c47708d5 0x11dc236446988ee 0x19d617f847088db 0x161223ac47f08e9) (w 0xbfc0ba4585890a 0x596397816482eb 0x183a2fdc2ef0bf5 0x1f040c5460f8f7e)) (q (w 0x18463e186108317 0x191a31cc7c90c71 0x1f3432846478e16 0x19563e286548ca3) (w 0x183200ac6c50029 0xc72348c40507f6 0x187a18ec4f706b2 0x43c4f3461f8c7a)))) (q (q (q (w 0x3400381728d3b 0x16ae42f85aa8d3f 0x147a359c2b905d9 0x22fa35bc3c50162) (w 0x77c16c46bd866a 0xabc0ef81d88e03 0x217c2fe47258566 0x1cc613389568e5f)) (q (w 0x268a399c8cd0739 0xf6c292474587b2 0x240421843db8a3e 0x27dc4b8895a8e93) (w 0x1d4608881be8e9b 0x162c3aac1e709d9 0x1dc433e874c8f7f 0x17843a885948e9b))) (q (q (w 0xc6c1ba860d0e76 0x10ac218804b0646 0xe641cb84c1098e 0x222c45789710a66) (w 0x1c8c3af876b13ee 0xaba3a8c35909f2 0x37c0ba47c18236 0x1194260484581c2)) (q (w 0x19662d186589097 0x3400880071229 0x21961d8852090c7 0x99a437c1fb132d) (w 0x99243fc21b01be 0x10aa444c56f092e 0x1a842be461f8c3e 0x135c1ac85ae912b))))) (q (q (q (q (w 0x10ac29986628b5f 0x13dc1ac8321091e 0x1a74286842c912f 0x37c48a450d8afa) (w 0xb3c2c5489981c2 0x246e06783f0913b 0x10c24a6c02b02dd 0x1ab24abc3990092)) (q (w 0x149c288495f8636 0x265e30686649327 0x18ba32cc65908d1 0x119c1f784c112e2) (w 0x26861dc83590642 0x141a4d1c4dd117d 0x1efc2c349af89ae 0x149c2b847bf8a96))) (q (q (w 0x10fc087850c936b 0x149c29486428a1b 0x26ee4eb842a8c87 0x196c2c580370ea9) (w 0x1db418b85450866 0x13d43b984df0ec2 0x12c35847558752 0x131c41e83990646)) (q (w 0x1c8c3b583590ea2 0x18942c186690752 0x197a3a8c4f51116 0x11ac3a8877108de) (w 0x12b421a860d0cae 0x2134455855f08ba 0x1dac3b288c11116 0x13d43b987750ebe)))) (q (q (q (w 0x188c24387630752 0x1d9c3aa83670eea 0x1d41cc46238ec6 0x1dc435f8359011a) (w 0x196c1c484e10702 0x222c31288ab08ba 0x149c32fc3a909ea 0x1d9c3b187550c46)) (q (w 0x1d5626a884a8c47 0x1dda425c76d10c5 0xd842c646238c46 0x7ec39848638866) (w 0x190c433851504da 0x23241f880c50522 0x1d943b184f51182 0x1cc604b85a28c87))) (q (q (w 0xd642628431009e 0x1ab44ab85a2937f 0x26fc23485170132 0x184c32b864309aa) (w 0x10cc21b84350c1a 0x1174190831b0646 0x189445583ef07e2 0x2324148863d0cd2)) (q (w 0xea446085831116 0x1c8c3af876b09ea 0x190e3b283b90ec6 0x255e27c83591361) (w 0xfbc215838b08b9 0x222c464863d1156 0x11724d8c8c10b06 0x192c1f783918722)))))) (q (q (q (q (q (w 0x26fe31f863d1192 0xe4c22e88d707dd 0x26c44df842b071a 0x1dd432187689363) (w 0xca600e83288c87 0xea427a8399107a 0x271629689d8937f 0x272627a83a909bd)) (q (w 0x188a4e6c3b91361 0x188e3b387690c86 0x12400e85a30c2d 0x20f41cc89bf077e) (w 0x190e1d4842b085e 0x275e226844f062d 0x13344f3c3510855 0x27ae074846f0762))) (q (q (w 0x188e3b489290c45 0x1da4503c3f71391 0x282e1ac89e49413 0x267220ec3110839) (w 0x2704218499d87be 0xe5c30a83289383 0x103c22a85cd0732 0x284e0ac86de8653)) (q (w 0x11a250ac15905d9 0x8bc2898561094e 0x183432b89d90456 0x102c2bc857d09ba) (w 0xa4442688d9081e 0x14a446085831392 0x10e4294895909ea 0x285e27a858311b2)))) (q (q (q (w 0x219c1dc84250651 0x11a429682790a22 0x12b4306865713b2 0x18941d48507094e) (w 0x16a446082911116 0x10d421b84f513ee 0x1dd450b8622895b 0x14b63b5875f0e46)) (q (w 0x1c0c36f81610d7d 0x1184231843b0826 0x1dac338462382a2 0x272250cc32f0ebe) (w 0x28642564a1b9252 0x1dac3af8723142e 0x222c45586230a5a 0x10dc3ba84f50752))) (q (q (w 0x2702256ca1b086a 0x12c0df85a3077e 0xca41928467098e 0x12b41ac883d0732) (w 0x14cc31287230802 0x160c33488c10522 0x10dc30385df0c26 0x14b4197875f0ed6)) (q (w 0xea444588ab0c46 0x286c21a877509ea 0x26fc4e2885c864b 0xca627a88c1109a) (w 0xfc421880490e61 0xe6400e83290772 0xc942568359107a 0x173430686130c2a))))) (q (q (q (q (w 0xcbc50d8437086a 0x14cc45586230a5a 0xea444586250c62 0x1c8c3af876b09ea) (w 0x57c35f43258eea 0x27ac185864e8653 0x14d21dfc76108de 0x1241ce44ad88de)) (q (w 0x7c3568595085e 0x195c23683f3092a 0x11741d0860d0e76 0x260431e86251156) (w 0x23042c1888b1192 0xc844d883b30776 0xe72296c76f09f6 0x177e19183f30032))) (q (q (w 0x1332303c8510ee1 0x8cc29d461588de 0x20f2311c55f0aca 0x181a398c3ef084a) (w 0x1dcc3b7846b0ea2 0x1d7c3b5860d0cae 0x1a2c31184a50642 0x1cc418c831b0606)) (q (w 0x222c464884d0c4a 0x1d7c3b584f51182 0x1d9421a8439086e 0x24a41928a1b0eea) (w 0x181e0ce8268864b 0xdae1b7836b072d 0xe5c02680190b45 0x26c1e0436f8736)))) (q (q (q (w 0x212a04dc3ef07e6 0xdd433843c185a2 0x19c625383758a0e 0x117a192c3250ecd) (w 0x22b422f47519146 0xd0424e485d85da 0x1ad422f48ad8946 0x26fe1d489e48d6b)) (q (w 0x11bc30a83790c9d 0xac411d82228c2b 0x85428f464f8566 0x47c15849c18a8e) (w 0x27ae19083ee938b 0x15f250bc3b107dd 0x72c2774a198aba 0x287603e89149437))) (q (q (w 0x286e2698a1b0999 0x1ab250fc1cb0561 0x8641324a218646 0x41c04f80c29447) (w 0xb344254a25820a 0x219c4b482ec944f 0xc96192876892d3 0x14ec514c5a50d1d)) (q (w 0x28b625785069457 0xea4434c86908c1 0x12ba518c4f5145f 0x8e411244af932e) (w 0x6944cbc26b04d2 0xfdc2b84a3381c2 0xfe422e4a3584da 0xcfc3574a378882))))))))) (q (q (q (q (q (q (q (q (w 0x106418b4a398936 0xdfc4214a3b8836 0x904425484387be 0x138c496858c947b) (w 0x1534144884a947f 0xdd4252856d0ae6 0xf3c20183ff0dbe 0x1d7c3b5846108c6)) (q (w 0xaec1764a418aea 0x153413f856e9487 0xf2e1e58612948b 0x291e27182cd0b19) (w 0x1534524c2c90b15 0xac405682229497 0xa442884a4d855a 0x129424d4a4f9182))) (q (q (w 0x294e10b826a94a3 0xc8c1d4836f07e9 0x11a428b809d0d5a 0x184c1dc8723090e) (w 0x1dac1a9860d0cae 0x12942494a558ebe 0x1ab4293801f0ada 0xfd426a80970af2)) (q (w 0x1dbc2398321099a 0xa441a8842d14aa 0x189431885331302 0x222c46089b30d42) (w 0xffc1fc84f510be 0x1c8c3b583b9139a 0x10e425d8773064a 0x295e3b487670eee)))) (q (q (q (w 0xaba52cc27f0ae1 0x1d9252dc2c7041a 0xb4c2c64a5794ae 0x11a44c94a5d89c6) (w 0x183425286570ada 0x115c398831b06ea 0x10ec3818a5d1482 0x1dac2198437086a)) (q (w 0x121c2ba84bb0ebe 0xdd61d484f50772 0x10ac1ff83f914a9 0xa441ba89cd085a) (w 0x19dc31286310a66 0x217c44588c10c92 0x1d9c19283b909ea 0x295c3b484bb0ee6))) (q (q (w 0x162c4d283c086eb 0xdd61ba87648783 0x12cc4c9c2830ae5 0x145429383c09483) (w 0xffc309836f0132 0xc841f783f508aa 0x1c8c3af876b0772 0x10d421b843309f6)) (q (w 0x29743b2843b0e06 0x1da4219843b0e06 0x18c43128a57064a 0x1d9c46082911116) (w 0xdd43b784fb0ee6 0x184c1d4836e8783 0xffc1fc809706a6 0x2734216842b07ea))))) (q (q (q (q (w 0x1d7c3b583b90642 0x14cc31886250e46 0x13ec3b987671116 0xdd43b783c10eca) (w 0x6042aa43758ed2 0x5444a943c1896e 0x135c28586a292a7 0xd6427c874d0752)) (q (w 0x1dcc3b3843912ae 0x2562285c4a50ee2 0x217c350856d0a4e 0x10e43b884f9064a) (w 0x1da43bb850b0ece 0xb4c425450b86ea 0x1c0c2c686a385a2 0x190a3a6c4330876))) (q (q (w 0x255c4e483b90662 0x20f428384d50e9a 0x1d7c24384b30752 0x1da41ac83250e46) (w 0x217c33b84a50a16 0x13e444585330c4a 0x1dcc3b383750ee2 0x123c19087648c87)) (q (w 0x2604321876f08ce 0x1dc427c87731182 0x12ba321c4a506ea 0xea441e85070666) (w 0x15643af876b09aa 0x6b424f4333890e 0xccc41e83190e9a 0xcce21a84370ae6)))) (q (q (q (w 0x1d6c1428a150dbd 0x9b428982970406 0x1d742b685730a4e 0x130426384d510c6) (w 0x19a4199876f08ce 0x17f433b86250522 0x217c44588c10b06 0x13e43b084750ee6)) (q (w 0x1d9c1ba877106b2 0x190c192850b0ed2 0x127e273858c8667 0x1dcc4ab83b90ec9) (w 0xccc3b383750ee2 0x1d9c21c8a070667 0x12be10b891486eb 0x10ec38186a30b15))) (q (q (w 0x2974381450b8866 0x10ba321c4330876 0x163a3a6c45f116e 0x10ec26a87030d46) (w 0xea44e485070866 0x13d4259885f0cee 0xfdc3b384a50ace 0xc941ba87770666)) (q (w 0x281e018869892b3 0xa0c0ce84a104d2 0x1d944e686431096 0xccc1fb87730ece) (w 0xdd43bb8959148a 0x11d451c4375864a 0x2564199876106ea 0x314084814e86eb)))))) (q (q (q (q (q (w 0x10c40a880750c87 0x14cc231839907e2 0x222c32486250c62 0x344356495990be) (w 0xfc4191831b14ab 0x256431286310e62 0x273421a84f51116 0x1dac1d487650772)) (q (w 0xfdc3b987670e46 0x1da41ba875b0666 0x256621c89c886eb 0x1d944e6c3b913d5) (w 0x1dbc27d888b0c62 0x1dcc3b383f706ea 0x7344e643338666 0x11bc51c437589f6))) (q (q (w 0x150c52c4a578ec2 0x8640e582ac94b3 0xdc30a85f094bf 0x162a30ac7610962) (w 0x13542c44a6183ce 0x1a8e35189f294c7 0x15c24f9c8ab0cd9 0x8641574a65850a)) (q (w 0xfdc4ac876894cf 0x295c197852c92b3 0x1d7c3b584bb01d2 0xec419985090e46) (w 0xcbe1fb87691362 0x1472296c3a9135d 0x1dbc2388321142e 0x25664ac8766935f)))) (q (q (q (w 0x26c62a182150a41 0x123a4acc9590eed 0x147c31784650cc2 0xf1419080b107de) (w 0x3a43b783b107ae 0xfdc252834b0c2a 0x1cc230ac7650a7e 0x222c19786250c62)) (q (w 0x1dbc19083f70ed2 0xc944ac861514ae 0x13d43b387650666 0x12cc28589c8865f) (w 0xc9429f83f70ed2 0x197a30ac33312b2 0x2824219858b12a6 0x1da430a856f04da))) (q (q (w 0x2564192853f07ee 0x13e442f85fd0666 0x13b230ac32f0ee2 0x282432d850b02fe) (w 0xc9429f87690c2a 0x26bc197833312b2 0x1d8444586310eca 0x2564192853f07ee)) (q (w 0xcbc3b884f90666 0x13541df432f8ece 0xea429685070ee2 0x217c44586770a66) (w 0x10e419984a509ea 0xba423043bf8ed2 0x142e293857d0752 0xffc1fc83530c19))))) (q (q (q (q (w 0x195c1d883ef0856 0x142425d846d0a3a 0x6c304461588ca 0xeec1d283a10092) (w 0xc744e8839d0766 0x189421c835912ae 0x6e190888b0a66 0x6c3b8850b0c29)) (q (w 0x2604190848f0926 0x192435086310a66 0x217c44588c10ede 0x1dac25284f5077e) (w 0x10e419987230ebe 0x15b4192401b8ed2 0xb044d143bf865e 0xea44e48a3707fe))) (q (q (w 0x1924391875f0ed6 0xefc29385790afa 0x10e442f86a10036 0x7ec12a401b8ed2) (w 0x1d9427a801a877f 0x169200dc7670eee 0x1b4043450b8582 0x141c3518a628c2b)) (q (w 0x217c324867708c2 0x12944d287690752 0xcbc29f856d09ea 0x196e192801b0666) (w 0x28f232fc241144d 0x10cc2f8858b03ce 0x14fc4d285710cb6 0xc94199832f0036)))) (q (q (q (w 0xc9635b851c8037 0x1da2197c2bd0a19 0xc0419343339426 0x25c2d1861b0c2e) (w 0x10ac216802100a2 0x75a180c3f107de 0x63c4a141d783c6 0xc342a58990864f)) (q (w 0x145c116853c8a1b 0x100c48d46178a22 0x196e3df83168c37 0xc02351c0a9055d) (w 0x119434143018772 0x13fe27f85648d07 0x114a34bc69708bd 0x14142b246b7861a))) (q (q (w 0x183434685388a0b 0x1dae1bc89828e63 0x1efe1d583ad117d 0x1cc229cca290a71) (w 0xeac398c23707a2 0x15e248dc57f0af2 0x1652398c57f0e62 0xc2c20e4943813a)) (q (w 0x254e11d821e883b 0x26224acc21d0565 0x21842b2498386f2 0x232c45a830090c3) (w 0x822180c45f0c92 0x183434642098bc6 0x141c34084628bc7 0x250e02489428d03))))))) (q (q (q (q (q (q (w 0x1a224c4c1bd098d 0xa242b949a38c62 0xc4427649af8966 0x213428284629413) (w 0x141644588c11156 0xfba509c3b907e1 0x14a44274a178772 0x289e44982ae909f)) (q (w 0x28a6215890107e9 0x15c200dc01b0ec5 0x15342c54a378a9a 0xd6430f831c947b) (w 0x298e2a3858894af 0x277a534c6250cd9 0xf842aa49df8892 0x29b60dd84c294d7))) (q (q (w 0x1d92537c10f0859 0x11bc43e4a718806 0xbc055816e94e7 0x7dc0d1847094eb) (w 0xb3c3824a7783a2 0x29e621c843b0f26 0xac253dc4f50efd 0x2542dc4a7d839e)) (q (w 0x10b407783d30462 0x172445a82ed0252 0xae432986490c0a 0x16e608b872881df) (w 0x1b0253fc5210f1d 0x9ec3c84a818102 0x2a160e882b29507 0x16e2543c1bb03e9)))) (q (q (q (w 0x75415945b98232 0x104c13d885c9513 0xadc13b82ec90bb 0xac411d82b29517) (w 0x440068728951b 0x13c43c64a8f8f12 0x2a4e21d89d49523 0x2942547c007151d)) (q (w 0xf5c28e4a5188ca 0x1fc0fb4a9587c2 0x2a6621c8782952f 0x2a5254dc1d10561) (w 0x132c0fa4a9d88de 0x2a861eb83c4953f 0x1172551c23b0b15 0xee44814aa58872))) (q (q (w 0xbc0fb4903942e 0x10aa554c0e3154f 0x273245bc45f116e 0x2732399c3210e66) (w 0x1ca23a4c3b90e92 0xd92555c1230242 0x2ab626984cf06f6 0x1086210830d0845)) (q (w 0x2a3a211c5e30c45 0x87415745e38f12 0x159443684928c47 0x13cc13d886d894e) (w 0x2abe0d881aa951f 0x2ac610a85430a3d 0xab2559c19903e1 0x1c255ac2b1015a))))) (q (q (q (q (w 0x2ade09a813703ca 0x264255cc18d03e5 0x14421e0c98b0782 0x88a342c4950d0a) (w 0x63443b498b847e 0x21de24d84a3094a 0x7da55dc23b05b1 0x98c1594abd831a)) (q (w 0x2b060548172957f 0x149428e823f043d 0x2b164b081f69587 0x193a563c19f03dd) (w 0x73c0f74ac9839e 0x2b360e981f49597 0x9a2567c19f03ed 0x5bc0fc4ad18342))) (q (q (w 0x6c40d34ad382e2 0x1bb256ac49b0946 0x75c2664ad782b2 0xd2c25041d789a6) (w 0x2b6e25b856e95b3 0x162c2c4838508a5 0x2b7e101851495bb 0x2b861a884d509a1)) (q (w 0x1452571c3f70ad9 0x80c12a4ae5928a 0x131c334865c95cf 0xb42514ae9892a) (w 0x37c4524aeb8056 0x2c0714aed81c2 0x3845604aef8006 0x203a578c26904ca)))) (q (q (q (w 0x36439f4af38a42 0x6344c24af581aa 0x2bde29f8324930b 0xb342c44af9952a) (w 0x8e4240869f09c6 0x15c44d2856d0d2a 0x147417e80b115f2 0x134a57cc53f0a3e)) (q (w 0x1b1a1bdc4cf06f6 0x215400d4afb8752 0x1a061d4868095fb 0xc9257fc2c30e25) (w 0x13d43404b01952a 0x2c0e0d181f68d03 0x7d401b4b0595d6 0xac402f817315d6))) (q (q (w 0x264426781e709a6 0x269411c869f0396 0x147c05885710d2a 0x2c042b6848105fa) (w 0xc3419240378a3a 0xea41cc4037806e 0xaec4bd859280bf 0x10ec33c842e92f7)) (q (w 0x6fc2d085e08cf3 0x340038638837f 0x1c39645e1903e 0x7c24c8c7a3001a) (w 0x34003817102de 0x10044ea4b018316 0x7c402b894c960f 0x444c8405783ea)))))) (q (q (q (q (q (w 0x2c2609182b0929b 0x2c02585cab500ad 0x2c2c1584b018022 0x9aa587c1c3161b) (w 0x19ea588c19f01ba 0x3fa33dc51f07b6 0x2140be4b1387ee 0xee43424b158106)) (q (w 0x158a342c5910642 0x77c15746978d2e 0x22b41964b178566 0x2c6e23784a29633) (w 0x148258ec2410559 0x6b40f84b1f815e 0x2c8e18c84a29643 0x2c1a592c84d12f9))) (q (q (w 0x21c43204b078772 0x2ca61668a4c964f 0x154a595c3d90789 0xe1427645e98bd2) (w 0x13b2596c58b0b12 0x29842c34b2f83c6 0x2cc60af86c294c3 0x7dc599c0810d85)) (q (w 0xb6c10b8891166b 0x2c5c4254b3784d6 0x974140827d1122 0x114c2c34b39966e) (w 0xc4c18a848305b2 0x53c008815b090a 0xacc15781ed0386 0x2cf627184ce9677)))) (q (q (q (w 0x2cc40a74b3f838e 0x2ce459d8b3305b6 0x9f416d8b3704ba 0x278c3614b378502) (w 0x2cee04281f69673 0x2d0e3968b41833e 0x25d41584b399672 0x9740fc4b458386)) (q (w 0x12741954b478566 0xd423f830f0902 0x73c569819f000e 0x3ec5a2818b168e) (w 0x3ee140827d029e 0x21404180810029 0xb6c59c80fb168f 0x278c50e40fb966e))) (q (q (w 0x287607d8b370d7e 0x3ec50e8329029d 0x6b454081f681f7 0x2d1250ec2dd10aa) (w 0x215450e85e31502 0xb6c16e87791276 0x247c39440fb81f6 0x21543bc88a7166f)) (q (w 0x3ec06d80d901aa 0x2c7207dc2dd05b6 0x15c42a4b1d8472 0xb6c3bc81210efa) (w 0x274a59cc2dd01f6 0xd64143842f11aa 0x7440e1878d0bc6 0x10ec0ab8a1d1672))))) (q (q (q (q (w 0x215408488f30efe 0x1de408d87050f06 0x274e16e80fb05b6 0x154250ec1ad03dd) (w 0x10ec39045518bd2 0x48436145e98872 0x48c09087428e43 0x2043904b398f3e)) (q (w 0x5416d80fb03ea 0x7d404280830102 0x2d2649489d48e43 0x193410c8b250a41) (w 0x24a41dc845f0ee6 0x1dd413683b10eca 0x55c3b3843b050a 0x46c38189d30ed2))) (q (q (w 0x55c5a480fb1122 0x1c0c494c7690876 0x1c8444887670236 0x274c14280fb0212) (w 0x4843d180108e43 0x10ec0ab8b06964b 0x1c5c40487fb103e 0x67c00389991046)) (q (w 0x264408d884b01b6 0x62c592859f02e2 0x1c5e02e810905b6 0x1c0c3b381091251) (w 0x1c8438b81c30236 0x274c13e82850502 0x2d04448492981f6 0x148a494c9d31252)))) (q (q (q (w 0x19343d4884d12fa 0x68422f8b070cea 0x7dc200843b02ae 0x1eac084826d1672) (w 0x1c5c44881c70f36 0x274c13e82850502 0x45c38380af015a 0x174494872d0f3a)) (q (w 0x2ccc16d80fb0e42 0x2452291c2db1122 0x24a429181210386 0xa04142827d0e2e) (w 0x3ec390805d13a6 0x1b8c0aa870681f7 0x1c5e33084928a47 0x1c1a390c23904d5))) (q (q (w 0x6aa494c79f0876 0x7d40f88085035a 0x26461ac839692fb 0x131a583c2ab03dd) (w 0x10ec1ac845f13e6 0xb7436049f38b22 0x2d2616e878c964b 0x229a574c46715d1)) (q (w 0xaba453c08505ba 0x187c1ce4b4b8446 0x24ec5a5461f8b22 0x1c4422488049697) (w 0x14fc2c445e98bd2 0x215e42b8a12969b 0x1ca5a7c4670f15 0x2d46043808f0706)))))))) (q (q (q (q (q (q (q (w 0x2d4e1ad83530d61 0x178a20ec41d0201 0x9c0cb80fd048e 0x274c4ba82a903f2) (w 0x215404280d9029e 0x92c3a48a7e8553 0x1e2c1ac83f71542 0x1e342f1810501fa)) (q (w 0xaac01381970346 0x2c2c0fb81d10386 0x1dfc3c187810552 0x3644e9814f0212) (w 0x215404282dd0dc2 0x2152154c009000a 0x35459b47499502 0x1d245558855029e))) (q (q (w 0x53a154c2a90dc2 0xaa23a4c12101aa 0x270c35a42a985ba 0x229c554814e93a7) (w 0x29fe15480e510aa 0x7445564a818236 0x2c2e16e878a9553 0x1e3a59bc2dd0bc5)) (q (w 0xec44e184650a4a 0x1dfc20186b513e6 0x23cc16e87810f06 0x1e3c20189d28d6b) (w 0x274e47982dd0f02 0x2c2a4f9c2dd0e09 0x1194237818d092a 0xc6c0e884d303f2)))) (q (q (q (w 0xd441ac86ad1692 0x1e3c45a8847085e 0x270c1dd83b30c92 0x100c21d89d508be) (w 0x1c9c2c888f30efe 0x1e0c00b81530f0e 0x4241548aab0f02 0x229c4f982dd10aa)) (q (w 0x1e1e53f8a8110aa 0x1aba453c52710c9 0x1e0a53fc30f0902 0x1ad421d8a8185ba) (w 0x27cc4798b4902aa 0x7440dd80c50552 0x4840a780a90566 0x1e4a0aac8550f0e))) (q (q (w 0xb7454c46b585ba 0x14940ac89d29533 0x2a640fb819908e2 0xb1c4798b370d6a) (w 0xacc0e88155059e 0x2ac0548b45055e 0xaa442a814f018a 0x5563c381210026)) (q (w 0x21540aa80811649 0xaa62f4892a82ab 0x188a238c1d11641 0x65c54b45e9963e) (w 0x24ae0148aa68f0f 0x9a413289d39582 0x275c1bf84529533 0xd2c31443e587ca))))) (q (q (q (q (w 0x15ca553c56f0ae2 0x15541f0830d0c52 0x78c0f843e1954e 0x7dc02c81da8c53) (w 0x6b40bf8b21163f 0x2d5e01e80fe96ab 0x23361f788cd072d 0xf962c483e50b19)) (q (w 0xd6444586250731 0x1534164858896b3 0x2d761ac842e96b7 0x21425afc2d10b15) (w 0x12725b0c34b067e 0x10cc2c64b638966 0x119c43889f696cb 0x2d9e1dc8a2890e3))) (q (q (w 0x12e25b4c0fb0201 0x10243774b6b868e 0x100c4084b6d8802 0x1baa5b7cb6d0df6) (w 0x8925b8c7e70826 0x2dce11f851b0162 0x2dd65b78b710fe5 0x2dde37484030fa1)) (q (w 0x1bda5bcc23f04c9 0x203a5bdc80d0806 0x7c25bec6f90806 0x2a41124b7f80b2) (w 0x7ba5c0c26904ca 0x74c44d4b8380ea 0x2dfe5bf81f69137 0x145a038c38900e1)))) (q (q (q (w 0x268e1dc8a131346 0x24925c2c1b103ed 0x20c48f492581be 0x2e2610982ae970f) (w 0xc844e34b8b8242 0xfdc2b98b74938f 0x66453f8b00971b 0x19d40cc8b0094ff)) (q (w 0x19bc1334b8f88fe 0x100c37380fb0202 0x26a43e4890307ee 0xc8417e83090876) (w 0x5d445286470e6e 0x484308816f0e86 0x42408d812311da 0x2e460aa814f0342))) (q (q (w 0x654133820d0315 0x2e4e00982dd0e52 0x1e3c190835915d1 0x2ba62c887810efe) (w 0x6ec0e88b4905ba 0x2cdc0cc81f51616 0x5bc0c688930426 0x235422f42139502)) (q (w 0xf5c45a85710c92 0x2cc1d883c30856 0x2e5612482470a3e 0x14941d883a914ad) (w 0x2e5453f8b0b15d2 0x29e43c0877f06b2 0x2a04479818d05ba 0x7445a481bb055e)))))) (q (q (q (q (q (w 0x1dfa53fc9250566 0xec44e58ae985ba 0x92416385210552 0x119423a8b8f0592) (w 0x6ec0e88b4914fe 0x2a0410982af0566 0x16445c9816f124a 0x2e4409f8b4502a2)) (q (w 0x2c9c2184213970e 0x29fe2c8835908ce 0xc8453f8aa90f89 0x6843e486110772) (w 0xbf43d88aab1352 0x5bc0ba88a505ba 0x42409188ed0242 0x107c2b64aab831a))) (q (q (w 0xc3c24283150902 0x6b449d82931602 0x2aac1098b4501f6 0x2c9e16e87808427) (w 0x1ca5c8c1d1139d 0x2f4083405580aa 0x2e5651d82871727 0x2e5e06a80d90e51)) (q (w 0x2e661858311083d 0x29d223ac2ff08e9 0x2db45b84a7585fa 0x1dae17d876a96db) (w 0x2e5a4c1c2fd1305 0x13d44f74b7181b6 0x1a7e008869e93df 0x2a2a4edc4f313b5)))) (q (q (q (w 0x13d402f4a8b85b6 0x14d648e853480bf 0x28ca286c3150a19 0x5a40df491d800a) (w 0x28ce4918aa6837f 0x1cca553c1891729 0xb6c4bd473389f6 0x21c627b887092f7)) (q (w 0x3ba338c4f30ce1 0x1841b240ef85b6 0x1a7a030c4cd099e 0x8742f4469f8316) (w 0x14b627c852c8bd3 0x272a564c00b1591 0x56442e49cb89f2 0x29de0048a7690bb))) (q (q (w 0x2532077c10f01dd 0x155c28f494d8f46 0x67c4cb455787b6 0x2e5e1dc8a92972b) (w 0x214423782df0659 0x2e6e5c28b0085bf 0x2aba5cec4670921 0x64224cc0330932)) (q (w 0x78c0ed40238046 0x83a5cfc1f116fe 0x1d455e4ba181be 0x1cce1ac87329747) (w 0x2e96189848300c1 0xc844174ba788fe 0x6845194ba98fc6 0x37c10d826a9757))))) (q (q (q (q (w 0x2ebe5d58268975b 0x15a505c3a91415 0x22b425c4bb180ba 0xc844ee48ad893a) (w 0x271e1d489c693bb 0x53a5d0cba10021 0x2ece04181f500ba 0x6425dac7450649)) (q (w 0x67c0b745d78bae 0x10ec3a64bb795e2 0x2ee6124856e8e9b 0x8442a18bab04c9) (w 0x133c1bd84ee9777 0x2ef60088ad286f7 0x1c00680110ca1 0x2c6425148239046))) (q (q (w 0x1fdc50987e69633 0x1fc429487f4977f 0x131e1ac84c69783 0x19ea5e1c34f0085) (w 0x67433a467b8432 0x2f1610c8a230aae 0xab25e3c3b90a21 0x112434b4bc983c6)) (q (w 0x12bc13346978826 0x3400881749797 0x1a7a5e6c47f000e 0x440b74bcf841a) (w 0x5de0bb85f897a3 0x17e63c785290f21 0x286a5e9c1d11619 0x286e17f82fb060e)))) (q (q (q (w 0x15c25eac2c31269 0xc41344bd78c5a 0x288c017826697b3 0x2f3c1334bdb8432) (w 0x16225eec02f0336 0x28242a945518aa2 0x28261228b2d0aa2 0x2f7e2a583df0ae1)) (q (w 0xa6015802904d1 0xd161a383450ae5 0x225a2e5c5cb0bad 0x68413245d78772) (w 0x9a40ce8bce912f 0x22a42fb4be184ce 0x17de4f685f69153 0x10b4453c8a70af9))) (q (q (w 0x217c29986a117c7 0x217c44a4be59116 0x2f9e1018256912b 0x2fa613f82831799) (w 0xe725f5c2c9055d 0x2fbe4458bed8c4a 0x2fc616d81550dc5 0x2fce06f80e10db9)) (q (w 0x1bcc00680110db9 0x19525fac6f3000e 0x206c008800d000e 0xa040ca826897ef) (w 0x2fee0e18ab497f3 0x2ff6008800702e1 0x99c12081ad0316 0x1c39b4bff84d6))))))) (q (q (q (q (q (q (w 0x30063ec8011001a 0x175a601c8910035 0x14fc2b745d788ce 0x1e74399879a980b) (w 0x1cce3d387a90f4a 0x301e3ea83590fed 0x2dfa4d0c4f71341 0x7c2604c17b0356)) (q (w 0x1cfa605c18d0376 0x303632387430876 0x3400880070e85 0x2b9e16d8ae6981f) (w 0x2642608c1db03e9 0x2024607499189f2 0x440038610981f 0x178240bc817001a))) (q (q (w 0xb6c4fb45e18022 0x24616d80909827 0x1a94248852710dd 0x213445889810ac2) (w 0x21be0e58b3c8d4b 0x13ba100c20104b5 0x13c44064b3d8712 0x4cc0378450982b)) (q (w 0xee456f4c17826e 0x1214240856c95bf 0xc841ac88289833 0x87a60dc39b0732) (w 0x9740f84c1d8016 0xbf41848534983f 0xa24600430985fe 0x8642904535850e)))) (q (q (q (w 0x308e5bf8af09843 0x309619084fb0735 0x18a24c3c185130d 0x7a404646298342) (w 0x30a60cb81f6984f 0x214615c0d9029d 0x102c207860c985b 0x102c11b8a2a985f)) (q (w 0x28ae17685650ac2 0x141c43584d9185d 0x184a617c9f70b52 0x14e2618c4450882) (w 0x103c4704c338466 0x30d62848b8091c3 0x2e2261bc8d105d9 0x2e144564b89823a))) (q (q (w 0x4744524c39893a 0x30f60e38be89877 0x124261fc46f0fd9 0x8e25389e90046) (w 0x64a620c08103ed 0xadc00f859d0baa 0x18142f682ed15ce 0x64e101859313c2)) (q (w 0x21a2621c9631599 0x1a4c5154c458876 0x311e03d891e9457 0x26b2624caeb1631) (w 0x24fc42f86a11432 0x294c4524a1990be 0x21ee07d887a9897 0x261a626c1ed0425))))) (q (q (q (q (w 0x67c4524c4f81f6 0x15c41a584b698a3 0x315627a87d098a7 0x11bc5b1c19916c5) (w 0x1b2262cc59f18af 0x226c53a4c5b8102 0x20433a81f7029e 0x1354364851f0a42)) (q (w 0x15fc0a881090a4e 0x10e41768be50afa 0x1f943f385fd0d42 0x315415d82db10be) (w 0xe2c2474c5d8f36 0xfdc25289b308ba 0x15c42b784650762 0x15f4293851f0a42))) (q (q (w 0x192435086610872 0x217c4fb87d10fce 0x317413688d10fca 0x315415d82db0fda) (w 0x22ac4fe4c5d8f36 0x31861768c5f8c06 0x318e06a8117029d 0x319629283db0789)) (q (w 0x217c4d986a1114d 0x199c4a848a78872 0x11bc3f7835912b6 0x2046318c6508ca) (w 0x55c37586c90e1e 0xb6c630815102b2 0x1f9c21c87d10576 0xb6c51749518fca)))) (q (q (q (w 0x1f9c4a882eb0872 0x315462e87e50fa2 0x1cbc17642eb8f36 0x28be543897a92a3) (w 0x1e043f8820318b6 0x63412d4c5d8f36 0x31860a781f9018a 0xbae62a82eb18b9)) (q (w 0x2f8e46c863d17c5 0x23d262ec18d03e1 0x7d40fb81bb031a 0x63434d48f585b6) (w 0xcd41e8841498cf 0x10e44d383990afa 0x1f443f2807506b2 0x177430581c1145e))) (q (q (w 0x9cc137859d13b2 0x2364302862505da 0x164c4bd888b009e 0x1ce43f480910b06) (w 0x39415d81fb05b6 0x1cbc50a460b8f02 0xb6c30586eb04e2 0xbac3f382bb0f02)) (q (w 0x3182305cc550f36 0x25ec08485ed0376 0xaec16d80910b26 0x1e043cd86c90102) (w 0x54462a82eb03f6 0xb4c2cf42eb8c16 0x13845cf460b85a2 0x26946028a3b0362)))))) (q (q (q (q (w 0x17f4515472f8512 0x3f4013894a9457 0x28be12082470202 0x2192630c4e30b3d) (w 0x2dd443348658a7e 0x31ae16d885e98d3 0x1fba636c43b14dd 0x30fe27884f3187e)) (q (w 0x16721e6c3cd0a79 0x15342cf45d58baa 0x31c627b87ec98df 0x1182639c0bd0499) (w 0x1d40fa4c75886e 0x163c0b0807098ef 0x61411f81370276 0x88400580ad0146))) (q (q (w 0x7a40384221844e 0x28c09b813b02c2 0x2dcc561800b015a 0x8842c5858d0a32) (w 0x4ee0d181f280e3 0x17c42c5872f0c15 0x7ce3da87eb0a7e 0x1e6c16d8c550b25)) (q (w 0xbb40f988d08443 0x1fd416d82210c0a 0x1e0410187f105d6 0x3154635458f8f36) (w 0x1bac13882ed0bfa 0x1e043cd82db0b1e 0x96c010839c8b1f 0x1f4403a818d06b2)))) (q (q (q (w 0x16540e081f503e2 0x9bc0dd859d0bba 0x44c08882ed053e 0x18142f685ad0c4a) (w 0x31542c9888b0122 0x1ce43f487b30fca 0x163c3c0879b05b6 0x706062814e8043)) (q (w 0x2344151864304b1 0x8840f985ed0b5a 0x6340fa81bb05b6 0x1b24040815103ee) (w 0x1e0417587f50042 0x5643f342218f36 0x84110858f8dd6 0x22940d189168443))) (q (q (w 0x53c45d81190b06 0x23d40dd80c5053e 0xb6c63181f503ee 0x8843f882030b1e) (w 0x840a886c90102 0x31d2010c7810f36 0x169430982218742 0x219c455840f0816)) (q (w 0x7cc3f988d11116 0xb6c39c87e90f66 0x1f9c3f2879b056e 0xad42c584f50a4e) (w 0xbac3fa87d10042 0x3e7 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,80274013634694),(13,1425470),(16,66497783087351374547697724),(17,108209708086020687316926518),(20,101167351849095),(27,9187577560622870315190),(31,693638465322098830),(42,918845935957803149),(43,873794546387083410),(47,1504255607157899278),(48,129758144512204),(56,626464157735294765016619917465),(69,936844389535285384),(72,495428948319420442),(77,846853145309220565352855535686),(116,1094503916161794222),(119,7159938205905548295119050396401693),(125,12416393279),(157,1040427732599685255),(170,102816552321087),(178,80273610948643),(183,873790146729820294),(184,873792345753075846),(185,873796743799586950),(186,124804368777350),(187,174279304314914),(188,873791246241448070),(189,873793445264703622),(190,873797843311214726),(197,107214464712872),(200,161631833481222),(201,19109883757034560804108810805976514592),(211,819750800968704134),(212,69519986937908557633470598),(213,1035927981128999046),(223,2435231450148756340742),(224,87971266150423),(230,23019241534),(235,8670987639222433071242),(236,1053937981860438154),(237,1053944578930204810),(238,1053944579064422538),(249,4929170283526407495479481298763808),(254,247607957310063223078268256262),(256,93694038682141518159069203),(260,14757656497436332810258),(261,34458075469069042502090770),(263,828762948898046099),(265,56523739179593322934091839),(271,837769598330101906),(272,12986944727088460570656),(273,1089971177462849682),(274,1089973376486105234),(275,1089973376620322962),(297,3800425643785434152982),(327,136351858475160),(328,3449203),(340,16912711773),(367,1094503917638443208),(368,4058698077415101939738),(373,837769597994115158),(384,1282437145588709876344517400990511179273355296),(385,14794739153262386675778),(388,138555110088899),(398,100949254004974105169363023),(402,134156727894228),(403,2089335797133284529419659522490378),(404,11678261401),(405,15436677319),(406,13423403142),(407,7708172398800109287980992372891677),(409,11678187553),(418,136903225057464),(431,12175328513094859710474),(432,6973711528656550731867),(433,15705145547),(434,13691871370),(437,12322920488329584156742),(439,67963555881682433734205539306254295058),(442,34760417753075723381891134),(445,1135036313881641130),(456,106389567740171478190645319),(479,11437787504121840328742),(480,623997044361362754163825082568),(481,16242082003),(482,14228807826),(483,4058562952382306926618),(485,123314123368387317909225538),(486,13724936103172250427444),(493,133605831123122),(496,623997044361362754161677336743),(498,76473265980763713637466300),(526,74960964809927532383223956),(528,16644776088),(529,511805285337479959051515661745160391819330),(564,194620672491619),(565,194621209362531),(566,194621209395299),(568,1058448729185837225),(569,16242229475),(570,16242262243),(588,128106460790951),(591,1139531665762648237),(597,1589839395724034140),(598,623996742166823858302160109778),(599,6899906540717149864070),(603,128108541313192),(604,136355079848104),(611,109411845440759198718222378),(612,101167352135815),(623,4058720595963397406782),(628,138554371817676),(629,138554371817644),(630,130307833036972),(631,138554371571884),(639,1693419987794591800),(642,36574064763936295163985952),(645,1842040973782655010),(646,1139547610359202005),(657,6862891440531216744481),(661,13872496542212319518776),(662,13577366647034503503951),(665,3514715),(666,1121498023584800846),(667,13724936103172250681428),(668,36272091640017462015459362),(669,13724936101522781667380),(670,13724936103172250435636),(680,9335169527061367193780),(681,1117027414004367540),(682,1135041812513849524),(683,9298276039463032750258),(705,27918188606),(706,136355885326525),(711,10201251873),(713,28991930430),(714,14351864145614343323654),(715,3579060207452397428761),(716,14499438098204019736582),(717,14647012050793696149510),(718,213311967100962),(719,98967590600790),(720,14942159955973048975366),(721,15089733908562725388294),(722,224856839192610),(723,15532437764030356406310),(724,3481969),(725,4464607518427477164088),(726,3547451),(727,37782879880570134554337340),(728,3186959),(730,3350799),(732,819741454247182390),(733,3318037),(735,3547417),(737,3350811),(739,3514653),(740,3547421),(741,3689592037711708176390),(742,14499591248083033849922),(743,3187043),(744,133602676686911),(745,1139547611231617208),(746,162184676409378),(747,284758551638698843234070356047),(748,487302628405056768855263910076631046242310),(749,3350823),(751,846851936235817990384456908807),(752,8929251051358054056050),(753,819754099772031030),(754,3383607),(756,1099011912359174291),(758,3547447),(759,3383611),(760,1139547611231781084),(763,37783396492997435882717244),(764,9150675031733708955702),(765,80273610948675),(770,3547457),(771,1040432681274646678),(772,2028448957264014187361744988487686),(774,14942313105852063088706),(775,80273610948709),(776,1035908187906162790),(777,15052993570294320398402),(778,6383294111765278867592),(779,921139219441970303187357958226),(780,3187019),(781,12618009843415447429145),(782,12322888965331752706122),(783,227808473316528056540720521230),(785,1094478076094660755),(786,3514703),(787,3187027),(788,1067480117562171565),(790,1711502556964552764),(792,3514711),(796,1089951383434608754),(797,109962371203209),(798,3416411),(803,702641815480746012),(807,8929066404872709161106),(808,1116972981198831736),(810,1053922586415644778),(812,262474119589653374185372729350),(813,626472924144776597936163848386),(815,9334903784443359903912),(816,3481959),(819,3383659),(820,3416427),(821,272379151024434571454303518762),(823,116560246309013),(824,500916249595990120877827675837286534676546),(826,15705358563),(828,29319808793404826892607514),(829,76171477315281164759933111),(830,15704899695),(831,1121529911972389045),(832,3984965147614729855008),(833,1860111448459337810),(834,2353044271366085233431656417189926),(835,770203506942501000),(840,122408203798455938494070850),(842,837771247731761298),(843,309521584107469916310260129817),(844,14564253830),(845,129204361674891),(846,94905288935628472513347613),(847,1026919683100868776),(849,846779544618852499),(850,8539496118570510738765132255911974),(853,571997214079711165617330774162),(854,2028466290842674116885172300431366),(855,1044962122311205058),(856,2028466291749516060052333485178886),(857,11806195462790361382941),(858,138550679928895),(859,121509726724252),(862,247614909555980318217855205410),(878,684627416971264024),(896,1135011022027186332),(907,15680227915793647058982),(912,833266548525547670),(914,8633918497494601515146),(916,819735405792378934),(918,837749804301860922),(920,517249969341432039186687935647780430217282),(921,599233709660911500678794788878),(923,80273610948686),(925,14315123807345938333762),(927,80273610948698),(929,80273610948704),(930,133605831188693),(932,842261101517365390),(934,29319808829433623911571482),(936,1715924790516842528),(938,13356510187279354781770),(940,1134987379708313724),(949,1026942225639629000),(963,96218610016391),(991,30226724537062932370325538),(992,103366643826845),(1035,1035926881885814886),(1041,1116991675178483832),(1053,1639378441399517260),(1054,1504255607157899334),(1055,1504338623037259846),(1056,1884271),(1057,1026942225639678146),(1058,124806851911818),(1059,3383655),(1060,136354877743200),(1061,98967724851368),(1062,3449209),(1063,309521584070535899066608844832),(1064,1094503917638443206),(1065,129204092665919),(1066,12215238719),(1067,284755528881373903497283764246),(1068,36573806509514864780902425),(1069,36574286124865180886564896),(1070,4464548965583262547993),(1071,27716862014),(1072,4464607518977232977976),(1073,76473265796096880548749403),(1074,1139547611231305811),(1075,4464634543873532084280),(1076,4058720595962860388384),(1077,4058720593763837132832),(1078,36574064790957893465079846),(1079,1139539913509134509),(1080,4243233078742872473638),(1081,100617260703894),(1082,544999333499174974),(1083,4685796227187585439156907138277398),(1084,1585355587641417808),(1085,100617260572735),(1086,9150625517433353994438),(1087,133603012305043),(1088,1058448728514674830),(1089,828762948495417479),(1090,1094478076094898346),(1091,1585328098240036896),(1092,75264635322574957228515506),(1093,28723494974),(1094,20871757886),(1095,12483739711),(1096,12483674175),(1097,8965991420966902775942),(1098,4612208496463476932668),(1099,1040432681274720431),(1100,100616992120970),(1101,129758144094347),(1102,1139544860908806301),(1103,139104596893867),(1104,1139547611231568050),(1105,3121505),(1106,80273610948694),(1107,4929066278124332091949620562214972),(1108,13688047119174080364604),(1109,3514721),(1110,1117019716348870822),(1111,3481935),(1112,3449143),(1113,37783211921947516931080224),(1114,3383643),(1115,29319845736440270149992480),(1116,2842939),(1117,3416379),(1118,837755852756664378),(1119,30226244885683271100694562),(1120,28186624062),(1121,127005875364010),(1122,2629943),(1123,16980418780),(1124,3449175),(1125,3383639),(1126,272373408220917990300324544582),(1127,96218878427275),(1128,136351656362041),(1129,1040432131183337622),(1130,136351656386614),(1131,2892119),(1132,3416445),(1133,9187573042176412975271),(1134,136351656443961),(1135,16980418748),(1136,12987052816778052313120),(1137,133606032556210),(1138,16309330098),(1139,103366643826827),(1140,842267148361449568),(1141,9597706318),(1142,102814740168794),(1143,129205167055014),(1144,950360688727310483),(1145,12214599743),(1147,1139547611231699122),(1148,1094504467595583658),(1149,127005875363982),(1150,3383631),(1151,2892111),(1152,2842967),(1153,34760011924706101771681818),(1154,1139547611231748312),(1155,2941271),(1156,15436636271),(1157,1044962120432017583),(1158,1040432130981970062),(1159,138548934582331),(1160,138550143320125),(1161,15503745190),(1162,95667310641286),(1163,15435948118),(1164,1053905541636317280),(1165,4237311748845011265017347753307575967747211330),(1166,1089998115900416135),(1167,102816082411659),(1168,4058562951831947132954),(1169,16711983288),(1170,102816686727315),(1171,842274297670213779),(1172,837755298839748666),(1173,11745288327),(1174,129206173802669),(1175,138554371612844),(1176,3383667),(1177,136351858475181),(1178,1711436585058926652),(1179,3039543),(1180,103366643761203),(1181,102816753819802),(1182,102816082665614),(1183,1855517135364096032),(1184,9298280542513307254996),(1185,117570471157442691406618630),(1186,3416435),(1187,13208620918393862373446),(1188,284759458296147542561427701798),(1189,977373487780929670),(1190,837768498281513018),(1191,13651153631026661179442),(1192,495430047898206240),(1193,851282596369686674),(1194,136349642858551),(1195,3948017612972844769342),(1196,1094477525197996179),(1197,1630371791766306890),(1198,136344676802615),(1199,16617195862012337906097615151594356742),(1200,11745222752),(1201,129207784038539),(1202,11745222734),(1203,1544801199554494520),(1204,6490997537323797624397003372298272),(1205,136352528539703),(1206,139102986403957),(1207,139100838338653),(1208,3481963),(1209,139104060407989),(1210,103915594293390),(1211,94904919870141509616984090),(1212,139102986403949),(1213,563010430520672298),(1214,1035929631336030378),(1215,1121523865060974759),(1216,3449191),(1217,1026942225236975816),(1218,100615380688935),(1219,136351858401432),(1220,109411845440759197577207819),(1221,1103514961828012178),(1222,4058720595963397259289),(1223,13872496542762007986201),(1224,12322906976431257542726),(1225,1121523865061089449),(1226,15680227917992938782762),(1227,8929061901822569136274),(1228,1094477526070509718),(1229,1094477526070542490),(1230,139104060383445),(1231,85767678812187),(1232,284758853980834210783664201807),(1233,34760233285634986286137366),(1234,136905573990569),(1235,37782990583552575351013408),(1236,1094498968359362743),(1237,37783396492997435614281784),(1238,4058720595963397259296),(1239,1121523315305160857),(1240,1121529911972421813),(1241,37782990583552574948458558),(1242,136903694680181),(1243,127007620407462),(1244,1099011915513651410),(1245,35063091961364546388115530),(1246,11806479191216153165853),(1247,33249039104112804841963552),(1248,1139544311555645621),(1249,100063276326966),(1250,846779545692643467),(1251,31133418919791602167971862),(1252,436899747296043070),(1253,32342381650910976496230442),(1254,103367400792108542938767439),(1255,134702725243050),(1256,12765709902292852490266),(1257,873796745745850506),(1258,29319845736440270149648410),(1259,9335079443521531822237),(1260,222108060123170),(1261,1657384043413250121),(1262,36573806468986317968965654),(1263,37782916796574629366071325),(1264,4058562950183015301142),(1265,693638465322098827),(1266,272376128340896603614040604704),(1267,1558357077675171922),(1268,13208413752811003330630),(1269,12618036865563303231567),(1270,25569378366),(1271,1657384043480358991),(1272,1585320401054588960),(1273,100066027626524),(1274,4612208496464550920254),(1275,28455059518),(1276,1855536378696818720),(1277,4058720593763770023968),(1278,1585320401323024416),(1279,5903665248452677296264),(1280,15975159621249294188566),(1281,1121523315976634537),(1282,11678113931),(1283,14564253847),(1284,626472622319213121990771024044),(1285,272379150987536578057788244000),(1286,1121523315976364201),(1287,1121529913046130869),(1288,1425519),(1289,12618090910408166268950),(1290,11806353090426855424025),(1291,12618090910408166268998),(1292,309521583886109007218968330272),(1293,138554237280443),(1294,833262149740863630),(1295,1058449279075852442),(1296,16617195862012337906097615703833329682),(1297,1094477526137757862),(1298,534854176828936409132123234440),(1299,73449401725068866288173190),(1300,27808651550416138681237526),(1301,560805946174095097790241645735635690209312),(1302,911232676665519231981255786568),(1303,467996044942069503757403734160),(1304,436899746691924000),(1305,1121530463070388391),(1306,136905572950073),(1307,1139547609419415733),(1308,1044962122311344322),(1309,9187505488733100589209),(1310,1139547609687883957),(1311,1139539913106604205),(1312,1121523315305275561),(1313,11806479191216354689056),(1314,1139547610493149365),(1315,1139539913106481325),(1316,1139544860908806325),(1317,1139547609687875765),(1318,8929070911221921120426),(1319,4280162599537480450110),(1320,127006881423459),(1321,842273746773524627),(1322,136128068501605072126751667837006543773702),(1323,264950301641537240492568870991),(1324,1121529912375042229),(1325,842273747780214938),(1326,1139539913106366621),(1327,8966176069101918019757),(1328,139104597278893),(1329,1139544312226742453),(1330,1121530462130856089),(1331,1094478076094898330),(1332,2974031),(1333,1135041812513890484),(1334,13356212885382383886434),(1335,12765561280206010277917),(1336,95664021905433),(1337,74962366992199753001402566),(1338,116009685147786),(1339,8375664078813198925959),(1340,57128644878783260614418486),(1341,12214722614),(1342,846779546028163211),(1343,19109822912278910582534009236425588762),(1344,12214550591),(1345,1116992766971658265),(1346,1058448728716075162),(1347,11745214507),(1348,1058448728715903115),(1349,1441184319908610073),(1350,102816485294234),(1351,4464575984982540206105),(1352,128655075172406),(1353,29319808829438021958082586),(1354,133605831155925),(1355,96218408689799),(1356,7158165463547801550986),(1357,1058449279075868826),(1358,1094503917571219669),(1359,1067482319538217102),(1360,14564352146),(1361,1139544860908757171),(1362,12987070831177367224400),(1363,616555801939071663091001532552),(1364,1058470169796796554),(1365,6899870505321786032191),(1366,129207784259722),(1367,1049465169229701254),(1368,1121529913046163637),(1369,127005338452137),(1370,103366643761299),(1371,544755278406032920444406988938),(1372,96218677100583),(1373,1135011021960085660),(1374,11745214503),(1375,6899906535768877908119),(1376,873796744135131270),(1377,8966135548799832473746),(1378,11745411168),(1379,824254950485901447),(1380,8929066404873044705419),(1381,842269348726947979),(1382,129204361478283),(1383,100617059156103),(1384,1040432681274695830),(1385,7158124910807975280774),(1386,8523413684433464967302),(1387,83569394008097),(1388,1040450824424702118),(1389,9187577553473695580328),(1390,1139544860371943580),(1391,111829918476942290041921591),(1392,129204025663563),(1393,136905574121561),(1394,1878064824006098994),(1395,11437499272096421175334),(1396,12214452287),(1397,127008760782983),(1398,100615448510550),(1399,100065759912075),(1400,873799495061913738),(1401,1098993769745629280),(1402,84122774093914),(1403,1139547611231699156),(1404,9335174031210683580598),(1405,9664471121),(1406,1491118),(1407,85770296361021),(1408,1026919682832433320),(1409,127005338222727),(1410,127008761045127),(1411,6899888524119080394894),(1412,103366643761291),(1413,126456051843135),(1414,873801694353678506),(1415,873801694353678509),(1416,824256600088977543),(1417,5903647236803349512281),(1418,873797845257437327),(1419,102816283992218),(1420,127008760971398),(1421,1094503917571063974),(1422,102816753819818),(1423,8633913992245572624550),(1424,101716571013289),(1425,127008760971335),(1426,12214992959),(1427,12214517823),(1428,76473487157030168680571050),(1429,14832787602),(1430,1139544861848338604),(1431,130307833036971),(1432,102265387163706),(1433,102266326605882),(1434,102266326794298),(1435,819754099772031039),(1436,85221144526906),(1437,11745411207),(1438,138554371309709),(1439,1139539913509036205),(1440,12282355847),(1441,6863013050368828457018),(1442,842269349196808334),(1443,11745247375),(1444,128655075131455),(1445,73146948904731627220058258),(1446,1139547611231781052),(1447,8486321992267675230262),(1448,51989713904173907562283144),(1449,2028466291749516073564784185065478),(1450,1053944579802652841),(1451,65289410570967669760229521),(1452,33249408052505628006400014),(1453,1139547610761617589),(1454,12765628834750780792858),(1455,1139544860908757149),(1456,1094503917571219657),(1457,1121523315976298665),(1458,139104060145757),(1459,34760011924705551143452694),(1460,7969714099905612644415),(1461,136355079921832),(1462,10201538649),(1463,136349643120727),(1464,84122774093878),(1466,16644243545),(1467,83569393999950),(1468,1103483076057931942),(1469,1053925882802675799),(1470,1089954680358510679),(1471,11745411211),(1472,8929061902373466046630),(1473,96218677297167),(1474,128104850071694),(1475,12550791307),(1476,846779546430840979),(1477,103366643851411),(1478,127555698098265),(1479,8634098642579275219111),(1480,1103511113872875695),(1481,65288783476248604570755208),(1482,73146875099735434166681735),(1483,284755528844466903997535723546),(1484,14564303000),(1485,8597209658031483486350),(1486,108203104102101054196080678),(1487,1067481767030939814),(1488,8412544060559849750675),(1489,11744370703),(1490,15772459234),(1491,1925349),(1492,1135033558256771143),(1493,9187577528183787217063),(1494,133602945056915),(1495,9187577528183787217046),(1496,873794545380376715),(1497,96218006077579),(1498,134156727894237),(1499,7158165463547801387146),(1500,1121523863249158325),(1501,9187573024584159895727),(1502,4624869764775942602002249773301894),(1503,1540294300922478614),(1504,1135040155125456982),(1505,1049431082355728518),(1506,5111781311830583955540573393682601),(1507,13651113095330339184727),(1508,1067456478330634413),(1509,56524071293057438420385926),(1510,124806650757288),(1511,8412557571359201657000),(1512,564559297457987292910505246854),(1513,1058452577677959343),(1514,1711436585058926621),(1515,114857140314817161924935740),(1516,896317493198766215),(1517,1094477526137757831),(1518,68915671629080378624761991),(1519,1139547609755197624),(1520,69823878640316744065187990),(1521,1032515441575152628765896966170),(1522,4929066278124332069431621620039706),(1523,93695994050526330485137430),(1524,1121521114201645228),(1525,1139513522210095258),(1526,15827801854637481967630),(1527,4058639521273291980814),(1528,819743103312715800),(1529,824242304827080728),(1530,810742502202212376),(1531,1053941280395296874),(1532,824254950418882710),(1533,846779546028318867),(1534,68915929865476964667949194),(1535,564557786411420262863350186122),(1536,98967590600782),(1537,1523886),(1538,1139547611231748280),(1539,7181434955),(1540,569511057688929303852668305542),(1541,11744403495),(1542,702641815480746077),(1543,98967590600800),(1544,8633913992245572386954),(1545,28455059515),(1546,15704383584),(1547,623985859804967667872587481233),(1548,16711983320),(1549,6774904233075336800979828582506510),(1550,837769598330101899),(1551,833266548391403690),(1552,1099011913835569335),(1553,873799495061987494),(1554,12322888959833724805134),(1555,8744693534779314937998),(1556,96218609991815),(1557,720660613043437703),(1558,788217906056077447),(1559,551277541216686564669096447822526499242016),(1560,123315045737123898500644930),(1561,36272091640017462015500322),(1562,6863017558368784269427),(1563,96723215973933309256761376),(1564,9150625516330419536014),(1565,6899789433930282745942),(1566,75264303263144142135746731),(1567,133605897396310),(1568,11745411217),(1569,129207784300683),(1570,33249039117624152674271261),(1571,102816082436235),(1572,127008760971407),(1573,56524034322994902391111766),(1574,56523739197617067829280831),(1575,136351858401343),(1576,6752296552731505672278),(1577,9187577555124976287912),(1578,909398),(1579,9187573052624927580329),(1580,616567590478671110747331067990),(1581,11745222742),(1582,11745443879),(1583,1445708812874539040),(1584,9335119983613417160790),(1585,720662262310920334),(1586,133605830836370),(1587,129204361453607),(1588,74959009171304750504198200),(1590,12765583798204147130397),(1591,9335174032305966874710),(1592,126451287154774),(1593,73751411801025943633633433),(1595,11745443855)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2076481,get4 s2076481 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2076481 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe5c24482e50325 0x27f41d489ef084a 0x22ac2d485130a2a 0x222c4fb89450c4a) (w 0x7cc3f882030b06 0x1f9c29384d509ea 0x1f943e8858b0b1a 0x1e0416d87390fd2)) (q (w 0x8415a82eb0fea 0x31a43f941938f36 0x31542c585270a7e 0xbac3fa879b05b6) (w 0x6ec089892083e7 0x16742ca81f10fca 0x31c0658ae7031a 0x1ecc2c989e10bda))) (q (q (w 0x9c416d87390fd2 0x7cc3f88c550406 0x1e040c986eb04e2 0x1e6c01082b7056a) (w 0x151c2658b8e818f 0x2b9a065c1e318ca 0x63406587f1111a 0x162c2c681f703ea)) (q (w 0xb6c0388c6318aa 0x1e6c17587f50f02 0xb9c36480810b1e 0x8415a80c702a2) (w 0x1c616d89768043 0x28c2063c53f0b15 0x10ec065c15705b6 0x1c3c3e887e50fce)))) (q (q (q (w 0x962010c79b0042 0x21c0c681310382 0x1b24040803d03ee 0x23045ba88b102b6) (w 0x1fac4eb84f51392 0x1e6c21982db0f6a 0x32c38741938fce 0x1fd43c088d10326)) (q (w 0x1f44010843305d6 0x167a065c79b0fce 0x2a9c1a2806d0512 0x20401e808f010e) (w 0x5440ac86c90dd6 0x13d41d488690f6a 0x1ed43f589d7089e 0x21920c9c43305b6))) (q (q (w 0xa8463687f103f6 0xb6c2f788b500e2 0xf4c1b986bc8383 0x4ac230845f04de) (w 0x171432482ed0252 0xae40ab81c10bfa 0x32c0c9870f133e 0x10cc3e887e50fce)) (q (w 0x1ce43f487b30042 0x1fd43c0879b05b6 0xb6c622402185d6 0x64e207845c8197) (w 0x1d920e0c075029d 0xf3428b40218042 0x11bc57c41f38a26 0xdce058821e85d7))))) (q (q (q (q (w 0x2c621e6c5450b15 0x31440fb43d3960a 0x204631889b0913 0x15fc364870f09aa) (w 0x2864350815102ae 0x21743758c5510be 0x1f9c3cd82bb05b6 0x2d1c54345458042)) (q (w 0x229c0fd821b12f6 0x15143f784f906b2 0x843cd82bb05b6 0x15163f384390fa2) (w 0x163e0d08c410d91 0x15163f985450fc9 0x53c4f1807d1149 0x1fd42a287648b3b))) (q (q (w 0x2dd40ac884e8a8b 0x17163f987e70dd6 0x1c3c4cb808118c5 0x5440ab81a10d92) (w 0x10e42fb88b3122e 0x1fc401080db0fca 0x1e6c16d87e70576 0x1fc45e085c50eca)) (q (w 0x1fd415d82db0a8a 0x2c622e2c7f30f36 0x10e43f245dd88de 0x36c56889168c17) (w 0x843f3860b0bee 0x1d943cd82bb05b6 0x9ec37585450fe2 0x1fd43f985c504da)))) (q (q (q (w 0x17162528ae28a8b 0x190e13f82830b3d 0x10562e686370829 0x167a2e6cc5f0fa1) (w 0x2d1c0ca81f5038a 0x2eec43f8c23176e 0x1ed42e682ed04da 0x10e43cd82bb05b6)) (q (w 0x1f9c01085450fca 0x2eda2e6c7650fea 0x18b451946378232 0x22942f781a50d42) (w 0x7ec08481190542 0x21fc13382690b3a 0x1b2414280db0c16 0x55c0ac870f0dd6))) (q (q (w 0x1f9c16d85cd02a2 0x15143cd87f50576 0x1b4046459d8042 0xe7c040815d0b9b) (w 0xcbc23086c90e1e 0x17bc45a88d91156 0xbb42fe85ff0c06 0x8416d826d0c86)) (q (w 0x1fc42a2879b0576 0x1fd43f384390b3a 0x15f427989ec8b3b 0x2eac0d085270fda) (w 0x1f9421c859d1846 0xaec3f382db0f6a 0x842a2879b0fea 0x2dfc4e9459d8eca)))))) (q (q (q (q (q (w 0x182e0d08ad104ca 0x2046318637029d 0x8fc1f0462d81b6 0x18b43b246379466) (w 0x1c3c37586c9050a 0x16740a8815702b2 0x1f9c01087b50a8a 0x91412085888a8b)) (q (w 0x18b623385168b3b 0x10d433b840f0ce1 0x1fb4434885f10d6 0x19c63f987e90f66) (w 0x1f9427a83a90b1e 0x1f9c3cd82db0fa2 0x163e25d80210aea 0x2c4435ec0d71149))) (q (q (w 0x77c2c4851904d6 0x22b40ed8475130e 0x6845bf81f1173e 0x8a397c02116aa) (w 0xbb423382b70baa 0x23042fe8a2b1302 0x1fa43f684a710be 0x8412782db0e72)) (q (w 0x8e278879b0fe6 0x9b42c787ef0e5e 0x1d942a285750fce 0x1f941d486708b1f) (w 0x1e6c25d82db0fa2 0x1f9c3da8c550c16 0x17562ba80210eca 0x276461783a90fa1)))) (q (q (q (w 0x129c39c87e90f66 0x1e6c16d84f104f2 0x1f9c3f680230fce 0x182a011c7f30aea) (w 0x1fbc01180210f6a 0x1d942a2858f0baa 0xde444d83648047 0x138c0e384d10be2)) (q (w 0x9e4461847284f3 0x190c27181c7099e 0x71c637458f8042 0x7dc0fa81951466) (w 0x153463084ce8bab 0x2a640ca8a3303da 0x17562ea87b512c6 0x19c629f8a331845))) (q (q (w 0x843da85d508e6 0x9e462c45d58b1e 0x275c22942799776 0x16242c584e117be) (w 0x29142a6823b0962 0x68444b82791702 0x1ed43f5858f0baa 0x227c60f42798042)) (q (w 0x21a22c7c53f11ee 0x1354281858d0866 0x1a3c0f982970986 0xbb454585a5056a) (w 0x160c2fe8669128a 0x163c3f8846710be 0x15642ba87390fd2 0x8432182850dd6))))) (q (q (q (q (w 0x1e6c16d84f104da 0x163e3f787ed0cea 0x77c5a684751891 0x6840fb81f1173e) (w 0x163e01086430b1e 0x1756522854d18a5 0x21ac4d683ab0795 0x15cc0ff83f70b4a)) (q (w 0x12942548513149e 0x63451984910a4e 0x1ce43f487b31702 0x160c4a287f10042) (w 0xb6c3f688c11302 0x6042ea41ff8f36 0x19c43f8846703fe 0x1f9c01087b50fda))) (q (q (w 0x1fbc2c7860b09e2 0x1ed43b2802304f2 0x8e2a287e70042 0x318c0a781190911) (w 0x1b243b280db0102 0x55c0ac870f0dd6 0x1f9c010802302a2 0x8ec12082648047)) (q (w 0x9e60e381f083ff 0x20a21e5c1951701 0x1c12244c4f109e6 0x10e4401451384e6) (w 0xb2c2f145459072 0xee428a458f858e 0x240cf8c228c87 0x1cbe0e789c48ce3)))) (q (q (q (w 0x1c006816f04d5 0x213e5e7818b0022 0x1c0615787010565 0xac242ec2ab03e9) (w 0x226e0f3886583c6 0xfd2453c93b0e01 0x6a47ac2f105ea 0x25de03a818d03ee)) (q (w 0xb124cfc4390d95 0x10e42be417782ee 0x139627284d0858b 0x1c322bec2c30e19) (w 0x2aec15949c589ea 0x1b524e9c1d10562 0x28ae22f8a198802 0x28ac35d84490dad))) (q (q (w 0x28c61a780409457 0x107a54cc4b30941 0x15c42b783df0696 0x225621c8894954f) (w 0x2a0e4aa8a830dc1 0x2ff255dc19503ed 0x15c2571c18b001a 0x303a5b9c54d050e)) (q (w 0x213a5d5c2cd0592 0x2f22427c28104fa 0x213c1334bbb859a 0x178640f85e0909f) (w 0x219250fc2cd143d 0xee44ab4865859a 0x2f260b782649783 0x15425efc007001a))))))) (q (q (q (q (q (q (w 0xabc34f821910ca 0x114c463486591be 0x2192229c313062a 0x1dba432c17f059a) (w 0x1d9c3b18773139a 0x2841f380c297fb 0x267e4cf86d6983f 0xaca617c3e70cdd)) (q (w 0x184a628c69f15c6 0x213a629c4470886 0x7ec048484f979e 0x11f423c855e98b3) (w 0xbfc17c849a8abf 0x2806500863298bf 0x21a431e8369085d 0x3192630c4370b06))) (q (q (w 0x31a610c8bdb02ea 0x4e208fc11f1875 0x72c2674c3b80da 0xf8c3374c6b9136) (w 0x2faa1f1c10501fa 0x30c2337c00d179e 0xb346284c6f8a16 0x8fc34f4c518592)) (q (w 0x9a401383e298eb 0x1e4a1f1c0dd0992 0xb4c61d44c9934e 0x31e605e80fc9877) (w 0x127e169844f093d 0x15cc2e981b11701 0x2f7e34f8bde98f7 0x31f605e82d1026d)))) (q (q (q (w 0x2d325e4c1731791 0x181a63fc4e305a6 0x8cc2bd46078502 0x32061b284d08467) (w 0x320e0da81ad0939 0x2452642c2030121 0x249c08d812307c6 0xa4502891487c7)) (q (w 0x36c49383e3029e 0xa660180fb10aa 0x16642d943e38036 0x16ce06c87368b33) (w 0x166e2cd85c10229 0x1aea2e0c0d91149 0x132c5da492782ae 0x1622643c5890b16))) (q (q (w 0x5d2644c551047e 0x64a645c675034a 0x150c2b84193874a 0xc8424a4c8d850e) (w 0x32465ad8ae2991f 0x324e06c807d029d 0x1c7a64ac2c70b3d 0x25743bf45138a26)) (q (w 0xb4c168894c92bb 0x278e08c89e2992f 0x2fe20c80bf0201 0x145a64cc1570e19) (w 0x22fa64dc2030772 0x1ede3fc873d0f6e 0x1ffa64ec06d03d5 0x4d264fc8350872))))) (q (q (q (q (w 0x9620f2c2d703ca 0x1a52650c18d018a 0x1a5628e851f0162 0xdce28e83730a3d) (w 0x3e451d8069010d 0x3e619483e280d3 0x25221f1c1130b41 0x133a2d0c32108ce)) (q (w 0x4441f1494983ce 0x29ce1858a7287c7 0x3192591c18d1645 0x3fa651c69f0022) (w 0x92428f4ca5805e 0x2f346514ca78476 0x32a606d82689947 0x2f7e0c5801117bd))) (q (q (w 0x2f345568ba515c5 0x6142a38b2c974b 0x32b6553858a9957 0x4400680070e7d) (w 0x1ba420987e0995f 0x32be3fd8cae8827 0x302658c27f146d 0x100c3fa40c18146)) (q (w 0x100c37a4cb38dfa 0x296e08d8a5a996b 0x107a65bc69f11ed 0x30142e98a95096a) (w 0xeb42068612896b 0x1c5e8440d8756 0x28ca5e8c00d0316 0x24a43ce4cb98a7e)))) (q (q (q (w 0x32ee1d486e89253 0x2e0206bc0d7041d 0x3f2107c92307c2 0x135c4fa43e18172) (w 0x32f65bd87ee9703 0x32fe37184030f35 0x330636c84030e1d 0x330e5e481a515e1)) (q (w 0x13ac2748381184d 0x2341a480428703 0x14a434b4349810e 0x1eb43d487ab0e0e) (w 0xb6c29182db0dc6 0x148e0db8bc289d7 0x307a0f4c1e91679 0x36c5f946978496))) (q (q (w 0x2e261638b88967b 0xa825e1c2cf192d 0xb6c15142a185b6 0xa9616d82a48547) (w 0x1a7214fc2db053d 0x56c631469d85b6 0x28be0c08a2e97e7 0x2ffa432c18510c9)) (q (w 0xa0c63d4bff83be 0x248616d8920983f 0xf1a0fec16b03f9 0xb6c19743c785b6) (w 0x2f160c08bc4865f 0x18da604c17f1811 0x3c03446379246 0x108e2af842280d3)))))) (q (q (q (q (q (w 0x2f9a4f4c4f313d1 0x60460f4be785b6 0x168627d85a0983f 0x5c2034c0f700d1) (w 0x1eca07bc0e101be 0x318e17887c7142e 0x31ee365843b0d75 0x2a4a0f1c1e315c5)) (q (w 0x135c4064c97821e 0x331e17e851c998b 0x33263ce843f0e0d 0x203c40982a90bed) (w 0xc843fe4ccb9022 0x333e1f98a13199b 0xdea47ac8f50f65 0x5bc58c4cd183ce))) (q (q (w 0x62c003800d0022 0x33560ca88ee99a7 0x22b266bc21702e5 0x10043cf4cd98342) (w 0x286c586479b8f36 0x41044a1b83a2 0x684489860a8003 0x31c663887ee8413)) (q (w 0x336e40584fb0fa9 0x1fd22d5c4f30b55 0x7d266ec8130802 0x6041e54cdf838e) (w 0x2c7e58f81f08797 0x167c4118401181d 0x1e6e3cd87aa9047 0x20b2670c43b1005)))) (q (q (q (w 0x1ec5664ce389e6 0x7d40f0834880f7 0xacc13181ee99cb 0x33a60ac86e299cf) (w 0x1d4621c87510589 0x19ba0d4c1a914a5 0x215a675c2b1059a 0x7243374ced8876)) (q (w 0x85c0b8466f99d6 0x191a675c2b1055e 0x27f2677c1210236 0x5840994cf18876) (w 0x74410b82b299e7 0x193442684fe99eb 0x33aa27fc505110e 0x252c07e4505859e))) (q (q (w 0x20436a48878202 0xf2411488be9297 0x26b46308091075a 0x43c0658c6d05da) (w 0x217c2fe82b90876 0x32e16d888b0a66 0x1942114c23305d9 0x1f7a119c1210246)) (q (w 0x5b428b43c98642 0x85c0d4465182d6 0x18b61dc862c8353 0x284c1f983c91055) (w 0x33de13d898e8793 0x25a642f85fd12d1 0x9a253eca7d19d5 0x2c44784947928e))))) (q (q (q (q (w 0x23c611f8aa28163 0x33ba551c1590d71 0x191a675c12302ae 0x73c1594cf982ae) (w 0x33f60418acc99f7 0xa4a172c2e50af5 0x5cc5e4826b01b6 0x2f260be817902de)) (q (w 0x1fd267fc27117cd 0x2f5638787ef17aa 0x2b0a680c18d15cd 0x340e17f82fd0026) (w 0x341637181530e0d 0x290a1b1c37906c5 0x54c3884a4385b6 0xa6c49a4d078dda))) (q (q (w 0x14cc35084c516ba 0x304c445885f12e2 0x1bda14dc4d705b6 0x57436144c582b2) (w 0xb6c62c8be49827 0xc2c186845098b3 0x2a8e55186cc88a3 0x34263ff84f90fa5)) (q (w 0xa6a5ebc26d17ad 0x2dfc0ba429b86b2 0x13c427a87dc9a17 0xaf40878c589a1b) (w 0x14b418c8a50857b 0x199c2d489910982 0xea435086a711fa 0x14b61ac893509ae)))) (q (q (q (w 0x256a353c3a90fa5 0x1314406495b86b2 0x294627a87d4898b 0x1c4235bc30b0d6d) (w 0x272464c4c5982ae 0x15f43f14d0f935a 0x8540e1869e8afb 0x289e3978a269a23)) (q (w 0xaba012c02503ed 0x1e1c688c2b11a22 0x68c54b4d13944e 0x1c964498724952f) (w 0x2a6268ac1c303d5 0x5c41564a998332 0x1cbc5138893023a 0x289e1d4839a823b))) (q (q (w 0x992662ccc51025 0x345e10c8be9033a 0x5c268cc63d0b05 0x34761598d1b839e) (w 0x347e17682b51619 0x129c352c2730d49 0x32643ea4d218c02 0x32de5e68cb69933)) (q (w 0x348e533805d1109 0x297a692c4a50d01 0x13e44194d27859a 0xbfc6634d298fc2) (w 0x2f660198bd8998f 0x3092015c02b0355 0x22e45374d2b80ea 0xd6460d87ee9a5b)))))))) (q (q (q (q (q (q (q (w 0x34be1ac878c9837 0x4d2698c0751279 0x9141454d3380ca 0x9b4305801a9a6b) (w 0x2de42b8460b85da 0x71c23a4b7984fe 0x34de54b81f11632 0x3456165806d1a29)) (q (w 0x8a269cc54d1659 0x8a661885a50a16 0x18e226fc40109bd 0x222618c0d901aa) (w 0x48c54441318262 0x2ec60058bb09513 0x34ee03281190269 0x892021c34d0085))) (q (q (w 0xe6a11ec23d0146 0xd361d4846311fe 0x308247fc50b05d9 0x85c0b74d3d8762) (w 0x34fe1348267033e 0x3506315863d0855 0x99a6a1c8d707e5 0x6842514d458506)) (q (w 0x35260d182129a8f 0x263a6a5c19f0425 0xee4170498f8a52 0x353e13e82669a9b) (w 0x232412d8b2307e9 0xee45794b239162 0x18c450b4af38762 0x354e1dc84309aa3)))) (q (q (q (w 0x15c46aac2410b15 0x16742b84d578a9a 0x292c2cf4d598a9a 0x30bc0804d5b8046) (w 0xde61bc83649abb 0x2ef600680071779 0x357e144828715c5 0x16526b0c2030549)) (q (w 0x317c3574d638092 0x19be091866e9acb 0x1c4a6b3c3b907e9 0x20326b4c79f0d66) (w 0xddc0304d6b89ee 0xa444604377899a 0xa0c0ca8c229adb 0x1abc19e849a9adf))) (q (q (w 0xaf621f82bc8d5f 0x22b46248b850939 0x35ce6b685169ae3 0x35d6686846f1081) (w 0x15ea6bbc43f17c5 0x306c1cc4d7993da 0x2b9657285829837 0x8ec2904d7b8772)) (q (w 0x71c4a44d7d8492 0x36060ab87e69aff 0x22924cac99513ed 0x53c5f980d9123e) (w 0x1bac07c811b0102 0x360438787e702b2 0x360636481510046 0xa326c1c43908bd))))) (q (q (q (q (w 0x32526c2c56b048a 0xfdc4354c958596 0x229463880b9020e 0x6b40cc81d1039e) (w 0x7dc0fa8c29073e 0x5840aa8d81011e 0x3e4010803b0fce 0x53a638c0f90102)) (q (w 0x2043978bf30b82 0x32540b0811b01f2 0x2ee22e0c02118e2 0xb345a6472f8482) (w 0x2ee626a84d70fea 0x2ee43fa8b5b0b3d 0xcb25dcc4d509ae 0x34d42b9402d805a))) (q (q (w 0x25c44fb4c718ada 0xab40dd84c3164e 0x2ee461f8465042a 0x604558846f0fde) (w 0x29b40f84d358042 0x125c4fb801b12e2 0x2ee469a872f164e 0x119461f846f0fde)) (q (w 0x1cbe01081811562 0x15ec137844b0a71 0x181435089bd17aa 0x1c3c3fa859310be) (w 0x167c64a8bb9059a 0x14246c087390fd2 0x1fbc27882b50ab2 0x130c0dd8ab28897)))) (q (q (q (w 0x13c426b89f712e2 0xcfc01681f68a73 0x119429c87f5120a 0x12cc5b181991532) (w 0xdea016c7ef0896 0x11bc17581d11afe 0x843c08b27005a 0x135c6bc402d8e5e)) (q (w 0xb601687648897 0x29b63fa853f1659 0x119453685390035 0x6c62b8b630fde) (w 0x14e60168b2702fe 0x34445fd81c300ad 0xb429c859f0eca 0x843f587b50e5e))) (q (q (w 0x360415a8c36805b 0x1fbc27885930c0a 0x2a5c08e4057805a 0x26f400d86c90e1e) (w 0x846c087b511a2 0x164c3028057005a 0x1fd459387ef09e2 0x29c0508b1280af)) (q (w 0xec0b888670c46 0x2cb42cf8a970a4e 0x70c0e786c91956 0x1fbc27887b50036) (w 0xbb468f8879056a 0x27ec302864916ea 0x1f9c1d4859310be 0x1fcc6c087b50fa2)))))) (q (q (q (q (q (w 0x23443b287ef09e2 0xb40108057164e 0x15e05783c4805b 0x329c157852507b6) (w 0x21bc50d43db842a 0x2acc2cf453983ce 0x1d940e888f90a72 0x84016846f07b6)) (q (w 0x180462e86a4805b 0x2c9c46884a71a3e 0x7441bd8af90fe6 0x843c08d810f6a) (w 0x180601687ed09e6 0x8a44d6891b10d1 0x16a42c9860513b6 0x13cc42f86a113ee))) (q (q (w 0x1ce43f485590fce 0x135c2848d810f66 0x344c3644623964e 0x26f415582a70e1e) (w 0x188c46885571a3e 0x1ed459385930c0a 0x13cc01087eb1b02 0x18043f787ed0fea)) (q (w 0xb401083db02fe 0x2c8465c81f08c47 0x14fc47b8b2d054e 0x149c59646a582fe) (w 0x21341768561056a 0x129c2c988c10c0a 0x2c9c35287f311a2 0x36040bf86010c46)))) (q (q (q (w 0x8401687ed09e6 0x7d401581f08ac3 0x15842cf81c30057 0x1586016802107b6) (w 0x4243f2843f17c9 0x74458682b5150a 0x19844fb46018f6a 0x1c3a248c4f30922)) (q (w 0x14645428601023e 0x124425387f31466 0x63423287ed09e6 0x47e33a81d103e2) (w 0x23443f98d211a3d 0x1ed408f87f51972 0x1fb427987811b02 0x7c40cb81ad031a))) (q (q (w 0x158433a81d10056 0x55208fc02d0042 0x7440fa811f028a 0xb401085610cea) (w 0x124651d85d2823f 0x27f2206c40d08c1 0x36043e887e50872 0x18060e88d1e8ac3)) (q (w 0x36041fb89f10fcd 0x1d9408f87f08c47 0x1a960e881f4823f 0x1cbe59384f510bd) (w 0x21e63f784f110bd 0x217a397c72f0fa1 0x273c2cf48f998aa 0xdec23989af0ae2))))) (q (q (q (q (w 0x133c24b857286f7 0x29340f381f10056 0x7441bd818502fe 0x234413680210eca) (w 0xdee3c082710dd6 0x135c2b8852705c9 0x2344136837b0fde 0x14243fa872f0d42)) (q (w 0x188c3e842e5823e 0x1cbc32482e506f7 0x21c44d787ec85cb 0x19cc166883b1ab6) (w 0x27bc26a85a50b1a 0x118c20a833b0662 0x110c22387d10752 0x1ce43f480210866))) (q (q (w 0x9cc5938d810f66 0xdec2ba867704de 0x47c397864905ca 0x23443c082710dd6) (w 0xb944fe87d085cb 0x1cbc3248d810fce 0x170436442e58e1e 0x1e0413886eb05ca)) (q (w 0x9540e8893885cb 0x169a198c5e510f2 0x5dc27888c10456 0x17f417686010fde) (w 0x1fa409382cf0662 0xa546c087b50e72 0xedc30644158aea 0x3184230842d075a)))) (q (q (q (w 0x1f9c2c1863d0876 0x7ec15781090fca 0x13c446088b104aa 0xad415f87ef13b2) (w 0x17f432482ed0c02 0x1ecc3da87390fd2 0xb9420a870f1b02 0x1e043b28b27023e)) (q (w 0x2acc48b411f8042 0x167c43c81d110be 0x47c19882cd0592 0x2c9c01087650f02) (w 0x23e42fe411f85ca 0xcc66c087b50c02 0x21e432485610fcd 0xb9408f87f50662))) (q (q (w 0x47e0108765164e 0x1f443f28cf10fcd 0x11245ea42e59b02 0x7ca198c70f0fea) (w 0x26bc3f887ed08ce 0xb241bd859f0ba6 0x1f9c1988575059a 0x1bac364868f0b82)) (q (w 0x9cc13782510b4a 0xbb413688d104e2 0x1ce43f48021056a 0x12ec08f87811b02) (w 0xa4435086490bfa 0x9462788b271182 0x1fc423383d30fd9 0x118220ac4bb08ea))))))) (q (q (q (q (q (q (w 0x13542c684330a06 0x360452681bb0986 0x13c459389f712e2 0x61469c44438042) (w 0x1d9420a8442888f 0x12ec223811f031a 0x14342f483c4882b 0xb429f86750a3a)) (q (w 0x8425d837b082a 0x314c1d58868805b 0xafc4ec85a50c1a 0x13fc176840b081e) (w 0x1ce43f487f311a2 0xafe5938d810f66 0x118a1bdc40d1319 0xafa1d6c3ad0822))) (q (q (w 0x19242fe84f1005a 0x2040a7402d84a2 0x31408d815d04a3 0xbb40bb822b13c2) (w 0x1c3c2e086eb04e2 0x360439c87e9005a 0x843b282950f02 0x15d42fe84f1164e)) (q (w 0xeb4114402d8d92 0x1bac13888ff06f6 0xcc426b86c90b82 0x1ce43f4802d0fea) (w 0x2c9c3c08d810f66 0x19242fe84f10976 0x13c442f87e70d42 0x23bc3f7402d964e)))) (q (q (q (w 0x1d9408f818d005a 0x35240fb40218042 0x47e312888a805b 0x17a410a8b2b0a41) (w 0x13e41ac899482ef 0x15e1ec80568453 0xafe15681d10ce9 0xcc616582c71601)) (q (w 0x1de21bdc9ed0afd 0x184a1d6c2db02aa 0xc72205c3f907fe 0xe8c309431d823e) (w 0xbc56043a3874e 0x284a1d3c881150a 0x1036201846311ae 0x1e12207c4f513f5))) (q (q (w 0xaec1bd44118752 0x105635883ee86f7 0x3502221c46f1559 0x2482224ca170772) (w 0x19c400a44c38406 0x654132821716fe 0x158606f8a528a1b 0x7dc0e78085002a)) (q (w 0x14360ca850d1642 0x169e5f388c51485 0x2d5a053c0a70d45 0x46c15845c182c2) (w 0x37435e4623859e 0x19ce56b87f68ce3 0x2c22351c2cf0f81 0x9f465746bd83aa))))) (q (q (q (q (w 0xea442c472f8502 0x4b609681308e73 0x4c610b8b471229 0x98c09881f7095d) (w 0x12be49783768263 0x1f743ed862d0fa1 0x202a3c0c7d30fbe 0x268c3fb47ef9232)) (q (w 0x100c35c483b8fce 0x21e62d1840a8d73 0x152462c3211acd 0x72c268405586fa) (w 0x4c6070813091a3 0x23e636f8a710ed1 0x1da41d481590819 0x1b7c3b987650ece))) (q (q (w 0x86406d80c50ec6 0x73c04181ee91ff 0x4c6098826311fe 0x1b320f7c1591975) (w 0x2f8431b48ff95f6 0x86434f828304d2 0x133a31bc131041a 0x8446a7491783a2)) (q (w 0x246e6a1845e9233 0x2b8a497c3a916ed 0xf4a49cc1ad1276 0x82400d49958342) (w 0x27ee06783f293b7 0x42408d8b970e05 0x22023aec2db0eba 0xb6c3614a6d9a96)))) (q (q (q (w 0x4845678ad294e3 0x2ba416d87990f62 0x24ec6004ab18ec6 0x2ac455d8b451a7e) (w 0x1e643d88ae90ec6 0x25943b14ab185b6 0x84c5bf4ab19562 0x2ac400188eb1583)) (q (w 0x2ac616d87990ec6 0x23ac16d8acb0f31 0x2ac407080df0e6e 0x73c55f876315d2) (w 0x38406f87370246 0x1d8c57487991562 0x65458f476385b6 0x7ec57948eb9602))) (q (q (w 0x2b2e09882689563 0xce01980311331 0x24e4471cbcd11c5 0x6b410c899b03be) (w 0xbf44d449398482 0x29c574c17102ea 0x24e45334af9910a 0x24e610c826704d6)) (q (w 0x13b457dc1851651 0x34ac5c244ed965e 0x2c36200845e9613 0xa0c565cacb04c9) (w 0x348c57c419b8336 0x29de53b81d895f3 0x2b8a0f1c48303c5 0x48c67748e391c6)))))) (q (q (q (q (q (w 0x2c9e29f851c9627 0x300a1b0c3611805 0x9f406b465f8cbe 0x3e0078bb081af) (w 0x1d8a594c15d1a75 0x140d4461f8c3e 0x1ace16d86b28353 0x28e229cc539122d)) (q (w 0x218c601491798be 0xf9646f83e490c7 0x1d8a342c6850ec5 0x271c3b149dd93ba) (w 0x289e27a8a26938f 0x2ef2357cc5f0d5d 0x13d41a6418b8316 0xdee16d837a869b))) (q (q (w 0x1d8a274c4ed09d1 0x13e414d44ed94fe 0xc7627c831c8537 0x33921e0cc190781) (w 0x55c0654a3982fe 0x131e27c84c68197 0x112a506cd171419 0x9fc2ea444b89e2)) (q (w 0x29fe2788b808bab 0x5d2296c4390a59 0x2c0a5abc6751606 0x12cc33a4b03810a) (w 0xb341648bcc9703 0x162c1c28b4c9763 0x12cc2588bb1062e 0x2ec42c54bb98a7e)))) (q (q (q (w 0x2f560878712977b 0x306c1cd8ccd0fc9 0x2e945d3800c9837 0x30fe2078712986f) (w 0x1c4a629c1cb1559 0x204c3cf87f7057a 0x317620189a698ab 0x100c65984390dd9)) (q (w 0x1e7a64ac46308c2 0x258c3524cbb99d2 0x3396478869e999b 0x155a666cccd1551) (w 0x14e459f8443183a 0x11bc61b8cd9038e 0x30761d8842c8887 0x7d2277c4ef00c1))) (q (q (w 0x79409b496392c6 0x1b8c13d87aa83cb 0x33a6167811c99b3 0x33be1668bbb0b19) (w 0x22b2678c6ab03e9 0x71c0154d13836a 0x1332690cc371a2f 0x2ab21bec38906fa)) (q (w 0x3314114438992c6 0x258e3fb87d5101a 0x1a7a695c43914fd 0x23dc06385f103ce) (w 0x2e7e5cf801a9a6b 0x204242cc27b10b1 0x17c269dc7e1081e 0x1b320f3c0c703ce))))) (q (q (q (q (w 0x104c4d345f180be 0x1b32209c7d30fc6 0xe726a0c8ff10d6 0x1f8a534c4c714d2) (w 0x17f46b44d438872 0x151c41c4d4b90be 0x42460e4d5b8a86 0x960138024983b)) (q (w 0x243c38382c30f59 0x2d7e2a38b5e921f 0x134a6a1cd430fa5 0xa926b3c4cd03c6) (w 0xee410184311172 0x145c0fd88d29173 0x35e6284846508e6 0xfd22cbc3a90b2d))) (q (q (w 0x54c6b44d7f920e 0x1b326c3c7130dde 0x24b45a64927924e 0x283c01b4d8989c6) (w 0x189430e4d8b8a86 0xd3e1a781029b1b 0xd606c80850069 0x363e05780ad1141)) (q (w 0x36464f888d713d5 0x76669181d91109 0x4dc15783e70181 0x27b64f689348183) (w 0x1fe03f80390c29 0xfd2113c0a9044d 0x3b61dc8a1701da 0x1e9a6c9c6010035)))) (q (q (q (w 0x34645ae4d9589e2 0x365e1ac83989a33 0x3666190846713d1 0x8546558c870559) (w 0x90c07f4c878592 0x16c1bc4d9b820a 0x367627a87d280b7 0x26926cfc37909a1)) (q (w 0x1b9c6c94da18a7e 0x369627a86e89b47 0x27a26d3c4f50f31 0x36a646083211302) (w 0x306a6d5c2710dd9 0x242c00d4dad823e 0x36c66d08cb69b5f 0x1f443e98d7b0fbd))) (q (q (w 0x200c67b86ec9b67 0xcc1964cf78fca 0x288c0da84a08067 0x21d438c4db5833a) (w 0x9146aa4db78e3e 0x43c15c83c69aab 0x5444a5814e9b73 0x31ee63d89ac9b77)) (q (w 0x134a6decbf9109d 0x134e0e882ff05f6 0x166403b46018c02 0xe644c8801d0b33) (w 0x434085864911fa 0xd6427c867908c2 0x42e0688200803b 0x4361b483710981))))))))) (q (q (q (q (q (q (q (q (w 0x368460c8241196d 0xf32100c0c70ba6 0x1a542b84369889a 0x1b640ab86ee86e3) (w 0x5640a987128733 0x119c3d243cd8732 0x2d3c3c646798f4e 0x3066200886a969f)) (q (w 0x2a1265bc02b01f1 0x79c1004dbf9126 0x14fc2488aa68403 0x28c60db8a308923) (w 0x2b7a6e0c0b901fd 0x2d8418b4dc38a52 0x10e426f4a9d953a 0x2d8601c8ca489bf))) (q (q (w 0x3392652c3d701fd 0x2f1c3f44ce5918e 0x11f423b87f9103a 0x2f1e04c80008fd3) (w 0x6d45e74dc5845a 0x371e240826904d6 0x2e526e4c63107e1 0xf746524b95800a)) (q (w 0x162c53082d487bb 0x2bc0558938994b 0x372e10c89a918ca 0x25426e6c1cd07e9) (w 0x13d44a84dcf89e6 0x2bac0d18c389ba3 0x30e6689849c95d7 0x191a689c4010b55)))) (q (q (q (w 0x2e526e9c0df01c2 0x334426740dd81ba 0x15fc4518460899f 0x1482280c4fd0a02) (w 0x202a2c2c9530b0a 0x10fc2d748a3996a 0x1dc43818911172b 0x50c0164cb58aea)) (q (w 0x55442a802d828a 0x3846854cd1911e 0x342e0d08475175a 0x1e9c487852d18a9) (w 0xb6c23a8d0b1332 0x6842ba87630b22 0x11bc47787a88a5b 0x334416d81a10a5a))) (q (q (w 0x48c0ff87008a5b 0x2664070889915f2 0x19aa685c8910432 0x1c040dd82491a7a) (w 0x164469181231336 0x34f63b183590432 0x34f448a81210e49 0x11bc3b88d0b034a)) (q (w 0x1c0c4488773087e 0x15d417f84650a5a 0x372c3b9452d99a2 0x14b44ca87259122) (w 0x314c6e3452d99a2 0x2c6465a80030062 0x22443b184a3093a 0x14b44ca87650772))))) (q (q (q (q (w 0xee42d787708063 0x2444381843f0eca 0x4844534cb58aea 0x32d4453ca89122a) (w 0x224401881a504ba 0x1d8c2ba852d132a 0x2f2e44c8bca8063 0x1af40ea8949179d)) (q (w 0x6740d28bcb1512 0x2f6458c476d8eda 0x1db465a49498946 0x22443b180311292) (w 0x279a018c52d132a 0x1af4344892d0a66 0x6940fd8bcb0a2e 0x1db6134826717c2))) (q (q (w 0x22440d2825d114d 0x13544688be8914f 0x263c2bf83510eea 0x14cc34986a10856) (w 0x7ec28b86891262 0x3ec36f88a704d6 0x11fc232876d04da 0x11d4381843f1222)) (q (w 0xc444887650772 0x1db629685750a12 0x1db444c81311511 0x142401884751122) (w 0x30f40f841318a5a 0x24c4349898f0f56 0x8c37183b91af2 0x211407d826d05b6)))) (q (q (q (w 0x1db628484750d36 0x2204529808502e9 0x1a6c57888450eda 0xbfc23a81310342) (w 0xc629685090062 0x5140a18d4903f1 0x270c2d7413183a2 0x14b44f982c3087e)) (q (w 0x55442a81310f1a 0x1d8c01882dd111e 0x126c5038c708063 0x5540ae8b248263) (w 0x16be018888f0a5b 0x5ca3b6c4751329 0x33d434d8881010a 0x2e1c07b4173950a))) (q (q (w 0x5cc3b689991336 0x5ce0d089130236 0xe5a453cb3b02e9 0x166c2e183230746) (w 0x18942998b5d022a 0x131c1d983bb0cda 0x20c48681bb1396 0x265423288a7008a)) (q (w 0x1e9c3b68359175a 0x1cac0d087630b22 0x8c16d87950f42 0x234623789948747) (w 0x166c19180cd07e9 0x14cc215842d06b6 0x35e404986890c62 0x24741dc884502ea)))))) (q (q (q (q (q (w 0x1b8c46887a9132a 0xe8c34d8af101f6 0x5cc39587950046 0x1d8c16d81a11226) (w 0xd6c2cd4093824e 0x22dc4ea80c9019a 0x1c921d1c3b910ae 0x5641d1877308de)) (q (w 0xb6c3b2876911f2 0x1b7c391875f0ec6 0x22ac0ac845e8b37 0x131c336876911f2) (w 0x266c39281bb08ca 0x3e436f87630a12 0x19b63b888910236 0x5643b488f9116d))) (q (q (w 0x1b7c3b283b90ed2 0x19b43b9876306b2 0x3e4093859b0ee2 0x23e41d140938126) (w 0x1d7c3b182db0ed2 0x166e3b286df0e46 0x24e2d780930061 0x10e43b481730f3d)) (q (w 0xb6c01885af0126 0x46408b8b428063 0x2b3c396409385b6 0x37c609814e82e7) (w 0x2ccc04982db02e6 0x246a0b9c88f05b6 0x31406d8cbb197e 0x1e7c21c8c13029e)))) (q (q (q (w 0x5cc04180230642 0xb6c3d2888f0126 0x84a049c0310ec6 0xc15981f904c6) (w 0x46c0b9c1cf0106 0xe8e20183a28b5f 0x372c21c81590c72 0x2bb40b285fb0e86)) (q (w 0x37c0708845167a 0x1da336c76305b6 0x12c00c840b0b6a 0x187c224866b0742) (w 0xd642338a5716ce 0x16442fd860f0caa 0x16d61dc87630642 0x294c30fcc4d0565))) (q (q (w 0x10e42da466b842e 0x19ac45286390e86 0x24e42398aa91682 0x49c01885af0cda) (w 0x24a2dac0930236 0x19ac308452d8a5a 0x46c093866d1682 0x16d401880930b5e)) (q (w 0xb0c5ca40938a5a 0x67c555452d8ec6 0xee429645af84d6 0x2aa46e586550c72) (w 0x38406f884515da 0x73c0918ce68a5b 0x14b46e945b58106 0x10aa296c0930b6a))))) (q (q (q (q (w 0xee41ac86890a66 0x229431c86550c5a 0x16d60fd82170c22 0x1c04157818917fd) (w 0x11cc55485b50566 0x16ba335c7631272 0x5d44cc8aa90b6a 0x1d8c33581211556)) (q (w 0x14b42ba80930062 0x2c1c2d745b5887e 0x16d2335c085033e 0x48c0b945b59682) (w 0x3ec660844882e7 0xd6469f82a90e26 0x11cc38e8aa90e36 0xc8438581731272))) (q (q (w 0x1d8c38c85750e1e 0x12c2988bc68cdb 0x131c1fa85110a2e 0x25c44648291073a) (w 0x10c4320863f115e 0x1c6c1dc835908ce 0x2144cc8a6d0e3a 0x4245898017033e)) (q (w 0x1c2438783210cda 0x5cc2da87190dfe 0x1d8c2c882db0a5a 0x14b6049803105ba) (w 0x14c6296813f02a9 0x1c046518c291125 0x15d40a283db168a 0xb743c4877d02aa)))) (q (q (q (w 0x5145a289d30cea 0x17e22dac1550aea 0x22dc2eb85270b8a 0x270c01088f31376) (w 0xb743c780310f16 0x1e345a7876306b2 0x16d43c784731552 0x54416e80310a62)) (q (w 0x14b44f9843f02aa 0x20c56045318126 0x247a001c5310006 0x23ca298c1550282) (w 0x24d435488ab13fa 0x1e3416181510ec6 0x4f40a08531074e 0x1df44f9843f0006))) (q (q (w 0x24c16e852d02aa 0x22ac4fe879e8007 0x33243b189350d52 0x15d4001890f05b6) (w 0x2eda09ec1510126 0x1eac13f8ba100f6 0x2aec4a686e310b2 0x29c40408cdf02be)) (q (w 0x1e943b1879f0752 0x1e5c3d1888f0062 0xc09e87a702a2 0x71c4a6413d85b6) (w 0xd4455d84d10cfe 0xd3430e87a700ea 0x1c1c4ef84d509ae 0x27ac1d888fd121e))))))) (q (q (q (q (q (q (w 0x192446589cd0f52 0x24c6648d0508be 0xc43d280230642 0x15d416d8cbf0ec6) (w 0x1ce20a0c003111e 0x1e940a087ab19b2 0x24c68287630062 0x50616d80030dc6)) (q (w 0x232409480e707e9 0x10b4322863f0b92 0x1e7a073c3b91206 0x50616d80030282) (w 0x1e5c43f8bb3176d 0x223c06d80fb05b6 0x2da411e887a874f 0x36c011890307ee))) (q (q (w 0x53a11ec2db0f52 0xe9c11e81091666 0x8c190814101b6 0x1e944478cc9027a) (w 0x1d8c16d80930006 0xca401480038062 0x75407b40298006 0x1c944cd89390cea)) (q (w 0x22443b08afd0ee6 0x117c46b89cc8127 0x24c3b2876911f2 0x10fc018876f0ec6) (w 0x1c0c01486df02a6 0x1974647413d8006 0x11946bb818d0eca 0x1dcc39285d11332)))) (q (q (q (w 0xc43b787630b22 0x226408489110e06 0x15d4448813d0246 0x39a0a0c00315fa) (w 0x5043b287630642 0x1b7c0a9813d0212 0x1c0c488843f0052 0xc018876f0aea)) (q (w 0xc21c87688053 0x1da40ac859a81cf 0x3e404986df01ce 0x224401481270236) (w 0x1d2a001c0310006 0xa60b4816d098e 0x20343ea8c151a31 0x3140848dba8063))) (q (q (w 0x4f604081f481cf 0x5060e884cf1435 0x1e3c56787c914f9 0x10244ee416985ba) (w 0xc400423d84f6 0x3dc1354329906e 0x1e3c0e78195074f 0x2fac57182dd0ee6)) (q (w 0xabc15981df0652 0xb6c3d487c9103e 0x29f4042816883bf 0x1f2416e87730f1e) (w 0x1ea415382db0f52 0x18e20b4c1df05b6 0x2b2a153c0850106 0x85c0ca82a7143a))))) (q (q (q (q (w 0x178416e87730f1e 0x5a4158823b059a 0xca40ef82db0f52 0x18e41538ac682d3) (w 0xb7409187730f1e 0xb6c3d480ad0556 0x3842d740ad82d2 0x4843b9878f0c72)) (q (w 0xb6c3d482dd0246 0xfca056c0ad02d2 0x25420b4c3210802 0x9d412c41df84e2) (w 0x2c744e7856e8477 0x10244fd42a783a2 0x5fc0d88b1e8653 0x133e1428266887f))) (q (q (w 0x3184296c5a50815 0x203c3f8880113e2 0x192440e87c70e9e 0x20ac27980ad10be) (w 0x13cc1e3822b0fbe 0x20ac27989211056 0x13d4065880e8a63 0x200440e87c70e9e)) (q (w 0xe5a2dac7df0f52 0x10cc4d645c5884a 0xea41f6839a8b93 0x36c56845d1881e) (w 0x2b40ac840e8baf 0x2df437c880f0fbe 0xba429845e18fe2 0x45c1e386390346)))) (q (q (q (w 0x16d40a7871d0212 0x1a940dd8c310f52 0x57c0fa81f700f6 0x2043ef84f50bc2) (w 0x3112298c6d30ee6 0x10d44e445b582ae 0x11ac32b860d07f2 0x13640fa81bb098e)) (q (w 0xc6c24d84a513de 0xc744c8882b0632 0x25c429884751062 0x217c4fb8677115e) (w 0x1b4c04084f50752 0x1f7c40087f1101e 0x1dcc056881d0f8e 0x17e213805e815b))) (q (q (w 0x2642213c40109fd 0x10244b4446b823e 0xc37644d984f6 0x13e423545318dfa) (w 0xaec5eb8a4288d7 0x17e616789788bc3 0x96231cc1a11595 0x2fc46388955111a)) (q (w 0x53c06280df0dc2 0x1b740218523022e 0x6340d7802700ca 0x36940fb808f011a) (w 0x2a8c04081510732 0x10e1688450804f 0x2dba053c2c7014d 0x2b2291c3f718e2)))))) (q (q (q (q (q (w 0x45c0b8465d9636 0x2aec1a4466d8232 0xe6436e80e300ca 0x1b4e551808102a2) (w 0x21442918a130159 0x222c19e83470c62 0x29c03781db075e 0x36945fa81ab0692)) (q (w 0x28e40138ad70732 0x37c0a88bf1018a 0x1b4c00581f50dd6 0x9e3778aa30102) (w 0x6b437a8b8d04a5 0x1bac0138b850332 0x31455180810dd2 0x54436980df17e2))) (q (q (w 0x9e551808103ee 0x53c08c81170db9 0x2041cc8151004e 0x102c20a40279546) (w 0x1341a984a90b46 0x42c612861d0926 0x17b431286310cc2 0xc842c9888b13ee)) (q (w 0x67c0d186e10dea 0x32ec16d8c41031a 0x1b9436d814f0236 0x5441cc8da50de2) (w 0x20437486eb15ae 0x5c37781ef1546 0x9e013892b004e 0x42e22b83eb0859)))) (q (q (q (w 0x454234809d0a2d 0x102c39d85c30b9e 0x255c215835306b6 0x55c1ff83f908ae) (w 0x10dc39d41158772 0x171422e41ef886a 0x9e01386de867b 0xd1e21b83a108b9)) (q (w 0x2cb21ccc20312f5 0x121463a43a19412 0x149629280ac8a47 0x14922d1cd5b0159) (w 0x143e1d884650a1e 0x37222e1cc5f0f85 0x228405645c58762 0x20cc5ac88028da7))) (q (q (w 0x255c2bb8a4e8df3 0xc4fb89710982 0x2564056457786b2 0x5fc5b586ae8e17) (w 0x1abe03084ef184e 0xfba38ec32113d1 0x24f44274725839a 0x1d3e13689da8e73)) (q (w 0x21f23b0c46f1609 0x110c11f8325061a 0x12640cc846f174e 0x71c1c444998bba) (w 0x2e9c53984ee8ee7 0x12cc48b478f88de 0x2ed446382011a6a 0x3e414547a98a7e))))) (q (q (q (q (w 0x16242738b0f0922 0xbfc5e68bb1177a 0x33c01344e788fe 0x8640aa801a8f8f) (w 0x56401347c982a2 0x36442e814e8fbf 0x149c69547f182a2 0x331c3dc87c50f9e)) (q (w 0x20045c388929003 0x8640aa8b470fe2 0x5443e4821d0fbe 0x1a642508dac8f93) (w 0x3f408088ff036e 0x55405c8d0d0d8e 0x357c03a808103da 0x24e458b870111c6))) (q (q (w 0x4844ac874901aa 0x1c064728151000a 0x1c046328b4716ad 0x249a380c7c9170e) (w 0x1d242f48081058e 0x26c464681511542 0x17a63ef87010a86 0x17a62f480f90fbd)) (q (w 0xc3d647019806 0x1cb44bd87588f93 0x7ec0fa800f0376 0x20424484cf029e) (w 0x220c2eb80db10fe 0x1c042f48151050a 0x46400a47f18fbe 0x36c43f8b47029e)))) (q (q (q (w 0xa1444187f1124e 0x563ef870102a2 0x1b0c36b899f0535 0x17a436886c70d96) (w 0x125c03485728537 0xbc632816f0cea 0xa8c084814f01aa 0x9b417381fb1246)) (q (w 0x22c42d6825904b6 0x6340a888c10b26 0x7ec2878956805f 0x1e7412d8439098e) (w 0x25c43d687a70f32 0x23044fb802f1162 0x7d40c681bb1a1a 0x1f7c4478d0303ee))) (q (q (w 0xa6c04080150bd2 0x1194632402f8e02 0x1c140fd8bf3098e 0x1de43c1877f12f6) (w 0xbc0ab878d0f26 0x25c404081f50376 0xa6c4478d0d13ee 0x542f487010fbe)) (q (w 0xaa4085845c805f 0x941cf866d18b2 0x76c0f08087011a 0x3140a78109001e) (w 0x222c3248533005e 0x2040fa8d0d10be 0x54681829b111e 0x36040a885e90e02)))))))) (q (q (q (q (q (q (q (w 0xbe0e388c2802b 0x61449681cb1499 0x8c6e5802080d3 0x10f426e89f48537) (w 0x19b61638bcc89bb 0x1c063a388150d59 0x12b625685491371 0x8922a4c46f1b15)) (q (w 0x84405642258a12 0x85610a80ac8423 0x2b22a1c5430159 0x147c05645478a8e) (w 0x147628e80ac8a3f 0x2b2290c5210159 0x14242a9446f88de 0x155628485548aa7))) (q (q (w 0x2b223ac50908e9 0x142411145198a32 0x14fe29f80ac8447 0x2b21e1c5090785) (w 0x864056451b8a36 0x15062a080ac8433 0x2b210ec21d0159 0x236c056421b8436)) (q (w 0x11ce28484728fe3 0x2b2400c5091281 0x2664056480f9352 0x19fe33f80ac903b) (w 0x2b240fc87f0159 0x1d1405640e981d2 0x20ae284891c8e8b 0x2b2192c3250159)))) (q (q (q (w 0x2a54056483194b2 0x213e2848996906f 0xf0201bc0370159 0x142456443c18a12) (w 0x21662848b4a90a3 0x2b242ec8f70159 0x155c056467b8cf6 0xb7e16f80ac8aaf)) (q (w 0x2b243fcbdb0159 0x288c0564885910a 0x224e5e280ac911b 0x2b2450cb4d0159) (w 0x14242a843098612 0x231e61080ac8aa3 0x2b2468cc050159 0x2b0c05648db9362))) (q (q (w 0x1cce284873291c7 0x2b2472cbe50159 0x270405648f794be 0x24462848a6a9207) (w 0x2b248dca0f0159 0x174c05640c7818e 0x247663280ac8ba7 0x2b248fcbe30159)) (q (w 0x315c05642eb85d6 0x250663480ac9257 0x29324a4c50917f9 0x1a5405649558a12) (w 0xdce1b980ac8d2b 0x32224accca70159 0x328c05649798a12 0x264665580ac931f))))) (q (q (q (q (w 0x83a275c50909d5 0x1424665420f8a12 0x26664dc80ac932f 0x2b24d4c50918c5) (w 0x32e405644b5896a 0xf2e28483ca9363 0x2b21e4c5090791 0x348c056411d823a)) (q (w 0x26ee68880ac9373 0x2b24e0cc7f0159 0x340c05649cb9a4e 0xaf615e80ac939f) (w 0x2b24e9ca0d0159 0x2bdc056499b9336 0x277659380ac93b7 0x2b24efccc70159))) (q (q (w 0x142469b4905920a 0x262e284898a93cf 0x2b21edc3db0159 0x299c056417782ee) (w 0x27be6be80ac93d3 0x2b2274c50909d1 0x14243c049f3976a 0x27ee5dc80ac8f03)) (q (w 0x2b24fecae90159 0x2be405649399272 0x193e284864e940f 0x2bea504cc550159) (w 0x79c0564a0d8a12 0x283e6c780ac83cf 0x2b250dcc870159 0x33a40564a1d9b6a)))) (q (q (q (w 0x89e28482269447 0x2b2526cd890159 0x2d7c0564a579b62 0x297e6c580ac94b3) (w 0x2b2221c4430159 0x14246d941d983b2 0x29ae6d080ac94cf 0x2b2019c0330159)) (q (w 0x1244056436986d2 0x29c654e80ac8923 0x2b23b6c5090ed9 0x14243f445858b0a) (w 0x37628480dc8fd3 0x2b2100c2010159 0xdc40564a739b7e 0x29f66e580ac86e3))) (q (q (w 0x2b254acbad0159 0x14241d045dd8bba 0x298e53180ac8743 0x2b254ecc8d0159) (w 0x1d8405649199232 0x126624c80ac8ec3 0x2b23c7c78f0159 0x139c05647a98f52)) (q (w 0x17a62f480ac89cf 0x2b200ac0150159 0x14240344aab9aea 0xa6e14d80ac80d3) (w 0x2b2256c4ad0159 0x120424e40ad8a92 0x1e7a24ec69f179a 0x17bc455829f1456)))))) (q (q (q (q (q (w 0x214a284c5fd0c06 0x243c28482ed09d6 0x2a8c1858451156e 0x6ec0a28023065a) (w 0x14260e3852289d7 0x40c0d7815f0081 0x2a405180050202 0x28c1a7410384ba)) (q (w 0x32c42b982250206 0x71c6404103850a 0xa045d2849f09c6 0x896551892704fa) (w 0xb6c3cf821314a5 0x27da1a7c0df000a 0x1f543f383210e2e 0x202c0c6834f0a93))) (q (q (w 0x336a301c1f70342 0x254234fc1f70342 0x5746a547178572 0x1b3451c893d02a2) (w 0x9fc008834f000a 0x7dc0ca826d050a 0x2732429c69f1012 0x23242b987f707ee)) (q (w 0x207c3ea88c10fce 0x1a7c30184a510a6 0xd3c0fb81a11016 0xcbc504434f92c2) (w 0x18f445d879f024e 0xc27a858311b2 0x1ad2197c8130fee 0x204a301ca810006)))) (q (q (q (w 0x204234fc7f70006 0x119c26346b599c2 0x243e34f899690a7 0x265e3c180030f25) (w 0x12ec3fb87ef0aed 0x1a76696869c8aef 0x273623a84970d35 0x87e10f8b8f1239)) (q (w 0x294e3fb84011005 0x1d9a55bc2290efd 0x1dde3bb801b0006 0x1f2616d87c90f39) (w 0x118255bcab70f19 0x1c7c21d8c9701de 0x1eac41087531022 0x235e46b8a1681df))) (q (q (w 0x2aee21d8401161a 0x2a2c3dfc4350f7d 0x18140ac898d10d6 0x18146c34a8b8b26) (w 0xadc3df4ac18b26 0x1efe4a8886b135a 0x26b2561c7df181d 0x2a2a563c79f1252)) (q (w 0x1b6437f87150e12 0x282c3cf47098876 0x1c5616d87630f4e 0x282e3cf840f0f31) (w 0x2a2e290852710cd 0x22da564c1571359 0x1e14352843b1a5e 0x21543c183b9028a))))) (q (q (q (q (w 0x5443b183f70042 0x1c1416d8779075a 0x2ba60e18a0c95a3 0x103c3bf4af18bc6) (w 0x1c1421d878295ef 0xfdc53d8ac895f3 0x1e143828ad115f2 0x7360e68a129593)) (q (w 0x1e12568c1991881 0x1e1257cc6e102b2 0x1945b84afb82ae 0x2260968089029e) (w 0x2040a789ff16e1 0x4bc0a485c093ff 0x204044884313fe 0x1df44eb803d01f2))) (q (q (w 0x2bec38286c10f12 0x178a044c15115f2 0xec2dc8c3b18fa 0x18542f1412f8072) (w 0x17046aa8c788b83 0x27fc2dc81490f0e 0x54409780f90102 0x2bec38240898112)) (q (w 0x1b0457c8089025f 0xc5c1bf808c8113 0x1e2429085850a82 0x14821bfc9530efa) (w 0x1ec3c645859a9a 0x4cc1bf89c312ae 0x1945c384511656 0xeb42dc87291652)))) (q (q (q (w 0x1e0c21c877f02a2 0x2045f980890f26 0x2f407c87850d82 0x4242c2437f825e) (w 0x361411c8a7b1542 0x36407e80ff007e 0xeb405e837f0072 0x1e0c21c802102a2)) (q (w 0x2045f980890f26 0x4bc07c87850d82 0x3fe3558c088113 0x1fc0fb837f83ea) (w 0x1df43c480890316 0x1b040408bf302a2 0x1ca2044c12f01f2 0xec3c381f50d0e))) (q (q (w 0x1b040408bf30112 0x226097815101f2 0x27ca097c1fb0a41 0x22457c445188de) (w 0x1e4c15d89508113 0x22c2c7790112 0x11bc3c5422d845a 0x2a44279875b0282)) (q (w 0x50623781408b83 0x1e7a2f1c43910d1 0x26b2343c70702ae 0x1c7a394c7bd1212) (w 0x1ad64348c190d6a 0x1c5e38687170f31 0x7ca3adcbd50fed 0x1864346835f097e))))))) (q (q (q (q (q (w 0x9c405b85b70b76 0x8c404a83b704e6 0x10bc359836d008e 0x17f4095812914de) (w 0x17bc2e385330522 0xae415085f50be6 0x28f2023c203021e 0x12c4482409585a2)) (q (w 0x4a619f8ad8816f 0x27840e682030f39 0x7ce0ac8bbe8257 0xfd421583930fa9) (w 0x7cc20187f70772 0x17b431885330b26 0x36043e38cff0bd6 0x28843ea423185b6))) (q (q (w 0xfd4216842b0222 0x201c3a086310a66 0x6c258890a8543 0x359c686435f99b6) (w 0x149c288846506db 0x28a42b6899306a2 0x222c1af83190682 0xc5c1dc82a10d12)) (q (w 0x1ef440487f71962 0x100c2038b7507fa 0x8c404482db07ee 0x11342278d81004e) (w 0x294444542a18866 0x7cc0ac83418c62 0xa8601382db0542 0x45c0a780811805)))) (q (q (q (w 0x4640a7435f8e86 0x20ac1af8079076f 0x2a8c3ea83751016 0x31407581590fee) (w 0xb6c11880890542 0x360401381511976 0x141457e42318866 0x46c03e80790102)) (q (w 0x2a447440799546 0x2a9c5ba81f28543 0x55442c898b0682 0x31405482a101c2) (w 0x1f7c3de8079029e 0xb3c08d86a302a2 0x1e601382310c46 0xf320f9c081011d))) (q (q (w 0x2c54566407980f2 0x69e0be8181034e 0x8c640581570e31 0x1492150c6970201) (w 0x92c61780c3014a 0x149c09740a587ce 0x4be18682de8187 0x1e1443584110efd)) (q (w 0xd0653d808907ee 0x2b241d6815b0841 0x2a6c5978b6486bf 0x215408d86230746) (w 0xd7c51d80210dc2 0x1d8c4cb8779059e 0x2243bd872705b6 0x2b2409387890efa))))) (q (q (q (q (w 0xd061a087830f0a 0x145404882370a79 0x107a103c2070222 0xc2c56483ad02b6) (w 0x1e1457b83410622 0x1e621a0c3f70112 0xd7e0fd82030d46 0xb9c0dd8ab904a9)) (q (w 0x230445880710986 0x1c610185831176 0xe8e57a869b1a11 0xc6425185711059) (w 0x119424583f70aba 0x326c50983f50a4e 0x9b41d183b90c86 0x22c4148858317ce))) (q (q (w 0x6ec14f85f31176 0x80c0a680c503f2 0x4040a48c168747 0x2f451b854f0492) (w 0xc1c1d744118ae2 0x1fc046803d01fe 0x1b430a81f503ee 0x2e145f984110316)) (q (w 0x104607c85730102 0x3542aa80a50201 0xc4418386ab07ca 0x248c07c8497075e) (w 0x133a052c5710ae6 0xfa1f2c0db1aba 0x2892150c15f0542 0x3d61f380f50496)))) (q (q (q (w 0x78c55780a50119 0x25d40fa81f703c2 0x15cc5c289230316 0x41c01e80d907ca) (w 0x3e404082a101ea 0x1a1a052c15f0ae2 0x2241488c5915be 0x34344b188c110d2)) (q (w 0xaa4010839f095e 0x13340ed41e18c06 0x23402a805303d2 0x15604081bb03c2) (w 0x7863ea832f0e25 0x2abc24b805503e9 0x15c429385730102 0x2c644e6817480ab))) (q (q (w 0x92415780550782 0x150c11f8a370a9e 0x41c01e80a5030a 0x3540a480d901ea) (w 0x15cc2b883e50542 0x1560af80f90102 0x3592052c69f12c5 0xc0207ac30f0902)) (q (w 0x13d43e987350f5e 0x13d45bb41e989e2 0xa86010886903d2 0x13546008681181d) (w 0x298425284b307ee 0x2a9c2b785710b0e 0x61f 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1338782651207984607975840436797446),(1,8389353535),(3,1026919682631073927),(6,1026919682631073931),(7,11745321099),(8,1026919682631073939),(10,9298280538107340922913),(13,1425470),(14,17780392065163277254860618160043982877),(16,1491030),(17,1523798),(18,11745173639),(19,10200817688),(20,1630431714076123171),(21,1035927981598785704),(22,1040434330005151807),(23,1058472918307430573),(24,8633508622643940016154),(25,900829339431919730),(26,7305698874393506152583),(27,9187577556224219463794),(31,693638465322098830),(33,995406031252529309),(35,20605366686621113344972055492224614429),(42,9187451427392408723601),(43,14832787611),(45,14832722063),(47,100948885025056634167320590),(48,129758144512204),(52,8670879544584770527347),(56,3549773290370875249061261381738522),(60,1139532211961094177),(61,129204361502859),(63,52896887902251792209158279),(68,12214255649),(69,936844389535285384),(72,495428948319420442),(73,1035923582142529599),(74,1139547609687826589),(77,846853145309220565352855535686),(82,138554169360426),(83,842272646657925267),(86,1121525515335147634),(88,116010826260627),(91,9335174024612338540658),(95,75263491412736369298186390),(96,4969735103338358236095075157491864),(97,115456573587507),(99,1139547609687883890),(101,272377035367352240360762130461),(107,100617461899411),(110,6863013050369298194547),(115,9150373256467639918615),(116,1058461374576181362),(118,103367400738063147178860569),(119,614074480292085329592536662048),(122,15504023778),(123,873798944500670602),(124,1425561),(125,12416393279),(127,37886933117997793220721467914213015686),(129,42041886221535592520729387290466631795),(133,856683826994317094600625569815),(134,13355938164155175542861),(138,2268352318925252446934174509471077050160488613747318071323),(142,58639839069350577887559794),(143,22482370622),(148,127008157278374),(149,3772812945736953394523946923515926),(150,66800826086393288456257672),(151,1058473471284781170),(152,616564265785070701028329062551),(157,1040427732599685255),(158,11745443985),(160,9298217486068189880434),(170,102816552321087),(178,80273610948643),(180,103367622153040725921095702),(183,873790146729820294),(184,873792345753075846),(185,842273747377414207),(186,124804368777350),(187,9003006506854553919602),(188,873791246241448070),(189,873793445264703622),(190,873797843311214726),(197,8412526041763293757582),(200,161631833481222),(201,12987052816778924777545),(205,1121499123834757255),(211,71031550058814712512135302),(212,8486344547653704138899),(213,1035927981128999046),(223,2435231450148756340742),(224,87971266215951),(230,34760676007492755315474454),(235,8670987639222433071242),(236,70729097265501268822294642),(237,1053944578930204810),(238,1053944579064422538),(239,4058562952382038409241),(240,138550948626528),(241,130304208887976),(242,623988277582909994478114914452),(243,1139547609687761010),(244,284759760490704459970441306144),(247,117269494288334069109948482),(249,936844940499099784),(254,30225580726326077035724806),(255,103916131229862),(256,1139547609688113266),(259,506401641288477417215534848260999970512915),(260,127005942538415),(261,34458075469069042502090770),(263,623997043918442713819720876147),(264,100617462112370),(265,56523739179593322934091839),(266,102816485367922),(268,102816619585650),(269,100617327632498),(270,102816350888050),(271,4746544415961871449222586161053810),(272,12986944727088460570656),(273,819754100241612915),(274,626468691096424340784245981217),(275,837769598262763635),(276,3984978655114472964138),(278,2373205349243847972272472651284486),(280,126454307012641),(281,1116995522328051832),(285,93696215411453014768295958),(286,4464575984432314523670),(296,788217906056052881),(297,3800425643785434152982),(316,129204361732262),(327,136351858475160),(328,3449203),(333,15167537238),(335,1414163272303001642),(336,3691774916396927659373341348184096),(337,1414163272302936090),(338,1414162721943142426),(339,9187537022175688433839),(340,16912711773),(350,4612199489264155058205),(351,8486524694388450672815),(354,14020088509750865256508),(367,1058473471284674674),(368,4058698077415101939738),(370,23623024669),(373,9335174026812368273522),(384,1282437145588709876344517400990511179273355296),(385,14794739153262386675778),(388,138555109695602),(391,626472924513724970416416686112),(398,32342566113845914806902846),(402,134155586928754),(403,2089335797133284529419659522490378),(404,12618117929805699014681),(405,15436677319),(406,13423403142),(408,8412566580757211185309),(409,11678187553),(414,58492806411720046517302208087007551558),(416,119309226369078),(418,136903225057464),(419,12986944727089064566861),(420,50780788066544879878111366),(422,3579064710502268796942),(423,1121496924274450528),(431,9334759629665683824691),(432,851275993594962011),(433,15705284811),(434,13691871370),(436,1139527816330846322),(437,12322920488329584156742),(438,1017924578541109359),(439,67963555881682433734205539306254295058),(440,75264635300050911911919730),(441,9003029023752843591794),(442,34760417753075723381891134),(443,129758144512209),(444,14832722058),(445,563010433809350715),(446,129207784546445),(447,37886933117997793220721465713780441222),(448,9298226494914899878030),(452,129207784300714),(456,106389567740171478190645319),(460,4612203992861634912298),(464,76473708729631534552023155),(465,465535358177510462552007683921926402039863),(467,7158160957199126675594),(470,100066296062006),(475,720662262109552779),(479,11437787504121840328742),(481,14228807795),(482,14228807826),(483,495428948319354906),(484,103371643597288691664085014),(485,6863017558368448749683),(486,10470228001),(489,127008761045158),(493,124257364779122),(494,7859263322892843270280),(496,55616491367525793297227912),(497,122407096840672632358789126),(517,123314123386405015691821122),(518,284755528844462396549617623062),(519,436897547668668448),(520,5050884557255963549720423768989841),(521,623996738808953413256253784096),(522,465522895143708307142464802077541291606022),(526,74960964809927532383223956),(528,16644776088),(529,62476231120297846563851675032787419202),(531,4464548962834483445792),(543,1053970418393014441),(545,74962071826252134035554418),(547,1139547610627408053),(548,34760011924706101771714630),(549,563013732276879420),(552,1099007517198622834),(553,16980418716),(564,194620672491619),(565,3948013103325702045758),(566,194621209395299),(567,129208120270962),(568,1058448729185837225),(569,15436898419),(570,15705333875),(580,15705358447),(584,626472923923384135057493393522),(588,5030619483952530601935874364063858),(590,8523206508404574322854),(591,139101979648157),(597,1589839395724034140),(598,623996741871657937073822146674),(602,76473745587088684855001202),(603,128108541313192),(604,136355079848104),(609,4243246565351491977242),(610,128653061865505),(611,13355924648408021327914),(612,5111617863543559942883321326256160),(615,1121496924475826326),(617,129205704024239),(620,626464155263088733333204762649),(622,4612208496463409946686),(623,309521583886109006670890401854),(626,1058458625931321514),(627,5132066197616287397210596090118258),(628,8744810645413869043827),(629,12656157509982143886111067373794191669097169319877840984277042),(630,2332742054721546701964535277076506),(631,1135036313881903276),(639,4464548963384239259680),(640,4612185971318514483232),(644,9039963040448148496552),(645,1842040973782655010),(646,842273747377660048),(647,97863179329587),(649,1116992773615460380),(652,134705409581170),(653,134704335839346),(654,134155586912370),(655,134155586650226),(656,134154512908402),(657,134702188298408),(658,124258908258418),(661,13872496542212319518776),(662,247617327592114009811064356898),(664,138548666163224),(665,3514715),(666,1121498023584800846),(667,13724936103172250681428),(668,1058470169796796589),(669,13724936101522781667380),(670,13724936103172250435636),(671,139104933027954),(672,136905641074802),(673,136905640812658),(674,1135043453593067613),(675,139104664068210),(676,4058752127208639676454),(680,9335169523759611019379),(681,1117027411990839411),(683,9298276030114096889970),(687,206716307021912),(688,102816619479187),(699,569490201246384475357829546063),(702,138548934721597),(705,27918188606),(706,76169189644232667441856566),(711,6973711533059362496566),(713,28991930430),(714,14351864145614343323654),(715,3579060206902641614873),(716,2435123350013602775046),(717,430849077095623209724456206364),(718,139104060121269),(719,98967590600790),(720,284758551601733291994249576486),(721,1103481422830567538),(722,224856839192610),(723,37783174879837282938126358),(724,3481969),(725,544992185666748472),(726,3547451),(727,56524034377051842955886655),(728,3186959),(729,689133765914607694),(730,4058720595413104574493),(732,819741454247182390),(735,3547417),(736,9298001286343141744694),(737,15570853990),(738,1932160244524965910),(740,8153956329870852603936),(741,3689592037711708176390),(742,7674624745370176069774),(743,3187043),(744,6774597183747961920200900255866894),(745,1139547609419415666),(746,9335174024060367970472),(747,1040432681274695833),(748,487302628405056768855263910076631046242310),(749,3350823),(750,1058472917166243954),(751,846851936235817990384456908807),(752,940931153109909574209830871072),(753,37782990583552574814142496),(754,3383607),(756,76171514168215470156292129),(758,3547447),(760,1504281445681152014),(763,37783396492997435882717244),(764,1139531664554434669),(765,80273610948675),(768,96722736381154319212675104),(769,16912924735),(770,3547457),(771,1040432130579177622),(772,2028448957264014187361744988487686),(773,96722588838731324974399520),(774,14942313105852063088706),(775,80273610948709),(776,1035908187906162790),(777,15052993570294320398402),(779,921139219441970303187357958226),(781,12618009843415447429145),(782,12322888965331752706122),(783,463043378348817685419123589183),(785,139100771664029),(786,3514703),(787,3187027),(788,1067480117562171565),(790,111829881547431942942285874),(792,3514711),(795,76171514141193877023252652),(796,1040434330609311919),(797,109962371203209),(798,3416411),(801,13651113095329869389874),(803,702641815480746012),(807,6899902032168378056819),(808,203417369329699),(810,1053922586415644778),(812,262474119589653374185372729350),(813,626472924144776597936163848386),(814,1058472919313989746),(815,1139514621990125736),(816,3481959),(819,3383659),(820,3416427),(821,56524034363530048621830207),(822,8375673092609590755485),(823,9335079424828693086347),(824,824242854582894678),(825,10201284641),(826,15705358563),(828,8634112156672665083962),(829,76171477238698530483658866),(830,15704899695),(831,1121511768218574962),(833,1860111448459337810),(834,287236849531992826346637615142),(835,102265050841121),(840,122408203798455938494070850),(842,9003029023753044934770),(844,14564253830),(846,37782326473739374294351901),(849,139100771729565),(850,129205167054990),(851,6510297169),(853,571997214079711165617330774162),(854,2028466290842674116885172300431366),(855,5111781309412621811498251826897038),(856,2028466291749516060052333485178886),(858,614065411651234180101860474912),(859,14832705692),(860,684626314707804247),(862,129205234262155),(873,1139547609016713330),(878,684627416971264024),(892,614088986073710089791756288014),(896,4665206776114060220146751226658822),(900,3164432265190642468376741522423867),(901,842266599142613106),(906,579412157494863621074815803424),(907,56220806491670098129387552),(910,13208413748962376998991),(912,833266548525547670),(914,4058680060817569267774),(916,8486380526417171955744),(918,837749804301860922),(919,833266547921461338),(920,517249969341432039186687935647780430217282),(921,579425458482892567591250247694),(923,80273610948686),(924,564557181948496942549649506446),(925,14315123807345938333762),(927,80273610948698),(929,80273610948704),(930,124259646742642),(932,842261101517365390),(934,29319808829433623911571482),(935,127005874438201),(936,37783211944481459865616416),(938,13356510187279354781770),(940,1134987379708313724),(941,85768349900827),(942,3529523067207765513798879319416864),(944,1058472917770231922),(945,639039),(949,1026942225639629000),(950,1053969318680060019),(953,129207784300717),(955,2064558),(960,13651644583309428244530),(967,76171477279255117258129522),(973,136351924822074),(980,9335174024613009457266),(987,405370151052574772),(991,149740858762779298612461376186334285414432),(992,103366643826845),(995,684594975807381527),(996,16912957503),(1007,10201341985),(1012,24831221861),(1015,1053968764360220768),(1016,9187451427393482580082),(1024,9298280537014675341427),(1031,1017928977057505394),(1035,1035926881885814886),(1038,842273746773524594),(1039,101167351881842),(1041,1116991675178483801),(1045,1040433780785995891),(1048,1121515066753458290),(1051,124259378307186),(1053,4243192542499143303190),(1054,1504255607157899334),(1055,1504338623037259846),(1056,1884271),(1057,1026942225639678146),(1058,124806851911818),(1059,3383655),(1060,136354877743200),(1061,98967724851368),(1062,3449209),(1063,6863013045421294633075),(1064,6899902034917157068915),(1065,109412029908202684592807978),(1066,12215238719),(1067,284755528881373903497283764246),(1069,36574286124865180886564896),(1070,1139547610090455154),(1071,27716862014),(1072,4464607518977232977976),(1073,9335115446473114493019),(1074,9335169496821240537242),(1075,4464634543873532084280),(1076,4058720595962860388384),(1077,4058720593763837132832),(1078,36574064790957893465079846),(1079,1139539913509134509),(1080,4243233078742872473638),(1081,100617260703894),(1082,544999333499174974),(1083,4685796227187585439156907138277398),(1084,16617317561422626556905373725637033990),(1085,100617260572735),(1086,9150625517433353994438),(1087,842274297670066290),(1088,1058448728514674830),(1089,828762948495417479),(1090,846779546565165170),(1091,455612715245090992391564951686),(1092,75264635322574957228515506),(1093,28723494974),(1094,842274297670320242),(1095,12483739711),(1096,12483674175),(1097,623996741834566266351730892914),(1098,37783212003031553757659196),(1099,1040432681274720431),(1100,100616992120970),(1101,130304678666394),(1102,1139544860908806301),(1103,139104596893867),(1104,1139547610761625714),(1105,1035911484024758359),(1106,80273610948694),(1107,1022413333821800586),(1108,13688047119174080364604),(1109,3514721),(1110,1117019716348870822),(1111,3481935),(1112,3449143),(1113,37783211921947516931080224),(1114,3383643),(1115,29319845736440270149992480),(1116,284753715308100463677694885914),(1117,3416379),(1118,837755852756664378),(1119,30226244885683271100694562),(1120,28186624062),(1121,127005875364010),(1122,103367400792108542871592982),(1123,1098993770350174322),(1124,3449175),(1125,3383639),(1126,272373408220917990300324544582),(1127,96218878427275),(1128,1139547610493157490),(1129,1040432131183337622),(1130,136351656386614),(1131,13023919280029776404550),(1132,3416445),(1133,1121511768487010418),(1134,136351656443961),(1135,16980418748),(1136,12987052816778052313120),(1137,8338874179505261527154),(1138,3610578428918263237625680748838938),(1139,103366643826827),(1140,842267148361449568),(1141,70730573000523566361731244),(1142,102814740168794),(1143,129205167055014),(1144,139102986346675),(1145,12214599743),(1146,22951780374),(1147,8670816494190054449266),(1148,11678187609),(1149,127005875363982),(1150,3383631),(1151,1179729),(1152,2842967),(1153,1139534963089514610),(1154,1139547610493419634),(1155,2941271),(1156,15436636271),(1157,1044962120432017583),(1158,1040432130981970062),(1159,76171476923406969115246652),(1160,1135041810835865715),(1161,15503745190),(1162,95667310641286),(1163,127558852821209),(1164,824258247879999602),(1165,1121520564311597170),(1166,124256760512626),(1167,1032495794575179479632694444058),(1168,495428397959561242),(1169,16711983288),(1170,102816686727315),(1171,10470162465),(1172,102265051127866),(1173,9187537021625127215218),(1174,129206173802669),(1175,83569393999953),(1176,3383667),(1177,136351858475181),(1178,1711436585058926652),(1179,3039543),(1180,842273745968218226),(1181,102816753819802),(1182,102816082665614),(1183,1855517135364096032),(1184,6899911046513921441906),(1185,117570471157442691406618630),(1186,3416435),(1187,886420685468218481171663437894),(1188,12618608869996858376279),(1189,136351187067000),(1190,837768498281513018),(1191,13651153631026661179442),(1192,495430047898206240),(1193,851282596369686674),(1194,6936818044912748806259),(1195,3948017612972844769342),(1196,124257498996850),(1197,13356005718149586182223),(1198,136351656296505),(1199,16617195862012337906097615151594356742),(1200,11745222752),(1201,1135035755400773674),(1202,11745222734),(1203,1544801199554494520),(1204,626464155263088733882960773152),(1205,136352528539703),(1206,139102986403957),(1207,139100838338653),(1208,3481963),(1209,139104060407989),(1210,103915594293390),(1211,4161069071),(1212,9335169523759611011187),(1213,563010430520672298),(1214,1035929631336030378),(1215,1121523865060974759),(1216,3449191),(1217,1026942225236975816),(1218,100615380688935),(1219,136351858401432),(1220,109411845440759197577207819),(1222,4058720595963397259289),(1223,1026919682631073906),(1224,1139539361203134578),(1225,1121523865061089449),(1226,127008761110703),(1227,138550679429174),(1228,1099007517198532722),(1229,842273747041992818),(1230,139104060383445),(1231,138548129570909),(1232,284758853980834210783664201807),(1233,34760233285634986286137366),(1234,136905573990569),(1235,37782990583552575351013408),(1236,1540294300586934339),(1237,37783396492997435614281784),(1238,4058720595963397259296),(1239,1121523315305160857),(1240,9335174024060434964594),(1241,37782990583552574948458558),(1242,136903694680181),(1243,127007620407462),(1244,846779546564911218),(1245,68915708536074926610923634),(1246,11806479191216153165853),(1247,33249039104112804841963552),(1248,9335174026808475754610),(1250,10469892124),(1251,31133418919791601094230038),(1252,436899747296043070),(1253,9335110950026084720754),(1255,107214867447922),(1256,12765709902292852490266),(1257,75264155509046467114639474),(1258,29319845736440270149648410),(1259,9335079443521531822237),(1260,222108060123170),(1261,1139547610090733682),(1262,1139547610090717298),(1263,16376160370),(1264,4058562950183015301142),(1265,707149264204210315),(1266,272376128340896603614040604704),(1267,8523183987107499745395),(1268,846779546565034098),(1269,12618036865563303231567),(1270,4612181473216445268028),(1271,115461405974642),(1272,1585320401054588960),(1273,134155587002482),(1274,4612208496464550920254),(1275,28455059518),(1276,1855536378696818720),(1277,42041886263639155932326145372989120626),(1278,56524034345510701504708722),(1280,12654745687981574897686),(1281,1121523315976634537),(1282,11678113931),(1283,6936818045460558168178),(1284,9297996768449863204960),(1285,837717913363759136),(1286,9334894774494520754291),(1287,1139547605325471858),(1288,1425519),(1289,12618090910408166268950),(1290,11806353090426855424025),(1291,12618090910408166268998),(1292,1116971878935371863),(1293,1139544858694164594),(1294,8523287577596651708530),(1295,1139539910891774106),(1297,76471716269595242729095282),(1299,1504255607157866510),(1301,871585959133831136440144814112),(1302,911232676665519231981255786568),(1303,57128423450335020332531856),(1304,128102769434758),(1305,1121530463070388391),(1306,136905572950073),(1307,1139547609419415733),(1308,52896887902249042893193350),(1309,9187505488733100589209),(1310,1139547609687883957),(1311,1139539913106604205),(1312,1121523315305275561),(1313,1441220604195176480),(1314,1139547610493149365),(1315,1139539913106481325),(1316,1139544860908806325),(1317,1139547609687875765),(1318,9335174026810422042738),(1319,4280162599537480450110),(1320,909408),(1321,136345482371159),(1322,136128068501605072126751667837006543773702),(1323,76473745596113477034147954),(1324,1139531664151781490),(1325,102816619602077),(1326,1139539913106366621),(1327,1121525514999603314),(1328,139104597278893),(1329,1139540460714762354),(1330,1121530462130856089),(1331,4280162599536138108978),(1332,2231330005192131061817913163202574),(1333,1139547609419292786),(1334,71031291808897980530016319),(1336,71032915325061543570718834),(1337,581890458266250536891381235826),(1338,116009685147786),(1339,579424551825678095579509506183),(1340,57128644878783260614418486),(1341,12214722614),(1342,124257364795506),(1343,563013732277125182),(1344,12214550591),(1345,136351656902713),(1346,1058448728716075162),(1347,11745214507),(1348,129205167079563),(1349,519988618163458103130183942200),(1350,102816485294234),(1351,4464575984982540206105),(1352,128655075172406),(1353,29319808829438021958082586),(1354,100616455217266),(1355,127005338247303),(1356,1121523314097250473),(1358,1121515066619011186),(1359,1067482319538217102),(1360,14564352146),(1361,10201727009),(1362,12987070831177367224400),(1363,1121530462466408600),(1364,1058470169796796554),(1365,15234646127),(1366,129207784259722),(1368,9002443503568106971187),(1369,127005338452137),(1370,103366643761299),(1371,70728875548737428693368874),(1373,299616249703454172813558284317),(1374,11745214503),(1375,6899906535768877908119),(1376,56220806680838876946743352),(1377,810742502202212385),(1378,11745411168),(1379,56220806491675595687542816),(1380,977381185167450166),(1381,102816686727334),(1383,100617059156103),(1384,127005338443921),(1385,7158124910807975280774),(1386,8523413684433464967302),(1387,83569394008097),(1389,9187577553473695580328),(1390,1139544860371943580),(1391,111829918476942290041921591),(1392,129204025663563),(1393,1026919682631098536),(1394,4280162599536406544434),(1395,11437499272096421175334),(1396,9334894774494654996595),(1397,1117019716348928135),(1398,100615448510550),(1399,100065759912075),(1400,626454183875894989994620510262),(1401,9002812801486598889555),(1402,84122774093914),(1406,1491118),(1407,85770296361021),(1408,1026919682832433320),(1409,15503581319),(1412,827014372628748166548098252879),(1413,126456051843135),(1414,12987052816778924843040),(1415,873801694353678509),(1416,824256600088977543),(1419,102816283992218),(1420,127008760971398),(1422,102816753819818),(1423,1053944579131539622),(1424,101716571013289),(1425,8539466439743022005193428015923222),(1428,990878239617589387),(1429,14832787602),(1430,1139544861848338604),(1432,102265387163706),(1434,102266326794298),(1435,819754099772031039),(1436,85221144526906),(1439,1139539913509036205),(1440,12282355847),(1442,842269349196808334),(1443,11745247375),(1444,128655075131455),(1448,51989713904173907562283144),(1449,2028466291749516073564784185065478),(1450,1053944579802652841),(1453,1139547610761617589),(1454,12765628834750780792858),(1456,65288156192370657376477319),(1457,1121523315976298665),(1458,139104060145757),(1462,10201538649),(1464,84122774093878),(1465,1139547609419391129),(1466,16644243545),(1467,83569393999950),(1468,1121515066753458342),(1469,1053925882802675799),(1471,11745411211),(1472,1121524965713928361),(1473,96218677297167),(1474,128104850071694),(1475,12550791307),(1476,102816485187731),(1477,103366643851411),(1478,127555698098265),(1480,1103511113872875695),(1481,65288783476248604570755208),(1483,284755528844466903997535723546),(1484,14564303000),(1485,8597209658031483486350),(1486,108203104102101054196080678),(1487,1067481767030865982),(1488,8412544060559849750675),(1489,11744370703),(1491,1925349),(1492,1135033558256771143),(1493,1139514622124294240),(1495,9187577528183787217046),(1496,1139535512979595432),(1497,96218006077579),(1499,7158165463547801387146),(1501,1139541010403442861),(1502,9335151504415446753448),(1504,34760565331533561953116222),(1505,1139514620849135674),(1508,9150458859502760444038),(1510,124806650757288),(1511,8412557571359201657000),(1512,1026919682631073959),(1513,1058452577677959343),(1518,68915671629080378624761991),(1519,8412544060560386654376),(1520,69823878640316744065187990),(1523,11437499272096421175318),(1524,1121521114201645228),(1526,15827801854637481967630),(1527,4058639521273291980814),(1529,86321931640974),(1530,810742502202212376),(1531,1053941280395296874),(1532,824254950418882710),(1533,846779546028318867),(1536,98967590600782),(1537,1523886),(1539,7181434955),(1540,69520392784293127911522438),(1541,11744403495),(1542,702641815480746077),(1543,98967590600800),(1544,8633913992245572386954),(1546,15704383584),(1548,36574064763935746616180768),(1549,100953940049936424962220046),(1550,1558361479949549659),(1551,9335174016363987919017),(1553,873799495061987494),(1554,12322888959833724805134),(1556,96218609991815),(1557,720660613043437703),(1558,788217906056077447),(1561,36272091640017462015500322),(1562,6863017558368784269427),(1563,129204697268392),(1564,1117019716349010086),(1567,5755780511199459016732),(1568,11745411217),(1569,129207784300683),(1571,102816082436235),(1572,127008760971407),(1573,56524034322994902391111766),(1575,136351858401343),(1576,9335079425928473149594),(1577,1058470169796780170),(1580,85768417263649),(1581,11745222742),(1582,309518258860462696725746024473),(1583,15571148995),(1587,129204361453607),(1589,1058470169796780186),(1590,12765583798204147130397),(1591,309515236545922659105995464738),(1592,9187523502580377649304),(1593,73751411801025943633633433),(1595,11745443855),(1597,47153420122713057395195936),(1601,127008761127081),(1602,4243246565901516333082),(1605,8634098644228005576842),(1607,108202919603130170765598758),(1608,626472924218563556086912475304),(1609,720660613043462279),(1610,106394769969700992501547040),(1611,29319808829438023770046493),(1612,10469621793),(1613,111829881506892948957519927),(1614,8707709974640019611793),(1615,1135035756072149085),(1616,11437733509854981980215),(1618,9335151500564874297500),(1620,101167352037529),(1622,9335174031757284933784),(1623,98967590600794),(1624,1139547609419407541),(1625,1134990677303369817),(1627,1035927981263224985),(1629,102264782405665),(1630,128653061865561),(1631,837753100084912186),(1632,702645111263797276),(1633,8523269561548874596490),(1634,138554169466976),(1638,129207784399023),(1639,103371643597287042329468950),(1641,8523422707025748263080),(1642,1058448729051619497),(1643,7158178974346951868550),(1645,15435948128),(1646,138546787590233),(1649,136354877866095),(1650,1139531664017686696),(1653,842258351462817825),(1654,284755528844466903997535723542),(1655,1139531664554606765),(1656,571997214079711165617062166670),(1657,56825306493165181198278796),(1659,1693489809534648410),(1660,5756041752418271895585),(1661,842270998598467723),(1662,15772016779),(1664,11437733490063571353655),(1667,85772108251169),(1670,1917039),(1671,5755879600288879542334),(1673,4464575989931483578424),(1674,8707705472140105195665),(1675,8671005642625088069800),(1677,7158178969948368552070),(1678,58639802135330033620893830),(1679,792340264944765192415224463392),(1680,8671005642625423630504),(1682,8596669180440627240992),(1684,136355146301551),(1688,102816082665487),(1689,66496823744058005491163275),(1692,9335174026259726770348),(1693,1116958684191637536),(1695,58639802162356030840946826),(1696,648578825386967072),(1697,138544975421518),(1698,1121496924475957398),(1699,1040455772025577647),(1702,34760676011998004210286618),(1703,824258249557745814),(1704,15827824379233628250182),(1705,12765664862997775466522),(1706,139102986379445),(1707,1139547609688113333),(1708,1139547610761855157),(1711,9187505471138766872729),(1712,11585073224686030372890),(1713,117570471080877648846643206),(1714,127558852821192),(1715,1058470170803470504),(1716,96720928460580076518834208),(1717,128650310377568),(1718,24898289726),(1719,1121502972125503657),(1720,1117019716348928166),(1721,4243246586793780822066),(1724,111834013960417611940257874),(1725,35063092015407191892148274),(1727,1616840100485316630),(1728,704545),(1729,12987070831177367224352),(1734,15827770339336567513162),(1736,31133418919791602369683488),(1737,96722736412686113674035232),(1738,128655343607866),(1739,100949364703452945466384398),(1740,108203325485547936780312655),(1741,7969808679346279465096),(1742,909402),(1743,1062978719508152458),(1745,792352656434312600198804930584),(1746,10201456664),(1747,12483158074),(1748,36574064790963392164257854),(1749,83568923975735),(1751,1044962120432017470),(1755,74961887021006234675822620),(1756,495445990749585437),(1757,9150373275167190089761),(1758,68915671624572380950765718),(1760,65287897924442826694877320),(1761,916113412467674390415538610231),(1762,2373205349243847972272472986828806),(1766,4058675554468357455894),(1767,463904850506612768),(1768,355818459449720864)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2076481 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa8449781e91359 0x2f045fb41e98042 0x103c3c242a1995e 0xdfa197c0890efe) (w 0x20454b89e717e6 0x13d42da87070d86 0x1e743d1894d0752 0x3e43cf87990f2e)) (q (w 0xf0656886c286ff 0x35543cd84331391 0xf9607d879f050e 0x11d40058225081d) (w 0x26543cd884f13ce 0x253414280db0342 0x1e641e083e506fe 0x89607d80f90f3e))) (q (q (w 0x3534148863d0229 0x27242f188c10b06 0x45621c83a909ea 0x1b8c07d82250f5a) (w 0x1e543ce87990f3e 0x89601184870f42 0x23243248391142d 0x2a921bfc63f116a)) (q (w 0x10ac1c6839311ae 0x39a1bfc3b906fe 0x7344d68d4d1356 0x2fcc56940e786fe) (w 0x20454b807b06ff 0x1c7c41987cd0daa 0x100446a82030d3a 0xb6c4ab80f901ce)))) (q (q (q (w 0x22a44a7438d8772 0x1e1440882030576 0x9b413e8287071a 0x13d42fb43918772) (w 0xf0616d88110576 0x2c6424e802f08e9 0xa0406d81a111a6 0xf02017c0f91056)) (q (w 0x24dc64d438d871a 0x13d42c243c195ce 0x119413c818d0782 0x8c61b81c70712) (w 0xffc356427985b6 0x2724088852f01a6 0x35344d9889513c2 0x206410182bb1a1a))) (q (q (w 0x255c13c878d0e96 0x9e601183b905b6 0x119427a8d6d1935 0x1e1460781c70712) (w 0xe341448279101a 0x3e41368391005e 0x8c1dc82db12ae 0xbe13e802e84f3)) (q (w 0x1e143c9843904f1 0x11941e94279805e 0xa4412a8c9b031a 0x80c27a88c11162) (w 0xb6c011826d04f2 0x944365427981f2 0x2544062810902a2 0x13d416d89e10122))))) (q (q (q (q (w 0x1e0c40282030576 0xbc07c826d04f2 0x9e64548dc284a3 0x2045f98cf113cd) (w 0xe36363838981f2 0x9e43f08535050e 0xaec101869d0e1a 0x1dfc3f18d430772)) (q (w 0x1f643e987b10faa 0xbe011802f04a2 0x1bf437482bb1ba1 0xb6c136802f004e) (w 0x14b4207402f844a 0x254432482b70442 0x1b6c37884f510be 0x9c37786ed0dca))) (q (q (w 0x94616d802304da 0x2b9456f8297156d 0x163429384d509c6 0x230414882b50b16) (w 0x21a213cc3b905b6 0xa5e16d83a905d2 0xa5c40684651acd 0x10ac14c83510a2e)) (q (w 0x9e421989571a9a 0x18f446082910772 0x174213cc2db0b06 0x2b9c5f382e912ee) (w 0x22c413c87830fee 0xb6c44586251182 0x340448942798046 0x71c23a42978efa)))) (q (q (q (w 0xade0fb81f11892 0x3e458084f504f1 0xa1413682b511be 0xa7a13cc289050e) (w 0xe461018ae71816 0x22ec1c8808912a1 0x13d446085831162 0x3e416d826d04f2)) (q (w 0xbc1128251050a 0x68415b8b0084a3 0x15421c8c28104f3 0x320c5598b550996) (w 0xe4646f8391051a 0x5340b886991b81 0x7dc5bf84a1010a 0x6cc559815b05fe))) (q (q (w 0xb5464181ad036a 0xf0607c8933051a 0x68446982b70939 0xe441e0828101b6) (w 0x132c6b8439181f2 0xf641e143c183e2 0x132c25c8d648787 0x52c08b81f50d6e)) (q (w 0x12e42e140b38166 0x35405943d9860a 0xf040d183d9034e 0x60407c8487165a) (w 0x3c60840b3830a 0xf0c05941a78296 0x91411c859d0486 0xe4413e82411aaa)))))) (q (q (q (q (q (w 0x1bec2e489688167 0x9c37784f516ea 0xb6c13682510166 0x145a059c02f044a) (w 0x181449882ed0532 0x22dc3298649097e 0x26b458689d50602 0x94620083b905b6)) (q (w 0x33cc01f80650b65 0xa6607c808117e6 0x52409688431b35 0x1f6412082430532) (w 0x4b607c80810f62 0xf409683890315 0x32640408ad113ae 0x10cc12881510d8e))) (q (q (w 0x1f4c3ec826d090e 0x1f543d887af0e6a 0x35541c8403d81f2 0xf601187e1007a) (w 0x4b63d887d90719 0x1c3438b843b008d 0xa1c3bf812d1932 0x1ba401e8535050a)) (q (w 0x15d405987d30faa 0x9b411282db005e 0xac44968d0c805f 0x10b4215810906a2) (w 0x347c2fe88b510be 0xf63d887630386 0x320c55981d108e9 0x32646a1803c808f)))) (q (q (q (w 0x1f543e982cb059a 0xac40a5890c807b 0x30040e1803d12aa 0xf63e887d30772) (w 0x100464c8a930e19 0x24ec3f081090236 0x3e4023803d050e 0x1f543e886e90772)) (q (w 0xf6017826d0fa6 0x2ce2198d550551 0x74412081850741 0x1004073412d963a) (w 0x23a4119875911da 0x2cc0968aeb0242 0x239c08d81d108ea 0x8e449d8b1d0042))) (q (q (w 0x9b413e82870482 0x2432073c0fb01f2 0xa82096c8d30556 0xaa40fa81c303a2) (w 0x114c574818a844b 0x52c0968021044a 0x11c07d811b0292 0x3142119c0e701f2)) (q (w 0x21a4406424388a6 0x1b2c68683b912ae 0x17f4300425191fe 0x200456482550bca) (w 0x1a424b83650622 0x249c0c682511552 0x89416c8081056e 0x3ec13682430552))))) (q (q (q (q (w 0xa3415981fb0562 0x3e442880e7008e 0x42034c0210466 0x1a41658bcd01ea) (w 0x39c07c80470446 0x230c11982b10566 0x3d4571406981f2 0x39c03481c3179a)) (q (w 0x7a2034c0f9008e 0x27545ba827f02aa 0x42409f811b0166 0x1b7a059c4871276) (w 0xad45b240e7808e 0x254437e88690c52 0xa5424381150036 0xea427a86f10dca))) (q (q (w 0x1db41668bd28447 0x2fd411185310dbe 0xee405980e70516 0x1bbc37686e70dd6) (w 0xbc01e8069004e 0x2fec5db402f84da 0xb7436f86e1170e 0x127c32d403d8dce)) (q (w 0x10cc36c84b1148e 0x16d437e8b75171a 0x121c08a840f10d2 0x1bc437286f3052a) (w 0xea427a86eb0dce 0xb3401e40698dde 0x9c01780690a62 0x1bf201ec6ed0dd2)))) (q (q (q (w 0x1bbc2438531022a 0x1bac37886e50dda 0x28dc2598bf480d3 0x39e1fb8b8d0167) (w 0x1b7a059c0b30ae5 0x2fd420f81290332 0x2cc656854d0a96 0x255455a8cc28447)) (q (w 0x359423a84cb0d7a 0x8962a88553061a 0x1a8c0848a930db1 0x8fc1124233855e) (w 0x2a0c16e8da2844b 0x2f8430286f70dc2 0x22dc062865306b2 0xee4379885708be))) (q (q (w 0x162c692822484ab 0x25e426a82550866 0x1bbc1118b750466 0x1bac37683b90dce) (w 0x9c3748069007a 0x14aa111c02f052a 0x2f84426895f1506 0x31404b864d0646)) (q (w 0x275422f88b71576 0x9c5ba86fb19da 0xee437886db0de6 0x896377843b0dd6) (w 0x245c32485270d05 0x2cc259845f0ade 0x2fd421d822501ce 0x88c16782c90db2))))))) (q (q (q (q (q (q (w 0x1bac1dc803d00d2 0x9c37786e90dda 0x28da01ec295005e 0x2cdc30182dd0682) (w 0xc641c98a9910be 0x22dc32488cb142e 0x180a034c3b908be 0x13e45e8885f1496)) (q (w 0x185c23284690946 0x7bc18185cf0d16 0x1fa418c831b1532 0x232c4988a171352) (w 0x841dc8559090e 0x10dc21a84390866 0x175c010806913f2 0x103a034c92301f2))) (q (q (w 0x1a40e18a0d0c06 0xd2034c0f90bae 0xfc59c81a30072 0xc6436680f90102) (w 0x73446480c5142e 0xa5403488f31182 0x13d407c85d70042 0x2a0420787f680d3)) (q (w 0x1a607c85d700d2 0x248c0af841100a9 0xb742a68af080ab 0x33bc58040b38c06) (w 0x267c21981fb0a9a 0x149c27a886915ca 0x8447f86cb0772 0x26bc02a86cd0166)))) (q (q (q (w 0x175c03483f70ae2 0x1a92034c0f91246 0x2d8c34c8475010a 0x2ce07c89af1532) (w 0x350c4d384f10601 0x1cd43e987630fc6 0x138469c40e78f5e 0x300407382c916b6)) (q (w 0x15449e83f71476 0x1f5405986c70102 0x121c49180690f62 0x1a607c85d70042) (w 0x1f544ae84270fc1 0x2142059c0210ec6 0x220423a40e78246 0x88e0428aeb0346))) (q (q (w 0x1072112c8ef01f1 0x24b45a28365028a 0x28c112819917a2 0x35455a8a8d0566) (w 0x74455481750242 0x243a112c0f9174e 0xcc460c82b518a2 0x252c47f8155156a)) (q (w 0x3e4040814503da 0x2e2a119c1210042 0x9440c582a90592 0x2fcc5a2803f0426) (w 0x5bc09080d50466 0x3d46b8819907b2 0x88c11284751a1a 0x8424380690166))))) (q (q (q (q (w 0x1a607c85d701ce 0x193c5a28c910f9d 0xf64675811509d2 0x1cfc2fd8743060e) (w 0xa543a4873702de 0xa443f480f901ce 0x5440aa8d0d1182 0xcc455a40b38042)) (q (w 0x2040f68b47124e 0x121c0cc81a30166 0xf4c23a80f501f2 0x1a407c85d708ea) (w 0x2ce07c88ef00d3 0x15cc1538c511221 0x8940908ab50ade 0x66424b81a302de))) (q (q (w 0x134c0e88aa90166 0x175c0738069174e 0x1a6017803d01f2 0x326c06980d10cb1) (w 0xe4c318829107ea 0x22e42fa85f306b6 0x80c1dc84c3054a 0x45658180f88167)) (q (w 0x30641fb80551005 0x62e3fb87d3081e 0x2f9c0c682e70745 0x42401f80c504b6) (w 0x2324353818b00e2 0x2046ce88c11162 0x80c3fb8023111e 0x175c3c180690f3a)))) (q (q (q (w 0x1b2c072802f01f2 0x2ce27c80b28317 0x1e14389875b1b72 0x1d043dd87d50f3e) (w 0x16b415c82a28447 0x8960878c6d0c8a 0x8c1dc89c51b4e 0x89459842338376)) (q (w 0x1c7c4da8ade84a3 0x100412887070e0a 0x230463d829107ee 0x121c0dd82230466) (w 0xbc07c85d7111e 0x1a4011818b0772 0x7d40ad815101ca 0x11d2128c0f9028a))) (q (q (w 0x244c5698b1903a6 0x4d4021804084ab 0x3405e8b930266 0x2302021c053038a) (w 0x1045918b9306da 0x5d418282fb0406 0x223c021816f16e2 0x62c1dc802f0bae)) (q (w 0x94407280690046 0x3640a480d5018a 0x3e40a681f70332 0x284c1018a008087) (w 0x3d209ac3f70682 0x13e42c940f588fe 0x74c12d871b0bda 0x1c3438286470406)))))) (q (q (q (q (q (w 0xee44478223044a 0x1004694427d8376 0x31cc61b428d982a 0xad4293828d038e) (w 0x164c509829f0c86 0x17b431888bb128a 0x80c12d85eb0bce 0xcba14cc1bb01f2)) (q (w 0x10c02a829911aa 0x3d4243813504fa 0x3140c58023111e 0xbc2eb8069044e) (w 0x9540cc818d01ca 0x3e406a814d01b2 0x26cc5b987ac8087 0x7341ac83f70f36))) (q (q (w 0x1aac0e98d950f4e 0x1e5c3cc879f0e5a 0x53406c82550086 0x223c07a80c501aa) (w 0xee401780f90bae 0x39403480230316 0x4140128a308087 0x175c02a857304a2)) (q (w 0x4d6072802f01f2 0x5c405c8a190445 0x41451885c31766 0x175c24382510202) (w 0x8c0c5802f01f2 0x4d40dd80e500d2 0x358439642278086 0x17405081250b72)))) (q (q (q (w 0x20401f81010212 0x9560dd80f902be 0x249c111823318f5 0x28c42e181710172) (w 0x89c08081051766 0x175c447848704a2 0x1a4011802f01f2 0x4540dd818b01ca)) (q (w 0x25ac14b42278086 0x17cc0b8872d1162 0x17405081250b72 0x20401f82550202) (w 0x4d408a822702be 0xbc07c85d700d2 0x130a050c04301ca 0x1cdc0b285fb0166))) (q (q (w 0x1bfc05941158e5a 0x130c11282f30e1a 0x2752059c3b91172 0x88c05986871252) (w 0x42402e8115022e 0x1282059c1bb0772 0x2040f680fd1462 0x3e40ad8bf30172)) (q (w 0x223c3438a0a824b 0xfe040803e844f 0x8943868927081d 0xee444782270446) (w 0xd04059803f0376 0x8c0c580a107ee 0x394034802f0bae 0x88e07c8043090e))))) (q (q (q (q (w 0x88c5d9812502e9 0x9440a781ed1892 0x121c34c80b3007e 0x10c0c580690046) (w 0x175c050834107ee 0x2c0c072802f01f2 0x21409d404381f2 0x13d415c80908143)) (q (w 0x1e7c3c287130406 0x4963ad80b38faa 0x4ee07c804303e9 0x53444380b9168d) (w 0x7b607c8081028a 0x2ce0878c970165 0x223c0598c3f0e19 0xee41fb82270167))) (q (q (w 0x1004059410f8046 0x11d451f81e10d86 0xd9424d80bb0022 0x1adc1a1816f01de) (w 0x1042e188ff0616 0x43c09a81051462 0x7c444381ed124e 0x2040a2814d1566)) (q (w 0x10c050813b0106 0x175c011818b0772 0x39407c802f00d2 0x7a2008c0f5090e) (w 0x2cc0928cc10876 0xbe01083b9111e 0x1063cf8cbf1415 0x33c27a84030255)))) (q (q (q (w 0x1e0c3e986ed1b56 0x840208125005e 0x2a8c243802f911e 0x1aec67686ca8087) (w 0x2ce20686ca80d3 0x1b3419780cf00d1 0x58c0aa80211546 0x1a420186cc80d3)) (q (w 0x440108043007a 0x10e5bb87d4807b 0x9e2034c6b90d99 0x8e41d340bb81ea) (w 0x68410488c316fe 0x3bc28680ba81df 0xb6c36286c30d7e 0x1544275410f807a))) (q (q (w 0x7ec051890b05aa 0x11d426581b5008e 0x3bc58088731792 0x3dc042814b1892) (w 0x7dc48982b704da 0x68410488c316fe 0xf400d801101ea 0x2de405d4047821e)) (q (w 0x11c520801b0342 0x3ba01ec03d021e 0x68405d80479226 0x9ec4b7885a8147) (w 0x1d9c3ba859b059e 0x2ee44886df0eee 0xee43e984f50735 0x1d44858d790632)))))))) (q (q (q (q (q (q (q (w 0x35c448981b501ee 0x230c5bf81f70146 0x6a077c1a10412 0x23f449880ef0176) (w 0x2a8c47f84630c92 0x2ee36681270022 0x188c65881e310c5 0x1d9c3b48c030b36)) (q (w 0x2904051801b0eee 0x2a8c36480690176 0xf601e81270022 0xb6447802d02a9) (w 0x1924465861b1b49 0x23fc197846310d6 0x1b2c01083b91546 0x2ee01e802d0022))) (q (q (w 0x4405d80690041 0xf457e86cd007a 0x1a606780b2807b 0x1b34034840f0dd1) (w 0x2a8c010834105ba 0x4401e88ff07ee 0x82414180a280d3 0xf400884210d7e)) (q (w 0xf640be403d80d2 0xbe1e6802e80d3 0x258a020ccbb0081 0x1a2051c2a903d2) (w 0x28c1648b8b088e 0x311c49e86a515c6 0x7d40dd83cd005e 0x45439f402f8102)))) (q (q (q (w 0x42408d81170b72 0x840ae814f1766 0xbc04081f50376 0x3d4243802d152e) (w 0xbe01e8ad10022 0x2d44039830b0c75 0x2a5c0fb8a390692 0x50c01e8ad10102)) (q (w 0x1a6008802f15de 0x268c3e98ad7081d 0xfdc1a082031076 0x1a9c23140738042) (w 0x20ec4d188ab15ae 0xcbc5f382030bd6 0x1040108b751506 0x169c40240a3911e))) (q (q (w 0x160a059cad71b56 0x268c4a284031b4a 0x2ce10180b31936 0x2cc3708403065d) (w 0x204c27a83988167 0x356405987d50f0a 0x119426580730146 0x223c02081bb0042)) (q (w 0x4dc2c0824c8083 0x10435784cd05a2 0x2a404f8149018a 0x76c1a4806f06ca) (w 0x3d45688ae3014e 0x2a5c51c80e300d2 0xf404081f50286 0x44147802f15de))))) (q (q (q (q (w 0x12c44eb8a3c80e7 0x1cc277813105a2 0x1bc05381db0082 0x28e41a4801315c6) (w 0x1a454b81f501c6 0xbc062814315de 0x4407a808115a2 0x172426c402f807a)) (q (w 0x1a60178afc8083 0x1f543f081590081 0x138c6cf8a468083 0x32c4337859f0396) (w 0x2fa4669406f8046 0x1ce07a828304fe 0xf404088fb00d1 0x166a051c01b007b))) (q (q (w 0x218c3b883a9003a 0x1d8c448889b143e 0x1d74391875f0eee 0x56447c87650ece) (w 0x28c01e86df0ed2 0x19bc44c401d8022 0x1cc5658be1033a 0x1a444880f5003a)) (q (w 0x7601e80a30eee 0x1c0c0c080c11139 0x33b4337843306c2 0x3140a1889910ae) (w 0x1a22053c7670eee 0x7ec28b83191aa2 0x6d443984650942 0x24ec425819d1906)))) (q (q (q (w 0x7443280a717c2 0x1ddc3b383b90eba 0x224436f876902b2 0xf405188f90eca) (w 0x4607a801100d2 0x354c32a83590e6d 0x76084812111da 0x206a01ec4f113d9)) (q (w 0x11fc3ec8061063a 0x1a63fd84830626 0x209c2298bc30b11 0x12140c187fb0006) (w 0xc92051c2db0906 0x29e23f8315090a 0x1a2054c273084d 0x4440b87d90752))) (q (q (w 0x28c0c381830312 0x1a605387eb1012 0x34ca051cd6b1015 0x337441c40a782c2) (w 0x2ee03483168167 0x32060c06910f9 0x1a4003400d80d2 0x38e034865a800f)) (q (w 0x275a077c0691475 0x1a43b540f580d2 0x4560348982821f 0x2f3a092c0691601) (w 0x1a45d0412780d2 0x4c60348bdc8257 0x2b8a09ac06918a1 0x1a45ef413780d2)))))) (q (q (q (q (q (w 0x556034898e8277 0x357a0b0c0691375 0x1a4337416380d2 0x61e03486368307) (w 0x2f420c4c06911d5 0x1a44fd418b80d2 0x76e0348dbc836b 0x12420f4c06914ad)) (q (w 0x1a453841ed80d2 0x88e03487388413 0x2e6a112c0690959 0x1a407f422780d2) (w 0x1a6034806e81ff 0x17c2037c0cf0475 0x189403a8081180e 0xb6c40684f11116))) (q (q (w 0x53a119c7d50f3e 0x1e1411981f71942 0x203427888c11162 0x130211dc79f05b6) (w 0x946232824d998a 0xf44a883d51865 0x19d212ac4f10896 0x30544a841b5836a)) (q (w 0x23441368289079a 0xad45d582cf0966 0x288a139c8f305d6 0x9e650884a10346) (w 0x7ec1f883b10da5 0x9f644589e10c62 0x9b419f80cf04f2 0x3bc0f680bb0dde)))) (q (q (q (w 0xf7c1c28add036a 0x23cc13980c71142 0x1e14010853f0f7a 0x9f2139c2eb07ee) (w 0x36bc3c24279819e 0x2ec377833f04f2 0xfdc1ef80ef0fce 0x1ef4468856d04da)) (q (w 0x22841c282db0a7e 0xb6c5cf427d818e 0x2ec3a284970f3e 0x1e7c3de827d0962) (w 0x13c406388a1070a 0x34c1f940c7901a 0xb842178b530716 0x14cc3188459074a))) (q (q (w 0x31dc1ce427d9116 0xa5e41e87ba851f 0xbcc17889f7115e 0x2acc0c588ac8533) (w 0x744175890310de 0x1eba150c46f0282 0xb7444582a389ea 0xbc414b87ae854b)) (q (w 0xa5e152862505e6 0x1b943e580c5099d 0x2324201840111ea 0x20f41d48621119a) (w 0x1dec17a82f305e2 0xc92152c7b3052e 0xa943dd42a7906e 0xa5c3bd821909ea))))) (q (q (q (q (w 0xb6c14c42a58f5e 0x1ebc27a82a50f2a 0xbd417887248533 0x7ec6b942a58f66) (w 0x1f2c37280db099e 0xbdc15284010806 0x1ecc14b877b05ea 0x5cc69f42998532)) (q (w 0x100c37280fb01b6 0x1d7c16d879505de 0x233214bc2970ef6 0x1ebc14c82970752) (w 0xbcc17887b30546 0x133a14bc7bb05ea 0x14c67942998a46 0x149c51a405d80ba))) (q (q (w 0xa8e57289e1039a 0x350a152c66d02c1 0x29443589ad0752 0x1e0cd8006856f) (w 0x7540e5813102e1 0x9c5ba898c8337 0xb662198b75135a 0x2232170c17f1a2d)) (q (w 0x2a043b38283032a 0x1f4c20782db0f3a 0xb9e53587f707ee 0x19d440f819b157d) (w 0xa0c446826711da 0x61c4e9800714fa 0x2a043dc817f0302 0x2c243fe40078f92)))) (q (q (q (w 0x3e414489af0ae6 0xfdc20188af0dda 0x1a9c003840f13ee 0x1f943e984f50fee) (w 0xe0c1d7400785ce 0x20401d8187810e 0x54414483450d96 0x1b2c01d81f28337)) (q (w 0x1c0a886730336 0x66c07c86728337 0x150420f4007800e 0x6b4047856f068a) (w 0x2045c281f7035e 0x66e19981511546 0x2045c2897f03ed 0x66e199819b1546))) (q (q (w 0x27c07c8b4703ed 0x15cc0db8107020a 0xa240a8817f0fe2 0x61c047409f8336) (w 0x3e420d803b0102 0x23e0cd809f02a2 0x5445a3814d07c1 0x74c10f410781f2)) (q (w 0x2fcc0cb8d1b15a6 0x5fc0c081f703ea 0x7941c38132830f 0x65e0bf818105ae) (w 0x65c47780150149 0x6bc46881f10376 0x52c08380b91462 0x35bc0c38b47010a))))))) (q (q (q (q (q (q (w 0x23c49386c50176 0x54407c841b0512 0x23e0cd809f0832 0x2140a5870b02dd) (w 0x27e35288ef03a2 0x21046a040bb89a6 0x57c0c38b50820f 0xee0bf803b0102)) (q (w 0x6dc0a681450209 0x5fc3f8857303ee 0xec08341058512 0x180c67e80bb139e) (w 0x4141fb892b011e 0x654654419781f2 0x162405c82d48337 0x514270817901fa))) (q (q (w 0x3bc05d8035029a 0x6dc0d88b850656 0x14fc468841b13be 0x24ac67e819714d6) (w 0x3e40cd817f0302 0x6d421f40358512 0x234420c89df064a 0x2e61448a6b0a7e)) (q (w 0x12cc2b386750649 0x7d404081068177 0x180c04782b70376 0x9434c41979a1a) (w 0x65c0cc8a990372 0x4141fb84190176 0xd405c82890336 0x47457f403581f2)))) (q (q (q (w 0x2e615a87bd1026 0x65413282190311 0x234205dc17f0302 0x38a082c4b51702) (w 0x2e64094841f07be 0x6b429f89df14d6 0x276a071c035020a 0x38c33a4105906e)) (q (w 0x3a2071ca6b020a 0x2674265830d1642 0x29ac1eb810501c6 0x26c40f880e8823b) (w 0xf5c4ce84cb023a 0x38c1048105061a 0x14fc4ef80351732 0x210442f40e994d6))) (q (q (w 0x162415a893f023b 0x2c8423884cb111e 0x2344136828315fa 0x824074841f0696) (w 0x2e644ef810501c6 0xd40478a6b0a7e 0x3a6238877681c7 0x82407186030239)) (q (w 0xd45cc856b13be 0x624686885e8313 0x1e120c4c0e30c06 0x27820cbca910992) (w 0x20340cdc0cf09e2 0x66c37e41af8dde 0x6bc22f8d83193e 0xf5c29081fb032e))))) (q (q (q (q (w 0xd433a8129083e 0x6b413686030042 0x624324856b054e 0x1c04780e307ee) (w 0xce411a88be8253 0x10dc21a80f301e2 0x117c23180cf142a 0x1d5c41288130dfa)) (q (w 0x3a43cf40f3852e 0x1c0798d831486 0x180c0108035011e 0x1e4a074c26d01c6) (w 0x4a407487851b06 0x6242fe85bd0c92 0xfdc071808f000e 0x1e1453d84c881d3))) (q (q (w 0x2a6433e40f387ee 0x82408e41298912 0x107c182833f0252 0x472094cb990a82) (w 0x1924094856f0966 0x3a41fb8d83134e 0x23c01a80e30c06 0x94c3ea411d800e)) (q (w 0x1bbc06786031016 0xcfc54c87768253 0x12cc2b78541083e 0xfdc08e81290313) (w 0x38c30180e901e6 0x84003808f006a 0x38c0748188823b 0x2ea42cb40e9806a)))) (q (q (q (w 0x204c37e80e90fc6 0x8430180f3023a 0x38c01a808f000e 0x2504544867481d3) (w 0x1dda079ca7d0432 0x3ca08ec265032a 0xa0c08e40f3903e 0x13bc05d8776823b)) (q (w 0xa0c08e851902fe 0x38c07480351732 0x2ee07482830ade 0x159c4ef8c230eed) (w 0x3a414180bb0362 0x31743e740bb81c6 0x3a637387bd1212 0x1f240748d6f0eed))) (q (q (w 0x29043f8888d0046 0x23c003817f0506 0x3a605d80e3006a 0x13c4417892b1069) (w 0x1d5c3df8afd09e6 0x32cc1388297104a 0x204c37e87930f5a 0x236427e8578823b)) (q (w 0x10e46c189a70c96 0x2034495880a8253 0x2bf415d82551b9e 0x1bbc3c2879f04e2) (w 0x4a40c4c741100e 0x2252094c11d0ab2 0x10e465f82bb0a02 0x4742ac81290312)))))) (q (q (q (q (q (w 0x10e42558d82823b 0x2694293811c8253 0x32cc20787e2823b 0x38c07486031026) (w 0x82a0c4c08f006a 0x186c12b83bb02d6 0x222a0b5c0cf04e2 0xb040b541978b82)) (q (w 0x22ac2f688cb032e 0x1d4423d86530c92 0x149c20181291b06 0x4a614a8021134a) (w 0x13cc37a814115f9 0x142c26e840a8283 0x1bdc0a089ad112a 0x4a437886db14fe))) (q (q (w 0x10e401089a50a4e 0x3a4301811d052e 0x23c01a80e30176 0x7c2094c0070312) (w 0x5fc23881d10fe2 0xabc0a58c288283 0x112c0fd82b50172 0x2bf40a0880d035e)) (q (w 0x4a4377878504e2 0x84301811d0312 0x2ec4d2852701d2 0x1c047803501c6) (w 0x2acc0dd8962806b 0xd4690408f8c06 0x21ac21d86a68173 0x38e6db80bb935a)))) (q (q (q (w 0xb6c3cf8cbb138d 0x138c1a884d081d3 0x1c544f2811d838e 0x1e7c65d83a9197e) (w 0x3ec44885910f3a 0x1d8c16d80230642 0x5065bf88a68253 0x26540d08011152a)) (q (w 0xb7416d87791122 0xd2c08784e482d7 0x174c44f81ed0cea 0x14fc0f389f311a2) (w 0x21ec5538a60821f 0x168434281fb0a4e 0x63459f87a70cf2 0x43c61a84730772))) (q (q (w 0x1e5c44887630f3a 0x1e9416e87790046 0x1e9409482db02d6 0x4a616d894d02d6) (w 0x123c2498c670cf1 0x27ac190862f0cc2 0x19fc00883b90f4a 0xfdc5db879d1542)) (q (w 0x32c413f812b094a 0x16440948185148a 0x8c3cb88910ec6 0x4a616e82db0ef2) (w 0x1e7c3b186870699 0x8e4149412b85b6 0x2edc0c4c26b01f6 0x22f408c8117033e))))) (q (q (q (q (w 0x1e5c44881490256 0x1de43e481290f36 0x3a2095c2db05ba 0x53c074c0c501b6) (w 0x224436180810256 0xc843e481290f36 0xb7416d87790046 0x1e6c074412b8ec6)) (q (w 0x8c3d287c90252 0x3a616e82db0ef2 0x99c29080571aa9 0x99a0cbc5470422) (w 0x2eda0cdc87b0526 0x66c10d8c4f001e 0x3a40a78197129a 0x22443d2812b00ea))) (q (q (w 0x1de43e481290f2e 0x9a2007c2db05ba 0x1de462781f7029a 0x3a644882dd05b6) (w 0x7fc2c58b2b0a41 0x3a44a685470422 0x224400781a1152a 0x4a416e82db0ef2)) (q (w 0xb8c6c8400f8f92 0x441dc87a50ec6 0x4a43cf879b001e 0xb6c011879d0f92) (w 0x640268598801f 0xd344e389bf077a 0x1644190879f1b22 0x3c0a8872b0ec6)))) (q (q (q (w 0x13614b82db0f4a 0x9a2074c2db0f35 0x21ec14280db0206 0x3a43e4879f197e) (w 0x1de4011804d07ee 0xd32026c2db05ba 0x8c65f83211706 0x7a429f80fb113e)) (q (w 0x22443b185d31962 0x1f2416e82db0ef2 0x1d444f81f881d3 0x14fc2ea834d129a) (w 0x1d8c01183210f92 0xfdc16e87791122 0x1e94026879f01d2 0x3a6007815105b6))) (q (q (w 0x4a602689b10f91 0x270452686b70229 0x21740f386750da6 0x9fc12e87c9129a) (w 0x1de402680e90252 0x21b2074c2db05ba 0x1eac3d2859104da 0x233c4a6411585b6)) (q (w 0x207c5db82670422 0x8c3cd8321022a 0x1d8c0c681450286 0x1e9400787971122) (w 0x3a416e8779009a 0x624134404d85b6 0x3c074804d0286 0x5ac16e82db0ef2))))))))) (q (q (q (q (q (q (q (q (w 0x3c0ca8b34801f 0xb7416d87791122 0x6740c18776801f 0x330c10c888d112e) (w 0x4400782fd0162 0x2afc0e4818a809b 0x245450381230492 0x21fc1338897033a)) (q (w 0x231c10c888d103e 0x136007804d0022 0x3e43b488f91b21 0xee4502814f02a2) (w 0x1d8c3b787650ece 0x3a6026800f0246 0x198c31888f907e5 0x2a243b88467092a))) (q (q (w 0x3a406280db04c6 0x1d94190800f0b22 0x6343b1804d0ede 0x1684437877081d3) (w 0x7ec3bb87670772 0x226448a82670262 0x3c3b1818d01d2 0x134239876f0eca)) (q (w 0x24a074c00f1596 0x3c43f89150246 0x6a2049c0e9009a 0x134007809301be) (w 0x16841dc87b88127 0x6340fd82190caa 0x243da87c309a6 0x5cc69f826904ce)))) (q (q (q (w 0x24c492804d0ec6 0x241c4624009801e 0xc8423387b9092a 0x18445db8655101e) (w 0x1d8c2c88a7515da 0x63407080c5124a 0x3c0498a850cea 0x33ec026800904c6)) (q (w 0x241318093001e 0xee427687c481d3 0x2edc554880f0642 0x211453a8aed0c22) (w 0x3a4084812311da 0x24940268763031a 0x24070800f0126 0x24565800e8013))) (q (q (w 0x2314480801c8013 0x2114476888114fa 0x3140708261028e 0x3c09180090ec6) (w 0x12c064822c809b 0xfd431685110032 0x2324148839d098e 0x190431f88af12e2)) (q (w 0x741dc835908ce 0x23b40b286dd0caa 0x48c16e859105b6 0x1d8c190800f0242) (w 0x12c6e2401d852e 0x131c316839d0a22 0x164416d835908ce 0xee43b1832105ba))))) (q (q (q (q (w 0x3ec65e4093852e 0xa4404940e98012 0x190431f88af12e2 0xd642768d5302ce) (w 0x24e1dc87630642 0x3a40a98b971019 0x42404986f70e36 0x2aa400e80170236)) (q (w 0x3c091848708e6 0x2032049c00901f6 0x10b41ac871b0876 0x2314315863d0862) (w 0x46c08483b90126 0x48c24384731552 0x172a049c763001e 0x19840788495016a))) (q (q (w 0x333c319862f0b7e 0xc8424382dd0b22 0x1fda05ac4670ec6 0x2407d86ed0806) (w 0xd7442385d881d3 0x1fdc23189e50c92 0x5c16e87630b22 0xa5c3ff84670e7a)) (q (w 0x3c435387f681e3 0x1ffc07480b50192 0x1fe438886ed1a0e 0x7400b80930e7a) (w 0x3ec13684731552 0x3c08d81230012 0x5e3b18321090e 0x13400b82190b5d)))) (q (q (q (w 0x10245474017801e 0x19d44e58be90eea 0x121c40e8a7d031a 0x3ec36f87630642) (w 0x7600787770012 0x1b7c0a98b970ed1 0x23e2026c00901f6 0x74026800901f6)) (q (w 0x5c44c87670e06 0x3c08d81230212 0x5c008876e802f 0x54c3a6880a803b) (w 0x1bd43fe871906b2 0x214536812d1052 0x2407d876301c2 0x136007811b0212))) (q (q (w 0x48409180110c21 0x4b44514093801e 0x24c0708085009a 0x2407d800f003a) (w 0x6943b7401d802e 0x5d4422881d0b5e 0x5c00e821914fa 0x5e00781210246)) (q (w 0x1d944528aed0cd5 0x3c0918121002e 0x5cc1098c4a802f 0x763b28b41001e) (w 0x7406f825f1a39 0x2d043da8017001e 0x1d9462d80090eca 0x2d0454a89fc803b)))))) (q (q (q (q (q (w 0x29a2026c00f039e 0xc8439f809386b2 0x164432a861108ce 0x2d60dd801d0ec6) (w 0x24e3b185910125 0x1d400885610169 0x3c0e881cf1682 0x22a026c1f7009a)) (q (w 0x6cc50e8033136e 0x5c008893b001a 0x3c02981c90012 0x211c6cc4033809a) (w 0x3142b289390d26 0x3c3b1823d094e 0x102400b800904da 0xcc3b7808b803a))) (q (q (w 0x1dc400480fb0dbe 0xce026800f03aa 0x1dd4141827f0019 0x2400781c90066) (w 0x36443b7400d809a 0x5441dc876911f2 0x24e40a787670022 0x3c3b1800d1132)) (q (w 0x7400b800901f6 0x259c4a4400d809a 0x1dbc00e800904da 0x212c14187750067) (w 0x3c49c80090396 0x24c3b340b5802e 0x1d40dd877108ce 0x3402c88991272)))) (q (q (q (w 0xc8400b800f009a 0x1dd2049c763003a 0x2d442584090506 0x3c3b780930396) (w 0x2407d86df003a 0x13400680591132 0x226400889388127 0x3c026800d00b2)) (q (w 0x24ec049400d802e 0x5c004800f001a 0x1dd42048032801b 0x1b7c4cd884b0506) (w 0x3449d801d01f6 0x31ac004800f002e 0x3c006899b08e6 0xb343bb401d802e))) (q (q (w 0xce00b800f0562 0x212c141808b0ee9 0x34135820d0066 0x2407d86df001e) (w 0x7600e87710ede 0x72019c2b3001d 0x266c019825f0022 0x3c0048017001a)) (q (w 0x1f341418126803b 0x18443ac808b059a 0x134c3e280110006 0x5cc66b86dd0e7e) (w 0x3ec15982b1042e 0x3c006899b0012 0xe00e8b41002e 0x98412e8b410c3d))))) (q (q (q (q (w 0x5c00780090006 0x3c32f82ae801b 0xc12e81ad002e 0x343bb800d0012) (w 0x5842c782428007 0x3c4cb8855027e 0xd416e8003075a 0xc16e88d48013)) (q (w 0x2c2c19089be801b 0x3401080890b22 0x1a945a4835911e6 0x3c42a83ad028a) (w 0xc16e87830ec6 0x360018855005a 0x13542198a790b19 0xd644d083210892))) (q (q (w 0x1a940088b491616 0x1d8c0a2800911e6 0x1e0c42a8021075a 0x3c16e8003132e) (w 0x89c2b94009801a 0x100c37080fb16e6 0x51409f88f3168a 0x265c006800907ee)) (q (w 0xc42a83ad0042 0x7ba001c2dd001e 0x10c46cb82a31286 0x1e2c40a8747105a) (w 0x18f4457832307da 0x160c4fb846b063a 0x255c1ac84f908aa 0xa5c1dc83ff0802)))) (q (q (q (w 0x15436740098006 0x33f455681c702c6 0x11cc37a8829105a 0x11541cb400d8022) (w 0x1944356400f8856 0x251445787e9001e 0x27dc06880d30c7a 0xc8427d8dcd0b06)) (q (w 0xffc20083f7001a 0x241dc83f90806 0x3600180210022 0x71c0b180550d81) (w 0x1b843c68cfd155a 0x11cc004800d11aa 0x8420183f70022 0x7c52a8190801b))) (q (q (w 0x195c236849502ce 0xc84309860d0bb6 0xa5c1a9835909f6 0x11e423b848e802f) (w 0x2604457800f002e 0x23044fb8dcd0c7a 0xc841fc83ff0b06 0x34010800309f6)) (q (w 0x15cc1228d20802f 0x119424784a50ada 0x13ec0108321090e 0x14942848aac803b) (w 0xd467e801d006e 0x7dc03a8a26803b 0x70c47180050356 0x147429285230642))))))) (q (q (q (q (q (q (w 0x7401584870cea 0x23044c08487006a 0x8427d89f7115e 0xd6441f401d8006) (w 0xb601083211066 0x96c1178113064d 0x6ec14f892104ae 0x1494556879b03f6)) (q (w 0x22c42c188bb199a 0xce00182971182 0x12540c786ad1079 0xb467e803308ca) (w 0x743c888210ea6 0x23044fb8981115e 0x5c1d883bb07d6 0x10041fb832109f6))) (q (q (w 0x3401083f907fe 0x151c4cc40178006 0x56c515401d844a 0x36ec01f81011156) (w 0xb1405780ab0d52 0x146c12582bb123a 0x149c12285470b46 0xc9424c812e805b)) (q (w 0x110c00e802d0a3e 0x1e6c3b08b190332 0x1bec1fb846f199a 0x7601084030802) (w 0x1be42d8804900ed 0x10c422a81ef0646 0x20841ff8957001e 0x160c31e883306b2)))) (q (q (q (w 0xa5c20089f7115e 0xfa441f402d8006 0xd644fb88af005a 0x20b400e88331a52) (w 0x5c00680210802 0x12c407a401d8006 0x1c6c016c9050402 0xea443485b5002a)) (q (w 0xc1ac84250f8a 0x841f483f7107a 0xce00189f7115e 0x1eb201bc003023d) (w 0x5545a285950222 0x2a7403a804903de 0x80464a8d97104a 0x115c22a83230212))) (q (q (w 0x26cc00784310866 0xffc1fb835912ae 0x19242c1863d006a 0x136001829710be) (w 0x1662198201193d 0x164230802d0029 0x1f141d485b50e36 0x19a43248029009a)) (q (w 0xcc01b858310be 0xc01083f71a1a 0x20f2016c00d003a 0xdc1ac804d07d2) (w 0xb43a384891052 0x3400e80170042 0x2b43b98154805b 0x3482019c03508de))))) (q (q (q (q (w 0xb401986f5153a 0x3400b801d006a 0x3601083f70806 0x35fa00ec0330171) (w 0x33c11c848f15e6 0x1bbc2328571094a 0x2a7452f854318e2 0x7401a80210f0a)) (q (w 0xcc66d880b0642 0x14fc4b1401d8042 0x24f401583710376 0xc33a803502aa) (w 0x150c1ed8370805b 0xc841ce8075005a 0x20341ac86751016 0x8460a89f7115e))) (q (q (w 0x111c128402d8006 0x15c411c82410a3e 0x7e201bc80d0a86 0x1362b6849712c2) (w 0x6ec026853f1989 0x305423284c1098e 0x1b32026c80d06b2 0x1ea405281bb027a)) (q (w 0x19a40168037009a 0x3054406858306b2 0xfa00ec003003a 0x11ac21888ff0212) (w 0x96406283ed07d6 0xd645ba8d71031a 0x160c31e880d0006 0xc14688c11162)))) (q (q (q (w 0x13c14e81be805b 0xfa44f08431013a 0x160c31e832307da 0x6ec1478003052e) (w 0x19a44068359098e 0xa344fb88af0b06 0x140c11440378006 0xc741ce8075150e)) (q (w 0x1194016880b0642 0x27dc1ac88af006e 0xb6001828d101a 0x18432b83670d21) (w 0xa5c25d846508da 0x1841be808c806f 0x136040815f06ee 0x11bc66d8da91015))) (q (q (w 0x844038037009a 0xde0018b751022 0x2ca026c081153d 0x146c595897b0b16) (w 0x247447181fb12a6 0x2dd46dc871317e6 0xefc48e40598f36 0x2ab40fc800b031a)) (q (w 0x230402c88b10376 0xdc0268ccd09ea 0x843c2802d0102 0x7446e86cd0006) (w 0x1822005c00d07ee 0x10ac218804906d6 0x10141fd86ad17de 0xb600182970772)))))) (q (q (q (q (q (w 0xe742188d630c69 0xde14b86ad082e 0xcd424989770735 0x22bc46089810676) (w 0xc405832113ee 0x7ec542879e809b 0x35ec56f8109101a 0xf3c1e88d4d12ae)) (q (w 0x34c016804d006e 0x22bc6e680cf01a2 0x27dc190863d128a 0x4466d880b0b06) (w 0x1d04403800b0772 0xc010800d0f0a 0x39c554400b95fa 0x119c3cc87dd001b))) (q (q (w 0x21045338a4f0406 0xee400884730fb6 0xb600180210efe 0x1e64026c11b02c1) (w 0x1f8c15a857d0576 0x1860198d2080b3 0x350c02c88b3002a 0xa2401689050fc6)) (q (w 0x15cc293824504da 0xc07c87d50ada 0x22540308d0c80ef 0x1f54030c7e300b2) (w 0x19d2045c003006a 0x1c344e080f50962 0x2aac27387990196 0x15a4045820113e6)))) (q (q (q (w 0x1f5439a87d70f62 0x22e14b80351802 0x1f5404585d300c1 0x2a7401a807701f2) (w 0x544a840618006 0xc01a8d210912 0xcc01e87dc8117 0x1f8c6a180590116)) (q (w 0xf600180350faa 0x1b1c26a82d31939 0x16a406585070e1a 0xc0c4fb87990756) (w 0x27cc3458aab09ce 0x15d4100889f0a6e 0x149c2b8826d007a 0xd454e8c0100c2))) (q (q (w 0x3e43ea87350fae 0xc3f08077094a 0x227c4be403d852e 0x63c43c40598022) (w 0x1e045ce8357040a 0xd440288d670fba 0x1f8c6a189b31a9a 0x23044a2898100b2)) (q (w 0x15a429a88410b06 0x1cd43eb8289050e 0x1f8402180f90efe 0xee425287d50802) (w 0x443ed84730042 0xb2028c003052e 0xf402885710a4e 0xffc1fc87e100ee))))) (q (q (q (q (w 0x10c3ea80f90802 0x2e01083f70016 0x21c2016c0550d95 0x306c3ff8075157a) (w 0x2dcc6578b3f0d4e 0x1f4c3fe84fb08e6 0x15ea01ec0030512 0x135c29389f518de)) (q (w 0x119c24784a50ada 0x160c46c87f90e7a 0xc14b88c11302 0x14417087fe80a3) (w 0xf41438caf100a 0x27dc457802d0512 0x443fe832109f6 0x3e43fb87d30042))) (q (q (w 0xcc170402d8006 0x1e7415a8b0e807b 0x18143dc8a4312a2 0x15e2028c0030b26) (w 0x1edc29384db088a 0x144136826f0ae2 0x23643ff8805002a 0x3102028c0030b06)) (q (w 0x27cc33a86cb092e 0x14448282010a7e 0x32bc3fb8783007a 0xb454e84f5000e) (w 0xfe440186ed01f2 0x1fdc20083ff0806 0xfdc010800b0fa6 0x5b46478746800f)))) (q (q (q (w 0xd8c09c400b82ce 0x56c08c897500c6 0x3e40e2806b0106 0xf63a78a42805b) (w 0x12f4161811b0e35 0x10e408489d1123e 0x14632488b50c96 0x36544f48c1d118d)) (q (w 0x15e415a82bb0a4e 0x236432488b50afe 0x225c00d40558c96 0x27a415a82ed04da) (w 0x194c302821900a2 0xc21c87df00aa 0x14401e8d9480a3 0xc32986050fbe))) (q (q (w 0xf6001864910be 0x29fc46c847d0e61 0x13c426b83ab0b06 0x118465e8b6d066a) (w 0x10e43ef803d08be 0x178201ec003052e 0x160c2c988d90c0a 0xa6c65f88a309ee)) (q (w 0xfdc33a8cbd14fa 0x2392028c00316ea 0x23dc58b82b50212 0x18142f08cbf0432) (w 0x10e42c1859311b2 0xfdc418803502aa 0x247a02ac00316ea 0x23dc58b82b50212)))))))) (q (q (w 0x228c3f640598432 0x184279805480c3 0x103a028c43900a2 0xd465b40638006) (w 0x1ae1e38c850376 0x13c39985f90451 0x1c642ca80490226 0x26cc21d81ef105e)) (q (w 0x255c21988150e8e 0x177c2998d530772 0x285c18d83590c4a 0x20a444586310ffa) (w 0x13e14b80030fda 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1338782651207984607975840436797446),(1,63),(3,1491033),(4,4665404853774749429979491301253199),(5,13208904645169312817187),(6,8670987630975827435635),(7,57495885414881359612628855841601699910),(8,1892467),(10,9298280538107340922913),(11,55012581616815519832940623),(13,1425470),(14,616559428273781602318870601807),(16,1491030),(17,1523798),(18,11745173639),(19,10200817688),(20,1630431714076123171),(21,1035927981598785704),(22,1053937431097843851),(23,127005808255091),(24,8633508622643940016154),(25,1121525515335098482),(26,16711491698),(27,142352917359801456380702724950153067411582027900683802620100493318),(29,480375747824641630546049450098),(30,579425760603833660335813566555),(31,788214607454060689),(32,626472617337898586925089407001),(33,10201276494),(35,1040432131384664230),(38,6936818041063652696178),(39,4746653334433238211167409484193810),(40,4665407340838055991526506843807776),(42,39049784433510927103208573570973900832),(43,14832787611),(44,8458346693065245050021560651055195),(45,14832722063),(46,56825823015510043947835531),(47,100948885025056634167320590),(48,126454038577241),(49,53332220174368),(52,76473745627638674627035222),(53,5050889498739107202070450058747930),(55,93696215524046854884212761),(56,3549773290370875249061261381738522),(57,1121523313224900780),(60,1139532211961094177),(61,129204361502859),(63,52896887902251792209158279),(68,12214255649),(71,76170960752379715302793312),(72,495428948319420442),(74,1139547609687826589),(77,846853145309220565352855535686),(79,8670843515787281514610),(80,127005338452103),(81,128658296397920),(83,66496713050082214595928203),(84,4464548962834483437600),(86,1121525515335147634),(88,116010826260627),(89,138555109113945),(91,9335174024612338540658),(93,4058720593762628927517),(95,75263491412736369298186390),(96,1117019716349132998),(97,115456573587507),(99,626472924144790091141651251296),(101,272377035367352240360762130461),(107,100617461899411),(110,6863013050369298194547),(113,5030607081276072645110301576380448),(118,103367400738063147178860569),(119,1121515617918664857),(121,1035930730981941362),(122,1139532215182966941),(123,873798944500670602),(124,1425561),(127,3935238127690842962966696223195270),(129,42041886221535592520729387290466631795),(130,1139547610090774642),(131,1035907085038501920),(133,856683826994317094600625569815),(134,13355938164155175542861),(135,76473745605108581929427058),(142,1139539910086467659),(146,98967791960232),(154,1139514622124294298),(155,98967590625448),(157,828762948831117480),(160,124806315163794),(170,98967590600818),(176,6936818041063652671602),(178,80273610948643),(180,103367622153040725921095702),(183,873790146729820294),(184,873792345753075846),(186,124804368777350),(187,9003006506854553919602),(188,873791246241448070),(189,873793445264703622),(190,873797843311214726),(193,1139513522344231051),(195,480375747824641632745609609330),(197,98967590600871),(201,12987052816778924777545),(203,9334876759545047335026),(211,1053944579131539611),(224,87971266215951),(230,34760676007492755315474454),(235,8670987639222433071242),(236,70729097265501268822294642),(237,6899906538517992513686),(238,1053944579064422538),(239,4058562952382038409241),(240,138550948626528),(241,130304208887976),(243,1139547609687761010),(247,117269494288334069109948482),(254,30225580726326077035724806),(256,1139547609688113266),(259,506401641288477417215534848260999970512915),(263,623997043918442713819720876147),(264,100617462112370),(266,102816485367922),(268,102816619585650),(270,102816350888050),(272,12986944727088460570656),(273,56524034363537195648860302),(276,3984978655114472964138),(280,126454307012641),(281,1053944579131301984),(285,579412160151573109645746372664),(294,896344759402822721950502879306),(297,3800425643785434152982),(313,5132066193687278618573789006282848),(316,42041885968972851410643370355322183705),(318,10048938925954564212651058424527072155539796664346),(328,3449203),(331,67),(332,75264671999860084890083478),(333,15167537238),(335,1414163272303001642),(336,8671010148973964288114),(338,562081301574764766021884788850),(339,134155586969714),(340,16912711773),(350,4612199489264155058205),(351,8486524694388450672815),(364,9150580439647852961854),(367,1058473471284674674),(370,23623024669),(388,138555109695602),(391,626472924513724970416416686112),(398,32342566113845914806902846),(402,134155586928754),(404,12618117929805699014681),(406,13423403142),(407,100061464215606),(414,58492806411720046517302208087007551558),(419,12986944727089064566861),(423,1121496924274450528),(431,9334759629665683824691),(436,1139527816330846322),(437,12322920488329584156742),(439,67963555881682433734205539306254295058),(441,9003029023752843591794),(442,34760417753075723381891134),(444,14832722058),(445,563010433809350715),(447,58639359318884576983597190),(448,9298226494914899878030),(475,720662262109552779),(482,14228807826),(483,495428948319354906),(484,103371643597288691664085014),(485,6863017558368448749683),(486,10470228001),(492,136352529449062),(493,124257364779122),(494,7859263322892843270280),(497,122407096840672632358789126),(521,623996738808953413256253784096),(522,465522895143708307142464802077541291606022),(529,62476231120297846563851675032787419202),(545,74962071826252134035554418),(547,1139547610627408053),(552,1099007517198622834),(565,3948013103325702045758),(567,129208120270962),(569,15436898419),(580,15705358447),(591,139101979648157),(603,128108541313192),(609,4243246565351491977242),(610,128653061865505),(615,1121496924475826326),(617,129205704024239),(620,626464155263088733333204762649),(623,309521583886109006670890401854),(627,5132066197616287397210596090118258),(631,1135036313881903276),(639,4464548963384239259680),(647,97863179329587),(649,1116992773615460380),(652,134705409581170),(654,134155586912370),(656,134154512908402),(657,134702188298408),(658,124258908258418),(665,3514715),(668,1058470169796796589),(669,13724936101522781667380),(670,13724936103172250435636),(671,139104933027954),(673,136905640812658),(674,1135043453593067613),(675,139104664068210),(676,4058752127208639676454),(683,9298276030114096889970),(687,206716307021912),(699,569490201246384475357829546063),(705,27918188606),(713,28991930430),(714,14351864145614343323654),(719,98967590600790),(722,224856839192610),(725,544992185666748472),(726,3547451),(730,4058720595413104574493),(738,1932160244524965910),(742,7674624745370176069774),(745,1139547609419415666),(747,1040432681274695833),(750,1058472917166243954),(751,846851936235817990384456908807),(752,940931153109909574209830871072),(753,37782990583552574814142496),(756,76171514168215470156292129),(758,3547447),(771,1040432130579177622),(773,96722588838731324974399520),(774,14942313105852063088706),(775,80273610948709),(776,1035908187906162790),(777,15052993570294320398402),(779,921139219441970303187357958226),(781,12618009843415447429145),(782,12322888965331752706122),(785,139100771664029),(786,3514703),(787,3187027),(790,111829881547431942942285874),(792,3514711),(796,1040434330609311919),(803,702641815480746012),(810,1053922586415644778),(814,1058472919313989746),(816,3481959),(819,3383659),(820,3416427),(824,824242854582894678),(825,10201284641),(826,15705358563),(829,76171477238698530483658866),(831,1121511768218574962),(842,9003029023753044934770),(849,139100771729565),(851,6510297169),(854,2028466290842674116885172300431366),(856,2028466291749516060052333485178886),(858,614065411651234180101860474912),(873,1139547609016713330),(896,4665206776114060220146751226658822),(900,3164432265190642468376741522423867),(901,842266599142613106),(910,13208413748962376998991),(912,833266548525547670),(916,8486380526417171955744),(918,837749804301860922),(919,833266547921461338),(923,80273610948686),(925,14315123807345938333762),(927,80273610948698),(929,80273610948704),(932,842261101517365390),(938,13356510187279354781770),(940,1134987379708313724),(941,85768349900827),(944,1058472917770231922),(953,129207784300717),(960,13651644583309428244530),(967,76171477279255117258129522),(973,136351924822074),(980,9335174024613009457266),(992,103366643826845),(995,684594975807381527),(1012,24831221861),(1015,1053968764360220768),(1038,842273746773524594),(1039,101167351881842),(1041,1116991675178483801),(1048,1121515066753458290),(1056,1884271),(1058,124806851911818),(1060,136354877743200),(1065,109412029908202684592807978),(1071,27716862014),(1072,4464607518977232977976),(1075,4464634543873532084280),(1076,4058720595962860388384),(1077,4058720593763837132832),(1080,4243233078742872473638),(1081,100617260703894),(1082,544999333499174974),(1083,4685796227187585439156907138277398),(1087,842274297670066290),(1089,828762948495417479),(1090,846779546565165170),(1092,75264635322574957228515506),(1093,28723494974),(1097,623996741834566266351730892914),(1098,37783212003031553757659196),(1101,130304678666394),(1103,139104596893867),(1104,1139547610761625714),(1106,80273610948694),(1107,1022413333821800586),(1109,3514721),(1111,3481935),(1114,3383643),(1117,3416379),(1120,28186624062),(1121,127005875364010),(1122,103367400792108542871592982),(1124,3449175),(1127,96218878427275),(1128,1139547610493157490),(1129,1040432131183337622),(1133,1121511768487010418),(1134,136351656443961),(1136,12987052816778052313120),(1137,8338874179505261527154),(1144,139102986346675),(1147,8670816494190054449266),(1151,1179729),(1157,1044962120432017583),(1164,824258247879999602),(1165,1121520564311597170),(1168,495428397959561242),(1171,10470162465),(1175,83569393999953),(1176,3383667),(1178,1711436585058926652),(1180,842273745968218226),(1181,102816753819802),(1186,3416435),(1187,886420685468218481171663437894),(1192,495430047898206240),(1195,3948017612972844769342),(1196,124257498996850),(1197,13356005718149586182223),(1202,11745222734),(1204,626464155263088733882960773152),(1206,139102986403957),(1208,3481963),(1209,139104060407989),(1210,103915594293390),(1214,1035929631336030378),(1216,3449191),(1218,100615380688935),(1219,136351858401432),(1220,109411845440759197577207819),(1224,1139539361203134578),(1225,1121523865061089449),(1226,127008761110703),(1229,842273747041992818),(1231,138548129570909),(1234,136905573990569),(1235,37782990583552575351013408),(1238,4058720595963397259296),(1244,846779546564911218),(1246,11806479191216153165853),(1248,9335174026808475754610),(1252,436899747296043070),(1255,107214867447922),(1260,222108060123170),(1262,1139547610090717298),(1263,16376160370),(1264,4058562950183015301142),(1265,707149264204210315),(1268,846779546565034098),(1269,12618036865563303231567),(1271,115461405974642),(1272,1585320401054588960),(1273,134155587002482),(1275,28455059518),(1278,56524034345510701504708722),(1281,1121523315976634537),(1283,6936818045460558168178),(1284,9297996768449863204960),(1285,837717913363759136),(1287,1139547605325471858),(1288,1425519),(1291,12618090910408166268998),(1293,1139544858694164594),(1297,76471716269595242729095282),(1299,1504255607157866510),(1302,911232676665519231981255786568),(1303,57128423450335020332531856),(1305,1121530463070388391),(1308,52896887902249042893193350),(1316,1139544860908806325),(1319,4280162599537480450110),(1320,909408),(1321,136345482371159),(1324,1139531664151781490),(1325,102816619602077),(1326,1139539913106366621),(1328,139104597278893),(1329,1139540460714762354),(1330,1121530462130856089),(1331,4280162599536138108978),(1337,581890458266250536891381235826),(1339,579424551825678095579509506183),(1342,124257364795506),(1346,1058448728716075162),(1347,11745214507),(1348,129205167079563),(1349,519988618163458103130183942200),(1354,100616455217266),(1355,127005338247303),(1358,1121515066619011186),(1360,14564352146),(1361,10201727009),(1363,1121530462466408600),(1365,15234646127),(1366,129207784259722),(1368,9002443503568106971187),(1376,56220806680838876946743352),(1377,810742502202212385),(1378,11745411168),(1379,56220806491675595687542816),(1381,102816686727334),(1383,100617059156103),(1384,127005338443921),(1385,7158124910807975280774),(1386,8523413684433464967302),(1389,9187577553473695580328),(1392,129204025663563),(1402,84122774093914),(1407,85770296361021),(1416,824256600088977543),(1419,102816283992218),(1423,1053944579131539622),(1428,990878239617589387),(1429,14832787602),(1430,1139544861848338604),(1436,85221144526906),(1443,11745247375),(1454,12765628834750780792858),(1456,65288156192370657376477319),(1462,10201538649),(1466,16644243545),(1469,1053925882802675799),(1475,12550791307),(1476,102816485187731),(1480,1103511113872875695),(1489,11744370703),(1493,1139514622124294240),(1495,9187577528183787217046),(1496,1139535512979595432),(1501,1139541010403442861),(1502,9335151504415446753448),(1524,1121521114201645228),(1526,15827801854637481967630),(1529,86321931640974),(1530,810742502202212376),(1531,1053941280395296874),(1532,824254950418882710),(1536,98967590600782),(1539,7181434955),(1540,69520392784293127911522438),(1542,702641815480746077),(1543,98967590600800),(1546,15704383584),(1551,9335174016363987919017),(1554,12322888959833724805134),(1556,96218609991815),(1557,720660613043437703),(1558,788217906056077447),(1562,6863017558368784269427),(1563,129204697268392),(1564,1117019716349010086),(1569,129207784300683),(1577,1058470169796780170),(1580,85768417263649),(1583,15571148995),(1597,47153420122713057395195936),(1605,8634098644228005576842),(1609,720660613043462279),(1612,10469621793),(1618,9335151500564874297500),(1622,9335174031757284933784),(1624,1139547609419407541),(1625,1134990677303369817),(1630,128653061865561),(1631,837753100084912186),(1632,702645111263797276),(1638,129207784399023),(1639,103371643597287042329468950),(1642,1058448729051619497),(1645,15435948128),(1649,136354877866095),(1650,1139531664017686696),(1657,56825306493165181198278796),(1659,1693489809534648410),(1660,5756041752418271895585),(1662,15772016779),(1670,1917039),(1671,5755879600288879542334),(1673,4464575989931483578424),(1674,8707705472140105195665),(1679,792340264944765192415224463392),(1688,102816082665487),(1693,1116958684191637536),(1695,58639802162356030840946826),(1697,138544975421518),(1698,1121496924475957398),(1699,1040455772025577647),(1702,34760676011998004210286618),(1703,824258249557745814),(1705,12765664862997775466522),(1707,1139547609688113333),(1715,1058470170803470504),(1716,96720928460580076518834208),(1720,1117019716348928166),(1725,35063092015407191892148274),(1728,704545),(1734,15827770339336567513162),(1737,96722736412686113674035232),(1739,100949364703452945466384398),(1740,108203325485547936780312655),(1755,74961887021006234675822620),(1756,495445990749585437),(1766,4058675554468357455894)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2076481 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x25c02783ed001d 0x14cc6a986250772 0x1fb440583591116 0x13e00188290ffa) (w 0x36c0ad81c11b2d 0x333c004806108aa 0x202c21d8719009e 0x18c42998d530212)) (q (w 0xee444589570c4a 0x1f6c3fe83590fda 0x2b2a004c0031052 0x13e14189930362) (w 0x56c5f98c2b15a5 0x10ec07c871919fa 0x354c21586f50212 0x2431885330c36))) (q (q (w 0xee43c587c31116 0x1de00187fd0fda 0x3441ff83f90e01 0xe546e683ef01a6) (w 0x1e2c44580770c62 0x1ff43f683b900ea 0x364a03bc8410006 0xc0ef408b8006)) (q (w 0x24e0d08a94811b 0xbb204bc00304b1 0xc4d6409d8006 0x2ae00189bc814b) (w 0x2782057c003134d 0xc42f40b58006 0x34600188668173 0x164a06fc0031391)))) (q (q (q (w 0xc46040e18006 0x3a6001858281cf 0x27da078c0031115 0xc4ab40fb8006) (w 0x45614b860c8203 0x184a08fc2970e75 0xa5c2ca4127852e 0x4ae14b836e8253)) (q (w 0x6a096c00306e9 0xc435401b8006 0x4c614b8422825f 0x21c209cc00310ed) (w 0xc527413d8006 0x51600188688287 0x7f20a3c00310e9 0xc44a4153852e))) (q (q (w 0x59e14b83e282c7 0x21820b5c0030b55 0xc27f416d8006 0x32e14b80ca82e7) (w 0x343a0c4c00312d1 0xc68f418f8006 0x6560018d4c8323 0x35a20cdc0030c15)) (q (w 0xc129419d8006 0x6a60018228834b 0x31ea0d5c0030639 0xc69d41ad8006) (w 0x6d60018950835f 0x104a0dbc0031b6d 0xc53341b98006 0xc60018030837f))))) (q (q (q (q (w 0x20e0c00309bd 0xc26c4001852e 0x72e00185b48393 0x11aa0e9c29703dd) (w 0xc35a41df8006 0x2a600180a883cb 0x15220f4c0031a25 0xc6e641ed8006)) (q (w 0x73600181cc83df 0x2b1a038c00300e1 0xc50541f18006 0x7f600185e283e7) (w 0x2a2a0ffc0030e51 0xc38442058006 0x10600180408413 0xcba105c0031581))) (q (q (w 0xc037420d8006 0x84e001827880df 0xb6210bc00304f9 0xc083421b8006) (w 0x2ee00180ba820f 0x35ea071c00301c5 0x46c4cd40038006 0x34406180b4843f)) (q (w 0x21041508d0c8187 0x89e27c8d96844b 0x286a019c0110065 0x18c3f142298a8e) (w 0x8be094811e845b 0x19fc13f80b11541 0x198407d40b19062 0x1d640cf801a846b)))) (q (q (q (w 0xad40da419f8242 0x7661368a1103b2 0x230c0e780f711a5 0x48c0908c8a839f) (w 0x261c06d881d1272 0x8643e781cf03b2 0x73e3d6867b0cea 0x211440e819f1271)) (q (w 0x86433d81cf1512 0x281c133419f8f5a 0x7aa0e7c21910fe 0x71403d80670702) (w 0x1ee003822c80cf 0x2b520e2c35d1311 0x273c0b841d983a2 0x772017c24f005e))) (q (q (w 0xbec0ba802f03ae 0x351c00d402f82e2 0x5d4017877d03af 0x75a017c17105f2) (w 0x75e0ba817105f2 0xb2417c81d9088d 0x7740ba80c083bb 0x5c418282f903ae)) (q (w 0x62a060c02f02ea 0x317c25181c30362 0x5d406082f915aa 0x3060eb802f02e2) (w 0x195426b81a90f61 0xbe40ba81bb03b2 0x1cfc0eb802f02e2 0x5c2017c0c10eb2)))))) (q (q (q (q (q (w 0x6420a40c18f62 0x1f340b4840111c2 0x12415d87cf13ba 0x14940fd8921053e) (w 0x18c445585ad0442 0x229419080f101c2 0x183c0b281bb0e5a 0x30427d82fd02ea)) (q (w 0x5c439f802f0c22 0x3c41ac8d8c8093 0x1242698655114a 0xbc30880c109f6) (w 0x1ef400d81710e7e 0x7f4103404982e2 0x4541c786ad0d1a 0x10041ff83f9001e))) (q (q (w 0x231400c87430442 0x2294190812d0772 0x18c4312860f02ca 0x39c14880f10a66) (w 0x1f140e8872d09f6 0x3ec324897110a6 0x13ec0dd80490172 0x1cfc01786110182)) (q (w 0x692007c1710036 0x3043a188a5002e 0x6c39f802f0c22 0x6617483c6802f) (w 0x10a41cb845b0e85 0xee44fe872d0032 0x69407881ef0c4a 0x6ec00b88a50642)))) (q (q (q (w 0xbc30880c109f6 0x1cb200bc00f0e7e 0x14940fd82ab1242 0x3c4299810b025a) (w 0x53c0848743114a 0x5d40dd8017018a 0x184406084fb05fa 0x5c439f8075005e)) (q (w 0x3c2007c00f02a2 0x5e27d832117da 0x18441d48c251149 0x30427d80f10c4a) (w 0x1ef4007802f0c22 0x9ec0b9400f82e2 0xbe44f88c28033 0x622024c271012d))) (q (q (w 0x1c8413440c18866 0x9dc11b809c8217 0x242c00d409d8a7a 0x5960278c1e829f) (w 0x14820b1c52702c5 0x11720b8c2450472 0x2e1c07c4173933e 0x1d2404080f88353)) (q (w 0x46c64981a90caa 0x6c601f80f88353 0x33cc0ebcb2b13dd 0xb45fb80bd014e) (w 0x6944148ad10022 0x195403280f9000e 0x6c406280d501b6 0x45c32a40a78fba))))) (q (q (q (q (w 0xf12053c0a70232 0x4b447180d587ba 0x1ffc0d186751052 0x3e4567800703ee) (w 0x36403e80390fba 0x160d480a7000a 0x1c6a03ec15101a9 0x13143688157000a)) (q (w 0x1bba002cd8102a2 0x359c65e40a7925e 0x14441a884bf08ca 0x1bb41dc842b028a) (w 0x192449888b50dd6 0x1e406ac6ef08c2 0x29c0bf854d0866 0x1e62938b750a7e))) (q (q (w 0x50c33b84671459 0x163427884d50172 0x2974169866516f6 0x10ec21b86d9022a) (w 0x2db437683b901aa 0x1bbc1ff83f90de2 0x29c0bf86eb0a9a 0x9c2938b750a7e)) (q (w 0x1e63778cb300f2 0xfdc5ba8165000d 0x2dd42a6807917ea 0x231203cc6ef1966) (w 0x1ab41908493003e 0x44400886e900c2 0xffc1fc86db0de2 0x29e37581950dde)))) (q (q (q (w 0x24ec2c481e30561 0x10ac0538cbf026a 0x42431885331302 0x32cc0ca80f101ce) (w 0x12944d285710dde 0xfdc5ba80790ada 0x29e37586ed0772 0x4437484fb00c1)) (q (w 0x2fd2053c0a701ab 0x4464d28d5714c2 0x1e40888433014d 0xfdc5ba86ef1966) (w 0x45e017801a814f 0x44405389f317d2 0x1e42b886ef1966 0x123a08cc3f716ea))) (q (q (w 0x4640308321046a 0x15b425286eb0dd2 0x44405389f308ca 0xfdc3778cb300f2) (w 0x221208cc00716ea 0x236a09ac27f03c6 0x4d4273893b00ae 0x15e4f98bb10b12)) (q (w 0x44408c8aab13e5 0x1bbc6598079014e 0x7f203cc3f716ea 0x1bbc01380a7925e) (w 0x35606a80790dda 0x1bb402a803d00a1 0x1c06a80790dde 0x10e27a804280a3))))))) (q (q (q (q (q (q (w 0x3302028c02700a2 0x214c0dd862305ca 0x440348061197a 0x3a445586690fa2) (w 0x2dd41fb8cb301e2 0x100c3f280230042 0x100c3f280a700a2 0x84011804f00a2)) (q (w 0x1445ba83f70806 0x44c1b5822e80ab 0x3343568d530856 0x18419088c50192) (w 0x201c3a087d50022 0xee402883fd080e 0x14cc31886250fee 0x1a602a87e701e2))) (q (q (w 0x5c025822b0001 0xd64429862d036a 0x2dec07680c9019a 0x11cc6298321118a) (w 0x1f54008818300c2 0x1fdc127874100a2 0x251433480f10c62 0x1a43cf87e701d2)) (q (w 0x2dd41fb8cb1181e 0x3b4045400180aa 0x1842bb8321197a 0x1443de87d50022) (w 0x3c431887f70772 0x1e7c3f380b90bfa 0x4409805500d2 0x44030400180aa)))) (q (q (q (w 0x7bc3f387d50642 0x33c00bc7f70772 0x1f9c02880010f0a 0x1234024400180aa) (w 0x280c067806103de 0x17b402784650f0a 0xee4070879f0286 0x1f9c02887f700d2)) (q (w 0x44d2852700aa 0x5a000c3f716ea 0x3604028840301d6 0x14fc02b40018002) (w 0x167c0f380178ba6 0x84011804f1062 0x1642ff80aa8093 0x99c6608c8b04da))) (q (q (w 0x52408d8123103a 0x1f9453e84390242 0x20c42cf8b171b02 0x8c0108219009e) (w 0x14420180491966 0x12600083f716ea 0x6744e080c70ce9 0x2e40da85fd056a)) (q (w 0x174c29f826d13e6 0xfdc4188c0f03ce 0x1245ba8001006a 0x169421e81268097) (w 0x17f435082770bc2 0x204c15d80b9036a 0x201c3a083f70096 0x1443f383fd080e))))) (q (q (q (q (w 0x1243cf8b750fee 0x2eec450404b800e 0x9b40da404f9756 0x2ce408d887f15fe) (w 0x303c58b804f1026 0x1241fb88310432 0xa545ba8001006a 0x5c100404b8096)) (q (w 0x12e0258006802f 0x25d44ca8067114d 0x6c1a78b470342 0x28e40128086809f) (w 0x9600d834f168e 0x2a8c1e68ac300da 0x12c0a883f71062 0x1245ba8001006a))) (q (q (w 0x4466d4001800e 0x602180008093 0x143a021c2bb0119 0x64416404b83f6) (w 0x6e2028c12d1016 0x202a020c7d50082 0x56402ac7d5025a 0x18600086730022)) (q (w 0x29413d80c10fe9 0x1fcc3f387e5015e 0x1a666787d280cf 0x19c00880510081) (w 0x72440240418002 0x1fdc40185290436 0x4033804119ee 0x1e2a020c0b90d26)))) (q (q (q (w 0x1463bf8783025a 0x104030c0611b01 0x1040088ce28083 0x19c000801880cf) (w 0x122033c0410092 0x106020806702b2 0x6ba024c1970525 0x12200cc0010032)) (q (w 0x2114079893910e6 0x29f410c8a8908de 0x6842378d708093 0x11bc42440678036) (w 0xaec409818913e6 0x5b406881b50a4e 0x2bfa03cc8110f3e 0x211449c81b50236))) (q (q (w 0x3cc0248a89033e 0xa5410c8a7d08de 0x9ec020800100f2 0x59a024c0191022) (w 0xf541f8842d019a 0x8dc15d853b0766 0x2ce40a58a7680f3 0x26e44f48885130e)) (q (w 0x1e43cf8a7d039e 0x8dc2d289d90d1e 0x6d43188533056a 0x1fdc02480f101a2) (w 0x201c3a080410002 0x64408827b0fce 0x336c0338c148093 0x64024804100cf)))))) (q (q (q (q (q (w 0xb7c18683248093 0x434358407988de 0xcdc28e8465038a 0xc641f781df0762) (w 0x203460385df029e 0x1294293884900f2 0x34431286310cd2 0x1d0407880e902da)) (q (w 0x1e7c3ea8811100e 0x9ec3398d810002 0x1240ac80671022 0x6cc04340678082) (w 0x2b0c0ea80531126 0x24e458b814d01ee 0x87c08d86a314b6 0x5643de80670432))) (q (q (w 0x1240a88aa3079a 0x11bc09c40498082 0x3c42e280c280a7 0x1d840c685dc80cf) (w 0x18cc2f6801b00de 0x336c02983190652 0x9d401080cf00ce 0x33c0338c150f0a)) (q (w 0x2044010878504ea 0x12402080010032 0x14e16581608033 0x56400c406f854a) (w 0x4528806680f3 0x9d401080cf0082 0x6404480791022 0x403140198092)))) (q (q (q (w 0x1ba401386ef0083 0x1f9a00cc019004f 0x2c400c404980c6 0x1b4c5078aa080f3) (w 0x8444444087802e 0x1cc09d85431236 0x22e4ca801a80e7 0x296c052843b0e1d)) (q (w 0x23601187e50fce 0x42c13385231465 0x6140c08ccf018a 0x6413f80f10c62) (w 0x99a053c001011a 0x3143f1843311e2 0x1f540e680af014a 0x9fc04680a70fa6))) (q (q (w 0x23600080110032 0x14406781cd00d1 0x3c4318808d0042 0x1f42034c0110002) (w 0x202a024c0010092 0x1fda046c12d00c6 0x404680a780c6 0x3514028408d8092)) (q (w 0x2ab452e81370c36 0x119c00187dd03f6 0x1a340228617013a 0x74c08a870d0252) (w 0x350c21a84370876 0x324066831f0866 0x285c05280af018a 0x1f543ed83b9039a))))) (q (q (q (q (w 0x12404687350fa6 0x18c42fe89450fd2 0x407880b901d2 0x4423980190ab2) (w 0xe008884100d2 0x1fd2022c4650115 0x11bc58b803d010e 0xa6c3f380730432)) (q (w 0xd401080230fca 0x9c4109403d8032 0xfc455880b48093 0x18c43c280cf04e2) (w 0x1e4020806981e2 0xc01e80190a86 0x1246a140878002 0x1a405280870efe))) (q (q (w 0x1e42a1803d0002 0x1f4a024c0190006 0x40248079814e 0x6429f81168093) (w 0x22e237808a810f 0x17f4333804512b5 0x1ef43cf82bb0336 0x6429f830e808b)) (q (w 0x6e019801a811b 0x2bc02080870fc5 0x119453e40418002 0x19a4406804512b6) (w 0x21c40980e90116 0xd40aa80410faa 0x2bc03d40418032 0x2bfc0fd87c0808b)))) (q (q (q (w 0x6d405a879f056a 0x204c06782710086 0xa2c04680450f0a 0x12401e80010082) (w 0x1e400c8003006a 0x10cc052403d8002 0xf400d8d0c8083 0x1040f3403d8032)) (q (w 0x8b2020c0190002 0x47a021c001015e 0x11041d2809b0c4e 0x4bc46488af06d6) (w 0xc8407380fb014a 0x1fe43fe8805008b 0x402187e50fa6 0x1060aa803d0082))) (q (q (w 0xc00c80350162 0x19d44e0820a8087 0x43c4f9805704da 0x6401a853f03ce) (w 0xb2c15440498f7a 0x9202bc05911ee 0x2824083806d02ba 0x2c40aa80490002)) (q (w 0x19d202cc019006a 0x3a402c8a7d00ae 0x10c3fb80491026 0x6401a80b102aa) (w 0x1a9a021c03d0006 0x296452481f10412 0x4052812f0866 0x692024c0190a86)))))))) (q (q (q (q (q (q (q (w 0x1e4c3f18057819e 0x1ff202cc021105e 0x2bc3e987f9008a 0x84000804900b2) (w 0x116001803d0086 0x150c02280690fed 0x6400180210002 0x6401a80410086)) (q (w 0x15c3c240038006 0x400187d51016 0x21040218021007a 0x13c00c4003807a) (w 0x5640438aa302a2 0xc00c803500e6 0x84c1368aa6807b 0x2b4034801514b2))) (q (q (w 0x19cc00c80010a86 0x4401e8089079a 0x32b2020c0031b02 0x10e00c853f05a6) (w 0x12c32e895b0989 0xfcc1f8818d0632 0x19a42f688c9012e 0x3a407080e7016a)) (q (w 0x56440987d504e2 0x104561828b0086 0xf3401e80890f8e 0x43398011006a) (w 0xf60018d810032 0x56400c801b1829 0xa00dc003007a 0x9400c403d80c2)))) (q (q (q (w 0x2c4561815900da 0xd41e68aa302a2 0x6600c8003007a 0x56440581a50fa9) (w 0x400c80890f8e 0x9c00d80031b02 0xe44d8d148003 0x76a00cc1a1008d)) (q (w 0x6e00080230ce2 0x18e2012c0f50129 0x6c0104027850a 0xf602a87f68037) (w 0x3e400680db03b5 0x3c55640418002 0x2fe461b80d71886 0x1dcc06e800101b6))) (q (q (w 0x407c801108e6 0x10cc4b68d428087 0x19244f880a5037e 0xa7c15a803d0172) (w 0x14455682030376 0x10c0038cfd03e6 0x407c80e91176 0x8c008884108e6)) (q (w 0x10629c8040807b 0x11cc00080f9007a 0xa041e5403d8022 0x7ec31640458002) (w 0x100441188331a9e 0x407c80450046 0x30046728d4e808f 0x29409684331a86))))) (q (q (q (q (w 0xa6453240498002 0x8c02483f7008e 0x3a44a280f9008a 0x251a022c00101b6) (w 0x1ffc397832108ce 0x260401180450fa6 0x11600080db01ce 0x11e3c0835f1a85)) (q (w 0x1c024c12d0fed 0x20cc1ac861c8097 0x13e2008a530fc2 0x133c61a8103041d) (w 0x41fb804f050a 0x122400480f10c4a 0x57c2e640558046 0xe7c47f870d12ca))) (q (q (w 0x15405d812f00c6 0x36c07c8045030a 0x11624480090002 0x1ed469f826d0321) (w 0x15600081db0386 0x15cc69f8305096d 0x2fe41fb804f050a 0x88a02bc00101f2)) (q (w 0x15402b806312ca 0x245fc8045170e 0x17f400080f901b6 0x122407886250172) (w 0x30d2022c03d0022 0xa14132856f047e 0x123c408818d094a 0x41908d99027a)))) (q (q (q (w 0x39c4c087d50fce 0x6341428aca80ab 0xc846cc813d1022 0x202c3f780550faa) (w 0x402287e7101a 0x4424480e71302 0x11c3864045807a 0x14405d80a500c6)) (q (w 0x12240748945000e 0x114010803d0022 0x202c0258020807b 0x1f54022803d0022) (w 0x1040214021807a 0x44239800101f2 0x289c5d1813c807b 0x2fcc39b40418642))) (q (q (w 0x326436389e30102 0x360407c80dd0082 0x406d8021000a 0x10601e80110012) (w 0x10e1908d31144d 0x3264363811b0005 0x2402081db0086 0x4400080f901b6)) (q (w 0x189401e80211b02 0x44420400381e2 0xcec01b40038006 0x7c04c83cf0ab6) (w 0x18b409e848f0286 0xee4462812d0202 0x26043ea87f70642 0x18943188533128a)))))) (q (q (q (q (q (w 0x39407880e901ce 0x1d040108d810002 0x1fbc406880b100e 0x28c0018011007a) (w 0xe0088003007a 0x7e363812d0d95 0x1dc06f805f0985 0x18943ed87a50ffa)) (q (w 0x4240d8403781e2 0x1e64062803d80e2 0x2246c0812d0792 0x4407886310042) (w 0x3e40408003000e 0xf43ce40418002 0x7c040804115ea 0x3455681bb006e))) (q (q (w 0x407c800719fa 0x2246c0801108e6 0x4442080210006 0x4ac2548126801b) (w 0x123c1de83b506aa 0x27ac667861d0752 0x18c4312800b0642 0x119c073898101e2)) (q (w 0x46c062803e806f 0x32643e98041039a 0x243f4801f006e 0x3e40748945000e) (w 0xc6c080110002 0x1224010800d000a 0x1f52004c011001a 0x846c080070092)))) (q (q (q (w 0x44004880b0006 0x15bc24b8b1e8007 0x2a742a180ad054e 0x106c56d4009850e) (w 0x361438a9d0a86 0xb442a384511321 0xaa008c00314b2 0x27cc53186750996)) (q (w 0x60452c82d10a8e 0x614004401f8006 0x2600080f90006 0x127c07a80ef016d) (w 0x86001800103ce 0x3601a800d0001 0x14fc4e086750d29 0xde00189cf021e))) (q (q (w 0xf635881130d85 0xd1c2af81930bbe 0xa41ac810116ba 0x1b1c36586d5133e) (w 0x2a40d74029800a 0x27cc2c54041841a 0x10e00189590a8e 0x1e3c277830b0659)) (q (w 0xc23787610086 0xd643aa4045830a 0x1462c89730086 0x10421982a91932) (w 0x3a43348007031e 0x54a023c0231a1a 0x36e404880d3037a 0x1d6c40680670572))))) (q (q (q (q (w 0x1fdc3cf87131022 0xc023880711ba 0x1c011820d1a1a 0x7dc0d1817c808f) (w 0x40408bf313c6 0x1944f781328093 0x5241f88ad30762 0x2fcc02480c501b2)) (q (w 0x56c01180030102 0x102024c001017a 0x2e434986490052 0x3c429986310c4a) (w 0xa668680e90cd2 0x69c01488dd0475 0x11c0ad80110092 0x11468680f10c62))) (q (q (w 0x61400c83d9000e 0x8c00080f90302 0x50461c4011890e 0x40d085d70126) (w 0x6642ee40458006 0x11e00184430ec2 0x149c38f85130ac5 0xaa462c8ca50396)) (q (w 0x63c020843308b2 0x343405c8693000e 0x3e40088045008e 0x2a1a024c0230002) (w 0x1e7c3898db90466 0x11c68680490fee 0x12600080f90022 0x11400380410045)))) (q (q (q (w 0x5ea025c00101f2 0x5545f98a97005a 0x3e40018ad10102 0xb40b740518002) (w 0x12840cc81a30316 0x10d45f98131094a 0xd1c18c831b00ea 0x77c113845d0aea)) (q (w 0xa436586c70daa 0x1924003804b000a 0x3c431280b90d26 0x14447f80231a1a) (w 0x1144e780470092 0x44001800101f2 0x11c02480510d9a 0xc0088045139e))) (q (q (w 0x2462002c00101f2 0x46001800101b6 0x2c069803d042d 0xd1c0e0819313d6) (w 0x1b5c4cf86c702d2 0x18c432486cf0d96 0x157c073898101e2 0x2e36a80b90d26)) (q (w 0x55c28981e90e3d 0x2042014c0410462 0x26043ea880b0e3a 0xf642080e70052) (w 0x1194021802903c1 0x1c0028023007a 0x4400f40298022 0x1f40b880fc803f))))))) (q (q (q (q (q (q (w 0xc00080d90072 0x2ca40eb805c8073 0x2fcc01c81f515a6 0x8c020800b0102) (w 0x83405e815b1082 0xc4e78029003e 0x1c002800101f2 0x23740b5400b8022)) (q (w 0x1c005880b1022 0x1c7a005c0050022 0x100441087530196 0x46011879b14a6) (w 0x149c0db815701c5 0x440c78433194a 0x7e00580051082 0xae4048898503d9))) (q (q (w 0x2044389875b094e 0x36c00f880b0f3e 0xa600288410002 0x7c40581471021) (w 0xf423283730a4e 0x8c0018029000e 0x63a00fc00b000a 0x7c15481e10022)) (q (w 0x13a008c0051082 0x1f84416861d023a 0x8c00080f90802 0xedc1bc401f800a) (w 0x138c52e84d100b6 0xa6000815b038e 0x20b441983a90355 0x184201cc7e11006)))) (q (q (q (w 0x9b4441881f028e 0xc94293803901a2 0x7c0148675005a 0x2fe40aa82d306d2) (w 0x407c800301b6 0x1894008800b0046 0x7e002884101e2 0xa64f583210679)) (q (w 0xee001803b0001 0x1b3c36380290d95 0x189405c864911fe 0xa642080f10c62) (w 0x61c092807f1811 0x1c014808117e6 0xc00f89cf007b 0x2c002802301f2))) (q (q (w 0x7e000801102b6 0xdec30e81c715c1 0x1f842a2882d0072 0x3e43cd84010166) (w 0x3c431280230002 0xe60028841003e 0x2044f1807f06fd 0x2fe40aa80390052)) (q (w 0x1401180f901b6 0x4008815b0016 0xf400f80030612 0x3e4001801f0612) (w 0x56c00580050046 0x2b12005c0010022 0x204425381ed031a 0x14420800b1016))))) (q (q (q (q (w 0x24002c00101f2 0x2e003818e8013 0x2aac2198021005e 0x14fc3d481e713be) (w 0x240aa800101f2 0x460018005006a 0x63a00fc2850bad 0x3434017c0070552)) (q (w 0x407c801f0066 0x4ba01cc011000a 0x5401c805111fe 0xc4e780090022) (w 0x7c0198d0d000e 0x46002800101f2 0x84219875b0061 0xcc00189cf03ce))) (q (q (w 0x1400f879f0fee 0x1b3200ac00101f2 0x4400a81e100a2 0x55400f89cf0066) (w 0xd400080f90012 0x2342004c003000a 0x2a74143841b096e 0x1400480350002)) (q (w 0xa144be40118006 0x440aa889f021e 0x407c853f13be 0x240018005006a) (w 0xc00680048023 0xaf43ac400d8012 0x207c323872d0e7e 0xc00082851106)))) (q (q (q (w 0xc9415d8162802b 0x2fc396873f0eb2 0xa1406d8883103e 0x7e000815b0006) (w 0x3e400a8083119d 0xd400681550002 0x244208003000a 0x44154800b0022)) (q (w 0x7a005c0091082 0x2ebc28c8773005a 0x3e414280db099e 0x340aa80110002) (w 0x21040018005006a 0x7d2008c00b0012 0x1fc0fb8bf301fe 0x273c00380290102))) (q (q (w 0x554005815b0022 0x8c00080f9001a 0x240018005006a 0x2c408781548017) (w 0xc01a8001050a 0x14643b9802c801b 0x133c5d7874303c2 0xd3c006888302aa)) (q (w 0x3e414280b101b6 0xc00280350002 0x36004800b0f7a 0x1c4c3ad82b900d5) (w 0x1e143cf8cdb0002 0x240058005001a 0xdc01281548023 0xe5a00ac003006a)))))) (q (q (q (q (q (w 0x424214803f11fe 0x5440982bb00d6 0x27ac20d80c50022 0x1c3c2801d034a) (w 0x3c43128631001a 0x202c66d879f0642 0x2c3de87d50fee 0x407c80030012)) (q (w 0x2ef2002c0050046 0xf6c164854702ee 0x2aac01740098006 0x6041ed80190012) (w 0x1400080f90006 0x5ec090870a8017 0xf640aa81c30142 0x365c384870006))) (q (q (w 0x4600080db0c0d 0x23fc6b88aab03c9 0x2b440cc801b124e 0x2c5c3800d02fe) (w 0x1400080f90006 0x60403783da8017 0x146459640158006 0x6e00186a3059e)) (q (w 0x6c05c864902e5 0x35c400382250542 0x2b440cc801111fe 0x46c00a800d02fe) (w 0x407c80030016 0x139c082400b800a 0xc01a80170a7e 0xaa42f480a4802f)))) (q (q (q (w 0xc1ed82291556 0x407c80050066 0xaa4112818e8037 0xc003801b002e) (w 0x1407c800b004e 0x2a8454e401b8002 0xc00088db1712 0x554165804c803f)) (q (w 0x2c01a801b003e 0x1400080f90006 0x29f466a86748017 0x2a845b0401b8006) (w 0x14840ba8a2f048e 0x52409f81f9055a 0x7445c881210296 0x85433a8a89150a))) (q (q (w 0x7e001800107b6 0x2c444cd812102e9 0xc0008a7d0432 0xc0aa81c30056) (w 0x19d200fc01f170e 0x8600182ff013e 0x5e467c8c0d03fd 0x7c00d8007170e)) (q (w 0x407c80050016 0xec49381ac8047 0x343400d80070026 0x7c5c38021199a) (w 0x407c80050016 0x8c0428c28804b 0x407c801f004a 0xafa011c00b000a))))) (q (q (q (q (w 0xc1ed8215058e 0x8745118556804b 0x14c0aa40138026 0x30b400040298006) (w 0x3c31183088057 0xac009800302f2 0x2e1c01480350042 0x8c012815b0236)) (q (w 0x407c80030016 0xec4080400b800a 0xaa44068c15040a 0x24237800711ba) (w 0xc1ed82150032 0x1fdc002800101f2 0x3400588110faa 0x1e002800101f2))) (q (q (w 0xf6c23282730499 0x3a4334880d0006 0x400280f9004e 0x204c57f89348013) (w 0x1a8400480170552 0x203460a8c070172 0x1c0138033003a 0x1400080f90006)) (q (w 0x1e00587d50fee 0x3e40038ad10d99 0x23a003c00b0002 0xa45118a730022) (w 0x46c00a802b170e 0x3e4001800702b6 0x2c3de80050002 0x3e4002801f0007)))) (w 0xec36640078002 0x2e1c00587bd0036 0x407c80050006 0xe))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1.H4 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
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
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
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
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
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
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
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
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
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
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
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
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1964 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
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
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h24 h32 h56 h59 h61 h79 h95 h111 h123 h125
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u18 := Z883
  have u82 := Z884
  have u88 := (R u24 Z1182 24)
  have u23 := (R u56 (R u32 (R u24 Z1191 24) 32) 56)
  have u22 := (R u56 (R u32 (R u24 Z1197 24) 32) 56)
  have u20 := (R u56 (R u32 (R u24 Z1200 24) 32) 56)
  have u8 := (R u56 (R u32 (R u24 Z1202 24) 32) 56)
  have u96 := (R u32 Z1606 32)
  have u34 := Z1712
  have u98 := Z1713
  have u47 := (R u111 Z2382 111)
  have u120 := (R u56 Z2859 56)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u111 Z3251 111) 127)
  have u119 := (R u127 (R u111 Z3260 111) 127)
  have u64 := (R u63 (R u56 (R u32 Z3273 32) 56) 63)
  have u2 := Z3893
  have u66 := Z3894
  have u112 := (R u127 (R u111 (R u79 Z2418 79) 111) 127)
  have u109 := (R u127 (R u111 (R u79 Z2424 79) 111) 127)
  have u107 := (R u127 (R u111 (R u79 Z2427 79) 111) 127)
  have u103 := (R u127 (R u111 (R u79 Z2428 79) 111) 127)
  have good : Claims4 f s2076481 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z4130 u109 109),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1247,Z2229,Z3616⟩,⟨(R u79 Z334 79),Z1428,(R u98 (R u82 Z2583 82) 98),Z3831⟩,⟨Z614,(R u34 Z1719 34),(R u56 (R u24 Z2869 24) 56),Z3942⟩,⟨(R u82 Z907 82),(R u98 Z1943 98),Z3220,(R Z4039 u107 107)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4149,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1283,(R (R Z2272 u107 107) u112 112),Z3683⟩,⟨(R u65 Z437 65),(R Z1470 u61 61),(R (R Z2645 u119 119) u123 123),Z3873⟩,⟨(R u79 Z656 79),Z1763,(R (R Z2961 u123 123) u125 125),Z3960⟩,⟨Z961,Z2013,Z3325,Z4057⟩⟩,⟨⟨(R Z190 u66 66),(R u82 Z1325 82),Z2341,Z3738⟩,⟨(R Z509 u66 66),(R u32 Z1513 32),(R Z2721 u61 61),(R Z3901 u8 8)⟩,⟨(R u79 Z755 79),(R u98 Z1828 98),Z2994,(R Z3999 u112 112)⟩,⟨(R (R Z1046 u22 22) u23 23),Z2089,Z3445,Z4090⟩⟩,⟨⟨(R u65 Z239 65),Z1375,(R (R Z2459 u47 47) u64 64),Z3789⟩,⟨(R u79 Z555 79),(R u32 Z1612 32),Z2787,Z3923⟩,⟨Z814,Z1888,(R (R Z3093 u59 59) u64 64),(R Z4021 u23 23)⟩,⟨(R u82 Z1108 82),(R u98 Z2157 98),Z3524,(R Z4112 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4134 u112 112),(R u65 Z27 65),(R u65 Z27 65)⟩,Z1256,Z2233,Z3632⟩,⟨Z401,Z1440,Z2597,Z3840⟩,⟨Z618,(R u98 Z1732 98),Z2912,Z3947⟩,⟨(R u82 Z914 82),(R u98 Z1950 98),(R (R Z3225 u125 125) u128 128),Z4043⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4153,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u18 Z1290 18),Z2294,Z3716⟩,⟨(R u65 Z446 65),Z1481,(R u56 Z2653 56),Z3878⟩,⟨Z694,Z1770,Z2966,Z3984⟩,⟨Z966,(R u56 Z2019 56),Z3335,Z4062⟩⟩,⟨⟨(R u1 Z205 1),(R u82 Z1332 82),Z2345,Z3758⟩,⟨Z516,Z1533,Z2732,(R (R Z3907 u8 8) u107 107)⟩,⟨(R u111 (R u79 Z763 79) 111),(R u98 Z1838 98),Z3001,Z4006⟩,⟨Z1057,(R u34 Z2119 34),Z3458,Z4098⟩⟩,⟨⟨Z277,(R (R Z1392 u95 95) u123 123),Z2511,Z3803⟩,⟨Z571,(R u32 (R u24 Z1620 24) 32),(R Z2800 u120 120),(R Z3928 u103 103)⟩,⟨(R u18 (R u1 Z836 1) 18),(R u34 Z1906 34),Z3112,(R (R Z4025 u23 23) u112 112)⟩,⟨(R u82 Z1121 82),Z2172,Z3575,(R Z4116 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4139 u112 112),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1265,Z2241,Z3639⟩,⟨(R Z405 u88 88),(R Z1445 u96 96),(R Z2616 u59 59),Z3854⟩,⟨Z637,(R u98 Z1739 98),(R (R Z2933 u59 59) u61 61),(R Z3951 u109 109)⟩,⟨(R (R Z938 u20 20) u23 23),Z1964,(R u63 Z3245 63),Z4048⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4159,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u18 Z1302 18),(R (R Z2302 u47 47) u61 61),Z3722⟩,⟨(R u65 Z452 65),(R (R Z1497 u95 95) u125 125),Z2681,Z3883⟩,⟨Z706,(R u34 Z1801 34),Z2972,Z3991⟩,⟨(R u82 Z1000 82),Z2064,Z3382,(R Z4080 u103 103)⟩⟩,⟨⟨(R u1 Z212 1),Z1343,(R (R Z2376 u109 109) u112 112),Z3763⟩,⟨Z528,Z1545,(R (R Z2750 u119 119) u125 125),(R Z3913 u8 8)⟩,⟨Z777,Z1852,Z3013,Z4012⟩,⟨Z1064,(R u34 Z2131 34),Z3495,(R (R Z4103 u103 103) u107 107)⟩⟩,⟨⟨(R Z296 u66 66),(R u32 Z1400 32),Z2537,Z3813⟩,⟨Z588,(R u34 (R u1 Z1663 1) 34),(R u63 (R u56 Z2808 56) 63),Z3932⟩,⟨(R u82 (R u65 Z862 65) 82),(R u34 Z1917 34),(R (R Z3120 u123 123) u128 128),(R Z4029 u23 23)⟩,⟨(R (R (R Z1177 u88 88) u95 95) u119 119),(R (R Z2193 u47 47) u59 59),Z3591,(R Z4121 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4143,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1274,Z2265,Z3661⟩,⟨(R u1 Z420 1),Z1453,Z2630,Z3861⟩,⟨(R u79 Z646 79),Z1746,Z2947,Z3955⟩,⟨Z950,(R Z1982 u47 47),Z3319,(R Z4053 u103 103)⟩⟩,⟨⟨⟨Z172,Z4167,Z172,Z172⟩,(R u82 Z1316 82),Z2332,Z3730⟩,⟨Z486,(R u32 Z1503 32),(R Z2699 u120 120),(R Z3895 u8 8)⟩,⟨Z721,(R u34 Z1812 34),Z2989,(R Z3995 u107 107)⟩,⟨(R Z1021 u88 88),Z2076,Z3417,(R Z4084 u109 109)⟩⟩,⟨⟨(R u65 Z232 65),(R Z1366 u59 59),Z2450,Z3774⟩,⟨(R u79 Z543 79),(R Z1552 u96 96),(R u56 Z2756 56),Z3918⟩,⟨(R u32 Z796 32),Z1866,Z3071,Z4016⟩,⟨Z1072,(R u98 Z2148 98),Z3505,(R Z4107 u103 103)⟩⟩,⟨⟨(R u79 Z328 79),(R u32 Z1407 32),(R u34 (R u18 Z2557 18) 34),Z3827⟩,⟨Z600,(R u98 (R u65 Z1689 65) 98),(R u63 Z2820 63),Z3937⟩,⟨(R u82 Z901 82),(R u98 Z1936 98),(R (R Z3198 u61 61) u64 64),Z4034⟩,⟨(R (R Z1181 u95 95) u119 119),Z2224,Z3602,(R Z4125 u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),(R Z4131 u109 109),(R u65 Z24 65),(R u65 Z24 65)⟩,Z1248,Z2230,Z3618⟩,⟨(R u79 Z340 79),Z1429,(R u98 (R u82 Z2586 82) 98),Z3833⟩,⟨Z615,(R u34 (R Z1729 u2 2) 34),(R u56 (R u24 Z2875 24) 56),(R Z3943 u23 23)⟩,⟨(R u82 Z909 82),(R u98 Z1944 98),Z3221,(R Z4040 u109 109)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4150,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1285,(R (R Z2274 u107 107) u112 112),Z3684⟩,⟨(R u65 Z440 65),(R Z1471 u61 61),(R (R Z2646 u119 119) u123 123),Z3874⟩,⟨(R u79 Z658 79),Z1764,(R Z2962 u123 123),(R Z3981 u23 23)⟩,⟨Z962,(R u56 Z2014 56),Z3327,Z4058⟩⟩,⟨⟨(R Z191 u66 66),(R u82 Z1328 82),Z2342,Z3739⟩,⟨(R Z510 u66 66),(R u32 Z1516 32),(R Z2722 u61 61),(R Z3902 u8 8)⟩,⟨(R u111 (R u79 Z757 79) 111),(R u98 Z1829 98),Z2995,(R Z4000 u112 112)⟩,⟨Z1051,(R (R Z2111 u107 107) u109 109),Z3449,Z4092⟩⟩,⟨⟨Z244,Z1381,(R (R Z2460 u47 47) u64 64),Z3791⟩,⟨(R Z562 u107 107),(R u32 (R u24 Z1614 24) 32),Z2788,Z3924⟩,⟨(R (R Z829 u96 96) u112 112),(R (R Z1899 u103 103) u109 109),(R (R Z3094 u59 59) u64 64),(R (R Z4022 u23 23) u103 103)⟩,⟨(R u82 Z1109 82),(R u98 Z2158 98),Z3559,(R Z4113 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4135 u112 112),(R u65 Z28 65),(R u65 Z28 65)⟩,Z1260,Z2235,Z3633⟩,⟨(R Z402 u88 88),(R Z1441 u96 96),Z2606,Z3847⟩,⟨Z625,(R u98 Z1735 98),Z2920,Z3948⟩,⟨(R u82 (R Z916 u66 66) 82),Z1959,(R (R Z3226 u125 125) u128 128),Z4044⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4155,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u18 Z1293 18),(R (R Z2297 u47 47) u61 61),Z3718⟩,⟨(R u65 Z447 65),Z1490,Z2655,Z3880⟩,⟨Z695,(R (R Z1793 u103 103) u107 107),Z2968,Z3985⟩,⟨Z967,(R u56 Z2025 56),Z3337,Z4063⟩⟩,⟨⟨(R u1 Z206 1),(R u82 Z1334 82),Z2348,Z3759⟩,⟨Z520,Z1534,Z2733,(R (R Z3908 u8 8) u109 109)⟩,⟨(R u111 (R u79 Z765 79) 111),(R u98 Z1839 98),Z3003,Z4007⟩,⟨Z1058,(R u34 Z2122 34),Z3488,Z4099⟩⟩,⟨⟨Z281,(R (R Z1393 u95 95) u123 123),Z2512,Z3806⟩,⟨Z572,(R u32 (R u24 Z1623 24) 32),(R Z2801 u120 120),(R Z3929 u107 107)⟩,⟨(R u18 (R u1 Z838 1) 18),(R u34 Z1910 34),Z3113,(R Z4026 u23 23)⟩,⟨(R Z1126 u88 88),Z2174,Z3578,(R Z4117 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4140 u112 112),(R u65 Z32 65),(R u65 Z32 65)⟩,Z1267,Z2242,Z3641⟩,⟨Z406,(R Z1446 u96 96),(R Z2619 u59 59),Z3858⟩,⟨Z638,(R u98 Z1740 98),(R (R Z2934 u59 59) u61 61),(R Z3952 u112 112)⟩,⟨(R (R Z940 u20 20) u23 23),Z1970,(R (R u63 (R (R (R Z3247 u47 47) u59 59) u61 61) 63) u64 64),Z4049⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4160,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u18 Z1303 18),Z2329,Z3724⟩,⟨Z455,(R (R Z1499 u95 95) u125 125),Z2682,Z3884⟩,⟨Z718,(R u34 Z1802 34),Z2977,Z3992⟩,⟨(R u82 Z1010 82),Z2065,Z3384,(R Z4081 u107 107)⟩⟩,⟨⟨(R u65 Z226 65),Z1347,(R (R Z2377 u109 109) u112 112),Z3764⟩,⟨Z532,Z1546,(R (R Z2752 u119 119) u125 125),(R Z3915 u8 8)⟩,⟨(R u32 Z789 32),Z1854,Z3015,Z4013⟩,⟨Z1065,(R u34 Z2132 34),Z3496,(R (R Z4104 u103 103) u109 109)⟩⟩,⟨⟨(R Z298 u66 66),(R u32 Z1401 32),Z2538,Z3817⟩,⟨Z590,(R u34 (R u1 Z1666 1) 34),(R u63 (R u56 Z2811 56) 63),Z3933⟩,⟨(R u82 (R u65 Z864 65) 82),(R u34 Z1918 34),(R (R Z3122 u123 123) u128 128),(R Z4031 u23 23)⟩,⟨(R (R Z1178 u88 88) u119 119),(R (R Z2195 u47 47) u59 59),Z3593,(R Z4122 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4144,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1277,Z2269,Z3670⟩,⟨(R u1 Z421 1),Z1455,(R (R Z2641 u119 119) u123 123),Z3863⟩,⟨(R u79 Z647 79),Z1751,Z2948,Z3956⟩,⟨Z951,(R Z1983 u47 47),Z3321,(R Z4054 u107 107)⟩⟩,⟨⟨Z184,(R u82 Z1319 82),Z2333,Z3733⟩,⟨Z488,(R u32 Z1504 32),Z2700,(R Z3896 u8 8)⟩,⟨Z722,(R u34 Z1813 34),Z2990,(R Z3996 u107 107)⟩,⟨Z1023,Z2077,Z3418,(R Z4085 u112 112)⟩⟩,⟨⟨(R u65 Z233 65),(R Z1367 u59 59),Z2453,Z3784⟩,⟨(R u79 Z544 79),(R u63 (R u32 Z1557 32) 63),Z2761,Z3920⟩,⟨(R u79 Z804 79),Z1867,Z3085,(R Z4017 u23 23)⟩,⟨Z1074,(R u98 Z2151 98),Z3506,(R Z4108 u103 103)⟩⟩,⟨⟨Z329,(R u32 Z1413 32),(R u34 (R u18 Z2560 18) 34),Z3828⟩,⟨Z608,(R u98 (R u65 Z1692 65) 98),(R u63 Z2823 63),Z3938⟩,⟨(R u82 Z902 82),(R u98 Z1937 98),(R (R Z3199 u61 61) u64 64),Z4036⟩,⟨Z1235,Z2226,Z3613,(R Z4126 u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),(R Z4132 u109 109),(R u65 Z25 65),(R u65 Z25 65)⟩,Z1251,Z2231,Z3619⟩,⟨(R u79 Z343 79),Z1430,(R u98 (R u82 Z2587 82) 98),Z3835⟩,⟨Z616,(R u98 Z1730 98),(R u56 (R u24 Z2878 24) 56),Z3944⟩,⟨(R u82 Z910 82),(R u98 Z1948 98),Z3222,(R Z4041 u112 112)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4151,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1286,Z2281,Z3686⟩,⟨(R u65 Z441 65),(R Z1473 u61 61),Z2647,Z3875⟩,⟨(R Z669 u109 109),Z1765,(R (R Z2964 u123 123) u125 125),(R Z3982 u23 23)⟩,⟨Z963,Z2016,Z3328,Z4059⟩⟩,⟨⟨Z194,(R u82 Z1329 82),Z2343,Z3741⟩,⟨Z512,(R Z1525 u22 22),(R Z2724 u61 61),(R Z3905 u8 8)⟩,⟨(R u111 (R u79 Z759 79) 111),(R u98 Z1836 98),Z2997,Z4003⟩,⟨Z1052,(R (R Z2112 u107 107) u109 109),Z3451,Z4094⟩⟩,⟨⟨Z275,(R (R Z1389 u95 95) u123 123),Z2488,Z3799⟩,⟨Z565,(R u32 (R u24 Z1617 24) 32),Z2789,Z3926⟩,⟨Z830,(R (R Z1900 u103 103) u109 109),(R (R Z3096 u59 59) u64 64),(R (R Z4023 u23 23) u107 107)⟩,⟨(R u82 Z1119 82),(R u98 Z2160 98),Z3572,(R (R Z4114 u107 107) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4136 u112 112),(R u65 Z29 65),(R u65 Z29 65)⟩,Z1262,Z2236,Z3635⟩,⟨(R Z403 u88 88),(R Z1442 u96 96),Z2610,Z3848⟩,⟨Z627,(R u98 Z1736 98),Z2922,(R Z3949 u103 103)⟩,⟨Z917,Z1961,(R (R Z3227 u125 125) u128 128),Z4045⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4156,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u18 Z1297 18),(R (R Z2299 u47 47) u61 61),Z3719⟩,⟨(R u65 Z449 65),(R (R Z1495 u95 95) u125 125),(R u56 Z2664 56),Z3881⟩,⟨Z701,(R (R Z1794 u103 103) u107 107),Z2969,Z3986⟩,⟨(R u82 Z998 82),(R u56 Z2028 56),Z3339,Z4064⟩⟩,⟨⟨(R u1 Z207 1),Z1337,Z2374,Z3760⟩,⟨Z521,Z1535,(R (R Z2747 u119 119) u125 125),(R (R Z3909 u8 8) u112 112)⟩,⟨(R u111 (R u79 Z768 79) 111),(R u98 Z1840 98),Z3004,Z4008⟩,⟨Z1059,(R u34 Z2125 34),Z3489,Z4100⟩⟩,⟨⟨Z287,Z1394,Z2513,Z3808⟩,⟨Z575,(R (R u32 Z1629 32) u64 64),(R Z2802 u120 120),(R Z3930 u109 109)⟩,⟨(R u18 (R u1 Z840 1) 18),(R u34 Z1912 34),(R (R Z3118 u123 123) u128 128),(R Z4027 u23 23)⟩,⟨Z1167,Z2179,Z3579,(R Z4118 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z4141,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,Z1268,Z2247,Z3644⟩,⟨(R u1 Z415 1),Z1447,(R Z2620 u59 59),Z3859⟩,⟨(R Z639 u15 15),(R u98 Z1742 98),(R (R Z2935 u59 59) u61 61),Z3953⟩,⟨Z948,Z1971,Z3317,Z4051⟩⟩,⟨⟨⟨Z139,Z4161,Z139,Z139⟩,(R u18 Z1305 18),Z2330,Z3725⟩,⟨Z471,Z1500,Z2693,Z3885⟩,⟨Z719,(R u34 Z1810 34),Z2978,(R Z3993 u103 103)⟩,⟨(R u82 Z1011 82),Z2067,Z3390,(R Z4082 u107 107)⟩⟩,⟨⟨(R u65 Z227 65),(R Z1363 u59 59),Z2446,Z3765⟩,⟨(R u79 Z539 79),(R Z1547 u96 96),Z2753,(R Z3916 u8 8)⟩,⟨Z790,Z1855,Z3016,Z4014⟩,⟨Z1069,(R u34 Z2134 34),Z3498,(R (R Z4105 u103 103) u112 112)⟩⟩,⟨⟨Z300,Z1404,Z2539,Z3823⟩,⟨Z593,(R u34 (R u1 Z1668 1) 34),(R u63 (R u56 Z2814 56) 63),Z3934⟩,⟨(R u82 (R u65 Z866 65) 82),(R u34 Z1922 34),Z3177,(R Z4032 u23 23)⟩,⟨(R (R (R Z1179 u88 88) u95 95) u119 119),(R (R Z2196 u47 47) u59 59),Z3595,(R Z4123 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4147,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1280,(R (R Z2270 u107 107) u112 112),Z3680⟩,⟨(R u1 Z423 1),Z1464,(R (R Z2642 u119 119) u123 123),Z3866⟩,⟨Z650,Z1752,(R (R Z2959 u123 123) u125 125),Z3958⟩,⟨Z952,(R Z1984 u47 47),Z3323,(R Z4055 u109 109)⟩⟩,⟨⟨Z185,(R u82 Z1322 82),Z2337,Z3735⟩,⟨Z497,Z1510,Z2703,(R Z3899 u8 8)⟩,⟨(R u79 Z751 79),(R u98 Z1826 98),Z2991,(R Z3997 u109 109)⟩,⟨Z1043,Z2080,Z3432,(R Z4086 u112 112)⟩⟩,⟨⟨(R u65 Z237 65),Z1369,(R (R Z2456 u47 47) u64 64),Z3786⟩,⟨Z546,(R u63 (R u32 Z1560 32) 63),(R u56 Z2767 56),Z3921⟩,⟨(R u79 Z805 79),Z1868,Z3087,(R Z4018 u23 23)⟩,⟨Z1075,(R u98 Z2152 98),Z3517,(R Z4109 u103 103)⟩⟩,⟨⟨(R u79 Z331 79),Z1423,(R u34 (R u18 Z2561 18) 34),Z3829⟩,⟨Z612,(R u98 (R u65 Z1694 65) 98),(R u56 (R u24 Z2863 24) 56),Z3939⟩,⟨(R u82 Z903 82),(R u98 Z1938 98),(R (R Z3200 u61 61) u64 64),Z4037⟩,⟨Z1236,Z2227,Z3614,(R Z4127 u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),(R Z4133 u112 112),(R u65 Z26 65),(R u65 Z26 65)⟩,Z1254,Z2232,Z3620⟩,⟨(R Z400 u88 88),Z1436,Z2594,Z3837⟩,⟨Z617,(R u98 Z1731 98),(R (R u56 Z2880 56) u64 64),Z3945⟩,⟨(R u82 Z912 82),(R u98 Z1949 98),(R (R Z3224 u125 125) u128 128),Z4042⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4152,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1287,Z2285,Z3697⟩,⟨(R u65 Z443 65),Z1478,(R u56 Z2652 56),Z3877⟩,⟨Z671,Z1769,Z2965,Z3983⟩,⟨Z964,(R u56 Z2017 56),Z3333,Z4060⟩⟩,⟨⟨(R u1 Z201 1),(R u82 Z1331 82),Z2344,Z3756⟩,⟨Z515,Z1532,(R Z2726 u61 61),(R (R Z3906 u8 8) u103 103)⟩,⟨(R u79 Z761 79),(R u98 Z1837 98),Z2998,Z4005⟩,⟨Z1053,Z2117,Z3456,Z4097⟩⟩,⟨⟨Z276,(R (R Z1390 u95 95) u123 123),Z2499,Z3801⟩,⟨Z569,(R u32 Z1618 32),Z2799,Z3927⟩,⟨(R u18 (R u1 Z833 1) 18),Z1905,Z3111,(R (R Z4024 u23 23) u109 109)⟩,⟨(R u82 Z1120 82),(R u98 Z2163 98),Z3574,(R (R Z4115 u107 107) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4138 u112 112),(R u65 Z30 65),(R u65 Z30 65)⟩,Z1264,Z2240,Z3637⟩,⟨(R Z404 u88 88),(R Z1443 u96 96),(R Z2615 u59 59),Z3849⟩,⟨Z628,(R u98 Z1737 98),Z2932,(R Z3950 u107 107)⟩,⟨Z937,Z1962,(R Z3229 u128 128),Z4047⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4157,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u18 Z1299 18),(R (R Z2300 u47 47) u61 61),Z3721⟩,⟨(R u65 Z450 65),(R (R Z1496 u95 95) u125 125),(R Z2671 u20 20),Z3882⟩,⟨Z704,Z1799,Z2971,Z3990⟩,⟨(R u82 Z999 82),(R (R (R Z2058 u103 103) u112 112) u120 120),Z3341,(R Z4079 u103 103)⟩⟩,⟨⟨(R u1 Z211 1),Z1341,Z2375,Z3762⟩,⟨Z522,Z1536,(R (R Z2748 u119 119) u125 125),(R Z3912 u8 8)⟩,⟨(R (R u79 Z771 79) u95 95),(R u98 Z1841 98),Z3007,Z4011⟩,⟨Z1063,(R u34 Z2128 34),Z3493,Z4102⟩⟩,⟨⟨Z288,(R u32 Z1395 32),Z2525,Z3810⟩,⟨Z581,Z1659,(R Z2805 u120 120),(R Z3931 u112 112)⟩,⟨(R u82 (R u65 Z859 65) 82),(R u34 Z1916 34),(R (R Z3119 u123 123) u128 128),(R Z4028 u23 23)⟩,⟨(R (R Z1176 u88 88) u95 95),(R (R Z2191 u47 47) u59 59),Z3589,(R Z4119 u107 107)⟩⟩⟩,⟨⟨⟨⟨Z88,Z4142,Z88,Z88⟩,Z1273,Z2249,Z3651⟩,⟨(R u1 Z417 1),Z1452,Z2624,Z3860⟩,⟨(R u79 Z645 79),(R u98 (R Z1745 u66 66) 98),(R (R Z2938 u59 59) u61 61),Z3954⟩,⟨Z949,(R Z1979 u47 47),Z3318,Z4052⟩⟩,⟨⟨⟨Z141,Z4166,Z141,Z141⟩,(R u18 Z1306 18),Z2331,Z3726⟩,⟨(R Z483 u2 2),(R u32 Z1501 32),(R Z2696 u120 120),Z3886⟩,⟨Z720,(R u34 Z1811 34),Z2986,(R Z3994 u103 103)⟩,⟨(R u82 Z1012 82),Z2070,Z3412,(R Z4083 u109 109)⟩⟩,⟨⟨(R u65 Z231 65),(R Z1364 u59 59),Z2448,Z3773⟩,⟨Z541,(R Z1548 u96 96),(R u56 Z2755 56),(R Z3917 u8 8)⟩,⟨(R u32 Z793 32),Z1860,Z3017,Z4015⟩,⟨Z1070,(R u98 Z2145 98),Z3500,(R Z4106 u103 103)⟩⟩,⟨⟨(R (R (R Z321 u8 8) u15 15) u23 23),(R u32 Z1406 32),(R u34 (R u18 Z2551 18) 34),Z3826⟩,⟨Z598,(R u34 (R u1 Z1669 1) 34),(R u63 Z2817 63),Z3935⟩,⟨(R (R (R u18 (R Z900 u2 2) 18) u20 20) u22 22),(R u98 Z1932 98),Z3194,(R Z4033 u23 23)⟩,⟨(R (R (R Z1180 u88 88) u95 95) u119 119),Z2223,Z3596,(R (R Z4124 u109 109) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4148,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1282,(R (R Z2271 u107 107) u112 112),Z3682⟩,⟨(R u65 Z434 65),(R Z1469 u61 61),(R Z2644 u123 123),Z3868⟩,⟨Z652,Z1754,(R (R Z2960 u123 123) u125 125),Z3959⟩,⟨Z960,Z2011,Z3324,(R Z4056 u112 112)⟩⟩,⟨⟨(R Z189 u66 66),(R u82 Z1323 82),Z2339,Z3737⟩,⟨Z498,(R u32 Z1512 32),Z2712,(R (R Z3900 u8 8) u23 23)⟩,⟨(R u111 (R u79 Z754 79) 111),(R u98 Z1827 98),Z2992,(R Z3998 u109 109)⟩,⟨(R (R Z1044 u22 22) u23 23),Z2083,Z3439,Z4089⟩⟩,⟨⟨(R u65 Z238 65),Z1370,(R (R Z2458 u47 47) u64 64),Z3787⟩,⟨(R u79 Z550 79),(R u63 Z1566 63),(R Z2778 u22 22),(R Z3922 u23 23)⟩,⟨(R u79 Z808 79),Z1875,(R (R Z3092 u59 59) u64 64),(R Z4020 u23 23)⟩,⟨(R u82 Z1107 82),(R u98 Z2154 98),Z3521,(R Z4111 u103 103)⟩⟩,⟨⟨Z332,Z1424,(R u98 (R u82 Z2577 82) 98),Z3830⟩,⟨Z613,(R u98 (R u65 Z1695 65) 98),(R u56 (R u24 Z2866 24) 56),Z3941⟩,⟨(R u82 Z906 82),(R u98 Z1942 98),(R (R Z3201 u61 61) u64 64),(R Z4038 u103 103)⟩,⟨Z1242,Z2228,Z3615,(R Z4128 u109 109)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
