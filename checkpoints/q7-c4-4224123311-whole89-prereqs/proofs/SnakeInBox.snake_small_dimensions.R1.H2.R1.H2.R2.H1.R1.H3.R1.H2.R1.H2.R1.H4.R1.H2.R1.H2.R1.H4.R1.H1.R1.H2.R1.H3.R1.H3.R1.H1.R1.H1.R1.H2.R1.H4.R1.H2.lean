import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1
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
private def s2400952 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 16107044965) (lf 155655) (lf 155655)) (lf 828762948696850582) (lf 53332555817037) (lf 3539303)) (node (lf 10134659219) (lf 1745101) (lf 132506789404873) (lf 9664544784)) (node (lf 10537345169) (lf 1695823) (lf 136905641238745) (lf 1876131)) (node (lf 15906250925) (lf 6241820755) (lf 3522863) (lf 126456722931776))) (node (node (lf 4764917767) (lf 136902151184567) (lf 6376054863) (lf 3441009)) (node (lf 30238247673863) (lf 127007486189767) (lf 1941613) (lf 123155503644696)) (node (lf 1859747) (lf 53331750412365) (lf 1056831) (lf 113261375242286)) (node (lf 96768768655502) (lf 12617996333166656897094) (lf 3522881) (lf 15435874371))) (node (node (lf 1171471) (lf 2588730) (lf 125359560868002) (lf 3375481)) (node (lf 12282159239) (lf 7047159881) (lf 13577380161131920359472) (lf 13825704014)) (node (lf 56628540137479) (lf 114912858316945) (lf 3326211) (lf 117659958689846)) (node (lf 132504104607917) (lf 66526426882073) (lf 3457359) (lf 13825294414))) (node (node (lf 113811198697607) (lf 680003) (lf 1612345298024710182) (lf 10470162448)) (node (lf 6107389971) (lf 113813212455051) (lf 2007157) (lf 1335354)) (node (lf 12416524455) (lf 8855446076609772716176) (lf 3178789) (lf 15033172026)) (node (lf 98968060313746) (lf 136903762043033) (lf 3244381) (lf 15435874394)))) (node (node (node (node (lf 1335431) (lf 16643981413) (lf 1335431) (lf 1335431)) (lf 100617260679318) (lf 123709890928797) (lf 3359083)) (node (lf 14161207443) (lf 1630279) (lf 136905372803273) (lf 10470227992)) (node (lf 15100780689) (lf 12322848423588720590862) (lf 136905574121688) (lf 1335402)) (node (lf 26941189349391) (lf 14564368595) (lf 3473719) (lf 136352327729216))) (node (node (lf 11208351879) (lf 136902151184565) (lf 12986944728738600517712) (lf 3539313)) (node (lf 47832446984199) (lf 118211393151111) (lf 16175177933) (lf 10201415704)) (node (lf 1482915) (lf 62128917192783) (lf 8658034785) (lf 11677769774)) (node (lf 62126769446959) (lf 119311441748119) (lf 3227973) (lf 16107044931))) (node (node (lf 1215997189231337478) (lf 4228341815) (lf 893029) (lf 3539321)) (node (lf 7896026202252887867526) (lf 14564335817) (lf 132506789224625) (lf 1278053)) (node (lf 100617059377319) (lf 132506252353743) (lf 3514795) (lf 15369420854)) (node (lf 132504104607889) (lf 66526963769417) (lf 3359063) (lf 14362034262))) (node (node (lf 10035389090457605750792) (lf 1728707) (lf 127558852821158) (lf 100065222246416)) (node (lf 1237135) (lf 7315497035) (lf 16712114389) (lf 1335363)) (node (lf 15637815465) (lf 63228026200147) (lf 3309861) (lf 868410)) (node (lf 12416622741) (lf 136904298930329) (lf 3440993) (lf 16643981402)))) (node (node (node (node (lf 1597579) (lf 15435972710) (lf 1597579) (lf 1597579)) (lf 66524279136281) (lf 14832803997) (lf 3506539)) (node (lf 117108525703317) (lf 56630687948871) (lf 9150666052578913616040) (lf 100065759117336)) (node (lf 1008911880117485712) (lf 114912858267791) (lf 136904768684216) (lf 1335410)) (node (lf 11142112670088899674126) (lf 14832836821) (lf 3326265) (lf 14362894422))) (node (node (lf 13356032135) (lf 136902151184537) (lf 15101305049) (lf 3473779)) (node (lf 118207768879251) (lf 8486430125394151096454) (lf 1080994217999302828) (lf 1277987)) (node (lf 1482925) (lf 53331750395921) (lf 8657838145) (lf 131953073193006)) (node (lf 97318524526737) (lf 118761685926038) (lf 3162439) (lf 16643981379))) (node (node (lf 11745239183) (lf 1581121) (lf 1941733) (lf 3359103)) (node (lf 10330573011789929414664) (lf 8560262142083443769480) (lf 132506722107568) (lf 16107405424)) (node (lf 127005875364007) (lf 123709085556881) (lf 3293455) (lf 12214747190)) (node (lf 8855301943827497287824) (lf 123709622509781) (lf 3490135) (lf 126458199326806))) (node (node (lf 936845489248256136) (lf 630857) (lf 66528037642343) (lf 13087408144)) (node (lf 1581213) (lf 761933) (lf 66528306077785) (lf 14362001443)) (node (lf 1342104577880973346) (lf 63228026183699) (lf 3326247) (lf 12885450816)) (node (lf 1499191) (lf 9150593986187708924056) (lf 3539297) (lf 15033253984)))) (node (node (node (node (lf 1543626759) (lf 16107061360) (lf 1543626759) (lf 1543626759)) (lf 101717107974297) (lf 6510338135) (lf 3309933)) (node (lf 954862087519248530) (lf 98530627489893313900199942) (lf 1630362445917470794) (lf 13087473688)) (node (lf 811043) (lf 114363102478478) (lf 1941725) (lf 11677417518)) (node (lf 97318524477583) (lf 1761367) (lf 3375425) (lf 15033983072))) (node (node (lf 900812294652502150) (lf 9150449853405299277976) (lf 1859683) (lf 3277173)) (node (lf 118209782161559) (lf 5436416071) (lf 62129454063665) (lf 1278010)) (node (lf 1368103) (lf 62127843385361) (lf 3219847) (lf 105565330604086)) (node (lf 132503030849705) (lf 53332287348821) (lf 3342667) (lf 123159127523406))) (node (node (lf 13892706443) (lf 12953518256) (lf 56631493189671) (lf 3473791)) (node (lf 14563877015) (lf 58829979623499) (lf 1666395641519816754) (lf 11678277678)) (node (lf 8486285992611741450374) (lf 132505178546321) (lf 3375385) (lf 1597498)) (node (lf 63225878470707) (lf 136904298930391) (lf 3391835) (lf 136353804124246))) (node (node (lf 5570224147) (lf 1745091) (lf 13282160193960349040712) (lf 123154966773776)) (node (lf 1843353) (lf 14832771277) (lf 13872528070710125199448) (lf 15033172003)) (node (lf 94569476931722) (lf 963886882651390098) (lf 3408175) (lf 12885639232)) (node (lf 11437260579666835849238) (lf 6107586635) (lf 3408231) (lf 15435874405))))) (node (node (node (node (node (lf 1161964990027153414) (lf 16108003440) (lf 1161964990027153414) (lf 1161964990027153414)) (lf 101167352135846) (lf 1567303803656110156) (lf 3211625)) (node (lf 12013707411) (lf 1876173) (lf 132506789404841) (lf 131951059927056)) (node (lf 12953297049) (lf 44535523106831) (lf 136905641238713) (lf 15435874339)) (node (lf 129754184655018) (lf 7852433491) (lf 3359031) (lf 12885770304))) (node (node (lf 4765048839) (lf 136901614297257) (lf 1843297) (lf 3457393)) (node (lf 47830433718279) (lf 113812943986823) (lf 62129722712141) (lf 10201374744)) (node (lf 19596607522) (lf 44535523155985) (lf 778303) (lf 117659421818926)) (node (lf 96218677297294) (lf 12617996333166656897046) (lf 3547567) (lf 15436636262))) (node (node (lf 25839664226311) (lf 4362592315) (lf 1876069) (lf 3424633)) (node (lf 14429642887) (lf 14027399367) (lf 132507057856721) (lf 14362574934)) (node (lf 10846928735012479320070) (lf 123709085573321) (lf 3350935) (lf 12214550582)) (node (lf 132503030833297) (lf 66526963769429) (lf 3490127) (lf 131955220676686))) (node (node (lf 13892968591) (lf 811075) (lf 128108608413863) (lf 9663963152)) (node (lf 18925174802) (lf 112163810721930) (lf 66528306159701) (lf 12885426211)) (node (lf 11342766217) (lf 1728595) (lf 3195173) (lf 827450)) (node (lf 100067571941522) (lf 136904298930389) (lf 3277149) (lf 868442)))) (node (node (node (node (lf 1597575) (lf 16644874360) (lf 1597575) (lf 1597575)) (lf 1515577) (lf 15101305037) (lf 3391851)) (node (lf 14161436819) (lf 47834058006599) (lf 136905372803241) (lf 10200834072)) (node (lf 15101075613) (lf 12322848423038629232654) (lf 136905574121656) (lf 16107044899)) (node (lf 26941189316623) (lf 14832804051) (lf 3506487) (lf 13825065027))) (node (node (lf 13355835527) (lf 136901614280857) (lf 12987084341976450695256) (lf 3359091)) (node (lf 10256632912558071889926) (lf 127007486173319) (lf 16175177901) (lf 131951596797976)) (node (lf 1417385) (lf 53331750412305) (lf 8658034753) (lf 15369355310)) (node (lf 62125695688721) (lf 119311441649815) (lf 3260741) (lf 16107724912))) (node (node (lf 1216014781417381894) (lf 4228341807) (lf 958565) (lf 3187075)) (node (lf 1253401) (lf 15638077641) (lf 132506990739664) (lf 1876124)) (node (lf 127005338443943) (lf 123709085573265) (lf 3547567) (lf 126456051843126)) (node (lf 7084346957107568115856) (lf 53332287234073) (lf 3408215) (lf 123159664394326))) (node (node (lf 11879456911) (lf 1859779) (lf 127558852591782) (lf 9664151568)) (node (lf 1228942) (lf 6241787981) (lf 16712114357) (lf 1597603)) (node (lf 15637881001) (lf 63228026216531) (lf 3326245) (lf 16107044922)) (node (lf 16443187381) (lf 136903761928345) (lf 3473761) (lf 15033213024)))) (node (node (node (node (lf 1335443) (lf 136354877866086) (lf 1335443) (lf 1335443)) (lf 66524816023577) (lf 14832738461) (lf 3539307)) (node (lf 117110136348821) (lf 47834057990151) (lf 59930565173323) (lf 10201022488)) (node (lf 319523) (lf 113813078204559) (lf 1121530463204868280) (lf 16643981347)) (node (lf 11142112670088899641358) (lf 16443449557) (lf 3244349) (lf 737347))) (node (node (lf 13745036271623) (lf 7084382990303170461848) (lf 15101305041) (lf 3506547)) (node (lf 12282175639) (lf 8486466154191170060422) (lf 1974385) (lf 1335452)) (node (lf 1876141) (lf 62127843418129) (lf 3162371) (lf 11677876270)) (node (lf 132503030849709) (lf 118761685827734) (lf 3211591) (lf 16644595832))) (node (node (lf 13892722831) (lf 4362543153) (lf 2007269) (lf 3383707)) (node (lf 10330573028832560988180) (lf 1663051) (lf 1085497268139327664) (lf 1278066)) (node (lf 127005338427527) (lf 132505178579089) (lf 3326223) (lf 136351656640566)) (node (lf 8855301943827363070096) (lf 136903762043093) (lf 3539287) (lf 14362165334))) (node (node (lf 1204243) (lf 11953940565911115726914) (lf 62129454243913) (lf 113259361976336)) (node (lf 1843357) (lf 14027432139) (lf 66528306077753) (lf 14362632278)) (node (lf 1342130966965346338) (lf 102157552558725185994768402) (lf 3162411) (lf 13087801408)) (node (lf 31339772698647) (lf 51133398278219) (lf 3162467) (lf 131956428636256)))) (node (node (node (node (lf 2617368583) (lf 136355548954736) (lf 2617368583) (lf 2617368583)) (lf 136901614297269) (lf 6510338127) (lf 3342701)) (node (lf 1237015) (lf 98531217785703672605851654) (lf 1630362445917470762) (lf 113259898847256)) (node (lf 1368227) (lf 114363102445710) (lf 16443613405) (lf 105564793733166)) (node (lf 96218744414351) (lf 48934106587207) (lf 3440961) (lf 1876035))) (node (node (lf 11476787339) (lf 3959840811) (lf 63229100089443) (lf 3309941)) (node (lf 12282159251) (lf 5973286983) (lf 13577380161132188991568) (lf 12886179904)) (node (lf 30239724199943) (lf 62128917192721) (lf 3252619) (lf 12214362166)) (node (lf 106114751783057) (lf 53332287348809) (lf 3359055) (lf 13825253454))) (node (node (lf 113811198697611) (lf 1597507) (lf 1612345848116297798) (lf 3506559)) (node (lf 14563877013) (lf 58829979639883) (lf 1666395641519685682) (lf 12214255651)) (node (lf 8486322021408760414342) (lf 132506252353681) (lf 3522841) (lf 13825065018)) (node (lf 63225610002451) (lf 123709622509721) (lf 3440987) (lf 15033172058))) (node (node (lf 417811) (lf 1679561) (lf 13282196222757368004680) (lf 9664503824)) (node (lf 1581201) (lf 15906513101) (lf 13872528070710125199416) (lf 15033720928)) (node (lf 95668988559498) (lf 116562394103954) (lf 3440943) (lf 123158187999296)) (node (lf 11437260579116744491030) (lf 12765570287955625001034) (lf 3424615) (lf 15436914790))))) (node (node (node (node (node (lf 1138823) (lf 933989) (lf 1138823) (lf 1138823)) (lf 101167352135830) (lf 1567305453124878412) (lf 3309929)) (node (lf 14161191059) (lf 1876181) (lf 136904835915977) (lf 9664610320)) (node (lf 15100780697) (lf 12322848423588720623686) (lf 136905641107641) (lf 15436374118)) (node (lf 1433647) (lf 6241853525) (lf 3408183) (lf 131954281152576))) (node (node (lf 11208302727) (lf 136901614297241) (lf 53332555800657) (lf 3482023)) (node (lf 47832447000599) (lf 127008023060679) (lf 1639370194860933196) (lf 15369175064)) (node (lf 1384611) (lf 53331750412361) (lf 210015311609918) (lf 11677679662)) (node (lf 1450033) (lf 12617996333166656798742) (lf 3178821) (lf 868419))) (node (node (lf 43431850270727) (lf 4362592311) (lf 827491) (lf 3449251)) (node (lf 14429905047) (lf 14564270279) (lf 132507057856689) (lf 1278042)) (node (lf 10847144907794593103878) (lf 132505178595529) (lf 3449251) (lf 123157516910646)) (node (lf 132504104607913) (lf 53332287332377) (lf 3539279) (lf 13825359950))) (node (node (lf 7600842263877932630150) (lf 1630403) (lf 127008828350631) (lf 10939924496)) (node (lf 18925436946) (lf 1679437) (lf 1675403390463279188) (lf 12886237248)) (node (lf 15637749927) (lf 50033618231379) (lf 3227941) (lf 1876026)) (node (lf 12416622771) (lf 136903762026649) (lf 3318163) (lf 16107044954)))) (node (node (node (node (lf 1204363) (lf 15435907174) (lf 1204363) (lf 1204363)) (lf 35737953558553) (lf 123709890863261) (lf 3441003)) (node (lf 1220629) (lf 56630151028807) (lf 8855486620552901755048) (lf 10939990040)) (node (lf 12953264273) (lf 114912858300615) (lf 136905573990584) (lf 16107462768)) (node (lf 11142112670088899674150) (lf 16443416787) (lf 3522871) (lf 13826023502))) (node (node (lf 11208417415) (lf 106115288604825) (lf 12987084341976450695248) (lf 3391859)) (node (lf 10256777027746147745798) (lf 127008023044231) (lf 132507057627309) (lf 10201481240)) (node (lf 1482921) (lf 62127843434513) (lf 8657969249) (lf 126455514972206)) (node (lf 62126769446929) (lf 118211661586583) (lf 3293509) (lf 933955))) (node (node (lf 96216999387275) (lf 4228309039) (lf 1876195) (lf 3219847)) (node (lf 48932092846103) (lf 15638143177) (lf 132506990739632) (lf 15436316774)) (node (lf 127005875314855) (lf 132505178595473) (lf 3383707) (lf 12214681654)) (node (lf 8855234388183685070992) (lf 66526963769369) (lf 3424599) (lf 14362124374))) (node (node (lf 14026940559) (lf 630851) (lf 127008761233574) (lf 105562780467216)) (node (lf 1286297) (lf 7315529805) (lf 1117027413064843444) (lf 13825064995)) (node (lf 1400875) (lf 50033618214931) (lf 3162407) (lf 933946)) (node (lf 16443154581) (lf 8265118743802991411352) (lf 3490145) (lf 15369764960)))) (node (node (node (node (lf 1597587) (lf 16107044970) (lf 1597587) (lf 1597587)) (lf 1405189058262908952) (lf 1008927826794610844) (lf 3178861)) (node (lf 954848893111279762) (lf 56630151012359) (lf 59930565173291) (lf 105563317338136)) (node (lf 352291) (lf 114363102478534) (lf 2007277) (lf 16644333688)) (node (lf 11142112669538808283150) (lf 14564368533) (lf 3162431) (lf 1597530))) (node (node (lf 756688309946753158) (lf 9150449853405433594024) (lf 15101272273) (lf 3178869)) (node (lf 14429659287) (lf 8486466157489704943750) (lf 62129722695761) (lf 11678220334)) (node (lf 1876149) (lf 62128917192777) (lf 3187075) (lf 136351119769646)) (node (lf 106114751783081) (lf 118211594469526) (lf 3342663) (lf 117661569302606))) (node (node (lf 113811198713999) (lf 11806492703664705568816) (lf 1892455) (lf 3408255)) (node (lf 10268893333) (lf 50033081294923) (lf 64329148555347) (lf 16644276344)) (node (lf 127005875298439) (lf 132506252353737) (lf 3522833) (lf 12885426234)) (node (lf 1466419) (lf 119311441764505) (lf 3211609) (lf 131955757547606))) (node (node (lf 188435) (lf 1646787) (lf 66527500755017) (lf 117657408552976)) (node (lf 1253521) (lf 14832738507) (lf 66528305946681) (lf 737315)) (node (lf 96218878664843) (lf 118211795902611) (lf 3309867) (lf 113262583201856)) (node (lf 11437260579666835947558) (lf 6241869907) (lf 3342691) (lf 15033319520)))) (node (node (node (node (lf 4764852231) (lf 16643981426) (lf 4764852231) (lf 4764852231)) (lf 106115288719529) (lf 6376087639) (lf 3285391)) (node (lf 30238247673875) (lf 98531217821732469624815622) (lf 1630362445917274154) (lf 117657945423896)) (node (lf 1400995) (lf 113813011087502) (lf 16376496348) (lf 11677491246)) (node (lf 96768768688294) (lf 48934106488855) (lf 3473729) (lf 1597541))) (node (node (lf 13624270987) (lf 483379) (lf 106993846205060452603936802) (lf 3342709)) (node (lf 14429642899) (lf 7047028807) (lf 13577380161132188991536) (lf 1278019)) (node (lf 56628540203047) (lf 123709085573325) (lf 3260675) (lf 13087719478)) (node (lf 132504104607919) (lf 66526963769431) (lf 3408207) (lf 15369617486))) (node (node (lf 11745222791) (lf 581699) (lf 1612345848116297766) (lf 3539327)) (node (lf 14564139161) (lf 12175256455500821782594) (lf 13651113095330339110962) (lf 12215148598)) (node (lf 8486322024707295297670) (lf 8265082710607389065360) (lf 3162395) (lf 14362001466)) (node (lf 63225878437907) (lf 136903762043081) (lf 3473755) (lf 827482))) (node (node (lf 679955) (lf 1745097) (lf 13282196226605860028488) (lf 15369109520)) (node (lf 1843345) (lf 15906611405) (lf 13872528070710125068344) (lf 1876003)) (node (lf 11879686315) (lf 117661905731730) (lf 3457327) (lf 12885729344)) (node (lf 101717107957927) (lf 1810525) (lf 3457383) (lf 868453))))) (node (node (node (node (node (lf 1204359) (lf 1876082) (lf 1204359) (lf 1204359)) (lf 101167352037526) (lf 15101305045) (lf 3342697)) (node (lf 12013723795) (lf 1026937276964864194) (lf 136904835915945) (lf 136349106503696)) (node (lf 12953297041) (lf 12322848423588720623630) (lf 136904835801273) (lf 868387)) (node (lf 26941189349415) (lf 7852499029) (lf 3424567) (lf 12885835840))) (node (node (lf 10134610055) (lf 106115288703129) (lf 106390194929471084095537232) (lf 3506545)) (node (lf 47832446984211) (lf 127008023109831) (lf 1639371844329701452) (lf 126454038577176)) (node (lf 1417379) (lf 44535523123217) (lf 8658034801) (lf 123156980039726)) (node (lf 35737416622097) (lf 12617996332616565440534) (lf 3195205) (lf 1597546))) (node (node (lf 43433863553039) (lf 4362592303) (lf 860261) (lf 3506553)) (node (lf 118209782145159) (lf 15638012103) (lf 132507057660081) (lf 15033663584)) (node (lf 10847144912192639614982) (lf 114912858284177) (lf 3482023) (lf 12214640694)) (node (lf 132503030800529) (lf 66526426865689) (lf 3277139) (lf 136353267253326))) (node (node (lf 44533509398543) (lf 1663171) (lf 127558852821190) (lf 95667175669776)) (node (lf 14765236372) (lf 6241755211) (lf 1675405039932047444) (lf 1597475)) (node (lf 12416589993) (lf 63227757764691) (lf 3260709) (lf 15435874362)) (node (lf 16443154611) (lf 136904298930377) (lf 3375457) (lf 933978)))) (node (node (node (node (lf 1335435) (lf 131956831289446) (lf 1335435) (lf 1335435)) (lf 66524816023607) (lf 15101304989) (lf 3457387)) (node (lf 99516339658901) (lf 56630687899719) (lf 9150634525732254580904) (lf 95667712540696)) (node (lf 15101075609) (lf 114912858300559) (lf 1121530463204868280) (lf 933923)) (node (lf 11142049619144025096206) (lf 14295916693) (lf 3211577) (lf 14362001475))) (node (node (lf 13355901063) (lf 136902151184553) (lf 12987084341976450662480) (lf 3424627)) (node (lf 100615582834835) (lf 7896134315035445444742) (lf 15906480301) (lf 136349643374616)) (node (lf 1876137) (lf 62128917192781) (lf 8657969217) (lf 11677810734)) (node (lf 106114751783085) (lf 118761685926086) (lf 3342661) (lf 1597554))) (node (node (lf 9731956871) (lf 11732417495893935570990) (lf 1908965) (lf 3416479)) (node (lf 48932092846089) (lf 15638012041) (lf 132506990543024) (lf 1278058)) (node (lf 100617059360903) (lf 132506252353741) (lf 3211535) (lf 131953610063926)) (node (lf 8855301943827497320592) (lf 103972048106303450790821912) (lf 3473751) (lf 15369683030))) (node (node (lf 14027202705) (lf 696387) (lf 1908841) (lf 9664225296)) (node (lf 1286289) (lf 7315628109) (lf 2039929) (lf 13825761358)) (node (lf 58827831894059) (lf 63227757748243) (lf 3211559) (lf 16643981370)) (node (lf 1098979476296319124) (lf 9150562459341049888920) (lf 3514795) (lf 126458870415456)))) (node (node (node (node (lf 873787397950750854) (lf 16643981418) (lf 873787397950750854) (lf 873787397950750854)) (lf 106115288719541) (lf 6510338139) (lf 3244397)) (node (lf 954862087250813074) (lf 56630687883271) (lf 59930564976683) (lf 10201096216)) (node (lf 417827) (lf 936862535504150670) (lf 2007261) (lf 100067235512366)) (node (lf 97318524510375) (lf 9003002018649834406036) (lf 3350935) (lf 15033172035))) (node (node (lf 900812294115631238) (lf 9150418326558640242840) (lf 123709823844560) (lf 3228021)) (node (lf 118207768879239) (lf 1646665) (lf 62129722695729) (lf 12215091254)) (node (lf 1026919682631073954) (lf 53331750363153) (lf 3195139) (lf 12214288438)) (node (lf 97318524493969) (lf 1777753) (lf 3162443) (lf 13825163342))) (node (node (lf 11745222795) (lf 12953526449) (lf 57731273252903) (lf 3441023)) (node (lf 12416393367) (lf 58829174317131) (lf 1666395641519816786) (lf 11677319203)) (node (lf 6715398561535624495238) (lf 123709085524113) (lf 3162391) (lf 548922)) (node (lf 32439284424723) (lf 123709622509769) (lf 3359067) (lf 14362230870))) (node (node (lf 3422740499) (lf 1679555) (lf 66528037642313) (lf 9664413712)) (node (lf 1581209) (lf 15906480331) (lf 66527500640313) (lf 1335386)) (node (lf 95669055742114) (lf 117661972979906) (lf 3359023) (lf 117660629778496)) (node (lf 11437260579666835947542) (lf 6241869899) (lf 3359079) (lf 136354475212896)))) (node (node (node (lf 2617434119) (lf 106115288719513) (lf 6376087631) (lf 3375473)) (node (lf 47830433718291) (lf 118211393167559) (lf 1630361895557480490) (lf 10201284632)) (node (lf 1466531) (lf 1712209) (lf 1056863) (lf 13087653934)) (node (lf 96768768688270) (lf 47834326425623) (lf 3506497) (lf 1876163))) (node (node (lf 13624500363) (lf 3959840811) (lf 1035953273856082082) (lf 3252619)) (node (lf 118209782145171) (lf 7047094345) (lf 13577380161132188794928) (lf 1597596)) (node (lf 56628003266567) (lf 132505178595533) (lf 3293443) (lf 113261912113206)) (node (lf 132503030849681) (lf 53332287348761) (lf 3440975) (lf 126457662455886))) (node (node (lf 13892706439) (lf 614467) (lf 1612345848116068390) (lf 83572547584016)) (node (lf 7969822186296669536392) (lf 12175328513094859710530) (lf 1666395090623021106) (lf 475171)) (node (lf 11879653543) (lf 8855378520966094717072) (lf 3277083) (lf 737338)) (node (lf 100617462112403) (lf 119311441666201) (lf 3490139) (lf 1876058))) (node (node (lf 5570453523) (lf 1876169) (lf 136905372803303) (lf 126453501706256)) (node (lf 1843393) (lf 1062970472298815690) (lf 13872528070709319761976) (lf 1335397)) (node (lf 15906218155) (lf 1744981) (lf 3506479) (lf 15369502784)) (node (lf 101717107859607) (lf 53332555817045) (lf 3506535) (lf 1876074))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x207e33c81ab0e4d 0x1c6a410c4490949 0x19b2411c1ab035a 0x208e41186670352) (w 0x2096194841b0609 0x209e12e826308b5 0x20a6089811908b9 0xc62415c2c9050d)) (q (w 0xb0c18c482d863e 0x208c260482f863a 0x20ce32985f69063 0x17ec41ac6450af5) (w 0x1fbc23887f6906f 0x20ee1e686a69073 0x206c3f983cd0d55 0x16862a585a0907b))) (q (q (w 0x20ee409883b0fdd 0x166c41fc6450c85 0x210e12a84fb1083 0x211632186450c41) (w 0x6b412a48478982 0x212e16483f09093 0x15da426c3df050d 0x91438b45778ca6)) (q (w 0x19142f4484f848e 0x13f4321c42f0c86 0x214e23884f890a3 0x21562a686510a49) (w 0x179a42bc6530c81 0x194c32848598ca6 0x217629285e710b7 0x20cc320485f885e)))) (q (q (q (w 0x203c19d867e90c3 0x16b42f2856890c7 0x17f2432c2730246 0x21a623088678a8e) (w 0x149442dc85b0c81 0x215c2c1486b90a6 0x21b6105820490af 0xc6a437c1650921)) (q (w 0xbcc4154871804e 0x187a43ac31b10e7 0x21e632888778ca6 0xd061a08347050d) (w 0x185a1a3c5690245 0x12942b285698c7e 0x15a42d4487b8246 0x902252c273094a))) (q (q (w 0x48c2b2853b0b26 0x14ee09e818c8483 0x187a2b2c84710a5 0x6a412a45698aee) (w 0x211e19d86d08b27 0xc6a43ec65b0a49 0xcec217487f8512 0x220e125871a9103)) (q (w 0x1cda442c0630341 0x1f22443c243048a 0x1f6a444c4170832 0x222644487cb083a) (w 0x20c243ac8750639 0x5bc0c8483188e2 0x91c12187189117 0x13de27b84c0911b))))) (q (q (q (q (w 0x179c30f8255085e 0xa9c3f0488f8b32 0x31407548918f92 0x225610781f49127) (w 0x225e1638463091d 0x226619f82e10629 0x226e26882fb0999 0xeca012c0250071)) (q (w 0x17da01cc2c30592 0xcfc14345f790ee 0x11a244ec2c30562 0x1e0423f889f82a2) (w 0x1e243c2871b0e72 0x228e1f085109143 0x22963c886f3002d 0x229e38b80630e7d))) (q (q (w 0x1cf436e8057002d 0x17bc2f648a98e2e 0x17022cfc59f1157 0xfa428945c18c4a) (w 0x170e2f785c2915b 0x14c436348af8afe 0x161a459c6bb1163 0x194c2eb48b58a8a)) (q (w 0x1d5429887608baf 0x1f6c2988778916f 0x1e5437b80169173 0x1dcc37280168def) (w 0x1bec3cc80168dcb 0x1d6437080168df7 0x22ee15383148dc3 0xa1a32bc6570a49)))) (q (q (q (w 0x213245ec40b080e 0x10843e4484d87aa 0x1643db48bf883e 0x151c2be48c18dee) (w 0x23162ce81931187 0x231e37d80590f71 0x23263dc80630e4d 0x1dd4465c33d050d)) (q (w 0x1c0400b48cd8efe 0x105c3ef4701850e 0x194c2c148cf8fda 0x7e4469c59911a3) (w 0x235e2a4858a91ab 0x17222e6c6450b99 0x236e32088d98ca6 0x1b7639e86dd002d))) (q (q (w 0x15f446ec6250cb1 0x237e0c9857d8a4a 0x64c2a5c54b0b01 0x23862e685be8b03) (w 0x822471c175033d 0xef43a948e582a2 0x179a473c7450e82 0xf8428648e991b2)) (q (w 0x1dec10787f691d7 0x19342b148ed8e8a 0x3aa2c7c1230b1e 0x17b421648ef80c6) (w 0x18c0cf45498a92 0x1f3c379813691e3 0x23ce2d282728de7 0x150e09185430ad5)))))) (q (q (q (q (q (w 0x1bda2b5c5c90749 0x1b922e4c6fb082e 0x47c10448f580b2 0x15c07548f78236) (w 0x23d647a877491f3 0x23ee13282690769 0x96247ec24d0e35 0x194c2dd48ff837a)) (q (w 0xc24481c5e71203 0x176632785d8920b 0xd3c21b45cb8b96 0x13a424488bd050e) (w 0x22f2483c50d0a22 0xd241aa878d0f7a 0x149c29787889213 0x1dec29487889217))) (q (q (w 0x14c429587f6921b 0x14a43a9490d921a 0x219c2e7490f8e8a 0x244e1d2845f1223) (w 0xaca41ac8350b0d 0x19142df491584ca 0x24660a8846a922f 0xfc48dc1510345)) (q (w 0x16c18d83190566 0x20441b587e0923b 0x994135846c923f 0x248e238845e9243) (w 0x163e404858f0429 0x1b6636c871f002d 0x23ec47bc8f7002d 0x1e343778016924b)))) (q (q (q (w 0x249e21d87f08ddf 0x39a494c89d09a1 0xdd41d8492b8826 0x562497c3d5125b) (w 0xb2c24741598236 0x682498c4cf099a 0x196a499c149036a 0x114c285465b8bde)) (q (w 0xb342684935889e 0xbcc1b049378592 0x24e618d831d0592 0x1cd249dc5470c45) (w 0xd8249ec723077a 0x182249fc27d0502 0x13fa304c6410ca6 0x20e425d8845908a))) (q (q (w 0x250e155831a9283 0x9524a2c1a704a9 0x148c28f81a7118a 0x15a62b484bc918b) (w 0x18aa4a3c6450c5d 0x59c0e5462b8ca6 0x1d0c09e87e09293 0x18b432785849297)) (q (w 0x253e32084fe929b 0x1f6a4a8c31f0635 0x14ca4a9c7b9083e 0xc2b089558c96) (w 0x138c27e49578246 0x14e429b800292b3 0x19aa29cc5b30a6f 0x18b24adc75b00a6))))) (q (q (q (q (w 0x694267495d8c9e 0x25860b7819492bf 0x258e07b82110d41 0x148c26c894d03f5) (w 0x18b432785f8929b 0x1fdc4b188ec92cb 0x83c3c1496383e2 0x14cc0014967902e)) (q (w 0xb0c48a45338a6a 0x25a6017831a8a6b 0x215e0fc885709fd 0x14d618e85350631) (w 0x15e24b5c17d02f1 0x83c35745798c9e 0x71412c496d841a 0x1dbc0b7873492df))) (q (q (w 0x105c20d87b692e3 0xd14143495392a6 0x25d609e819492e7 0x10fa4bbc09b01d5) (w 0x162221fc121089a 0x83c12a49798a8e 0x25f623884fe92f7 0x16722ddc8770b75)) (q (w 0x1302311c6230a8e 0x76426f4845908a 0x15a62b4819090ef 0x13b24bac52312e9) (w 0x15e4316497f8726 0x18b6312860e8af3 0x17f24c0c15f033d 0x5bc24e497992f2)))) (q (q (q (w 0x182e327860a9307 0xb4075464f8b0a 0x261e1a68110930b 0xc6a4c4c21d04b1) (w 0x131c258498b868a 0x263e07886c2931b 0x18be31786450c19 0x127a4c8c4d70932)) (q (w 0x105c46049938c5e 0x254c180805f118e 0x265609e81f49183 0x265e3af84170ec1) (w 0x13424ccc4a10995 0x105c3f0499b834a 0x105c3f1499d8fde 0x192c2db499f8fe2))) (q (q (w 0x26861a484368b6f 0x268e02f80630db1 0x2126291851f1091 0x269639881a70d05) (w 0x26924d3c1850352 0x147c4be49a59046 0x26a609c81f892fb 0x1de24d5c2110f11)) (q (w 0xa7c1d949ad882e 0x3cc35d49af87ae 0x17ea4d9c77b1363 0x20dc23046458c8a) (w 0x26de153831c936b 0x1dd43b983431199 0x26e61c88286919b 0x26ee17c80390762))))))) (q (q (q (q (q (q (w 0x1dea4dec43b08c1 0x18c18c49ad935a 0x270621d8868937f 0x23d63ba805f11e9) (w 0xec24e1c57909bd 0x125425e49c5858a 0x123a4e3c18d08ba 0x272626584cf02d2)) (q (w 0x272e1e883d7050d 0x82c10882070e71 0x273e15483b4939b 0x257a4e8c3e7050d) (w 0x754104495f8942 0x26b64d889ac93a7 0x1d524eac12b0471 0x272c1d949d782de))) (q (q (w 0x276e1c5828693b3 0x22f22c0c5810c91 0x4ac0e74649853e 0x10ec3c141cf83a2) (w 0x8ca4eec78103a3 0x25e40fc49df82ce 0x11bc28849e188be 0x17f44e349e38416)) (q (w 0x15142a3861f0af6 0x160c2c385890a9a 0x147c108847103f2 0x12322a2c13d0a46) (w 0x151e284850d02d6 0x147c26085f708bd 0x160e27485088a9b 0x74c0b381690a21)))) (q (q (q (w 0x161e0d081a302ea 0x232a2fbc62d0939 0x14c18b48cb8686 0x18c18e49c78696) (w 0x279e1a4831493cb 0x148c09e858112f9 0x119c0b281568b03 0x8442c087a31242)) (q (w 0xf6439e86990f66 0xebc06280b5076e 0x9ac13286eb11f6 0x2c00880150db2) (w 0x1eac0d5831d0082 0x19c44f286d913ce 0x1e5420e8791138e 0x2c008801504ca))) (q (q (w 0x8140b081588b03 0x1a3400b49c78412 0x9a42c0468d8d32 0x107c3ef458184ce) (w 0x107c36249e98f7a 0x25542d249eb8d82 0x255a2d2c2730006 0x107c3f4495583ae)) (q (w 0x49400b49ed8f8e 0x27be1aa8286824b 0x27c634d841f0d3d 0x22fc3db841d0f69) (w 0x1f8c2a287e8917f 0x1c9434f87e10fca 0x27d616282ae93e7 0x14324fbc5ef0c4d))))) (q (q (q (q (w 0xed24fcc50902d6 0x234c12a49c5938a 0x119421f48d383ee 0x11960ef8204887f) (w 0x216e292885b09f9 0x195242ec85d0855 0x27ee29283fb0bb2 0xec216ac2d50b49)) (q (w 0x8fc26f49fd87b2 0xeac1cb49ff893e 0x138427c4a01875a 0x28160e284cc9407) (w 0x10ba503c47f09a1 0x1692504c3a511d2 0x13421b2c36d06ca 0x13fc0d2836d88de))) (q (q (w 0x2742505c21304aa 0xd3c4f749d187c6 0x183c31285dc93df 0x183e24f83fb0bbb) (w 0x52c00b8175026d 0x12b4143462582a6 0x13fa506c937099a 0x190e23883cd0c86)) (q (w 0x68a507c2a70769 0x17bc31949819302 0x16e2508c5df09ae 0xc16f85410b2e) (w 0x16e64fb85ec85bf 0x17b621789030609 0x12ea46bc8d70ba1 0x120c23449f78652)))) (q (q (q (w 0xc942174a13829a 0x285e0af8158942b 0x196e292865b0ba1 0x15aa32ac6550a49) (w 0x16bc139456b8ca6 0x149446e85fc8b5f 0x17f6398847108b6 0x1422329c05901d5)) (q (w 0x216421348dd8986 0x17bc2e846518ca2 0x216620886b48ba3 0x19742c6c5a30b19) (w 0x1c6a50cc52503ee 0xbc1d84a1b9416 0xac18a4a1d875e 0xac41d74a1f8632))) (q (q (w 0x287c1594a21943a 0xf6421b42b3862a 0x289607f871a9447 0x562513c0f30d69) (w 0x28a61018205005a 0x1492515c8dd086d 0x11c422d487990f2 0x17a42e683a2945b)) (q (w 0x28c60448204945f 0x121c23481610a21 0x28d60a684689467 0x16a41394a37890e) (w 0x11a401882ae8b53 0x21bc2364a3988ce 0x11fc284486f88ce 0x28f620986b49477)))))) (q (q (q (q (q (w 0xfc251fc1650919 0x29061d783b50172 0x116a2d6c5ad04e5 0xf645104a4388fa) (w 0x19463288524948b 0x177a482c905085d 0x21ac39845df8bde 0x17f62fe872c8bdf)) (q (w 0x17ea2f7c5ef0e59 0xa4418245fb922e 0x291e1488824922f 0x132a524c2a7075d) (w 0x42c35a4a4b88fe 0x293e1448308949b 0x1432528c20d04a9 0x58c0124a538442))) (q (q (w 0x10fe132843e804b 0x55a0f0c11f03c1 0x46c0ae41578236 0xde6134837882bb) (w 0x1102276c45309d9 0x99415a44418242 0xabe13282ae856b 0x5da1bdc26906f5)) (q (w 0x4740bc4177823a 0xdde134837682f3 0x56a1bec26906f9 0x47c0f1415b8236) (w 0x225e227889683c7 0x5ea158c2650561 0x99c171417b823a 0x12c622884b085c7)))) (q (q (q (w 0x1232439c26710e5 0x113c248448d889e 0x123e227848e8923 0x268a4d2c2511349) (w 0x114c4bf49a380b2 0x25ae08e896a92ff 0x214a4fac26513e9 0x111c23c48538a4e)) (q (w 0x139622584e488f3 0xb7214ec25d0539 0x4540b942dd84be 0x11ee223847a82e7) (w 0x139a23ec44708f9 0x44c0a144e78896 0x129e22484a68287 0x5c21b9c26106e5))) (q (q (w 0x44c0a34171822a 0x5160898144828f 0xa6214dc25d0535 0x46421e429984ba) (w 0x24be058892e887b 0x22024c6c4511319 0x99444e48818a5a 0x22561228894913b)) (q (w 0x26ea2c7c7130b1d 0x84c4e649bb91f6 0x189608e8624939b 0x247216fc25f05bd) (w 0x4544ab491d8022 0x282620c8a0894ab 0x17b216ac25f05a9 0x9841b245ed8836))))) (q (q (q (q (w 0x241e49a890686cb 0x190a494c2651251 0x14ac44746438a52 0x161e02b8586911f) (w 0xa29fc53f0005 0x14f400145418a82 0x14f62b081228007 0x48a2b0c5630245)) (q (w 0x165412741238ace 0x158e2d38272849f 0x1492139c5ab04e5 0x196429245678cba) (w 0x15562d185548a4b 0x17ca2adc5a30ab5 0x192c2d845958c96 0x155e32585568b47))) (q (q (w 0x15b22aec64b0ab9 0x192c2b9456d8c96 0x93e325824e8ae7 0x158a2b0c64d0ac1) (w 0x18fc31b45638c9a 0x16a631f85a88b4f 0x48a001c61d0005 0x187413941238c3a)) (q (w 0x15462f2855084e7 0x16b229fc5e50a7d 0x165c2a945ab8bca 0x15c62cb85708aa7) (w 0x15022c8c5970b21 0x46c00b45418b2e 0x4a609480168237 0x5a090c121002d)))) (q (q (q (w 0x47c00b411d823a 0x49e0938016823f 0x5a2cbc6e9002d 0x1c1400b45ad8dfe) (w 0x179638880168b63 0x5a2f9c70d002d 0x1c5400b461d8d66 0x18fe38480168c6f)) (q (w 0x4da00bc665002d 0x3c09b40098012 0x4e0098136801f 0x10f209bc6eb026d) (w 0x110221ec44504c6 0x59444b4441889a 0x48613581208c97 0x16b212dc25b0b2d))) (q (q (w 0x1e7c09b45978f3a 0x16b617d898c826f 0x17922d8c7a30b61 0x1eac2f945e58f5e) (w 0x187635f861c8be7 0x18fa31bc7b30c6d 0x19c400b463f8f4e 0x19362938830802f)) (q (w 0x116a32cc0051239 0xa2418a465d9222 0x19c616d89168ccb 0x1c5a359c5d90b79) (w 0x1ba6124871b0442 0x47a375c0290411 0x133a37fc00f0012 0x11d4432470585fa)))))))) (q (q (q (q (q (q (q (w 0x1c04489c688eb 0x1c3642a85988e13 0x13f627e88db0745 0x2722388c8e10615) (w 0xf417147158952 0x20c618d83150f3f 0x95244bc62d0a49 0x22ec39048db8e1a)) (q (w 0x13fa48bc2d305b6 0x11bc420c2551082 0x247626784cb034a 0x3c00980090db1) (w 0x295e06283b2931b 0x126252cc04101d5 0x31c36c4a5b8c16 0x57c1014a5d817e))) (q (q (w 0x135c4a385be94bf 0x11414a830894c3 0x1ace35983fa94c7 0x13f2532c2890609) (w 0x177c2ff44fd814a 0xb6c148845b07f6 0x8a4117898c8bff 0x22343744a678e56)) (q (w 0x245418d46e98e32 0xb8c534c03d000a 0xeba536c2b314d7 0x29be1b183f314ca) (w 0x13f2538c0a50745 0x138426b44fd8422 0x29d62d5860494e7 0xe8424c862d0b9d)))) (q (q (q (w 0xdac16d82910876 0x29e601e86d894ef 0x37a53dc0410639 0x237428e4a7d806e) (w 0x95431184c094ff 0x1c2604587088c47 0x28441fd4a8186f6 0x2a0e01583b49423)) (q (w 0x1262542c46f0995 0x1cac4c64a87894e 0x27ee16d89fa931b 0x2094544c01d0539) (w 0x1942545c329060e 0x11e427c46518652 0x20fc21d84d508f3 0x180c30b8a870cae))) (q (q (w 0x27ec1b485630b52 0x2a3632a860b05b6 0x2a2c1b8801d0a71 0xca41fd8825060e) (w 0x2a2e05a83b08a73 0x2a3e2088413050d 0x27ec548c3631515 0x2a562a1861a9527)) (q (w 0xc1c18285b31511 0x2a5e1e484250ac6 0x2a5c537843b13fd 0xffc20082db084a) (w 0xc845464a6f8732 0x1472546c427064a 0x208c4474a978726 0x1a3c08181010e36))))) (q (q (q (q (w 0x2a6621783cd0d6a 0x1cba54dc363075d 0xf3434783b71526 0xdc44ff4a93927a) (w 0x22ac54c4a9d8a82 0x1cd4194887d10aa 0xebc044837a9533 0x12042334a9f8766)) (q (w 0x1cd2551c2a51543 0x11bc4cc4a939526 0x2a4c546872e9333 0x1c74394887d1156) (w 0x55a546ca990e6a 0x29bc38c4a938172 0x170c4a3860b0e5e 0x1ca443e86570caa))) (q (q (w 0xedc54687350e3a 0x286c3474a6f927a 0xcac3338101020e 0x21f4455842f063e) (w 0x195c2d0883f0e6a 0x2a6439886b50ace 0xa942334a1b94de 0xb1c16184ca94df)) (q (w 0x133c16584cc951b 0x2a9605a83b29533 0x2a261838a890609 0x13e250dca1b0e65) (w 0x2e41d94aa789ca 0xbac17383049553 0xc2400c85409557 0x286e50d8724955b)))) (q (q (q (w 0x100e2d485e10805 0x11e62b1860308f1 0x11c425d82ef0949 0x16a614483b2894b) (w 0xb9e17782e70931 0x11a22f0c5430c0d 0x10aa301c46d058e 0x2a1422d4607945e)) (q (w 0x2a1618f84ca945f 0x95251eca3d050d 0x2c436c4aaf8b32 0xa441d040b7816e) (w 0x9f41618a9e9563 0x9f41528a9e9567 0x2ade20786b4956b 0x286e50d8a270e4d))) (q (q (w 0xeca55cc5430c79 0x152443e4abb8186 0x2af653a847a8a93 0x55a55fc22104b1) (w 0x2b0623484670062 0x82410381e503c1 0x2b1606081551587 0x2b1e15283dd0765)) (q (w 0x2b2610583b70a19 0x293a565c20b04a9 0x293e07583b30082 0xa1a566c38910e5) (w 0xf4c1434acf8912 0x12142334ad187ba 0x29be2428a6e95a7 0x2b5623382c51471)))))) (q (q (q (q (q (w 0xa1a56bc5a11595 0x20aa1f5c3eb07ca 0x2af2415c39105f2 0x142a56cc4bb0582) (w 0x16ba56dc4eb0436 0x15cc0b84add8702 0x251c26b4adf8a7a 0x11bc2334ae18cae)) (q (w 0xd9c1b785a495c7 0xebc144882486df 0x2632572c36307f2 0x88c2884ae79466) (w 0xbcc17a8a2295d3 0x16bc070854095d7 0xa2e00e828b15db 0x1c8c28e84e9153d))) (q (q (w 0xff41ff87190516 0xa2436b871d0e52 0xdac15d85388517 0x128c14589fb0ca2) (w 0x209425d83070942 0x115423f87310652 0xb6c50d86d70e3a 0x215430f846f0e4e)) (q (w 0x1cbc43e85df0b86 0x1c6229cc7330e4a 0x10041ff85af153a 0x2a7636b871d0e52) (w 0x1c8c54e8a9b13f5 0xa241488295051a 0x14e4396843b08b6 0x195432289470c16)))) (q (q (q (w 0x1cbc16d87330cae 0x14e623787270e4a 0x2b9a572cae507f5 0xaf455e4ae78956) (w 0x1cc419488250976 0x1c7439484a115ce 0x299255ec45509de 0x29962658467063e)) (q (w 0xca4412828b060d 0x13ac55e8a650e62 0xa2e1ff84010a12 0x1424270823b09b1) (w 0x10ec573c49f0e32 0x251c305828b0e5a 0x195c32a861f0b86 0x1104399885510fa))) (q (q (w 0x1c9439782db0e3e 0xa2e29c8a1b0e4e 0x2b94532ca650e61 0x2ad414382e5157a) (w 0x177c1b583690e46 0x21f44fd861f0b86 0x1104399872b10aa 0x1c9439782db0e3e)) (q (w 0x13ac274828b0e4e 0xa2e50d85390a12 0x19544a3860b15cd 0xa2c396843b0cae) (w 0xb6c3998a1b0a72 0xa2e51387250e5e 0xff429cc4a10a39 0x187c19486510976))))) (q (q (q (q (w 0x140423f88550e62 0x286c14583b708de 0x20942578a648ca3 0x119c51b8289131a) (w 0x1cac38f8ad115b6 0x170c328828b1436 0xc0456a4a1b90fa 0x1c7c22086510516)) (q (w 0x2af618f84d094cb 0x57c41283050e62 0x119c2348ac10512 0x21f42e18a651436) (w 0x1946328871f0882 0x1c9432882db0e5d 0xdac55846518e4e 0x179c21587269437))) (q (q (w 0xa2c532c3b710aa 0xa541468a9c8517 0x2a72558c43b05b6 0xc2c23083250036) (w 0x10ec1458ab1060a 0x251c305872f05b6 0x195c32a85c30c8a 0x1c9c328872d10fa)) (q (w 0x286a145c7330e4a 0x289c14546518cb6 0x196e5198ac08517 0x10da558c86708b5) (w 0xb4c3324ab7956e 0x2b9e07786b495cb 0x119a577c4e10a15 0xb141594af1854e)))) (q (q (q (w 0x9c414d4af3862a 0x1d42a082df0b6a 0xe8c1d083fb0042 0xb7e21d845a84e3) (w 0x22ec57ac2890e5a 0x2bd41d74af7862a 0x268a57ac3631492 0x21c41d949a386ea)) (q (w 0x13a42a348718552 0xb4c57a83fa95f3 0x11cc4324af595ee 0x1454265873115ef) (w 0x11bc36b871d0e52 0x135c143836905ca 0x1cb454f843b053e 0x142457884e109d2))) (q (q (w 0x1cbc2208af508de 0xa2c390872b0e3e 0x251c322887d0bbe 0x2be257dc7330cae) (w 0xe341434af984fa 0x2bec18f854895fb 0x56257dc72714ca 0x81c57fc48b08fe)) (q (w 0xcec11287310a22 0x14c05486670e2e 0xe9c04d80750a66 0xc6450f8289085a) (w 0x1c8436b871d062a 0xa5c22d4a1f8516 0x1ec284853308de 0x10ec26b84df09c2))))))) (q (q (q (q (q (q (w 0x2c0e27384d69603 0xd14582c4e9050d 0x2b64398833f1476 0x2c043968b030926) (w 0x9cc31c8a1f063e 0x1c7c39782d911e6 0x1b5c38e87290e56 0xeec277828b0e42)) (q (w 0x215430f85e70772 0x195c4a386450ba2 0xb4c42e83bf0d1e 0xdac43e85df07f6) (w 0x1c9c57d87230e66 0xefc53842d994ca 0x1444112865a8927 0xb6616c8724943f))) (q (q (w 0x137c38b81db0a81 0xa641b180b90b6a 0xaec01183af0766 0x1c7422d845d0512) (w 0xc6a2dac7230dae 0xa9c45d887114f2 0x29c62dc84be94cb 0xe8c1d080210535)) (q (w 0x299404483b28537 0x9c2532ca49054e 0xa7c54f427186d6 0xec18c4a7984fa) (w 0xecc05b868e95b3 0x13fa05bc3b7079a 0xfec2ed883f10da 0x297452083630116)))) (q (q (q (w 0xb8c36c81570502 0xedc166803d0052 0x299445d831b122e 0x11bc39782d90e6a) (w 0x2bc4153846d02ca 0xa2c390871f0882 0x20ac54b45db8e4a 0x21b6395871f1492)) (q (w 0x245e14587211346 0xb4c1fd836310d9 0x179c2eb8917063a 0xc7c3928727084e) (w 0x21bc19f82870986 0x176c16582d9054e 0xa2c390844115e2 0x2a4a2edc71f0e56))) (q (q (w 0x2dc1d9868f000a 0x176c05bc3b7079a 0xa9c578846d02ca 0x110416c87350e4e) (w 0x176e14587210e3e 0x176c436c93d10b9 0x2bd22edc2d90e4e 0xa2c390873108e2)) (q (w 0x195c322887d0bbe 0xedc39287330e5a 0x135c1fc8498922f 0x2bd44e484f10942) (w 0x21741db8a79122e 0xa2c390872b0e4a 0x191443e85df0876 0x19543058657128e))))) (q (q (q (q (w 0xfe639987350e5a 0x16d42788a9109ad 0x109c1db83cd0d1e 0xa2c1cc83f9063e) (w 0x191442a85e70876 0x1cd43968657128e 0x138c43243f98e66 0x17bc19a832f084f)) (q (w 0x1b5c38e87290e62 0x1cbc1fc886c8b6b 0x16ce2b185b287f3 0xb6439385db07f1) (w 0xfe613e841485b3 0x12f22edc32f10c9 0x142c12c846f034a 0x21b617a89b88bdf))) (q (q (w 0xec248bc46f08d5 0xbdc26549a3817e 0x26e619f847f1176 0x134252ec33f12e5) (w 0x1e7c18d4a9182ce 0x20c23cfc2a71176 0xbd44ed4a93853e 0x23642eb8270952f)) (q (w 0x18ea138c42b0bce 0x16e421745d78b56 0x11fc57844bb8976 0x11b424180b695eb) (w 0x2bd439a82a715e2 0x13e415f8478816f 0x11e62f38641085e 0x199c57dc0530635)))) (q (q (q (w 0x179c2178881063e 0x1cc4145872110aa 0x2c1e1c4837a9603 0x1b640138b09941e) (w 0x22ec532831b007a 0xa9c58046d9854e 0x299614587210e4e 0xa9c1d980891491)) (q (w 0x299653287229603 0x39c0ab80851481 0x1e7c36c80290502 0x119c23681650636) (w 0x1b66153871f0882 0x14741c683931491 0x1b6419f84c3050e 0x11042338af51546))) (q (q (w 0xff4395871f14ca 0x1c8415382d90d6a 0x116a36cc7230516 0x2a7425a845d0046) (w 0x16d458183f30932 0x2574305872d0876 0x18ec32b86450caa 0x1ca439883350b56)) (q (w 0x1c9c20083ff0e3a 0x179c217872f05b2 0x15022dac72710aa 0x116c30d83710046) (w 0x11bc25389ff08ba 0x12a424c84cb0e32 0x1c7418a883105a6 0x12cc39284010dae)))))) (q (q (q (q (q (w 0x12621b8c72f0876 0x11bc26584a107ee 0xc7c1b8828908b6 0x182c4ae8645085e) (w 0x215432a86570bce 0x1cb42da872f0876 0x1c9c39287330db2 0x16d6145872105b2)) (q (w 0xb40ab81ff0a19 0xecc1c6886f02ca 0x11b423380b7153e 0x1cac1538a49156a) (w 0xfd426b40b7876e 0x1cd4237850909c2 0xedc16c85fd08b6 0x191432a895d0876))) (q (q (w 0x2c0a2fec72d0cae 0x8c22e84711536 0x16ac2d1863b0532 0x17f414482bb11e6) (w 0x100438e87290e62 0x1c8c39382d907fe 0x257421d83b70516 0x1cb432b86450caa)) (q (w 0x1b662748a7e8bfb 0x1cd41e68aa50d1d 0xcfc1a282870db2 0xff4395871f06e2) (w 0xfcc5434371876e 0x186452184f109ae 0x116c16085ab0c0a 0x17f425983710512)))) (q (q (q (w 0x195c305895d0c8a 0x2dc396843b0caa 0x1c8c2da872f0882 0x1c8438e87290e3e) (w 0x1ccc1ff84010516 0x2de39382d90e4a 0xdc623382cd10dd 0x16d647985a30535)) (q (w 0x16d22fec5d10c65 0x179c2e8842f066a 0x1ca4398885510fa 0x55a302c28b0e3a) (w 0x57c0c0898d15b6 0x10bc18f84d10996 0xaac1d085cd0bd2 0x11fc23384690512))) (q (q (w 0x290e270851c8557 0xaf441884f90952 0x20fc1d085b50512 0x1ca42f385e911b2) (w 0x299639084550e3a 0x147427681ed01cd 0x2a1e41882810952 0x1a3c051803301a1)) (q (w 0x3842a0808d0122 0x1474254828701ce 0x2b9c33383370b5e 0x23642ad847909c2) (w 0xa2415083a10ba6 0x1c64532842f150e 0x1b5c38e87290e56 0x1cd425986b507fa))))) (q (q (q (q (w 0xffc22a86050556 0x1c7c22082d90802 0x2dc399872506d6 0xce14587210e4e) (w 0x119c051c4c30a39 0xa2415e84f909c2 0x236441f83a10b6a 0xc7c21785e70bd2)) (q (w 0x1cd422a871d0e52 0x181401987210556 0x10041fe828b08aa 0xdac39382d907fe) (w 0x11043928733016e 0x1dc2d240338e3e 0xe8426f8021051e 0x19542e8895d0746))) (q (q (w 0xcc396843b10fa 0x1b5c38e87290e5e 0x1c9c16c83ff0802 0x1c9439980b706d6) (w 0x2b9c08188228067 0x1cc442a861f0982 0x287c23f846f0d6a 0x2c0a068c71f0882)) (q (w 0x1cbc21d865512ba 0x1a3c31d80d10e5a 0x24f41dd83bf0b56 0xcc1db8425077a) (w 0xffc05b839906d6 0x1c7439487250802 0xce39982d90e4e 0x55a05bc2a115a5)))) (q (q (q (w 0xbec14340d182be 0x13fc25c82548517 0x22ac41f8599085e 0xa3e43e865710aa) (w 0xcec44085b90981 0xb661b583a28557 0x130223cc36b0741 0x172c1d344b988e2)) (q (w 0x289c019455b87f6 0x132c280851c8067 0x20c22dac4a90b4b 0x9622dcc27b058a) (w 0x12ac533850b098a 0xe4451e45cb8a2a 0x1cac38f85a5059a 0x14a439a85cb0996))) (q (q (w 0x14b439885310e36 0x1816275850c8bd3 0x7044c685e914ce 0x172c26784cb02d2) (w 0x14a439a85310e36 0x144a333c52d0e62 0x714533898d09d6 0x144e26584d10956)) (q (w 0x1b5e264850704b1 0x2634394c4eb0a39 0x1b5c2668a050382 0x172c395871f1056) (w 0xbe407d835c8daf 0x132412c85030a3a 0x299a49ec5cb0596 0x24f426685110382))))))))) (q (q (q (q (q (q (q (q (w 0x1c6c33385cb0dae 0x1cc429487350a62 0x142a333c7270a5a 0x714533898d09d6) (w 0x14bc512493d8382 0xcc3338033140b 0x286c4708670944f 0x1cbc2208a390e5a)) (q (w 0x1ccc39187210e3e 0xb6c3598670947b 0x289e51387308d67 0xa4450d843b0cb9) (w 0x11bc23f872d0e5e 0x12a439187330996 0x1c7c1db89d107b2 0x146c284465d8e56))) (q (q (w 0x22f424484cb0e5b 0x1cac38f865d086e 0x197633387210e4a 0xcc397c52b1449) (w 0xcc333865d0e6a 0x28c51e465d944e 0xc7c1db839307a2 0x1cac38f89ef080e)) (q (w 0x101c051473386aa 0x1cac38f89ef09d2 0x1c7c4f784e90a12 0x1cbc39a4a258e56) (w 0x19743998a250e5f 0xcc3338725144e 0xa1c17e84ca8cbb 0x1c6c36b85e885fb)))) (q (q (q (w 0x1cc429487350a62 0x18144c645e98a5a 0x122c26781c114ce 0x1472289c5130b96) (w 0x25e422d45cb8b96 0x13a442c85ca8ccf 0x144c19f8345050e 0x1c6c39a87310bd2)) (q (w 0x1c7c29885290a5a 0x144e32e80330e56 0x1c6c29785b50e61 0x274445e833d149a) (w 0xcc395871f07ce 0x1cbc28987270cba 0x2adc28987270066 0x1cc22f4c5130e4e))) (q (q (w 0xcc2f48349140a 0xce28987270cba 0x2742289c47f08cd 0x14fc31d45e9867a) (w 0xcec53888808cbb 0x159623885648daf 0x1cae01680890235 0x5ca397c0c301d5)) (q (w 0x1d4a2b9c53d0ae6 0x2d434847318426 0x108c3a988e7079a 0x103420482868e67) (w 0x4c00786dc8813 0xcac334440d8e92 0xa40cc80d090b3 0x1036004840c81a3))))) (q (q (q (q (w 0x4424bcc1b3033d 0x56c0d14a0581ce 0x25ac0d14a259302 0x5e40ce496b8342) (w 0x28f60df81a0944f 0x13e2526c14b08d1 0x18c18d4a65907e 0x29c617982e294cf)) (q (w 0x1c4614887111435 0xc1a272cab909c9 0x175c55349039206 0x10363a4840c8baf) (w 0x21060d484711081 0x11c427f886108bd 0x5940ad48618426 0xb5e16b849c950f))) (q (q (w 0x216254dc14b0339 0x216638b88a700a2 0x83447683e10d41 0x28be4338a2e953b) (w 0x135a552c1d909b1 0x1384287496592ca 0xebc39583b28a1f 0x4ac0d989308e57)) (q (w 0x2ade0318952954f 0x952469c20d11a5 0x2c1c1d948d591aa 0x2b9e06186fa95a7) (w 0x25aa57ac087023d 0xc6a585c005005a 0x2c364f28a7194e2 0xeca587c2570221)))) (q (q (q (w 0x2c4618d8acd959a 0x273e15489cf13ca 0x2552589cab701d5 0x23440fc81f70282) (w 0x26b410682550b32 0xa9c4ce86c701e2 0x68c0d2803f13ca 0x1e5c291851f0342)) (q (w 0x1a8404d86f90fd6 0x1bec0628745016a 0x2c4c5858889017a 0x255655b89530ec2) (w 0xa9c4ce89bd0fe9 0xfc3f889e50512 0x166412a81a5033e 0x7e42c488d110ce))) (q (q (w 0x147c07889ad041a 0x2d4350809b0a46 0x2f437d80c50e8a 0x254c5898b0b1112) (w 0x1b1c4aa8139156e 0x26f616282b092ab 0x1cba55bc3b50762 0x3c4360472f80ba)) (q (w 0x148c28f88d29617 0x2c560a8820691a7 0x2c5e08e811b0345 0x2c66132826713c9) (w 0x273e03180c3139d 0x442587c0dd161d 0xa9c4f24b1b837a 0x67c0b0803f02b6)))))) (q (q (q (q (q (w 0x289258ec0630342 0xc6c18c82a7007e 0x234c0ec87e6963f 0x1d0c05a869f0136) (w 0x1f2458980c50ebe 0x234e4aa8419082e 0x234c4d680f10d89 0x234e4aa8417034a)) (q (w 0x1f9a46ac20d11a9 0x162443384610876 0x26c291820d03f2 0x4e43a180b50d3e) (w 0x279444882890fc6 0x18c0d0819f007e 0x1f7c4e786f711a6 0x2c4c06280bd12a6))) (q (q (w 0x255420c84170f92 0x2c8412c89ac9643 0x1bdc06288d3163a 0x1f244e78b13017a) (w 0x255420b87df0832 0x5940ab48d392a6 0x1d120abc46708da 0xd3433c4955953a)) (q (w 0x2a760d481a70fe6 0x1a3221cc439093d 0x11b2589c69d017a 0x12342854b21854e) (w 0x2c9615381569647 0x4b40b081e10409 0x26b2593cac302b2 0x6ac0d4867701f6)))) (q (q (q (w 0x6a407d877a9653 0x2cae4698727103e 0x19aa596c13f12ad 0x76426d4b2f8356) (w 0x64c0218a549663 0x202a599c523031a 0x16cc14c4b35926a 0x6a446a429984ba)) (q (w 0x2cde17c83608b67 0x2ce63a284170e85 0x257426d4b3b9126 0x2cac2a287f6967b) (w 0x105c59489f28a8b 0x115425988d30a8a 0xea457c837a8a8b 0x76c2a58b3293e7))) (q (q (w 0x1384230894d0c02 0x29e41d785470512 0x10ec09e84550966 0xeac1e98874929b) (w 0x27cc4a64b298022 0x26c22a84b30fce 0x1fd2595c7930fba 0x105c2238797129a)) (q (w 0x4f404d8b2b0a9a 0x2a7c14480bd13e6 0x233c22a84b315f2 0x25362a5818c8a9b) (w 0x153659d882d0a99 0x20b633c84170ced 0x29e414382e10a99 0x12cc2a28b2915f2))))) (q (q (q (q (w 0x233c00880b508aa 0x26b407d882d0356 0x2cec04d813d0b66 0x15164cf851f0a46) (w 0x153635084170d3d 0x27ce39384170e49 0x2d4469854d0a8a 0x151605e80c30b92)) (q (w 0x3aa594c1d903e9 0x2bc43fd45458a8a 0x1b32595c44d089e 0x6a45284b3381e2) (w 0x2cee220815694a3 0x234c15388930186 0x15144ce89b704ce 0x27ce46989f2967f))) (q (q (w 0xc6c59f8acd141d 0x2cac4ce82a7136e 0x2c4450745458a8a 0x1f92566c2a7136e) (w 0x1f9a588c7f3082e 0x1fa259fc7f5082e 0x25ca4b1c963082e 0x2266008831b1132)) (q (w 0x227414382e10631 0x4444c82a7053e 0x6344af849c9133 0xc64169899f02de) (w 0x9624afc9f30a46 0x8344d6895f0992 0x163430581f90416 0x117c30085f90a96)))) (q (q (q (w 0xa24153899d027a 0x27cc4498b390a46 0x153404d85451622 0x257e23780eb016a) (w 0x130c1c6838b0a39 0x22644af831b075e 0x3ac06180bd0b92 0x257e46785451622)) (q (w 0x265a4b9c1c104b1 0x14444b1495f92be 0x1fda4b1c20b0422 0x2cfa5a0c7e9082e) (w 0xb4c24f4b438876 0x265c144816f063a 0x2bc44ce843b08c2 0x444f98441167e))) (q (q (w 0x3ac06180bd0b92 0xa9c2354b45933e 0x4e409e899d08d7 0x11045924b4793e6) (w 0x18b44338b449693 0x26c5a381f90b12 0x15344af89630a46 0x224c0758b39016a)) (q (w 0x13fc2378b4492bf 0x2344433862d0c82 0x147c09e81f90b12 0xedc04d89f30a46) (w 0x22641e98b410422 0x2ce405a854d119e 0x30c05e85c91126 0x151458880eb12be))))))) (q (q (q (q (q (q (w 0x15145a4899c8a8b 0x1724008889311a6 0x151607580c3017a 0x113c22884cb1005) (w 0x2a3416683b28b93 0xb1c1d948998996 0x182c2fc495f859a 0x2d16023819292c7)) (q (w 0x26f22a2c54512a5 0x26f61da83b10056 0x2d1e59380291585 0x21022d4c3b70b51) (w 0x148c28f89ad139a 0xa4015846c939b 0x15341db89cc9693 0x3a41ba892f0762))) (q (q (w 0x15362a288c113e6 0xec2460c8c10a89 0x22c11089cd87e2 0x3a446989c7040e) (w 0x23042a2895300be 0x26d44ba4b4b81ee 0x3741d849b5827a 0x81c5a5808b0222)) (q (w 0xa244da8b39138e 0xa1c17a82f9062a 0x3a447d804111a6 0x15144a9805f00a6) (w 0x26744f988cf1182 0xdd41c883b0969b 0x23ec5478b4c969f 0x3a44608b4f119e)))) (q (q (q (w 0xe45494b4d8a8a 0x254c5a68a9384f6 0x27cc0b7854501d2 0x18244be4b4d933e) (w 0x13442508b110936 0x44410e848f0a3a 0xedc105899d161e 0x1342304cb4101ba)) (q (w 0x8e4588816702d6 0x25fc30480f10a9a 0x23ec56882871682 0x2a4c4cf88cf00a6) (w 0xec406e81df0622 0x254c02f89c70116 0x2ce410388c111a6 0x27cc4ce8289136a))) (q (q (w 0x15362a280e90082 0x2d2c304c92b0221 0xec406e854d0502 0x271c10380830116) (w 0x234c14489b51672 0x230402f80530082 0x254c549899d13e6 0x137a2a6c54501d2)) (q (w 0x7644e148cf92ba 0x22c4e38b3912ea 0x2cfc2a683b506c6 0x3a402088d3169a) (w 0x23042a2895300be 0x267c4f9816f133a 0x265c4cf899d1686 0x2306220846c8a9b))))) (q (q (q (q (w 0x3a447d854d054e 0x2cea2a6c54512a6 0x17c15388d303e2 0x151407488fb12a6) (w 0x88454983f092eb 0x82c06e88c5135a 0x22c4ba8b39040a 0x1045078b010712)) (q (w 0x1642a6811b0272 0x27cc07488fb00be 0x15144a98053105a 0x118421d899e918b) (w 0xa2459f899d0272 0x5744e3808b076a 0x153408d88d3118a 0x3a447d805f00b2))) (q (q (w 0x2c424bac54512a6 0x152c0c981ab09a2 0xed418889750c02 0x271c0b2815f0116) (w 0x20b4462815d02b2 0x104469852313e6 0x153408d813900a6 0x23ec4a9805f00b2)) (q (w 0x576444854501d2 0x151606080bb1149 0x1536002800d0191 0x1b1a300c54501d5) (w 0x30457a482d81e2 0x39a444c2070406 0xa8c4c548c5812e 0x234e23f84688547)))) (q (q (q (w 0x24524a9c1390319 0xc7c1b64975868a 0x250e02f894286db 0x22f24c5c0f30d89) (w 0x103c36242a18542 0x267609c89d2932f 0x262a4cfc2f505c5 0xb1c48a49b5883a)) (q (w 0x27ce16289149387 0x13624dac9b502b9 0x12242654b0f8876 0x14bc0d485689623) (w 0x2ce619486728ad3 0x1ce259dc32d0981 0x12ea427c84f11fa 0xca25dc52d0652))) (q (q (w 0x14b44fb48fd932a 0x5c429f8574932b 0x3c00485e482e3 0x6bc00449f7900e) (w 0x6bc37f4b3f836a 0x243704b41836a 0x1b825a1c765001e 0x6725a5c6dd0492)) (q (w 0x3c004811d0236 0x4c5a14b4d826e 0x2d360098b4c969f 0x2400780130dc9) (w 0x1743724b518efe 0x2d5616d877896a7 0x1aea5a9c05716a5 0x220c3aa4b5781da)))))) (q (q (q (q (q (w 0x23063b988c09107 0x1dda5acc603055d 0x6725adc7810522 0x23025aec16702c2) (w 0x2d5a5afc78116b2 0xe2c1bc4b6181ee 0x2d962558aa696c7 0x90c5b3c0ed0d71)) (q (w 0x1740754b6996c2 0xcac19d87c296d7 0x220459c842e96db 0x1b5a59cc5230a42) (w 0x2dbe29185210356 0x2dc64de815100c9 0x12ea5b9c38907e1 0x1b3436886c108e2))) (q (q (w 0xf343444b758daa 0xf3434f4b778daa 0x26fc55b4b798fd2 0x220e446888296f7) (w 0x123a5bec32d0c85 0x27bc2684b7f92be 0x11bc22084689703 0xc242df883f09fe)) (q (w 0x1d6c2918521065a 0x2e0e3b783b70cd6 0x8e40b3816b1701 0x24125c0c0ff07a2) (w 0x241629185210656 0xf645c08b830ed5 0xedc14489050ec2 0x79404583b1076a)))) (q (q (q (w 0x2da410581510412 0x1d94062804111f6 0x14433580630eb6 0x157c0714b819126) (w 0x241414a80038006 0x118421d876881c7 0x293c14485bf0c8a 0xcac07183b70766)) (q (w 0x1db410487610272 0x1d9c35c808b01e6 0x1d6c3358b81137a 0x10429187570dbe) (w 0x2494039806300a2 0x38e062889300ae 0x1e040e8c1d108c1 0x2dda2afc0f10f0e))) (q (q (w 0x19142af81110442 0xcac4828a4f0b7e 0x224c0208b690a46 0x82409c83b30512) (w 0x157e06283b10116 0xcb422f85fb149d 0x13443fb87f308e2 0x157c3f7877b0442)) (q (w 0x4e41d982890a46 0x3141d8808b0412 0x1f1c32187c28abf 0x232411084d116da) (w 0x157c3ba869b0f7e 0x224c5b4820b0a46 0x17ee07886608abf 0x257c2af8b818cda))))) (q (q (q (q (w 0x5440cc82b11566 0xec41d9808b0412 0x24940318051030a 0x90c062889300ae) (w 0x224c0288b808abf 0x14725c0c0e30486 0x4c0ce839102fe 0x87412b897f07e2)) (q (w 0x24143ba87bd0442 0x22c1da8289058a 0x2da40a8820903ca 0x12845ba4b83876e) (w 0x85c26880130306 0x1e125bac52301e2 0x1e043c48b7d126e 0x9fc5ba86950eea))) (q (q (w 0x148c1f88b7f1096 0xedc1218b690416 0x22c104816106ea 0x2dd60628893137a) (w 0x4443bf892b050d 0x6645ba822107ba 0x22c04282090336 0x2da45c189bd06ea)) (q (w 0x144062804111f6 0x2dd6121889300c6 0x1fcc250832d1281 0x8240cd84d10306) (w 0x2dfc1ba808b1096 0x2da41058521137a 0x8843fb87b9076e 0x8743f682170026)))) (q (q (q (w 0xa041ae84ce9097 0xb1423483f10922 0x22c0bf83b50882 0x212c0a88209033a) (w 0x85c10e82570026 0x2dd43f6877b0442 0x23ec5b4855f1702 0x15c492806300a2)) (q (w 0x38c12180c51126 0x59c0bc8a9a8abf 0x8240f282390256 0x3fc35d484b82a2) (w 0x90c2af894181e6 0x92c35a40e381c6 0x26f619d86428abf 0x220c078855f0d71))) (q (q (w 0x822071c0e316eb 0x220c11c814f03ca 0x3c435c4b7d96d2 0x38c0628b7d1703) (w 0x220c02e81a09707 0x2e1610e816702c2 0x2e0c0788b6b0abd 0x38c0628b8516fa)) (q (w 0x2d0c1218b508abf 0x8845b588829707 0x38e06280e30abe 0x221c3aa82490e71) (w 0x2d0c124840c8abf 0x1ae412486b69687 0x9243b24b6b81e2 0x157a5c2c013081a)))))))) (q (q (q (q (q (q (q (w 0x2e1e0718b6b96d6 0x157a5c4c0f10d6d 0xb6c1824b8b9702 0x2e3e16d8306971b) (w 0x225c8c0c51249 0x26325c9c229045e 0x3aa5cacb51048e 0x1940754b978056)) (q (w 0x2e5a5cccaf500cb 0xdec4e64b9b8186 0x10524e6c27b0502 0x10ec3a54b9d8722) (w 0x148c2908606973f 0x2d44122840c8c0f 0xd441ab82869743 0x9c01681a086a3))) (q (q (w 0x14341668a3e86af 0xa041ae4a3f8a16 0x2e96194842c9747 0x2d740d0803b02f1) (w 0x2d760b381610256 0x6a45d3c4710979 0xe8447083049753 0x2eb623f84cc9757)) (q (w 0x10da548c48b1521 0x28ac28e4baf93de 0x12a428e4a2b917a 0x2ece2a585d29763) (w 0x116a1acc359050d 0x1c158496592ca 0x12425dac37b153e 0x2ede283816b059a)))) (q (q (q (w 0x11a25dcc16f0935 0xf0427e4bbb890e 0xd2c02a831889fb 0x245417a8830977b) (w 0x2a3c28e4bbf8566 0x2f0e11082029783 0x47c08d8b831696 0x83446d4b4b826e)) (q (w 0x21a42924bc58a62 0xdac2ad48698876 0x2f1e07f87448ab7 0x6d40d784eb0819) (w 0x2f2e018872a9793 0x2e1c2868bc904b1 0x3fc3a283bf0e82 0x1c5c1218739076e))) (q (q (w 0x12425e4c2490496 0xf345e34bcd8596 0x1ce43488bc90ea6 0x14425e3c2490486) (w 0xf043504bc98442 0xefc3fb4bcf877a 0x1a725e8cbcf0d5e 0x7825e9c7cb079a)) (q (w 0x2f5e0f38bd58116 0xb2c24684c9033d 0x9f4140835e97b3 0xdac530867097b7) (w 0x1dd25eec43b0a46 0xefc4d94bdf93ca 0x2f8612186950eee 0x8140458b531125))))) (q (q (q (q (w 0x2f8406280e30762 0x38e5e38243076e 0x2f865e88bd30fb1 0xefc3da4be38442) (w 0x79c1014be58d36 0xec45eb820497cf 0x2fae49288a497d3 0x2fb61d782c71441)) (q (w 0x2fbe318886708b9 0x2fc63f883bf0d51 0x24925f1cb8717c5 0xec410280570116) (w 0x2fce06288930e5e 0x3ac103819904b1 0x6bc09b8b4097eb 0x2fde0f38259036a))) (q (q (w 0x2d2a5fcc1af04b1 0x24d412c81af001e 0x2fdc101814909d6 0x24d45fa80bb0182) (w 0x2f8c5f98be114a6 0xedc5e380e301fe 0x2d2e01d819c81c7 0x81c101808703c1)) (q (w 0x101c258851c97c7 0x3145f44bf38502 0x1cd439186e914a6 0x3fc39383cd077e) (w 0x2f1c07188830d1e 0x38e5b4824b076e 0x682347c05b163d 0x244422e46e99696)))) (q (q (q (w 0xb642fe84de8e4f 0x5940d045fd86d6 0x2f6418d4b1f82d2 0xb8c4174b4b9386) (w 0x4c31f4bc784f6 0x8a43ff8b93001e 0x14445f04b93845e 0x24441d34be9876e)) (q (w 0x148c21d836b08c2 0x46c58c86ee9223 0x7140e0840c97eb 0x1d3c194873e97ef) (w 0x9ec14083ec97f7 0x1106135844097fb 0x5722d6c1810b59 0x3142a245818b02))) (q (q (w 0x2f3e5e78bd28a8b 0x2a5a436c26710d9 0x4c37f4a9784d2 0x2f4e1a28b108dff) (w 0x2d9216cc41d05b1 0x2e145a14b658266 0x19c620f86709687 0x286a559c2c91565)) (q (w 0xb242dc4a1b883e 0x255612889548b73 0x180225dc41b0975 0x14b45d246019126) (w 0x2e962938ba8970b 0x2b1257cc28515f1 0x107c3284ac5800e 0x2c760028b1c8ca3)))))) (q (q (q (q (q (w 0x5c2347c0050d1d 0x9145284171822a 0x15a6123856894a3 0x2f0251fc935147d) (w 0x149c4354ba98266 0x28360998a0c90d7 0x235236bc52d0dad 0x44c59648d5848a)) (q (w 0x11d62238474965b 0x2eaa430c52b10c1 0x9145e24bab8842 0x16ce12385b29783) (w 0x2172420c2471081 0xa45b84bc58a62 0x17fe21085fe96e3 0x282a48ec52b1239))) (q (q (w 0x105c1384a0b8a56 0x105e09b86fe84e3 0x11e2249c4190925 0xf7453c4479883a) (w 0x2e1620d8b848dff 0x2942553c133154d 0x107c4fd4a518a5e 0x24f60de893c93f7)) (q (w 0x1aca388c4210e21 0x18c58646b38842 0x107620e855a961b 0x16ca2adc42114ed) (w 0x14bc42045b38a5e 0x29de4c08b4a9083 0x12c2252c5270949 0x11c1844b4b82fe)))) (q (q (q (w 0x106620c82910656 0x2a0a5a7c765169d 0x53c5614a83804e 0x114149830897ff) (w 0x1044bb4c018a46 0x14844828a091807 0x301e21d845c980b 0x157a604c4a310c9)) (q (w 0x30361248c0b9712 0x303e0188463150d 0x92c608c0f10d69 0x52402b8a269827) (w 0x85c12c4c159266 0x305460ccb4d182f 0x1b0260dc4ab182b 0x5e260ec6610656))) (q (q (w 0x308601f8c1f82fe 0x308e03189bf033e 0x133c2278c1b1825 0x309618f8c0d09a2) (w 0x307e0ce86e9183d 0x309e10e82171699 0x30a600880150dc9 0x30ae1218c251361)) (q (w 0x1c416780f50049 0x1dec195866d00a2 0x308c60f87751856 0xc7c12184cf09a2) (w 0x117a012cc251106 0x2ec23240718522 0x1c4616d87109847 0x309602080630eea))))) (q (q (q (q (w 0x3034615c0bb01d5 0x11bc60f84cc985b 0x10ec230845b0272 0xc242df86450f06) (w 0x1dd414880250082 0x90c4418c2d00c6 0x90c3c087870a46 0xabc2208602985f)) (q (w 0x18c61781511182 0x220c1218399185a 0x2ada460cc0d000e 0x22c0a880eb00c6) (w 0x1ddc5c382051112 0x5400680bb1182 0x220c6068243000e 0x170433887789183))) (q (q (w 0x3ac04d83a50b9e 0x9407185230522 0x1ddc0a887810f06 0x2d4c60681a11126) (w 0x9612188831182 0x25d64df897513c9 0x224c4ba80250ee9 0x5440a786e5007e)) (q (w 0x23045a981a1033e 0x9660682431106 0x4cc0bf8abf1261 0x6840a88933033e) (w 0x24940458ab69183 0x562616cb87040a 0x920acc1e1000e 0x30c61258c2f9822)))) (q (q (q (w 0x30ce22784510999 0x303461888c1182a 0x305c60648c1804a 0x11042364c15804a) (w 0x2a9c15781511863 0x2e1c1108c1b1532 0x303460a8b4d04b2 0x17403180251866)) (q (w 0x9460689891182 0xeca012c24b185e 0x52449848c18562 0x54451f4aa782a2) (w 0x306e0748206982b 0x742617cc150342 0xa4418485bf0c8a 0x5445c387810eee))) (q (q (w 0x148c10482050272 0x30345a980bb0082 0x1dd4028866d065a 0x746121888300c6) (w 0x220c0718c250ef1 0x11045af8c258486 0x7f45afc7770f06 0x1740318c2f170e)) (q (w 0x1e143c381d1181a 0x30be1218883004a 0x1ddc3bc8bdd0f05 0x15c0a8878116e2) (w 0x144336832d0176 0x22c60680630eea 0x2d4c3c2878703a2 0x1e0261ac2431106))))))) (q (q (q (q (q (q (w 0x1e0c2208469184a 0x2f8c5c385030eee 0x1e1c0e88c0d03be 0x220c5a980250f0a) (w 0x138461a8c2f0486 0x28220e8c025185e 0x1ddc07185210136 0x27043c14c258486)) (q (w 0x3ac04d83a50b9e 0x1e1c07185230522 0x6840a887810272 0x90c4418c0d03a2) (w 0x270444987769383 0x270660681d10486 0x2c34617cbc71229 0x30de01f8534986b))) (q (q (w 0x3ac05d80c50dca 0x67c12189c10eea 0x7440d0814f02a2 0x303455f8883181a) (w 0x270660a820683a3 0x2f7a489c5231225 0x11c448982890522 0x4e40a8803f0f02)) (q (w 0x2d4c37281a1033e 0x30406280bb0eee 0x220c60680e30136 0x9412187850f12) (w 0x30e60758bdf83a2 0x30341038b691095 0x7445ef8c3900ae 0x30144d9484b9106)))) (q (q (q (w 0x1e0461687770522 0x1dd41968c0d01c6 0x3016121888311de 0x19b460281511095) (w 0x30e4028805d00ae 0x90c3c2888317be 0x1242425c025181a 0x1104248c4690c06)) (q (w 0x94103821d17bf 0x3016606884b03a2 0x9c61cc0bb0239 0x6840ce86e9180a) (w 0x1f2a602cc0d1242 0x232419683090522 0x148c07f8b390cf2 0x212c02080e30496))) (q (q (w 0x191c48088ab170e 0x148423884ff0c82 0x212c599820b01c6 0x179c44087f68c8f) (w 0xa44184890101fe 0x204c3ec8687065a 0x38c29186470f8e 0x2e1c020884b03a2)) (q (w 0x3fc48287f28c8f 0x1f0c3ea880f0522 0x18c5c386470d06 0x212c01280e300a2) (w 0x306c0d08041180a 0x1b42323c1a1181a 0x94425890581e2 0x301661180129673))))) (q (q (q (q (w 0x46c60dc0bb11dd 0x2c644df819f007e 0x19e419687b91192 0x3034323814f0496) (w 0xc7c42580fb01fe 0x30ec19d86609877 0x1b4442580fb01e2 0x9642580f1004a)) (q (w 0xc7441788931229 0x30ac08d4c3b807e 0x18c58c819f1876 0x30343238151029e) (w 0x30fe02b8892987b 0x5440a780c5185a 0x20cc49182910d86 0x1b04363842f0bce))) (q (q (w 0x2ce461e86d50d9a 0x148407f80f1004a 0x212c0e880e30a46 0x303432381510272) (w 0x94608884a804b 0x178423d40258496 0x90c609871a83a3 0x2d1c449447b8496)) (q (w 0x53c08d45e1818a 0x3bc35d46479112 0x68a59cc2431097 0xfc4778c1183fe) (w 0x3045be4c13937e 0x30458b4b7d981a 0x2ce43364c3d8176 0x30f44774b398486)))) (q (q (q (w 0x940dd85fa9883 0x17ee19d8b3908f6 0x2ce633c80ff0cd9 0x2c6412b8c050c8d) (w 0x6d407f87ed0f72 0x2c646204c43835e 0x310c3ba8c4180c6 0x30341218b39065a)) (q (w 0x2ce62fd847b004a 0x2ce40dd80fd0ef5 0x17ec23d80250486 0x11c428887889673) (w 0x29dc09c82c51226 0x26c3bb86590f02 0x23bc449891b0346 0x26fc6098289007e))) (q (q (w 0x19b4196877514ce 0x90c071877b01fa 0x142fd831f181a 0x3fc609c47b00ae) (w 0x2f2441c4c439672 0x1fbc09c82c51226 0x26c3e5865914ee 0x23bc449891b0346)) (q (w 0x299c4df8289007e 0x310c33c832d0f72 0x1402b8c130376 0x9460680e31672) (w 0x17ee2fd831f08f6 0x2ce633c832d0f71 0x80a609caf50405 0x79c1024c4383be)))))) (q (q (q (q (q (w 0x29943104c458a16 0x2044238881c8c43 0x311e0098b1694cb 0x6d409b8b3f001e) (w 0x14842b24c49835e 0x17ec01281a501c6 0x148431084c08acb 0x17ec01281a501c6)) (q (w 0x3c00985b08c43 0x312e0da81af167e 0x2112626c0f10da9 0x940d280e30a42) (w 0x85c62548458bf6 0x4a625c7fb0f02 0x4c31b4c4f842e 0x8844058009001e))) (q (q (w 0x31460b381af042e 0x11ec6068c1101d5 0x2d4423d8b5302fa 0x940b38c0d0436) (w 0x18c5af4c118486 0x2d7e121878708f6 0x2d7a5accb5908d9 0x344b58007170e)) (q (w 0x3aa5afc47b1822 0x2ec5af8c538332 0x90c62887891822 0x2d7e23d8025181a) (w 0x1442608c0631125 0x11ec03184b31272 0x1442628c02500de 0x31461868c51086a)))) (q (q (q (w 0x20c453482c50a21 0x14d453b82e118a2 0x31040028c3b1822 0x11ec606877500c6) (w 0xdac3c34c118486 0x90c07182911756 0x224a628c2db0bf6 0x303406282070332)) (q (w 0x1e0a62ac47b004a 0x304462a877718a2 0x3046121877908aa 0x544180844116b1) (w 0x26ca628c47b181a 0x1dd418e8289184a 0x15c48d803f18a2 0x2c5444480c1018a))) (q (q (w 0x30443c081511242 0x17ec23d8c0d0486 0x304651b81d29367 0x2d7c12189b30f11) (w 0x191c00586369367 0x1872612c80b180a 0x3014323800b01e2 0x23ea612cc25126a)) (q (w 0x151600588a50a8a 0x6bc5af8c251819 0x9423d89b3036a 0x1f6c16c87ca984b) (w 0x10bc62ac7f518a3 0x11bc56d4c5781fe 0x10bc2f5893b0982 0x69407185230a42))))) (q (q (q (w 0x24d40078c0d0bf6 0x6bc5af81b5184a 0x1b1c4d9802508f6 0x31344d980f101fe) (w 0x23e423d45eb9366 0x11a422684169367 0x11c462581510412 0x90c105884508de)) (q (w 0x6d40d785eb181a 0x81a5afc02508f6 0x30345af8c2598a6 0x18725afc02508f6) (w 0x308c0788207029e 0x30344d98b5f042e 0x309460649b388f6 0x1e025afc47b004a))) (q (w 0x794238820902a2 0x2da40b38239108a 0x90c4d98b5f0416 0x13bc23d8025181a) (w 0x9b38bd6 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,297269463525507078),(4,1026919682631073927),(7,1026919682631073931),(9,1026919682631073939),(11,657604719695413264),(18,11811676219),(25,95663820357678),(28,118211527385238),(50,7600842267176534622342),(56,13208337187767973437478),(81,1099010815867715793),(91,1121523315976560841),(104,100067437764751),(113,5973205051),(141,873790146729820294),(142,873792345753075846),(143,873796743799586950),(144,124804368777350),(145,26911473698),(146,873791246241448070),(147,873793445264703622),(148,873797843311214726),(155,107214464712872),(161,1324087980348203014),(162,1324114368627269638),(163,1324114369164140550),(171,8523413684433464967302),(172,8486313020257289437351),(173,1035927981128999046),(174,1835103),(184,2435231451799701569542),(185,163834346553387),(187,11678351531),(188,11544125578),(189,11678343306),(231,1080969475564880016),(232,4427691511732970782754),(240,12081062034),(241,12215279762),(288,6711361570),(295,14351855154360691900462),(301,80273610948675),(312,1427404240209083502869363181046295735891935266),(313,14794739153262386675778),(325,8744783628215627874498),(327,2596448044912654372142095438168120),(332,247614002861602096447494873094),(333,6937391252185562137352696987500616),(334,12027736550504451858438),(336,69823878811473872481214658),(337,1085481323139809415),(341,316946806048821131826755403793),(343,963883583378350214),(344,1035941177416278150),(345,69521130771167260737863874),(346,1035945575865442438),(362,2028466290842674116885172300431366),(363,13355929156954645700650),(364,12618090910408166268950),(366,1486237360290627659),(367,13208386729564038815814),(369,13691871370),(371,1630361895557636173),(382,596757225045801650684908077250),(416,8412670175645416308881),(419,27112800290),(424,8412728724089973784721),(427,96768768532615),(428,72846193301957052991029393),(434,247615514129579597174357114886),(438,132502963167313),(439,2332724718724998253256492586385414),(440,74962256293719262833090758),(441,12470404365078758055954),(443,14363033811),(444,117661972979858),(445,14228807826),(446,14363025554),(501,9187505488733100589209),(508,1008927826257715356),(513,30226576990133590396829762),(516,8412728729037172129949),(518,819754099772031030),(523,1026919683100868776),(524,100949106403997718168330257),(526,34760011924705551143452694),(531,299616854830487293131156373538),(540,1630427866859126826),(542,194620672491619),(543,15235342503),(544,227),(562,828762948898046099),(565,1044962121573064870),(570,36573880323514957749043234),(572,12618090910408166268998),(573,11677458491),(574,1621361844068098120),(582,1080992019110232232),(583,1117020816129196200),(584,9150666051479267508390),(585,12618009843415447429145),(594,500915750973232424705161973518060919259202),(595,200118633341004),(600,131957301805228),(604,111225898316026437949849648),(605,4169450606599229603919),(626,526983835276705826),(627,204517216788564),(630,136355885252788),(635,911162559004888571988586995760),(638,316949224343168704206558650393),(647,1121523865061097589),(649,1121528813870399686),(658,233105055793214),(665,1751936541212688390),(666,8486466158039661658246),(667,1769950939722170374),(668,16376365165),(669,91277699689437103546294314),(670,26039058466),(671,1823994135250616326),(672,1842008533760098310),(673,27448344610),(674,878302542450212950),(675,75264635363109006095352008),(676,4722803383716721328190),(677,3547439),(678,963870386017198219),(680,3318031),(681,3350799),(682,3547409),(683,3186967),(685,284758853980834210783664201807),(686,3186971),(687,12886392895),(688,26374602786),(689,14499591248083033849922),(690,4464634545523806167099),(691,237503102304318),(692,34156139369243293977493518),(693,15237433991633413128214),(694,3186983),(696,3350823),(697,477436539975327778),(699,3383599),(700,3039535),(702,166584602312766),(704,13893132383),(705,136904768684245),(707,616566683083154481839636349067),(710,3547447),(711,1116958682111197208),(712,3350841),(713,96718788444595699803684911),(714,3187043),(715,80273610948709),(719,2892097),(720,3547457),(721,3187015),(722,9187564045974690799824),(723,3252597),(724,118207567044679),(725,14942313105852063088706),(726,15906513073),(727,15052993570294320398402),(728,1035908187906162790),(729,34154552728566677006131222),(730,9187564037178396377293),(731,3187019),(732,14564319433),(733,3023183),(736,3481935),(737,3514703),(740,15369633904),(741,75264635367607105815429166),(742,3449175),(744,3514711),(747,511805949951477851509452113648690531991618),(748,3416411),(749,279804675603033005059975168034),(750,2974043),(751,3514715),(752,1035946124077547666),(754,80273610948722),(756,75264044999737504878420162),(757,65978281484347),(758,38689205292379186219532358),(759,911199133549191296853885198444),(761,1080944184179867760),(763,1914089222441615402),(765,62127843303483),(766,284755831186615783449415794710),(767,2170475350252355925755882562535503),(768,100614844530774),(769,127008761258150),(770,136903694680245),(771,29319845722928921511976982),(772,8265064688508808102032),(773,3416427),(775,264948790558054204299589271594),(782,85771705991302),(784,4464634545523873275963),(785,316946806048744554688426737712),(786,571997214079711165617330774162),(789,3383667),(790,3481963),(791,3039595),(795,1116972981198831736),(799,80273610948714),(801,299615645461932319830211756057),(802,3449191),(803,7158165463547801387146),(804,68917073748280761298510018),(805,136355079839911),(806,911181903773496907051444265040),(807,2974007),(808,316947410474810426097557692478),(809,13892763787),(810,228707009282110),(811,230906032537662),(812,64685206127272410331078795),(813,75264192600716640590938286),(814,1679878947174760454),(818,114363102478407),(819,1400676665629884486),(824,100949254004974105169363023),(838,684627416971264024),(839,7933036814229268979851),(857,264950301641537240492568870991),(875,34156139337734042256015377),(876,9187564037178329309393),(878,819735405792378934),(880,80273610948666),(882,864771402066083904),(884,96768768655499),(885,824256598411174023),(887,927821796849270862),(889,963869287847886934),(891,80273610948698),(893,1008886590141939808),(895,136903627759817),(896,64080595611984007657504902),(898,1085489020191482032),(900,1035943925054292115),(902,176480206962750),(904,284758551601751309691831050254),(906,74962293182703809416765640),(915,1544791853705740326),(916,136905037152437),(917,7969961822627082592394),(918,1121526614914212056),(919,14429839495),(920,9150404751430072582169),(921,9150404798711757217846),(975,1040449725382910156),(1039,8264925050529462878257),(1040,200118431989836),(1041,864786795631353905),(1042,12322934001327489499206),(1043,196819561537603),(1044,196819561537571),(1045,1026942225639678146),(1046,15033966688),(1047,113813011112078),(1048,114363102494918),(1049,3383655),(1050,2548015),(1051,2941231),(1052,9150621011627119288416),(1053,9150621011629736509529),(1054,9150666047626010296409),(1055,3449209),(1056,36574175471422335386845231),(1057,316949224343213728106862280752),(1058,4464621029774437343288),(1059,1080949678986108945),(1060,11806425166163170754577),(1061,12886089792),(1062,8412692696941886718105),(1063,105565331505215),(1064,316949224343182218854134317112),(1065,13872496542763753201752),(1066,227057741840446),(1067,2596448042192239092483072089964566),(1068,6715258910908740976686),(1069,38690090862203211029659704),(1070,4722803383716721393726),(1071,4722803383716452892734),(1072,299615645461891774238419107865),(1073,8855473062466563088465),(1074,3689727158896883679266),(1075,3481959),(1076,316947410622438425180156444710),(1077,36574286196931022201487422),(1078,1026942225639629000),(1079,74962256293719262832951494),(1080,972895730972352647),(1081,1026940026280878283),(1082,68916778559838786648817806),(1083,13651108582383788974135),(1084,202868486029374),(1085,490950640211165218),(1086,235304079048766),(1087,114363101986887),(1088,12987016787982040104977),(1089,12886327359),(1090,113811266068646),(1091,12214345791),(1092,873799495061913738),(1093,91277847263391892245962766),(1094,11677474879),(1095,8356652372349728772538716756885552),(1096,932354531118497878),(1097,14429905038),(1098,11437526296992653131814),(1099,199569951146046),(1100,8892393611251523592342),(1101,132506722082992),(1102,72846267160992591470190726),(1103,1044962122311065775),(1104,559606930624056423382736355374),(1105,1121523864993988761),(1106,963850593868234838),(1107,819733752497750062),(1108,6715272446999947296814),(1109,3514721),(1110,9187577554574884929689),(1111,2744623),(1112,123155772350529),(1113,123158188490881),(1114,3449143),(1115,123158188269626),(1116,123158188269658),(1117,1040449725382910154),(1118,1026944424931295426),(1119,14362984543),(1120,69521204589668203077222534),(1121,3481903),(1122,8117522254519789093010),(1123,8264798949191549976654),(1124,1008884938055467054),(1125,8412728724089973891266),(1126,8301989711202151415872),(1127,1878064273109434418),(1128,3383607),(1129,1121528813870399654),(1130,38688024552122086167093270),(1131,2810167),(1132,3383639),(1133,4722789856972907151408),(1134,9187577559523492823249),(1135,38689094494803559316766734),(1136,2810191),(1137,792729753295634571),(1138,1040432131183337622),(1139,9150593984536427307062),(1140,2892119),(1141,1121530462063755417),(1142,9150593972441799458873),(1143,13892968598),(1144,113811266068650),(1145,14315123807345938333762),(1146,864771402401169472),(1147,7158160941804285935750),(1148,11745280139),(1149,14430003350),(1150,767575416430541658444316205106),(1151,132504104665263),(1152,3383631),(1153,13023824698389683585038),(1154,16107708528),(1155,9187564039927108223160),(1156,1085491220087185486),(1157,136352327802993),(1158,136354475802753),(1159,1117015865105063990),(1160,2332742054721546724482533413928982),(1161,257522661258232982507863982102),(1162,1035945575462789254),(1163,127006881923177),(1164,1044962120432017583),(1165,1040432130981970062),(1166,596758433233301074223645048888),(1167,126450683011155),(1168,15503745190),(1169,13208413754460270542886),(1170,7932924192900087103622),(1171,1008869545362612320),(1172,596757225119620152176533700742),(1173,13758603412),(1174,972895731307430035),(1175,118211795427475),(1176,74962293209726508034556072),(1177,869295345141883022),(1178,16711983288),(1179,132505715417264),(1180,72543814295617704243101838),(1181,3481969),(1182,9187564043773855277102),(1183,1080987070167130256),(1184,1843264),(1185,127007553347719),(1186,96718788228421268019732497),(1187,3449203),(1188,7084382987553988771984),(1189,1035927975893524519),(1190,15975159617400802197542),(1191,15200693644016407478328),(1192,113812742193233),(1193,11142585555746422120490),(1194,67707852753721205614714937),(1195,450396248902615046),(1196,113643749955256794804297784),(1197,78620316352528),(1198,3416435),(1199,128107534688406),(1200,91277847263391892178780174),(1201,2974055),(1202,35063091988392191936053318),(1203,1116998267818156087),(1204,936862532081139847),(1205,96218408665226),(1206,1116976274834137143),(1207,132504104665257),(1208,1116988373153439787),(1209,132504104665261),(1210,72846267097939447437975686),(1211,1163287),(1212,1085463729074946190),(1213,96718788480624496822640688),(1214,113643491664804369251631160),(1215,136355885293748),(1216,96218677321870),(1217,13355929156954310008879),(1218,11208343687),(1219,72846045714492564115259544),(1220,106115154444457),(1221,1843290),(1222,810743601982406702),(1223,14362878038),(1224,35063092006408789468790858),(1225,1670894292203814954),(1226,13577312604388730871887),(1227,15101304922),(1228,132505110683753),(1229,132506722107441),(1230,100615380688935),(1231,14832722058),(1232,1085491220020134095),(1233,972895731106373779),(1234,1080959577744744497),(1235,1080943079768596527),(1236,11437733460926311882774),(1237,9150449786876590481433),(1238,12885680192),(1239,1013428127551529110),(1240,15101067328),(1241,82470955900987),(1242,778327),(1243,1040449725315760270),(1244,9187564043225576104141),(1245,8412710711340798976150),(1246,299615645461932319828600889361),(1247,114363102478511),(1248,75264635363083714307678358),(1249,1049465171377447046),(1250,118211594494102),(1251,8486326530506415587462),(1252,74962293209726508034818248),(1253,8412728726839155589314),(1254,74961665925838660739186834),(1255,1026938926433427591),(1256,9187505493132019597506),(1257,100616455241779),(1258,9150449853405299318936),(1259,864749956622573611),(1260,68917073721253115616313494),(1261,8412710709141372993730),(1262,1035933475129811008),(1263,7084382990303170535576),(1264,257522660594037598166517596182),(1265,136903694032953),(1266,113813011087535),(1267,1085491219147604166),(1268,15369617503),(1269,13825704031),(1270,136353267253343),(1271,8892357587952331268290),(1272,113259898986520),(1273,1035947225669755014),(1274,977398780709625990),(1275,810742502202163314),(1276,136905573990569),(1277,38689574245281106435366974),(1278,1121520016703504534),(1279,916185041101089603360561643579),(1280,73752592532275843088703636),(1281,13873054995715153789016),(1282,8265132242503218659472),(1283,1121528813870252208),(1284,38689205292383034577305622),(1285,7626978365443625745080110658600985),(1286,72846340898429289400500397),(1287,1040449725517127830),(1288,287236849347507371761057022026),(1289,1085494518957400233),(1290,106390194929471083827028041),(1291,1035925232752582790),(1292,38689094494807957900247062),(1293,103367400792108542938767439),(1294,118761685926023),(1295,75264192600716640590872729),(1296,69521204589670402503540930),(1297,1121520017039089872),(1298,8486322025257252274310),(1299,792729753228722314),(1300,8486331036855090659496),(1301,616567892931473457232020570306),(1302,13208413754460270772294),(1303,128457260727661745998151750),(1304,950360688727310483),(1305,1121523315976634537),(1306,1044962122311065769),(1307,1121523315976364201),(1308,70126220951341723301773506),(1309,1121530463808970968),(1310,1085463728604979342),(1311,9187577558973266985127),(1312,614085967264501865862003212471),(1313,15839494261),(1314,616563661100750440629039333570),(1315,100949475365906288218857546),(1316,1040450275608510671),(1317,1121528814205984976),(1318,1044962122311000233),(1319,100953275899617768179892303),(1320,11806425149669825175577),(1321,1121530462130938039),(1322,450396249506594822),(1323,118761685827767),(1324,1228815),(1325,1878060425422848074),(1326,8892357580805304344770),(1327,828762948696940713),(1328,1508769654561849426),(1329,100949106390483070995275783),(1330,1117019159076413545),(1331,114363102445743),(1332,69521130771167260804972683),(1333,69521130771167260872106184),(1334,69521130771167260872081602),(1335,1121523315976626377),(1336,932356736584630410),(1337,1666466560019808338),(1338,13318999627365622546498),(1339,576949579437753854169768378502),(1340,118761685901513),(1341,113813011087375),(1342,4381495706021261461097490666356870),(1343,9187577559522351972561),(1344,1035944476689227950),(1345,118211594018951),(1346,132506990739537),(1347,1049465169229701254),(1348,6775131975356348764950071230414920),(1349,118761685926041),(1350,132506990485703),(1351,1026942224498704541),(1352,1121528812326559913),(1353,118211393167510),(1354,24495554594),(1355,1026942225236975816),(1356,132506990485680),(1357,1040428282691272873),(1358,67707557569739948162424879),(1359,118761685942470),(1360,1085494518957547718),(1361,1085494518957662409),(1362,13651113095330338922551),(1363,614091105974070521880817033383),(1364,972895730301067417),(1365,12322848430735546228806),(1366,67963555842068352477073370509482319890),(1367,15200693613227263066160),(1368,1914087023150121030),(1369,14430118089),(1370,127008090284233),(1371,8486470663288824971398),(1372,25032425506),(1373,118761685827719),(1374,132506721845329),(1375,136902151168176),(1376,8560329705972183711912),(1377,100616455241874),(1378,15503646855),(1379,1121523315238314134),(1380,136905572950073),(1381,11806749443478283337776),(1382,8523422700980246069390),(1383,75264524651118265860980930),(1384,9187505488733838868674),(1385,968389931650171026),(1386,70126220951343373106135234),(1387,15975713604136642002992),(1388,936862535503929483),(1389,136904768413877),(1390,123314123368387317909225538),(1391,450391851661615138),(1392,38689906390261073732845630),(1393,127008761233513),(1394,114363101438023),(1395,8265109701964690702432),(1396,1121523865061089449),(1397,1121520016703463627),(1398,2028466290842563422906634303979526),(1399,136904768422005),(1400,1044962122311327951),(1401,69521241478653850850771138),(1402,873796744135131270),(1403,279806186981740511474531975202),(1404,1121528264047395029),(1405,114363102445713),(1406,9039931532844889342146),(1407,9187564044322335940742),(1408,1040450275608486035),(1409,112443752355270242096283730),(1410,9187582055974079889602),(1411,14564352146),(1412,8523373161384344993938),(1413,13826007118),(1414,113812742463626),(1415,13651113095330943262770),(1416,1121528814205796553),(1417,5608490317826732245016),(1418,1040432681274695830),(1419,7158124910807975280774),(1420,13893132463),(1421,72846045570359781437407376),(1422,64987400589598832329089163),(1423,128104850071694),(1424,1040455773166624934),(1425,75264635363109004216041640),(1426,69823804979453883109982342),(1427,8486326528305781686406),(1428,93695994050526330485137446),(1429,125908511481958),(1430,3800479675433942835218),(1431,648580472641036335),(1432,13651113095329265180727),(1433,15436619878),(1434,15369437304),(1435,8855446083207178027152),(1436,8265069165717538734161),(1437,111225898279992691517685777),(1438,1878064824006098994),(1439,8412584591307564245127),(1440,564559297937638673671957897362),(1441,819754099772031039),(1442,91276814245717717129936913),(1443,8486326528305781686415),(1444,127008760782983),(1445,131957301805227),(1446,8412526042313250930856),(1447,98967590600762),(1448,864790096045736000),(1449,864787345521631296),(1450,864749957629435968),(1451,12886155328),(1452,8523413693231168536710),(1453,8486466149785069477952),(1454,12416573609),(1456,1253440),(1457,121510397894802),(1458,1117025214175502509),(1459,1253434),(1460,1253439),(1461,1491007),(1462,1080977166776803345),(1463,34156139337730742043402257),(1464,4361238061868040971532107659731082),(1465,9150593986187641815192),(1466,1425471),(1467,1116978479696191577),(1468,1116976276981891161),(1469,569517405582648583514662027398),(1470,74960485199089612400091195),(1471,9150634525731381903510),(1472,1581114),(1473,7084360466806669983807),(1474,1585329197751697487),(1475,14429921343),(1476,12953501750),(1477,12214329402),(1478,100949253964441708053258310),(1479,100949253964441708053258254),(1480,968374534997622918),(1481,1121502422503882858),(1482,7084360467906450227263),(1483,13355892871),(1484,62266837853094002279137414),(1485,14430036103),(1486,1008927827130155164),(1487,8486321992267675230262),(1488,7084369478404239851583),(1489,8265100726655300206736),(1490,111225640025577860217970735),(1491,111225898316026438285582384),(1492,9003074067446503940253),(1493,26599578134329822517215302),(1494,1121528814205984944),(1495,72846193360509896266252482),(1496,134156593627341),(1497,2810159),(1498,69521204589671502350762184),(1499,131957033476281),(1500,13355929156955920621615),(1501,1121523315976249510),(1502,1013423729169260689),(1503,569519219118951960798557651078),(1504,3579091724402445123609),(1505,1121502422369714342),(1506,3579091739248066830398),(1507,113812943519882),(1508,1121523865061171383),(1509,7969961820426247159943),(1510,1117024664621293736),(1511,1008923974476701785),(1512,1117015863091470423),(1513,1121528814205788361),(1514,14161445043),(1515,16443400371),(1516,70428415436174596618125454),(1517,1080981022584717456),(1518,2353044272575195520487022754652223),(1519,1117024664486740134),(1520,1117015867252736089),(1521,101167352152230),(1522,7896134288640320413774),(1523,1103483076057931942),(1524,8560298174177856389209),(1525,6752183951195412414550),(1526,70428415467721786926940354),(1527,1670892643272114214),(1528,1008889886528970839),(1529,1099010265574973612),(1530,6457112607209724887118),(1531,8892199938323725557814),(1532,106115221545133),(1533,8855364996965891448886),(1534,1008925627905581208),(1535,824254949143756935),(1536,100948516031621766676881415),(1537,188431),(1538,8412544060559849750675),(1539,13208386729564038815782),(1540,279807396055134078693114658850),(1541,12214329398),(1542,12214329403),(1543,128106460790951),(1544,5050914272351927793952714355212432),(1545,58639691477378641496719494),(1546,75264635363083714307678375),(1547,106115154485424),(1548,68915892985501815422681256),(1549,113811735830675),(1550,927827294809759825),(1551,130303940485286),(1552,15906463915),(1555,68915892994512863035252908),(1556,107215269707840),(1557,12282126478),(1558,569517405434962012344515870783),(1559,69521130766659259036942470),(1560,15503769766),(1561,16175112368),(1562,69521130766646064897409158),(1563,69521130766643865874161798),(1564,7158160953349493571718),(1565,69520872404140442883547270),(1566,7158160955548516860042),(1567,118209782341771),(1568,113811735830666),(1569,828762948898177171),(1570,9187523484988258820246),(1571,4624869764775942602002249773301894),(1572,8412584591307564245134),(1574,16644579448),(1575,68915892994512862766760083),(1576,103371422682229364935557142),(1578,12618581870388051640342),(1579,7140254996156911558445011443515414)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2400952,get4 s2400952 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2400952 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1dec5afc2891411 0x74c3c080fd1232 0x2114098846f08e2 0x148410581670472) (w 0x17ec259802501c6 0x2cc2f584ef0136 0x26cc062877708f6 0x782422c243181a)) (q (w 0x80c2598bdf025a 0x2ec2f584ef108a 0x187a422cc0d1366 0x1dd426082910ad6) (w 0x21143c08c3b08e2 0x38c29185210346 0x26c2fd8025034a 0x1b9423d8b530bd6))) (q (q (w 0x3143bb80bb0182 0x15ae1218c0d1366 0xe8c22e84d50f0d 0x130430f88d91066) (w 0x5443c0856508e2 0x14843bb856b0272 0x69412180e30a46 0x17ac2fd847b004a)) (q (w 0x30344d980c50136 0x220407f87f48acb 0x6ec22e84d50d0a 0x11ec01281390aca) (w 0xe8c31388ab1066 0x26cc04d861f11b2 0x17ac31080e30a46 0x220407f87ee89ab)))) (q (q (q (w 0x15940dd84d50cfe 0x303423d802502a2 0x38c29186271156 0x220407f883889ab) (w 0x1354238867f0ad7 0x38c29186271156 0x15940dd85eb09de 0x303423d802502a2)) (q (w 0x1886238891e89ab 0xe8c46c85e70ad5 0x1304238867f0c42 0x38c291852109aa) (w 0x17ac27785fb034a 0x5442b281bb0136 0x26cc606847b004a 0x220407f87ca89ab))) (q (q (w 0x11c426086271156 0x54426a86750fa2 0x69407185230a42 0x26cc06285eb0bf6) (w 0x11ec2b281bb181a 0x148c62b44d5804a 0x26cc062809b01c6 0x22ac30f88d90aca)) (q (w 0x940d284c10c4e 0x15ae60685210bf6 0x15ac2388b330ac9 0x6d426a8bdf0bd6) (w 0x12cc2f584ef0aca 0xfb226ac47b004a 0x26fc2f48565927e 0x180c2488b5914a6))))) (q (q (q (q (w 0x224c05981e70882 0x85c01f8b150406 0x1402b800f0346 0x2cfa2b5c1511242) (w 0x200c2f98647042e 0x313c44445eb837a 0x6d4401856b0bd6 0x24840dd81bd035e)) (q (w 0x2ec094456b82a2 0x86c1048b7d0bd7 0x2d44606888903ca 0x13543c281b90366) (w 0x17ee121802508f6 0x11a45ac84c9137d 0x189e16d849e8c43 0xfc44984410c41))) (q (q (w 0x17ec00280570346 0x544490856b0f0a 0x11ec0128c0d0486 0x15842b7456b89aa) (w 0x30042b7c1430ac3 0x126c25084cb063e 0x4e423781a302da 0x219c316846108b6)) (q (w 0x148c1d285cf0b82 0x1b8c12480e30496 0x1e140df866d0efa 0xa44012847b09aa) (w 0x10ec60688930eee 0x25dc121856b0f02 0x1dd4124c7870f06 0x13543c2847b12ea)))) (q (q (q (w 0x90c60688930ad6 0x92612182488497 0x1de43bb89110f0d 0xb643c346478486) (w 0x1dec21785e711b2 0xa24533831f0692 0x9243ba87790c8e 0xfc3c181a30272)) (q (w 0x92c075809b187a 0x148c29088930eee 0x15ac3c08c0d01c6 0x30a423d84d50f0a) (w 0x2e1c10240e38486 0x2ec0ef82088493 0x30340718b530332 0x1e140dc81b316a2))) (q (q (w 0x90c012847b09aa 0x2c0a785fa81c7 0x11ec60680e3000a 0x6f426a890481c7) (w 0x96012847b01c6 0x2622071c38d0761 0x2e41024243838a 0x11ee1b584d68497)) (q (w 0x4821e3c3c70531 0x1134004800f0026 0x15ae0a8849089ab 0x9622fdc0130235) (w 0xc52323c22f036a 0x13ea422caf304ca 0x6fc0cf491188e2 0x25d601782069233)))))) (q (q (q (q (q (w 0x21424c4c3c105b1 0x148c29083cd0676 0x13a41c8850c9367 0xa4013820694a7) (w 0x28b4011856e95e7 0x5a42484b3388ba 0x2d4e1b585fe967f 0x215a5bec0bf0409)) (q (w 0x215e10883c1014a 0x1882600c0c51629 0x246c0d0896b007e 0x2b140a88b5900c6) (w 0x7640fb46218882 0xc6c07483b2981b 0x22f414fc29f07ae 0xe640618b129847))) (q (q (w 0x3c004863e9627 0x472612c7ff0026 0x1bba614c0130012 0x1ef4009800f0012) (w 0x1efc09e873e9877 0x313e0bd81829897 0x4f422e89631771 0x314e262850a92c7)) (q (w 0x11c16d89030851 0x57437d86ef0656 0x13241db8431062a 0x142c28687a70dee) (w 0x5c629851d07fa 0x4400a82670e3e 0x1d6a481c00b04ca 0x1043358319008e)))) (q (q (q (w 0x315e0c6819302de 0xc54214832b0f89 0x10ec14486850fea 0x1b340ae845d08be) (w 0x15ec2bf86451156 0x11722bdc24d18ae 0x9421d8c57106e 0x15ec39b87510e96)) (q (w 0x1adc09e86cc8af7 0x1c622bdc6cf0af6 0x25238cc033004a 0x15ea06dc1ef01b6) (w 0x15ee0ae8719076e 0x1c0098aff1885 0x310e21d8b52906f 0x187457989851111))) (q (q (w 0xff40d2857b106e 0x21b423f84c908de 0x2cd42858489151e 0x7240e0890309de) (w 0x1474286843112de 0xfb22bdc8ff04b2 0x20de59380d9018a 0x3c41b81e301b5)) (q (w 0x2a3c2bd8005001a 0x1434244847f0862 0x14745298b350a16 0x7240e0890309de) (w 0x314c47f896f04b2 0x18bc26c40db84b2 0x2fda0e4c43b1772 0x7640e4457b8406))))) (q (q (q (q (w 0x18be23f8ac08393 0x4f426c85790319 0x76431785b10876 0x13540d2857b03e2) (w 0x26340b781370236 0x309437080250382 0x4c007800913ee 0x138422984eb082e)) (q (w 0x7044b788ff01b6 0x1c443ae40db84b2 0x1da43b687670ebe 0x15ee21d87e08af3) (w 0x1c463dc82db0fb5 0x20de012824d0e6d 0x10ec4528b530ddd 0xebc4f385b10dee))) (q (q (w 0x5413387a70bca 0x2c13482650022 0x141c28e8a2b07fa 0x113c281848908fe) (w 0x95c266490388de 0x240e06d890312df 0x1424274851b175d 0x114425489d1130b)) (q (w 0x8bc48184ab026e 0x28aa529c0db0452 0x274452985030912 0x114425584a9026e) (w 0x36c11782291206 0x172c4b18b4e9207 0x88420684a1169a 0x10ec28184c508de)))) (q (q (q (w 0x242f2847f0b62 0x3094228800f0026 0x36c11782290956 0x2ee432781f48b97) (w 0x2a3c30e464f827a 0x2409b84890b96 0x12ac228800f0026 0x172e06d8229045e)) (q (w 0x46c4c6893d0339 0x4dc0078009023a 0x8a422884ab0026 0x24f62e580db045e) (w 0x764126843b0c9d 0x2b042d88b4f0c9f 0x17942e5893d030a 0x3c0098009184a))) (q (q (w 0x1284255840d09aa 0x884114820b08a2 0x29d22e5c0db045e 0xaf423e82e90706) (w 0x118424f84df09b2 0x10ec0b7864f08ba 0x25742c4862d10ce 0x4f40ec81f50b0a)) (q (w 0x11f65c982bd849a 0x16c42c2c9f7169e 0x13bc259859704b6 0x8bc110840d0416) (w 0x27da12dc0db0452 0x82c27784b308fa 0x8a41178221081a 0x1e6c3fd876501b6))))))) (q (q (q (q (q (q (w 0x8a412d80090886 0x1fea12dc0db045e 0x3c221879b0b0a 0x82c27784b304b6) (w 0x8a41178221081a 0xaf4612425b81b6 0x1e6c3fd8b4f100e 0x12cc12d80130886)) (q (w 0x8a4206820b09de 0x18bc06d8221045e 0x8bc26a8221030a 0x2d3212dc0db0452) (w 0x96c4c681bd1866 0x96e06d822f0452 0x684036806306b9 0x1ba223ec00702b6))) (q (q (w 0x16c22c2c12702b6 0x1b345d4800b0022 0xefc05285fc8b2f 0xebc0ec843b114a) (w 0x1bdc2f286fb0dba 0x9a413287a70d32 0x5740ad85850dd2 0x174424986c68b0b)) (q (w 0x2941b58c0d0b16 0x22ac21445fd804a 0x30343ed858b077e 0x57436180a50bfa) (w 0x1b4c34486b7004a 0x2ea4143838b143a 0x4cc2cb85850016 0xbe41fe831f1532)))) (q (q (q (w 0x23a42144585899e 0x10a605283bf05b2 0x165e00589db1439 0x165c0ad86e90dc1) (w 0x1cdc3af84290eba 0x16143b687610d26 0x1c641fe82f908fa 0x11fc283831f0a3a)) (q (w 0x133454c84cf0a06 0x8bc11882210416 0x4cc481815d01b6 0x11f62e5825b0382) (w 0x5ea2c2c0470f89 0x10a43b045978022 0xaf2214c15d0bfa 0x1d743e8878f0f9a))) (q (q (w 0x1a8c15e45fd8fa6 0x1a5c35486a70d26 0x1f7415e87e0914b 0x10a43f1875f0f26) (w 0x1aca214c5fd114a 0x1d2c3a0873f06d6 0x1b4c214874d0e86 0x105413c838b1442)) (q (w 0xff42598107069a 0x60a214c2f9063e 0x27822cbcba90b2e 0x1b3441b86b7027a) (w 0x1cdc0b7874c8bfb 0xebc06480ea8d67 0x17f404d83b0914b 0x1644528289122a))))) (q (q (q (q (w 0xd746278005001a 0xbe420a838b030a 0x11fc28385970852 0x133454c84cf08de) (w 0x88410584ef0a2e 0x70448180db0462 0x11f40c285cb04b6 0x147428184cc8463)) (q (w 0x172c12d81c10462 0x14a42a440db81b6 0x1d4c15e88128463 0x2ee4487889684b7) (w 0x105621d815d0c9e 0x3c00980090c39 0x1b3c20a86cc8853 0x2b0441b86b90da6))) (q (q (w 0x82c2208429042e 0x1bea23ec15d0e32 0x165e00780130012 0x1fba2e5c52910bd) (w 0x1d843f887f5082a 0x1ab43278690882b 0x11f22fec6a90d26 0xaf43a9447d81e2)) (q (w 0x1dbc3d888171012 0x20ec2fe83cd103a 0x205c404825a8bfb 0x172c40e876f0f62) (w 0x20dc23484150bfa 0x11f4116821d02c2 0x82c22084b30e32 0x94594422d82ba)))) (q (q (q (w 0x2e04012885e84b7 0x1056626852902ba 0x9412d858d0acd 0xf3434986ad0d22) (w 0x2e343e3447d8a52 0x17f62338af10512 0x193e002800b1795 0x16242e085fd02b6)) (q (w 0x1dbc40b875304b6 0x2f8423e881d0fd2 0x82c2208415076e 0xc1220ac13902ba) (w 0x2bc414487b90e22 0x193c0ad847d88ce 0x17f60ae83b717c2 0x67a23ec15d08f9))) (q (q (w 0x193e002802902f2 0x11f414484790f95 0x17f4327815b08ce 0x16242c585c10ba2) (w 0x1fd43ed874504b6 0x89c20a87610fe2 0x2d7460f8b4d0272 0x82c220822d184e)) (q (w 0x1cfa116c4a108a2 0x8b220ac74d171e 0x95c268831f01fe 0x8b606d896f0956) (w 0x11f620786cb1179 0x16c22c4c7ed0b2d 0x1fec00780130012 0x63441a825a8b17)))))) (q (q (q (q (q (w 0x1fc43f7816f027a 0x20dc3fa87450ec2 0x4400a861c8b2f 0x193e45e85fd8016) (w 0x8b412c4711881e 0x20d600989f6845b 0x225e0c888af060d 0x1a22452c0ff1059)) (q (w 0x3dc361809b1312 0x222c020889301d6 0x195c2b385cd0a96 0x57436a86d30a52) (w 0x159a457c0250846 0x14a409e8903929a 0x57436a86b70d9a 0x5bc4578ac10846))) (q (q (w 0x110406d86cf004a 0x57438c81c5034a 0x8b40de88a50846 0x1b1407886b901e2) (w 0x1f426f422d81e2 0xd3426848af965a 0x75e0eb81fa921f 0x243249ec44b068d)) (q (w 0xdac598494d89d6 0x114c227850892c7 0x269c411878492df 0x1d3409e880c93b7) (w 0x206a4f0c1931116 0x236a4fbc52f0a56 0x1ba444448db841e 0x28ae0288918943b)))) (q (q (q (w 0x2752529c2910611 0x2a3c36149d58262 0x130253ac7910f9e 0xf0c27245db8bb6) (w 0x1bca272c4ff09f6 0x285227dc1b1036e 0x11dc2d74a158792 0x227c0a88b3e95e7)) (q (w 0x64400d81469653 0x7c0a24147831a 0xf0c27184f89663 0x2c7c24845db8bb6) (w 0x15b40a34b1f88d2 0xe1c4294b3f8a7a 0xf0c2b6885d028e 0x159c2d7853d0a96))) (q (q (w 0x2cca5a9c16f0a86 0x15b40a24b3388e2 0x12dc24d4b8f8a7a 0x19042724b938476) (w 0x2f2e316849a89cb 0x2d625fbc05b033d 0x1844b54c279692 0x313e2c681f480c3)) (q (w 0x2eea629c47f0a15 0x11bc234414b8296 0xd6e1ad84ce9777 0x315e0dc81b30de5) (w 0x268262cc58d04b5 0x3cc3614c5b87fa 0x317e0d68b3a98bb 0x67a630c38309cd))))) (q (q (q (q (w 0x12ac3794c638082 0x14c407987ca98cb 0x274050895698cf 0x1e3c079815d1432) (w 0x83401286f10f9a 0x3b434e87d703b2 0x1d743bb8c670e82 0x2cdc18c409d8d86)) (q (w 0x263c04e4741905e 0x2cde5ae8c64813b 0x2832632c5271221 0x12a41434c678726) (w 0x31ae2748a5c98d3 0x318626c8c6109bd 0x150c2ca863d087a 0x88c37945958a7a))) (q (q (w 0x17541e74c6d8436 0x12b456743cf8ac6 0xd62256c4cf09a2 0xd66256835386a6) (w 0x2bd22b1c46f113d 0x2c5410186e906ae 0xc7c42f45d582a2 0x1a745f08acf9416)) (q (w 0x215432085990fb2 0x1a760ae87cb0a62 0x289a637c43b09bd 0x2d943794a278dd2) (w 0x9434e82190c42 0x31c63ae809d16ba 0x95442f81a51579 0x136423784f309e2)))) (q (q (q (w 0x4e43e8843b08ba 0x8141038b1503aa 0x16644ae86450166 0x215432a86570d3a) (w 0x1d7401287d30fae 0x2743e5853102ba 0x1f543bb8c710fb2 0x140c5d486c289e3)) (q (w 0x315c59b84cd1532 0x2743c8821b18da 0x21741fe851c957b 0x13ac262850d076e) (w 0x14c40128c5715b6 0x2cde3ae809d0faa 0x14442858c670de5 0x191422e846f15b6))) (q (q (w 0x5243eb843b0cae 0x175450e87d10272 0x13c455e87d3166e 0x1d7401287910faa) (w 0x1f2c298815d013a 0x14c427244f18eee 0x2d740a88bde89cb 0x10ec5994a1d813a)) (q (w 0x215432b84e50c8a 0x1bc43e687d108e2 0x14c404e81f1004a 0x2874272c75d0fb2) (w 0x5743bb820b0fa6 0x1c8c27884b30f96 0xcd42ed87d6943b 0x187c3208253111e)))))))) (q (q (q (q (q (q (q (w 0x1f44272847110aa 0x9437887cd0f1e 0x1f643e5853102ba 0x110459444e58eba) (w 0x27425987910baa 0x1ddc50e87d309ca 0x14fa272c72309e2 0x12dc22e845b0046)) (q (w 0x31840ee823b0936 0x9542a183470c7a 0x1664305895d0c8a 0x10ec42a86550cae) (w 0x1f343c787d10fae 0x13bc29880250de2 0x176e10587d30eba 0x110449d85630981))) (q (q (w 0x95433a859d0676 0x1d7401281a509f6 0x147227dc09d0a62 0x227c301850314ea) (w 0x54427d8c1f0882 0x274105821b0bb6 0x1234166850c89f7 0x2b722b1cadb09d6)) (q (w 0x150c42f885d065e 0x11cc5708511076e 0x28fc22e84e108de 0x1f343c78be30272) (w 0x1f5c04e84b30de2 0x943e886570c8a 0x4b42b1459d8eba 0x1f443eb843b0b3a)))) (q (q (q (w 0x12cc3e5815d013a 0x2bd403786588b3b 0x4c401782af03a6 0x2f8c51b860308da) (w 0x2c542ea82030882 0x1f4c27d859d02a2 0x1c8c27884b309ca 0x14c40ae809d0f22)) (q (w 0x28d2272c7770f96 0x2a5425344f182d6 0x2ee424f82e909f7 0x12cc3eb843b0b3b) (w 0x1f440b786f10f9a 0x940ae86550c16 0x176e3e585310eba 0x223c197833516a5))) (q (q (w 0x176c3ea81a90e47 0x1f343c788550c82 0x2740f880250de2 0x1f643e5853102ba) (w 0x129a2edc7d30eba 0x152c59f4a1d85d2 0x9437887cd0ace 0x14c40ae809d03e2)) (q (w 0x11543ae816f0f96 0x1a7408086c2946b 0x9451a81a70cea 0x176e2ed875d0fa6) (w 0x9442a86410e45 0xc5a34ec1a90a62 0x1a743ea472385a6 0x1e3c3ec87d30bb6))))) (q (q (q (q (w 0x7c43ae86f10f9a 0x1f2c0ae8777013a 0x182c2ce45db89ca 0x1f343eb843b0caa) (w 0x5bc25980250de2 0x14c43e887d30eba 0x28e46358ba88b3b 0x1bcc2558a4b151a)) (q (w 0x1b0c2208a3708ce 0x1f3c2ce847f15b6 0x2743e5815d0f22 0x77431e8c608b3b) (w 0x230c0c68b2d0a86 0x10ec32a852512ba 0x1bc43e6878f0fae 0x13bc3e8816f004a))) (q (q (w 0x1a763e987d50352 0xbdc02083190f69 0x12c42b484bb05f6 0x2a3c1db851d0942) (w 0x13ac23784850a1a 0x110451b86f315b6 0x1e443e78c6d0d86 0x1f5434e87d302de)) (q (w 0x1f2c298809d0b3a 0x19d225dc75d02ba 0xb141f688810202 0x142c28884e9076e) (w 0x22ac2cc82550416 0x4e40c6857f0aee 0x1d74012846908ce 0x6a43e5853102ba)))) (q (q (q (w 0x19d22b4c59d0faa 0xca419d87b515f6 0x15dc30f84c1063e 0x2f8c09c8463031a) (w 0x11bc2428ba90a06 0x14c401287910ad2 0x1f540d4809d0f96 0x15a63ae81310b3a)) (q (w 0x2f8a2bfc5310af9 0x11bc25e862915ae 0x15fc0c6813908d2 0x1b0c22085690942) (w 0x5bc34e84bb0262 0x16743ea81a90fa6 0x1d7401284e50bb6 0x1f2c298815d013a))) (q (q (w 0x21e426044bb8eee 0x182c24f44e588e2 0x14722b4c43b0caa 0x9442a457f83ce) (w 0x12ee62e84ba8b3b 0x2f8a2edc2db1305 0x254c23446298292 0x83c35b469d82de)) (q (w 0x179616c85e48de3 0x1f3e206848b0e9d 0x1f5e12e8261074d 0x4e40c581a10065) (w 0x1d3a0c5c1a50082 0x1a0a4a9c74b08fe 0x260e5b686730652 0x134251ac32b0cfd)))))) (q (q (q (q (q (w 0x29d61a6848b038e 0x1cc64b687310d21 0x26ae4b689ab0d29 0x68254ac32b0ced) (w 0x30a20dbc1b70292 0x143255ec137001e 0x100a56bc4eb0456 0x14c435d43818702)) (q (w 0x237e09e88de95bb 0x219257ac15f1581 0xa2423c4b29866e 0x19a419d874e9667) (w 0x245e1448916966f 0x19a241ac8071069 0x80a5a9c687041e 0x11c3364b6d8236))) (q (q (w 0x19c43c04bdf8eea 0x30a63ba87790f06 0x185262bc2f906b9 0x27ec3d246158a66) (w 0x1dda633c2610f26 0x902636c7cb0a62 0x2f8a638c7630dbe 0x111c27c4c73829a)) (q (w 0x82c1034c758896 0x31de0c982550272 0x119a63cc47f0a21 0x11a263dc26b04ca) (w 0x13a42864c7d8882 0x32060b28be298ff 0x314a08fc11f16d9 0x10044324b6d89d6)))) (q (q (q (w 0x25c64b888169907 0x902542c46f1509 0x6a446d4241900a 0x10644094c858a56) (w 0x1c609e80708833 0x16c2643c29108c1 0x1b52644c011002a 0x83c3e346f18de2)) (q (w 0xc9442f4c8b8e7e 0x4c2f94c8d8776 0x137a647c00f0012 0x2192648c1d906d6) (w 0x324e3ee86f50f26 0x1c2c40087a910c9 0x325e070853e992b 0x2b8e1448ae31329))) (q (q (w 0x292a64cc2b910c9 0x5f455e4c9b8952 0x327e09e8c06993b 0x205a650c13904b5) (w 0x1b52651c76f02de 0x5bc40a4ca58a52 0x4c40e64ca78ed6 0x2cbc3b541cd825a)) (q (w 0x32a61de86d4965f 0x962655c43b1771 0x2437b4cad82d2 0x323a657c013001e) (w 0xa444074c8f9006 0x1a6c1e687c69963 0x32be3ef8cae9967 0x181265ac3cd0edd))))) (q (q (q (q (w 0x9435c4cb78436 0x32d665a86929973 0x10b465983291079 0x1a9a65dc4230856) (w 0x11c33b4cbd877e 0x6ac0c94cbf8f6e 0x33063f28677197e 0x1f62214c6cb0851)) (q (w 0x105a20cc6870832 0xe1c2eb4cc3966a 0x21ac19a82eb107e 0x172c42e865708e2) (w 0xed40188ab68baf 0xca442f4cc5840e 0x7fc1d6846c998f 0x22ec17b84ce9993))) (q (q (w 0xa041f84ccb8f3e 0xdc455a886e999b 0xdc622a82a71656 0x1c245618031164d) (w 0x31ce0968c72999f 0xa9c524838d153d 0x334e15383b299a3 0x17ea501ca030a39)) (q (w 0x17ee00781370012 0x8b24a7c855129d 0x305c0f3851d098a 0xed416283f099ab) (w 0x11c44a742c58762 0x1dac4de866a99af 0x21d24dec76f0ece 0xa9c4db8cd984ce)))) (q (q (q (w 0x33760af8abe99b7 0x13b266fc12d17c6 0x27d2071c97f01c6 0xc724fac02f0756) (w 0x2bc2324cd999b2 0x6ac43c8b3a88cb 0xcec0d584c090f3 0x5645f14ce188e2)) (q (w 0x6ac15541599452 0x1aac1df87d499c7 0x211e423866099cb 0x1d725f8cbf10fa5) (w 0x1b0a673c693077e 0x224a674c689077e 0x5544444ceb8082 0x26f43494155823e))) (q (q (w 0x33b602c8acc937b 0x3aa677c0591125 0x11c3e34cf180be 0x16143424cf38d0e) (w 0x92606282488b0b 0x2c4a4edc18513b5 0x44c49e4b13816a 0x93e012824e927b)) (q (w 0x222a2a2c0110a89 0x1084529488b804a 0x294e20f8b8c8843 0x5725c6c52f18bd) (w 0x86c6224c5f81f2 0x164e2978592988b 0x2e9a20dc41b1429 0x91c4a24a158a4e))))))) (q (q (q (q (q (q (w 0x2e9e2938ce0928b 0x30b2498cc331261 0x111c0e84c2d818a 0x2b7e08a8ade83a3) (w 0x321246fc24d11bd 0x112427d4c85849a 0x24a6619892889f7 0x2782428c52910a1)) (q (w 0x14b415549e1804a 0x236e12288da8557 0xd62256c1330959 0x542a243598266) (w 0x30360128c0c8a8b 0x106a2c9c2470b25 0x14ac46d441b8a52 0xd660e1835891b7))) (q (q (w 0xc1a20cc4190f8d 0xcac2104ce18656 0x2e8e13e8ba299eb 0x1e3a61cc0c11871) (w 0x33de12e87ad08f2 0x2b4a0aac00f02a9 0x1f92541ca830056 0x5fc55e4ad3942a)) (q (w 0x33e6423885e957b 0x1b3a65cccb910b9 0x944818cfb82de 0x7345f181390d72) (w 0x33ca67ec1a5030a 0x20fc18d819309f2 0x118c07481390a96 0x80c27085670cae)))) (q (q (q (w 0x14740128a29040a 0x32e41fe86b919aa 0x10a423784c50992 0x33f44b981c5045a) (w 0x2f8407d80f1030a 0x9640d2842301ee 0x1dac36b866a838b 0x1b5e23882aa88c7)) (q (w 0x1d9c3b7866b0356 0x11dc2134cb98ed6 0x2dbc15589b30946 0x1dbc33586930356) (w 0x1d5c3b686df0ec6 0x33e401287690ed6 0x26ce25584ce8557 0x9442f831f0852))) (q (q (w 0x85c12b82ab0d72 0x3c40e2820b043a 0x108c07b8be101f6 0xaae1108cde838b) (w 0x55609b8c0502a9 0x11c1838497031d 0x13a41f680b70eb6 0x152c480850b0a22)) (q (w 0x338c2f885e708de 0x19ac23188810676 0x63e21187690ed6 0x63c214c02519f1) (w 0x110407b80fb01e2 0x6945f1813901b6 0x614155815904b2 0x240a0c7c1c50442))))) (q (q (q (q (w 0x339c0128bf102de 0x4e412c81a5031e 0x3dc110842317c6 0x73460b418f838a) (w 0x61407d818f039b 0x32e20c7c1c501b6 0x71607d80f10852 0x340458a0f1731)) (q (w 0x92467c42ab83c2 0x3140e28ac50556 0x73407883990a8a 0x2ddc0c2818f01f6) (w 0x32020e2c0f701e2 0x10a65bf812d043a 0x118e1028bd51989 0x3140e284290459))) (q (q (w 0x2e741d94429831e 0x55466a864b139a 0x8144b98207180a 0x90c07b80f1018a) (w 0xed20aac22d089e 0x82432583b316e6 0x257c0aa82170556 0x714214822d158a)) (q (w 0x15140628423030a 0x3dc07d818f0732 0xaac66e815882ab 0xe642a281e1000e) (w 0x3141108207040a 0x55407d80db039a 0x22940aac18f030a 0xccc19c8426831f)))) (q (q (q (w 0x1be43cb84c109f2 0x24ec32b883f0fd6 0x6ac34041c58a4a 0x1f82155c16f194e) (w 0x10a61d282d90522 0x1e3a2f8c32d0841 0x20e44a749cd8fae 0xf043544b6f979e)) (q (w 0x30e447747d38fa6 0x19ac36b876096e7 0x1b5e012876b0ece 0x1d763ae83bd0ec1) (w 0x17525ccc0250dae 0x289a2eac1511242 0x8c14c4b9d82ca 0x2f565168bcf88ba))) (q (q (w 0x290613282791481 0x18a2602cb770d8d 0x41c4de4629825a 0x32062a5888a9873) (w 0x1fa210ec21d0c51 0x3062569c7e115a6 0x306612181bd16ca 0x301a0c7c18f0e31)) (q (w 0x1fd43f787f11072 0x297c5144cb98fe6 0x945cc876e9453 0x2d3c0d28c1694bf) (w 0x71252fc02514be 0x19e460b8839034a 0x16243f987f50fee 0x3dc5f08a5f19f2)))))) (q (q (q (q (q (w 0x3c45fc80ff01f6 0x14f20e2c18f043a 0x9412787630dbe 0x1fcc5b787f6849f) (w 0x2f84078820b19f2 0x71410f80fb049e 0x9440c7818501fe 0x1d743b741c583e2)) (q (w 0x6940dd86d6849f 0x82c61c86b88ebb 0x297e3b08b4f17f2 0x2d3c52f821f17f1) (w 0x943b7875d182e 0x2fe23aec18f043a 0x1fbc2c48cd70416 0x2dbe0788cf894bf))) (q (q (w 0x138c5ea4b9981f6 0x309423888530876 0x2192429c58b106a 0x299427187030f42) (w 0x82c4a7885b19ae 0xca419a885317f2 0x297c42e885f05d6 0x195c322883f18ea)) (q (w 0x1a1c08386d490a7 0x21f445587f71102 0x81c09c8cb8820f 0x19140e280c51732) (w 0x41c42982170cae 0x63c1cc821d0eba 0x256423a4107838a 0x85e5fc820b129e)))) (q (q (q (w 0x323c60b81bb16dd 0x217c32082eb042e 0x1fcc2ce802510ba 0x206c40788190ed6) (w 0x874083870b0f52 0x2fbc26f4107831e 0x81c0ea83630272 0x2e410f824b0762)) (q (w 0x1da4349843b08e2 0xb7a10bc76d0ece 0xecc35686a90512 0x248a16fc0c501ee) (w 0xb7a3aec2890272 0x19141e683b708e2 0x1b3216fc0250cae 0x85c16f883b0206))) (q (q (w 0x71408383b7079a 0x116c1448a56842f 0x9421d86570c8a 0x1fbc3f888390fea) (w 0x41c1db82170ec2 0x26742304217838a 0xecc1b1828909be 0x85c62642df8762)) (q (w 0x4e44348818842f 0x87c1d982070512 0x1dac41e80250172 0x85c1db880f102a) (w 0x41e07f81c5020e 0x63c0de8c331831 0x8742b54107820e 0x716083818f0882))))) (q (q (q (q (w 0x3fc0458ba30589 0xc4415780bf0412 0xac093821f00da 0x1ba40d08be31366) (w 0x305c5a6892108da 0x12040c781bd02a2 0x8b41218441089e 0x2902015c107038a)) (q (w 0x1ba2036c27504d2 0xca421041078292 0x7161098840831f 0x85e37282130d19) (w 0x1de434f821319ad 0x2e45f5421d8fc2 0x21ac1c38864843f 0x90e23888271052))) (q (q (w 0xb16104808b1585 0x3d433581ad0dad 0x12061948a528623 0x44236bcb19162d) (w 0xfc5b9484180a2 0xa2443081390346 0xca43ad8a67137e 0x26f43218051063e)) (q (w 0x1d9c3ac86930426 0x220c2118311004a 0xc4601580250eaa 0xc440128b691969) (w 0x19b2188c0250ed6 0x215444746439096 0x20a422488649097 0x19145d2832f104e)))) (q (q (q (w 0x215432b861f111e 0x190a429c4710352 0xac42a861f174e 0xc4401587810066) (w 0x175c271886a8c87 0x209c42984490786 0x187c3228335174a 0x6a442a865709ca)) (q (w 0x212a429c03308e2 0x1b340d480ef10c6 0xc44019864310a6 0xef41d884ba8c87) (w 0x2ca4341484b876e 0xbac36883ff01de 0x1ea438585cb10ba 0x1b42429c7e51002))) (q (q (w 0x108c41e886181da 0x190c41ec31110a6 0x175c53387be8c87 0x27341d282d90512) (w 0x19042e8831f18ea 0x215443e85cb198e 0x2cc5f084bb043a 0x15c07588930136)) (q (w 0x190c18884230056 0x195c3228242843b 0xcd442a864118ea 0x90e2e5885d065e) (w 0x212c1d9875d0589 0x87c34645d7817e 0xf3425d85d7043f 0x191412183b7077a))))))))) (q (q (q (q (q (q (q (q (w 0x26c47742438cae 0xc6c14483a50baf 0xc7c43187bf00aa 0x21f42e58cc70ba2) (w 0x23bc3df475d8976 0xac3ae80bf198e 0x6b4080867e8ebb 0x166410582550d9a)) (q (w 0x212c045885516fa 0xef441d84bb0172 0x90c3c085b10eba 0x190c18884230056) (w 0x32c11c421d843a 0x87c08f81250252 0x20f2065c39900da 0x11d44a74125843a))) (q (q (w 0x2ae4630421d8426 0xe142398c82843f 0xcec44084c10a92 0x90e42a861f0bce) (w 0x90c188c0ef0d0d 0x20243d887130fd2 0x206c12381a90daa 0x204c39a802b0f12)) (q (w 0x2f844404243824a 0x108c07780ed0d0e 0x1b5401288550bce 0x90c02d88930ede) (w 0x2bda321c1251036 0x2e14260840107fe 0x1c4c32187c70652 0x187c2f388090f62)))) (q (q (q (w 0x9440d881310aa 0x190e09287e90ede 0x1b5432181ad0621 0x49440d802b0f12) (w 0x18dc60d82428c87 0xe9a3aec1250c86 0xee41f982d50032 0xa442108a47170a)) (q (w 0x1f1c1948cc7191a 0x202438987e90eba 0x1f64321863700e6 0x17442e188550bce) (w 0x204c3b7802510fa 0x293a1f9c1251036 0x1f1c1948cc7076e 0x2fc43e85c31836))) (q (q (w 0x94321863707e6 0x49440d82430ede 0x90e14887c4824b 0xfce123870d1289) (w 0xdec13e83891181 0x45c08c84de8c87 0x1d7601f8ad8822f 0x31ba41ec04d1231)) (q (w 0x21a43c1485386d6 0x24a2431c7810f0e 0x218c3868255034a 0x190423a84fe8e1b) (w 0x23641ff84010426 0x2cc1d186070d26 0x93c075836b0136 0x1db461f80570976))))) (q (q (q (q (w 0x1d543ab86df0ece 0x108c01580251106 0xe9412188108c0f 0x3b4356424385b2) (w 0x340628b269183 0xa5c15c83649233 0xb641d283a30e1e 0x2c9a408c2d91022)) (q (w 0x31d4408809b001a 0x172c2e8883f0802 0xef443e865710ba 0x190c55b49298976) (w 0xac48c89288c87 0x26c47c49198c0e 0x100463a88111253 0x21742e585d1107e))) (q (q (w 0x12ec1de887d0cae 0x24640158607187e 0x20460d3888a8c0f 0x41a38ac715050d) (w 0xedc16f41078372 0x26c05d85e49233 0x282c37185328bcb 0xae447985570156)) (q (w 0x31d416c84790042 0x23024ceccf7063e 0x23063c386d31416 0x17945938073133a) (w 0x1744320859903e2 0x10ac20083ff10fa 0x21542f3842f063e 0x49430384bb1106)))) (q (q (q (w 0x204432f45e58056 0x1b2c38a48118d52 0x14c502892f01da 0x16e403683990c02) (w 0x271c1d88ab70106 0x179406580bf0e12 0xff409286070846 0x179c217831f0856)) (q (w 0x10ae015888310aa 0x3141d98ccf1095 0x10ac1db83bd0976 0x326423c442b8056) (w 0x1d6c02085788bcb 0x1b8460d80bb01d6 0x3b43464579804a 0x1664372861d1416))) (q (q (w 0x217c18f88550c82 0x282c3ba461d877a 0x1cc0f88c1b0156 0xa0c17b89c88157) (w 0x2676418831504f6 0x11e401086510155 0x1c0c29940ab85b2 0xae447985570156)) (q (w 0xc7c16c84790042 0x1874460807318ea 0xffc200831f19ee 0x217c2cc86410ba2) (w 0x49442a887d10ba 0x10ac25d83bd0af2 0x30b2055c02b0c0e 0xf7c38a45799836)))))) (q (q (q (q (q (w 0xb7c5058693125e 0x19043228947063e 0x215432b885f0b32 0x1db43b4843b0af2) (w 0x1b43aa87650ece 0xac21180cb017e 0xb6c4ff406d824a 0x306c55b877506c6)) (q (w 0x2fc01587830876 0x19543058657128e 0x266c12a43df804a 0x2df40a4820b16fe) (w 0x306c55b808b058a 0x1e1a30ec025017e 0xc7c30e878107be 0x9442a885f0b32))) (q (q (w 0xac21180cb00da 0x181c21580ab024a 0xa0419f871480db 0x15e4434876887bf) (w 0x15e614487670eda 0x82c2bc80250e19 0xa245be81390c96 0xecc1ba808b058a)) (q (w 0x2fc03683b71096 0x108c01580ab0196 0x1b6092842b0c0e 0x1eda055c57f03c1) (w 0x270c22d83150522 0x12843f084cb08de 0x10ec2b4849b05a6 0x1914305831f02de)))) (q (q (q (w 0x195c32a885f0fc6 0x1f9c3af80250fc2 0x16ac49e40cb877a 0x11d433b845d066e) (w 0xd9c24d816d107a 0x2ac26f84d90942 0x1bd43ee879303aa 0x182c32b89470c8a)) (q (w 0x10ec3af80250caa 0x26743db442b8fce 0x4e443482890522 0x86421580b30402) (w 0x282c65787e30d3e 0xff4175831f16ca 0x217442f85990c82 0x1f84015877910aa))) (q (q (w 0xef43f3875f004a 0x32c38c86f7020e 0x806092802b0976 0x10ae0dc81490339) (w 0x4c0ef82190409 0x5e434f80af0856 0x190418f8b651416 0x1de442a885f0b32)) (q (w 0xef43af80250fbe 0x804006802b0976 0x49425d80cb0e32 0x1a7a065c06d0056) (w 0x9459380b91416 0x166442f831f0ebe 0x1d7c01288550c82 0x806092802b0ef2))))) (q (q (q (q (w 0x190c2db830105b9 0xf0c1e480c511e6 0x127c24d82e90402 0x10ec01286550c16) (w 0x1f843f387e302de 0x1d7c38c87930fba 0x2adc2dc89c88403 0xc7c05f870905be)) (q (w 0x195c4a3864510be 0x80405f8919024a 0x5bc21d849b0942 0x19144a3860b0fc6) (w 0x1f7c38c86570caa 0x1f9c3af80250fc2 0x2a4c1ef884c8403 0xb7605c864305be))) (q (q (w 0xb7434f8b79159d 0x19144a387e30876 0x215432b85990c82 0x1e540158779024a) (w 0x1f9c01287e10fbe 0x256410e869e85bb 0x2174105821905ce 0xb7c0ef83b7040a)) (q (w 0x1f8c215843b195e 0x251c3058b6502f2 0x195c32a86410c8a 0x1e4c015877910aa) (w 0x1d7c01287e10dea 0x80416e80bf001a 0x1d7c09287e70196 0x3a461e406d80da)))) (q (q (q (w 0x8060458a308197 0x1dd210ec709164d 0x297418a42dd96b6 0x1d54655878685bf) (w 0xb62215c7830f02 0x3ac04d80b317c2 0x108c3ec841900b2 0x14942e685c10bc2)) (q (w 0x18dc3f4881d0cae 0x1cd40158789048e 0x3bc36a441980da 0x1066036841908eb) (w 0x17443b7802510f9 0x2cc5f0881d05b2 0x30fc47c87d90136 0x1fa421186370832))) (q (q (w 0x25c40c8441980da 0x15e639a8247034e 0x152c2bc84750d0d 0x2ec07580410ace) (w 0xac3c482470832 0xb5223ac06d0e6a 0x338453183090576 0x152442f85c307fe)) (q (w 0x1c4c3b7802510fa 0x1b440980731012 0x1443e386870656 0x3ac02084751836) (w 0x1b43f484190176 0x22fc02f860085ab 0x18220cc9b5000a 0xf1c27f4061829e))))))) (q (q (q (q (q (q (w 0x166c419883f08b6 0x212419983390b32 0x147c23881ad0c46 0x1efa199c2130a46) (w 0x2a0a19cc7e1083e 0x31c44983c7800e 0x107c3e144198832 0x107c33b44758fca)) (q (w 0x16de03186d68aff 0x178662488e3001d 0x574303c8bd086d 0x18de42486608c3b) (w 0x29e201ac03505a1 0x232c30e42d187ae 0xc52325c15d15f2 0xeba36bc26504ce))) (q (q (w 0x572386c26904ca 0x1f664da873598ba 0x1ad241ec0ff02b9 0x1b343688689038a) (w 0x3cc1d883b70daa 0x57460d870901f2 0x1f64062883d135a 0x1f640628419124a)) (q (w 0xf644b7864a8d6b 0xb444da85450d6a 0x1f64677815d0fb2 0x117c2d4897c8c97) (w 0x20fc2cc883308e2 0x145c28446b58b36 0xb0c16384371067 0x27b41ec83b30562)))) (q (q (q (w 0x22fc0ae86370d6a 0x4e407989ad0672 0x82407e820b01fe 0x2adc321808b0402) (w 0x192c45f8475018a 0x1c52045c41902ba 0xd241ec83d107ae 0x113c22884ca8673)) (q (w 0x18dc19c861c8c6f 0x26bc19cc15d0692 0xe642a2815d018a 0x22fc325c08b0fb2) (w 0x27a41e887148d6b 0xf5c1cc85451446 0x57435a808b086e 0x3cc4f5484b8c96))) (q (q (w 0x22f428c8898917f 0x27a4425889982ba 0x192c04580c50a8a 0xeca425c6b50732) (w 0xd5415880c5086a 0x22c32586b51096 0x2c82045c41902ba 0xa9c580872b0242)) (q (w 0x72c4ea82008c97 0x46c05d80ff076a 0x284c0a88ccb00d6 0xf5c220886f1642) (w 0xf432583d907b6 0x22ec153831b04ce 0x115420c815d1656 0x219220cc7d90116))))) (q (q (q (q (w 0x45420f89590f16 0x64c0c68cc10b0a 0x13fc23b8c750a46 0x1c9223bc4750a3e) (w 0x4e423b8721083e 0x11bc44f8469134a 0x166c2bb883f09fe 0x1104045851f0b32)) (q (w 0x11de2bf8672883f 0x84c23b841f1091 0x3fc4f882e5135a 0xedc1ed89cb01fa) (w 0x15144f48475086e 0x57451189ed0732 0x22f220fc4190fb2 0x57421883b3054a))) (q (q (w 0xe642a280c513d2 0x22c20c841f0fb2 0x84c254891c883f 0x106429189ed13e2) (w 0x272c1db80f91446 0x151407f89ad086e 0x107c31b87d90732 0x31444c441982ba)) (q (w 0x151420f86370832 0x143220cc7d90732 0x107e52483711992 0x276223ac8bf02b9) (w 0x11d419e8b2b054e 0x5741cc80c50a8a 0x22e20c808b08aa 0x1f6220cc4f118e5)))) (q (q (q (w 0x344267408b8116 0x2c8466d879f05ee 0x11de22083711176 0xf5c40587b3050d) (w 0xbd43cf44f187b2 0x3cc36845459176 0x1b322c2c15d0aff 0x9542cd883f12fa)) (q (w 0x166e291851f134a 0x1ad653383ab11dd 0x161435a859b0da9 0x11dc4d683390e62) (w 0xf4407980fd01fe 0x57430e83b707b6 0xf6e23a85810116 0xccc0a080a111a9))) (q (q (w 0x1a9433e89ad035a 0x147c07c80fd01fe 0x22c3a4844302ba 0xce43fd88030876) (w 0x202c3ff88070f3e 0xe6418083db0506 0x1b0a050c4750b02 0x57407980a1136a)) (q (w 0xa0e00282e28143 0x11d2199c02f01d5 0x1cd4050815d053e 0xaa455d40a1936a) (w 0x4bc1198934853f 0x2e343404339826a 0x11de23f8ad487b7 0x11d42c086ff0c39)))))) (q (q (q (q (q (w 0x3e407f83390862 0x1f6404580a102ba 0x10c601788ee8673 0x28419c8a230fb1) (w 0x1b644f740a182ba 0x11d41a486d08673 0x3cc07c86888b0b 0x3cc2c280a08b37)) (q (w 0x3cc366458582ba 0x1b5233ec15d0c3b 0x16140ae80f308e2 0x6b4330467d8cfa) (w 0x147c33e86230d87 0x11d41a5831f0a46 0x16140ae80f30142 0x11d41a4844106e2))) (q (q (w 0x2840458c5f0e62 0x20f44d6467d82ba 0x188a33ec7d90cfa 0x2c74237820b034a) (w 0x334459284670a1a 0x147c153864b0882 0xa7c18f808b0a46 0x2842c0883d135a)) (q (w 0x19f40ae83d908ea 0x25bc4658af90b0a 0x11d41a483d90b02 0x2860ae867d0142) (w 0x2720aec2e30639 0x22e04589b50142 0x28640187ab050d 0x65214fc9ab0e71)))) (q (q (q (w 0x11d6045813d0afa 0x2ba217cc2f90e09 0x894125451f8916 0x148e4b785468497) (w 0x1f1a2a3c047002d 0x1b522bec7750a56 0x1de22c0c6bb0a56 0x16022c2c7e90a56)) (q (w 0x27dc3c24623881e 0x286439c467d9216 0xfe2382c08b053e 0x14c43c243f984f6) (w 0x1cc412a47258a5a 0xa762d1829c8e6b 0x54e156815308d9 0x1d3a156c103046d))) (q (q (w 0x3aa3cfc80f027a 0x22c1d047d99082 0x10be045842e8743 0xfea41ec08b1101) (w 0x22c21643fb8116 0xe9604583a4885b 0xe8a1d3c08b074d 0x22c44743a38116)) (q (w 0xc1e04583069083 0xc12184c08b0611 0x22c18543058116 0x2126045885c8617) (w 0x2152425c08b1431 0x22c42d48558116 0x159e045856690b7 0x195232bc08b0cad))))) (q (q (q (q (w 0x22c43e46558116 0x1496045852490bb 0x2a2243ec08b1421 0x22c27e48818116) (w 0x223e0458aac89fb 0x293a44cc08b1555 0x22c2ce48bf8116 0xce04580328b3b)) (q (w 0xa6a307c08b0c1d 0x22c42f429b8116 0x230604588fc90bf 0x2b82434c08b10d1) (w 0x22c42848e38116 0x23f60458bc490a3 0x1522485c08b1781 0x22c43545498116))) (q (q (w 0x1056045841490d7 0x1c6244bc08b112d 0x22c46d47198116 0x172e04585ca91b7) (w 0x15a2118c08b0461 0x22c48145698116 0x237e04588de9207 0x1f5a0c5c08b0315)) (q (w 0x22c65d47d78116 0x24be0458c849233 0x335a0aac08b02a9 0x22c43c493d8116) (w 0x10a6045842890f3 0x27324a7c08b129d 0x22c01549598116 0x1b6045806c8057)))) (q (q (q (w 0x218a1f9c08b07e5 0x22c12148638116 0x49604581248487 0xa3a4b8c08b198d) (w 0x22c272428f8116 0x22e04582d489cb 0xc2c191804506c9 0xb5614882db0ce2)) (q (w 0xf9c21b840f0da5 0x201c3d7860687cf 0x25f62da89d08c0f 0x201c1f388bd0c0e) (w 0x102436c43e78f5e 0x201c4f783e306aa 0xf9e1f386d30f5e 0x11da204c5d10749))) (q (q (w 0x25d223bc51304ca 0x277c26946078062 0xacc002899e89a7 0xad401a4807977e) (w 0x56a01ac0c50182 0x8a45a642b58052 0x1c43a14975845e 0xf1a038c7e10f92)) (q (w 0xf2c2d743c7804e 0x7ac11943c5878a 0xb6c0b788968f93 0x266e07886d2912f) (w 0x326a2cfc59f085d 0x26fc540434f869e 0x3141d88a970716 0x5f42208c10933f)))))))) (q (q (q (q (q (q (w 0x86c5f3850c935b 0x26ce07986d2935f 0x54437489ad1235 0x26d60ef8b7c935b) (w 0x12fa496c0bf1259 0x179c30f842d05de 0x122457e49bd865e 0x10b24e6c5110a1a)) (q (w 0x1232190c3210802 0x59c314495f92be 0x86c5f38c5293b3 0x1d400f895693bf) (w 0x27ae2748a3a93d3 0x27b65258181140d 0x27c60038709156d 0x20822cfc59f1289))) (q (q (w 0x152c63b482182de 0x14c44949f78b42 0x28665e4802a9423 0x39a518c05712f1) (w 0x1c3c1204a41872a 0x219619a88648483 0x58414383930a15 0x291e2438469016e)) (q (w 0x271a527c0250ea9 0x23641d146eb8dd6 0x297e16c877894af 0x1e22531ca710639) (w 0x238450d4a6580da 0x54423644218842 0x2a061a489ec91c3 0x1b92541c06f06c1)))) (q (q (q (w 0x722544c0c3017a 0x177424c41c989f6 0x2a4e21d85fe8bbb 0x311a30ac615094d) (w 0x5c2555c00f0012 0x112403d8295165a 0x116c413845d13fe 0x1914313849909be)) (q (w 0x16f42df860b12ba 0x8ca03dc2db0876 0x21404c417181f2 0x44454580b501be) (w 0x24ac04283b08133 0x25c49545bf817a 0x25e04c80ed0b7e 0x2665a885310b11))) (q (q (w 0xa1c01b894d012d 0x2974244848b10e2 0x241c4b785110a1a 0x18dc61140978e1a) (w 0x1c3448683491342 0x268416888bc8b7f 0x253404c42d192de 0x1224495c4ab0a12)) (q (w 0x18c4b54aad97a6 0x86c0ad8ab98d1e 0x26e443889490132 0xb440b38aad050e) (w 0x25c386896f14ba 0x2b742cb4abb8b7e 0x6cc28e8033133e 0x6942908abb1752))))) (q (q (q (q (w 0x132c28189b90416 0x59c55682870952 0x1c344b78a5d05a2 0x31a204bc5bf012e) (w 0x25c26884cf0912 0x1c342df896f14ba 0x17cc29786e4812f 0x21c418d8315007a)) (q (w 0x165e1d783b30112 0x1c943f9852f0ef5 0x25bc46585968e4b 0x1924392870d0cfa) (w 0x25bc39288cb086e 0x25e38680970cfa 0x107c119813117e5 0x143406b89f90882))) (q (q (w 0x2be4669872509d2 0xaf439c441f8cfa 0x1dc43c087830f0e 0xaf43a245978efa) (w 0x1e5c3f787f10fea 0x14c42cb46498fd6 0x192601985978c92 0x86c094815b0dd2)) (q (w 0x130c04c8871116e 0xe2c28e84ab098a 0x13bc259852106ea 0x27e4284870d05a2) (w 0x27ac274850d0416 0x30324cfc41f0b7e 0x1ce4333c43b0cce 0x26e63c087830f0e)))) (q (q (q (w 0x1fc43fa86670e89 0x22dc4dc85310fde 0x1434105850908de 0x2ea445946678136) (w 0x199c10d80990956 0x267c1d883af0512 0x13a44f589f90a1a 0x9f420f85bf05a2)) (q (w 0x26204bc70d012e 0x107e09a812f0266 0x72c2dfcba90221 0x132c280848b0d6a) (w 0x2b4452e84a9099e 0x1c941ee83e107a6 0x199e04b83d9083e 0x1ad63cc85310ee5))) (q (q (w 0x199e04b83d90cce 0x1472459c1991861 0x22cc0e5813112fe 0x12a426784cb0906) (w 0x22f414382a719b6 0xf5c31b86d70e2a 0x243433e834907a2 0x207204bc0970cce)) (q (w 0x2682333c7870a56 0x188e33e890d0c46 0x1c56466852f0141 0x1c92466c75d02f1) (w 0x16c61b47158e2a 0x26e60bb8179000a 0x27e63f785310f01 0x1e1a55dc4ab0a39)))))) (q (q (q (q (q (w 0x1b42567c8190a5e 0xa844184ad98a5e 0xd2420f42a18dae 0x14c43c14add8c6e) (w 0x2a3c4584ae18fe2 0xa1c27488dd0a3a 0x2b741a286b5067e 0x147454786bb0692)) (q (w 0xcfc14384e911ba 0xd2435a8add068a 0x122453648b18c46 0x133c50384d10952) (w 0x201c28e4a6d8dae 0x122423f84c50a06 0x132a403ca6d0dae 0x2a4404b88071256))) (q (q (w 0x2f4a495c6231162 0x24ac4d088bd0a32 0x188c45886d715ba 0x10ec29887f49257) (w 0x5bc4fc849b0856 0x1442215c8b715c2 0x7243a24a91898a 0x72629886f90fea)) (q (w 0x1ce421d89931921 0x5640b781c90f0e 0x13ac04c81b30066 0x27e428688b709c2) (w 0x10dc63688b915c2 0x29a417182e505ea 0x132c159848b05a6 0x24ac5488bd31496)))) (q (q (q (w 0x12cc45886d714da 0x72631180970a42 0x188e647852f16a1 0x2b62458cad90d75) (w 0x72439280f30392 0x72407987249257 0x19220e4c92b0d76 0x82c29088b716ba)) (q (w 0x1fd429887868c93 0x205c29587829257 0x2a462dc81c89327 0x174c031854b0af1) (w 0x14ac343881d08f2 0x16140e483b71362 0xc6402089e70512 0x25c25d890d0692))) (q (q (w 0xacc1a782868af3 0x16161a483e30dae 0x314c4a4819918f9 0x27b425482870726) (w 0xc64536847f1496 0x15e42c286b50566 0x25c0e48a9115ba 0x11fc2208466903b)) (q (w 0x1d1429888a095b3 0x22dc317825b030a 0x115427784b30436 0x2aec04c4af78416) (w 0x4e42e9858d15ee 0x24ac523846908f2 0x314c56c82890882 0x25c63683b708fe))))) (q (q (q (q (w 0xe4c19f882b1172 0x72435a8add14ba 0x7241c98aba948f 0x1976010865c9577) (w 0x56a051c0a30a15 0x67c04c80290436 0x262014cb5d183e 0xcc2cb82230436)) (q (w 0x131c45b89b90052 0x2aec051820b0a3a 0x20ac27784b30a42 0x291c35a8a5d0726) (w 0x2a4456e8585103a 0xa62bc80970392 0xc04051c33d0e29 0x2ecc23c44c78e4a))) (q (q (w 0x1e0c3aa8acf1116 0x1044df80331046 0x1de418a83190512 0x25c290852f0eee) (w 0x7241f184c7076e 0xa43928a910cfa 0xa601487250afe 0x5bc04f80210005)) (q (w 0x174424f82d908f2 0x10ec31886330c5a 0xc52184d68007 0xbdc567836b0876) (w 0x1c941f489d10d2a 0x1b8c13382d3076e 0x1de404b87770ee2 0x724014877f10da)))) (w 0x39522 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,41377089659675592961764994511224176687),(4,1026919682631073927),(7,1026919682631073931),(9,1026919682631073939),(11,657604719695413264),(18,516155),(20,932356186426179713),(21,136352395354240),(25,11677450286),(26,315820256189025230137557275438762998030480),(28,118211527385238),(48,932345739924816007),(50,7600842267176534622342),(54,74961887142613322904313953),(56,886434589258986293865833160751),(61,829454586886590367537233018959),(69,9150620989088540393569),(75,968387732224213121),(76,8265006135117924860033),(78,14362787926),(80,1080980472493310064),(81,4868335441974859433824288680976462),(85,129757137494162),(91,1121523315976560841),(101,873798944769106058),(104,100067437764751),(109,16712081601),(113,1117027412192166038),(131,1085468127255666827),(139,203417369329699),(141,873790146729820294),(142,873792345753075846),(143,7158165463545855164550),(144,124804368777350),(145,26911473698),(146,74962256289190918019350625),(147,873793445264703622),(148,873797843311214726),(155,107214464712872),(161,1324087980348203014),(162,1324114368627269638),(163,747804643539526405187092996138),(165,1121523315976298665),(169,1040455773166362759),(170,869295341987176495),(171,8523413684433464967302),(172,8486331036855224877224),(173,1035927981128999046),(174,932357286340444298),(184,8301899626014794219688),(185,163834346553387),(187,11678351531),(188,11544125578),(189,11678343306),(197,34088149114895),(199,100949475365906288218857486),(219,824254950418817166),(226,36574175471422335386771481),(228,972891331851583617),(230,8855306450726129352848),(231,1080969475564880016),(232,540489686490611746),(235,93694038682141518159069203),(240,12081062034),(241,12215279762),(256,116010826260627),(267,58034047809302028981575737),(270,8486452634044761030790),(271,111830066050899828258783266),(278,16175136961),(280,544988887400448062),(288,933946),(289,103371644007116257754800150),(292,118209782366271),(293,1121514516997619865),(295,1117015867252219962),(301,11437499272096421175334),(312,1427404240209083502869363181046295735891935266),(313,14794739153262386675778),(321,13691871367),(325,8744783628215627874498),(327,316949224232501751111798472760),(332,247614002861602096447494873094),(333,846849518089030855946956030024),(334,14352026303791855362054),(335,9150449851754151936057),(336,69823878811473872548389068),(337,1085481323139809415),(341,8855085706165807865899),(342,74960522092585459421347997),(343,963883583378350214),(344,1035941177416278150),(345,69521130771167260737863874),(346,1035927981128999055),(350,163354646046384696539016463816118745096239),(354,116010759012502),(360,75264524615082871973601474),(362,454635022720153215127120197213664087130129),(363,13355929156954645700650),(364,12618090910408166268950),(366,8486466157489234174016),(367,72846193301955953345216706),(369,13691871370),(371,1630361895557636173),(380,132505983885488),(382,596757225045801650684908077250),(386,1504246261309063238),(387,1504246261309063182),(388,1504246261309030414),(389,1504245711217672206),(392,136349978918928),(400,12987084341976249262157),(409,13355827335),(412,616566985757479886796030091458),(416,8412670175645416308881),(419,27112800290),(423,1121528813870391501),(424,8412728724089973784721),(425,8892357580805304238225),(427,96768768532615),(428,9187564032778806075537),(429,1085497267669303441),(434,247615514129579597174357114886),(438,132502963167313),(439,2332724718724998253256492586385414),(440,9150666051479267893455),(441,12470404365078758055954),(443,14363033811),(444,117661972979858),(445,14228807826),(446,14363025554),(448,30226576990133040641015874),(464,1540279456911474758),(465,1540279456911474710),(466,1540279456911376406),(467,1540278906820018198),(482,123314123386405014953541657),(483,14429577351),(487,2434136767347830231678982132613144),(493,111226488575804151412940865),(495,614091105752709606192388309186),(499,136905372737650),(501,9187505488733100589209),(505,576496490189807633),(508,123160135016604),(509,1558296054712647754),(513,30226576990133590396829762),(516,1932092624492609558),(518,819754099772031030),(522,100952906816085069752877070),(523,1026919683100868776),(524,127008761110697),(525,1585333595798102089),(526,34760011924705551143452694),(527,125909115338881),(528,284757342233196325944519417870),(531,299616854830487293131156373538),(532,103371643597287042329468950),(533,109416273186309725009838127),(534,1585337444088905808),(535,1585337444088873040),(536,113812809572487),(540,1630427866859126826),(542,194620672491619),(543,15235342503),(544,227),(561,69521167655635563243274390),(562,828762948898070675),(565,1044962121573064870),(570,38689426536200734379425806),(571,75264524642109967430238414),(572,12618090910408166268998),(573,13651113095330339184727),(574,123709890822338),(576,100949475383920686996774982),(582,1080992019110232232),(583,1117020816129196200),(584,9150666051479267508390),(585,12618009843415447429145),(594,500915750973232424705161973518060919259202),(595,200118633341004),(598,75264524556531677361733805),(600,131957301805228),(604,111225898316026437949849648),(605,14362869846),(617,4888645092303967519637040748986520),(618,124806650757288),(626,38690090848697359413002288),(627,204517216788564),(630,136355885252788),(632,8302012232500166361208),(635,911162559004888571988586995760),(637,61579966644258),(638,38690090862199362336251929),(647,1121523865061097589),(649,1121528813870399686),(655,1121528812863414441),(657,9187577558973267247304),(658,28455206974),(665,1751936541212688390),(666,8486466158039661658246),(667,1769950939722170374),(668,16376365165),(669,91277699689437103546294314),(670,26039058466),(671,1823994135250616326),(672,1842008533760098310),(673,27448344610),(674,1040453024387563727),(675,44131105699797614385815567),(676,576514084792041534),(677,3547439),(678,963870386017198219),(680,3318031),(681,3350799),(682,3547409),(683,3186967),(685,284758853980834210783664201807),(686,3186971),(687,12886392895),(688,19797934114),(689,75264487744095128357609640),(690,594278926709731764407953981584),(691,28992077886),(692,38689869460746876731506730),(693,74962256293718160435437736),(694,3186983),(695,3689592034413173293062),(696,3350823),(697,477436539975327778),(699,3383599),(701,1035891143395270746),(702,1117005970171502670),(703,16107970672),(704,136352328024193),(705,136904768684245),(707,616566683083154481839636349067),(708,1008905284121591904),(709,1035926881885814886),(710,3547447),(711,1116958682111197208),(712,3350841),(713,1441214007528063023),(714,916111901088998416896095567906),(715,38219848613991535290338372905020620847),(717,1843224),(718,27717009467),(719,316941969755170285812619534353),(720,3547457),(721,3187015),(722,9187564045974690799824),(723,3252597),(724,118207567044679),(725,14942313105852063088706),(726,15906513073),(727,15052993570294320398402),(728,1035908187906162790),(729,34154552728566677006131222),(730,9187564037178396377293),(731,932341339932147846),(732,14564319433),(733,3023183),(735,4949492318696775752785491741835408),(736,3481935),(737,3514703),(740,15369633904),(741,544988887132012606),(742,3449175),(744,3514711),(746,1040432681274704047),(747,13892968471),(748,3416411),(749,109411771653779054783848495),(750,1562808451506913354),(751,3514715),(752,68915892971990466314748043),(754,465525387628749518235464580135478538813474),(756,75264044999737504878420162),(757,7158160958847051710598),(758,38689205292379186219532358),(759,911199133549191296853885198444),(760,100949475365900790123339790),(761,1080944184179867760),(763,1914089222441615402),(765,1026919682631073959),(766,1597596),(767,2170475350252355925755882562535503),(768,100614844530774),(769,127008761258150),(770,136903694680245),(771,109413756493959),(772,8265064688508808102032),(773,3416427),(775,32342381650910976496189482),(778,33853944681727543419748358),(782,15436882022),(784,1085494518152093871),(785,8855301945476630511745),(786,571997214079711165617330774162),(787,13355924648408021327914),(788,101167352111273),(789,3383667),(790,3481963),(791,75264524642109965081100456),(795,16175112400),(799,80273610948714),(801,8486470661086043586694),(802,3449191),(803,136902151102633),(804,4665508864012749504428545095434352),(805,69823436044572409723961478),(806,911181903773496907051444265040),(807,1026944424931295388),(808,316947410474810426097557692478),(809,13892763787),(810,27918336062),(811,28186771518),(812,64685206127272410331078795),(813,75264192600716640590938286),(814,13761590870847034417170),(818,114363102478407),(819,136352327802994),(824,100949254004974105169363023),(830,136355549544577),(838,684627416971264024),(839,7933036814229268979851),(846,6125862174304837377465023587549231),(857,100059182391339),(858,123158390112385),(865,702640714290831409),(875,13960339651),(876,9187564037178329309393),(878,819735405792378934),(880,80273610948666),(882,864771402066083904),(884,96768768655499),(885,8486326530506415587471),(887,927821796849270862),(888,1116992773615525945),(889,963869287847886934),(891,80273610948698),(893,1008886590141939808),(895,136903627759817),(896,64080595611984007657504902),(898,5030513005692433030324455572127766),(900,1035943925054292115),(902,14497276099),(904,125359426871496),(908,1425454),(913,936862535235256395),(914,131956429291649),(915,1544791853705740326),(916,136905037152437),(917,7969961822627082592394),(918,1121526614914212056),(919,14429839495),(920,1116992773347090489),(921,9150404798711757217846),(922,792356585258758943291015151664),(928,72543814313632103021019278),(942,114363102224523),(975,8855473083357954695207),(996,9039769388963176186008),(999,75264229273503114548084790),(1001,963853891262038105),(1003,188022327369750),(1004,8265006132368071917718),(1027,75264524651110569011175609),(1032,747761728222470101590587146254),(1039,8264925050529462878257),(1040,13429720619805338624043),(1042,12322934001327489499206),(1043,196819561537603),(1044,196819561537571),(1045,1026942225639678146),(1046,15033966688),(1047,113813011112078),(1048,114363102494918),(1049,136904768725208),(1050,98967590600818),(1051,12214329391),(1052,9150621011627119288416),(1053,9150621011629736509529),(1054,1585329197751664657),(1055,3449209),(1056,1020099166546597742856454520880),(1057,316949224343213728106862280752),(1058,8486479672687237652682),(1059,1080949682140356689),(1060,576514084792107070),(1061,4722645736836559159318),(1062,8412692696941886718105),(1063,105565331505215),(1064,4464634536726706651192),(1065,111829881547431942942285874),(1066,27717009470),(1067,316949223900415307494430392345),(1068,6715258910908740976686),(1069,4722911482202137542712),(1070,28723642430),(1071,576514084523606078),(1072,16107380848),(1073,69520318754064721519296550),(1074,279804675603033005060243603490),(1075,3481959),(1076,38689869460746876463071270),(1077,4464634545523806371902),(1078,1026942225639629000),(1079,74962256293719262832951494),(1080,972895730972352647),(1081,1026940026280878283),(1082,68916778559838786648817806),(1083,13651108582383788974135),(1084,38689795660246588066226193),(1085,490950640211165218),(1086,35063091961364546388115530),(1087,114363101986887),(1088,827042477460455760500823244872),(1089,12886327359),(1090,113811266068646),(1091,12214345791),(1092,873799495061913738),(1093,11142315338119512449038),(1094,11677474879),(1095,8296332496021207130562548075782162),(1096,932354531118497878),(1097,14429905038),(1098,11437526296992653131814),(1099,2170443156859309931684232843091982),(1100,1504253408134668358),(1101,132506722082992),(1102,72846267160992591470190726),(1103,1044962122311065775),(1104,559606930624056423382736355374),(1105,1121523864993988761),(1106,1581152),(1107,819733752497750062),(1108,6715272446999947296814),(1109,3514721),(1110,9187577554574884929689),(1111,7504776310693683339604203655258151),(1112,131954281513089),(1113,1040440377453437071),(1114,3449143),(1115,123158188269626),(1116,123158188269658),(1117,1040449725382910154),(1118,1026944424931295426),(1119,12323397936965059477583),(1120,93698170950976262201860146),(1121,3481903),(1122,8117522254519789093010),(1123,8264798949191549976654),(1124,1008884938055467054),(1125,8412728724089973891266),(1126,114363102232747),(1127,1878064273109434418),(1128,3383607),(1129,1121528813870399654),(1130,38688024552122086167093270),(1131,2810167),(1132,3383639),(1133,66524816007216),(1134,9187577559523492823249),(1135,4722830383871055749134),(1136,1040455772025577647),(1137,4722888963654916128830),(1138,1040432131183337622),(1139,9150593984536427307062),(1140,2892119),(1141,1121530462063755417),(1142,9150593972441799458873),(1143,13892968598),(1144,113811266068650),(1145,14315123807345938333762),(1146,864771402401169472),(1147,7158160941804285935750),(1148,11745280139),(1149,14430003350),(1150,436899747295928382),(1151,132504104665263),(1152,3383631),(1153,4722645732437975711782),(1154,16107708528),(1155,9187564039927108223160),(1156,1085491220087185486),(1157,436884901674221593),(1158,136354475802753),(1159,1085495067438088337),(1160,113643749955257346237980728),(1161,257522661258232982507863982102),(1162,1035945575462789254),(1163,127004733939783),(1164,871584749913088801013112774748),(1165,1040432130981970062),(1166,596758433233301074223645048888),(1167,126450683011155),(1168,15503745190),(1169,13208413754460270542886),(1170,7932924192900087103622),(1171,1008869545362612320),(1172,11745189911),(1173,123158188269682),(1174,972895731307700371),(1175,544997681681326127),(1176,9150670557827942449320),(1177,869295345141883022),(1178,16711983288),(1179,132505715417264),(1180,72543814295617704243101838),(1181,3481969),(1182,38690090848697359949873208),(1183,1080987070167130256),(1184,1843264),(1185,127007553347719),(1186,11806492703664302841873),(1187,3449203),(1188,7084382987553988771984),(1189,1035927975893524519),(1190,1103505066894467201),(1191,4722911475605067776056),(1192,113812742193233),(1193,9187527987483609186358),(1194,67707852753721205614714937),(1195,450396248902615046),(1196,188030850195478),(1197,78620316352528),(1198,3416435),(1199,8855486620552029077654),(1200,91277847263391892178780174),(1201,111829918476942290041921591),(1202,35063091988392191936053318),(1203,1116998267818156087),(1204,936862532081139847),(1205,96218408665226),(1206,1116976274834137143),(1207,16711983320),(1208,4722875442959758254142),(1209,132504104665261),(1210,75264044855604722401665196),(1211,1163287),(1212,1085463729074946190),(1213,96718788480624496822640688),(1214,616566985757479886796097192130),(1215,136355885293748),(1216,96218677321870),(1217,1080977169931051089),(1218,616566986089552809718844162242),(1219,72846045714492564115259544),(1220,103367622207080622914215958),(1221,1843290),(1222,810743601982406702),(1223,14362878038),(1224,35063092006408789468790858),(1225,136352327802986),(1226,13577312604388730871887),(1227,15101304922),(1228,132505110683753),(1229,1581170),(1230,9150670554527931424966),(1231,65289927318524403541082241),(1232,1085491220020134095),(1233,972895731106373779),(1234,1080959577744744497),(1235,1080943079768596527),(1236,11437733460926311882774),(1237,1116998270905163831),(1238,5050914272350673374818905198018699),(1239,1121515066753458342),(1240,15101067328),(1241,1843314),(1242,968375087236817043),(1243,1040449725315760270),(1244,1035945575932330155),(1245,8412710711340798976150),(1246,15200693639617891115056),(1247,114363102478511),(1248,75264635363083714307678358),(1249,1049465171377447046),(1250,118211594494102),(1251,8486326530506415587462),(1252,74962293209726508034818248),(1253,8412728726839155589314),(1254,616566985757439349450776002744),(1255,1026938926433427591),(1256,9187505493132019597506),(1257,100616455241779),(1258,1116998273120706712),(1259,864749956622573611),(1260,100617193644201),(1261,1080969473349263407),(1262,1035933475129811008),(1263,9187564043223428407462),(1264,91282385702865980080119822),(1265,136903694032953),(1266,113813011087535),(1267,1085491219147604166),(1268,450396249238290455),(1269,1121528813870317781),(1270,1121528813870252205),(1271,8892357587952331268290),(1272,69521167655635012883234963),(1273,1035947225669755014),(1274,119310837670039),(1275,8782736489774992637549300444160014),(1276,1035951072483483750),(1277,38689574245281106435366974),(1278,1121520016703504534),(1279,916185041101089603360561643579),(1280,73752592532275843088703636),(1281,113647734897840228217454680),(1282,8265132242503218659472),(1283,1121528813870252208),(1284,38689205292383034577305622),(1285,7626978365443625745080110658600985),(1286,72846340898429289400500397),(1287,1040449725517127830),(1288,118211393020049),(1289,1085494518957400233),(1290,13577348635934797389872),(1291,1035925232752582790),(1292,1044953873759264896),(1293,103367400792108542938767439),(1294,200118633341003),(1295,75264192600716640590872729),(1296,69521204589670402503540930),(1297,1121520017039089872),(1298,8486322025257252274310),(1299,96768768704678),(1300,8486331036855090684078),(1301,132502896590993),(1302,13208413754460270772294),(1303,128457260727661745998151750),(1304,1085463729074946187),(1305,1121523315976634537),(1306,8486150848334338334799),(1307,1121523315976364201),(1308,70126220951341723301773506),(1309,1121530463808970968),(1310,1085463728604979342),(1311,9187577558973266985127),(1312,120960843423901),(1314,616563661100750440629039333570),(1315,5050916748231932654311358126489729),(1316,1040450275608510671),(1317,1121528814205984976),(1318,1044962122311000233),(1319,12885426239),(1320,11806425149669825175577),(1321,12322906976431257542726),(1322,450396249506594822),(1323,1860035030454779926),(1324,1228815),(1325,1878060425422848074),(1326,8892357580805304344770),(1327,103370241644737440403423254),(1328,1508769654561849426),(1329,113812742193290),(1330,614087779804550414239657631808),(1331,114363102445743),(1332,69521130771167260804972683),(1333,69521130771167260872106184),(1334,9187564033879257505968),(1335,1121523315976626377),(1336,932356736584630410),(1337,1666466560019808338),(1338,1121528812259319953),(1339,576949579437753854169768378502),(1340,118761685901513),(1341,113813011087375),(1342,4381495706021261461097490666356870),(1343,9187577559522351972561),(1344,9187564043226247192749),(1345,8855446076609772716209),(1346,132506989699153),(1347,1049465169229701254),(1348,968379483135492160),(1349,118761685926041),(1350,132506990485703),(1351,1026942224498704541),(1352,932355636670365825),(1353,2332742055024220923773504356761679),(1354,648571678695759951),(1355,1026942225236975816),(1356,132506990485680),(1357,1040428282691272873),(1358,67707557569739948162424879),(1359,118761685942470),(1360,1085494518957547718),(1361,1085494518957662409),(1362,13651113095330338922551),(1363,614091105974070521880817033383),(1364,972895730301067417),(1365,68915929865478614002499726),(1366,5050916746116017313070079928500353),(1367,15200693613227263066160),(1368,1914087023150121030),(1369,14430118089),(1370,127008090284233),(1371,8486470663288824971398),(1372,7933036814229268979878),(1374,1067478468093370536),(1375,136902151168176),(1376,8560329705972183711912),(1377,100616455241874),(1378,15503646855),(1379,1121523315238314134),(1380,136905572950073),(1381,11806749443478283337776),(1382,8523422700980246069390),(1383,131954281291890),(1384,9187505488733838868674),(1385,111230326070596805665177648),(1386,70126220951343373106135234),(1387,136903694655641),(1389,136904768413877),(1390,1085493418170777729),(1391,54979474079787),(1392,123158188269674),(1393,911193692718559914615343013959),(1394,114363101438023),(1395,8265109701964690702432),(1396,1121523865061089449),(1397,1121520016703463627),(1398,2028466290842563422906634303979526),(1399,136904768422005),(1400,1044962122311327951),(1401,1010195646232350740450671951938),(1402,70126220951324129169359015),(1404,1121528264047395029),(1405,114363102445713),(1407,9187564044322335940742),(1409,112443752355270242096283730),(1410,9187582055974079889602),(1411,14564352146),(1412,8523373161384344993938),(1413,13826007118),(1414,113812742463626),(1415,13651113095330943262770),(1416,1121528814205796553),(1417,118207634554904),(1418,1040432681274695830),(1419,7158124910807975280774),(1420,13893132463),(1421,72846045570359781437407376),(1423,74962256293718159898493070),(1424,1040455773166624934),(1425,75264635363109004216041640),(1426,69823804979453883109982342),(1427,8486326528305781686406),(1429,125908511481958),(1430,3800479675433942835218),(1431,1080943079298834479),(1432,1324114368627269655),(1433,12618469225971206258775),(1434,15369437304),(1435,8855256889684113629238),(1436,8265069165717538734161),(1437,111225898279992691517685777),(1438,1878064824006098994),(1439,6125540270296251815459789973307426),(1440,564559297937638673671957897362),(1441,819754099772031039),(1442,91276814245717717129936913),(1443,8486326528305781686415),(1444,127008760782983),(1445,131957301805227),(1446,8412526042313250930856),(1447,98967590600762),(1448,864790096045736000),(1449,9150404794861318774800),(1450,864749957629435968),(1451,12886155328),(1452,8523413693231168536710),(1453,8486466149785069477952),(1454,12416573609),(1455,60148782329208219292532758),(1456,1253440),(1457,121510397894802),(1458,1117025214175502509),(1459,1253434),(1460,1253439),(1461,1491007),(1462,1121528813870055605),(1464,4361238061868040971532107659731082),(1466,1425471),(1467,1116978479696191577),(1469,569517405582648583514662027398),(1471,9150634525731381903510),(1472,1581114),(1473,7084360466806669983807),(1474,1585329197751697487),(1475,14429921343),(1476,12953501750),(1477,12214329402),(1478,13577312602188029632529),(1479,3763586176290870542342),(1480,968374534997622918),(1481,896302744545095595915898937393),(1482,7084360467906450227263),(1483,13355892871),(1485,14430036103),(1486,1049435481946030249),(1487,8486321992267675230262),(1488,7084369478404239851583),(1489,1008923428546789520),(1492,9003074067446503940253),(1493,26599578134329822517215302),(1494,1121528814205984944),(1495,72846193360509896266252482),(1496,134156593627341),(1498,69521204589671502350762184),(1499,131957033476281),(1500,13355929156955920621615),(1501,127008760971369),(1502,1013423729169260689),(1505,1121502422369714342),(1507,113812943519882),(1509,1914089222441812010),(1510,1117024664621293736),(1511,487301631484064890391735115939970007236679),(1512,1117015863091470423),(1515,16443400371),(1516,70428415436174596618125454),(1517,1080981022584717456),(1518,2353044272575195520487022754652223),(1519,7600923328665922953231),(1520,1117015867252736089),(1521,101167352152230),(1522,7896134288640320413774),(1524,8560298174177856389209),(1526,70428415467721786926940354),(1528,1008923974476578905),(1530,6457112607209724887118),(1531,932341891634380939),(1532,106115221545133),(1533,8855364996965891448886),(1534,1008925627905581208),(1535,824254949143756935),(1536,1040449723772100783),(1537,188431),(1538,1117015863360421977),(1539,13208386729564038815782),(1540,279807396055134078693114658850),(1541,12214329398),(1542,11437499272096421175318),(1543,128106460790951),(1545,58639691477378641496719494),(1546,75264635363083714307678375),(1549,113811735830675),(1550,927827294809759825),(1551,130303940485286),(1552,15906463915),(1554,98967590600810),(1555,8523413693231168536719),(1556,100953792367942524675424320),(1557,12282126478),(1559,69521130766659259036942470),(1560,15503769766),(1561,16175112368),(1562,69521130766646064897409158),(1565,927840490828922958),(1566,7158160955548516860042),(1567,118209782341771),(1568,113811735830666),(1569,284758551638698843234070356047),(1570,1121523862846480534),(1572,8412584591307564245134),(1573,8486430115490425069607),(1574,16644579448),(1575,15975159621799385645094),(1576,103371422682229364935557142),(1577,1121530463808970936),(1578,12618581870388051640342),(1579,8265136755452319170704),(1580,15975398314228970872870),(1581,1085491219751624797),(1582,15101247574),(1584,13726043988680449474610),(1585,96768768688143),(1586,13872496542763753201720),(1587,576511335140450366),(1589,75264672261099652355055810),(1590,1008923977161121878),(1592,58),(1594,1693423836756484184),(1596,1121528813870317752),(1597,15571148995),(1599,136903694917816),(1600,15975362285431414972430),(1603,13208332681419566997542),(1604,126456924520550),(1605,9150512902143969075257),(1607,1080962878159519856),(1608,111829881506892948957519927),(1609,49483661017160),(1610,1080925488857841736),(1611,14942272563558670942214),(1614,1026919682966642856),(1615,108203104088588605979025455),(1616,11437733490063571353655),(1617,136347495292971),(1618,136349911883873),(1619,131948911910955),(1620,1116978476005138519),(1621,109412029912708484048576559),(1622,128106058154153),(1623,98967590600794),(1624,8855473044873370263623),(1625,9150512885652569923662),(1626,1116976276981882938),(1627,136903694672053),(1630,8486186877131357364311),(1631,927820694115704847),(1633,6789212565475876470904),(1637,8892371093253386789040),(1638,9150593986187239162008),(1641,1040450275608486038),(1644,8412692695292820635790),(1645,69823878775441777262977166),(1650,8855401009271242760281),(1651,963853889651286074),(1652,963856092365594713),(1653,14429904911),(1654,8523422700980246069387),(1656,13892763783),(1657,9150512881256066572303),(1658,100949106403997718168084494),(1659,1540348726412509251),(1661,85765866774571)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2400952 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x18d4021809f0a65 0x1734581819105b2 0x184c30683870a96 0xdac26b849f0c1e) (w 0x27c0108614898f 0xb6423c83fb05de 0x18b42e885df0932 0x15e61b586310c66)) (q (w 0x16160e4833f0b69 0x21b42c28a41050d 0xa41338a910efe 0x1e0400186bb0392) (w 0xf7c1a48a6a8007 0x184e486867d0c1f 0x99c54880970006 0x27ca001c77f0052))) (q (q (w 0x17a4218ca670862 0xa404b82670e4a 0x1e0c00180330392 0x25f230ac5210efe) (w 0xa443682670692 0x18543bf8a910392 0x26425487288c63 0x29a40d981b905c6)) (q (w 0xa4436809714da 0xc0198a910392 0x1854290877f0f06 0x2b6c00746318c62) (w 0x26045ec8a31144a 0xc3c1718005007e 0xa430a8631067e 0x1dfc3c180030066)))) (q (q (q (w 0x25c3bf86130a42 0xe01482671522 0x243433e880b0c1d 0xa41338a91012e) (w 0x1612187c0030a56 0x7244e88a9110da 0x183e0148267061e 0x26942bc8ca7098d)) (q (w 0x1a0c3d4870b0066 0x2b3c21d8431102a 0x1f9440786ab102a 0x25c290860f0faa) (w 0x14ac01482d3076e 0x7241f480030a5e 0xc29785c9061e 0x28e1a480a28863))) (q (q (w 0x72418083e30862 0x1972218c30f1522 0xb6423c8b03013e 0x27e1b585cd128e) (w 0x27c30685390931 0xf94350892b0876 0xedc439837f0726 0x31b4187852b05a6)) (q (w 0x1e5c4fc88b9012e 0x724014886d0df2 0x14c420f87f11522 0xb8a001c4310006) (w 0x21b40018a690b0a 0xc3c2188725083e 0xa454881c9012e 0xfac1ca8a048007))))) (q (q (q (q (w 0x292c43684a9050e 0x2434392841f148e 0xa41338a910392 0x3cc2c040978006) (w 0x25c0e483e3013f 0xf9604f8096861f 0xd3c218c0f31161 0xa413381c913a2)) (q (w 0xe04b83e50006 0x4bc09986370c45 0x28a001c003026a 0xc3c04b8a910602) (w 0x42445840038006 0xd2c39240298006 0xc6a04bc003069a 0x1ae2678a8d00d6))) (q (q (w 0x22f2014c0290e49 0x82c2cb406b80d6 0x13bc525850d0436 0x1ac48688b70132) (w 0x5a40e181bf0066 0x146428b84cf0996 0x25c36b80030a42 0x1ae0148add0966)) (q (w 0x70c04c894d0a39 0x10dc4868a75099e 0xa4001809700d6 0x7a44cf83968147) (w 0xa1c284850d100e 0x12ac25485150132 0x243453a8aad0146 0x1b5c001806b086e)))) (q (q (q (w 0x1ae0148add012e 0x2b6c560862d0855 0x6fc26285cf0066 0xa246368a6d08f2) (w 0x12a404c883115a2 0x1b5c29084a10956 0xedc56e8441012e 0x29d449588b900d6)) (q (w 0x28e0148003121a 0x2b444f982831089 0x16920e1c6d71062 0xa404b890d0146) (w 0x28e00180fd00d6 0x21b40e4c0530631 0x2b7403585b90146 0xe00180970052))) (q (q (w 0xc3ba85310f71 0x128451785ce8053 0x10ec148855b1436 0x169c11f8c6080d7) (w 0x257431384a70c2e 0x13bc22d85f90c16 0xa439284b3121a 0x325c30c40978876)) (q (w 0x189c08a80a3894e 0x28a187c5f90c16 0x97414a830f1052 0xa439284b3012e) (w 0xe1c4c840a38876 0x18344a383f51606 0x14c43be430f8932 0xc3c1fd43e58fd6)))))) (q (q (q (q (q (w 0x150431e85af06d2 0x116c011828d01c2 0x177c413882908ba 0x126430686110c8a) (w 0x12a4265846f0146 0x1ac6368ad105ca 0x107c39283b70876 0xf9448684ef0d6a)) (q (w 0x22e4495802905b6 0x28e45b89f915c2 0x12a4568844115a9 0xc051847f1496) (w 0x1ad420f8725121a 0x2f7c29886788147 0x3860148003008e 0x148457088971171))) (q (q (w 0xc7c45b830f8052 0x22e21b4c0a3034a 0x2eb44fc892b0842 0xc7c0148725121a) (w 0x182c2ed88b687cb 0x22e416d83070b7a 0x1284570831f0052 0xd4c1e98c6d07ca)) (q (w 0x107c35a8369121a 0xf960518725076e 0x108628e85011135 0xda41f2835d05f6) (w 0x20ac392890d0006 0x28c164841f0d6a 0xa4428989f886d3 0x24ac1b58bab0512)))) (q (q (q (w 0xf4c636831f076e 0xd4c45c82db121a 0x1ad420f80a315c2 0xf9622080290e4a) (w 0x2621b4c36901c2 0x2eb40a587290366 0x262215c725121a 0x24340d981b90e52)) (q (w 0xbec21084c78e4a 0xda401983e506ba 0x1ad4051882b0592 0x14844868725083e) (w 0x27444c940a38006 0x15f21b4c0a30f4e 0x28c001878d13a2 0x10861f3866687cb))) (q (q (w 0x28a289c47f18f5 0x29439c4541886a 0x1cc414f45798d2a 0x160604f80a2853f) (w 0x144c3ca806b1911 0x27441b4800b0f22 0x10842a083b707ca 0x1ae051858107b2)) (q (w 0x18dc035840b0b69 0x1ae2a080a30b02 0x1ae03584310145 0xc3ba852f0f85) (w 0xabc0608b968147 0x10ec53043698586 0x1c921f2c36b0ce2 0x41436844218862))))) (q (q (q (q (w 0x146c26944318d56 0x14be386879089a7 0x150651d8bed0a11 0x288423f842b0cb5) (w 0x145428b8a8d175e 0xc4b7854109d2 0x2432215c06b075e 0x140c2694581813e)) (q (w 0x25bc48389ef175e 0x22dc27484eb00d6 0x150454583b1018a 0x108403580030e1a) (w 0x161662e8c6c89a7 0x1c3400185170a81 0x1104215459780d6 0xec4062806b0e1a))) (q (q (w 0x1ac1b585810b0a 0x24aa215c3630842 0x10ac333858187ce 0x22e44c5842b8842) (w 0x1ac419442b8856 0xd4c0704585921a 0x22dc57084e9112e 0x69426380330a12)) (q (w 0x161426584cd063e 0x2434210806b0a42 0x161645c86b5083e 0x14722e4cbb506ed) (w 0x1ac00185c909d2 0x10842c2847f0912 0xe2c2e445df921a 0x1614244847f0bbe)))) (q (q (q (w 0x2434210806b0006 0x209c14a8c968b0b 0x191431d845b1052 0x12644c8860d09ce) (w 0xdfc45b892b0876 0x122423f828713f2 0x1ad420f842108de 0x2b8416d890d09de)) (q (w 0x26442708508852b 0x24ac2efc2db0876 0xdda307c90d00d6 0x27ac2338287054a) (w 0xa54220860f13f2 0x161425084a915c2 0x2434215842100d6 0xa5645c86b5083e))) (q (q (w 0xda2152c5151475 0x225c2338ac109a6 0x22e40018ae10882 0xcc07081a5063e) (w 0x14440b380990366 0x2eb451d84eb08fe 0xa9452583530a42 0x24344f586b5052a)) (q (w 0xda620f842100d6 0x116c04b8a5b0bf1 0x19c414885ff05d6 0x11bc5f6807b18da) (w 0x1ac00184cb116e 0x22e416d86b50856 0xda44fc8ae10876 0x108448682950b02))))))) (q (q (q (q (q (q (w 0x1ec3388c6c812f 0x1ac001846f17da 0xc3a03dc9f90d6a 0x13a4019835901c2) (w 0x14240d284c70132 0x22dc03d84cd0e52 0x2434210806b0a42 0x10ac04b831f0d6a)) (q (w 0x16041b48ae11172 0x1ee210890d052a 0x13bc03586490a21 0x1ec245851f121a) (w 0x24341b484b300d6 0x11bc284407b8842 0x21f463684e11526 0x10ec03d83fd0b2e))) (q (q (w 0x10ac0358ae105b6 0x16041b489f91172 0x1ee210890d052a 0x116c148854118d9) (w 0x11bc270860d0c8a 0x10ec30789910932 0x1ec2508ae105b6 0xa542c0836913f2)) (q (w 0xc48686b51172 0x1ee215842100d6 0xb6c21d85dd07f5 0x2c3d387951912) (w 0x130c21b83fd117a 0x25e25084510912 0x12842ef82a50c39 0x1ec1f382a5012e)))) (q (q (q (w 0x26603584210856 0x10ac04b872d175d 0x11443ca83e7054a 0x26403d806b0842) (w 0xf9c15280970b06 0x1ac210842b00f6 0x2643d389848133 0xf9c152809708a2)) (q (w 0x1ac210842b00f6 0x1e541f287a6812f 0x114c5d787a30a5e 0x10dc18f850909c2) (w 0x108428b858307ce 0x1ac284807b00d6 0x292c22989ee8133 0x26451d8c7b01c3))) (q (q (w 0x1ec210806b0b06 0x10ec3d34099812e 0x1e8c297829112ca 0x11bc2708503120e) (w 0x22f428e429588fe 0x122422780f30bfa 0xf9c04b8099052a 0x1ac210842b00f6)) (q (w 0x28e203dc07b013e 0x5400b409798f6 0x110451940998022 0x28ec4f580e0813f) (w 0x15f419c843681c3 0xa4001878d0f7a 0x1ae035807b0146 0x22f421985191621))))) (q (q (q (q (w 0xa43de878d00d6 0x1ec05180030afa 0x110434e87c08007 0x25142cc85770eb6) (w 0x6940d98721048e 0x12ac1ac8bad0ce6 0x27ac00187751876 0x13ac04f847f18f6)) (q (w 0xa663c820b1476 0x2425480b70e01 0x292c26a8013001e 0x13ac0148a5d13da) (w 0x11fc63d809f08a6 0x2aba014ca3b13d6 0x1454284406b90aa 0x2b9424c407b8996))) (q (q (w 0x1954322860b08b6 0x10ec5a68b950cae 0x1314612858b106a 0x18dc00184a10956) (w 0x28e03d848b08de 0x4f43e78acb023d 0x195c2cc864508ba 0xc4c68b9510aa)) (q (w 0x24007801308de 0xa5641a843b16a2 0x191422d828914cd 0xc08f8ba10cae) (w 0xa5441a843b08de 0x3c00980090c7e 0x47e25986370916 0x47c1058b8300d5)))) (q (q (q (w 0xc0098b510b16 0x69403d848b0c6e 0x2a2a08fc0a3099e 0x143428e82330716) (w 0xb84449828709d2 0x49c02c831914d2 0x1ec24584890c6e 0x201a14ac0a3023e)) (q (w 0x285c5f187091346 0x1ac3aa42a5899e 0x2a5c18c804113c2 0x201c28e80b10762) (w 0x18dc10585030466 0x133c0d2848b0912 0x2c600185251186 0x8ce54f831301d5))) (q (q (w 0x27843b388df0e6d 0x270c05e8232861f 0x145c14382ff0636 0x18dc058850d09d2) (w 0x230c18780410912 0xa9442780330a4a 0x47c03d81b3052a 0xc05184cf034a)) (q (w 0x4f421d87508163 0x1a9a119c45f08b6 0x1fbc3c0874b1216 0x4f4119874c852b) (w 0xccc18d42a588be 0x1494461830f0082 0x694001884f0066 0x47c05884cf0366)))))) (q (q (q (q (q (w 0x201c51443138146 0x78426788710366 0x47c05880070626 0x4a2051c07b0146) (w 0xe5c50083750ca6 0x7a428c8a6d1062 0x12242548287098a 0x28c275850d0c6e)) (q (w 0x191415240b180f6 0xc6c32b82950512 0x2ae40e5871900a6 0x56c05884cf034a) (w 0xc40382d110e2 0x2b5c098848b08de 0x13ac286821b0abe 0x1d7a03dc07b0146))) (q (q (w 0xe9a051c76d083a 0x69c46f40b186d6 0x16c437286dd002e 0xa403d411f8006) (w 0x2a3c36c407b8dae 0x1b1a094c34514ba 0x114c63542958a92 0x99c53d811e854b)) (q (w 0x2c1328011002a 0xb464278032823f 0x245a883f3002d 0x2609380030026) (w 0x29fc09483fd0529 0xc7c001811f054a 0x157c4b78349069a 0x4a60028a62823f)))) (q (q (q (w 0x13240d08a87181e 0x18c58c82a50a12 0x2d3208fc11f05a2 0x140ae42958b7e) (w 0x2b0a0aecaff0062 0x2e42189c0070182 0xcce1718535125a 0xc4c19985bf001d)) (q (w 0x86c284851f02ba 0x22007c50d044a 0x16fc20b40098176 0x16402f80090dd6) (w 0x297414a8719001e 0xcfc1a28349069a 0x132446e851f12de 0x89410d820b0a12))) (q (q (w 0x217a004c11f0a1a 0x1c7c34c8247077e 0x1dcc3cc8b190a5e 0xc28682250012) (w 0x2608f8349063e 0x5c0ac820b07e5 0x543b98b190e3e 0x13ac152800b0022)) (q (w 0xd3408f851f0012 0x26014800300f6 0x1ed4007c0c50761 0x1b0203dc36306d6) (w 0x1e3428484891752 0x147c65b8c3b0956 0x13644a38656823f 0x10ec03d88e282bb))))) (q (q (q (q (w 0x1d6c3e087b7004a 0xc08f84e10f8a 0x1ee01480090f7e 0x13841b185410f69) (w 0x251c26c84df1922 0x1f140ec843b0cae 0x1e343ad87c10f6e 0x1cfc3ba82450f7e)) (q (w 0xc014800900f6 0x130442a861e8053 0x28e4161846680f7 0xa566458774823f) (w 0x13da199c1ad097d 0xce6292806b1276 0x19521a2c5d1074d 0x17dc2924359967a))) (q (q (w 0xdde2cc859286d3 0x14421cbc48309a1 0x9621f2c5090f92 0x18b429243e78452) (w 0x67c15a819c883b 0x107e19d842c856b 0x2172210c329085d 0x11bc421442b8b86)) (q (w 0x10b626784cb034a 0x159a1b4c2db06d1 0x89c47f4433989e 0xbd617a8314844f) (w 0x64c0ca82ab165d 0xc5651687808557 0xee61dc83bb0b5d 0x282a244c42b0ce1)))) (q (q (q (w 0xb62245c5990c82 0x131e1df842f11d2 0xa44204c40910b9 0xd961b283a089a7) (w 0x13de198833711e5 0x246a2a0cabf0055 0x107424f457d9692 0x1dbc1078754883b)) (q (w 0x132401f819e8b03 0x3143478af1136e 0x12ac498458580ae 0x6a40c6458b8256) (w 0x224c4dc8a76831b 0x4c40318c41000a 0x1db405284c68b2f 0x131e3af87610d26))) (q (q (w 0x1e922dfc2c906c1 0x177612f82630932 0x2d7a2efc16f1205 0x6cc20b45f7863e) (w 0x17e64a384d8882f 0x1ed20aec43b02b9 0x1f143e087bf10a6 0x249c3f745fd8f6e)) (q (w 0x183e1df865e8bff 0x2be2058c2910161 0xb8a2f4c8cb0bd2 0x297c3bb46118816) (w 0x185658787e28c27 0x91c52746198fce 0x19fc26986748c47 0xc6c21a89388c63)))))))) (q (q (q (q (q (q (q (w 0x18d626086d0886b 0x18fe001862310b9 0x1862324cce50fe5 0xdea26dc4db06d6) (w 0x1866583850d071a 0x1fca32dc3e318fd 0x2afa32ec9831672 0x57c5f14667835e)) (q (w 0x19f619683088ceb 0x2d640028b4912d5 0x144c3d5469d82a2 0x24dc4f783ec8d6b) (w 0x314c63c8a070726 0x25d412c46d99866 0x1c0607b86228dd7 0x54420c89ad0921))) (q (q (w 0x11c439389888e13 0x1c7e4e885108e2b 0x4e40ff87150ede 0xb840d18a770ebe) (w 0x1d9c29a843b007e 0x30404d876b0e12 0x1d940318b19187a 0x31425d80b30d26)) (q (w 0x1104012876d0ed2 0x16e462d80a28e13 0x299c32c82d30512 0x12ec3848349137e) (w 0x30f4062809b004a 0x3fc0318b1911de 0x21d2051cb7516d6 0xe4e28589f30726)))) (q (q (q (w 0x29dc0ff808b0a22 0x148401f81a31236 0x2c6461e80c50182 0x17dc4df470980c6) (w 0x339c384852113ca 0x2cc3b287610976 0x2dac012809b018a 0x2dd447780a316ea)) (q (w 0x311458a85968bef 0x165c1c98a188e13 0x1449a80631632 0xe4e01582211882) (w 0x26bc4ef882f0ac9 0x246c0a8803f0eba 0x1c2406280b30726 0x88449a8c410bc2))) (q (q (w 0x28c2fb89330056 0x2dd40318b6b0a42 0x1d7403781a08147 0x244a1c9c91b02a2) (w 0x1f2c3f787f31072 0x2aac3948be10116 0x1964144827f07f2 0x1bc09c84b114ce)) (q (w 0x23c40d18a2b0362 0xe4c29a803f05c2 0x2cc61e80ef01fa 0x148404d80c1018a) (w 0x23bc03181b71632 0x1d6c5b58b750146 0xeac4f940a3804a 0x79c5fc8cc2836f))))) (q (q (q (q (w 0x81c10289c10292 0xe4e015822109de 0x30ea258c6670055 0x8840a48c1509d6) (w 0x1232258c4b10056 0x27d428582cd1862 0x6d45a089af03ce 0x21c3c68221126a)) (q (w 0x12c412c802b1786 0x79e1c9802b0442 0x5265a68149144d 0x4743ae80ff0ac9) (w 0x68c21a802f054e 0x1234490806301b2 0x21c4d78adb059a 0xac1108bc317c6))) (q (q (w 0x6642758c4881b3 0x88449a80d9182a 0x15040da81bb0056 0xc7206cc39303ce) (w 0xc6a0f3c26504ce 0x18d2179c31d05e6 0x20b21c9c8550c3e 0x36401980ff02aa)) (q (w 0x20404a40d98146 0x13ac30281ef072a 0x241429688a48103 0x329206cc0d9012b) (w 0x36c015843581e2 0x3fc06c80f10d8e 0x12c6074820481b3 0x1ddc3c388530ef1)))) (q (q (q (w 0x1e1a290c7830f02 0xc3c1878102ba 0x17406080ea82bb 0xc0456880088a83) (w 0x15962288abc8013 0x13c22cbc1a9194d 0x36c01444f187a2 0x86610c84648053)) (q (w 0x107a232c24d0a75 0x14b4210441f8a5a 0x14ee386872a8843 0x160a036c52900d9) (w 0x14b44de458387c6 0x38628980e08bc3 0x27220c6c2470319 0x1c3451045f78c6e))) (q (q (w 0x29a436b82b28c6b 0x18de3868bec8567 0x218a333cbdd0145 0x31ec08f4709949e) (w 0x1c560018a64823f 0x2732390c1371555 0x18c61a472584d2 0x139629384e48e4f)) (q (w 0x5721b7c26106dd 0x14c4147415d949e 0x14c60018704851f 0xd2040c2290101) (w 0x91c4fb40358166 0x10b6295842c8e0b 0x6da0e4c34b0391 0x13bc03641b7805e)))))) (q (q (q (q (q (w 0x14ae293893c80db 0x11d2384c0030e11 0x86c2b14475849a 0x1ca629689708ac7) (w 0x27c21efc27707bd 0x293c298472b817e 0x69447880328a63 0x14ea396c2550b26)) (q (w 0x2d24153800519b6 0xc6229dcb251642 0x20b2145c82f0516 0x1fdc01587518a52) (w 0xae07f802b086a 0x4b401582210ce9 0x330c2fd8202886b 0xac11084ef166a))) (q (q (w 0x1e4655f802a8ceb 0x2f8a3dac0470d05 0x30c23e2c02b0442 0x4b4302856313ea) (w 0x88410380d90602 0x2fe40ac40d98056 0x88421a85630cea 0x36433a47c98056)) (q (w 0x2d1206ccbf902a2 0x36233ac679103e 0x1f2421a802b0442 0x3ec0e640d98f22) (w 0x4e42ef41cd81b2 0x940e687c50fe2 0x36438c81550ec2 0x1e440d280ff012a)))) (q (q (q (w 0x36621585f0812b 0xae04a80db0055 0x247a04ac1a70cf1 0x5561ac895d09b6) (w 0x73634982130edd 0x88652681691535 0x1cda21ac1ad0671 0x4f421944db8b02)) (q (w 0x2172219c6a70d22 0x189a2c0c9191156 0x32cc0e245df82de 0x1efc3e1869b0f8e) (w 0x105e0dc8416838b 0x1d722f8c2910741 0x235c1d347918692 0x2d5c2bc47c583f6))) (q (q (w 0x1ddc1b587c50af3 0x303c21f815b15e2 0x260414481390062 0x293c031831d0346) (w 0x1e1c39c81d90ef2 0x1e1e65887c2887f 0xbf21f3c1bb07cd 0x12ea17ec3911056)) (q (w 0x2943534391931e 0x12ee2f883a30e96 0x1f163c283290ee9 0x1daa3e4c0ef0cd5) (w 0xb3c06f47cb8652 0x1f3e28c84ca859f 0xe9a27ec36b09f9 0x201e1b58479019a))))) (q (q (q (q (w 0x207616584c90919 0x74a40fc5030a39 0x113c09b835101fe 0x181432d843702d2) (w 0x11fc2278711103e 0xc1c94137890a 0xd462af83e508de 0x20742818c010d39)) (q (w 0x199c3b343938256 0x943b4875f0eda 0x1ac2e08c288ccf 0x199e1c886670a4a) (w 0x227c10585c9148a 0x3e41a883930a22 0x69400181cf01e6 0xc7c22084e10256))) (q (q (w 0xa04276827b00de 0x10dc19e81310a3a 0x2f3219ec0ff0302 0x4cc09582cb160a) (w 0x1cd421f875486a3 0xc18080a301f2 0xc2b385a10727 0x21bc560830d035e)) (q (w 0x5f4099812b034a 0xd442c1827d0882 0xc04051851d067a 0x60421b806f17b6) (w 0xe4c1418a24861b 0xc2b385a100c6 0x160c0be81a5035e 0x28c28e833d06a2)))) (q (q (q (w 0x10dc0378bdb0602 0x1b320bec30d0302 0x42c36886d509ca 0x694186817d039e) (w 0xcf41a88583063e 0x2f6c18080a30a3a 0x5f60c0843700de 0x1e0c3a6897b102d)) (q (w 0x1c7c12b8170835f 0x4ac098817d09da 0x10dc19e83510266 0x199a0b8c1810a3a) (w 0x232c38f8ab30416 0x4cc09884ed050e 0x5f6001831f09c2 0x1e143c089110f11))) (q (q (w 0xc42a864100d6 0x1e0425c87888507 0x205a186c0030f0a 0x11cc38987b11812) (w 0x130425f844708e2 0x206c10984308727 0x150c2518af2887f 0x1e84381880d1026)) (q (w 0x130425f8393088e 0x24ec141830d087e 0x160c18080a30a4a 0x227c0be837f17b6) (w 0x5c40158003039e 0x13840d2833d06a2 0x1bc18f84410a3a 0x2f7a0b8c181086e))))))) (q (q (q (q (q (q (w 0x8e40ac830f0e6a 0x159c2d0854b01f2 0xc441812b0262 0x314071417d8e32) (w 0x160c0be80971582 0x6cc0e083550692 0x6940b88baf0992 0x1474099812b0262)) (q (w 0x60421b806f0882 0x10ec00188e282e3 0x31ec28887a304ae 0x12c4068417d8f4e) (w 0x140c490835f03ce 0x940be881d0992 0x14bc27680ab06d6 0x9dc3ca87af0eb2))) (q (q (w 0x5c413a8279002a 0x1474270843700de 0x2ae0c0812b0262 0x4cc143840f0d7d) (w 0x121405584070816 0x1234621802882e3 0x1ebc3d3852f0f46 0x5f623782750f2a)) (q (w 0x1b320c0c8310d81 0x103c0c041c18876 0x1b320c0c0ab0816 0x11bc20781811886) (w 0x5f445e82c7103a 0x2ac09583fd02e2 0x2ac20786cf0266 0x103c36980ab132e)))) (q (q (q (w 0x2a7c1c841818156 0x5f445e82c70302 0xff4099812b02e2 0x2ac41980ab080e) (w 0xc035877882e3 0x95c07c89d482fb 0xcb4186418182e2 0x73e3c2866d0eea)) (q (w 0x73c39a803508c5 0x168449d80fd01f2 0xb1c3e785670a4a 0x2a7c5598ab514f2) (w 0x22f40c0812b034a 0x3fc00181330e1a 0x4c4055840702e2 0x14942e0830a806b))) (q (q (w 0x60616d83068157 0xa440e7c43b1459 0x103c365864e84af 0x1d943ac88bc84f3) (w 0xcf60b787c08507 0x9ca1a8c3c10915 0x8343bc435585ca 0x18b424c435f8d3e)) (q (w 0x1de43c182db0a4a 0xcb419944078006 0x2054429880e8667 0x10fe3ea88190fca) (w 0x22ec18d803d0c95 0x2f3c22d44b190e2 0x1adc01586ba8973 0x217a25fc2110426))))) (q (q (q (q (w 0x12fc3444583983a 0x75e05381d6897f 0x193e3b4843b0ecd 0x217a333cb9f0e99) (w 0xc409446bf877a 0x4a603181a3144a 0xc2a386c16f08c9 0x2d6c05547118b86)) (q (w 0x1e0c16d8a4f0006 0x57c31740ab8ef2 0x276a0afc8d3175a 0x172a1a5c34b0692) (w 0x293c05a8695079a 0x2a9c0d0476d8f12 0x1f56195885e8f5f 0x1f3240cc0c119e1))) (q (q (w 0x11143ee880508f6 0x55432a447b8896 0x19fc429868082ab 0x20764d2806a8f9b) (w 0x2ffa40fc2ed10f5 0x9c4b44823800e 0xc040518566804f 0x2672413c02b0006)) (q (w 0x20f43c2482f94ba 0x182419c77b0cda 0xb8416f4061800a 0x24d41d78725071a) (w 0x6a403542df8022 0x188c19c85ca8e4b 0x1242311c1a904a2 0x159a0b5c46902d6)))) (q (q (q (w 0x3fc00148358e0a 0x17ec26a88d29087 0x2cac179828689ab 0xbc5614845854e) (w 0x11046188b59000e 0x218e65e87ee909f 0xc0434e8b871801 0x181c5ac48718146)) (q (w 0x181e051830108da 0x2662438c44110e1 0x20dc38c4873863e 0x21d65c3854c906f) (w 0x1c1a2ddc5bb1675 0x21ee08a81190c4e 0xd1a120c0250481 0x3bc369487d992e))) (q (q (w 0xffc20088649107 0xffc19285ae90cb 0xc841e2884910be 0xf1244bc85d1156) (w 0xbc62a4885f05e2 0x16ac42483ff0fcd 0xbc41988337078a 0x1eb43878543068e)) (q (w 0x1a140018241100a 0xf342cf42419336 0x90435642f18426 0x26cc3fa42419106) (w 0x3b436942418482 0x28f458d42418482 0x4ac5ce43318342 0x167e1128204878b)))))) (q (q (q (q (q (w 0x1a164f6847f023d 0x298a356c1e511c9 0x2f1a369c31d007e 0x1c3e48a8535007e) (w 0x13440d08c0f0635 0x5c42d681368f5b 0xdc445983d90636 0x4de22082a715e2)) (q (w 0x1f9e13d84a90bed 0x1e0c3ba8b550615 0xac38d88e10512 0xc29285c100c6) (w 0x1c6c2208041149e 0x27d465b47f58056 0xedc4d7480591c2 0x201459087770812))) (q (q (w 0x23841448a4f0006 0xac38d81510882 0x224c5ac47778136 0x1ddc24884c9137e) (w 0x14006803f1586 0x1fd40d0896b193a 0x227c0a8877f0832 0x1dde015871b0882)) (q (w 0x5e409380af13a9 0x15c48d40af8056 0x17ac015871b0eee 0x1dcc24881b316a2) (w 0x15f41108151033a 0xac38d87770882 0x16ee2dd867c824f 0x16c02687750cda)))) (q (q (q (w 0x13bc45080bb0dca 0x115400181f1024e 0x2384144889f08de 0x246c02084410afa) (w 0x5443bb819d034a 0x1dd2026c02b0e36 0x1e1433685bb00c6 0x7945a884170362)) (q (w 0x6940268b1511ca 0x246c0ce82210082 0x238423782890eee 0x1dfc0018441113e) (w 0x136015871b02a2 0x13ea02dc9db1115 0x219c6038903096e 0x10ec20e82e90a4a))) (q (q (w 0x219c3328a2c824f 0x232c05185270a4a 0xf4435286990d36 0xf7a0d8c3d90d5e) (w 0x67401941e58d4a 0xae41c981a5030e 0x1174516816d0272 0x187c43384b9083a)) (q (w 0x215429284e305a6 0x149c238886b0362 0x90421d81e50d56 0xedc1cc86a30d4e) (w 0xb941ec86af07ae 0x1a6434d80a31396 0x1a520c3c6a90d4a 0xac0198003106a))))) (q (q (q (q (w 0x3440cc80bf034a 0xdc4590868d1996 0x28c1ec8441078e 0x22ec66d804105c2) (w 0x1a6c1e888cb030e 0x2fe35286991396 0x1a22068c0250d25 0x294a0c3c65f0212)) (q (w 0x21bc29282890b82 0x6c62598527065a 0x280a085c10b0d11 0x27bc25484cb08de) (w 0x1aac0d8818683cb 0x11042ce864103ca 0x1abc1e889cb076e 0x1a7c34980d107b2))) (q (q (w 0x1a6445e86a9017e 0x42c00183d70d4a 0x34615384b0817f 0x1a22085c42b14a5) (w 0x1004479418781e6 0x6a438641b187fe 0x8862e2830883cb 0x1fa21c9c529085d)) (q (w 0xe9c1b5869f0782 0x20f433043a5874a 0x1a840528c54878f 0xf5e1e386d087a3) (w 0x27220bc8d10ab1 0x36c626442b873e 0x1c8a258c7510006 0x2f5c1d844fb8512)))) (q (q (q (w 0x14a61a483188a4f 0x25ca2acc4411581 0xac098812b055a 0xb1c41742ad81b6) (w 0xa13ec48f04fa 0x1b1a163c8430962 0x123e07886d10a5a 0xa258caf508d1)) (q (w 0xc07f82c7091e 0xb1e11486048007 0xa82247c05101d5 0xc03d42a18816) (w 0xc5618a878480f7 0x1f0a205c5470ddd 0xc12a452d8f6a 0x10be001842e84ab))) (q (q (w 0x13e227fc00309fd 0xc25e44f98006 0x130600184c0897b 0x21222a3c0031411) (w 0xc2f6457d8006 0x17ae001884a8b77 0x216a2f6c00310a9 0xc2b346658006)) (q (w 0x195e00186568acf 0x217232ac0030ca9 0xc29246a38006 0x1abe00189fa8a4b) (w 0x1672328c0030ca1 0xc138459d8006 0x1b96001885e84e3 0x21a238dc00311a9))))))))) (q (q (q (q (q (q (q (q (w 0xc47147238006 0x1dde0018b3a8ea3 0x215a2a4c0030a91 0xc2b4477f8006) (w 0x1ed600189028ad3 0x31d23fac00318cd 0xc4a248058006 0x20d600188de905f)) (q (w 0x253a421c00310f1 0xc1f948498006 0x496001812487e7 0x11d2045c0030115) (w 0xc39a44758006 0xc8600183208e6b 0x1c12035c00300d5 0xc18747058006))) (q (q (w 0x131e00184c6861f 0x134a19cc0030671 0xc20e44d38006 0xda60018368883b) (w 0x12222f7c0030bdd 0xc20444898006 0x18c600186308813 0xd62396c0030e59)) (q (w 0xc06c43598006 0x160e001858281b3 0x10d22c0c0030b01 0xc21944358006) (w 0xcce00183328867 0x6ba27ec00309f9 0xc17841af8006 0x1c96001872485e3)))) (q (q (q (w 0x188a40ec0031039 0xc0aa46238006 0x212e001889682ab 0x1afa3eac0030fa9) (w 0xc09346bf8006 0xe001810a824f 0xda085cb530cd9 0x1c06f816301ea)) (q (w 0xde0fe80870106 0x1f943f1816f0319 0x33643e040878ebe 0x1ec24a80410606) (w 0x6a40c68193097a 0xa2429288c31276 0x2e41f0852681bf 0x2e611288eb0496))) (q (q (w 0x78401b8083059d 0xde1128cb70a22 0xd7428182f90a39 0x12ac2678a99099a) (w 0x20e45c641638366 0xa4439187f083fb 0x4e45b880250722 0x81c10087ef0ec2)) (q (w 0x23240318b150482 0x15c37d80bb030a 0x58c3f9424b80ba 0x19e43bd806b035a) (w 0x4c3b080250416 0x18c12582230436 0xac3f68c2b00a2 0x92e0318acc82c7))))) (q (q (q (q (w 0x293a167c8b50cad 0x10ec3134245848a 0xc0e16781fa85f3 0x1cbc47d88f90235) (w 0x16dc01f88f08237 0x1aa24ac063136e 0x7e2293c6e9034a 0x26c2938139059e)) (q (w 0xd82293c24511f2 0x1614559806f026e 0x33b453382f3092a 0x1422a8b2b054e) (w 0x1aa09bc057001a 0x76418143618e62 0x91404d80b50d26 0x11a4106813901d6))) (q (q (w 0xc0e12880570a4e 0x18140d08625033d 0x1ca403d83b7034a 0x1a6409b869b0652) (w 0x54c34680570d4a 0x11fc35580b5017a 0x61c18186a108de 0x82c106829f0d1a)) (q (w 0x94405a80bd02a6 0x17aa02bc0c5110e 0x15c29386e103b2 0x94405e809b02a6) (w 0xa1a02bc0c5110e 0x2a3c04981ed1762 0x61e0a8884e82a7 0x67e292843b1795)))) (q (q (q (w 0x7b605187bf0f82 0x18b41b4857b0935 0x224c5c542518a4a 0x18342e680b10722) (w 0xec47c86270136 0x5dc3af87670c9e 0x940bf816d02f2 0x7b40b684a104a2)) (q (w 0x18d2128c4a102da 0x24a405843038b92 0x5e40bb83910fc6 0x9435185d102fe) (w 0x3c43c145278ed2 0x3034106857b8d9e 0x30fc05a874d0d52 0x163429386430136))) (q (q (w 0x1400680250ace 0x20340bc81770ed2 0x5b425081ed04a2 0x15c3a641ed82fe) (w 0x94622088f9187e 0x159426289af0ad5 0x10640d08ac30756 0x11040a8889f11c2)) (q (w 0x5fc0bb803b001a 0x5dc12881ec8a4f 0x35c0f7425182fe 0x189447c854d01aa) (w 0x9440c38b5903c6 0x1e9c0f6844108a2 0x5dc28a800d000a 0x3c436740d582fe)))))) (q (q (q (q (q (w 0x5e406a857a81af 0x21d447c40d582fe 0x1d541b488ff044e 0x96a0c3c75b0ebe) (w 0x7a407386b7059e 0x5fc0bb88ff0416 0x1dd20f4c0250a32 0x940f4877906d2)) (q (w 0x114409c8625030e 0x4406a816d0942 0x6140f6804d001a 0x11a20c3c17f02ee) (w 0x96a0f4cc1f098a 0x1fa43a1858d041e 0x39a0f7c3690ace 0x7bc36040938126))) (q (q (w 0x1d6c1b4875e844f 0x2a8c3bf839084a3 0x39c04781530d36 0x7bc113873f0f8e) (w 0x12840c3888704a2 0x4e428c80d502da 0x11040f4862502a2 0x440bf817708a2)) (q (w 0x47a047c00d03da 0x11fc5038a3b15a2 0x12a40f48197011e 0x440f6844108a2) (w 0x23e28a817f02ee 0x7ea0a9c3ab11f1 0x1cfa0c3c1d91252 0x61c0f4c74306d2)))) (q (q (q (w 0x61e12885670b1a 0x65c0c386eb0abd 0x1284228813902a2 0x5dc06a81ed02da) (w 0x3dc040418782fe 0x2062af88f901e2 0x2d642368153058d 0x52c2b28005030e)) (q (w 0x5fc0bb81ed0882 0xda4035877482a7 0x1434105806b0ef2 0x2040a988f90756) (w 0x2d640d2852703c6 0x15940c38c1f08da 0x11040b684a10296 0x5dc00280d503da))) (q (q (w 0x206006851502fe 0x54e3db81ef0ef1 0xda439f829504b5 0x96c0f4415382a6) (w 0x16340a982590416 0x9620a9c2510ace 0xabc0a9855f170e 0x21bc09c8151032e)) (q (w 0x2d2c13d8081163e 0x5b42508451011e 0x1406a81ed0882 0x2060bf81770076) (w 0x23e407b887504b1 0x27d447c408f8abe 0x5b425081530a12 0x4e4233851501aa))))) (q (q (q (q (w 0x227c2348197011e 0x5fc0bb844103da 0x5fc0bc808108de 0x235c23c40818482) (w 0x1aec0ec83bd112a 0x1b5435c86b70d8e 0x174c62c84c6811f 0xfac10584790d6e)) (q (w 0x23c0148c53076e 0x18941c880930d8a 0x90418089b702a2 0x3425485150a32) (w 0x44228828b0f22 0xec18e8289063e 0x4e4261822d1842 0x2043ae85ad0dd2))) (q (q (w 0x23e0bf817702f2 0x35636787230d99 0xf34069c41701a5 0x1d343f886a903f2) (w 0x34c0fc4153902e 0x1c8c3a586a71076 0xec414f809b02a6 0x2341ca838f0122)) (q (w 0x35404980e70292 0x4e404785350012 0x16b4144822d0dd2 0x1e4418e828b0986) (w 0x14008803b0eba 0x12a40bc81771842 0x5fc22882410a32 0xee04083010146)))) (q (q (q (w 0xec5a582fb1199 0x19da01dc17f0102 0x11c43f0408d81f6 0x6940da84c10922) (w 0x43433b833b144e 0x24ec3f2844117f2 0x1d7c01287e90a4a 0x12446568468811f)) (q (w 0x24609c84411296 0xcc047810f0fb5 0x4e434f87790122 0x7ec1058211041e) (w 0x16343a181d90bd6 0x9412087e90ace 0x138c649408f8ebe 0x80c0ea86150123))) (q (q (w 0x82c0be40938482 0x130415c81390126 0x11c42518a2d180e 0x15ac3f08ad30876) (w 0x1f8c22081a513b2 0x1494433893b0fca 0x9043f4865512ba 0x24e015875f004a)) (q (w 0x7fc37480af0339 0x1ba460940af86ae 0x1f842388c070272 0x24c1ab80af0baa) (w 0x219c3f287e30f2a 0x9412087e90a4a 0x24e04d808f0ebe 0x12443f0843b115d))))))) (q (q (q (q (q (q (w 0x2f8c101812d03aa 0x25743ee87930882 0x1de404381390caa 0x1c6404d808f0056) (w 0x159c2a587e30126 0x2be3af80250482 0x128c51682b90121 0x2b4c21d84e518ca)) (q (w 0x2bc105816b0fc2 0x1c6404381a90272 0x23c01587790126 0x1f943f184410136) (w 0x219c49d85670a96 0x1fa432b883f0a4a 0x2463af80250482 0xe7426f89d3011d))) (q (q (w 0xa241d983910736 0x10ec2958a2d076e 0x1f8c220816b0fc2 0x257429288670fca) (w 0x9412087e90caa 0x24e10580910ebe 0x1f84057c471180d 0x1de404380330ad6)) (q (w 0x58412d87430056 0x110410580930272 0x16342a587e50fc6 0x1fa429288670ace) (w 0x24e3af80250482 0x5443bc80870e31 0x1a7a043c1390056 0x2254108877901ee)))) (q (q (q (w 0x1d0c0ec80d384b6 0x4e405787e1010e 0x16342a587e50fc6 0x1fa429288670ace) (w 0x4363af80250482 0x1fa42b3858d01a5 0x81c3a181d9004a 0x9040498091021a)) (q (w 0x81c04789e90ebe 0x1e4c0488093021a 0x164a047c7dd0dea 0x6ac04640918b42) (w 0x2443bc8c031116 0x23601285670a96 0x11543ee86f5171d 0x96c0fb801f011a))) (q (q (w 0x16340ec87e50fc6 0x1d7c01282410ace 0x2a3c1e387da811b 0x14741db8485117a) (w 0x32bc27582c70a16 0x1f7c5fc82590376 0x246220814b0f2a 0x24e1af80ed0d89)) (q (w 0x24425085150bdd 0x24ec35188ab0126 0x82c3af80250a4a 0x1c6460189608123) (w 0x152c3f181f30122 0x2463af80250ace 0xe9c0778891197d 0x14f4299807d0d8a))))) (q (q (q (q (w 0x17443ee86f50f26 0x1f614480250d46 0x6940d482590ef1 0x152c09d807d1116) (w 0x159c2c681fb0416 0x4072407d804a 0x14f42ae856d028a 0x7ec09c846d00fa)) (q (w 0x110422a808d0122 0x1f943f187dd0dea 0x159c2c681d9011e 0x63af80250482) (w 0xcc03ec1690789 0x11bc1668c9f091a 0x23c3f1850b0a1a 0x1854270852510ce))) (q (q (w 0x25740ec80010fc2 0x9043af80250caa 0x116c1cf8390811b 0x24604d846f12be) (w 0xa241cf83b50721 0x171a049c09b06c6 0xe441b98ad106aa 0x19dc41e87da81a7)) (q (w 0x29434f80f507d2 0x24c22d847301a6 0x2d740488509076e 0x7dc4a580790066) (w 0xe0c046820b04b6 0x10ec30a84df09c2 0x219c4ae80010fc2 0x149432a858d1156)))) (q (q (q (w 0x7c40ec85670d46 0x1f743c987df0482 0x943f287e30f2a 0x87a000c08f0ebe) (w 0x10ec27787dd0dea 0x952046c7e30482 0x94292862d1726 0x24e059859e8123)) (q (w 0xb941c883670b55 0xe02069c71f07b2 0x1f6c47e86e505d6 0x13843a8834701a6) (w 0x82c288850b076e 0x11bc239808d0122 0x1f7437a87930fbe 0x1de404787e50f2a))) (q (q (w 0x10ec00087430056 0x25742ce85990fc6 0x1d7c01282410caa 0x2460968562811b) (w 0x2f8c10587250add 0x116c09c80230122 0x1494433808d180e 0x1bd412084550876)) (q (w 0x943f287e30fba 0xac3bc808f0ebe 0x1b12046c0010e86 0x6940198c1f1752) (w 0x943ca806b0e4a 0x11a430185030ebe 0x32bc10587790fca 0x2343f084190436)))))) (q (q (q (q (q (w 0x43a1802b0882 0xddc38c40d3811e 0x34c04381510aee 0xac3bc87e50416) (w 0x2343f080010e86 0x396461852481a7 0x1d0c3af8025010e 0x43604687e10002)) (q (w 0xedc1d584090721 0x2f8c144809b135e 0x34c086846d040e 0x43a1808d0fc2) (w 0x11043af8025011e 0x174430386a28003 0x1104236828908f2 0x41c88241076e))) (q (q (w 0x2d3c1f3866a811b 0xb6c5d58bf9065a 0x157c41b87690ed6 0x23435180250146) (w 0x121c14484790ba2 0xedc220846908da 0x904000839106d6 0xb3403e848c811b)) (q (w 0x18cc2e88a1a80fb 0x193c3a884d70146 0x199a047c36b0ece 0x943a8815503b2) (w 0x1384275808f17c6 0x17fa047c24106d6 0x22ac25d83e90842 0xedc35185d106d6)))) (q (q (q (w 0x1ec020895081a7 0x3ec3e6410d861e 0x4340d481ab0a42 0x76421f80d30bfa) (w 0x152c32b89470cce 0x174423c82890ace 0xedc12080010d46 0x2cb460340d38722)) (q (w 0x137c3a6874b03ba 0x19141b580d31922 0x435185d119ee 0x195c4a3847b076e) (w 0x1cda069c2410722 0x43e3b48767193e 0x20dc32b864501a6 0x123438c812d17c6))) (q (q (w 0x142c23782cd00fa 0xedc000808d011e 0x10ca046c2410722 0x82c0ec80a501ba) (w 0x90435185d10746 0x2cb2047c719076e 0x1d2c603885303ba 0xdac087808f0e9a)) (q (w 0x1a8c2e88cf70c8a 0x251c23d83b70002 0x1c6412083910cae 0x2ee422b812681a7) (w 0x1b6c3a586670d66 0x1494316808f0e9a 0x67a047c7190482 0x4f40538a55024e))))) (q (q (q (q (w 0x1da436f87670e6e 0x33dc38c80d3011e 0x8432b894708f6 0x1a8c2e883a308f2) (w 0xedc120800106d6 0x23bc3ad408f8722 0xe8c04d87670ca2 0x37435340d386d6)) (q (w 0x3244052825b08b2 0x195c4a388b50416 0x1a8c2e883a308f2 0xe441db824106d6) (w 0x229c3698128828b 0x1d2c328873f030a 0x1a8c2e884790512 0x23c06981450482))) (q (q (w 0xedc00086a30ba2 0x952047c2410722 0x25ac028867f035a 0x34e04d8ac3001a) (w 0x10ec32888ef0f81 0x8240ea84df01a6 0x9041b583a30136 0x34c392871881a7)) (q (w 0x8240ea843f0a42 0xe8c04d808f0056 0x159c2e889470b42 0xdac1db86a30cae) (w 0x11a410580010722 0x904220808d176e 0x173c25a8ab0811f 0xb6c2f882911756)))) (q (q (q (w 0x1dac3b3864f0ab6 0x23c01280a30ed2 0xdac0468bb708d2 0x412084410722) (w 0x2194372408d876e 0x3ec3c0408f91fa 0x1fbc41e867f011e 0x1c0c3fc87a1101e)) (q (w 0x22ac1ec83b70002 0x34e0468b870d46 0xedc07d80f1078d 0x5165c386a31156) (w 0x230404d848f0cd9 0x1d540ec8c0d107a 0xedc12081450e72 0x22d435188ab0416))) (q (q (w 0x19b20a2cb870cae 0xb1441e8ab71422 0x5140158313018a 0x2e1c35188ab076e) (w 0x14741fe857c828b 0x8a464784af02a7 0x5140508785045e 0x14141e983dd076e)) (q (w 0x286069808d170e 0x1cbc4dd886d16f5 0x230404d851d06c6 0x76460684af09be) (w 0x8bc11487450b12 0x1dec2ff82870056 0x2843cc87ed0ec2 0xf4c1ec83dd0482)))))))) (q (q (q (q (q (q (w 0x251c45a85050416 0x34c0468b870cae 0x5162578ba88143 0x88c38c81e50e89) (w 0x5a63f8876116ba 0x158c3a281d9043d 0x1b1c0a281690b12 0x1be43f585ff050e)) (q (w 0x1e643f687610fe6 0x195c4a384ef0482 0x20520a2c5670a96 0x1c64392876b1956) (w 0xff428e84a1183e 0x514035857d034a 0x149431680d30142 0xf641ee83b70482))) (q (q (w 0x2e1c282820b07a6 0x7640ae40a1811a 0x327c39c40d38e72 0x1e84047880e828b) (w 0x23a0aec7030ff2 0x1b4435886c90d7a 0x5ae31c8c6082d3 0x2c8a0bbc09117c5)) (q (w 0x23a096c12d09d6 0x20f433d86630cde 0x2a92047c6a31156 0x23c40a874f0876) (w 0x251c0ae816901de 0x2a943a2408f8cae 0x251c069808f0bfe 0x20f43e4408f8cae)))) (q (q (q (w 0x23c3b587610d72 0x13842af86a31156 0x2341ec83b70002 0x23e12080a102ee) (w 0x5163c081450f05 0x205422e80df08bd 0x19141208c9f027a 0x5743f740df8cae)) (q (w 0xa240868c4a82bb 0x8cc60387290352 0x37c3a6874f0e8a 0x1f438c814502ba) (w 0x152c047850b08de 0x157c32b85670c8a 0xf4c1ec83b70002 0x5dc04684ef166a))) (q (q (w 0x211a03ec2410142 0x23e37280f101f6 0x2d0a06fc3b7105a 0x37c41b8bf90c8e) (w 0x2840bb812d00fa 0x1f604683d907ba 0x1d8416d83290b75 0x9405187690ed6)) (q (w 0x1d84394875a8143 0x3ec59c40df8ed6 0x1fcc3f887b90006 0x23e00080a1011e) (w 0xc36380ef1671 0x43f987f10f72 0x3bc0b440a18abe 0x437287c51306))))) (q (q (q (q (w 0x81c04780a10abe 0x2c845db828913ea 0xf6403e846908da 0x1f622083b7011a) (w 0x1d3a046c27b1999 0x173432b408f8e52 0x1ada086c2d90143 0x179c217412d81e6)) (q (w 0xb243e7851c82bb 0x25fc2558ba9059a 0x9e428e41698262 0x195c0ec85f882ef) (w 0x1e9c3d187590876 0x36c12284b30d6a 0x27bc2d28bae82fb 0x147427084e902fa))) (q (q (w 0x12ac1208133081e 0x1fc438687ee82ff 0x159c372854b0ec2 0x6940d982d10ab2) (w 0x14042d28a0d063e 0x91409581f1076e 0x13840be84e901b6 0x5f625582410a3a)) (q (w 0x1d9a0c3cab30605 0x7643b4875f0912 0x7c40c3809d02aa 0x18ba0c3c31f0602) (w 0x65e0958bad0366 0xb440388963021d 0xc0c0d9846f013a 0x133c2658645128e)))) (q (q (q (w 0x65c0c386571622 0x11040be80290602 0x7c428e84e109d2 0x12ac12080db048a) (w 0xaf4168407182fe 0x1e743d387a30eb2 0x143454781b30416 0x12cc28b8b11099e)) (q (w 0x1fd4277813303e2 0xa4255824113da 0x36c122807107fa 0xa2454f809c82fb) (w 0x1fc43f780030ce2 0x14942a485c10fb6 0x61e014841107fa 0xc7c0c385171475))) (q (q (w 0x36c12281f102fa 0x1e620bec07102fe 0xff418f882b0a92 0x6ae2be8798830f) (w 0x195c2be85cd07a1 0x6ac56883eb013a 0xff4209817d076e 0x36c122817f00e2)) (q (w 0x6aa038c13303e2 0x25fc28e83fd081e 0x12ac09883b702d2 0x5a603882ad048a) (w 0x55c1b586af17e9 0x1e543d3852f1242 0x2c1328011002a 0x2a34550417d83e2)))))) (q (q (w 0xff40be8a8e82ff 0x5a415682450266 0x5f6255844102fe 0x5fe2f58a8b1355) (w 0x6ae04d81d9048a 0x1d6c216831f0005 0x6ac3aa84db0ed2 0x6ae524824503e2)) (w 0x1de40ec820f0bd5 0xec404d81ab0ebe 0x1ab848a 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1966170),(1,3948013103325702045758),(4,616566985757434843652125376704),(7,118761685926071),(9,1026919682631073939),(11,657604719695413264),(18,516155),(19,114363102060679),(20,136905372663886),(21,1581239),(25,11677450286),(26,8302007728898189926462),(27,75263602088707657959678102),(28,118211527385238),(29,1941675),(38,127005874454574),(43,571996610391542078202509271095),(45,747788326361744865268194467854),(48,113811735830663),(50,7600842267176534622342),(53,35738289111088),(54,1035928528602734689),(56,1121528809977520183),(61,508963937866727472),(62,136905305563302),(64,15906488491),(67,11142914411437013393498),(69,1117019163707097185),(70,1117015867454496920),(71,72542264228618128427827254),(72,1121528264047124661),(73,136901480038553),(74,8264789916149141086255),(75,8560329705974331457736),(76,107212048482320),(78,14362787926),(79,136904701575337),(80,2809918),(81,639039),(85,8486466149785069420558),(87,108203325485551235583762470),(88,103367400792108542871592982),(91,1121523315976560841),(92,136903627563161),(95,8523409191281412472856),(101,873798944769106058),(104,8523368657784785199298),(105,69520318997284393587310651),(106,8486204898674880266278),(107,1581162),(108,34155954825249060804501518),(109,16712081601),(111,8855446074952719515706),(112,9187564045975429062872),(113,1117027412192166038),(114,2482238),(131,1085468127255666827),(133,9150449851753615007760),(134,4243161012903638188054),(135,108207347177501578609770543),(139,203417369329699),(141,968370138360496274),(142,873792345753075846),(143,8560329705974331482318),(144,124804368777350),(145,26911473698),(146,9150666050926625734753),(147,2332747007691072294873394737102882),(148,1035941725963935914),(150,15100985398),(155,8523413693780991533195),(161,1324087980348203014),(162,886434588447329560670866243631),(163,747804643539526405187092996138),(164,8412539555311223431340),(165,1121523315976298665),(169,1099008057960759358),(170,8486024754690926297138),(171,8523413684433464967302),(172,8486331036855224877224),(173,1035927981128999046),(174,226505905602640),(175,75264524664630714949877934),(177,9187487455640946892896),(180,1085486818819022903),(181,14759061656808184365106),(184,1121520016770343085),(185,163834346553387),(187,134156258123976),(188,11544125578),(189,11678343306),(190,72846304022934097530609719),(191,5030572436790096850940167899725846),(192,12322906976431257542670),(195,8412724225438685732926),(197,34088149114895),(198,11142342363015744405542),(199,100949475365906288218857486),(203,75264524664630714949877933),(207,4243237584543737692202),(213,22655962939690358385522720997753117359166557044791),(215,96723216019022085041406000),(216,117269494288334069109948482),(219,126458401448087),(224,1035913683920576611),(225,75264118800224598531629260),(226,5030631862445306618670890688716847),(228,123708951314577),(230,1116976274834145337),(231,108203325485551235583762502),(232,540489686490611746),(235,93694961032858202682998803),(240,12081062034),(243,13893132430),(254,7464540821924799542774677616730129),(256,116010826260627),(267,58034047809302028981575737),(268,100617461899411),(270,8486452634044761030790),(271,111830066050899828258783266),(272,1945599024791339022),(278,16175136961),(280,544988887400448062),(288,114),(289,103371644007116257754800150),(290,12885418039),(292,118209782366271),(293,8523422700980246274198),(295,1117015867252219962),(298,1441187619047669808),(299,886401642377635721902182555727),(301,11437499272096421175334),(312,156547503123621811077211596800599509188642),(313,14794739153262386675778),(318,614091105863399089378906620072),(321,123709890822202),(327,36574175444400737622671416),(330,9150512907648506642489),(332,247614002861602096447494873094),(333,846849518089030855946956030024),(334,14352026303791855362054),(335,1116998272919207993),(336,8523422706478744207567),(337,1085481323139809415),(338,9187582063121241071810),(341,91282754466612317631332366),(342,132504104575133),(344,1035941177416278150),(345,8486466158589753491595),(346,8486322025807343861928),(354,116010759012502),(360,105565331505198),(362,454635022720153215127120197213664087130129),(363,13355929156954645700650),(364,12618090910408166268950),(366,8486466157489234174016),(367,5050926654774266365506549070626955),(369,13691871370),(371,1630361895557636173),(376,36573585072016539659739153),(377,113813212414094),(378,995409880751382726),(380,109412029908202684592807978),(382,72846340947973834647601346),(386,1504246261309063238),(387,1504246261309063182),(388,1504246261309030414),(389,1504245711217672206),(390,911198831170329078187952701488),(392,136349978918928),(394,886437612163876186140134916160),(400,1585320401255915597),(408,72846045561347634380341390),(409,13577312604387052888081),(412,36574175408367542557196336),(414,927784408151613483),(416,8412670175645416308881),(418,1932092074401251350),(419,27112800290),(421,8301976199303757439023),(423,1121528813870391501),(424,1020135437826175645975858102297),(425,8892357580805304238225),(428,522480784197009458),(429,1085497267669303441),(431,864774697379110967),(432,9150404799259365326896),(434,56826525286097205461726660409856114694),(438,132502963167313),(439,284756435391235138336973930502),(440,9150666051479267893455),(444,117661972979858),(445,14228807826),(446,14363025554),(456,1753174),(457,1585333595798175824),(459,1085494517749383337),(464,1540279456911474758),(465,1540279456911474710),(466,103372307846721725492936726),(467,1540278906820018198),(476,123314123386405015691821122),(487,2434136767347830231678982132613144),(491,12987588777573664694360),(493,111226488575804151412940865),(495,74962293182703809349656776),(498,75264192533143952200892568),(501,9187505488733100589209),(505,35737886384145),(508,123160135016604),(509,1558296054712647754),(513,30226576990133590396829762),(515,7084036166945595719742),(517,62265066808017147323080719),(518,819754099772031030),(522,100952906816085069752877070),(524,127008761110697),(525,1585333595798102089),(526,481939041164967978),(527,1585329197751697425),(528,1585329197751664719),(531,299616854830487293131156373538),(532,103371643597287042329468950),(533,963870381386031127),(534,596758433233301089616807837752),(535,193520556769360),(536,131956495745048),(538,36574175408367542557196305),(540,1630427866859126826),(542,194620672491619),(544,227),(561,69521167655635563243274390),(562,11142297321521979711530),(565,1044962121573064870),(570,463901001343385614),(571,75264524642109967430238414),(572,12618090910408166268998),(573,24832032869),(574,123709890822338),(576,100949475383920686996774982),(580,32342566113845914806902846),(581,1020135437826175646525613916185),(584,9150666051479267508390),(585,12618009843415447429145),(586,69823399115038421580660870),(594,500915750973232424705161973518060919259202),(595,200118633341004),(598,75264524556531677361733805),(600,8560329705972183736494),(604,59485062437019639940397353020015870024),(605,846820506821127387566534443087),(606,1657386792527921200),(607,85772108505145),(608,1657386792259289136),(617,3800425643785434152982),(618,75264524642111064458494120),(621,1116998272918437945),(626,4464621029225822404656),(627,204517216788564),(630,136355885252788),(632,1013429227600052344),(635,117269494288329120636485649),(636,1693419988130267224),(637,936862531476611143),(638,36574286205931623916429337),(639,1693419987324829752),(647,1121523865061097589),(649,136905372786883),(655,1121528812863414441),(656,13651626560119993008178),(657,9187577558973267247304),(658,3473470),(660,1085491219147604110),(661,4464621029226359275576),(662,8855364976076176875535),(663,14497112150),(664,74960485185570012660121622),(665,1751936541212688390),(666,8486466158039661658246),(667,1769950939722170374),(668,16376365165),(669,571997215260460432665081200814),(670,26039058466),(671,1823994135250616326),(672,12282355847),(673,27448344610),(674,1040453024387563727),(675,3579064714900986707990),(676,53332488618046),(677,3547439),(678,963870386017198219),(680,3318031),(681,3350799),(682,3547409),(683,3186967),(688,19797934114),(691,3539006),(692,4243233078743140909098),(693,74962256293718160435437736),(694,3186983),(695,3689592034413173293062),(696,3350823),(697,477436539975327778),(700,864791189852258327),(702,53332488683582),(703,16107970672),(704,74962256181087482048905278),(705,7600761199081552543806),(707,616566683083154481839636349067),(709,1117025214175510701),(710,3547447),(711,1116958682111197208),(712,3350841),(713,1441214007528063023),(714,916111901088998416896095567906),(715,1080899647985541163),(717,1843224),(718,3383355),(719,1121496924475826326),(720,3547457),(721,3187015),(723,3252597),(724,118207567044679),(725,14942313105852063088706),(727,15052993570294320398402),(728,1035908187906162790),(729,34154552728566677006131222),(730,9187564037178396377293),(731,932341339932147846),(732,14564319433),(733,3579064711052628934726),(735,8855446081008154804368),(736,3481935),(737,3514703),(740,8486475167988299972808),(741,544988887132012606),(742,3449175),(744,3514711),(747,13892968471),(748,3416411),(749,109411771653779054783848495),(750,24294293571),(751,109411734719758510718410799),(752,1855545175393804336),(754,465525387628749518235464580135478538813474),(756,616566683599825472980766023874),(757,279253966913945622),(758,3383358),(761,1080944184179867760),(763,9150670557827942711496),(765,1026919682631073959),(766,13651626560120932646962),(767,1035951067315855456),(768,100614844530774),(769,127008761258150),(772,8265064688508808102032),(773,3416427),(775,5608458770086332391440),(776,123709890846858),(777,103371053648268698405306390),(780,136903359135890),(782,15436882022),(784,1085494518152093871),(785,4464621025927287545903),(787,13355924648408021327914),(788,101167352111273),(789,3383667),(790,3481963),(791,75264524642109965081100456),(792,569517100915682962544873619472),(794,8486475169637500305608),(795,8597218685024632193230),(799,28724166703),(801,8486470661086043586694),(802,3449191),(804,8855446079355061403737),(805,69823436044572409723961478),(806,911181903773496907051444265040),(807,126451555524666),(808,34760417753075723381891134),(809,13892763787),(810,3407934),(811,3440702),(812,64685206127272410331078795),(813,136904298897592),(814,1080987069696835665),(818,544999332492329016),(819,1035927977571672118),(826,50182900531478451346508692682512392230),(830,12322933991431280402446),(834,75264524642109967228846253),(838,684627416971264024),(839,7933036814229268979851),(846,8523413693231168676015),(849,3506238),(854,8523229028602338467990),(855,3948017612972844769342),(857,100059182391339),(858,136904701403248),(863,544988887064903742),(865,702640714290831409),(873,113812742430862),(875,13960339651),(876,616566985868110797346587410584),(878,819735405792378934),(880,80273610948666),(882,53332220182590),(884,96768768655499),(887,927821796849270862),(888,1116992773615525945),(889,963869287847886934),(891,80273610948698),(895,136903627759817),(896,10268172335),(898,130872972157190267312922638),(900,1035933472109625382),(902,91277847448039477437923375),(903,69521130766659260983132294),(904,1932087675817869326),(906,74961887183172657987985472),(908,1425454),(909,2398324453952576495638),(912,8412526041763293757582),(913,4243233078742872473638),(914,508942496181977135),(915,8486466158037849686150),(916,508960090113040446),(917,8486470661088258408595),(918,96721703286890913153400888),(919,14429839495),(921,9150404798711757217846),(922,96723215973969593341820976),(928,72543814313632103021019278),(936,522480785270915134),(942,114363102224523),(950,74961333780832852032225344),(955,13577312602188029493265),(963,8855473096552094556231),(975,8855473083357954695207),(982,72845455409661261185933454),(983,614091105974070521880817033358),(986,279249568330498086),(994,8855365002463449587776),(996,10536566800),(997,1080917242319331386),(999,132506722214096),(1001,963853891262038105),(1002,436897547668668433),(1003,188022327369750),(1004,8265006132368071917718),(1011,1117025214175772877),(1026,206716307021912),(1027,103367400738063147178860569),(1032,747761728222470101590587146254),(1036,13893034119),(1038,8855220860884947025976),(1039,490950640211206178),(1040,13429720619805338624043),(1041,100617059221639),(1042,12322934001327489499206),(1043,28992725175),(1044,196819561537571),(1045,1026942225639678146),(1046,15033966688),(1047,1441187618644942865),(1048,114363102494918),(1049,106394327572154627270574144),(1050,463901001410535438),(1051,12215238719),(1052,9150621011627119288416),(1053,9150621011629736509529),(1054,1585329197751664657),(1056,1020099166546597742856454520880),(1057,4169432578454475628561),(1058,571993285735001815661434486886),(1060,544992735422562360),(1061,1010189298781438891347935739929),(1062,8412692696941886718105),(1064,4464634536726706651192),(1065,111829881547431942942285874),(1068,6715258910908740976686),(1072,16107380848),(1073,8486511163792654278743),(1075,3481959),(1079,74962256293719262832951494),(1080,127005875363903),(1081,132498466873425),(1083,13651108582383788974135),(1085,199017712181283),(1086,3689758678595844456454),(1087,114363101986887),(1088,827042477460455760500823244872),(1090,113811266068646),(1092,873799495061913738),(1093,11142315338119512449038),(1094,11677474879),(1095,8296332496021207130562548075782162),(1097,14429905038),(1098,11437526296992653131814),(1100,1504253408134668358),(1101,132506722082992),(1102,72846267160992591470190726),(1103,1044962122311065775),(1105,1121523864993988761),(1108,6715272446999947296814),(1109,3514721),(1110,9187577554574884929689),(1114,3449143),(1117,1040449725382910154),(1119,12323397936965059477583),(1121,3481903),(1122,8117522254519789093010),(1123,8264798949191549976654),(1125,8412728724089973891266),(1127,1878064273109434418),(1129,1121528813870399654),(1132,3383639),(1133,66524816007216),(1136,1040455772025577647),(1139,9150593984536427307062),(1142,9150593972441799458873),(1143,13892968598),(1144,113811266068650),(1145,14315123807345938333762),(1146,864771402401169472),(1147,7158160941804285935750),(1148,11745280139),(1149,14430003350),(1152,3383631),(1156,1085491220087185486),(1159,1085495067438088337),(1162,1035945575462789254),(1163,127004733939783),(1165,1040432130981970062),(1166,596758433233301074223645048888),(1169,13208413754460270542886),(1170,7932924192900087103622),(1174,972895731307700371),(1175,544997681681326127),(1179,132505715417264),(1181,3481969),(1183,1080987070167130256),(1184,1843264),(1185,127007553347719),(1187,3449203),(1188,7084382987553988771984),(1193,9187527987483609186358),(1194,67707852753721205614714937),(1195,450396248902615046),(1196,188030850195478),(1197,78620316352528),(1198,3416435),(1199,8855486620552029077654),(1200,91277847263391892178780174),(1201,111829918476942290041921591),(1203,1116998267818156087),(1205,96218408665226),(1206,1116976274834137143),(1207,16711983320),(1209,132504104665261),(1211,1163287),(1212,1085463729074946190),(1219,72846045714492564115259544),(1226,13577312604388730871887),(1232,1085491220020134095),(1234,1080959577744744497),(1235,1080943079768596527),(1236,11437733460926311882774),(1240,15101067328),(1242,968375087236817043),(1243,1040449725315760270),(1250,118211594494102),(1251,8486326530506415587462),(1255,1026938926433427591),(1256,9187505493132019597506),(1259,864749956622573611),(1260,100617193644201),(1261,1080969473349263407),(1262,1035933475129811008),(1265,136903694032953),(1266,113813011087535),(1267,1085491219147604166),(1269,1121528813870317781),(1270,1121528813870252205),(1271,8892357587952331268290),(1273,1035947225669755014),(1278,1121520016703504534),(1279,916185041101089603360561643579),(1283,1121528813870252208),(1285,7626978365443625745080110658600985),(1287,1040449725517127830),(1289,1085494518957400233),(1290,13577348635934797389872),(1291,1035925232752582790),(1293,103367400792108542938767439),(1294,200118633341003),(1295,75264192600716640590872729),(1297,1121520017039089872),(1298,8486322025257252274310),(1299,96768768704678),(1301,132502896590993),(1302,13208413754460270772294),(1306,8486150848334338334799),(1307,1121523315976364201),(1309,1121530463808970968),(1310,1085463728604979342),(1311,9187577558973266985127),(1316,1040450275608510671),(1317,1121528814205984976),(1318,1044962122311000233),(1319,12885426239),(1320,11806425149669825175577),(1321,12322906976431257542726),(1322,450396249506594822),(1323,1860035030454779926),(1324,1228815),(1326,8892357580805304344770),(1329,113812742193290),(1331,114363102445743),(1334,9187564033879257505968),(1335,1121523315976626377),(1336,932356736584630410),(1337,1666466560019808338),(1339,576949579437753854169768378502),(1342,4381495706021261461097490666356870),(1344,9187564043226247192749),(1345,8855446076609772716209),(1346,132506989699153),(1348,968379483135492160),(1349,118761685926041),(1350,132506990485703),(1354,648571678695759951),(1358,67707557569739948162424879),(1359,118761685942470),(1363,614091105974070521880817033383),(1364,972895730301067417),(1371,8486470663288824971398),(1377,100616455241874),(1378,15503646855),(1379,1121523315238314134),(1380,136905572950073),(1382,8523422700980246069390),(1384,9187505488733838868674),(1389,136904768413877),(1391,54979474079787),(1393,911193692718559914615343013959),(1395,8265109701964690702432),(1396,1121523865061089449),(1397,1121520016703463627),(1398,2028466290842563422906634303979526),(1399,136904768422005),(1400,1044962122311327951),(1404,1121528264047395029),(1405,114363102445713),(1409,112443752355270242096283730),(1411,14564352146),(1412,8523373161384344993938),(1413,13826007118),(1414,113812742463626),(1417,118207634554904),(1418,1040432681274695830),(1419,7158124910807975280774),(1420,13893132463),(1424,1040455773166624934),(1426,69823804979453883109982342),(1427,8486326528305781686406),(1429,125908511481958),(1430,3800479675433942835218),(1432,1324114368627269655),(1433,12618469225971206258775),(1435,8855256889684113629238),(1439,6125540270296251815459789973307426),(1441,819754099772031039),(1443,8486326528305781686415),(1448,864790096045736000),(1454,12416573609),(1456,1253440),(1457,121510397894802),(1458,1117025214175502509),(1459,1253434),(1460,1253439),(1462,1121528813870055605),(1467,1116978479696191577),(1471,9150634525731381903510),(1472,1581114),(1474,1585329197751697487),(1475,14429921343),(1476,12953501750),(1478,13577312602188029632529),(1480,968374534997622918),(1485,14430036103),(1489,1008923428546789520),(1494,1121528814205984944),(1500,13355929156955920621615),(1501,127008760971369),(1502,1013423729169260689),(1512,1117015863091470423),(1519,7600923328665922953231),(1520,1117015867252736089),(1521,101167352152230),(1522,7896134288640320413774),(1524,8560298174177856389209),(1528,1008923974476578905),(1531,932341891634380939),(1533,8855364996965891448886),(1534,1008925627905581208),(1536,1040449723772100783),(1538,1117015863360421977),(1541,12214329398),(1542,11437499272096421175318),(1549,113811735830675),(1555,8523413693231168536719),(1557,12282126478),(1559,69521130766659259036942470),(1570,1121523862846480534),(1576,103371422682229364935557142),(1577,1121530463808970936),(1579,8265136755452319170704),(1584,13726043988680449474610),(1585,96768768688143),(1592,58),(1596,1121528813870317752),(1600,15975362285431414972430),(1603,13208332681419566997542),(1610,1080925488857841736),(1611,14942272563558670942214),(1614,1026919682966642856),(1615,108203104088588605979025455),(1616,11437733490063571353655),(1617,136347495292971),(1620,1116978476005138519),(1623,98967590600794),(1626,1116976276981882938),(1627,136903694672053),(1641,1040450275608486038),(1644,8412692695292820635790),(1651,963853889651286074),(1652,963856092365594713),(1653,14429904911),(1657,9150512881256066572303),(1658,100949106403997718168084494),(1661,85765866774571)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2400952 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc7c3b0824f10a1 0x136c349842d020a 0x2a1427c41b58eaa 0x18cc45583bd0726) (w 0x1a820ddc62b0c82 0x6ec07981dd81da 0x7c427e81b512c6 0x1c427082ad048a)) (q (w 0xe64255817d0a3a 0x1f6c1de8850836b 0x83c216831f01e6 0xab412281b50ef2) (w 0x12ac0be851d09c2 0xebc14481aa836b 0xab40f881b5013a 0x13b41c684e102d2))) (q (q (w 0x5f428e80710262 0x26c0bf41ab8956 0xd620bfc2450762 0x7640bf809d06d6) (w 0xe340d587e90ede 0x5f428e84e109da 0x914255813103e2 0x5a60b48071055a)) (q (w 0x5f63b7870d1025 0x236c3aa870d0f01 0x16842a581af02fa 0x162c16881a50ace) (w 0xab4122816916ca 0x1c6120807103e2 0x36c4b980f7046d 0x5a6095813103e2)))) (q (q (q (w 0x17dc2a285830d8d 0x5fe1fc83b71056 0xdec0428b9b14f9 0x5fc54583b30716) (w 0x38c47d851d07f2 0x4cc07c80f5016a 0x8d412280710956 0x5a409581f10262)) (q (w 0xc7c48e86d4810b 0x1b1c65486e50d76 0x3e40f8809d048a 0x2140b480710956) (w 0x1dc443e877881c7 0x25840d381130276 0x4c60b782450322 0x44c1a38c970d89))) (q (q (w 0x3ac04d895903f6 0x11ec09880410086 0x16342e689470216 0x159c32b80f50a96) (w 0x10e0ec824503e2 0x133c18f86bf0da9 0x27402182d10366 0x3e44768967010a)) (q (w 0x12ac0f880e309b6 0x9040b4824500e2 0x6941b086ba8087 0x1de2042c24503e2) (w 0xc24001818b06c2 0x170409c846d0512 0x96c35c40e38a4a 0x7c414f844101c6))))) (q (q (q (q (w 0xc7c12285670b1a 0x1b041a4898681c7 0x2142c584cf01c6 0x10c12080710956) (w 0x10e03886cf02d2 0x1b3a042c17517ed 0x189c36240e380e2 0x149431686cd0876)) (q (w 0x24240c3410b848a 0x42c01485010a3a 0x4cc09582b502da 0x65c0b4824500e2) (w 0x7c412084410086 0x12ac26684cf01c6 0x1b343228c9e8217 0x11bc08582d10cae))) (q (q (w 0x5a41228071099a 0x9042208043032e 0x42e07181f10956 0x5bc366813d0f69) (w 0x42c0d281b305a2 0x65c0b4824500e2 0x7c425584410086 0x10e03886b901c6)) (q (w 0x1c63ba8bdf0155 0x2ae0fb8b3103e9 0x314416c883d0ced 0x2b9a071c5d11156) (w 0x4b43a2410b817a 0xedc18f86e48263 0x100a0b4c12d0e8a 0x1d2c25d8a1b06ce)))) (q (q (q (w 0x110423b873b0e8e 0xc0419483250e9e 0xbac0968745076e 0x1cf4568809d07d6) (w 0x82c5b6417f8e92 0x12c45268255081a 0x11fc39c8441034a 0x5a406d8a0713da)) (q (w 0x20c20c3c5ed0b32 0x5a40c380011666 0x1cf43a48ad1013a 0x195c2e6817f0e7e) (w 0x4b43a2857d0dca 0x1d240e14187876e 0xd9c1c38750832f 0x1cfc0c381968357))) (q (q (w 0x1b942be816902fe 0x17340968745076e 0xdac14d41698cae 0x1542678b3682ff) (w 0x211417b853b0332 0x5fc04e88bb1642 0x11543a4873d0e7e 0x61e140827b063e)) (q (w 0x6fc38b86b3028d 0x19a425484cf034a 0x61c194832b0e9e 0x1d1c0d885a30ada) (w 0x173422a84410e76 0x15f4372831f0cae 0x152c1db812d0e8a 0x179404e41478ace)))))) (q (q (q (q (q (w 0x1b6c3a3829f109a 0x1b943a4873d0e76 0x195c2e6840107fe 0x1d14605857d02d2) (w 0x61e3a183b7025a 0x212433282bf084d 0x1cec36d8747030e 0x5a43a984010dca)) (q (w 0x4b43a28c0b0afa 0x1adc0788743076e 0x8415c8aec82d3 0x15f4086847907fe) (w 0x1d0c32b85cd0dca 0x2741f687010e6e 0x1cec36d8747076e 0xa0413d812d0e8a))) (q (q (w 0x860b4871705ca 0x4b404681010d6d 0x51c1ef408d82d2 0xcac19b874f0e7e) (w 0x1b9404686690676 0x4b43a28749076e 0x1d3a046c16904f6 0x4b43a283290b6a)) (q (w 0xc7c0b486b70826 0x61e20985b48203 0x1acc0a386670839 0x1c5c0b482d30e9a) (w 0x1acc0cf4147906e 0xbfc3a584a10e9a 0x1d3c19a81471176 0xc7c080873f030e)))) (q (q (q (w 0x8441b8743011a 0x5a438b86b70826 0x20dc372812d0e8a 0x860968745076e) (w 0x1cfc07583ab14cd 0x1b943ea831f10b2 0x1d141db80ef0cd2 0x4b40108c0b030a)) (q (w 0x3b41f640218d6e 0x9ec09686b70042 0x1d12010c1690502 0x195a046c73f011e) (w 0x2f943dc408f928e 0x51e30786788203 0x13520b4c21307e5 0x6cc63c8a3b03d6))) (q (q (w 0x27c1f241878372 0x6d60128764832f 0x1144229827f02ed 0x1f3c18f854882ef) (w 0x113c229851d07fa 0x5dc3f681b508a2 0x83c1de828e8373 0x31e06388228377)) (q (w 0x2cac4058289039d 0xedc3de896f153e 0x1fb4142857d170a 0x200c32b864502ee) (w 0x1d020e7c1b50372 0x1ef4169806301de 0x1bcc1b586af07f6 0x16742f383fd039e))))) (q (q (q (q (w 0x1b2c0da86550bb2 0x6e40998135025e 0x1144229851d02ee 0x1ffc00082410eca) (w 0x6c43e41cf8372 0x159c3da854b1116 0x73c01981a902de 0x1bf422180010ffe)) (q (w 0x4d40978b510f36 0x6e440181b50266 0x40c36541b58eca 0xdac2e684930d4a) (w 0x8b400082410cae 0x2d0c3a4844f0de6 0x4d40da802b0266 0xa242404103825e))) (q (q (w 0x1fec59584670f7a 0x202a0dcc44f089a 0x2a7c4b78289145a 0x114c0a941cf850a) (w 0x10ec0e783b708a2 0x1ffc29285c10372 0x2d0c32b86450002 0x4bc09a802b0266)) (q (w 0x904227822d1006 0x1fb2081c1b50206 0x1d52081c10302ee 0x1a8a097c76b0e4a) (w 0x10642b54133868a 0x1dec35f8788826b 0x5de36981a282a7 0x6d60818a5d004d)))) (q (q (q (w 0xfc22081371449 0x30c1d68b1713ca 0xdf403182690112 0x187c18641378112) (w 0x2c9429183610bda 0x22418080a30192 0x2241be41b98882 0x3e40dc80c3039f)) (q (w 0xe341a48343063e 0x232c1c480ff0696 0x28c09b803304d2 0x32209bc1030602) (w 0xc6a0dcc08901f2 0x78e09b83ad01d2 0x4dc0f180270371 0x6e6062837c826f))) (q (q (w 0x6e209bc089026e 0x23640ae41b98112 0x5e1f9801682bb 0x51c2178a570bcd) (w 0x78e1b1831f069a 0x26c18080a30265 0xe640e741e586c6 0x1cb42f68598839f)) (q (w 0x2b7a0f4c3010146 0xfcc20e85eb0476 0x1a8410687eb0bfe 0x55a0f5c7450fe2) (w 0x110433c81eb00ae 0x1fcc18d8241069a 0x42c463803f03d2 0x73c04e80c3075a))))))) (q (q (q (q (q (q (w 0x1d143bd86a1041a 0x22404d83010146 0x42e16981b9026e 0xe8c0abc31f02b9) (w 0x2740648be1004e 0x4dc04483630136 0x39c5bb415d8372 0xe2c2f685e7085e)) (q (w 0x28c18f8a5d071e 0x73e08182690602 0x2bec019803d002d 0x28c0e78a670636) (w 0xeb406180890602 0xea4014401782ba 0x5e08580170602 0xfcc01980e70661))) (q (q (w 0x6d4013838f03c6 0x3245b1802d00be 0xc040518017013a 0x4dc04482690136) (w 0x29c200bc10b0372 0x3242a6805f005e 0x1a32016c1b90112 0x143416f86dd041a)) (q (w 0xb406183a9075a 0x22400b820b053e 0xa43b640178372 0xea41d6831b063e) (w 0x22418088f50216 0x55c013402d802e 0x27406483bf0926 0x5c34a8739005a)))) (q (q (q (w 0x42c0dc808906c6 0xcc09e85b2802f 0x2c4c2db86dd0b62 0x28c2f98a890c96) (w 0x224134809b0602 0x9e1d480c30372 0x82c14f80890c31 0xf604d81f9005b)) (q (w 0x1e7c3538a510f01 0x1c9201ec03d027a 0xf439c874f005a 0x17b42cc8657116a) (w 0xb45128032805b 0x30c0dc83010146 0x1252016c02700b2 0x2bc459282cb1506))) (q (q (w 0x9a401680d10882 0x30c0dc81370112 0x9c170803f0752 0x15341714017802e) (w 0xde2013c1b9002e 0x5c013802d8502 0xb417140178112 0x9e0dc80890a9a)) (q (w 0x9c1d483ad153d 0x1b1c60286e4805b 0x28c18d831f01b6 0x24fc418403d8602) (w 0x16407d80f1007a 0x4dc016828105c6 0x5e01383ad002e 0x22400b80b506f9))))) (q (q (q (q (w 0x27414481e4802f 0xc72013c1b9075a 0x5e00b802701d2 0x40c1d583d519b1) (w 0xb60818286804f 0x213201ec1031139 0x40c465405f8206 0x30e081886e8113)) (q (w 0x3362064c10313dd 0x40c4e840e78206 0x4e08180128217 0xfaa09bc10315a1) (w 0x40c4e741578206 0x6d60818acc82bb 0x2a9a0dcc10314b9 0x40c1ef41cf8206))) (q (q (w 0x796081835283c7 0x70a0f4c1030e41 0x40c64e41c38206 0x7b6081834083d7) (w 0x17ea0a4c1030291 0x40c2f441ef8206 0x80e081853a83ef 0xbf2004c1030011)) (q (w 0x40c26a42098206 0x89e08187ae8423 0xa82114c10304f9 0x40c125422d8206) (w 0x40e0818186845f 0x97c38c816f0839 0x61e3ab802504c6 0x17a119c0f10d79)))) (q (q (q (w 0x34445d84cf05ee 0x292400b8cd280bf 0x8bc05e8494802f 0x5b4631830a81a3) (w 0x974351841d0b86 0x91411ac26304be 0x292c3d842378466 0x92e18f84a111b6)) (q (w 0x170c30583050bba 0x97c12e86a30caa 0x69411982450ee2 0x6241254237846e) (w 0x182c18583050bba 0x18fc32a841d0b86 0x1dc4131825f04ba 0x8dc0f882d1048a))) (q (q (w 0x5a0c4c78b0466 0x175c0c34237826e 0x3b435e424b8312 0x25ac10689a8849f) (w 0x23bc127854d0d2e 0x92c3eb85d30b1a 0x9143b881f100c6 0xe640c481870466)) (q (w 0x1a5c09c871a8497 0x132404d80b508d6 0x3441178a67034a 0x92c3c782a702ba) (w 0x6241198771030e 0x984131887681a3 0x34606887a482bb 0x61e23088670a49)))))) (q (q (q (q (q (w 0x7cc23788a312b1 0x195c322846108b6 0x83c10687b10d2e 0x3443d0826304ba) (w 0x2a342fb41898416 0x61e09e818683e7 0x6f43ab80250469 0x21cc24c42338f4a)) (q (w 0x1704316845b060a 0x97432b85250c8a 0x8cc122826304be 0x8ce3d280d10f42) (w 0x16842e6818904a9 0x11bc26681a50ace 0x97432b864508b6 0x149431684990942))) (q (q (w 0x1e843d282630146 0x626119825f01a2 0x13340c481bd0ee1 0x116c24c846f0942) (w 0x195c29286450c5a 0x97c12e82330146 0x3443d087a504c6 0x1c7412681868313)) (q (w 0x97406887a10312 0x15cc23240d184c6 0x62607986bc830f 0x5a047c08f02b9) (w 0x23c3ab415d87b2 0x23e18080a30482 0x1e5c19680fd0cdd 0x14942e08825060a)))) (q (q (q (w 0x23c3c5825f04ba 0x1d5c06887a9004a 0x3461168436811f 0x33c2888b8704a9) (w 0x6b43bb806908de 0x23c39d802b0ee2 0x187c2e285550b42 0x97c12e830b1202)) (q (w 0x139c26e4069876e 0x1d5c30b823f0b4e 0x97c2ee849f094e 0x9bc130826d04c6) (w 0x1ec403487a50482 0xc2c2de895d0c16 0xcac2dd825f04ba 0x10434b80ef0cde))) (q (q (w 0x97c12e889301da 0x16ea034c08f0e76 0x974034832b079a 0x19bc076869704be) (w 0x1c142b3406981de 0x1e2c031871d034e 0xac3b880690146 0x3bc33788930082)) (q (w 0x1a6047873b018a 0x98412e80a10741 0x1952050c0690f1e 0x2cc2cf81d5119e) (w 0xef41df87b10d2e 0x1cec13082630142 0x904034878f011e 0x1a4012875680d3))))) (q (q (q (q (w 0x1a60c486bd0f2e 0x2b22047c51b086d 0xd642f5810d09c2 0x293c4ee841c8143) (w 0x13e02780ea819f 0x3400380ef00c9 0x150c42540078176 0x2004034824700cb)) (q (w 0x2e020c4c6ab0e16 0x21c439b41d5804a 0x293c4468245004a 0x3cc35c422d83aa) (w 0x1f2435c4233804a 0x8cc3b0842f0656 0x28c50d88d90bce 0x1d7a11ac0250ece))) (q (q (w 0x81a11ac235004a 0x2e1c23181df0236 0x28c18080c50492 0x223412280250e6e) (w 0x339a051c1d5149e 0x8d4119876116d2 0x90401280a30722 0x19c12a4025845a)) (q (w 0x170416d80030616 0x942b385a10a4a 0x46464387028147 0x218c3e841198226) (w 0x9435f87c68237 0x77e012856683ab 0xa116c3bf085d 0x9421281b10576)))) (q (q (q (w 0xf841b8423380d2 0x3944454235802e 0x3960128033102a 0x1e144ed820d00d5) (w 0x834417423f804a 0x26940208704848b 0xcc36880ef01d6 0xac3c285671836)) (q (w 0x3c411f4247804a 0x1b44477803301de 0x218435582470e9e 0x694442423f804a) (w 0x1a0c12282550066 0x7e4368813901de 0xce01286ab041a 0x163401980f10f09))) (q (q (w 0x1d3c2f685990ace 0x218411f809b0176 0x1fca019c6d1004a 0x200438580f300ca) (w 0x1f0c3f288610d56 0x1b4401280690066 0x19601281928067 0x6520c8c0250321)) (q (w 0x940fc4193804a 0x7e60128840832b 0x7ea0fac02503e9 0x1a452a41fb804a) (w 0x916012857c847f 0x282a123c0250bd5 0x942f64249804a 0x93601286568497)))))))) (q (q (q (q (q (q (q (w 0x1a8a127c0250ca9 0x942924251804a 0x96601286ae84ab 0x14fa12ec0251239) (w 0x1a4252425f80d2 0x98e034840284c3 0x16aa134c06904e5 0x1a4479426d80d2)) (q (w 0x9ce03485ae84df 0x14da13cc0690a65 0x1a4447427d80d2 0xa16012865084ff) (w 0x1b92138c06904e1 0x1a45964287804a 0xa8601287228517 0x1522156c0250ea1))) (q (q (w 0x1a44ab42af804a 0xaf601285ca856b 0x15a2118c0250461 0x943da42bf804a) (w 0x62e012818a858f 0x14aa164c069192d 0x9459f42cb804a 0xb3e0128842859b)) (q (w 0x1ca2168c0251091 0x9414742d9804a 0xb7e01284e4851f 0x1aa17dc0250e69) (w 0x94155406b804a 0xbf6012848a8557 0x134a17fc0250671 0x1a41e74303804a)))) (q (q (q (w 0xc2e03483b8860b 0x1072186c06909ed 0x94244430f804a 0xc9601286308627) (w 0xd62198c0250ce9 0x9406c4339804a 0xd06012858281b3 0x10d21a2c0250b01)) (q (w 0x94203434b804a 0x75e01281d6869b 0x6ba01ac0250069 0x9439241af804a) (w 0xd56012881c86a7 0x212a0aac02502a9 0x1ea1abc069004a 0x943ea407b804a))) (q (q (w 0x49e012812686b3 0xa034c0690361 0x9435f4003804a 0xd4601283508363) (w 0x54a06ac02501a9 0x941b04153804a 0x6ee01281ba86c3 0x432099c0250265)) (q (w 0x9406f410d804a 0x67e012819e81bf 0x2aa1b4c02512c1 0x9404640ab804a) (w 0x6ae01281aa811b 0x282097c025025d 0x36c0044025804a 0x2861a481f68013))))) (q (q (q (q (w 0x74a0fbcb09002d 0x56a0e9c02b13b2 0x152c0ef412b8256 0xc262d4830882b7) (w 0xb2e16585a91245 0xa341b9c54304e5 0xde64b5871886ef 0xdee0d380470321)) (q (w 0xe7413f88990615 0x3b435540a7814e 0xdf64eb878284ff 0xe0602880630ce5) (w 0x93445a897703f5 0x66c09c86e103b2 0x48408e826508da 0x23840bd438782f6))) (q (q (w 0x99409083870e7a 0x1e32090c241023a 0x5ee08e817b1632 0x4ae0bc812b12d5) (w 0x9421c3c4a1033d 0x1e9a1c5c2910e22 0x90412a862d05f2 0x4842d8817b0dee)) (q (w 0x47600a816d023a 0x179c21082c103a1 0x5ee3568b148243 0x13020e3c1c7072d) (w 0x254c0cb41218242 0xe64278852e832f 0x9c00b41d184ee 0x32040ef4027836a)))) (q (q (q (w 0xed20dac7f10ec2 0x7aa13bc3b3160e 0x59e0d081a302ce 0x7ae47d89c50059) (w 0xb060d284cf13b5 0x1c621c6ca2b0e31 0x6fc38c438f80aa 0x1a6c16c86aa8727)) (q (w 0x144445183b712aa 0xc2416c43958416 0x170c3bd87750f8a 0xdb4168430984a2) (w 0x7642ca436d850e 0x6c00e82a0872f 0x6ce0d987188737 0x151c46c831f05f9))) (q (q (w 0x5fc2d18068873b 0xa1c2e884790572 0x1eda034c251048a 0x1c620bfc10d0852) (w 0xa1454a42b992f2 0x1efc16c880e873f 0xea619a82868743 0xe421d5c1671629)) (q (w 0xca418943af9952 0x1fa440d8813102e 0x158405543b98f8e 0x64c2cb80648157) (w 0xf1640288088327 0xeae0a8817b0755 0x97217ac2f51061 0x20c44d082f7076e)))))) (q (q (q (q (q (w 0xbd61a482f513ce 0xc6c09c804106d1 0xcec0fc42f788da 0x5c1c841f9835a) (w 0x1d8219dc3b7077a 0xa3e3b784db051e 0x482013c041004d 0xeac38c43c78652)) (q (w 0x111c22484bc8757 0x97e12f8574879f 0x1c621e3c61f078d 0x238438c4135826a) (w 0xeb61d682c487a3 0xf5648d803f12d5 0xbbe1778ae31131 0xf7622384491329))) (q (q (w 0xf7e089818d0e15 0xe42113c2270e31 0xc7418f82a90362 0xa8c0f182e30632) (w 0x82c16541e3800a 0x190c16282010272 0x492151c0c7156e 0xf0c13042a9818e)) (q (w 0xca416c8b850836 0x24bc055426187ba 0x1c0c3a581d9041e 0x93445a880f0ff2) (w 0xf2417382988597 0xa1c0d8823106fe 0x7b6180831f03da 0x8ec24d8a1d061d)))) (q (q (q (w 0x150c30d863d18c2 0x10ec118c24d128e 0x3182187c60b0533 0x251c2a1863d047a) (w 0x414353423d849a 0x207c26041058d9a 0xc762388253142a 0xd4a1bfc2bb04e5)) (q (w 0x18438c431d863a 0x101413485e280c3 0x31e4081894884d3 0x47c3428477140e) (w 0x2b6c31743c388fe 0x281c0e38211037e 0x27aa0dfc47f13da 0x6fc0f2811f07a6))) (q (q (w 0xb208fc51308fe 0x110444f402d89d2 0x309c0b38be2837f 0x59e65b81510882) (w 0x26d20e3c7cb0eb5 0x2be454f41e58436 0x110408f83c28437 0xfa61d6846c87cf)) (q (w 0x1422111c2230c51 0x110408f43eb8c6e 0x2eb4255840c823f 0x31e408183e50456) (w 0x40e23f8021013e 0x486125861f0241 0x18d4291836314e5 0x200414c88148457))))) (q (q (q (q (w 0xf4c42243e5901e 0xfb60f38455002e 0x26dc45d80550b7d 0x17c1f84055802e) (w 0x283c47d83890372 0x245a02fc017126e 0x1943bb867d0272 0xe261e483a88373)) (q (w 0x1d9c3af80b10eb5 0x12c13e854e8753 0xf26164834684fb 0xce424e84e10a71) (w 0x182c1fe83f507ee 0x19c23a43f1849e 0xf22033c16f0e1a 0x1d2c09f86db0e8e))) (q (q (w 0xfd607a865c8793 0xb621a2c345055e 0x32d406f43f7877a 0xffc1c484b887f3) (w 0x1f1c21d84710802 0x1efc3dd87b70f86 0x2ee21c4c24d0c8a 0x168c4404127824e)) (q (w 0xedc00b883a87f7 0x13840e084d887fb 0x251c37f80170a46 0x1ae40ec8ce9049a) (w 0x22ac1eb83b716ee 0x3ec07b80d704a2 0x70607886c701e2 0xa1c07880f716ed)))) (q (q (q (w 0xf5e0e080fb0cba 0x86a200c1c11615 0x1b146748a530512 0xd8c1f5421b876e) (w 0x9442e1821a8807 0xf2c1fd421b850e 0x1a2416d8233045a 0x94445585c30d8a)) (q (w 0x86c22a8287055e 0x35c07880f707ba 0x3ec32e824b0c3e 0x1b4420083d70382) (w 0x706120882d01e2 0xac0de80630f59 0x1c6403386cc837b 0x10bc330831f037a))) (q (q (w 0x22ac2a586b916ee 0x3dc06b825103be 0x70406d80f101f6 0x1d6c65a835880cf) (w 0xd6436040d78cd6 0x19c10dc661180a 0x36c07880fb01ee 0xff45f040678382)) (q (w 0xe4403486c487af 0xc7c4a181bd164a 0xc041eb83c5050e 0x190422084550056) (w 0x3dc07880db0496 0x86c0e080670482 0x3c407d80f701b6 0x1c62033c82d0382))))))) (q (q (q (q (q (q (w 0x17438c40db829e 0x3c60ce871880bb 0x72a07bc1a10e31 0x68c38c40fb830a) (w 0x5460a88718829f 0x1c62028c0510e31 0x66438c419b8336 0x18e03187188333)) (q (w 0x1c620cec1850c99 0x196438c417582ea 0x68e2c387188343 0x1c620dec185143d) (w 0x61459341c1944a 0x86e0c289c68397 0x1c621eec68f0e31 0x6145a343fb961a))) (q (q (w 0x100658c871887fb 0x1c62202cb650e31 0x2ef438c440796ba 0x103637487188813) (w 0x1c62207c8ef0e31 0x299c38c41cf839e 0x104e48d87188823 0x1c6220bc7270e31)) (q (w 0x188438c441d94ee 0x109e44f8718884b 0x18ba214cc010e31 0x6140ac442d830a) (w 0x8760c2821c82b3 0x1c62217c8f90e31 0x41c38c40cb8196 0x10ce0c28a16820f)))) (q (q (q (w 0x1c6221ac7d90e31 0x614395414b8296 0x7a60f48718887f 0x1c62221c8f10e31) (w 0x52438c44478a82 0xcc60c283308293 0x57a101c1850405 0x6141aa415f830a)) (q (w 0x4a6094871886ab 0x1c62224c69d0e31 0x1cbc38c444d947a 0x11460c284b0889f) (w 0x1c62117c22f0e31 0x21438c405780ae 0x58e0b18718810b 0x1a229ca270e31))) (q (q (w 0x6140724007830a 0x6160e9871881cb 0x1c62095c12b0e31 0xe0438c417b82f6) (w 0xaa6154871883a7 0x1c620dfc1bf0e31 0x59c38c42238446 0xa8e151871882cf)) (q (w 0x1c620bbc1770e31 0x15438c438187aa 0x31e063871880ab 0x472081c1030e31) (w 0x9208ec00b0022 0xb4286402586d6 0x5c04e402d890a 0x2e221eac3b7077e))))) (q (q (q (q (w 0xae07f802b00ce 0x19aa033c09b081d 0x3b436a40ff81ea 0x117607e866a88b3) (w 0x65405280f50d25 0x6b407b866b0272 0x77c2c6806b034a 0xf1e12983c6814b)) (q (w 0x75c08a80a90569 0x118e09e846503f6 0x61e36f81870ecd 0x76423187030b29) (w 0x16342a581a9030e 0x61e126894703be 0x112e225844509b1 0x2740eb80a904f1))) (q (q (w 0x5cc03b825e83af 0x7d40ca8019022a 0x4f441a846504b6 0x1d9c38183968033) (w 0x19aa00cc1a90032 0x1ac05281ad00a2 0xce4237850e80ef 0xec4144836308be)) (q (w 0x16340fd809b0766 0xf84126864503be 0x1a4a0b9c09d014b 0x27403b820d01f2) (w 0x75e05281d6832b 0x251c225854306ad 0x1a20fac1d9049a 0x1e243bd8779077a)))) (q (q (q (w 0xce62a6842e84bf 0xa3c1fc834b01fd 0x1dac01587550ede 0x1a5207fc761038e) (w 0xb641e686bb01da 0x1e243bd87850eea 0xd2e0d6806a851f 0xfdc3ba43578cf2)) (q (w 0xe5e3c4877b0f0a 0x163412d81130155 0x9344a3844b03be 0x3b437840ab83b2) (w 0xfe601586ba87ef 0x2a6054813b03f5 0xb60ab802d0a21 0xab20abc1a90979))) (q (q (w 0xd4c1b5820b15de 0x1a2231c76b0ebe 0x10da232c5430616 0x6a4090443788fa) (w 0x1d543b5875b038e 0x99c02a44678dbe 0xac2334055846e 0xa7c03781a284cf)) (q (w 0x4e405a83dd081a 0x30340fd870f0256 0x103c04d81b7005e 0xac03181290da6) (w 0x7640ef858d03e2 0x1f04130880c805f 0x179c3f88815102e 0x204a05ac24b0c3e)))))) (q (q (q (q (q (w 0xedc20141a38596 0x148421084df09c2 0x1e143ba89dd01a6 0x92c2f3877b051e) (w 0xad2130c24d128e 0x3034089814100f2 0x112c0ef858d04b6 0x1e6126894703b2)) (q (w 0x1fa4182828d0005 0xca403c84f5041a 0x92c2f383890842 0x136426f83830896) (w 0xb9c0ec824d128e 0x68c21d824f0c16 0x6ec1dc414183e2 0x106c64a41418282))) (q (q (w 0xb9c0a0881b0f86 0x182c12585e7068a 0x136426f8383049e 0x251c0f881a30876) (w 0x1e20a0c1d9049a 0x10ec26f814111da 0x251c0f880b50346 0x1b3a05ac1d9049a)) (q (w 0x7d40a0c6a901da 0x1fc438387c10fc6 0xa1c077865c8377 0x17f41f583b70d82) (w 0x18ea0fac24d128e 0x27463083bb04da 0x2e141db82e707d6 0xe0c27081f50842)))) (q (q (q (w 0x10ec26f84d906c6 0x182c12585e703e2 0x251c0ec844b049e 0xdfa0fac4ef049a) (w 0x150c190800307fe 0x1efc3f08329170a 0x179c0fa87030742 0x251c0ec844b0496)) (q (w 0x203a0fac1bb049a 0x93c305870b0532 0x9344a381d90896 0x1e44aa83ea851b) (w 0x136404e836309c2 0x1f6c2ff885309be 0x6ec14681f50fde 0xbc13080b509de))) (q (q (w 0x9344a381f10056 0xd2a05acc7103b2 0x3f4349866b041a 0x1dac015875501f2) (w 0xbe01781bb816a 0x28b20fac3d907d5 0xe0c0fa878906ee 0x137c27084a306c6)) (q (w 0x2774069834d0a42 0x1e043c287750f06 0x112c32281f10dc6 0x34e126894703b2) (w 0x1e2130c0f30d9d 0x48c31c8c61041e 0x251c21d84df0896 0x1bb2146c1d9049a))))) (q (q (q (q (w 0xa3408a86f505f2 0x93c30581f10346 0xd7c23788ac8347 0xa4403c845b0416) (w 0x7d404e85fd10a6 0x137c26c836309c2 0x251c32281f10876 0x41203cc1d9049a)) (q (w 0x68c03c80ab041a 0x6ec01780d304c2 0x5aa017c02b016a 0xe6c11f812303b6) (w 0x4f42388193031a 0x43c3b487550ed6 0x1b7c3b187670c9e 0x77c2a581f10056))) (q (q (w 0xbc12689470c8a 0x1c3425b8bb880f3 0x1e143c189dd028a 0x5ca05ac1f10f02) (w 0x1aa40c3813d0416 0x7c440a880d0032 0x251c0ec844b0b1a 0x182c0178079016a)) (q (w 0x152c1268645049e 0x205c277802b03be 0x166440a892f14a2 0xbc03c80b50496) (w 0x934322824f0c16 0x6601581df0a96 0x4f4386825304b5 0x4ec164800081a7)))) (q (q (q (w 0x203c082c18d068e 0x640b783df01a6 0x1e40ec844b016a 0x77c2c6854b0056) (w 0x182c12689470c8a 0x27200cc02f049e 0x1154180837104be 0x7c44d8828f0efa)) (q (w 0xbe01580190882 0xfb41db838f1065 0x15e40124079802e 0x2dc03c809d0ef2) (w 0x92c2f381d903e2 0xaec001800080f3 0x220416d8000816b 0x9400040b788aa))) (q (q (w 0x9bc2d180b7014e 0x2e141c282ef016a 0x1e43ba87c50842 0x7643be86e30ef6) (w 0x170c125861f0bce 0xbc4d8878504a2 0x1e0c3aa80190882 0x3f407f402f8056)) (q (w 0x6b404e866b06e2 0x1dbc26d88db00ee 0x6422081f10056 0xa03cc76b005e) (w 0x37c3ad81c70b52 0x110402b822f0002 0x1d8400c8769005e 0x8345b38692814f))))))))) (q (q (q (q (q (q (q (q (w 0x7c4053809d00ee 0x22fa03bc76b005e 0x1d6c511831f00ae 0x29bc0ae83d90506) (w 0x9442e1802f0882 0x65403b80790032 0xbc0f8876b00ee 0x83c22c896c80af)) (q (w 0x197a03bc4550156 0x2554355838f107a 0x5c11a83ed076e 0x19c012407994de) (w 0x11040f88079013a 0x8340ec824b0bce 0x1b02012c4550156 0xf1a033c69b01da))) (q (q (w 0x3d433c4079841e 0x2e3403c80a78d42 0x92c30f806710f6 0x2ac106824f0c16) (w 0xf84545406788de 0x19c01986ab0c32 0x83410581f1072a 0x19e01284550156)) (q (w 0x29a03cc0690f71 0xa1a053cb8d0842 0x29c3f986ab07ea 0x143423783b700f2) (w 0x2744b184e10a16 0x7c4000802500ce 0x112c125861f0bce 0x82c126894703b2)))) (q (q (q (w 0x1dc22a80ab041a 0x166c00c802f00ae 0x115402b80ab041a 0xce2012c02f0032) (w 0x4541ef402f81da 0x274232875e80af 0x115413383010406 0xb9414087630dbe)) (q (w 0x136c3ac820b005a 0x92c2cc876b0b26 0x1d82033c02b0eaa 0x2944349806701f2) (w 0xac3aa876b125e 0x166400c844103e2 0x1a52033c0250496 0x107c1ea866d01ea))) (q (q (w 0x7c43bc83f1048a 0x1e0c3c2824b0bce 0x98c25182d680f3 0x2e1405a838507e2) (w 0x1e43ba87c50842 0x92c2f380190ef6 0x251c225824f0c16 0x1e0c0b78785049a)) (q (w 0x9403381d90056 0x6ba03cc02b1362 0xbea053c8150352 0x16640d4859307ee) (w 0x269a055c1f10496 0x1b4440d88db01de 0x112c2ca40ab8156 0x15c126894703b2))))) (q (q (q (q (w 0x41205ac1df0a96 0x15c12689470896 0x7640b781df0a96 0x9141ea827e816f) (w 0x1a0a06fc7e507e2 0x37c3e1837b01de 0x5bc05b87f30da2 0x7c405584ef016a)) (q (w 0x7640ef854b08aa 0x4244ed88da8157 0x29c05b86d11036 0x29e125859903e2) (w 0x13bc05a80b70afd 0xac03c80ab014e 0x19c012801908aa 0xbcc02a40198482))) (q (q (w 0xc1a012c063054e 0xccc023832d092e 0xa7c650405586f6 0x7c41c980f508a6) (w 0x19e01580190eaa 0x26c1ac840f0ee9 0x3b434a8531079a 0x1634033866d07f2)) (q (w 0x1e2402181f103be 0xac3aa81d90032 0x26c4120802b0ef6 0x2eec3c040678056) (w 0xf3409c813d05a2 0x2d8414f869504b6 0x1e243aa81f10882 0xac03381df0b1a)))) (q (q (q (w 0x26c4015877b0482 0xef405640678056 0x69429e836d0aae 0x163444a801f11b6) (w 0x640ec824703be 0x4e40d28452803f 0x29e44a88db00f3 0x205c38982991025)) (q (w 0x19c02184b3014e 0x93c30581df0b1a 0x76412689470896 0x19c03b801918e2) (w 0x9e203bc24118e2 0x44c09d853d00ea 0x764606825b0896 0x77c2c683f30f92))) (q (q (w 0x83c03b824d128e 0x1d400f40a780ce 0x1ae460686c90d62 0x29c363836d079a) (w 0x640ef858d041e 0x90403388db034a 0x1b540d38310803f 0x1dc40b806702fa)) (q (w 0x1d600f81df0a96 0xd8444580270529 0x1a1c0d383f306f6 0x9e0ef854b01de) (w 0x2a41a382c90fd1 0x7c40ec8027013a 0x20243b780670056 0x1dc6518713102e)))))) (q (q (q (q (q (w 0x1d400f81df0b1a 0x7e00f86d50482 0xb2436281090ced 0x112c089813b068e) (w 0x77c2c681d904b6 0x1174120824d128e 0x83c00f807707e6 0x3cc36a402780ce)) (q (w 0x7e013801f00cf 0x58401681370db1 0x10b422884a9013e 0x9e23f846902be) (w 0x1b8c22584ef043d 0x251c0ec802b13ba 0xb6638801f049a 0x10c12d807900d5))) (q (q (w 0x1d600c81df0b1a 0x93a03bc20d0281 0x251c0ec844b061e 0x3b43664079849a) (w 0x12cc03c809f8d4e 0x83400c801f09de 0x294215407980ea 0x1c0c34582a103f6)) (q (w 0x1dc03c8113022e 0xb403a820b041a 0x77c2c681f103b2 0x7c638824d128e) (w 0x82c629402d8482 0x84409c84eb04b6 0x10c220814b08d2 0x1634016824108fe)))) (q (q (q (w 0x7c00c8c7103be 0x5bc09e8126805b 0x1b8c3c1878113ba 0x1f82021c24f0c16) (w 0x4ec1a380758592 0x163412d8113027a 0x251c0ec844b03be 0x1de638802d049a)) (q (w 0x1c1c35481d70a79 0x7c409e80d303f6 0x112c0ef858d0a96 0x82c126894703b2) (w 0x6c03a4079841a 0x94c1a3888b058e 0x1e4406870302de 0x764225804300ee))) (q (q (w 0x251c0ef854b0056 0xb400f8c71049a 0x1104013401b8482 0x7c4016801b0d6a) (w 0x6600f80190966 0x104200dc1b30959 0x19a4011828903da 0x7e4057847108b6)) (q (w 0x1d4c3a5874d0cce 0x1ce43a3874f0e8a 0x191412580190056 0x1004127860b049a) (w 0x4e41448176803f 0x1fc441c80af08b6 0x1fcc3f787f70bfe 0x18c00f8061024a))))) (q (q (q (q (w 0x7e120824d0c8a 0x239c011c0690e85 0xdc43a38745013a 0xc0400c8441026a) (w 0x7e120801f08aa 0x1b6c39b84ef0479 0x199c00f80190e8e 0x4ac0e040278032)) (q (w 0x9344a389fe805b 0x10e1b5824f0c16 0x10a03ac0c5081d 0x1d41c8853505a6) (w 0x18c015878313ba 0x7fc5f4810c80ef 0x53c20e809b0166 0x105c29a803f081e))) (q (q (w 0x206400080750722 0x9e120802700c6 0x1a4203cc0850291 0x1a435b83d501da) (w 0x43a384550602 0x941c880190e8a 0x61200fc027003e 0xde40ba875d00de)) (q (w 0x7c0a8841301ee 0xfb200fc02700c6 0x902012c23704f6 0x64096401f803e) (w 0xd2a037c01f004f 0x1d543b5866b039a 0x5c403c40858056 0x245203cc10b05c6)))) (q (q (q (w 0xc6403c827b15d6 0x24405081e90636 0x88c0f38061003e 0x1bfc050843680f3) (w 0x27627781d107b2 0x1b42052c07500dd 0x43418f86d505fe 0xa24000841100ee)) (q (w 0x21404d81a5074a 0xfc07e840f0886 0x2941c88535082e 0x18400f80f301f2) (w 0x18c03c82510ba2 0x30bc531407780de 0x1de03b824080f3 0x612042c4410269))) (q (q (w 0x3dc1c081750812 0x544031814f06f2 0x7e03b801f00de 0xaf2037c0210051) (w 0x1d74207831f0e66 0x7c0f18129005a 0x4c400c875300c6 0xc0401080290032)) (q (w 0xb61208019003e 0xa2404d839d074d 0xbc34883fb081e 0x1d0c1b586b701da) (w 0x5c1c8874511ce 0x1ce403787530042 0x640158301003e 0xd24068402f805a))))))) (q (q (q (q (q (q (w 0x6400f8021005e 0x7ca016c241005a 0xc6c16984990942 0x7ba017c3490a52) (w 0x5dc15c841d15b6 0x14d403c89f3007e 0x249201fc01f00c2 0x6dc0f482e103ca)) (q (w 0xcfc179801b0632 0x7c01f800907a6 0x10c3f8400980c2 0x22c3b085ff0fb6) (w 0x1841c8853505a6 0x268201fc06300ea 0x8a40db84cb0a32 0x1f9c17181070ca6))) (q (q (w 0xfc1a485290822 0x1004031802d003e 0x88c0048028807f 0xc040318401007e) (w 0x26120802d003e 0xfe20684c90341 0x180c01f806306f1 0x7c22084271642)) (q (w 0x26016800902a2 0xa2a00fc0c1009d 0x7e4025402d80e6 0x3e444585510e8a) (w 0x4fc14f854b068e 0xd4c163824b03be 0x1d4c3a5874d0352 0x1b6c3a3874f0d66)))) (q (q (q (w 0xc0400c87390e6e 0x13ea01fc0090056 0x28b40b782bf063e 0x17fc3f881a905be) (w 0x1d843f987f70fde 0x934322802b0ef6 0xc7c0ce40438012 0xb4c14481c9062e)) (q (w 0x27740b782bf062a 0x1e143c187810f12 0x92c30f802b0eaa 0x12e004824d0c8a) (w 0x1ff440a831d1019 0x152c02b824b0c3e 0x12fc1aa404f83be 0x12c07980f901fa))) (q (q (w 0x2401f81250086 0xfc092804300ce 0x12e015837c8087 0x1d8c3b3802d0dc1) (w 0x328c025804f1116 0x16415589db0322 0xac021804100a6 0x206400481df0a96)) (q (w 0x14c02d402d807e 0xb4120403f8082 0x10e0598704805b 0x3b4334829f07e5) (w 0x64015873901de 0x13e00480190d6e 0x182c01789dd0481 0x90202dc783049e))))) (q (q (q (q (w 0x14c44582c1070e 0x1e0c025805b0082 0x1dec0ef83490a96 0xac3aa87810e2a) (w 0x16e027802d0012 0x1da4017864f0481 0x3e40e6402f805a 0xbc4ad83f300c3)) (q (w 0xc043b7806d0ec2 0x24127860b00b6 0xafc120402f809e 0x5bc449853505a6) (w 0x194a031c7f10fde 0x268430883a50136 0xa24449839113e6 0x14a418d824101f2))) (q (q (w 0x174401680630692 0x13c017808b04a2 0x2540da402d8012 0x84c1f9866080db) (w 0x1a1c0d3819080e7 0x3e440840759946 0x1b403a80f300e6 0x22c016804100a6)) (q (w 0x13c0ef854b005e 0x13a016c00900b6 0x2082016c02d1032 0x13cc0ab807b05da) (w 0x17d430d843d09b2 0x251c16685430476 0x77c126861f0a96 0xbe0d483530496)))) (q (q (q (w 0x6a40ef854b0599 0xbdc169843880b7 0x1ce0b782a71176 0x110423c828905ed) (w 0x168c46c829a80ef 0x5c011839080f3 0x1d1c22a83010042 0x643a9802d0676)) (q (w 0x5e00c87450482 0x190404383c500d1 0x77c12583910a96 0x115418083710922) (w 0xcec00b84410832 0xc7c0394023805a 0xa1c1c8854b0c16 0x1de403481df049e))) (q (q (w 0xac3aa877d0f06 0xcec22a80090602 0x1324105825c812b 0x7dc02f84c50402) (w 0xa9c0628af1076a 0xcdc03c82fc80bf 0x1aa4178831f061a 0x1b3c07780ed0d02)) (q (w 0xe44138836b07fe 0x1154004830100be 0x254011833b0882 0x1c1c3fe802d002e) (w 0x69416640798fc6 0x86465784ab099e 0x5bc05986530dee 0x1a43af86f50d3e)))))) (q (q (q (q (q (w 0x6402f82490722 0x106456284550602 0x168404a80230882 0xa1c18f81df0a96) (w 0x1e41258641078a 0xb419d80170012 0x17e44983908047 0xf5c03a80690082)) (q (w 0x1b542a580ed01de 0x20243c487e903be 0x24180802b0046 0x5e00b802d08aa) (w 0x19e40d2846f121d 0x84c1f9806b05a2 0x1b1c07683d70d42 0x1dec0b7805b0fe6))) (q (q (w 0x1fdc3f586f90fe2 0x6401580170ec2 0x5e01684550012 0x1dec3f9816f00b5) (w 0xac3f586f90fe2 0x3bc1fc40238032 0x5e00b824080f3 0x1d543b5806106a5)) (q (w 0x3f44ed40618056 0x24015804b058e 0x110420c84910272 0x16c2184095805a) (w 0x2963e983c102de 0x29e06183430635 0xa2423c80f90149 0x2540c98041014e)))) (q (q (q (w 0x11ec1b5811700c2 0x17442a58947010e 0x77c12683910272 0x641b8849104a2) (w 0x106400b84550012 0x13e027802d0882 0x3f40e683f30cd5 0x24015875501f2)) (q (w 0xedc03b4061802e 0x1cc1c8877901a2 0x93c2e8854b0c16 0xac3c1825103be) (w 0x1ce01683490012 0xa9c05f821305e9 0xd4423c869e80ef 0xa24128824b0ba2))) (q (q (w 0xe441f782811062 0x3441db85b900ee 0xd24030807301f2 0x9040168017009e) (w 0x8f200bc01700ce 0x9043a386db0cce 0x6439b801709de 0x904180806e805b)) (q (w 0x1472027c019002e 0x7bc25589ed054a 0x20f403f827c80c3 0xedc00e84d709b2) (w 0x2ba40c9846109c2 0x56409c8165147e 0x22ac180809117c6 0x19140ef854b04a2))))) (q (q (q (q (w 0x2400b824d128e 0x1d84097820b0c9e 0x1cdc3aa876b0ece 0x2400c802b0dbe) (w 0xb1c1e4874280e7 0x1ce43a786b30352 0x1de00480190056 0x2cc34a83bf0c25)) (q (w 0x224c07583910136 0xac3c1877b007e 0x77c2a582510ba2 0x55402f407f8012) (w 0x64c270823b0082 0x2f8c09c8a3f031a 0x1dc04883530416 0x5c00481df0a96))) (q (q (w 0x1fc02b83e500bf 0x77c127854b0c16 0x1cc03b800909de 0x30aa039c241002e) (w 0x16a03bc7050082 0x1b6c3a3874f0d66 0x115400c802b0e72 0x24a03fc00900e6)) (q (w 0xefc65b869503c2 0x941c88069076e 0x1df43b9877b11ea 0x90422a83010056) (w 0x5c039807f0002 0x24e0628a0e810f 0x25618585910429 0x24c1c88069077e)))) (q (q (q (w 0x17841e7820b0c32 0xc0400c81a906a6 0x187c22a84ef0012 0x1a2049c0170496) (w 0x9407683910c92 0x1dac40a803f0da2 0xac04988010f56 0x412084550602)) (q (w 0x152c043807300fe 0x9600b800903be 0x2401280230ec1 0xfa012c07308aa) (w 0x1d543c18c2b02b6 0x77a034c0090056 0x1ce0d480bb00ee 0xcc03f800900d2))) (q (q (w 0x13e0278025804a 0x7ac02980830c11 0x224c0e5821b043a 0xac06280b907a6) (w 0xc0401488190012 0x8944444069802e 0x70c159843317fa 0xa1c18f86d714da)) (q (w 0xedc40c800900d2 0x13c18080290b72 0x182034c025002e 0x234c51b8adb0412) (w 0x1104034847f0a26 0x9418080290b72 0x1b2030c017009e 0x2064031804100a6)))))))) (q (q (q (q (q (q (w 0xac3bd8761009e 0x281a027c00900c2 0xb1a029c1a5153a 0x14c22088d30272) (w 0x1dec3f8816f009e 0xac01280610ec2 0xdba012c0170012 0x26c09f8133056e)) (q (w 0xb1c14489150722 0x276c18b889301d6 0x152c0e480a1007e 0x67c41382d305d2) (w 0x12c3c08819019e 0x1df43b987390f06 0x6401587550dc6 0xe4201fc009002e))) (q (q (w 0x72c0b280c508c6 0x82c0398be302b2 0xac3b5812f0c9e 0x2064012803f0012) (w 0x15fa025c017005a 0x12c012803f00be 0xb600b802d0122 0x90201fc0270049)) (q (w 0x6435b402d805a 0x3a40d287048097 0x27cc0738a6d0082 0x77c014809d07c6) (w 0x250440c83490012 0xb400b803f0602 0x25040124029804a 0x201c044887e805b)))) (q (q (q (w 0x1b84349865b00b2 0x1cc07c80010416 0x20643ac876b06a6 0x18fc2e8802d007e) (w 0x5741c880090056 0xfe00b80250052 0x1b44027ccfb00b5 0x15c22a801901e6)) (q (w 0xfc01681df0a96 0x24126894708f6 0x5c012802902ba 0x3f407d402d8482) (w 0xac220806f146e 0xc0454080090032 0xa40128349140e 0x26120802d002e))) (q (q (w 0xb9c11582b706e5 0x5441f4800e802f 0x9606288be801f 0x9442e180090eea) (w 0xa601580190e72 0x1c242b8839b0285 0xe4416e830b031e 0x1e0c4ee82e70052)) (q (w 0xabc2e1860b076e 0x1e04128824f05b2 0x1dd439c87c5009a 0x64015877d0f0a) (w 0x3d434840298012 0x2340fc83cd0cd2 0x643a787530496 0xaa2016c0290012))))) (q (q (q (q (w 0x111c092403f810a 0xfc00484410892 0x199c00b402d805a 0x1d3401087470db6) (w 0x182c1268947070a 0x5e0048019049e 0x8cc00e82bb0539 0x115400081810006)) (q (w 0x94415785c3002e 0x1cfc3a3802d011a 0x640048bfb0e9a 0xc4c3a140178732) (w 0xa4c024401d8e96 0x6b400181810aa6 0xbbc09080010616 0x187c2e1801d08aa))) (q (q (w 0x92c0468251055e 0x11043a680170722 0x1d1c3a7873f17f6 0xa400480190db6) (w 0x19ca000c02d09de 0x35413980ef1132 0xadc22281ad0a86 0xa2415882ad00d6)) (q (w 0x14441d984e10416 0xedc1c281170a12 0xa1c15785c3128e 0x2adc1b18251049a) (w 0x14432e80c50012 0x257c16281391126 0xb41118029156e 0x406280c70012)))) (q (q (q (w 0xfa428383b0802f 0x5c0a88429084e 0x11040168001018a 0x167c01b8be2802f) (w 0x32dc00ec2250166 0xa1c1db8be50053 0x6ac1b9403f8012 0xcbc07a8101048a)) (q (w 0x10ec01f865d066a 0x1f0437687bb0f7e 0xe4422080010892 0xfe0168009002e) (w 0x2fc408d83130d3d 0x11042248091003a 0xedc19480090722 0xfc19482d9045a))) (q (q (w 0x5c1c8824b0bce 0x190a00bc001005a 0x31c0628ac302a2 0x1924181401d8012) (w 0x4e4561809b0166 0x203c3c388150542 0x741c880090f86 0xb600080170066)) (q (w 0xb401fc4410891 0x400b8033003a 0xa8c3f740018012 0x5e00c87450012) (w 0xeac105805106ad 0x93432280170852 0x31400e81630fee 0xac3bd80190e8a)))))) (q (q (q (q (w 0x1a8410984fe802f 0x20e433c80f517a2 0x1d1404287f703fa 0x1ee4015877b0032) (w 0xe4412586410c3e 0x400487f3002e 0x12605887da805b 0xa8409c8ac30136)) (q (w 0x243dc87ef0522 0x643a282510ba2 0xb40b1803f0fe2 0x1d143f980170722) (w 0x600480190002 0x6a41a989e300f5 0x2fec31187530042 0xac39c80090002))) (q (q (w 0x1c1200bc0190e9e 0x33ac184402d99d6 0x240158017018a 0xfc0d4802c807f) (w 0x5c062800103be 0x2419e875a805b 0x13600486c0807f 0x1a52029c7050441)) (q (w 0xe5c1db83bf0052 0x24015877505b2 0xa60168391002e 0x40ea83f50389) (w 0xa401683910012 0x188c1df858e80b3 0x164194835305b2 0xa401683910032)))) (w 0x598002 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,131956428660782),(1,481935193277063238),(3,927842139089559599),(4,207),(7,8523413694331284283438),(9,98967590600851),(11,1080987068085985377),(12,55),(13,75264524556531677361709102),(14,118209782104110),(15,12282110087),(16,119309226369078),(17,8855446017778651717679),(18,12323397936967274070095),(19,1843382),(20,8855446024926618460224),(21,193),(22,8855446079902334197857),(23,164715775534348383814211602501986215649314),(25,16107331696),(26,1013428677844017325),(27,75263602088707657959678102),(28,118211527385238),(29,1941675),(30,8892366588004559020166),(31,5234876459),(33,130872972170701066195034126),(36,846818690960313587761997799446),(37,1491100),(38,1278030),(39,3164335703449837123832099264389154),(40,9731956782),(41,3712052363661472594808757591334926),(42,7464753769368126177029977337618449),(43,1360219033223684131),(44,74962256289213456732528737),(45,279805280176537693578814898210),(46,9597673518),(50,1360113478899384334),(51,16644841592),(53,4362534960),(54,8264789916149141069838),(56,69521130762151811252486191),(58,91283049614549384029397006),(60,1187904),(62,136905305563302),(64,15906488491),(66,1117024664486862894),(69,1117019163707097185),(71,1103512215934927056),(72,1121528264047124661),(74,2434136769765792564883480614715416),(75,8560329705974331457736),(76,107212048482320),(79,15435874328),(81,32342123337935603393560593),(87,108203325485551235583762470),(88,103367400792108542871592982),(92,136903627563161),(99,118209782013998),(100,1085491219483205826),(101,873798943158386734),(107,9150512885655724105786),(108,4169428079254035374094),(109,100616522227758),(112,9187564045975429062872),(113,8701708381787010991888500267868182),(114,8854941590977664901134),(120,96768433111086),(128,8265105228602035347534),(129,616566985868011711553083981870),(133,1121520016837673154),(140,1612415116274950179),(141,8486511197880870289497),(142,1597611),(143,1121528813870235793),(144,297139765346468063436345835554),(163,8264825971336050040848),(167,93469629595694),(168,127005875298350),(169,9150593972435423985728),(172,8486331036855224827951),(177,9187487455639067426862),(179,75264155639667901020430382),(180,544971292194054161),(188,11544125578),(189,1040432131384459310),(191,103371644007129451894333462),(196,594257162170635459568094158895),(197,3288653839),(203,5050891984896494409902851449733174),(204,97317987409966),(205,94019452526638),(216,66526963753040),(220,61151262878699353175269125449089949710),(222,75264192600716640590700591),(223,127558852468782),(224,8486322022506594091054),(229,8486326515111373619247),(230,1116976274834145337),(231,74962293209700666021568558),(233,78620316254224),(238,123155839189016),(239,432),(240,12081062034),(242,1121514516997644435),(256,116010826260627),(264,9187564043223227007144),(267,58034047809302028981575737),(273,136901479964718),(275,74962293209700666021363758),(278,1585320400987488281),(280,7342529416892083051268122754900002),(288,114),(289,103371644007116257754800150),(290,6510313560),(293,413),(294,420),(296,428),(298,424),(299,886401642377635721902182555727),(300,481935743771099215),(305,3689767698990916796488),(308,3689781211439066349640),(310,1824012830304206920),(315,118210788769938),(322,4243215057748501389391),(323,6510280784),(332,7342529416892083051269772156559394),(335,1116998272919207993),(337,59487618297960308521250482874301079598),(343,6510313552),(350,66526963761232),(354,116010759012502),(355,26391433527334),(358,747746615026361894596247896098),(359,508963937799495697),(360,66527433523256),(362,454635022720153215127120197213664087130129),(364,62128917250127),(366,8486466157489234174016),(371,1630361895557636173),(380,109412029908202684592807978),(382,124528251687765581851271193),(385,463919145969901590),(393,3948067152569081397327),(402,69521130482871455388450832),(408,747783488887439358040958427174),(416,927827294809759832),(423,1121528813870391501),(425,62126769504303),(429,1085497267669303441),(434,56826525286097205461726660409856114694),(436,11142315338119445266446),(438,8892123343589384847416),(445,11142189240628413808657),(453,463918595677175822),(454,132502560841774),(456,1753174),(457,132503030603822),(463,356561491731969616492093907023),(465,1540279456911474710),(468,103371644007129451826987030),(470,968389931717550246),(471,1117010365801832537),(481,616566985868164851538708660368),(487,202317723639856),(488,1040455772025577518),(493,111226488575804151412940865),(499,9187564043225508987072),(508,1278016),(510,8486326515111373692975),(514,1117025214175485998),(515,12416524334),(517,62265066808017147323080719),(522,100952906816085069752877070),(530,1085494518152093742),(532,1040449723772100654),(535,10067468334),(536,131956495745048),(538,8265006121922443001902),(543,8486470661088258187311),(544,227),(547,12282028078),(548,8523413693231168675886),(550,1085458779393343534),(551,14429511726),(573,24832032869),(608,1657386792259289136),(649,136905372786883),(655,1121528812863414441),(662,8855364976076176875535),(677,3547439),(695,3689592034413173293062),(703,16107970672),(718,3383355),(719,1121496924475826326),(728,1035908187906162790),(736,3481935),(737,3514703),(740,8486475167988299972808),(744,3514711),(749,109411771653779054783848495),(751,109411734719758510718410799),(752,1855545175393804336),(767,1035951067315855456),(768,100614844530774),(782,15436882022),(785,4464621025927287545903),(787,13355924648408021327914),(790,3481963),(799,28724166703),(801,8486470661086043586694),(819,1035927977571672118),(830,12322933991431280402446),(838,684627416971264024),(857,100059182391339),(865,702640714290831409),(887,927821796849270862),(898,130872972157190267312922638),(921,9150404798711757217846),(1044,196819561537571),(1047,1441187618644942865),(1075,3481959),(1097,14429905038),(1101,132506722082992),(1108,6715272446999947296814),(1109,3514721),(1119,12323397936965059477583),(1121,3481903),(1122,8117522254519789093010),(1147,7158160941804285935750),(1174,972895731307700371),(1181,3481969),(1187,3449203),(1199,8855486620552029077654),(1261,1080969473349263407),(1270,1121528813870252205),(1278,1121520016703504534),(1289,1085494518957400233),(1302,13208413754460270772294),(1306,8486150848334338334799),(1324,1228815),(1364,972895730301067417),(1371,8486470663288824971398),(1377,100616455241874),(1378,15503646855),(1379,1121523315238314134),(1389,136904768413877),(1409,112443752355270242096283730),(1471,9150634525731381903510),(1480,968374534997622918),(1489,1008923428546789520),(1519,7600923328665922953231),(1520,1117015867252736089),(1521,101167352152230),(1524,8560298174177856389209),(1538,1117015863360421977),(1570,1121523862846480534),(1579,8265136755452319170704),(1657,9150512881256066572303),(1658,100949106403997718168084494),(1661,85765866774571)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2400952 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x1eec02d816f005d 0x643ad87c70dda 0x1c4c090402f8012 0xbc19481a90c46) (w 0xa4000805908aa 0x3bc5f480e2805f 0x8140b2809b0166 0x1c0f0815917c6)) (q (w 0xac31f86c10122 0x41a9820b0012 0x8b404a40598722 0xd4c2f0832905b2) (w 0x6a4125861f079e 0x115401f82cc80bf 0xf3c02b805f00b2 0x77c455861f0a96))) (q (q (w 0xbc277863f0496 0xb41c880290352 0x5c00080190056 0x1b440768188802f) (w 0x5c3c287c30fca 0x5e00480010056 0x1b1c1a9821303b9 0x4e407783308053)) (q (w 0x1ee43f9809117c6 0xb600c87450012 0x1fdc01684550045 0x152c10586c70052) (w 0x1dec3f981df06a6 0xac00080170ec2 0xfc02d40018482 0x243dd86ed0032)))) (q (q (q (w 0x8e0138000802f 0x219c260818b08bd 0x11c419680d90c3e 0x19b416e859d04aa) (w 0x1d543ba87810f12 0xa61c880090056 0xac3c082a30f11 0x1b0c035402d8012)) (q (w 0x804079820b005a 0x31455b80fd0c86 0x219c0118001018e 0xa2016c00904aa) (w 0xa5c2b7402981fa 0x1f0421d80af145a 0x11c441480090032 0xf6a017c25510ce))) (q (q (w 0x24ec238802f04ae 0x3f4033825510ce 0x1ac109809e805f 0xbc409867f035a) (w 0xe4423d802901fa 0x41268947005a 0xa141e084308053 0x206c3f2801d0722)) (q (w 0xa401987c3101e 0xa600480010046 0x60a016c0fd0001 0xd4449808f0336) (w 0xb142e485090586 0x24b44fe895f0766 0x7406281e50026 0xbe111800907b2))))) (q (q (q (q (w 0x1343308a5901b1 0x26c05886c48067 0xe44079804d0066 0x1744013802d005e) (w 0x1874000802904a2 0x904000857f0002 0x190c0188ac28053 0x24062843f04ee)) (q (w 0xc629680e4805f 0x115c16740338ed6 0x11c33e80650d9a 0x40798661009a) (w 0x230c2e0802b13b6 0xcc014802d04aa 0x24015802d13b6 0x8c04280298052))) (q (q (w 0x11040078166805b 0xa40a8800900fa 0x6e2007c023005a 0x1e44ed866d17be) (w 0x18fc2e187750052 0x954461893b0056 0xc2011c009001e 0x1dac015800913b6)) (q (w 0xf3c027402d81fa 0xc612a893b0352 0xc433580550ed1 0x15c07e80f3002e) (w 0xa422a80190046 0xac31f85c30002 0x3c12a88c31276 0x6000800f005a)))) (q (q (q (w 0x6401581bf0205 0x842007c00108fe 0x42c28f80e10956 0x5e23f8adb069e) (w 0xa7c34883cd06d9 0x6401587450ea6 0xec11340238002 0x3d41c980230002)) (q (w 0x8e000838d00a2 0xaf41c88733117d 0x95419585c10362 0x1cfc3a980210cd2) (w 0xa600480190e8a 0xd041d780c70115 0xa407686c70012 0x1740bc814e805b))) (q (q (w 0x73a002c00501b6 0x12640d280f10942 0xbe416d806b02da 0x1a843ed87f10426) (w 0x1ee43fb87ef0bfe 0xb4002808b0ef6 0xa4000802b080a 0x2412a862d0046)) (q (w 0x1acc17c87428047 0x1d2c12a862d0e9a 0xb600480190e7e 0x1d2018c37b0cc1) (w 0x24015878919e6 0x3041fe80ea8067 0xb400f808a806b 0x17fc2ef87f0803f)))))) (q (q (q (q (q (w 0x18b43b087b90fb6 0x1c201dc00904aa 0x19ca01fc0090056 0x28d2027c69b02d2) (w 0x3b40274055873e 0x6c41a0803f00aa 0xec00f8033077a 0xbc1c881df0a96)) (q (w 0x7e0048023005a 0x113407781510d6d 0x8e000801900a2 0xec40bd80dd0471) (w 0x11240628429075a 0x5442208a1308da 0x2401580230052 0x1a0200fc001003e))) (q (q (w 0x4e43828369034e 0x3144498ac30082 0xcac20a40238a96 0x1adc0778669008e) (w 0x1cfc3a182550b82 0x7c00480190e8a 0xc7c17e86888053 0x407a8c05050e)) (q (w 0x1b5407783f90496 0xb607786c701de 0x17041c883b70049 0xcac12a8153057a) (w 0xac3ba87890cda 0x9601680290012 0xc7c19582fd0cbd 0x13c1c88be10362)))) (q (q (q (w 0x3b406b80330046 0x7c0008009000e 0x92c012802d0052 0x14a011c1df0a96) (w 0xa2402381a70656 0xe440598aa90cc2 0x1b041db83bd180a 0x8c36a80090682)) (q (w 0x940168029003e 0x19e4023806c8047 0xb4011877b0f72 0x7e004802b003e) (w 0x3cc00f402381fa 0x6645bf84d0804b 0xb1430084070192 0x2adc006820106ea))) (q (q (w 0x241cc80c5003a 0xf04142400d8002 0x13436686890d8a 0x1014002800d0722) (w 0x9c012800101f2 0x5ec11c4005803e 0x109424180c50852 0xac00280f9037e)) (q (w 0x19c00f80270002 0x7344174005803e 0x69c021400d8cd6 0x1d6c335800d008e) (w 0x152c018400d8012 0x1b0467d802983be 0x166401283f9001a 0x8c004824b03be))))) (q (q (q (q (w 0x1600f8027000a 0x5b4173862704c5 0x22a40e086670e9a 0xf2c1c888bf017a) (w 0xe140768691045a 0x19a41958287055e 0x2439f874701de 0x1cdc2ce85e70042)) (q (w 0x95431685c10032 0x8b42278390801b 0x1a4407786690656 0x16742f3800d01da) (w 0x6439b87450e7e 0x1a9a006c00f0012 0x7e34d865f19ea 0xd741d985071135))) (q (q (w 0x66400d803d0072 0xdd416280130c02 0x10bc55b81e50402 0x241cc80c5003a) (w 0x342238223001e 0x3bc002800101e6 0x18ec21d8b028047 0xdac1ff826d0f82)) (q (w 0x1efc0e987b7066e 0x8b4122805505d6 0x3ac020801f077e 0x2406588f702c6) (w 0x111c07680ef09de 0x92c2f38391001a 0x251c23d82550b82 0x14079800f049a)))) (q (q (q (w 0x2c4353400d8046 0x5fa012c69b0d3e 0x122013c2510ba2 0x9c080811b077e) (w 0x34217809b004a 0x8c1c882510ba2 0x3cc007800901da 0x8c43a6400d800a)) (q (w 0x12cc12a862d0cce 0x1d1c36d873709de 0x8e00c8001000a 0x8423f84410379) (w 0x11540cb80010032 0x34259802b0046 0x640108001000a 0x2e8c62b88c48043))) (q (q (w 0x534622821113da 0x72c561847f158e 0x1c00080ef018a 0xefc18140238012) (w 0x96377868d0b62 0xcdc175836704c5 0x91414382430746 0x17443dd81010ce6)) (q (w 0x9e1c8800904a2 0x7a016c1470649 0xb4023832b045a 0x92c2f380ef004e) (w 0xe4400482550b82 0x1ee402487ee803f 0x94404d85d1003e 0xe4400480070396))))))) (q (q (q (q (q (w 0x11041e1401f8046 0x3b4011801f01de 0x1400080f30056 0x7e00680090042) (w 0x1c00f8ac50069 0x1e004800d0042 0x241a083b7006d 0x2cc2cf820701ea)) (q (w 0x14003804b044a 0x3600380f90d8e 0x7e01580c50869 0xe341c98081099d) (w 0xefc1168341063e 0x179c00080090d12 0x108c00f83910496 0x7e00680070096))) (q (q (w 0x7e00f80070d8d 0x24b400980c90035 0x400e83d903ca 0x14003804b0446) (w 0x6e003804c8027 0xa1414880cd0145 0x1d9c1d486930ed2 0x1744004866b0ebe)) (q (w 0xa64367401d84a2 0x12cc12a862d0043 0x954433811909de 0x3f41fc801d0d9a) (w 0xe4400680070002 0x9344a3847b0036 0x3c00f8013000a 0x1c025400d800a)))) (q (q (q (w 0x1b2401086cc801f 0x12cc35c82550c5a 0x13408c84ef0002 0xbc1c8825510ce) (w 0x3c002800d000e 0x47c0158110801b 0x12c00080090172 0x3e0028007001a)) (q (w 0x4004802b07cd 0x4c00b800e8027 0x1c006804b0002 0x92002c241000a) (w 0xe44004809b0166 0x2c00880151722 0x1e00280190e7a 0x26419580030f4d))) (q (q (w 0xa443ca811d071a 0xe44004878d0f46 0x400880151722 0x1439e87990016) (w 0x1e6400381cb0032 0x1439e80150016 0x3d401440038032 0x85c3d3816f01da)) (q (w 0x1ecc23783bd05a2 0xc28983d1012e 0x43cc8b910722 0x99413a800b04d6) (w 0x6439e80150022 0x1e343ac802b0ee6 0x9a2001c009000a 0xb541b28259070a))))) (q (q (q (w 0xe2c1918327008a 0x1e543d382db0626 0x1b9c000838d0132 0xa44211811d0f3a) (w 0x6439e8b910722 0x9442e882550b82 0x4400580150006 0x24002878d0f46)) (q (w 0x2c404d81ca800f 0x6439e8b910722 0x2c00a82510ba2 0x243c687a30022) (w 0x9040028795000e 0x102c0d2835a800f 0x176c1b482c70942 0x18b43ca87a702de))) (q (w 0x4e40ef82550a96 0xc00383d108da 0x5439e87590f1a 0x9ac00582650022) (w 0x640048001000a 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1.H2 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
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
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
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
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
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
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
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
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 37] (by decide))
  have Z1716 := (m.upC 33 0 [32, 41] (by decide))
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
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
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
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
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
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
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
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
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
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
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
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2937 := (m.lowC 56 0 [57, 60, 48, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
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
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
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
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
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
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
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
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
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
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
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
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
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
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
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
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h6 h13 h20 h22 h26 h30 h55 h59 h62 h79 h80 h95 h125 h126 h128
  have u6 := posOk (f:=f) (i:=6) ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mpr h6)
  have u13 := posOk (f:=f) (i:=13) ((cell (p:=z) (x:=12) (s:=0) (by decide) (by decide)).mpr h13)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u5 := (R u13 (R u6 (R u1 Z199 1) 6) 13)
  have u70 := (R u6 Z247 6)
  have u77 := (R u13 Z618 13)
  have u14 := (R u30 (R u13 (R u6 Z679 6) 13) 30)
  have u15 := (R u79 Z724 79)
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u94 := (R u30 Z1500 30)
  have u34 := Z1712
  have u98 := Z1713
  have u61 := (R u125 Z3124 125)
  have u63 := Z3230
  have u127 := Z3231
  have u123 := (R u127 (R u125 Z3253 125) 127)
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u121 := (R u127 (R u126 (R u125 Z3151 125) 126) 127)
  have u117 := (R u127 (R u126 (R u125 Z3152 125) 126) 127)
  have u109 := (R u127 (R u126 (R u125 Z3153 125) 126) 127)
  have u93 := (R u127 (R u126 (R u125 Z3154 125) 126) 127)
  have good : Claims4 f s2400952 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z4145,(R u1 Z9 1),(R u1 Z9 1)⟩,(R Z1388 u95 95),Z2331,Z3792⟩,⟨(R u65 Z434 65),(R u98 Z1739 98),Z2679,(R Z3913 u117 117)⟩,⟨(R u80 Z814 80),Z1958,Z3111,Z4004⟩,⟨(R u82 Z1115 82),(R u34 Z2122 34),Z3543,Z4073⟩⟩,⟨⟨(R u1 Z103 1),Z1427,(R u63 Z2399 63),Z3828⟩,⟨Z520,Z1778,Z2753,Z3931⟩,⟨(R u82 (R u65 Z866 65) 82),Z2013,(R u63 Z3236 63),Z4022⟩,⟨(R (R Z1180 u95 95) u119 119),(R Z2191 u59 59),Z3619,Z4091⟩⟩,⟨⟨Z300,(R (R u30 (R (R (R Z1525 u14 14) u22 22) u26 26) 30) u62 62),(R (R Z2539 u117 117) u121 121),Z3858⟩,⟨(R u79 Z555 79),(R u34 Z1813 34),(R Z2884 u55 55),(R Z3949 u14 14)⟩,⟨Z937,Z2041,Z3327,Z4039⟩,⟨Z1223,Z2233,Z3684,(R Z4109 u117 117)⟩⟩,⟨⟨Z345,(R u34 (R u1 Z1668 1) 34),(R (R Z2620 u55 55) u59 59),(R Z3896 u14 14)⟩,⟨(R u13 Z637 13),Z1882,Z2965,(R Z3986 u93 93)⟩,⟨(R u82 Z998 82),Z2063,Z3488,(R Z4056 u93 93)⟩,⟨(R (R Z1286 u93 93) u121 121),Z2259,Z3745,(R Z4127 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4149,(R u65 Z26 65),(R u65 Z26 65)⟩,(R (R Z1393 u95 95) u123 123),Z2368,Z3801⟩,⟨(R u65 Z447 65),Z1746,Z2690,(R Z3918 u14 14)⟩,⟨(R u80 Z818 80),(R Z1983 u55 55),(R (R Z3118 u123 123) u128 128),(R Z4008 u117 117)⟩,⟨Z1132,(R u98 Z2145 98),Z3577,Z4077⟩⟩,⟨⟨(R u65 Z126 65),Z1433,(R Z2457 u16 16),Z3832⟩,⟨Z532,Z1790,(R u126 Z2793 126),(R Z3935 u117 117)⟩,⟨(R u82 Z903 82),Z2019,(R u63 Z3270 63),Z4026⟩,⟨Z1191,Z2200,Z3635,Z4095⟩⟩,⟨⟨(R (R Z321 u5 5) u15 15),(R u63 Z1566 63),(R u34 (R u18 Z2560 18) 34),Z3864⟩,⟨Z562,(R u98 Z1836 98),Z2904,(R Z3953 u14 14)⟩,⟨Z948,Z2045,Z3337,Z4043⟩,⟨Z1228,Z2240,Z3716,(R Z4114 u109 109)⟩⟩,⟨⟨(R Z378 u16 16),(R u98 (R u65 Z1694 65) 98),(R (R Z2642 u119 119) u123 123),Z3901⟩,⟨(R u80 (R u79 Z755 79) 80),(R u34 Z1911 34),(R u126 Z3003 126),Z3991⟩,⟨(R u82 Z1009 82),Z2070,Z3495,(R (R Z4060 u93 93) u117 117)⟩,⟨(R u82 Z1328 82),Z2268,Z3760,(R Z4131 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4155 u121 121),(R u65 Z30 65),(R u65 Z30 65)⟩,Z1404,(R u126 Z2374 126),Z3808⟩,⟨Z498,Z1763,Z2699,Z3923⟩,⟨(R u80 Z829 80),Z1991,(R (R Z3122 u123 123) u128 128),(R Z4012 u121 121)⟩,⟨(R Z1153 u55 55),(R u98 Z2154 98),Z3587,Z4082⟩⟩,⟨⟨(R u65 Z130 65),Z1439,(R u80 Z2474 80),Z3839⟩,⟨Z542,Z1795,(R Z2802 u117 117),(R Z3941 u14 14)⟩,⟨(R u82 Z910 82),Z2026,(R u63 Z3274 63),Z4030⟩,⟨Z1211,(R (R Z2219 u111 111) u123 123),Z3642,Z4099⟩⟩,⟨⟨(R u79 Z334 79),Z1606,(R u98 (R u82 Z2586 82) 98),Z3880⟩,⟨(R Z587 u16 16),Z1850,(R (R Z2910 u119 119) u128 128),(R Z3957 u14 14)⟩,⟨Z961,Z2052,Z3388,(R Z4047 u121 121)⟩,⟨Z1233,Z2250,Z3722,Z4118⟩⟩,⟨⟨(R Z402 u70 70),(R u34 Z1719 34),Z2652,Z3905⟩,⟨(R u80 (R u79 Z806 79) 80),(R u34 (R u6 Z1923 6) 34),Z3085,Z3995⟩,⟨(R (R Z1044 u5 5) u22 22),Z2083,Z3506,Z4065⟩,⟨Z1341,Z2275,Z3764,(R Z4136 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),(R Z4162 u121 121),(R u1 Z99 1),(R u1 Z99 1)⟩,Z1423,(R u63 Z2388 63),Z3816⟩,⟨(R Z510 u66 66),Z1768,(R (R Z2721 u55 55) u61 61),Z3927⟩,⟨(R u18 (R u1 Z840 1) 18),(R (R Z2008 u111 111) u119 119),(R u126 (R u125 Z3211 125) 126),(R Z4018 u93 93)⟩,⟨Z1161,Z2170,Z3614,Z4086⟩⟩,⟨⟨(R Z191 u66 66),Z1446,Z2488,Z3847⟩,⟨Z548,(R u34 Z1800 34),Z2878,(R (R Z3945 u14 14) u93 93)⟩,⟨Z917,Z2030,Z3320,Z4035⟩,⟨Z1215,Z2224,Z3670,Z4105⟩⟩,⟨⟨(R u79 Z341 79),(R (R (R Z1654 u94 94) u95 95) u128 128),Z2610,Z3884⟩,⟨(R u80 Z598 80),Z1860,(R (R Z2934 u59 59) u61 61),Z3982⟩,⟨Z966,Z2056,Z3432,(R Z4052 u93 93)⟩,⟨Z1248,Z2255,Z3735,Z4122⟩⟩,⟨⟨(R u1 Z421 1),(R u98 Z1732 98),(R Z2670 u20 20),Z3909⟩,⟨(R u80 (R u79 Z810 79) 80),(R u98 Z1942 98),(R Z3092 u59 59),Z3999⟩,⟨(R (R Z1074 u93 93) u117 117),(R Z2112 u109 109),Z3538,(R Z4069 u109 109)⟩,⟨(R Z1366 u59 59),(R u13 Z2294 13),Z3786,Z4141⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u5 5),Z4146,(R (R (R u1 Z18 1) u2 2) u5 5),(R (R (R u1 Z18 1) u2 2) u5 5)⟩,(R (R Z1389 u95 95) u123 123),(R (R Z2354 u14 14) u62 62),Z3794⟩,⟨(R u65 Z440 65),(R u98 Z1740 98),Z2680,Z3914⟩,⟨(R u80 Z815 80),Z1965,Z3112,Z4005⟩,⟨(R (R Z1126 u70 70) u94 94),(R u34 Z2125 34),Z3572,(R Z4074 u117 117)⟩⟩,⟨⟨(R u1 Z104 1),Z1429,Z2435,Z3829⟩,⟨Z521,Z1779,Z2756,Z3932⟩,⟨(R (R (R (R u18 (R Z900 u2 2) 18) u20 20) u22 22) u26 26),Z2015,(R u63 Z3246 63),Z4023⟩,⟨(R (R Z1181 u95 95) u119 119),(R Z2193 u59 59),Z3620,Z4092⟩⟩,⟨⟨Z306,(R u63 Z1557 63),Z2541,Z3860⟩,⟨(R u79 Z556 79),(R u98 Z1826 98),Z2897,(R Z3950 u14 14)⟩,⟨(R Z938 u20 20),Z2042,Z3328,(R Z4040 u109 109)⟩,⟨Z1224,Z2235,Z3686,Z4110⟩⟩,⟨⟨(R u79 Z346 79),(R u34 (R u1 Z1669 1) 34),Z2630,Z3898⟩,⟨(R (R (R u13 (R Z639 u5 5) 13) u14 14) u15 15),(R (R Z1903 u109 109) u117 117),Z2968,Z3987⟩,⟨(R u82 Z999 82),Z2064,Z3489,(R Z4057 u93 93)⟩,⟨(R (R Z1287 u93 93) u121 121),Z2261,Z3746,(R (R Z4128 u109 109) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4150,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1394,(R u126 Z2369 126),Z3803⟩,⟨(R u65 Z452 65),Z1751,Z2691,Z3920⟩,⟨(R u80 Z819 80),(R Z1984 u55 55),(R (R Z3119 u123 123) u128 128),Z4009⟩,⟨Z1135,(R u98 Z2148 98),Z3578,Z4079⟩⟩,⟨⟨(R u65 Z127 65),Z1436,(R Z2458 u16 16),Z3833⟩,⟨(R Z533 u15 15),Z1791,(R u126 Z2794 126),Z3936⟩,⟨(R u82 Z906 82),Z2020,(R u63 Z3271 63),Z4027⟩,⟨Z1192,Z2205,Z3637,Z4096⟩⟩,⟨⟨(R (R Z322 u5 5) u15 15),(R u63 Z1568 63),(R u34 (R u18 Z2561 18) 34),Z3866⟩,⟨Z565,(R u98 Z1837 98),(R (R Z2906 u119 119) u128 128),(R Z3954 u14 14)⟩,⟨Z950,Z2046,Z3339,Z4044⟩,⟨Z1229,Z2241,Z3718,Z4115⟩⟩,⟨⟨(R u80 Z387 80),(R u98 (R u65 Z1695 65) 98),(R (R Z2645 u119 119) u123 123),(R Z3902 u93 93)⟩,⟨(R (R (R u79 (R Z776 u77 77) 79) u95 95) u111 111),(R u34 Z1916 34),(R u126 Z3004 126),Z3992⟩,⟨(R u82 Z1011 82),Z2076,Z3496,(R Z4061 u93 93)⟩,⟨(R u82 Z1329 82),Z2269,Z3761,Z4133⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4156,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1413,(R u126 Z2375 126),Z3809⟩,⟨Z504,Z1764,Z2706,(R Z3924 u93 93)⟩,⟨(R u18 (R u1 Z833 1) 18),Z1997,(R Z3123 u128 128),Z4013⟩,⟨(R Z1154 u55 55),(R u98 Z2157 98),Z3601,(R Z4083 u109 109)⟩⟩,⟨⟨Z146,Z1441,(R u80 Z2476 80),Z3840⟩,⟨(R u79 Z544 79),Z1796,Z2859,(R Z3942 u14 14)⟩,⟨(R u82 Z912 82),Z2027,Z3317,(R Z4031 u121 121)⟩,⟨Z1212,(R (R Z2221 u111 111) u123 123),Z3644,Z4100⟩⟩,⟨⟨(R u79 Z335 79),(R u30 Z1617 30),(R u98 (R u82 Z2587 82) 98),Z3881⟩,⟨(R Z588 u16 16),Z1852,(R Z2911 u128 128),(R (R Z3958 u14 14) u121 121)⟩,⟨Z962,Z2053,Z3390,Z4048⟩,⟨Z1234,Z2252,Z3724,(R Z4119 u117 117)⟩⟩,⟨⟨Z406,(R u34 (R Z1729 u2 2) 34),Z2653,Z3906⟩,⟨(R u80 (R u79 Z807 79) 80),(R u98 Z1932 98),Z3086,Z3996⟩,⟨(R (R Z1048 u5 5) u22 22),Z2086,Z3517,Z4066⟩,⟨Z1349,Z2281,Z3765,Z4137⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4163,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1424,(R u63 Z2390 63),Z3817⟩,⟨Z512,Z1769,(R (R Z2722 u55 55) u61 61),Z3928⟩,⟨(R u82 (R u65 Z859 65) 82),(R (R Z2009 u111 111) u119 119),(R u126 Z3220 126),Z4019⟩,⟨Z1167,Z2172,Z3616,Z4088⟩⟩,⟨⟨(R u65 Z232 65),(R u30 Z1452 30),Z2499,Z3848⟩,⟨(R u79 Z550 79),(R u34 Z1801 34),(R Z2880 u55 55),(R Z3946 u14 14)⟩,⟨Z934,Z2031,Z3322,Z4036⟩,⟨Z1216,Z2228,Z3680,Z4106⟩⟩,⟨⟨Z342,Z1659,(R (R Z2615 u55 55) u59 59),Z3885⟩,⟨(R u80 Z604 80),Z1866,(R (R Z2935 u59 59) u61 61),Z3983⟩,⟨Z967,Z2057,Z3439,(R Z4053 u93 93)⟩,⟨Z1251,Z2256,Z3737,(R Z4124 u109 109)⟩⟩,⟨⟨(R u13 (R u1 Z423 1) 13),(R u98 Z1735 98),(R Z2671 u20 20),Z3910⟩,⟨(R u80 (R u79 Z811 79) 80),(R u98 Z1943 98),(R Z3093 u59 59),Z4000⟩,⟨(R (R Z1075 u93 93) u117 117),(R (R Z2115 u109 109) u121 121),Z3539,Z4070⟩,⟨(R Z1367 u59 59),(R Z2297 u61 61),Z3787,Z4142⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),(R Z4147 u121 121),(R u65 Z24 65),(R u65 Z24 65)⟩,(R (R Z1390 u95 95) u123 123),(R (R Z2355 u14 14) u62 62),Z3799⟩,⟨(R u65 Z441 65),(R u98 Z1742 98),Z2681,(R Z3915 u121 121)⟩,⟨(R u80 Z816 80),(R Z1979 u55 55),Z3113,Z4006⟩,⟨Z1129,(R u34 Z2128 34),Z3574,Z4075⟩⟩,⟨⟨(R u65 Z117 65),Z1430,Z2446,Z3830⟩,⟨Z522,Z1780,(R (R Z2778 u22 22) u62 62),Z3933⟩,⟨(R u82 Z901 82),Z2016,(R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63),(R Z4024 u109 109)⟩,⟨Z1182,(R Z2195 u59 59),Z3632,(R Z4093 u117 117)⟩⟩,⟨⟨Z307,(R u63 Z1560 63),(R u34 (R u18 Z2551 18) 34),Z3861⟩,⟨(R u79 Z557 79),(R u98 Z1827 98),Z2898,(R (R Z3951 u14 14) u109 109)⟩,⟨(R Z940 u20 20),Z2043,Z3333,Z4041⟩,⟨Z1226,Z2236,Z3688,(R Z4111 u121 121)⟩⟩,⟨⟨Z349,(R u98 (R u65 Z1689 65) 98),Z2636,Z3899⟩,⟨(R (R (R u13 (R Z640 u5 5) 13) u14 14) u15 15),Z1905,(R (R Z2990 u26 26) u62 62),Z3988⟩,⟨(R u82 Z1000 82),Z2065,Z3491,(R Z4058 u93 93)⟩,⟨(R u82 Z1316 82),Z2265,Z3756,(R Z4129 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4153 u117 117),(R u65 Z28 65),(R u65 Z28 65)⟩,Z1400,Z2370,Z3805⟩,⟨Z459,Z1752,Z2696,Z3921⟩,⟨(R u80 Z820 80),Z1985,(R (R Z3120 u123 123) u128 128),Z4010⟩,⟨(R Z1151 u55 55),(R u98 Z2151 98),Z3579,Z4080⟩⟩,⟨⟨(R u65 Z128 65),Z1437,(R Z2459 u16 16),Z3835⟩,⟨(R Z534 u15 15),Z1792,Z2795,(R Z3937 u121 121)⟩,⟨(R u82 Z907 82),Z2021,(R u63 Z3272 63),Z4028⟩,⟨Z1202,Z2211,Z3639,(R Z4097 u121 121)⟩⟩,⟨⟨Z329,(R u63 Z1571 63),(R u98 (R u82 Z2577 82) 98),Z3868⟩,⟨Z575,(R u98 Z1839 98),(R (R Z2907 u119 119) u128 128),(R Z3955 u14 14)⟩,⟨Z952,Z2047,Z3341,(R Z4045 u117 117)⟩,⟨Z1231,Z2242,Z3719,Z4116⟩⟩,⟨⟨(R u80 Z388 80),(R u34 Z1715 34),(R (R Z2646 u119 119) u123 123),Z3903⟩,⟨(R u80 (R u79 Z804 79) 80),(R u34 Z1917 34),(R Z3015 u121 121),Z3993⟩,⟨Z1023,Z2077,Z3498,(R (R Z4062 u93 93) u121 121)⟩,⟨(R u82 Z1334 82),Z2271,Z3762,Z4134⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4158 u117 117),(R u65 Z32 65),(R u65 Z32 65)⟩,(R (R Z1418 u20 20) u26 26),(R Z2377 u109 109),Z3810⟩,⟨(R Z507 u66 66),Z1765,Z2707,Z3925⟩,⟨(R u18 (R u1 Z836 1) 18),(R (R Z2005 u111 111) u119 119),(R u126 (R u125 Z3208 125) 126),Z4014⟩,⟨(R Z1155 u55 55),(R u98 Z2158 98),Z3606,(R Z4084 u109 109)⟩⟩,⟨⟨(R Z188 u66 66),Z1442,(R u80 Z2479 80),Z3842⟩,⟨(R u79 Z545 79),Z1798,Z2871,(R Z3943 u14 14)⟩,⟨(R u82 Z914 82),Z2028,Z3318,Z4032⟩,⟨Z1213,(R (R Z2222 u111 111) u123 123),Z3651,Z4103⟩⟩,⟨⟨Z336,(R Z1631 u16 16),Z2594,Z3882⟩,⟨(R u80 Z592 80),Z1854,Z2920,(R Z3959 u14 14)⟩,⟨Z963,Z2054,Z3399,(R Z4050 u93 93)⟩,⟨Z1235,Z2253,Z3726,Z4120⟩⟩,⟨⟨(R u13 (R u1 Z417 1) 13),(R u98 Z1730 98),Z2655,Z3907⟩,⟨(R u80 (R u79 Z808 79) 80),(R u98 Z1936 98),Z3087,(R Z3997 u109 109)⟩,⟨Z1052,Z2094,Z3524,Z4067⟩,⟨(R Z1363 u59 59),(R u13 Z2283 13),Z3774,(R Z4138 u121 121)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),(R Z4165 u121 121),(R u1 Z101 1),(R u1 Z101 1)⟩,Z1425,(R u63 Z2394 63),Z3823⟩,⟨Z515,Z1770,(R (R Z2724 u55 55) u61 61),Z3929⟩,⟨(R u82 (R u65 Z862 65) 82),(R (R Z2010 u111 111) u119 119),(R (R u126 (R Z3229 u94 94) 126) u128 128),Z4020⟩,⟨(R (R Z1177 u95 95) u119 119),Z2179,Z3617,Z4089⟩⟩,⟨⟨(R u65 Z233 65),(R u30 (R u13 Z1453 13) 30),Z2511,Z3849⟩,⟨(R u79 Z551 79),(R u34 Z1802 34),(R Z2881 u55 55),(R Z3947 u14 14)⟩,⟨Z935,Z2039,Z3323,Z4037⟩,⟨Z1217,Z2229,Z3682,Z4107⟩⟩,⟨⟨(R u79 Z343 79),(R u34 (R u1 Z1663 1) 34),(R (R Z2616 u55 55) u59 59),Z3886⟩,⟨(R u80 Z610 80),(R Z1874 u5 5),(R Z2937 u61 61),Z3984⟩,⟨Z969,Z2059,Z3441,(R Z4054 u93 93)⟩,⟨Z1254,Z2257,Z3738,(R Z4125 u109 109)⟩⟩,⟨⟨(R u13 (R u1 Z424 1) 13),(R u98 Z1736 98),(R Z2673 u20 20),Z3911⟩,⟨(R u80 (R u79 Z812 79) 80),(R u98 Z1948 98),(R Z3094 u59 59),Z4002⟩,⟨(R u82 Z1103 82),(R (R Z2116 u109 109) u121 121),Z3540,Z4071⟩,⟨Z1369,Z2329,Z3789,(R Z4143 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),(R Z4148 u121 121),(R u65 Z25 65),(R u65 Z25 65)⟩,(R (R Z1392 u95 95) u123 123),(R u126 Z2367 126),Z3800⟩,⟨(R u65 Z446 65),(R u98 (R Z1745 u66 66) 98),Z2682,Z3916⟩,⟨(R u80 Z817 80),(R Z1982 u55 55),Z3117,(R Z4007 u117 117)⟩,⟨Z1130,(R u34 Z2134 34),Z3575,(R Z4076 u121 121)⟩⟩,⟨⟨(R u65 Z125 65),Z1432,Z2456,Z3831⟩,⟨Z528,Z1789,(R (R Z2779 u22 22) u62 62),Z3934⟩,⟨(R u82 Z902 82),Z2018,(R u63 Z3269 63),Z4025⟩,⟨Z1190,(R Z2196 u59 59),Z3633,(R Z4094 u117 117)⟩⟩,⟨⟨Z310,(R u63 Z1562 63),(R u34 (R u18 Z2557 18) 34),Z3863⟩,⟨Z558,(R u98 Z1828 98),Z2901,(R Z3952 u14 14)⟩,⟨(R Z941 u20 20),Z2044,Z3335,Z4042⟩,⟨Z1227,Z2239,Z3703,Z4112⟩⟩,⟨⟨Z363,(R u98 (R u65 Z1692 65) 98),(R (R Z2641 u119 119) u123 123),Z3900⟩,⟨(R (R (R Z722 u70 70) u77 77) u94 94),(R u34 Z1910 34),(R (R Z2991 u26 26) u62 62),Z3990⟩,⟨(R u82 Z1007 82),Z2067,Z3493,(R Z4059 u93 93)⟩,⟨(R u82 Z1323 82),Z2266,Z3758,(R (R Z4130 u109 109) u121 121)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4154,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1401,(R u126 Z2371 126),Z3806⟩,⟨Z497,Z1754,Z2697,Z3922⟩,⟨(R u80 Z822 80),Z1988,(R Z3121 u123 123),(R Z4011 u121 121)⟩,⟨(R Z1152 u55 55),(R u98 Z2152 98),Z3582,Z4081⟩⟩,⟨⟨(R u65 Z129 65),Z1438,(R Z2460 u16 16),Z3837⟩,⟨Z541,Z1794,(R u126 Z2799 126),Z3938⟩,⟨(R u82 Z909 82),Z2025,(R u63 Z3273 63),(R Z4029 u117 117)⟩,⟨Z1210,(R (R Z2217 u111 111) u123 123),Z3641,(R Z4098 u121 121)⟩⟩,⟨⟨(R u79 Z331 79),(R Z1574 u15 15),(R u98 (R u82 Z2583 82) 98),Z3875⟩,⟨Z585,(R u98 Z1841 98),(R (R Z2909 u119 119) u128 128),(R (R Z3956 u14 14) u117 117)⟩,⟨Z960,Z2051,Z3384,Z4046⟩,⟨Z1232,Z2247,Z3721,Z4117⟩⟩,⟨⟨(R u80 Z399 80),(R u34 Z1716 34),Z2647,Z3904⟩,⟨(R u80 (R u79 Z805 79) 80),(R u34 Z1922 34),Z3071,Z3994⟩,⟨Z1038,Z2080,Z3500,(R Z4063 u93 93)⟩,⟨(R Z1337 u94 94),Z2273,Z3763,Z4135⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),(R Z4160 u117 117),(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,Z1421,(R u63 Z2385 63),Z3813⟩,⟨(R Z509 u66 66),Z1766,Z2710,Z3926⟩,⟨(R u18 (R u1 Z838 1) 18),(R Z2006 u111 111),(R u126 (R u125 Z3209 125) 126),Z4017⟩,⟨Z1156,Z2166,Z3613,Z4085⟩⟩,⟨⟨(R Z190 u66 66),Z1444,(R (R Z2482 u111 111) u128 128),Z3845⟩,⟨Z547,Z1799,Z2872,(R Z3944 u14 14)⟩,⟨(R u82 (R Z916 u66 66) 82),Z2029,Z3319,(R Z4034 u93 93)⟩,⟨Z1214,Z2223,Z3661,(R Z4104 u109 109)⟩⟩,⟨⟨(R u79 Z340 79),(R u80 Z1649 80),Z2604,Z3883⟩,⟨(R u80 Z597 80),Z1855,(R (R Z2933 u59 59) u61 61),Z3981⟩,⟨Z964,Z2055,Z3422,(R Z4051 u93 93)⟩,⟨Z1247,Z2254,Z3733,(R Z4121 u121 121)⟩⟩,⟨⟨(R u1 Z420 1),(R u98 Z1731 98),Z2664,(R Z3908 u109 109)⟩,⟨(R u80 (R u79 Z809 79) 80),(R u98 Z1937 98),Z3091,(R Z3998 u109 109)⟩,⟨(R (R Z1071 u93 93) u117 117),(R (R Z2111 u109 109) u121 121),Z3536,Z4068⟩,⟨(R Z1364 u59 59),(R u13 Z2285 13),Z3784,Z4139⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1426,(R u63 Z2396 63),Z3826⟩,⟨Z516,Z1777,(R (R Z2726 u55 55) u61 61),(R Z3930 u109 109)⟩,⟨(R u82 (R u65 Z864 65) 82),Z2011,(R u63 Z3235 63),Z4021⟩,⟨(R (R Z1179 u95 95) u119 119),Z2185,Z3618,Z4090⟩⟩,⟨⟨(R u65 Z239 65),(R u13 Z1464 13),(R Z2538 u121 121),Z3854⟩,⟨Z554,(R u34 Z1811 34),(R Z2883 u55 55),(R Z3948 u14 14)⟩,⟨Z936,Z2040,Z3325,Z4038⟩,⟨Z1218,Z2230,Z3683,Z4108⟩⟩,⟨⟨(R u79 Z344 79),(R u34 (R u1 Z1666 1) 34),(R (R Z2619 u55 55) u59 59),Z3895⟩,⟨Z615,(R Z1875 u5 5),(R (R Z2938 u59 59) u61 61),(R Z3985 u93 93)⟩,⟨(R u82 Z997 82),Z2060,Z3446,(R (R Z4055 u93 93) u109 109)⟩,⟨Z1264,Z2258,Z3739,(R Z4126 u109 109)⟩⟩,⟨⟨(R u1 Z426 1),(R u98 Z1737 98),Z2678,Z3912⟩,⟨(R u80 (R u79 Z813 79) 80),(R Z1955 u70 70),(R Z3096 u59 59),Z4003⟩,⟨(R u82 Z1109 82),Z2117,Z3542,Z4072⟩,⟨Z1375,Z2330,Z3791,(R Z4144 u117 117)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
