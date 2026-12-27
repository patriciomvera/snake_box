import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s2456432 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 7852433429) (lf 917568) (lf 9518817198302440800262)) (node (lf 17044376608787) (lf 893029) (lf 17044376608787) (lf 17044376608787)) (node (lf 102816619602099) (lf 1121530463204868280) (lf 102816619602099) (lf 102816619602099)) (node (lf 68723839311901) (lf 3318163) (lf 68723839311901) (lf 68723839311901))) (node (node (lf 13356032135) (lf 999917878962077846) (lf 136353804124246) (lf 13356032135)) (node (lf 981870491076804746) (lf 136355080077512) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 12416622771) (lf 3162371) (lf 12416622771) (lf 12416622771)) (node (lf 1630279) (lf 3449251) (lf 1630279) (lf 1630279))) (node (node (lf 43432789794823) (lf 1558296054712582170) (lf 16241279088) (lf 43432789794823)) (node (lf 53330676293663) (lf 843855) (lf 53330676293663) (lf 53330676293663)) (node (lf 828762948696850582) (lf 3490079) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 129207314768011) (lf 119857237147676) (lf 129207314768011) (lf 129207314768011))) (node (node (lf 30238650343447) (lf 68725987057693) (lf 30238650343447) (lf 30238650343447)) (node (lf 10847144904496058220550) (lf 136905641320629) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 1414163272303001642) (lf 3408193) (lf 1414163272303001642) (lf 1414163272303001642)) (node (lf 62128917192783) (lf 1015843) (lf 62128917192783) (lf 62128917192783)))) (node (node (node (lf 1335435) (lf 16443449557) (lf 14362001486) (lf 1335435)) (node (lf 32437673615379) (lf 1941733) (lf 32437673615379) (lf 32437673615379)) (node (lf 133603213615283) (lf 16846315707) (lf 133603213615283) (lf 133603213615283)) (node (lf 1441187618913452064) (lf 3514795) (lf 1441187618913452064) (lf 1441187618913452064))) (node (node (lf 2885804043) (lf 53332287348809) (lf 15704342624) (lf 2885804043)) (node (lf 6936696433977169445004) (lf 1126029664987136170) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 12685090997) (lf 3326211) (lf 12685090997) (lf 12685090997)) (node (lf 117661167575174) (lf 3416479) (lf 117661167575174) (lf 117661167575174))) (node (node (lf 1543675923) (lf 122610245066907) (lf 1543675923) (lf 1543675923)) (node (lf 10805813401) (lf 1666395641519816754) (lf 10805813401) (lf 10805813401)) (node (lf 100617260679318) (lf 3326251) (lf 100617260679318) (lf 100617260679318)) (node (lf 6241755211) (lf 1335326) (lf 6241755211) (lf 6241755211))) (node (node (lf 30238650327047) (lf 14967062742) (lf 30238650327047) (lf 30238650327047)) (node (lf 127005875298439) (lf 1117027413064843444) (lf 127005875298439) (lf 127005875298439)) (node (lf 103916399648939) (lf 3178821) (lf 103916399648939) (lf 103916399648939)) (node (lf 63228026216531) (lf 12214730806) (lf 63228026216531) (lf 63228026216531)))) (node (node (node (lf 2617368583) (lf 1540279456911474710) (lf 1876046) (lf 2617368583)) (node (lf 85232590957988797898440714) (lf 128108608643239) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 133602945163411) (lf 1711436585663037500) (lf 133602945163411) (lf 133602945163411)) (node (lf 811075) (lf 3391859) (lf 811075) (lf 811075))) (node (node (lf 11476885643) (lf 66526963769417) (lf 15436914790) (lf 11476885643)) (node (lf 1288047087694594062) (lf 68727060930637) (lf 1288047087694594062) (lf 1288047087694594062)) (node (lf 1499191) (lf 3547567) (lf 1499191) (lf 1499191)) (node (lf 14564270279) (lf 10201071640) (lf 14564270279) (lf 14564270279))) (node (node (lf 14161207443) (lf 9224362949183415074970) (lf 14161207443) (lf 14161207443)) (node (lf 1368227) (lf 1126034063570518194) (lf 1368227) (lf 1368227)) (node (lf 66524816023607) (lf 3506487) (lf 66524816023607) (lf 66524816023607)) (node (lf 15906611405) (lf 917534) (lf 15906611405) (lf 15906611405))) (node (node (lf 100615582834823) (lf 1585320401054597152) (lf 100615582834823) (lf 100615582834823)) (node (lf 15772115115) (lf 141303956283625) (lf 15772115115) (lf 15772115115)) (node (lf 1126003273486450858) (lf 3359063) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 133605092925651) (lf 117660227125306) (lf 133605092925651) (lf 133605092925651)))) (node (node (node (lf 11208351879) (lf 119311441649815) (lf 16241279054) (lf 11208351879)) (node (lf 120407060603019) (lf 127008761233574) (lf 120407060603019) (lf 120407060603019)) (node (lf 8929061900174174208146) (lf 2105567) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 1876169) (lf 3309941) (lf 1876169) (lf 1876169))) (node (node (lf 10537246859) (lf 136903762026649) (lf 1015909) (lf 10537246859)) (node (lf 35736342749213) (lf 925799) (lf 35736342749213) (lf 35736342749213)) (node (lf 101717107957927) (lf 3490077) (lf 101717107957927) (lf 101717107957927)) (node (lf 1663051) (lf 10201563160) (lf 1663051) (lf 1663051))) (node (node (lf 86321931657363) (lf 53332555817037) (lf 86321931657363) (lf 86321931657363)) (node (lf 10773348927599370633250) (lf 68727597867123) (lf 10773348927599370633250) (lf 10773348927599370633250)) (node (lf 136901614297269) (lf 3506491) (lf 136901614297269) (lf 136901614297269)) (node (lf 5436465167) (lf 15436374118) (lf 5436465167) (lf 5436465167))) (node (node (lf 963853893275631750) (lf 1053968771944571042) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 11476983951) (lf 136904835801273) (lf 11476983951) (lf 11476983951)) (node (lf 1548349) (lf 3359067) (lf 1548349) (lf 1548349)) (node (lf 133605092909203) (lf 136351925076026) (lf 133605092909203) (lf 133605092909203))))) (node (node (node (node (lf 1204359) (lf 14564368595) (lf 16643981376) (lf 1204359)) (node (lf 17044376608779) (lf 958565) (lf 17044376608779) (lf 17044376608779)) (node (lf 100617462112403) (lf 1153058409375531192) (lf 100617462112403) (lf 100617462112403)) (node (lf 103916399665309) (lf 3375457) (lf 103916399665309) (lf 103916399665309))) (node (node (lf 13490135177) (lf 999917328870719638) (lf 14630518874) (lf 13490135177)) (node (lf 85837127663781805736280084) (lf 1925227) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 12685058227) (lf 3187075) (lf 12685058227) (lf 12685058227)) (node (lf 47834058006599) (lf 3187075) (lf 47834058006599) (lf 47834058006599))) (node (node (lf 1216014781350232070) (lf 1558295504352788506) (lf 16643981424) (lf 1216014781350232070)) (node (lf 35736342732825) (lf 7584194641) (lf 35736342732825) (lf 35736342732825)) (node (lf 101167352135846) (lf 3522847) (lf 101167352135846) (lf 101167352135846)) (node (lf 119860459298954) (lf 10469769244) (lf 119860459298954) (lf 119860459298954))) (node (node (lf 47830836387863) (lf 121510733455517) (lf 47830836387863) (lf 47830836387863)) (node (lf 12282290311) (lf 134706483601589) (lf 12282290311) (lf 12282290311)) (node (lf 1414163272303001626) (lf 3440961) (lf 1414163272303001626) (lf 1414163272303001626)) (node (lf 62128917192777) (lf 12214452278) (lf 62128917192777) (lf 62128917192777)))) (node (node (node (lf 1335443) (lf 16443482325) (lf 14630469710) (lf 1335443)) (node (lf 32437673615371) (lf 2007269) (lf 32437673615371) (lf 32437673615371)) (node (lf 133602810945683) (lf 16846250203) (lf 133602810945683) (lf 133602810945683)) (node (lf 175926223011872) (lf 3539297) (lf 175926223011872) (lf 175926223011872))) (node (node (lf 5033287691) (lf 66526963769431) (lf 917600) (lf 5033287691)) (node (lf 8117414157133615939732) (lf 1126029664986939562) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 16443187381) (lf 3350935) (lf 16443187381) (lf 16443187381)) (node (lf 126457260597382) (lf 3383707) (lf 126457260597382) (lf 126457260597382))) (node (node (lf 12013707411) (lf 9224371956933029675210) (lf 12013707411) (lf 12013707411)) (node (lf 319523) (lf 1666395641519685682) (lf 319523) (lf 319523)) (node (lf 1515577) (lf 3359031) (lf 1515577) (lf 1515577)) (node (lf 5436448781) (lf 524318) (lf 5436448781) (lf 5436448781))) (node (node (lf 47832447049751) (lf 1585320401323098192) (lf 47832447049751) (lf 47832447049751)) (node (lf 1400875) (lf 1693419988130267224) (lf 1400875) (lf 1400875)) (node (lf 138001394393267) (lf 3293509) (lf 138001394393267) (lf 138001394393267)) (node (lf 63227757748243) (lf 12214829110) (lf 63227757748243) (lf 63227757748243)))) (node (node (node (lf 4764852231) (lf 1540279456911376406) (lf 15435874382) (lf 4764852231)) (node (lf 102814874558611) (lf 127558852821190) (lf 102814874558611) (lf 102814874558611)) (node (lf 6863008549520194945170) (lf 1711436585662906428) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 11953940565911115726914) (lf 3424627) (lf 11953940565911115726914) (lf 11953940565911115726914))) (node (node (lf 13624369291) (lf 136903762043093) (lf 15705350250) (lf 13624369291)) (node (lf 1288047087694561294) (lf 68727060930605) (lf 1288047087694561294) (lf 1288047087694561294)) (node (lf 1396146674501828630) (lf 3383707) (lf 1396146674501828630) (lf 1396146674501828630)) (node (lf 15638012103) (lf 10201186328) (lf 15638012103) (lf 15638012103))) (node (node (lf 12013756563) (lf 9224371956382669815962) (lf 12013756563) (lf 12013756563)) (node (lf 1400995) (lf 1126034063570387122) (lf 1400995) (lf 1400995)) (node (lf 66524279136281) (lf 3359035) (lf 66524279136281) (lf 66524279136281)) (node (lf 15906480269) (lf 16643981342) (lf 15906480269) (lf 15906480269))) (node (node (lf 118207768879239) (lf 1859683) (lf 118207768879239) (lf 118207768879239)) (node (lf 15771984011) (lf 141303956283609) (lf 15771984011) (lf 15771984011)) (node (lf 1126003273486450842) (lf 3408215) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 133605361361107) (lf 12483035194) (lf 133605361361107) (lf 133605361361107)))) (node (node (node (lf 13355835527) (lf 118211661586583) (lf 16643981390) (lf 13355835527)) (node (lf 120409073885339) (lf 1908841) (lf 120409073885339) (lf 120409073885339)) (node (lf 8929061901273685835922) (lf 2056415) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1745101) (lf 3252619) (lf 1745101) (lf 1745101))) (node (node (lf 13758603405) (lf 136903761928345) (lf 128658296356966) (lf 13758603405)) (node (lf 53328528793629) (lf 925775) (lf 53328528793629) (lf 53328528793629)) (node (lf 101717107957911) (lf 3359007) (lf 101717107957911) (lf 101717107957911)) (node (lf 99740291179273090748661770) (lf 10469228572) (lf 99740291179273090748661770) (lf 99740291179273090748661770))) (node (node (lf 99516339658901) (lf 68725987057755) (lf 99516339658901) (lf 99516339658901)) (node (lf 1482915) (lf 68727329415253) (lf 1482915) (lf 1482915)) (node (lf 136901614297241) (lf 3522875) (lf 136901614297241) (lf 136901614297241)) (node (lf 5302214671) (lf 15704809578) (lf 5302214671) (lf 5302214671))) (node (node (lf 6789122479188201341064) (lf 1089999767986790562) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 11409866894) (lf 1153058410180968664) (lf 11409866894) (lf 11409866894)) (node (lf 35738222026781) (lf 3391835) (lf 35738222026781) (lf 35738222026781)) (node (lf 133605361344659) (lf 639040) (lf 133605361344659) (lf 133605361344659))))) (node (node (node (node (lf 1335431) (lf 16443416787) (lf 639043) (lf 1335431)) (node (lf 32437673631771) (lf 1876195) (lf 32437673631771) (lf 32437673631771)) (node (lf 133602945179827) (lf 16846315755) (lf 133602945179827) (lf 133602945179827)) (node (lf 12685099188) (lf 3440993) (lf 12685099188) (lf 12685099188))) (node (node (lf 1138699) (lf 1777753) (lf 14630649946) (lf 1138699)) (node (lf 85837127663781805736280076) (lf 129207851638955) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 12148170901) (lf 3227907) (lf 12148170901) (lf 12148170901)) (node (lf 127008023060679) (lf 3375485) (lf 127008023060679) (lf 127008023060679))) (node (node (lf 1171595) (lf 122610379350227) (lf 1015920) (lf 1171595)) (node (lf 53330676293661) (lf 7584161873) (lf 53330676293661) (lf 53330676293661)) (node (lf 101167352135830) (lf 3326245) (lf 101167352135830) (lf 101167352135830)) (node (lf 128656552321162) (lf 10469900316) (lf 128656552321162) (lf 128656552321162))) (node (node (lf 47832447000599) (lf 121510733389981) (lf 47832447000599) (lf 47832447000599)) (node (lf 15503646887) (lf 136905641074869) (lf 15503646887) (lf 15503646887)) (node (lf 1414163272302936090) (lf 3506497) (lf 1414163272302936090) (lf 1414163272302936090)) (node (lf 1728595) (lf 12214599734) (lf 1728595) (lf 1728595)))) (node (node (node (lf 89070240874630) (lf 9003002018649834406036) (lf 786510) (lf 89070240874630)) (node (lf 50029859659787) (lf 1892455) (lf 50029859659787) (lf 50029859659787)) (node (lf 102816619585683) (lf 16846250171) (lf 102816619585683) (lf 102816619585683)) (node (lf 175926222979104) (lf 3162467) (lf 175926222979104) (lf 175926222979104))) (node (node (lf 5033517067) (lf 53332287348761) (lf 16643981408) (lf 5033517067)) (node (lf 8117414155484147122316) (lf 1126029114627145898) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 16443220149) (lf 3449251) (lf 16443220149) (lf 16443220149)) (node (lf 5973352521) (lf 85772107743256) (lf 5973352521) (lf 5973352521))) (node (node (lf 10403111059) (lf 9224371956933029675162) (lf 10403111059) (lf 10403111059)) (node (lf 352291) (lf 1666395090623021106) (lf 352291) (lf 352291)) (node (lf 35737953558569) (lf 3408183) (lf 35737953558569) (lf 35737953558569)) (node (lf 14832738507) (lf 639006) (lf 14832738507) (lf 14832738507))) (node (node (lf 100615582834835) (lf 1585320401323098144) (lf 100615582834835) (lf 100615582834835)) (node (lf 10994736873683535806474) (lf 1693419988130136120) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 102816351084699) (lf 3342661) (lf 102816351084699) (lf 102816351084699)) (node (lf 63228026183699) (lf 12482773050) (lf 63228026183699) (lf 63228026183699)))) (node (node (node (lf 13355786375) (lf 1540278906820018198) (lf 15704342606) (lf 13355786375)) (node (lf 120407060603027) (lf 127558852821158) (lf 120407060603027) (lf 120407060603027)) (node (lf 8929061901273753084066) (lf 1711436585126035516) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 1679561) (lf 3506547) (lf 1679561) (lf 1679561))) (node (node (lf 13624500363) (lf 136903762043081) (lf 917605) (lf 13624500363)) (node (lf 1318945) (lf 15906668748) (lf 1318945) (lf 1318945)) (node (lf 1396146674501730326) (lf 3244303) (lf 1396146674501730326) (lf 1396146674501730326)) (node (lf 15638143177) (lf 10201333784) (lf 15638143177) (lf 15638143177))) (node (node (lf 14161240211) (lf 1810525) (lf 14161240211) (lf 14161240211)) (node (lf 1466531) (lf 1126033512673722546) (lf 1466531) (lf 1466531)) (node (lf 66524816023577) (lf 3391803) (lf 66524816023577) (lf 66524816023577)) (node (lf 5436465227) (lf 639011) (lf 5436465227) (lf 5436465227))) (node (node (lf 118209782145171) (lf 106993846205060452603936802) (lf 118209782145171) (lf 118209782145171)) (node (lf 4094009387) (lf 141303956185305) (lf 4094009387) (lf 4094009387)) (node (lf 1126003273486385306) (lf 3424599) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 120410819158163) (lf 128655343566906) (lf 120410819158163) (lf 120410819158163)))) (node (node (node (lf 11208417415) (lf 999917878962176198) (lf 1015886) (lf 11208417415)) (node (lf 120409073868947) (lf 136904835915977) (lf 120409073868947) (lf 120409073868947)) (node (lf 1482805) (lf 17181917406) (lf 1482805) (lf 1482805)) (node (lf 1876173) (lf 3375481) (lf 1876173) (lf 1876173))) (node (node (lf 1171471) (lf 977398781112287384) (lf 15435956326) (lf 1171471)) (node (lf 35736342749209) (lf 876647) (lf 35736342749209) (lf 35736342749209)) (node (lf 101717107859607) (lf 3408159) (lf 101717107859607) (lf 101717107859607)) (node (lf 129207314784459) (lf 10469507100) (lf 129207314784459) (lf 129207314784459))) (node (node (lf 117110136348821) (lf 53332555816989) (lf 117110136348821) (lf 117110136348821)) (node (lf 15302295714) (lf 112434676543674628493180980) (lf 15302295714) (lf 15302295714)) (node (lf 136901614280857) (lf 3350935) (lf 136901614280857) (lf 136901614280857)) (node (lf 5302181903) (lf 917539) (lf 5302181903) (lf 5302181903))) (node (node (lf 7969822190145161576596) (lf 827491) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1466419) (lf 1153058410180968632) (lf 1466419) (lf 1466419)) (node (lf 68723839311931) (lf 3490139) (lf 68723839311931) (lf 68723839311931)) (node (lf 981902380739747986) (lf 786496) (lf 981902380739747986) (lf 981902380739747986))))) (node (node (node (node (lf 1204363) (lf 14832836821) (lf 917571) (lf 1204363)) (node (lf 50029859676187) (lf 1908965) (lf 50029859676187) (lf 50029859676187)) (node (lf 102816485367955) (lf 16846315739) (lf 102816485367955) (lf 102816485367955)) (node (lf 12685050012) (lf 3490145) (lf 12685050012) (lf 12685050012))) (node (node (lf 1006739467) (lf 53332287348821) (lf 14630748250) (lf 1006739467)) (node (lf 121508719763613) (lf 1126029664987136202) (lf 121508719763613) (lf 121508719763613)) (node (lf 16443154611) (lf 3293443) (lf 16443154611) (lf 16443154611)) (node (lf 127008023044231) (lf 3391869) (lf 127008023044231) (lf 127008023044231))) (node (node (lf 1171591) (lf 122610245066955) (lf 1171591) (lf 1171591)) (node (lf 53330676293657) (lf 1990771) (lf 53330676293657) (lf 53330676293657)) (node (lf 101167352037526) (lf 3309863) (lf 101167352037526) (lf 101167352037526)) (node (lf 1679437) (lf 10469998620) (lf 1679437) (lf 1679437))) (node (node (lf 30238650327059) (lf 14967070935) (lf 30238650327059) (lf 30238650327059)) (node (lf 15503515783) (lf 1103514964915290292) (lf 15503515783) (lf 15503515783)) (node (lf 1414162721943142426) (lf 3522881) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 63227757764691) (lf 128655075131446) (lf 63227757764691) (lf 63227757764691)))) (node (node (node (lf 1543626759) (lf 1540279456911474758) (lf 827470) (lf 1543626759)) (node (lf 50031738740763) (lf 128108608643271) (lf 50031738740763) (lf 50031738740763)) (node (lf 133603213631667) (lf 16846119099) (lf 133603213631667) (lf 133603213631667)) (node (lf 614467) (lf 3359091) (lf 614467) (lf 614467))) (node (node (lf 10403045515) (lf 66526426882073) (lf 1015904) (lf 10403045515)) (node (lf 1288047087694594070) (lf 1941613) (lf 1288047087694594070) (lf 1288047087694594070)) (node (lf 9002857885867424759956) (lf 3514795) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 7047094345) (lf 10200793112) (lf 7047094345) (lf 7047094345))) (node (node (lf 12013723795) (lf 9224371956933029609626) (lf 12013723795) (lf 12013723795)) (node (lf 811043) (lf 1126034063570518226) (lf 811043) (lf 811043)) (node (lf 35737953558553) (lf 3424567) (lf 35737953558553) (lf 35737953558553)) (node (lf 15906480331) (lf 786462) (lf 15906480331) (lf 15906480331))) (node (node (lf 118207768879251) (lf 1585320401323032608) (lf 118207768879251) (lf 118207768879251)) (node (lf 12550758539) (lf 1693419987324829752) (lf 12550758539) (lf 12550758539)) (node (lf 846779546229620890) (lf 3342667) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 120410953392339) (lf 12482887738) (lf 120410953392339) (lf 120410953392339)))) (node (node (node (lf 10134610055) (lf 122610110882003) (lf 917582) (lf 10134610055)) (node (lf 102814874558603) (lf 127558852591782) (lf 102814874558603) (lf 102814874558603)) (node (lf 8929043885775664726162) (lf 2105595) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1745097) (lf 3539315) (lf 1745097) (lf 1745097))) (node (node (lf 7453250302387237781643) (lf 136903762043033) (lf 1876080) (lf 7453250302387237781643)) (node (lf 18144022470681) (lf 925803) (lf 18144022470681) (lf 18144022470681)) (node (lf 1396146124410372118) (lf 3244315) (lf 1396146124410372118) (lf 1396146124410372118)) (node (lf 14564270217) (lf 10201464856) (lf 14564270217) (lf 14564270217))) (node (node (lf 14161436819) (lf 53332555817045) (lf 14161436819) (lf 14161436819)) (node (lf 1859747) (lf 2007157) (lf 1859747) (lf 1859747)) (node (lf 101717107974297) (lf 3440955) (lf 101717107974297) (lf 101717107974297)) (node (lf 5436465223) (lf 1335374) (lf 5436465223) (lf 5436465223))) (node (node (lf 118209782145159) (lf 133606435250403) (lf 118209782145159) (lf 118209782145159)) (node (lf 1400999) (lf 141303956185273) (lf 1400999) (lf 1400999)) (node (lf 1126002723126591642) (lf 3490135) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 120410953375891) (lf 12483166266) (lf 120410953375891) (lf 120410953375891)))) (node (node (node (lf 13355901063) (lf 999917878962176150) (lf 14362214486) (lf 13355901063)) (node (lf 120409073868939) (lf 128108541542600) (lf 120409073868939) (lf 120409073868939)) (node (lf 7852171315) (lf 2105592) (lf 7852171315) (lf 7852171315)) (node (lf 125358554317000) (lf 3424633) (lf 125358554317000) (lf 125358554317000))) (node (node (lf 43432789794827) (lf 1558296054712647706) (lf 15704391786) (lf 43432789794827)) (node (lf 53328528793625) (lf 876623) (lf 53328528793625) (lf 53328528793625)) (node (lf 100617327796375) (lf 3440927) (lf 100617327796375) (lf 100617327796375)) (node (lf 120410282221707) (lf 10469621788) (lf 120410282221707) (lf 120410282221707))) (node (node (lf 1237015) (lf 68725718605853) (lf 1237015) (lf 1237015)) (node (lf 1368103) (lf 136905641320661) (lf 1368103) (lf 1368103)) (node (lf 1531963) (lf 3375425) (lf 1531963) (lf 1531963)) (node (lf 53331750412361) (lf 1335408) (lf 53331750412361) (lf 53331750412361))) (node (node (lf 1269787) (lf 860261) (lf 1269787) (lf 1269787)) (node (lf 63225878470707) (lf 1153058410180837560) (lf 63225878470707) (lf 63225878470707)) (node (lf 68723570860061) (lf 3539291) (lf 68723570860061) (lf 68723570860061)) (node (lf 1089988771796639890) (lf 15704342592) (lf 1089988771796639890) (lf 1089988771796639890))))))
set_option maxRecDepth 65536 in
private def p2456432 : Prog := (q (q (q (q (q (q (q (q (q (w 0x104e15c82bb0825 0xd7c19dc3ab0675 0xd9a224c0af088f 0xcbc1b243678662) (w 0xe7a225c341031a 0x113e1b1844d8742 0xe12228c2770525 0x9c21c2c39f0742)) (q (w 0xcec1c1439f8182 0xd4e1d5835288a7 0x3ea1a1c3310685 0x38c0a3445581e2) (w 0x5ec1e2445780e2 0x116e039822088b3 0x117615b82bd0879 0xd7a22fc1210225))) (q (q (w 0x39414a446186a6 0x62c22380b288c7 0xcce19983a488cb 0xd941c3c389070d) (w 0x11a60c5826f08cf 0xd82196c32d069d 0xde21a7c3a70752 0xea41aa43798756)) (q (w 0xdb2236c33d08d7 0xcae1a281930656 0xd7c1a2c3ab0695 0x11be07e81628697) (w 0x4d4238c32f06a1 0xe841ba41358682 0xdc2239c33f06eb 0xcb419f43718756)))) (q (q (q (w 0x11de072814888eb 0xe9a23cc3710705 0xcbc1a043a78752 0xd0611b82fe865f) (w 0xf941fe81510859 0x11ee1b48192885b 0x11f61e882bb0799 0x11fe20082bb07f5)) (q (w 0xaaa233c4670315 0xdea240c30d01e2 0x39414b437b8752 0x121607280fa8907) (w 0x32243c44b0165 0xae421f43d787ae 0xa2c17e42b9857a 0x97c21142bd850e))) (q (q (w 0xe4a12fc3c3085e 0xe3a1abc3570742 0xccc1c743938756 0x48409481728667) (w 0x624230816282e7 0xe861d18320871f 0x5021c8c3a90721 0xc84000414181fa)) (q (w 0xcc41ad43218646 0xc401982ac8647 0xce04e824c8063 0x7fa198c0ff02c5) (w 0x81c0cf435b840a 0xc0c09582e68757 0xea41b9442385f6 0xc34153435586aa))))) (q (q (q (q (w 0x41d0836886e7 0xa2c21143698326 0xcac06c43a185f6 0x9e6142827881b3) (w 0x9b2195c1b10351 0x82c16743a988ce 0x932211c1f3049a 0xb52233c253039a)) (q (w 0x512244c309021e 0x11b40b2448b8206 0x4cc23a80b282cb 0x84c23c8270891b) (w 0x124604780ae891f 0x124e093812d02e1 0x2ba24ac45304e1 0x7bc0e14497810a))) (q (q (w 0x49c1744499833e 0xdda174c2cf05aa 0x11d4099447188e2 0x84423980b28937) (w 0x125624a80ae893b 0x64a24fc1df04e1 0xd3c18a436d86da 0xdde1c48376869f)) (q (w 0x2c2250c453015d 0x2ba229c26f08a6 0xe041cc44a380d6 0x64e0c982dd06d6) (w 0xb76170810505a1 0xa4c14a80210351 0xb8408282d28043 0xe66047824086d7)))) (q (q (q (w 0x4ca1bec38906f9 0xd40e144a580d6 0x9e2253c2a9054e 0x35408c427981ae) (w 0xb9e14582e68233 0x45a13dc0d704f5 0x35408d411781aa 0x45606a81148237)) (q (w 0xa7a089c0d50225 0xa1c15044a9850e 0xad614482b48543 0x3b222fc0d508bd) (w 0x63c0dd40ed819a 0x32e06580e0831f 0x108a067c0cf04e9 0x1406e40e1860e))) (q (q (w 0x6ee1938000800b 0x213ac3290001 0xe2419c4001864a 0xc9e1d1838c864b) (w 0x6ea000c39b0001 0xd741a441bb8702 0x9d61ae82748653 0x32068c0d10019)) (q (w 0x35c00640db81b6 0x34e069800c81af 0x3206ac0d50019 0xf6400643398792) (w 0xd761ef800c8693 0x372006c3db0019 0x2c06e40098012 0x9f40c880ce8017)))))) (q (q (q (q (q (w 0x376142827a819f 0x646004800501a9 0x816168820505a9 0xbba0fec05703f9) (w 0xb4a13dc18d089e 0xa440a1427d83ca 0xac406c438185fa 0x69414940d98566)) (q (w 0xace0d3845a8563 0xba6182827705d1 0x32a1c4c277054d 0x6cc14a40cb868e) (w 0x69c11041b38532 0x5d40918116868f 0x1540ff438d82ee 0xad41b941ff849e))) (q (q (w 0x43e087814286e7 0x98e1328263033d 0xe6e15381d10569 0x5240a381210231) (w 0x8d4119819e8747 0xac614e82b08467 0x821e4c077068d 0x67a1ecc2930362)) (q (w 0x92a11cc23b0472 0x5f40c441ff83fe 0xf7e04a824c87b7 0x45a211c17d0315) (w 0x45e0b8817500a6 0xbfa227c10d0291 0x4b4173445b82b2 0x116e170845a85cf)))) (q (q (q (w 0x92a255c061015d 0xb4a256c1d1039e 0xb42257c2e10212 0x93a0fec2cf03fa) (w 0xb6418944b184c6 0xe161c2826c8967 0xa5a25ac06b0165 0xb7c167429b8536)) (q (w 0xdde1bb8394896f 0xb9a25cc0610919 0xc1418e420b8416 0x7402880d085cf) (w 0xf9c15f83e2803b 0x12ee078817687cf 0x108a25ec2770559 0x22c13a434f869e))) (q (q (w 0xa9407d44bf8112 0x5da260c0e70532 0xb3a261c1750246 0xf8a104c2090406) (w 0xda262c3e90576 0x3c40ba403781e6 0x132613b8208898f 0xca23cc479073d)) (q (w 0x1541254033861e 0x73c0e1424b849e 0xe220e1c2ad0552 0x14c0b844cb856a) (w 0xc1c16a44cd82ea 0xc0616b8300899f 0x714103830b0499 0x48c0c344d1833e))))) (q (q (q (q (w 0x135602780d489a7 0xb5416781270225 0x87c0d881aa8227 0x135e0fb81ab8446) (w 0x13421c6c0ef0719 0x51a268c25308ce 0x34407d44d981ca 0xabc15544db81a6)) (q (w 0x6c14c41b98372 0x69426842af8032 0x882268c223043e 0x91c18e44dd834a) (w 0xaa40e782ac89bf 0xc7410b81fc839f 0x12a60da84a889c3 0x642271c06b0421))) (q (q (w 0xdca272c121033a 0xbf422f84e509be 0xb4416780570952 0xdce10482cf09c2) (w 0xdc415d820f0811 0x2141df420f8706 0xf1222fc3ef079a 0x12a61fb83d1010a)) (q (w 0x103222fc45f0576 0x9b226fc42b0576 0xefc10784e184c2 0x128a107c2bb083a) (w 0x107c1e884e308e6 0x131422f84df041e 0x7c00a807b016a 0x35407382990342)))) (q (q (q (w 0x42409280ad01e6 0xbe411e81910246 0xf6414481d3032a 0x9141c484cb055a) (w 0x85c0fe82470492 0xb3c02b81e505ce 0xdcc104822505a2 0x2b6035848c802b)) (q (w 0xa1c17f81210321 0xb3c02b801505f6 0xad4154401585a2 0xe141764109839e) (w 0x74e0d981a8824b 0xa520fec2770531 0x4a40b8420f84ee 0x9741e341298242))) (q (q (w 0x119c0e2421784b6 0x38c0a441c584a6 0x94e18681c2848b 0x85c1e08261084d) (w 0x94e0788252842f 0x8212ec2d704f9 0x97a010c199050e 0x6d414f4199842e)) (q (w 0x93a10bc2fd05fe 0xa9a12fc1c10132 0xd618b82a9006a 0x9f60da81b108a1) (w 0x51a143c26709a1 0x8b4204429f85ee 0x49c0a142a98766 0xc46199831086e7))))))) (q (q (q (q (q (q (w 0x51c0a1804f0231 0x5618280148233 0xdba199c0b70955 0x31423443298652) (w 0x66c11e436f82f6 0xc142644195832a 0x6460058190870b 0x85a122c0770489)) (q (w 0xa0406c4217857a 0xa06003838c81b3 0x10e00083350085 0x93215ec0e30745) (w 0xa24253433584aa 0xe26142819d833a 0xa8210bc0e5042d 0x136a150c2950366))) (q (q (w 0x74c14c438d8016 0x2400580d683a7 0x6421d1c285000a 0x2c06843c18202) (w 0x111416c8440878f 0x20c040827485b3 0x60c080816e8103 0x60e02380fa8107)) (q (w 0x5c026802f0671 0x88c0d883aa84eb 0x5c0a34223843e 0xddc16540198032) (w 0xdde02280fa8597 0x20a1ecc0e301f5 0x1340a24083812e 0x50a0b7c10d02de)))) (q (q (q (w 0x79419a442781ca 0x8fc12e8312866b 0x114607f813284bb 0xe8a188c3110591) (w 0x5641d1445f8252 0x24002800c88d3 0x34a006c4330016 0xf5a219c00b000a)) (q (w 0x10440058009000a 0x129e0818142891b 0x2400580050691 0x21419943498862) (w 0x10c626a821e8667 0x1ce037807301a5 0x1022255c1c10559 0x127a264c41f0576))) (q (q (w 0x1c40a342318462 0xb1c08c449f81d2 0x132e07282a08233 0x6cc14c82af0351) (w 0x11401c80368353 0xc8201bc0990382 0x1fc12840398116 0x138e1af818a89a3)) (q (w 0x972272c0df026d 0x4ca12ec3a706f6 0x1a4190437b829e 0x3c0d683688643) (w 0x72c01382010092 0x2bc136826f0626 0xe9405280a30162 0xd4c192832f070e))))) (q (q (q (q (w 0x214130816306b2 0xd4c198402782fe 0xc1425e404986be 0xe604480388147) (w 0x972052c0670641 0x23c237825b011e 0x117415c843a835b 0x8060a881888397)) (q (w 0x1400480d10291 0x24212ec3c10016 0x128a000c001066e 0x2048c06b0936) (w 0x60a000c03f0082 0x77c24742b981e2 0xffa0d1c1a30452 0xcb427241df857e))) (q (q (w 0xadc20b4313867e 0x6d411e42b7857e 0x81e17f82fd040e 0xa6a190c0090865) (w 0x55c12e429b8342 0x11cc25a4325828a 0xaae0e082aa866f 0x241acc0d10285)) (q (w 0x6042224369800a 0xf0419243a5878a 0xa0c13f82ea864b 0xa0e093819084ff) (w 0xf5a175c19106d1 0xd621b4c099012a 0x96c20e435981aa 0x10a615f842887ff)))) (q (q (q (w 0x106a0e1c31b0385 0xd72219c3e302a2 0x10ee00480050016 0xef222ec1e504a1) (w 0x2c175446f8176 0x11ce05d849685d7 0xc6c0e1819d0641 0x31c200419d8746)) (q (w 0x2fc1d841c3876e 0x31c1d7449b8182 0x10dc21d40c78182 0x1d403b80d68877) (w 0x2400283c6897b 0x7c10c832a878f 0xcae036848a8433 0x66c0de839b03fd))) (q (q (w 0xedc116841e8917 0xc2618484ae89cb 0x122a013c0bb004d 0xc14167448b8616) (w 0x3440e944af84ee 0x34600280090016 0xfca273c10d01a9 0x105a1f8c3f10456)) (q (w 0xb06209843d0582 0x9b203cc04f00f1 0x2140b1441384b6 0x10aa0bfc17f087b) (w 0x13a6221841f0456 0x4221f8c3f107f1 0x31c1e543f981a6 0x3041e840c78936)))))) (q (q (q (q (q (w 0x11be23783ca89d7 0x113a255c0f30955 0x32405444ed80ea 0xe2c1b3818c8153) (w 0x9c4162827a86cf 0x3041dd427b86ce 0xf32062c46f018a 0x133a162c3fb0182)) (q (w 0x1f2088c11103f6 0xc2c25543678192 0x14c02a82d488df 0x12ae19080fa80ab) (w 0xb32267c07509ad 0xfe21abc33106ae 0xaec21f43f981ae 0x23c11f443f856e))) (q (q (w 0xb16162840c89af 0x105621f82b70829 0xfd61f782bf07e9 0xef41d880b70795) (w 0xeb605e83ac816f 0x102a0efc1df07f5 0x6b21d8c4250576 0xa3c16741ad88d6)) (q (w 0xaec222428f85f6 0xeb217dc41d059f 0x10a420643ad8172 0xf0c05c83ce877b) (w 0xb52062c0c507fa 0x13e10f8113009e 0x100209ac135015d 0x7840e143c388b2)))) (q (q (q (w 0xebc06183ba8387 0x3205bc0b7075a 0x39c14c400d857e 0x73424040c3834e) (w 0x3cc25e41cd83a2 0xfec24383cc83c3 0x76c0ea8452857f 0x2c40ec826e83ab)) (q (w 0xdfc1bc83430706 0x34a0eac1d50482 0x76e0a4824500ea 0x5240a580fd071d) (w 0x512122c0e509b2 0xc6c12e83c10252 0x35400b80fa828b 0xf6212ec10d027e))) (q (q (w 0x2b41e6437f802e 0xbfa056c40907c6 0x133a1b9c15906e6 0xc3c18e438f84ce) (w 0x110415d8418875b 0xeee02384aa875f 0xf2e086804d02ed 0xa621ecc30d0975)) (q (w 0x141c6441981ca 0x6d417e438d8012 0x110609482fe8853 0xfea192c06d0649) (w 0xca407644338866 0x3d401681c9031e 0x59c0b184d70486 0xe5c1ca832306fa))))) (q (q (q (q (w 0xb02016c08f059a 0xafa076c41504ee 0xecc01e8063017a 0xf340ad848507f6) (w 0x4e418140f58296 0x4e618c829d0366 0x10020c7c09b04a1 0x90e21581c98182)) (q (w 0xd7215fc0e50581 0xdda166c093012e 0xdda181c0ef057e 0xafc1dd432381de) (w 0x4341ae84370202 0xafc0a4810d8606 0xc0e0ab843a8293 0x84c177829b0395))) (q (q (w 0xf41b8844d08aa 0x634243835f06c6 0x110c02f841f045e 0x8be1db83d1017a) (w 0x4f40a580fb03b6 0x8ba0edc1490276 0x76c00b835d09da 0x52409e814b0646)) (q (w 0x10ea00bc4010606 0xd7200bc01702b2 0x52407d837f005e 0x2e4224818a827b) (w 0x1fc1e881790802 0x4f407182cd078a 0x5241e5805f02ee 0x3ec022825c81c7)))) (q (q (q (w 0x38e0a480e3027e 0x4fc07d802f04b9 0x38c0b88175027b 0x12140e540e38292) (w 0x5c0b7835d008a 0x50a0b7c14906fe 0xc340b7816b057e 0x72a071c01701c6)) (q (w 0x38c07880dd0996 0x7413c848882d7 0x3bc078810f01ca 0x38c0a4801702d6) (w 0x1d403b835c803b 0xf2c1bf835c80eb 0x10540a480f1061a 0x5c086814281c7))) (q (q (w 0x43e0bc8464821b 0x5dc0c5807f0891 0x85c1e283170172 0x5e421d812d0106) (w 0x3bc00e801700be 0x52409f83d101c6 0x5ba00bc401021a 0x3bc00b8171061a)) (q (w 0x4340a4813f01c6 0x109404783f6802f 0x20e24d83fc803b 0xccc05cc46d02fd) (w 0x11c422840e381fe 0x43603280ef8426 0x4b6228834b07b5 0x12e20a4c1dd0425)))))))) (q (q (q (q (q (q (q (w 0xeaa0b5c14f017a 0x1f603d807d036e 0x20a0b7c2cb0421 0x31c1da83cf017a) (w 0x4fc22a84148107 0x66273813b0032 0x10aa063c17902e9 0xe940c5413b89ca)) (q (w 0x4fc19141758802 0xaec1f740198032 0x2e424b413f87ee 0x6600c81468173) (w 0x6ca0bbc33b09c5 0x640a1417f81ce 0x6de14483208033 0xcaa0e5c30d098d))) (q (q (w 0xc1c741db82ae 0x8be185825e842f 0x2209ec16d0279 0x5b618d819d0712) (w 0x75212ec2df051d 0x99c0b64087810e 0x3cc084425f85c2 0xb4406180d504f3)) (q (w 0xc6c257827703f2 0x36a144c2c101ab 0xb8c17481f904f2 0x30c18d82670712) (w 0xa24160816d04ee 0x97c06a427984ce 0x35620a82790582 0xfba0c2c1850155)))) (q (q (q (w 0x97e1e6840b011e 0xf4213cc0c90309 0x54422142438486 0xa3e1f482898802) (w 0x102a14dc2bb0885 0x5f41a742bf87fe 0xa9c0db82ac8597 0x4dc2388214836f)) (q (w 0x76c22b8358855b 0x70c13541db82ae 0x9dc0db41c384da 0xb8416e801484d7) (w 0xb7e079837685a3 0x36246816d0019 0x106a0b6c15b093d 0x75c1cf43238536))) (q (q (w 0xe0c19f83750426 0x5ec0bb43298676 0x9dc182805482ef 0x814104843080ab) (w 0x67a102c1f101aa 0xf7a104c38504fa 0xc5c18c81f504c6 0xcae17b801884fb)) (q (w 0xcce1ed84470921 0xefa15ec0030579 0xdde1e2834f8576 0xc5c0fd810b05a9) (w 0xdf607382a0862f 0x12ba038c0710579 0x422179c2e705e6 0xae21c2c30d01e2))))) (q (q (q (q (w 0xc3424942b981ce 0xb94106438981e2 0xe3e0908476841b 0xeda1cac0e5089d) (w 0xe7e1d983978576 0xeba1d2c0fd084d 0x96423d41fd83fa 0x6b41d743ab84ae)) (q (w 0xedc03283e8835b 0xa0e145828280cb 0xa5a145c2d5075d 0x12d20d8c29d0362) (w 0xe0c1a183710292 0x12d20a4c06b0716 0x1ac01e81a90626 0xfbc07183be8353))) (q (q (w 0xf3420e83b307c6 0x23c0be8162852f 0xba417184ae85ab 0x7740ec848e85c7) (w 0x18c11683290166 0xc1413b82d083bb 0xb4618383ae845b 0xeba082c105075d)) (q (w 0xb841d7410b8216 0xb4e16983ae85c3 0xeba182c305075d 0xb1c06e427784ee) (w 0x7c60f883ae81bb 0xeba0f9c1f3075d 0x7e41d741fb83f6 0x46e163811a83f3)))) (q (q (q (w 0xd6a08ac2c70229 0xb1c1d04307858e 0x38607083ae8627 0xeba1adc36b075d) (w 0xb1c0ff42e985d2 0xdae22d83ae83ff 0xeba173c2e7075d 0xb1c1404015802a)) (q (w 0x82e163820a8503 0xeba16cc2c705b1 0x44c1d743098612 0xb7616e83ae8227) (w 0x122a051c0a3075d 0x4441d743a1858e 0x13e02783ae8223 0xeba08bc2c7022d))) (q (q (w 0x9741d7420f841e 0xed625b83ae84bb 0xeba135c26b075d 0xc5c1d740d581aa) (w 0x15602a83ae862f 0xaf2104c209075d 0xb1c03842bd858e 0x81610283ae80e3)) (q (w 0xeba163c2f3075d 0xb8c1d740ed81da 0x8b611683ae85c7 0x4ae09582830285) (w 0xe12179c3c307ed 0x1fc22e43af84ee 0x48e09181148777 0x1032010c2850041)))))) (q (q (q (q (q (w 0x35c12942858552 0x11a406842538572 0xc4a010c02102b2 0x1042068c197053a) (w 0x9ea0cbc4370576 0xaf2189c1510456 0x11e4108407780ee 0x66c0de81fe857b)) (q (w 0x67e0cb819e8337 0xba20ffc1970931 0x65c00542e9832e 0x260cb80088017) (w 0x8ca002c1970009 0x65c1314233832e 0x8e60cb823884c7 0xa1a0c8c1970321))) (q (q (w 0x65c1e04287832e 0x88e0cb82228783 0xbaa190c1970641 0x65c25842eb832e) (w 0x5160cb81448787 0xc921c6c1970719 0x65c03e4325832e 0xf1e0cb83c680fb)) (q (w 0x9f2104c1970411 0x65c171427d832e 0x98c04a80aa832f 0x101415d84068157) (w 0x5ee0bd843c85c7 0x7fe0de81ff0499 0x2c21e5c03d090d 0xe3201fc03f011a)))) (q (q (q (w 0xc6c01e808d8986 0xf3e06a8268879b 0x31a1efc44b0161 0x50c0a3818b027a) (w 0xf7c19d814b06be 0x3c422a803d0162 0x67a063c0e508fe 0x7bc0cf413d85ca)) (q (w 0x236078808c8287 0x2ba0a3c1f901a5 0x95c0c9416582ca 0x13720c9c2e304b2) (w 0x95e06a819f0412 0x35410f8347028d 0x96613b80c2828f 0x1c0fc820505d1))) (q (q (w 0x87a102c277060a 0x354104825703e2 0x81407980d283e3 0x9dc0f881cf04b2) (w 0x3cc0e74205860a 0x95e182827703e2 0x34c0a381f9058d 0x96406a820504ae)) (q (w 0xc1413b81f1039e 0x91c141828a828f 0xc6413b826b002a 0x8ac13840158636) (w 0x9c40a4847c83e3 0x816253811883f3 0x128c01e807f0119 0x11d40574257896a))))) (q (q (q (q (w 0x130c0ce42598266 0xae413382cd0502 0x5e00b831d01e2 0x2c419d835f02e9) (w 0x38c222417587a2 0x38e1fb83c507a2 0xf7422280270855 0x3fc1e283d1086a)) (q (w 0xb8c04e809507ee 0x2ec215419d87d2 0x1052135c3c507a2 0x672138c2c100aa) (w 0xb04029804d08ee 0x2fc092404d84e2 0x8d4221842b02a6 0xa2a029c255044a))) (q (q (w 0x4960fd82d101da 0x42e092810b0875 0xd141ce82d905d9 0x110c2748289094a) (w 0x107c1e880fd0216 0x3040c6412584ce 0x12941a2835f0856 0x1004133841f07a2)) (q (w 0x41e083843a82a7 0x9c1e2803b0151 0x41c1fb8123088a 0x10040a783b70472) (w 0x4940a9814b05fe 0x13421a83dd0262 0xc6402580fd0216 0x9e17183d10856)))) (q (q (q (w 0x30420f81dd076d 0x40c21d403b8856 0x9e01383e90153 0xbcc25482450581) (w 0x41e20083f704d6 0x614132830300f9 0x1c26a804b0192 0x41c02681030006)) (q (w 0x40e001800709aa 0x2d406480b90789 0xf1413580b8816b 0x1ec01180ab0193) (w 0x135402580fd016a 0x11141e88003000e 0x45409083d100d6 0xfdc08183e90246))) (q (q (w 0x70a011c41f0216 0xe1c12a842b0276 0x4cc1858351049a 0x194200814f087e) (w 0x15c07e804d07d2 0x8c1db841f082e 0x1052032c0a9004e 0x85c143807b8616)) (q (w 0x15c001800709aa 0xc2c14340a9809a 0x1c26a84150582 0x194055c0570006) (w 0x3241e84065809a 0x2ae02680aa816b 0x117c03e803b07a1 0x72c1c284d3014e))))))) (q (q (q (q (q (q (w 0x12c200830f08ce 0xc3c0e284170066 0x15c01380650156 0x134001800709aa) (w 0x15c00381c501e2 0x1941878027009a 0xce1ec843e804f 0x5d2025c2d90885)) (q (w 0x2f4096407d8952 0x49c08a40a780c2 0x29a032c10b00ca 0x1bc11140a7829e) (w 0x99c14381aa8157 0xc00384d5061e 0x72c20a40bd80ae 0xcc20b40c9809a))) (q (q (w 0x9cc0d44033809a 0x10541c8808d0592 0xf3425a833d0582 0x934121841f07a2) (w 0xb5c10580bd07d2 0x15c01384e702d2 0xc3c064803301fa 0x42c02680070006)) (q (w 0x1004011803a804f 0x9c20b80650152 0x11dc160402387a2 0x105c01d84008067) (w 0x108c222403b87a2 0x66c0fa819e80af 0x1961858263049a 0x236239846d02f5)))) (q (q (q (w 0xe4c0a583010591 0x15c222835f025a 0x2341e28065053a 0x74c13984010182) (w 0x134001822509d2 0x9c1fb80ff0856 0xb0420f806b0216 0x7e2001c0df082a)) (q (w 0x30402bc0b303b2 0x84a032c06b0652 0x2a60eb81d9066e 0x100205ec06b03f2) (w 0x105c001806580ca 0xe215841f07a2 0x100422280c10845 0xc09b834506be))) (q (q (w 0xf441fb80ff00d6 0x42c013842b083e 0xfa403680328007 0x8c01d80030067) (w 0x8d402580528007 0x38c13181a5043a 0x2ac03a83b707d2 0xc2c1268467050e)) (q (w 0xc0fb82c1082a 0x9c085804d000e 0x19420b400387a2 0x99c215841f07a2) (w 0xc6406840078006 0x67c10682788097 0x12c1318251037a 0x1441b340538636))))) (q (q (q (q (w 0x13a40a9814b00a6 0x13402c8007044a 0x3fc20a82c10076 0x99c085802707ee) (w 0x2d422240078006 0xfdc07f806b000e 0x9c133841f07a2 0x8c01980030216)) (q (w 0xe00182670076 0x1112003c30d04ad 0x6bc0c9402384b6 0xbbc1368413023e) (w 0xcec226838305da 0x2bc24a8259067e 0x1094011842a804f 0x75420b40238006))) (q (q (w 0xc21583d1084a 0x10ac1e881c90046 0xce037821e8047 0x11ea026c2e30375) (w 0xb8c1b6405185c6 0x19617180d880b3 0x202036c2e3097d 0xb8c052406f85c6)) (q (w 0xe617180388103 0x10a000c2e30001 0xb8c1d5404385c6 0xb041d78414814b) (w 0x32627584008157 0x772043c0bb010d 0x35402740bb817e 0xe40378000809f)))) (q (q (q (w 0xca405980af0082 0x3040d1805900a2 0x10e411c842f038e 0x7ac0f3822507c2) (w 0x2ec20e400183d2 0x127201cc3b9085e 0x10bc15e80c103b2 0x89420e80390002)) (q (w 0xbfc025813c8003 0xe618c823902ba 0x9b2020c0490315 0xdc41c38211066a) (w 0xd72024c35f06ca 0x44a025c3d70576 0xaec064406f84ee 0x3cc15540bf858a))) (q (q (w 0x7541fd40c98616 0xafa068c17d011e 0xec412d82cf04ce 0xb3c15f40d584ce) (w 0x128206cc3b104b6 0x13141d9826d00c2 0xbfc1a081d5044a 0x5c4094807f0782)) (q (w 0xc641c480f10396 0x35400684150636 0x186133847d0762 0x3c01581ed0085) (w 0x2c40578399047e 0xe2c1c1834306f2 0x1072015c3d5011e 0x9bc16183fb0596)))))) (q (q (q (q (q (w 0x23c0ea84170056 0x7541d483fa8057 0x5e417f807f044a 0x3c403081290986) (w 0x34015813f0712 0xc6420a83b101aa 0x11f413383cf0636 0xae15d842a801b)) (q (w 0x1362006c00d09bd 0x3dc0844061871e 0x1054160831b0542 0x59c014804281ab) (w 0x9641a981ed00d2 0xf7c07f835f005a 0xfec21983e3031a 0x752014c08f07aa))) (q (q (w 0xadc1e7802901b2 0x35413983b1011e 0x99c23e800d09be 0x121401e83de8053) (w 0x39408c83210296 0x18416f84bc805b 0x394265847f005a 0x10541d8808f0052)) (q (w 0x11f413383cf0582 0x802014c15f001a 0x292016c33108c2 0xe1c01f82310102) (w 0x96c1f08439065e 0x105400b83c4807f 0xf3c18d83190582 0xaec1338029027e)))) (q (q (q (w 0x5e26f847d010e 0xf40e5805f021d 0x3c422a807f028a 0xb0420a80e5018e) (w 0xa409f831b07f6 0x1072034c01708fa 0x8041b083a70966 0xfec0bc83e30836)) (q (w 0x3c01280428103 0xf7c12c825300ce 0x1fc07e843307f6 0x2040e58171099a) (w 0xc6c160841501e2 0x34014813f079e 0xf8c1ea826708fa 0x99c1d8801700d2))) (q (q (w 0x99c06c84de801b 0x69c14c400d801a 0x2fc26f400f81d2 0x7f2006c00d002f) (w 0x67a012c1470436 0x6fc1e14029834a 0x1a619080fa80cf 0xaa037c30500dd)) (q (w 0x5ba015c2c50182 0x2060f382db044e 0xd1425a8011026d 0x4da008c06b0676) (w 0x34134408781fe 0x9240b982fe814b 0xc6c18c830905c2 0xa1415d813a818f))))) (q (q (q (q (w 0xe2422040d5801a 0x38e18d831901e2 0xf4a07bc00d0991 0x1084201841b0176) (w 0x3dc05d841681f7 0x11f407d815504f6 0x137c06a800d08fe 0x113413f40bb8106)) (q (w 0x1244047833f004e 0x6342238006804f 0x15e194805681ef 0x2ec1d980bb072d) (w 0xb7408283808177 0xc6401082eb05c2 0x67a010c00d0636 0x65417e81f3036a))) (q (q (w 0xdac170835b02b2 0xc6c18c80210692 0x67a010c0bb001a 0x5cc21440fb8272) (w 0xc241018249047a 0xc6c18c82e1018e 0x109a063c0bb001a 0x131203cc06100f2)) (q (w 0x79416980fd06f6 0xc6c19683750422 0x3f605d82e101aa 0xa940be84d102c9) (w 0xdfc10183ef01d6 0x6c411e84190576 0x105403c82070002 0x4ac1b982190076)))) (q (q (q (w 0x11fc072806102b2 0x132405d831b0632 0x4c0214001801a 0x434009c08b0112) (w 0xfec0b5814f0122 0x4fc15d80ff07aa 0x10e264803b098a 0x18c05280d50002)) (q (w 0x1a2000c00d0992 0x39408c814b0796 0x354000804308fe 0x600684c900c6) (w 0x10e07280f50031 0x10c1f1814f01ed 0xaec078840907f6 0x2ec006803b082a))) (q (q (w 0xbea000c2c10002 0x3f40a7836307b6 0x840ef83f507ce 0x29405d8319045a) (w 0x1324031828d0002 0x3ec00a4021801a 0x91c10483b50516 0xc6c13b81b7037a)) (q (w 0x8400ac0bb082a 0x52010c001014a 0x40528021018e 0x6041847d0582) (w 0x5624682bb0875 0xf32000c001073d 0x3c405780b300fe 0x10e11583228043))))))))) (q (q (q (q (q (q (q (w 0x40808157084d 0x11c192804a80c7 0x18c000838d0012 0xb7c0ed4009827e) (w 0x3741d180e50002 0x340af807103a6 0x24025c0e50002 0xfb2031c4c50013)) (q (w 0x1ac1f883ef00ae 0x106c189841680f3 0x34264806b00ae 0xdd40eb82128123) (w 0x840a4833f03e2 0x24420183fb03be 0x1324031806b0086 0x10c2644091801a))) (q (q (w 0x4c12c4043801a 0xf5421980ad01de 0x3fc264806b00ae 0x52405481f08027) (w 0x10c009840307f6 0x18c035809100f2 0x4e00680090992 0xbea010c44b0041)) (q (w 0xef401083f3025a 0x1ac00983fd085a 0x3400484c900c6 0x135416f83f48013) (w 0x5b426c84270032 0x4e000815b01ca 0x8620a80e30029 0x8441df81e5031d)))) (q (q (q (w 0xbec1ba838309c2 0x7340de833f0676 0x8e420a831b000e 0x8411284c500ae) (w 0x1e00684c90002 0x1c11280bd07f5 0x4fc262806b0042 0x1e00680130992)) (q (w 0x16c029807f0081 0xbfc183817d02be 0x417d812d0296 0xc6420084c900d6) (w 0xf1400a8003001a 0x1ac15d8401011a 0x1c07f800d0992 0xaec11283e9087e))) (q (q (w 0x1ac02b84008027 0x132415d801307d2 0x33c1884013801a 0x1440a6832700ca) (w 0x71c16b817d025a 0x57401c82ff05f6 0xa340008319023a 0xa8c20b801501fe)) (q (w 0x132403583d5081e 0x8a4010c415001a 0x342648225044e 0x12541dd82bc8087) (w 0x20401081e300a3 0xe417d81bd04ca 0x2341df80010636 0x34264806b01fe))))) (q (q (q (q (w 0x105400a84170086 0xd7c008806c8043 0x5f407f84230082 0x78c17d808100b2) (w 0xc6c0de841700a2 0x98c02183d5081e 0x3fc04683bf0476 0x8e40e384c900d6)) (q (w 0x400682690042 0x4c1fd83e3082a 0x3413480070096 0x5c23e84df0012) (w 0x1e03580868003 0xb02004c00306b9 0xf1c0e940018002 0xcf2002c00d000a))) (q (q (w 0x34a006c17d035a 0x91c0fd80a306fa 0x413b819708de 0x1052009c415014a) (w 0x418c8013045a 0x41d180048003 0x18403440018582 0x17c122400581ca)) (q (w 0xb540a583a48027 0x124419e846b0666 0xfc1b2818c8043 0xfac07f815104b2) (w 0xe604781d504b6 0xf9401fc17d0059 0xe60478039085e 0x23c0be80130041)))) (q (q (q (w 0x1ac0a384c88027 0xb41f1402180be 0x106c20e817d0026 0xb61fd83ef04be) (w 0x1600281e10909 0xec40168013059d 0xe414d402d827e 0xf8c01f841c8073)) (q (w 0x4fc04780390836 0x90c016c3b1005a 0xb415d82c48073 0x132a016c47f0072) (w 0x37c012403981da 0x1bc013813509d2 0xfa414784150042 0x10941fb842b0072))) (q (q (w 0xb400e80230886 0x7f2011c2bb003b 0x13c09a821b01be 0x3b41828021028e) (w 0x9ec2648225082a 0x10341f184330626 0xe4011825f0836 0xac23f802d003a)) (q (w 0x7fc1e1401d88fe 0x8e000822f0616 0xc72012c1a504c6 0xc2c013c001063e) (w 0x154037401d803a 0x413b80e103e6 0x93403381428057 0x125a016c0010132)))))) (q (q (q (q (q (w 0x214122817700be 0x7420a403982fa 0x3941028358807f 0x13406580068087) (w 0xd7c04583450022 0x4607f818b0082 0x12e075807f02c9 0xc5201fc03f0581)) (q (w 0x58a026c2410372 0x98c03e404f8282 0x11ac17c804e80a3 0x1fc1e480b1067a) (w 0xb4011800900ea 0xa74185805100fa 0x26000844502fa 0xa44004803d0009))) (q (q (w 0x8e1cd824e8013 0x3c1fc81c10062 0x418580030012 0xbdc16f80428013) (w 0x3e0008077063a 0x118c1ae80450009 0x972002c00300ee 0x7c0cf829f03e6)) (q (w 0x3a410781fd0366 0x6f40e0820907f2 0x9dc08882dd036e 0x7bc014401f85a2) (w 0xa6000821f0442 0xca011c0010045 0xaca016c00103ee 0x418e40338002)))) (q (q (q (w 0x13e000824e808b 0x12b2028c0010499 0x417340538002 0x15e000824a80ab) (w 0xeb202cc0010741 0x40cd405b8002 0x6000804880c7 0x1261a9835f0845)) (q (w 0x1960c4834b0949 0x11f2033c06b0171 0xa5a00ec2c1003a 0x1cc001827d0576) (w 0x30c0cf802907f2 0xa618582b10466 0x6840b083550429 0xabc26081e502f2))) (q (q (w 0x46c1fc820d025e 0xbdc0cf827d00ba 0x176185829d05e2 0xab404a81e500a1) (w 0x3e407381a109b6 0x14614a829301be 0x4c402882f500b9 0x74160830b008a)) (q (w 0x582028c0ff01d6 0xaec23583fb02fa 0xfe40038003069a 0x98c0d9817f01be) (w 0x1ac05c837700a2 0x3fc17d80eb0616 0x132423e82c1027e 0x4c418580450052))))) (q (q (q (q (w 0x137c05f82c1003a 0xad415380350642 0xe18580450212 0x15c01880c301a5) (w 0x73c02c80230736 0xc2c1608003037a 0xb401980d68007 0x11fc053839f000f)) (q (w 0x32417d813f08fa 0x7411982b50006 0x22400840298582 0x584198814d019a) (w 0x3fc060804900ca 0x4fc23f847d02fa 0xb0414684df05f6 0x1a008c0290992))) (q (q (w 0x11f4053839f046e 0x7417d813f08fe 0xd3c05a40078582 0x11f407f806b00ce) (w 0x99406282fb027e 0x32400384c900c6 0x1e00880030616 0x11fc07f817d06ad)) (q (w 0x13c03f82fb027e 0x1c02981d103ca 0x6f400182730616 0x23c02040038022) (w 0x11fc23e80d901a2 0x4fc1d884df05f6 0x52001c0170006 0x12c0114007845a)))) (q (q (q (w 0x2a008c1bd039e 0x67c0bf83f9062e 0xbec0be80070022 0xc1413b802b08de) (w 0x11f4010813f08fe 0x4c41608003003a 0xbec0068490800f 0x11fc00384df0762)) (q (w 0x11f409f8021060a 0x105400b82c10006 0xb2c161836e8007 0x564021400784c2) (w 0x2e24280f30642 0x1312006c03f08f9 0x9424140038006 0x39403b800f06d2))) (q (q (w 0x1840c8400f8616 0x1c4154401188ee 0xf403f800b0002 0x4402f80b3015e) (w 0xd7c19d800f0992 0xaec003818b06ee 0x4c1d8830b02fa 0x6160813f08fa)) (q (w 0x10a002c0090009 0xec0ad816d006e 0x401c8377000a 0x137c16080130762) (w 0x11fc17d813f08fa 0xec2000c00d0006 0x11f41608013003e 0xc7c23f82fb027e))))))) (q (q (q (q (w 0x1054000800300aa 0xe1868001802e 0x2002c0f10001 0x2740004007813e) (w 0x2e04d80008013 0x2006c0970001 0x45c000400f8126 0x4e1ec80008023)) (q (w 0x200bc05b0001 0xcac00040198032 0x7e1ca8000803b 0x2010c4c30001) (w 0x3c06d40018156 0x1420a4023801a 0x10540018026800b 0x3c00683f8804b))) (q (q (w 0x39c0c1400d8006 0x10540c88012804f 0x8400184148027 0x42014c0050026) (w 0x2e03d800b030e 0x2c004800701b5 0xde41d3804c800f 0x6040c5835f06c2)) (q (w 0x11fc00183b105f6 0x10541bb819900fe 0xa400380150046 0x340624007800a) (w 0xb040028027000e 0x260098415000f 0x1400180070041 0x600084150012)))) (q (q (w 0xf41ef80470671 0x52c23f800f0106 0xa4017807f02b6 0x9400c815900d2) (w 0xe160800101ca 0x5c00d801d0905 0x9d400f80a10672 0xbc00180b707be)) (w 0x52c23f802900fe 0x564034803d02b6 0x407280250032 0x582)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2456432 : (runProg 5 (evenMask 217) (s2456432,get4 s2456432 0) p2456432).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1.H3 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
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
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z864 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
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
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1964 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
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
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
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
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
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
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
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
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  intro h55 h59 h72 h79 h87 h88 h95 h97 h103 h112 h123 h126
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u18 := Z883
  have u82 := Z884
  have u23 := (R u87 Z1129 87)
  have u24 := (R u88 Z1182 88)
  have u86 := (R u88 (R u87 (R u72 Z1211 72) 87) 88)
  have u84 := (R u88 (R u87 (R u72 Z1214 72) 87) 88)
  have u96 := (R u88 (R u87 (R u72 Z1216 72) 87) 88)
  have u120 := (R u88 (R u87 (R u72 Z1218 72) 87) 88)
  have u34 := Z1712
  have u98 := Z1713
  have u119 := (R u55 Z2806 55)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u55 Z3234 55) 63)
  have u61 := (R u63 (R u55 Z3238 55) 63)
  have u47 := (R u63 (R u55 Z3244 55) 63)
  have u31 := (R u63 (R u55 Z3245 55) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2456432 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u34 Z2137 34),(R (R Z4075 u96 96) u120 120),(R (R u1 Z18 1) u2 2)⟩,⟨Z619,(R u34 (R u18 Z2560 18) 34),Z619,Z619⟩,⟨Z1262,(R Z3121 u123 123),Z1262,Z1262⟩,⟨Z1516,Z3756,Z1516,Z1516⟩⟩,⟨⟨(R u65 Z130 65),(R Z2221 u123 123),Z4122,(R u65 Z130 65)⟩,⟨(R Z666 u79 79),(R (R Z2699 u84 84) u120 120),(R Z666 u79 79),(R Z666 u79 79)⟩,⟨(R u82 Z1316 82),Z3317,(R u82 Z1316 82),(R u82 Z1316 82)⟩,⟨Z1746,Z3861,Z1746,Z1746⟩⟩,⟨⟨Z318,(R (R Z2300 u47 47) u61 61),(R Z4162 u120 120),Z318⟩,⟨Z787,(R u63 (R u55 Z2823 55) 63),Z787,Z787⟩,⟨(R Z1388 u95 95),Z3465,(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨Z1898,Z3951,Z1898,Z1898⟩⟩,⟨⟨Z518,Z2345,Z518,Z518⟩,⟨(R Z940 u23 23),Z2995,(R Z940 u23 23),(R Z940 u23 23)⟩,⟨(R (R Z1469 u31 31) u61 61),Z3615,(R (R Z1469 u31 31) u61 61),(R (R Z1469 u31 31) u61 61)⟩,⟨Z2019,(R Z4015 u126 126),Z2019,Z2019⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u98 Z2157 98),(R Z4103 u103 103),(R u65 Z29 65)⟩,⟨Z630,(R u98 (R u82 Z2586 82) 98),Z630,Z630⟩,⟨Z1268,(R u127 Z3163 127),Z1268,Z1268⟩,⟨(R (R Z1629 u31 31) u64 64),Z3763,(R (R Z1629 u31 31) u64 64),(R (R Z1629 u31 31) u64 64)⟩⟩,⟨⟨(R u1 Z206 1),Z2228,(R Z4136 u112 112),(R u1 Z206 1)⟩,⟨Z718,(R Z2748 u119 119),Z718,Z718⟩,⟨(R u82 Z1325 82),Z3327,(R u82 Z1325 82),(R u82 Z1325 82)⟩,⟨(R (R Z1794 u97 97) u103 103),Z3875,(R (R Z1794 u97 97) u103 103),(R (R Z1794 u97 97) u103 103)⟩⟩,⟨⟨(R u1 Z408 1),Z2315,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u72 Z814 72),(R (R Z2934 u59 59) u61 61),(R u72 Z814 72),(R u72 Z814 72)⟩,⟨(R (R Z1393 u95 95) u123 123),Z3525,(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩,⟨(R u34 Z1910 34),(R Z3962 u79 79),(R u34 Z1910 34),(R u34 Z1910 34)⟩⟩,⟨⟨Z529,(R (R (R Z2430 u79 79) u103 103) u112 112),Z529,Z529⟩,⟨Z963,(R Z3017 u126 126),Z963,Z963⟩,⟨Z1478,Z3632,Z1478,Z1478⟩,⟨Z2076,(R Z4046 u120 120),Z2076,Z2076⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z2193 u47 47) u59 59),(R Z4107 u103 103),(R u1 Z100 1)⟩,⟨Z643,Z2624,Z643,Z643⟩,⟨Z1277,(R (R Z3199 u61 61) u64 64),Z1277,Z1277⟩,⟨(R u34 (R u1 Z1669 1) 34),Z3835,(R u34 (R u1 Z1669 1) 34),(R u34 (R u1 Z1669 1) 34)⟩⟩,⟨⟨(R u65 Z237 65),Z2240,Z4142,(R u65 Z237 65)⟩,⟨(R (R Z748 u31 31) u47 47),Z2767,(R (R Z748 u31 31) u47 47),(R (R Z748 u31 31) u47 47)⟩,⟨Z1341,Z3339,Z1341,Z1341⟩,⟨(R u98 Z1827 98),(R Z3925 u96 96),(R u98 Z1827 98),(R u98 Z1827 98)⟩⟩,⟨⟨(R u65 Z447 65),Z2327,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u82 (R u65 Z859 65) 82),(R Z2960 u123 123),(R u82 (R u65 Z859 65) 82),(R u82 (R u65 Z859 65) 82)⟩,⟨Z1401,Z3578,Z1401,Z1401⟩,⟨(R u98 Z1948 98),(R (R Z3977 u79 79) u120 120),(R u98 Z1948 98),(R u98 Z1948 98)⟩⟩,⟨⟨Z546,(R (R Z2460 u47 47) u64 64),Z546,Z546⟩,⟨(R u87 Z1064 87),Z3108,(R u87 Z1064 87),(R u87 Z1064 87)⟩,⟨(R Z1495 u95 95),Z3716,(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨Z2093,Z4054,Z2093,Z2093⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z2205,(R Z4111 u103 103),(R u65 Z126 65)⟩,⟨Z653,(R (R Z2646 u119 119) u123 123),Z653,Z653⟩,⟨Z1286,(R u127 Z3251 127),Z1286,Z1286⟩,⟨(R u98 Z1737 98),Z3848,(R u98 Z1737 98),(R u98 Z1737 98)⟩⟩,⟨⟨(R u72 Z275 72),Z2265,(R Z4151 u126 126),(R u72 Z275 72)⟩,⟨Z780,(R u63 (R u55 Z2811 55) 63),Z780,Z780⟩,⟨Z1369,Z3456,Z1369,Z1369⟩,⟨Z1852,(R Z3939 u126 126),Z1852,Z1852⟩⟩,⟨⟨Z486,Z2331,Z486,Z486⟩,⟨(R u18 (R Z900 u2 2) 18),Z2966,(R u18 (R Z900 u2 2) 18),(R u18 (R Z900 u2 2) 18)⟩,⟨Z1424,Z3595,Z1424,Z1424⟩,⟨(R u55 Z1968 55),Z4006,(R u55 Z1968 55),(R u55 Z1968 55)⟩⟩,⟨⟨(R Z560 u79 79),(R Z2537 u97 97),(R Z560 u79 79),(R Z560 u79 79)⟩,⟨(R u87 Z1167 87),Z3117,(R u87 Z1167 87),(R u87 Z1167 87)⟩,⟨Z1500,Z3733,Z1500,Z1500⟩,⟨Z2106,Z4063,Z2106,Z2106⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u98 Z2145 98),(R Z4077 u96 96),(R u65 Z25 65)⟩,⟨Z620,(R u34 (R u18 Z2561 18) 34),Z620,Z620⟩,⟨Z1264,(R Z3122 u123 123),Z1264,Z1264⟩,⟨Z1532,Z3758,Z1532,Z1532⟩⟩,⟨⟨(R u72 Z185 72),(R Z2222 u123 123),(R Z4124 u112 112),(R u72 Z185 72)⟩,⟨Z694,Z2700,Z694,Z694⟩,⟨(R u82 Z1319 82),Z3318,(R u82 Z1319 82),(R u82 Z1319 82)⟩,⟨Z1751,Z3866,Z1751,Z1751⟩⟩,⟨⟨(R (R Z323 u8 8) u23 23),(R (R Z2302 u47 47) u61 61),(R Z4163 u120 120),(R (R Z323 u8 8) u23 23)⟩,⟨Z789,(R u55 Z2862 55),Z789,Z789⟩,⟨(R (R Z1389 u95 95) u123 123),Z3467,(R (R Z1389 u95 95) u123 123),(R (R Z1389 u95 95) u123 123)⟩,⟨(R (R Z1900 u97 97) u103 103),(R Z3952 u112 112),(R (R Z1900 u97 97) u103 103),(R (R Z1900 u97 97) u103 103)⟩⟩,⟨⟨Z519,Z2362,Z519,Z519⟩,⟨(R u87 Z960 87),Z3001,(R u87 Z960 87),(R u87 Z960 87)⟩,⟨(R (R Z1470 u31 31) u61 61),Z3616,(R (R Z1470 u31 31) u61 61),(R (R Z1470 u31 31) u61 61)⟩,⟨Z2028,(R Z4038 u103 103),Z2028,Z2028⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u98 Z2160 98),(R Z4104 u103 103),(R u65 Z31 65)⟩,⟨Z632,(R u98 (R u82 Z2587 82) 98),Z632,Z632⟩,⟨Z1271,(R u127 Z3164 127),Z1271,Z1271⟩,⟨(R (R (R Z1630 u24 24) u31 31) u64 64),Z3764,(R (R (R Z1630 u24 24) u31 31) u64 64),(R (R (R Z1630 u24 24) u31 31) u64 64)⟩⟩,⟨⟨(R u1 Z207 1),Z2229,(R (R Z4137 u112 112) u120 120),(R u1 Z207 1)⟩,⟨Z720,(R Z2750 u119 119),Z720,Z720⟩,⟨(R u82 Z1329 82),Z3328,(R u82 Z1329 82),(R u82 Z1329 82)⟩,⟨(R (R Z1795 u97 97) u103 103),Z3881,(R (R Z1795 u97 97) u103 103),(R (R Z1795 u97 97) u103 103)⟩⟩,⟨⟨(R u65 Z440 65),Z2323,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u18 (R u1 Z833 1) 18),(R (R Z2935 u59 59) u61 61),(R u18 (R u1 Z833 1) 18),(R u18 (R u1 Z833 1) 18)⟩,⟨Z1394,Z3572,Z1394,Z1394⟩,⟨(R u34 Z1918 34),(R (R Z3966 u79 79) u96 96),(R u34 Z1918 34),(R u34 Z1918 34)⟩⟩,⟨⟨Z531,(R (R Z2456 u47 47) u64 64),Z531,Z531⟩,⟨Z1023,(R (R Z3092 u59 59) u64 64),Z1023,Z1023⟩,⟨Z1480,Z3639,Z1480,Z1480⟩,⟨Z2080,(R Z4049 u126 126),Z2080,Z2080⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z2195 u47 47) u59 59),(R Z4108 u103 103),(R u1 Z101 1)⟩,⟨Z650,(R (R Z2641 u119 119) u123 123),Z650,Z650⟩,⟨Z1282,(R (R Z3200 u61 61) u64 64),Z1282,Z1282⟩,⟨(R u34 (R Z1729 u2 2) 34),Z3837,(R u34 (R Z1729 u2 2) 34),(R u34 (R Z1729 u2 2) 34)⟩⟩,⟨⟨(R u65 Z238 65),Z2252,Z4144,(R u65 Z238 65)⟩,⟨(R (R Z749 u31 31) u47 47),Z2768,(R (R Z749 u31 31) u47 47),(R (R Z749 u31 31) u47 47)⟩,⟨(R (R Z1364 u31 31) u59 59),Z3341,(R (R Z1364 u31 31) u59 59),(R (R Z1364 u31 31) u59 59)⟩,⟨(R u98 Z1828 98),(R Z3928 u103 103),(R u98 Z1828 98),(R u98 Z1828 98)⟩⟩,⟨⟨(R u65 Z449 65),Z2328,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u82 (R u65 Z862 65) 82),(R Z2961 u123 123),(R u82 (R u65 Z862 65) 82),(R u82 (R u65 Z862 65) 82)⟩,⟨Z1404,Z3589,Z1404,Z1404⟩,⟨(R u98 Z1950 98),(R Z3979 u79 79),(R u98 Z1950 98),(R u98 Z1950 98)⟩⟩,⟨⟨Z547,Z2488,Z547,Z547⟩,⟨(R u87 Z1065 87),Z3109,(R u87 Z1065 87),(R u87 Z1065 87)⟩,⟨(R Z1496 u95 95),Z3718,(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨Z2096,(R Z4056 u112 112),Z2096,Z2096⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z2211,(R Z4112 u103 103),(R u65 Z127 65)⟩,⟨Z654,Z2647,Z654,Z654⟩,⟨Z1287,(R u127 Z3255 127),Z1287,Z1287⟩,⟨(R u98 Z1739 98),Z3854,(R u98 Z1739 98),(R u98 Z1739 98)⟩⟩,⟨⟨(R u72 Z288 72),Z2269,Z4153,(R u72 Z288 72)⟩,⟨Z781,(R u63 (R u55 Z2814 55) 63),Z781,Z781⟩,⟨Z1370,Z3460,Z1370,Z1370⟩,⟨Z1875,(R Z3940 u79 79),Z1875,Z1875⟩⟩,⟨⟨Z497,Z2332,Z497,Z497⟩,⟨(R u82 Z903 82),Z2971,(R u82 Z903 82),(R u82 Z903 82)⟩,⟨Z1430,Z3596,Z1430,Z1430⟩,⟨(R u55 Z1974 55),Z4008,(R u55 Z1974 55),(R u55 Z1974 55)⟩⟩,⟨⟨Z612,(R Z2539 u97 97),Z612,Z612⟩,⟨(R (R (R u87 Z1181 87) u95 95) u119 119),(R Z3118 u123 123),(R (R (R u87 Z1181 87) u95 95) u119 119),(R (R (R u87 Z1181 87) u95 95) u119 119)⟩,⟨Z1503,Z3735,Z1503,Z1503⟩,⟨Z2109,(R (R Z4067 u96 96) u103 103),Z2109,Z2109⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u98 Z2151 98),(R Z4079 u103 103),(R u65 Z26 65)⟩,⟨Z621,(R u98 (R u82 Z2577 82) 98),Z621,Z621⟩,⟨Z1265,(R u127 Z3161 127),Z1265,Z1265⟩,⟨(R (R (R Z1548 u86 86) u96 96) u126 126),Z3760,(R (R (R Z1548 u86 86) u96 96) u126 126),(R (R (R Z1548 u86 86) u96 96) u126 126)⟩⟩,⟨⟨Z194,Z2223,(R Z4129 u120 120),Z194⟩,⟨Z695,Z2745,Z695,Z695⟩,⟨(R u82 Z1322 82),Z3321,(R u82 Z1322 82),(R u82 Z1322 82)⟩,⟨Z1780,Z3873,Z1780,Z1780⟩⟩,⟨⟨(R u87 (R u72 Z329 72) 87),Z2303,(R (R Z4164 u120 120) u126 126),(R u87 (R u72 Z329 72) 87)⟩,⟨Z793,(R u55 Z2865 55),Z793,Z793⟩,⟨(R (R Z1390 u95 95) u123 123),Z3496,(R (R Z1390 u95 95) u123 123),(R (R Z1390 u95 95) u123 123)⟩,⟨(R (R Z1901 u97 97) u103 103),(R Z3957 u120 120),(R (R Z1901 u97 97) u103 103),(R (R Z1901 u97 97) u103 103)⟩⟩,⟨⟨Z522,Z2364,Z522,Z522⟩,⟨(R u87 Z961 87),Z3007,(R u87 Z961 87),(R u87 Z961 87)⟩,⟨(R (R Z1471 u31 31) u61 61),Z3618,(R (R Z1471 u31 31) u61 61),(R (R Z1471 u31 31) u61 61)⟩,⟨Z2064,(R Z4041 u112 112),Z2064,Z2064⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z2166,(R (R Z4105 u103 103) u112 112),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,⟨Z633,Z2594,Z633,Z633⟩,⟨Z1273,(R u127 Z3165 127),Z1273,Z1273⟩,⟨(R (R (R Z1631 u24 24) u31 31) u64 64),Z3765,(R (R (R Z1631 u24 24) u31 31) u64 64),(R (R (R Z1631 u24 24) u31 31) u64 64)⟩⟩,⟨⟨(R u1 Z213 1),Z2230,(R Z4139 u112 112),(R u1 Z213 1)⟩,⟨Z722,(R Z2752 u119 119),Z722,Z722⟩,⟨(R u82 Z1332 82),Z3333,(R u82 Z1332 82),(R u82 Z1332 82)⟩,⟨(R u34 Z1810 34),Z3918,(R u34 Z1810 34),(R u34 Z1810 34)⟩⟩,⟨⟨(R u65 Z443 65),Z2325,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u18 (R u1 Z836 1) 18),(R (R Z2938 u59 59) u61 61),(R u18 (R u1 Z836 1) 18),(R u18 (R u1 Z836 1) 18)⟩,⟨Z1399,Z3574,Z1399,Z1399⟩,⟨(R u98 Z1936 98),(R (R Z3969 u79 79) u103 103),(R u98 Z1936 98),(R u98 Z1936 98)⟩⟩,⟨⟨Z541,(R (R Z2458 u47 47) u64 64),Z541,Z541⟩,⟨(R Z1046 u23 23),(R (R Z3094 u59 59) u64 64),(R Z1046 u23 23),(R Z1046 u23 23)⟩,⟨Z1490,Z3641,Z1490,Z1490⟩,⟨Z2083,(R Z4050 u96 96),Z2083,Z2083⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z2196 u47 47) u59 59),(R Z4109 u103 103),(R u65 Z118 65)⟩,⟨Z651,(R (R Z2642 u119 119) u123 123),Z651,Z651⟩,⟨Z1283,(R (R Z3201 u61 61) u64 64),Z1283,Z1283⟩,⟨(R u98 Z1735 98),Z3840,(R u98 Z1735 98),(R u98 Z1735 98)⟩⟩,⟨⟨(R u65 Z239 65),Z2257,(R Z4145 u120 120),(R u65 Z239 65)⟩,⟨Z777,(R (R (R Z2805 u86 86) u120 120) u126 126),Z777,Z777⟩,⟨(R (R Z1366 u31 31) u59 59),Z3385,(R (R Z1366 u31 31) u59 59),(R (R Z1366 u31 31) u59 59)⟩,⟨(R u98 Z1839 98),(R Z3931 u112 112),(R u98 Z1839 98),(R u98 Z1839 98)⟩⟩,⟨⟨(R u65 Z450 65),Z2329,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u82 (R u65 Z864 65) 82),(R Z2964 u123 123),(R u82 (R u65 Z864 65) 82),(R u82 (R u65 Z864 65) 82)⟩,⟨Z1413,Z3591,Z1413,Z1413⟩,⟨(R u55 Z1961 55),(R Z3993 u103 103),(R u55 Z1961 55),(R u55 Z1961 55)⟩⟩,⟨⟨Z554,Z2511,Z554,Z554⟩,⟨(R u18 Z1081 18),Z3114,(R u18 Z1081 18),(R u18 Z1081 18)⟩,⟨(R Z1497 u95 95),Z3719,(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨Z2097,Z4060,Z2097,Z2097⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z2217 u123 123),(R (R Z4113 u103 103) u126 126),(R u65 Z128 65)⟩,⟨Z663,Z2681,Z663,Z663⟩,⟨Z1288,(R u127 (R (R (R Z3263 u95 95) u119 119) u123 123) 127),Z1288,Z1288⟩,⟨(R u98 Z1740 98),Z3858,(R u98 Z1740 98),(R u98 Z1740 98)⟩⟩,⟨⟨Z300,(R Z2271 u112 112),(R Z4154 u120 120),Z300⟩,⟨Z783,(R u63 (R u55 Z2817 55) 63),Z783,Z783⟩,⟨Z1375,Z3462,Z1375,Z1375⟩,⟨Z1886,(R Z3946 u96 96),Z1886,Z1886⟩⟩,⟨⟨Z504,Z2333,Z504,Z504⟩,⟨(R (R (R u82 (R Z916 u66 66) 82) u84 84) u86 86),Z2990,(R (R (R u82 (R Z916 u66 66) 82) u84 84) u86 86),(R (R (R u82 (R Z916 u66 66) 82) u84 84) u86 86)⟩,⟨Z1436,Z3613,Z1436,Z1436⟩,⟨(R u55 Z1977 55),(R Z4009 u120 120),(R u55 Z1977 55),(R u55 Z1977 55)⟩⟩,⟨⟨Z614,(R u34 (R u18 Z2551 18) 34),Z614,Z614⟩,⟨Z1235,(R Z3119 u123 123),Z1235,Z1235⟩,⟨Z1504,Z3739,Z1504,Z1504⟩,⟨(R Z2112 u97 97),(R (R Z4070 u96 96) u112 112),(R Z2112 u97 97),(R Z2112 u97 97)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u98 Z2154 98),(R Z4095 u120 120),(R u65 Z28 65)⟩,⟨Z622,(R u98 (R u82 Z2583 82) 98),Z622,Z622⟩,⟨Z1267,(R u127 Z3162 127),Z1267,Z1267⟩,⟨(R (R (R Z1552 u86 86) u96 96) u126 126),Z3762,(R (R (R Z1552 u86 86) u96 96) u126 126),(R (R (R Z1552 u86 86) u96 96) u126 126)⟩⟩,⟨⟨(R u1 Z195 1),Z2224,(R Z4132 u126 126),(R u1 Z195 1)⟩,⟨Z713,(R Z2747 u119 119),Z713,Z713⟩,⟨(R u82 Z1323 82),Z3325,(R u82 Z1323 82),(R u82 Z1323 82)⟩,⟨Z1792,Z3874,Z1792,Z1792⟩⟩,⟨⟨(R u87 (R u72 Z332 72) 87),Z2313,(R u87 (R u72 Z332 72) 87),(R u87 (R u72 Z332 72) 87)⟩,⟨Z796,Z2912,Z796,Z796⟩,⟨(R (R Z1392 u95 95) u123 123),Z3505,(R (R Z1392 u95 95) u123 123),(R (R Z1392 u95 95) u123 123)⟩,⟨Z1905,(R Z3960 u126 126),Z1905,Z1905⟩⟩,⟨⟨Z524,(R u127 Z2420 127),Z524,Z524⟩,⟨(R u87 Z962 87),(R Z3016 u126 126),(R u87 Z962 87),(R u87 Z962 87)⟩,⟨(R (R Z1473 u31 31) u61 61),Z3619,(R (R Z1473 u31 31) u61 61),(R (R Z1473 u31 31) u61 61)⟩,⟨Z2067,Z4045,Z2067,Z2067⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z2191 u47 47) u59 59),(R Z4106 u103 103),(R u1 Z99 1)⟩,⟨Z634,Z2623,Z634,Z634⟩,⟨Z1274,(R u127 Z3166 127),Z1274,Z1274⟩,⟨(R u34 (R u1 Z1666 1) 34),Z3833,(R u34 (R u1 Z1666 1) 34),(R u34 (R u1 Z1666 1) 34)⟩⟩,⟨⟨(R u65 Z231 65),Z2233,(R (R Z4140 u112 112) u126 126),(R u65 Z231 65)⟩,⟨(R (R Z747 u31 31) u47 47),Z2753,(R (R Z747 u31 31) u47 47),(R (R Z747 u31 31) u47 47)⟩,⟨Z1337,Z3337,Z1337,Z1337⟩,⟨(R u34 Z1811 34),(R Z3919 u79 79),(R u34 Z1811 34),(R u34 Z1811 34)⟩⟩,⟨⟨(R u65 Z446 65),Z2326,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u18 (R u1 Z840 1) 18),(R Z2959 u123 123),(R u18 (R u1 Z840 1) 18),(R u18 (R u1 Z840 1) 18)⟩,⟨Z1400,Z3575,Z1400,Z1400⟩,⟨(R u98 Z1937 98),(R (R Z3972 u79 79) u112 112),(R u98 Z1937 98),(R u98 Z1937 98)⟩⟩,⟨⟨Z542,(R (R Z2459 u47 47) u64 64),Z542,Z542⟩,⟨(R u87 Z1063 87),(R (R Z3096 u59 59) u64 64),(R u87 Z1063 87),(R u87 Z1063 87)⟩,⟨(R Z1494 u95 95),Z3670,(R Z1494 u95 95),(R Z1494 u95 95)⟩,⟨Z2091,(R Z4053 u103 103),Z2091,Z2091⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z2197,(R (R Z4110 u103 103) u120 120),(R u65 Z125 65)⟩,⟨Z652,(R (R Z2645 u119 119) u123 123),Z652,Z652⟩,⟨Z1285,(R u127 Z3248 127),Z1285,Z1285⟩,⟨(R u98 Z1736 98),Z3841,(R u98 Z1736 98),(R u98 Z1736 98)⟩⟩,⟨⟨Z244,Z2259,(R Z4146 u120 120),Z244⟩,⟨Z778,(R u63 (R u55 Z2808 55) 63),Z778,Z778⟩,⟨(R (R Z1367 u31 31) u59 59),Z3445,(R (R Z1367 u31 31) u59 59),(R (R Z1367 u31 31) u59 59)⟩,⟨(R u98 Z1840 98),(R Z3936 u120 120),(R u98 Z1840 98),(R u98 Z1840 98)⟩⟩,⟨⟨(R u65 Z452 65),Z2330,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u82 (R u65 Z866 65) 82),Z2965,(R u82 (R u65 Z866 65) 82),(R u82 (R u65 Z866 65) 82)⟩,⟨Z1423,Z3593,Z1423,Z1423⟩,⟨(R u55 Z1964 55),(R Z3994 u103 103),(R u55 Z1964 55),(R u55 Z1964 55)⟩⟩,⟨⟨Z558,Z2525,Z558,Z558⟩,⟨(R u88 (R u87 Z1156 87) 88),Z3115,(R u88 (R u87 Z1156 87) 88),(R u88 (R u87 Z1156 87) 88)⟩,⟨(R Z1499 u95 95),Z3722,(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨Z2103,(R Z4061 u120 120),Z2103,Z2103⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z2219 u123 123),(R Z4120 u120 120),(R u65 Z129 65)⟩,⟨Z664,(R (R Z2696 u84 84) u120 120),Z664,Z664⟩,⟨(R u18 Z1297 18),(R (R (R (R Z3316 u96 96) u112 112) u120 120) u126 126),(R u18 Z1297 18),(R u18 Z1297 18)⟩,⟨(R u98 (R (R Z1745 u66 66) u97 97) 98),Z3860,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R u98 (R (R Z1745 u66 66) u97 97) 98)⟩⟩,⟨⟨Z315,(R (R Z2299 u47 47) u61 61),(R Z4158 u120 120),Z315⟩,⟨Z784,(R u63 (R u55 Z2820 55) 63),Z784,Z784⟩,⟨Z1381,Z3463,Z1381,Z1381⟩,⟨Z1887,(R Z3949 u103 103),Z1887,Z1887⟩⟩,⟨⟨Z512,Z2339,Z512,Z512⟩,⟨Z917,Z2994,Z917,Z917⟩,⟨Z1447,Z3614,Z1447,Z1447⟩,⟨Z2016,(R Z4010 u120 120),Z2016,Z2016⟩⟩,⟨⟨Z618,(R u34 (R u18 Z2557 18) 34),Z618,Z618⟩,⟨Z1248,(R Z3120 u123 123),Z1248,Z1248⟩,⟨Z1510,Z3741,Z1510,Z1510⟩,⟨(R Z2114 u97 97),(R Z4074 u96 96),(R Z2114 u97 97),(R Z2114 u97 97)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2456432 ok2456432)
