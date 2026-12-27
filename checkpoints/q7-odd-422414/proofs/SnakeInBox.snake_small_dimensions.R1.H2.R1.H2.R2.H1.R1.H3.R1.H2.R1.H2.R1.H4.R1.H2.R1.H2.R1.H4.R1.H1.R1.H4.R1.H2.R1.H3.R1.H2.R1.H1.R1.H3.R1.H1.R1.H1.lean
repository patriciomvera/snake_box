import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1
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
private def s2542921 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 10603446296) (lf 155655) (lf 155655)) (lf 1876149) (lf 14564270279) (lf 68727060930637)) (node (node (lf 25840603750407) (lf 1335397) (lf 25840603750407) (lf 25840603750407)) (lf 15906349229) (lf 44535523123217) (lf 942183)) (node (node (lf 84023517546404981246148614) (lf 117661569302606) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 4094107701) (lf 118761685926086) (lf 3522845)) (node (lf 1288047087694594070) (lf 68723839311901) (lf 1585320401323098192) (lf 3318163))) (node (node (node (lf 10134610055) (lf 983064) (lf 10134610055) (lf 10134610055)) (lf 11879653543) (lf 113813212455051) (lf 9298240007367613317292)) (node (node (lf 113810124955783) (lf 11677777966) (lf 113810124955783) (lf 113810124955783)) (lf 1071952929991475342) (lf 132505178595473) (lf 16980599003)) (node (node (lf 50029859676187) (lf 128657222615126) (lf 50029859676187) (lf 50029859676187)) (lf 3691307031) (lf 123159866671304) (lf 3326247)) (node (lf 18144022437905) (lf 139100905906333) (lf 128658163130530) (lf 3244397))) (node (node (node (lf 1812062219) (lf 133051376877596) (lf 1812062219) (lf 1812062219)) (lf 90068884478223274941366282) (lf 7315628109) (lf 1085498367919587504)) (node (node (lf 7674638256168252850316) (lf 113262180548666) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 132503030849709) (lf 133605092925651) (lf 139105067180221)) (node (node (lf 120407194820755) (lf 15033221216) (lf 120407194820755) (lf 120407194820755)) (lf 94300641405253634983526424) (lf 53332555817037) (lf 3473723)) (node (lf 88521357631633) (lf 106115557105825) (lf 6912794663) (lf 3424633))) (node (node (node (lf 9887797121270329483274) (lf 131951999451166) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 1417261) (lf 1504246261309030414) (lf 1126033512673722546)) (node (node (lf 14161207443) (lf 123158187999296) (lf 14161207443) (lf 14161207443)) (lf 63225878437907) (lf 14832804051) (lf 3293443)) (node (node (lf 103914654638235) (lf 15704342630) (lf 103914654638235) (lf 103914654638235)) (lf 102816351084699) (lf 121510733389981) (lf 3342661)) (node (lf 811043) (lf 125358554317000) (lf 1630361895557480490) (lf 100065222246416)))) (node (node (node (node (lf 1204359) (lf 12482723864) (lf 1204359) (lf 1204359)) (lf 56628540203047) (lf 15638077641) (lf 110016824881924623227781164)) (node (node (lf 96216999387275) (lf 15704342563) (lf 96216999387275) (lf 96216999387275)) (lf 26941189349391) (lf 62128917192781) (lf 712759)) (node (node (lf 100615985488007) (lf 15369617486) (lf 100615985488007) (lf 100615985488007)) (lf 93091568025198314593337364) (lf 1777753) (lf 3473695)) (node (lf 88521357615255) (lf 106115557187741) (lf 12986944727638820388896) (lf 3473761))) (node (node (node (lf 13355901063) (lf 100066027552796) (lf 13355901063) (lf 13355901063)) (lf 12416589993) (lf 129207314800843) (lf 16040943823)) (node (node (lf 7600770206283894702214) (lf 102266795671606) (lf 7600770206283894702214) (lf 7600770206283894702214)) (lf 35737416622121) (lf 132506252353737) (lf 16846315707)) (node (node (lf 50031738740763) (lf 138552827412566) (lf 50031738740763) (lf 50031738740763)) (lf 100617327796375) (lf 1558296054712582170) (lf 3408175)) (node (lf 53328528793617) (lf 9298010295745849426076) (lf 860261) (lf 3285391))) (node (node (node (lf 9597722763) (lf 100066161770526) (lf 9597722763) (lf 9597722763)) (lf 102815948431499) (lf 15906480331) (lf 1990771)) (node (node (lf 3422724115) (lf 12483076154) (lf 3422724115) (lf 3422724115)) (lf 132504104607919) (lf 133605092909203) (lf 1139548161054703804)) (node (node (lf 120409073868947) (lf 15033368672) (lf 120409073868947) (lf 120409073868947)) (lf 101717040857256) (lf 68725718605901) (lf 3350935)) (node (lf 123705863954577) (lf 106115489988768) (lf 62129454243881) (lf 3375485))) (node (node (node (lf 95118293049483) (lf 11678277678) (lf 95118293049483) (lf 95118293049483)) (lf 4094042157) (lf 131405666967751) (lf 112434528969722038816768052)) (node (node (lf 7748434236364146507923) (lf 128655746220096) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 133603213615283) (lf 14564368533) (lf 3514795)) (node (node (lf 103914654638229) (lf 16912449638) (lf 103914654638229) (lf 103914654638229)) (lf 1126003273486385306) (lf 139103322218701) (lf 3457359)) (node (lf 1859747) (lf 56630687948871) (lf 130307900334251) (lf 117657408552976)))) (node (node (node (node (lf 1335443) (lf 14630469656) (lf 1335443) (lf 1335443)) (lf 100616656707719) (lf 8560262142083443769480) (lf 139104127639757)) (node (node (lf 113809185431687) (lf 16241680498) (lf 113809185431687) (lf 113809185431687)) (lf 1360112928808026126) (lf 123709085573325) (lf 8121032793)) (node (node (lf 819742003734659206) (lf 133054732320846) (lf 819742003734659206) (lf 819742003734659206)) (lf 12685090997) (lf 53332287332377) (lf 3195173)) (node (lf 87971601793166) (lf 103916399599773) (lf 123709622460577) (lf 3162467))) (node (node (node (lf 13745036271623) (lf 117658213859356) (lf 13745036271623) (lf 13745036271623)) (lf 15637881001) (lf 1053962173398221003) (lf 1974385)) (node (node (lf 1187857) (lf 123157516910646) (lf 1187857) (lf 1187857)) (lf 62126769446959) (lf 8855446076609906966728) (lf 2072701)) (node (node (lf 87421711769739) (lf 14630568026) (lf 87421711769739) (lf 87421711769739)) (lf 100617260679318) (lf 120410684874907) (lf 3162419)) (node (lf 53328528777241) (lf 35738221944865) (lf 1908965) (lf 3457393))) (node (node (node (lf 10403045515) (lf 113260301500446) (lf 10403045515) (lf 10403045515)) (lf 129205167055019) (lf 14027432077) (lf 134706483716275)) (node (node (lf 3422773267) (lf 131953878499386) (lf 3422773267) (lf 3422773267)) (lf 106114751733905) (lf 1744981) (lf 1139544861982818492)) (node (node (lf 8043618172539944263826) (lf 15704342629) (lf 8043618172539944263826) (lf 8043618172539944263826)) (lf 33539064422427) (lf 68725987057693) (lf 3473729)) (node (lf 123708011454621) (lf 811075) (lf 132506789159081) (lf 3506557))) (node (node (node (lf 112711552966797) (lf 12886237248) (lf 112711552966797) (lf 112711552966797)) (lf 11879686315) (lf 936862535504150670) (lf 134706483601589)) (node (node (lf 116558702747794) (lf 138551351017536) (lf 116558702747794) (lf 116558702747794)) (lf 133603213598867) (lf 1761367) (lf 3457297)) (node (node (lf 8117288054694580748428) (lf 138554169589866) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 35738222026797) (lf 139103053652125) (lf 3293523)) (node (lf 1384611) (lf 113263121064070) (lf 9224444023324234498218) (lf 15369109520)))) (node (node (node (node (lf 2617368583) (lf 835608) (lf 2617368583) (lf 2617368583)) (lf 3825541159) (lf 58829979639883) (lf 132507057627309)) (node (node (lf 96217938911371) (lf 105564793733166) (lf 96217938911371) (lf 96217938911371)) (lf 792729753094504590) (lf 132505178595529) (lf 66527500640313)) (node (node (lf 84628054252200188107210772) (lf 123159664394326) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 16443220149) (lf 103972048106303450790821912) (lf 3326245)) (node (lf 18144022470681) (lf 139101174472885) (lf 123709555343520) (lf 3359083))) (node (node (node (lf 109962438246537) (lf 15369207836) (lf 109962438246537) (lf 109962438246537)) (lf 32438747504683) (lf 1679437) (lf 1657386792259289136)) (node (node (lf 114910844690577) (lf 131953610063926) (lf 114910844690577) (lf 114910844690577)) (lf 62126769446953) (lf 1728595) (lf 1711436585662906428)) (node (node (lf 120407060603027) (lf 14630715482) (lf 120407060603027) (lf 120407060603027)) (lf 35737953542169) (lf 1126020867820175514) (lf 3473717)) (node (lf 35736342700049) (lf 1441187618644951072) (lf 7047274567) (lf 3178869))) (node (node (node (lf 13624369291) (lf 10604027934) (lf 13624369291) (lf 13624369291)) (lf 8633913991695816810658) (lf 1695823) (lf 1126034063570518226)) (node (node (lf 10403094675) (lf 12885450816) (lf 10403094675) (lf 10403094675)) (lf 8855301943827497320616) (lf 5704933397) (lf 3187075)) (node (node (lf 33537050976269) (lf 16242221170) (lf 33537050976269) (lf 33537050976269)) (lf 1414162721943142426) (lf 123709890977949) (lf 3178821)) (node (lf 1008911880453062800) (lf 1876169) (lf 59930564976683) (lf 85771570872336))) (node (node (node (lf 25840603766799) (lf 14362632278) (lf 25840603766799) (lf 25840603766799)) (lf 12685025453) (lf 1712209) (lf 991347)) (node (node (lf 17044108140563) (lf 15033172035) (lf 17044108140563) (lf 17044108140563)) (lf 3825639475) (lf 119311441748167) (lf 3424537)) (node (node (lf 8117414157133615890572) (lf 16912449656) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 68723570860085) (lf 9298167940976811278492) (lf 3391835)) (node (lf 1482921) (lf 7047028807) (lf 9224444022773874507946) (lf 133050571571216))))) (node (node (node (node (node (lf 155659) (lf 286744) (lf 155659) (lf 155659)) (lf 1026919682631073954) (lf 15638012103) (lf 68727060930605)) (node (node (lf 43432789794823) (lf 1876131) (lf 43432789794823) (lf 43432789794823)) (lf 15906218125) (lf 62128917192783) (lf 942167)) (node (node (lf 100615985488019) (lf 119860592590926) (lf 100615985488019) (lf 100615985488019)) (lf 7852204085) (lf 118761685926038) (lf 3359007)) (node (lf 1288047087694594062) (lf 95509714830349899516968988) (lf 1585320401323098144) (lf 3375457))) (node (node (node (lf 11208351879) (lf 16912449560) (lf 11208351879) (lf 11208351879)) (lf 12416524455) (lf 129207314784459) (lf 16175194347)) (node (node (lf 113811198697607) (lf 131953073193006) (lf 113811198697607) (lf 113811198697607)) (lf 1450033) (lf 132506252353741) (lf 16980598971)) (node (node (lf 50029725442067) (lf 131955757547606) (lf 50029725442067) (lf 50029725442067)) (lf 101717107957927) (lf 51133398212635) (lf 3162411)) (node (lf 35736342749209) (lf 7084401006900703232156) (lf 133056209641634) (lf 3260781))) (node (node (node (lf 2885804043) (lf 10469965852) (lf 2885804043) (lf 2885804043)) (lf 90068884532266470469812234) (lf 7315496973) (lf 1085498367919390896)) (node (node (lf 7674638256168252850312) (lf 117660227125306) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 106114751783081) (lf 118211795902611) (lf 139104664527037)) (node (node (lf 102815008776331) (lf 128657893703776) (lf 102815008776331) (lf 102815008776331)) (lf 106115288719541) (lf 68725987057755) (lf 3506491)) (node (lf 106113677910173) (lf 106115288670369) (lf 1908841) (lf 3449251))) (node (node (node (lf 86321394720907) (lf 133051511095326) (lf 86321394720907) (lf 86321394720907)) (lf 3288703019) (lf 1504245711217672206) (lf 2007157)) (node (node (lf 12013756563) (lf 12885729344) (lf 12013756563) (lf 12013756563)) (lf 92487031301390908245950482) (lf 16443416787) (lf 3326211)) (node (node (lf 121506840682651) (lf 16107044966) (lf 121506840682651) (lf 121506840682651)) (lf 138001260044443) (lf 139103053766813) (lf 3162443)) (node (lf 1368227) (lf 1630279) (lf 131407546245347) (lf 102264245534736)))) (node (node (node (node (lf 1335431) (lf 12885426200) (lf 1335431) (lf 1335431)) (lf 56628003266567) (lf 15638143177) (lf 139104396091627)) (node (node (lf 113809185431691) (lf 15704809578) (lf 113809185431691) (lf 113809185431691)) (lf 1360113478899417126) (lf 62127843418129) (lf 8121131113)) (node (node (lf 118208171532423) (lf 13825261646) (lf 118208171532423) (lf 118208171532423)) (lf 12416622771) (lf 66526963769431) (lf 3490079)) (node (lf 88521357582479) (lf 139101174472891) (lf 123709890961617) (lf 3490145))) (node (node (node (lf 13356032135) (lf 102265050841116) (lf 13356032135) (lf 13356032135)) (lf 11879653513) (lf 120410416439435) (lf 16040943791)) (node (node (lf 7600842263877932630150) (lf 105565330604086) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 26941189333009) (lf 123709085524113) (lf 16846250203)) (node (node (lf 50031738707987) (lf 123159932829786) (lf 50031738707987) (lf 50031738707987)) (lf 101167352135846) (lf 1558295504352788506) (lf 3457327)) (node (lf 53330676293663) (lf 9298023808193998979228) (lf 893029) (lf 3375473))) (node (node (node (lf 10403029131) (lf 102265185058846) (lf 10403029131) (lf 10403029131)) (lf 129205167038635) (lf 13758980237) (lf 7852679219)) (node (node (lf 5570207763) (lf 15369453626) (lf 5570207763) (lf 5570207763)) (lf 132503030849681) (lf 133605361344659) (lf 1139548161054572732)) (node (node (lf 120409073868939) (lf 138553498501216) (lf 120409073868939) (lf 120409073868939)) (lf 105565532897448) (lf 68725718605853) (lf 3375425)) (node (lf 123708011454623) (lf 106115221553312) (lf 66528037642313) (lf 3391869))) (node (node (node (lf 112710479093899) (lf 12215148598) (lf 112710479093899) (lf 112710479093899)) (lf 4094009357) (lf 114912858267791) (lf 112434676543674628493180980)) (node (node (lf 1220629) (lf 131954281152576) (lf 1220629) (lf 1220629)) (lf 102816619585683) (lf 16443482325) (lf 3547567)) (node (node (lf 103914654638221) (lf 131957099724906) (lf 103914654638221) (lf 103914654638221)) (lf 1126002723126591642) (lf 123709890863261) (lf 3490127)) (node (lf 434217) (lf 118211393167559) (lf 131407411962059) (lf 119856431841296)))) (node (node (node (node (lf 89070240874630) (lf 15033171992) (lf 89070240874630) (lf 89070240874630)) (lf 100617059360903) (lf 1663051) (lf 139104127639725)) (node (node (lf 96217938927759) (lf 983075) (lf 96217938927759) (lf 96217938927759)) (lf 97318524510351) (lf 132505178595533) (lf 8121032761)) (node (node (lf 963857191810515078) (lf 13825409102) (lf 963857191810515078) (lf 963857191810515078)) (lf 12416622741) (lf 66526963769417) (lf 3227941)) (node (lf 87971601760398) (lf 139100906021037) (lf 123709823844560) (lf 3309923))) (node (node (node (lf 40133852274697) (lf 119857237147676) (lf 40133852274697) (lf 40133852274697)) (lf 15637749897) (lf 981897982156300426) (lf 1657386792527921232)) (node (node (lf 82209907429036952849072140) (lf 15369420854) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 62125695688721) (lf 8265082710607389065360) (lf 68727329235005)) (node (node (lf 102815008792731) (lf 128657491050586) (lf 102815008792731) (lf 102815008792731)) (lf 1515577) (lf 1126020867820241098) (lf 3277107)) (node (lf 35736342732817) (lf 1441187618913452080) (lf 1941733) (lf 3482023))) (node (node (node (lf 11476787339) (lf 117658348077086) (lf 11476787339) (lf 11476787339)) (lf 129204361715851) (lf 15906611405) (lf 134706483585203)) (node (node (lf 5570453523) (lf 133053390143546) (lf 5570453523) (lf 5570453523)) (lf 132504104607913) (lf 5973385299) (lf 2056431)) (node (node (lf 8043618172539944263818) (lf 15705350250) (lf 8043618172539944263818) (lf 8043618172539944263818)) (lf 1414163272303001642) (lf 123709890978005) (lf 3506497)) (node (lf 123708011454609) (lf 11953940565911115726914) (lf 131957033566376) (lf 3539325))) (node (node (node (lf 918828891648401546) (lf 13825064995) (lf 918828891648401546) (lf 918828891648401546)) (lf 12684992683) (lf 1071971074416656526) (lf 1135041812513980596)) (node (node (lf 116560313360530) (lf 13825065027) (lf 116560313360530) (lf 116560313360530)) (lf 6863008549520194945170) (lf 5973401683) (lf 3391763)) (node (node (lf 8117414157133615939732) (lf 16107110512) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 35738222026781) (lf 9298167940976811344076) (lf 3342675)) (node (lf 1417379) (lf 117661167575174) (lf 8781713157805590528170) (lf 9664512016)))) (node (node (node (node (lf 9597689991) (lf 15704342552) (lf 9597689991) (lf 9597689991)) (lf 3825606697) (lf 99739700883462732043010058) (lf 139104127393965)) (node (node (lf 113810124955787) (lf 113261375242286) (lf 113810124955787) (lf 113810124955787)) (lf 1071953480082866342) (lf 114912858284177) (lf 13872496542763149099064)) (node (node (lf 84628054252200188107210760) (lf 14362124374) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 9002857885867424759956) (lf 123709622509781) (lf 3162407)) (node (lf 18144022470673) (lf 106115557073053) (lf 1013430876934635680) (lf 3391851))) (node (node (node (lf 1138699) (lf 10469818396) (lf 1138699) (lf 1138699)) (lf 58827831877675) (lf 5436448843) (lf 132507192107185)) (node (node (lf 6493974569610265067656) (lf 12214796342) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 62125695639569) (lf 63228026183699) (lf 1711436585126035516)) (node (node (lf 102814874558603) (lf 138553095848026) (lf 102814874558603) (lf 102814874558603)) (lf 66524816023605) (lf 1126020317460381850) (lf 3211577)) (node (lf 53328528744465) (lf 11806208974138999439392) (lf 7047274535) (lf 3309941))) (node (node (node (lf 13624500363) (lf 15369224222) (lf 13624500363) (lf 13624500363)) (lf 8633859947400709554314) (lf 43435743043599) (lf 1126034063570518194)) (node (node (lf 14161191059) (lf 113262583201856) (lf 14161191059) (lf 14161191059)) (lf 8855234388183685070992) (lf 7852466261) (lf 3195139)) (node (node (lf 85837127537679366701088780) (lf 983141) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (lf 103916399648939) (lf 139103053766869) (lf 3195205)) (node (lf 319523) (lf 1745101) (lf 1630362445917470794) (lf 86871082516496))) (node (node (node (lf 43432789811215) (lf 14631067738) (lf 43432789811215) (lf 43432789811215)) (lf 11879686285) (lf 53331750412365) (lf 991335)) (node (node (lf 17044108140551) (lf 835651) (lf 17044108140551) (lf 17044108140551)) (lf 4094074931) (lf 119311441748119) (lf 3522841)) (node (lf 1302559) (lf 68723570860077) (lf 9298154428528259072156) (lf 3473755)) (node (lf 1876137) (lf 5973352521) (lf 1941613) (lf 9664659472))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 1335320) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 1368103) (lf 13490512009) (lf 110016382146554406048989228)) (node (node (lf 43433863667727) (lf 835619) (lf 43433863667727) (lf 43433863667727)) (lf 8707709976289488486540) (lf 53331750412305) (lf 843863)) (node (node (lf 118208171532435) (lf 123159127523406) (lf 118208171532435) (lf 118208171532435)) (lf 7852236853) (lf 118761685827734) (lf 3408159)) (node (lf 1288047087694561294) (lf 106115557187765) (lf 1585320401323032608) (lf 3408225))) (node (node (node (lf 13355835527) (lf 86871887822876) (lf 13355835527) (lf 13355835527)) (lf 11342766217) (lf 120410282221707) (lf 16175194319)) (node (node (lf 113811198828687) (lf 11677925422) (lf 113811198828687) (lf 113811198828687)) (lf 35737416622125) (lf 123709085556881) (lf 16846315755)) (node (node (lf 50031738724379) (lf 133055269191766) (lf 50031738724379) (lf 50031738724379)) (lf 101717107957911) (lf 1558296054712647754) (lf 3244331)) (node (lf 53328528793625) (lf 9298023808194401697948) (lf 1876069) (lf 3309933))) (node (node (node (lf 5033287691) (lf 138548935098396) (lf 5033287691) (lf 5033287691)) (lf 102816082665643) (lf 14027432139) (lf 1085498367650955440)) (node (node (lf 7674638256168252833928) (lf 119859250413626) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 132503030849705) (lf 133605361361107) (lf 139104664395965)) (node (node (lf 120407194820747) (lf 131956428636256) (lf 120407194820747) (lf 120407194820747)) (lf 106115288719529) (lf 53332555816989) (lf 3522875)) (node (lf 123705863954589) (lf 106115490054320) (lf 66528037642343) (lf 3187075))) (node (node (node (lf 95117487743115) (lf 10604183582) (lf 95117487743115) (lf 95117487743115)) (lf 4094009387) (lf 114912858300615) (lf 68727597867093)) (node (node (lf 14161240211) (lf 15369502784) (lf 14161240211) (lf 14161240211)) (lf 102816619602099) (lf 14832836821) (lf 3350935)) (node (node (lf 121506572230797) (lf 16241279078) (lf 121506572230797) (lf 121506572230797)) (lf 1126003273486450858) (lf 139103322218709) (lf 3359055)) (node (lf 1400995) (lf 56630151028807) (lf 131407546245323) (lf 105562780467216)))) (node (node (node (node (lf 1204363) (lf 13825064984) (lf 1204363) (lf 1204363)) (lf 88859811120682653817520134) (lf 14564270217) (lf 132507057873101)) (node (node (lf 87420906365063) (lf 16107044899) (lf 87420906365063) (lf 87420906365063)) (lf 1360113478899417102) (lf 62128917192777) (lf 8121131097)) (node (node (lf 118209782210711) (lf 128656685744206) (lf 118209782210711) (lf 118209782210711)) (lf 12685058227) (lf 53332287348761) (lf 3522847)) (node (lf 87421577519247) (lf 103916399665309) (lf 123709890961569) (lf 3514795))) (node (node (node (lf 7305658333200028598407) (lf 105563585773596) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 15637815465) (lf 129206509461643) (lf 16040714415)) (node (node (lf 7600842271574581174410) (lf 113261912113206) (lf 7600842271574581174410) (lf 7600842271574581174410)) (lf 62125695688745) (lf 132505178546321) (lf 16846250171)) (node (node (lf 50031738707979) (lf 14630559834) (lf 50031738707979) (lf 50031738707979)) (lf 101167352135830) (lf 121510733439131) (lf 3506479)) (node (lf 18143888220177) (lf 1581121) (lf 958565) (lf 3408241))) (node (node (node (lf 11476770955) (lf 105563719991326) (lf 11476770955) (lf 11476770955)) (lf 129204227498123) (lf 14832771277) (lf 64329148424243)) (node (node (lf 3422740499) (lf 12483084346) (lf 3422740499) (lf 3422740499)) (lf 106114751766673) (lf 981902380739747986) (lf 1139548160517701820)) (node (node (lf 6862900449933387776138) (lf 835685) (lf 6862900449933387776138) (lf 6862900449933387776138)) (lf 105565532881064) (lf 68725987057749) (lf 3408193)) (node (lf 106113677893777) (lf 581699) (lf 66528037642281) (lf 3416479))) (node (node (node (lf 95118293082253) (lf 12483584058) (lf 95118293082253) (lf 95118293082253)) (lf 7315365933) (lf 131405532717255) (lf 139104664576213)) (node (node (lf 15944596496403) (lf 133053792796736) (lf 15944596496403) (lf 15944596496403)) (lf 133603213631667) (lf 14832803989) (lf 3383707)) (node (node (lf 121508719763613) (lf 133056611369066) (lf 121508719763613) (lf 121508719763613)) (lf 1548349) (lf 139103322218653) (lf 3162451)) (node (lf 434221) (lf 118210990497927) (lf 131407411962027) (lf 123154966773776)))) (node (node (node (node (lf 1105927) (lf 827416) (lf 1105927) (lf 1105927)) (lf 783718705347707014) (lf 50033081294923) (lf 139104396091597)) (node (node (lf 113810124972175) (lf 1335416) (lf 113810124972175) (lf 113810124972175)) (lf 131403384971431) (lf 114912858316945) (lf 8120901689)) (node (node (lf 963870385950048390) (lf 138552290541646) (lf 963870385950048390) (lf 963870385950048390)) (lf 16443187381) (lf 53332287234073) (lf 3260709)) (node (lf 87421510402190) (lf 139100906021021) (lf 123709823844512) (lf 3342691))) (node (node (node (lf 110512261177481) (lf 123155772080156) (lf 110512261177481) (lf 110512261177481)) (lf 8560118009301034123400) (lf 1053955576194228362) (lf 1657386792527921200)) (node (node (lf 82209907429036952849072136) (lf 12214648886) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 62126769446957) (lf 8855378520966094717072) (lf 1711436585663037532)) (node (node (lf 120407194837147) (lf 131956025983066) (lf 120407194837147) (lf 120407194837147)) (lf 35737953558553) (lf 990912328639266970) (lf 3309875)) (node (lf 53328528777233) (lf 1441187618913452064) (lf 2007269) (lf 3506545))) (node (node (node (lf 13624270987) (lf 119857371365406) (lf 13624270987) (lf 13624270987)) (lf 129205167022219) (lf 14832738445) (lf 138005018468531)) (node (node (lf 82814444134824463330082835) (lf 12483231802) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 132504104607889) (lf 6241820755) (lf 2048238)) (node (node (lf 8043618171440365453450) (lf 16107044965) (lf 8043618171440365453450) (lf 8043618171440365453450)) (lf 1414163272303001626) (lf 123709890977997) (lf 3522881)) (node (lf 1008894837821505680) (lf 1679561) (lf 128108407095464) (lf 3383707))) (node (node (node (lf 918828892453732493) (lf 13825761358) (lf 918828892453732493) (lf 918828892453732493)) (lf 11611234445) (lf 1071971074416623758) (lf 1103514964915290292)) (node (node (lf 116560313417877) (lf 14362001475) (lf 116560313417877) (lf 116560313417877)) (lf 8929061900174174208146) (lf 5973401623) (lf 3211543)) (node (node (lf 8117414157133615939724) (lf 138554572243056) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 68723839311931) (lf 8265136760400524181660) (lf 3211609)) (node (lf 1482915) (lf 1646665) (lf 9224444023324234301610) (lf 128652524994576)))) (node (node (node (node (lf 11208302727) (lf 16107044888) (lf 11208302727) (lf 11208302727)) (lf 7046832169) (lf 120410416455883) (lf 8855504637150434525356)) (node (node (lf 113811198697611) (lf 123156980039726) (lf 113811198697611) (lf 113811198697611)) (lf 1071953480082866318) (lf 132506252353743) (lf 16980599027)) (node (node (lf 1269787) (lf 15369683030) (lf 1269787) (lf 1269787)) (lf 1499191) (lf 123709622509769) (lf 3211559)) (node (lf 35736342749213) (lf 139101174472877) (lf 1859683) (lf 3457387))) (node (node (node (lf 1006739467) (lf 128653330300956) (lf 1006739467) (lf 1006739467)) (lf 32438747488267) (lf 7315529805) (lf 132507057856689)) (node (node (lf 7674566190327676371080) (lf 138550679928886) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 62126769446929) (lf 102158438002440724053245970) (lf 139105067245789)) (node (node (lf 120407060603019) (lf 15033213024) (lf 120407060603019) (lf 120407060603019)) (lf 66524816023593) (lf 1810525) (lf 3359035)) (node (lf 53330676293657) (lf 106115557171377) (lf 6913024071) (lf 3342709))) (node (node (node (lf 7453250302387237781643) (lf 10604036126) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 8633913990596238000266) (lf 1504246261309063238) (lf 1126034063570387122)) (node (node (lf 10403111059) (lf 117660629778496) (lf 10403111059) (lf 10403111059)) (lf 8855301943827363070096) (lf 7852433429) (lf 3227907)) (node (node (lf 85837127663781805736280084) (lf 1876088) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 138001394393267) (lf 121510733455517) (lf 3227973)) (node (lf 352291) (lf 1876173) (lf 1630362445917470762) (lf 10939924496))) (node (node (node (lf 43433863553039) (lf 15033172003) (lf 43433863553039) (lf 43433863553039)) (lf 15906250925) (lf 62127843434573) (lf 991319)) (node (node (lf 30238650343447) (lf 15704342595) (lf 30238650343447) (lf 30238650343447)) (lf 3557187605) (lf 119311441649815) (lf 3391773)) (node (lf 17044242358287) (lf 68723570860061) (lf 9298167940976408625308) (lf 3490139)) (node (lf 1482925) (lf 7047159881) (lf 68727060930667) (lf 138548129792016))))) (node (node (node (node (node (lf 1138823) (lf 12214255640) (lf 1138823) (lf 1138823)) (lf 56628003282983) (lf 14564335817) (lf 110016824868412175078228012)) (node (node (lf 87420906365067) (lf 1335398) (lf 87420906365067) (lf 87420906365067)) (lf 1433647) (lf 62127843434513) (lf 843831)) (node (node (lf 118209782145171) (lf 13825253454) (lf 118209782145171) (lf 118209782145171)) (lf 7852171285) (lf 118211594469526) (lf 3440927)) (node (lf 1288046537603203086) (lf 106115557187757) (lf 1585320401054597152) (lf 3440993))) (node (node (node (lf 11208417415) (lf 10940022812) (lf 11208417415) (lf 11208417415)) (lf 15637749927) (lf 129206375243915) (lf 16175194287)) (node (node (lf 6420178585566483398790) (lf 138550143057966) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 26941189365777) (lf 132505178579089) (lf 16846315739)) (node (node (lf 50029859659787) (lf 14362280022) (lf 50029859659787) (lf 50029859659787)) (lf 101717107859607) (lf 1558296054712647706) (lf 3359023)) (node (lf 35736342749201) (lf 9298023808194401632412) (lf 827491) (lf 3342701))) (node (node (node (lf 5033385995) (lf 10940039198) (lf 5033385995) (lf 5033385995)) (lf 96218878664843) (lf 14832738507) (lf 1085497268139327664)) (node (node (lf 1543675923) (lf 123157785346106) (lf 1543675923) (lf 1543675923)) (lf 106114751783057) (lf 133605361377491) (lf 1139548161054703836)) (node (node (lf 120409073901723) (lf 133055940280416) (lf 120409073901723) (lf 120409073901723)) (lf 105565532897460) (lf 68725718605909) (lf 3244349)) (node (lf 106113677910161) (lf 106115490054304) (lf 62129454243913) (lf 3219847))) (node (node (node (lf 112709673787531) (lf 138549069316126) (lf 112709673787531) (lf 112709673787531)) (lf 3020251149) (lf 131405666967755) (lf 68727597867061)) (node (node (lf 14161436819) (lf 12885737536) (lf 14161436819) (lf 14161436819)) (lf 133602945179827) (lf 16443449557) (lf 3482023)) (node (node (lf 121508719730843) (lf 983142) (lf 121508719730843) (lf 121508719730843)) (lf 1126003273486450842) (lf 123709890928797) (lf 3408207)) (node (lf 1466531) (lf 43435608825863) (lf 131407546245291) (lf 113259361976336)))) (node (node (node (node (lf 1335435) (lf 14362001432) (lf 1335435) (lf 1335435)) (lf 100617059377319) (lf 15638012041) (lf 132507057873069)) (node (node (lf 96216999387271) (lf 16107462768) (lf 96216999387271) (lf 96216999387271)) (lf 1360113478899384334) (lf 62128917192721) (lf 8121131065)) (node (node (lf 118209782145159) (lf 131955220676686) (lf 118209782145159) (lf 118209782145159)) (lf 16443154611) (lf 66526426882073) (lf 3178789)) (node (lf 87971601793174) (lf 139100906021045) (lf 123709890896033) (lf 3539297))) (node (node (node (lf 1122313) (lf 113260167282716) (lf 1122313) (lf 1122313)) (lf 12416524425) (lf 129207314768011) (lf 1080995317913600174)) (node (node (lf 7600842271574581174406) (lf 119858981978166) (lf 7600842271574581174406) (lf 7600842271574581174406)) (lf 35737416622097) (lf 132506252353681) (lf 16846119099)) (node (node (lf 87421711769747) (lf 15369715802) (lf 87421711769747) (lf 87421711769747)) (lf 101167352037526) (lf 121510733373595) (lf 3522863)) (node (lf 35736342732825) (lf 35738222010417) (lf 1876195) (lf 3441009))) (node (node (node (lf 13624254603) (lf 10603749406) (lf 13624254603) (lf 13624254603)) (lf 102816082649227) (lf 15906513101) (lf 134706483716307)) (node (node (lf 5570224147) (lf 128655343566906) (lf 5570224147) (lf 5570224147)) (lf 132504104607917) (lf 1089990970819895442) (lf 9335178535360133824700)) (node (node (lf 8043492070650799079562) (lf 1876070) (lf 8043492070650799079562) (lf 8043492070650799079562)) (lf 1531963) (lf 68725987057741) (lf 3440961)) (node (lf 123705863938193) (lf 680003) (lf 108807751456828358694338600) (lf 3473789))) (node (node (node (lf 112710479126669) (lf 12885426211) (lf 112710479126669) (lf 112710479126669)) (lf 7315234829) (lf 1071971074416656582) (lf 139104664576181)) (node (node (lf 46731190542357) (lf 12885884992) (lf 46731190542357) (lf 46731190542357)) (lf 133602945163411) (lf 16443416725) (lf 3244301)) (node (node (lf 6936696433977169445004) (lf 15704457322) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 35738222026805) (lf 139103053717661) (lf 3277139)) (node (lf 10773348927599370633250) (lf 118211393151111) (lf 9224444023324234498250) (lf 9664503824)))) (node (node (node (node (lf 1543626759) (lf 1875992) (lf 1543626759) (lf 1543626759)) (lf 3288670247) (lf 58829979623499) (lf 139104396091565)) (node (node (lf 113811198713999) (lf 16912769148) (lf 113811198713999) (lf 113811198713999)) (lf 131403384971407) (lf 123709085573321) (lf 66528306077785)) (node (node (lf 31337759301653) (lf 119861129461846) (lf 31337759301653) (lf 31337759301653)) (lf 12685058197) (lf 66526963769369) (lf 3309861)) (node (lf 1318945) (lf 106115557138589) (lf 123709823778976) (lf 3342697))) (node (node (node (lf 109962438189190) (lf 10469810204) (lf 109962438189190) (lf 109962438189190)) (lf 1400875) (lf 1053962173263995018) (lf 1657386792527724592)) (node (node (lf 114908697059469) (lf 128655075131446) (lf 114908697059469) (lf 114908697059469)) (lf 62125695672337) (lf 8855446076609772716176) (lf 1711436585663037500)) (node (node (lf 102814874558611) (lf 133055537627226) (lf 102814874558611) (lf 102814874558611)) (lf 66524816023607) (lf 1126020867820241050) (lf 3326259)) (node (lf 53330676293661) (lf 1441187618913386528) (lf 7047274595) (lf 3539313))) (node (node (node (lf 11476885643) (lf 123155906297886) (lf 11476885643) (lf 11476885643)) (lf 6862972516324592599178) (lf 8707854109071898132620) (lf 133605898215603)) (node (node (lf 10134659219) (lf 138550948364346) (lf 10134659219) (lf 10134659219)) (lf 7084346957107568115856) (lf 7852433491) (lf 3162371)) (node (node (lf 8043618172539877081226) (lf 16108003440) (lf 8043618172539877081226) (lf 8043618172539877081226)) (lf 1414163272302936090) (lf 139103322218715) (lf 3547567)) (node (lf 1008911880453079184) (lf 1745097) (lf 1925227) (lf 9663873040))) (node (node (node (lf 1171471) (lf 14362001443) (lf 1171471) (lf 1171471)) (lf 15906218155) (lf 1071970524325265550) (lf 1135041811574325428)) (node (node (lf 1237015) (lf 14630469699) (lf 1237015) (lf 1237015)) (lf 1482805) (lf 5839151127) (lf 3277079)) (node (node (lf 8117414155484147122316) (lf 16241328242) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 33539064504349) (lf 9298167940976811344028) (lf 3359067)) (node (lf 1417385) (lf 5436416071) (lf 9224435015574619766954) (lf 131951059927056)))) (node (node (node (node (lf 13355786375) (lf 16241279000) (lf 13355786375) (lf 13355786375)) (lf 7046897705) (lf 129206509478091) (lf 9298226494919463764140)) (node (node (lf 96217938911367) (lf 15369355310) (lf 96217938911367) (lf 96217938911367)) (lf 1071953480082833550) (lf 123709085573265) (lf 16980599019)) (node (node (lf 32437673631771) (lf 14362132566) (lf 32437673631771) (lf 32437673631771)) (lf 3825655831) (lf 119311374647496) (lf 3309863)) (node (lf 53328528793629) (lf 139101174472861) (lf 106994141352965631956762658) (lf 3539307))) (node (node (node (lf 2885787659) (lf 131951865233436) (lf 2885787659) (lf 2885787659)) (lf 58827831894059) (lf 5436448781) (lf 1085498367919587536)) (node (node (lf 7674638247921714299016) (lf 105565599039546) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 106114751783085) (lf 120410953392339) (lf 139105067180253)) (node (node (lf 102815008776339) (lf 15369764960) (lf 102815008776339) (lf 102815008776339)) (lf 66524816023577) (lf 53332555817045) (lf 3391803)) (node (lf 53330676293649) (lf 106115557171361) (lf 6913024039) (lf 3252619))) (node (node (node (lf 1155085) (lf 128653464518686) (lf 1155085) (lf 1155085)) (lf 8633913991695749628042) (lf 1504246261309063182) (lf 1099011914909499570)) (node (node (lf 12013723795) (lf 119859653066816) (lf 12013723795) (lf 12013723795)) (lf 1466419) (lf 14564368595) (lf 3260675)) (node (node (lf 85837127663781805736280076) (lf 16913309820) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 103916399583387) (lf 139103053766861) (lf 3293509)) (node (lf 417827) (lf 1876181) (lf 1630362445917274154) (lf 95667175669776))) (node (node (node (lf 43432789794827) (lf 15033720928) (lf 43432789794827) (lf 43432789794827)) (lf 12684992653) (lf 53331750412361) (lf 991287)) (node (node (lf 47830836387863) (lf 983107) (lf 47830836387863) (lf 47830836387863)) (lf 7852171315) (lf 118211661586583) (lf 3490077)) (node (lf 10551681742394114621454) (lf 68723839311925) (lf 1843297) (lf 3539291)) (node (lf 1876141) (lf 14027399367) (lf 68726792478765) (lf 10469212184))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x22624bdc4c70a01 0x1f924bec2b3057a 0x1f7e4be87df0562 0x244c4bec48308b9) (w 0xf824bfc9731292 0xffc2394981880e 0x1a14493498388ee 0x261e1f18500930b)) (q (w 0x259c4c4c6871175 0x26363ea87029317 0x17144a4498f8e96 0x145c40c49919282) (w 0x26563ea874a9327 0x20724cbc98f076d 0x26664b989450a2e 0x6ac4cdc1290301))) (q (q (w 0x267649c886511aa 0x25224cfc67b1031 0x29a4d0c9410cf6 0x125423949a380a6) (w 0x1d563758754934b 0x264e4b389931281 0x1c2c1dc86e90ea5 0x1f063e187c0934f)) (q (w 0x1c9a4d4c4070a41 0x19ec4b149ab8faa 0x161a4d7c973135b 0x26343c149b18356) (w 0x26224dac1851367 0x19ec4b949898cf6 0x26e633d8864936f 0x26244b3867f1169)))) (q (q (q (w 0x1cf63ea873c916b 0x26264b1848f0fe5 0x25024ddc2230659 0x265439349bd8cf6) (w 0x26fe28b880e8e4f 0xcb24e0c4290a65 0x19fc45b49c38666 0x271e2228980938b)) (q (w 0x19ec4b049c988ea 0x27363ea87aa9397 0x273e24a849b07c1 0x1e82386c6eb0e19) (w 0x7bc30387130f7e 0x1e864d587aa8c0f 0xee2287c50f1025 0x151441f49d18562))) (q (q (w 0xd3419649d3926a 0x1cac3d9870893ab 0x233433d88d493af 0x276e07b832c93b3) (w 0x202a4eec6851199 0x19ec47349df8376 0x19ec33e891e93c3 0x278c4c2896693c7)) (q (w 0x27960948182930b 0x272423b49e78356 0x27a611f828c9393 0x27ae0d581a70fd9) (w 0xee42c386990c71 0x1a663a587830f56 0x27b60f382f10025 0x24c24f7c1c90325))))) (q (q (q (q (w 0x1f1439849f18cf6 0x1cc60f782e30e1e 0x17524f9c10d0329 0xdd41d949f58806) (w 0x27e618a867693ef 0x27ee33383790d6d 0xab615685cd0c69 0x14124fec01d006d)) (q (w 0xf824ffc3ff080e 0x28061ff83f10926 0xbca501c9d70305 0x9dc3644a058616) (w 0x1cf43a54a0784e6 0xdd41da83531413 0x72c0c94a0b8356 0x23842ab88f0941b))) (q (q (w 0x182c31f4a0f91be 0x1b9c395828e9423 0x61450ac7091427 0x165c26f89c6942f) (w 0x271e29c85370b2a 0x28661db898f0309 0x286e37687030309 0x28763e587cd0f09)) (q (w 0x4a50fc8790025 0x288644b88a70132 0x1d4c511c78d0f15 0xedc513c585144b) (w 0x1da63d987689453 0x1662515c2d30795 0x1e343b54a2d8952 0xa3c230876b8e5a)))) (q (q (q (w 0x28c64d98584945f 0x28ce3e587cd0e99 0x1e0c51ac7d50eed 0x28e63748742946f) (w 0x1c1451dc7cd0e7d 0x28e651c877c947b 0x1f2243dc87b0025 0x225c0094a3f946a)) (q (w 0x21c643880129483 0x4a521c87f0025 0x1b943b0486d90da 0xf82522c71907a6) (w 0x16642b48565092e 0x15941f04a478b2a 0x107429c4a498ad2 0xeda525c6a10abe))) (q (q (w 0x1b9c3954a4d944a 0x284e50987508e57 0x16cc2da83a30d91 0x542527c1ff0402) (w 0x22620a8c153001a 0xf820a9c8db0c5a 0x220c00948998922 0xb7c1aa488387c2)) (q (w 0x16cc2da86c694a3 0x24a433e897894a7 0x1c0e4e6870294ab 0x2736489867f1159) (w 0x1cba435c86b0025 0xafc1e4472f8dd6 0x157c1f04a57873a 0x1f2e3e687ca94b3)))))) (q (q (q (q (q (w 0x1c42374c6e90e15 0x1c2e0f7873b0f8e 0x80a39dc09b0321 0x21e41014a5b857e) (w 0x1d641e94879923a 0x257c44b820294bb 0x297e1ce83c8912f 0x21924eec9dd1185)) (q (w 0x19fc4324a618cfa 0x1b9438c48499092 0x2640c846e583de 0x296e1618a5a8e33) (w 0xdaa531c5b50cb5 0x26ac3c14a6580a6 0x29a604d887094cf 0x29ae0f181e70661))) (q (q (w 0x236a536c0990329 0x9442fa4a6994d2 0x2940ca42518d5a 0x22ac33f88ee94df) (w 0x22c433f89489157 0x29ce16483c494e3 0x1b5253aca1d0b11 0x284c1db4a778d42)) (q (w 0x29ee0a0818e94f3 0x1e0c3b2c7d50ec9 0x1de253fc46114fb 0x24245244a818f9a) (w 0x25d2541c49d0952 0x1c22453c8a70592 0x2a1e2308a858ed2 0x22741018a5b14bd)))) (q (q (q (w 0x21fe43f893f1296 0xe7444ec2cf0791 0x11bc02a80a694b7 0x54402e4a5f88ea) (w 0x2472544c4470aaa 0x14ca545c95d0cfa 0xdcc4224a8d8856 0xdcc41d4a8f86ea)) (q (w 0x269c0c24a91919a 0x256c38583409527 0x1c2e43480128683 0x4a434ca6b0025) (w 0x16d432c487590ea 0x130c2814a6b8b5e 0x8560f18214952b 0x190c32084090ba9))) (q (q (w 0x217408f883a952f 0xb941b24a99919a 0x102c3224a9b870a 0x111425b4a9d880e) (w 0x2a7e23a8477080e 0x24aa550c6e70f61 0x2a8e41a894b0a96 0x2a9613982810be9)) (q (w 0x2a9e2d9844f0c41 0x12de1eb83db096d 0xd5a3ccc7d50f31 0xd1a3eac37d047e) (w 0xee21a3c34b03f2 0x111421b434b855e 0x1904227861e9553 0x2aae0fd82310c8a))))) (q (q (q (q (w 0x14dc29d84470869 0x2abe11482d6955b 0xed2558c3ef0059 0xc441d44ab39466) (w 0x2ade2d9861e956b 0x2ae6185831106cd 0x2aee1da8a0906a9 0x1c3c55ec7c50dad)) (q (w 0x190a55fc1ef000a 0x1c9c1db4ac18546 0x1b5c0024ac3851a 0xffc1f946d78db2) (w 0x1eb63e587ac8db3 0x11ca562c6630d6d 0xeda36cc4770db2 0x9c412e4ac79412))) (q (q (w 0x2b2e3e687289593 0xcdc4104acd8e7e 0x28241da4337866a 0x28265048356959f) (w 0xb4c568c3a90789 0x2b560fb81f915a7 0x2b5e46a823f1149 0x1d1256cc49907c1)) (q (w 0x17ec35d46eb8dd6 0x2b6e1be88328e8b 0x168e0f485af0b45 0x64a56ec73d0f91) (w 0x182c2f84adf8142 0x1ec4373875095c3 0x1ec630586c68dcf 0x2962571c3351025)))) (q (q (q (w 0x2966299855b8ab6 0x1fb2572c4e70ce9 0x2ba642b8ae780f2 0x1e72575c1490a6d) (w 0x9e414e4aed8f66 0x88414e4aef84e6 0x2bce11f85de95e3 0x76257ac7cd0f35)) (q (w 0xd141e24af78942 0x1e863d0828c95f3 0x1b323cdcacb0f35 0x1f143b64acb89d6) (w 0x1f143b1476d8eb2 0x106e1e9841b0eb2 0x164a3b1c1cb031d 0x10340624afb893a))) (q (q (w 0x228c15787f695fb 0x2bfe14382b11147 0x1aea451c7df1145 0x146c1f04b018bfa) (w 0x2c0e283850307d6 0x140c582c40107e1 0xfac2824b078a0e 0x11942824b098a3a)) (q (w 0xf8426f84e10b26 0x14ea585cb091606 0x18da586c6a7098e 0x26ec10a4b0f8bfa) (w 0x2c462aa83e09377 0x141a589c37d1059 0xf8258ac0270056 0x18b42394b1789ca))))))) (q (q (q (q (q (q (w 0xac2384b19814a 0x2845344b1b8046 0x8b42ea4a6991b6 0xf8258ec63f0c86) (w 0x14741f04b1f89ce 0x9e41d14b218a36 0x2c961f785069647 0xcc2560c5fb1581)) (q (w 0x7dc1a64b2785be 0x2cae59085049653 0x2c42596c4e107c1 0x170c11a45538aa6) (w 0x1cfc3e687668b87 0x125e24b88988e7f 0xcc244cc2230429 0x63c0718b2f9376))) (q (q (w 0x20140094b318206 0xf2c18883c8900b 0x7e40fe82db1667 0x1bb43e486ba966b) (w 0x1455e87588ddb 0xcc018875987a6 0x46408d80ef01da 0xc341e34031835a)) (q (w 0x1682019ca0505e6 0xc6433b4a058c56 0x7c40094abd8d8a 0x2cde25483e083e3) (w 0xcc259cc0870321 0x11342ca4b3b85da 0xbb41b54b3d8b32 0x7ba5a0c6d3167f)))) (q (q (q (w 0x9e41e34a45948a 0x101c2ca4b438796 0x139c3634b458b2e 0x1f9c157889a968f) (w 0x64244dc8a30c4a 0xeaa5a4c0870392 0x16825a5c6c50632 0xd41f045a18b5e)) (q (w 0x29342c1403583f6 0x15dc1ed8578949b 0x15e624785868aef 0x140a5a6c78d0f69) (w 0x13ac32c4b4f898e 0x2d4e262853716a3 0x140a5aac5570d95 0xa725abc5070802))) (q (q (w 0x26cc2c14b59858e 0x14da5aec18116b7 0x19825afc53b088e 0x1c125b0c6a905da) (w 0x28f41ab4b638f9a 0x14cc02c843496cb 0xe041da44358a6e 0xc3c329867496cf)) (q (w 0x16540e784b496d3 0x2dae1ed83d70b26 0xd9a30fc4530c3d 0x1bb43bb4b6d828e) (w 0xb4c32046ed8a4a 0x176e2fe85da96df 0x7e00f8405006d 0x2d8c3bc4b71845e))))) (q (q (q (q (w 0x4a4294899b0ef3 0x128e2518b3696c7 0x2cde20c81210a51 0x191431f827d0c3d) (w 0x1e743d9877a96e7 0x10642f085250f3b 0xc3c18c836496eb 0x2de64d9858696ef)) (q (w 0x1ec2428b7b8306 0x2dfe08f818096fb 0x1ffa5c0c6a90da9 0x1b1a5c1c7d70336) (w 0x6c01b4b858d3a 0xa8200dc0c50182 0x297a578c62d15e2 0x11ca5c3c4750046))) (q (q (w 0x160a5c4c05900a2 0x2e362938b8b946e 0x196a3c5cb4d0f15 0x12343194b4d85da) (w 0x4d40c84b8f8b8e 0x161c53e845c9723 0x2de65bc81809727 0x2cfe3528255167d)) (q (w 0x2e56452867b1141 0xf1a5cbc5170b05 0x3745974b99873e 0x1d863b083d29737) (w 0x6525cec6a50da9 0x28cc35d4b9f8136 0x2e8e23c85849743 0x6025d2c4730f06)))) (q (q (q (w 0x1d545b349b39366 0x1404014850296cf 0x2ea61be8354974f 0x2eae5d383f10a01) (w 0xcb45d6c0270429 0x7e45d64baf8656 0x16125d6c32b065a 0x6ac2938bb1946e)) (q (w 0x113c2c94bb38252 0x188c36a4bb588a6 0x2ee61a2832a976f 0x1ad23aec75d07a5) (w 0xd9a5ddc6330f5a 0x109c2fb4bbd8632 0x2f060698526977f 0x1b525e1c7830b09))) (q (q (w 0x4a41ac4bc58c52 0x108c2aa8532978f 0x2f2609485288847 0xf4a5e5c5210a01) (w 0xc3c33b475f8ebe 0xcba5e6c6590cc2 0x72c59e4bcf962a 0x2f4e3118b9c97a3)) (q (w 0x161a3b6c76d07a5 0x1e343be4a7f94fe 0x2f5627285328efb 0x2f123bbc9950eed) (w 0x188c58e49958d4a 0x2f6628d8baa97af 0x17c42f7805b0865 0x2e162b28b8497b7)))))) (q (q (q (q (q (w 0x2f762cb84e50b31 0x64a5efc4790b0d 0x60a5f0c18f00a2 0xf8c2304be380f6) (w 0x1ec543818297cb 0x27f611289fc97cf 0xbd22d0c1e90b41 0x16d433a42f583ce)) (q (w 0x95e0f282568ceb 0x97212cc1e504b1 0x79412d425d83ca 0x27d62d889f484b7) (w 0xbca339c5b50ce5 0x16d44fc42f383ce 0x19de2da867693f3 0x187212fc1e504bd))) (q (q (w 0x16c42e9461d8b66 0x18862d986208ba7 0x228a2eac5b10ba9 0x16d457248a3875a) (w 0x2b260f28ac895cb 0x2da2502c1e91409 0x13ac55e4b698b6a 0x9060ee8240957b)) (q (w 0x90a335c5ad0cd5 0x16a42e7424383ba 0x19a62d686688b9f 0x1822171c1df05c5) (w 0x16ac30246098b56 0x12f61e784bc8c0b 0x167a106c1db0419 0xeb444d41e183c2)))) (q (q (q (w 0x226e3508b548b3f 0x2d4a019c1e70065 0x77c3984b538d4e 0xd0644983408e63) (w 0x2a225aac56716d5 0x1b840024a898ad6 0x1b8e37180048dc3 0x1236dc6db0009)) (q (w 0x1b7c00246dd8dba 0x35637980d4800b 0x7ba36fc70f03dd 0x1c4c0f746f38e22) (w 0x1c4638a81ee8e1f 0xc220f7c71703dd 0x1d6c1e943098e72 0x1bf63e686fc87a7))) (q (q (w 0x1be206ac7cd01a9 0x1ecc37846f98f86 0x1bfe3c686fe8de3 0x1c0237dc7570df5) (w 0x1f143c847018eae 0x1c563e2871a8e27 0x1b6a38bc7c50e45 0x1f1c37946db8f8e)) (q (w 0xf4e3e383d28de7 0x1c3a36ec7bf0db9 0x1efc3ae470f8f7e 0x1c8e3d487a28e37) (w 0x1c42002c7a90009 0x1e043b847118f52 0x1b863c086e08e73 0x1c823abc7810ebd))))) (q (q (q (q (w 0x1d2439b47218e92 0x1b8e3a486e28e6f 0x4a0f1c1e30025 0x7a400941f583ea) (w 0x7960f2801283d3 0x4a0f3c1e70025 0x220400941f383e6 0x1d6e42380128e93)) (q (w 0x4a3aec8870025 0x223c009475f9122 0x1e0641380128ee3 0x4a3c6c8950025) (w 0x1f7400947919116 0x2e00582028027 0x80a007c00f0405 0xf440f040118022))) (q (q (w 0x89c4fa41e18b4e 0xf462d78a048407 0x2af23d1c4e316d1 0x1aac4e047a98b6a) (w 0x1efe22a8a888f67 0x1d9a3e1c1a916f9 0x175432247679502 0x1f1655b827d03ee)) (q (w 0x4945d447c7963a 0x1f7634e86d48f9b 0x79a413c0230661 0xed2423c00f0016) (w 0x114c321488186e6 0x12f439c8734910f 0x15c12d473985c6 0x223e44c83309117)))) (q (q (q (w 0x224600480e1165d 0x22561b3827304b5 0x2c724e0c3510bbd 0x13845a849f58c2a) (w 0x196c2718660940b 0x2a1654281829513 0x4740c84abd88c6 0x10da5a8c52900ee)) (q (w 0x2da623a846f00aa 0x18fc322827d156d 0x2df63bc852a96d7 0x2e1436582810c39) (w 0x1aec51f8528970b 0x2ea61be854b024a 0x2fa6084810303d1 0x13325f5c39b0791))) (q (q (w 0x16743304bed81c2 0x35c18b80f297df 0x35e0c7817102ea 0x15ac25281cf0b2d) (w 0x2fce029825a97e3 0x1cc25fac2a3076d 0x2c3854bf78436 0x19725fcc00f0022)) (q (w 0x2ff616f8bfb8972 0x117a5ffc70d0309 0x240aa4a85950a 0x1ec2438a849803) (w 0xb7c25c8bee9807 0xbbc081832c97df 0x270e16f89c2980b 0xcaa603c38b0d99)))))))) (q (q (q (q (q (q (q (w 0x22545a04c098442 0xdb41e4489585da 0x149a606c2a31817 0x10643764c0f8efa) (w 0x1de42934c118bfa 0x1aec2fd86429827 0x1da42314c158546 0x1f4c3aa83ba982f)) (q (w 0x1f3432685268777 0x263c1da464d8d72 0x78a60dc1811833 0xb7c4ed4c1d8046) (w 0x307e3058bda93b7 0x1e9630287570f49 0x2f8a610c08d0325 0x18045224c23823e))) (q (q (w 0xa8c31c46018c06 0xf1c13c82da984b 0xe1c1e44c278796 0x17f43194c29859e) (w 0x1dfc37587cc9857 0x30be08e8180985b 0x2f8a618c4b90a05 0x4943264c338252)) (q (w 0x1b9c31c464d8a96 0x152c2934c358772 0xd1416d4c378242 0x224607388909873) (w 0x3ca61dc3190d99 0x141a06cc17501b2 0x111c2f74c3d804a 0x227e44f8bf8987f)))) (q (q (q (w 0x12f25fcc1b71499 0x288c2c0476d8eda 0x15bc2b883e09883 0x31161ed85209887) (w 0x2d1a3d3c6e50f4d 0x311e2908b4789ca 0x1402624c1bd0769 0x312e29283e30972)) (q (w 0xf22626c4b90a4d 0xffc31f4c4f85aa 0x10243204c518806 0x130432c44098c86) (w 0x196a629c69d0cda 0xb541e54c558cde 0x188c5084c57839a 0x316620085209423))) (q (q (w 0x41c32e850709ce 0x1e5e372879698b7 0x317635c8a1d0b05 0x317e1da8a250b05) (w 0x31861b5839304b5 0x2eb25a0cb411701 0x2fe25d6c67713f2 0xc6433b4bf986e6)) (q (w 0x31161ea8c4498c7 0x602632cc510a01 0x102c5084c679462 0x182c6328c69880e) (w 0x4ec1b44c658c46 0x31b6071832c98d7 0x191a637c4a30b2d 0xae41d94c718bf6))))) (q (q (q (q (w 0x199c3328601067a 0x1652300c6bb0d72 0x1b52637cc6f0a36 0x2a0461b4c738d56) (w 0x31de176832a98eb 0x1ef2609cc130301 0x15741f04c798dca 0x1c9412045618ac2)) (q (w 0xfb428242418e1e 0x31ee50e86ba8e1f 0x31f62a8837d0b0a 0xcc4197830b05e9) (w 0x1394226898098ff 0x32061ba83b49303 0xeda09cc1390a6d 0xe4c3664c8386ea))) (q (q (w 0xe843664c858c26 0x1b52643c69f0c26 0xdd45264c898d5a 0x323634f86d49917) (w 0x1ae2647ca370a51 0x18bc36a4ab39566 0x324e51285869923 0x60264ac2810d95)) (q (w 0x11242994c9781fa 0x9ec0bc4c9988a6 0x32762018baa9937 0x30aa64fc2ed06cd) (w 0x185c3644c2b8906 0x328e1c383c49943 0x149a652c2ed175d 0xdf43264ca782fa)))) (q (q (q (w 0x32a63148c8c8c9b 0x1c2e048808b0e15 0x1eca655c6130d91 0xd9a656c4eb09c6) (w 0x1e2c31b4caf81be 0x32ce02984729963 0x1b9265ac3d70ae9 0xee465bc2b50572)) (q (w 0x32ee17c87309973 0xf1a65ec41308e5 0x1eec3344cbf839a 0x31e433447bb8eae) (w 0xc1426d87ba98f3 0x13240838502860b 0x1aec18286b49983 0xbb44dd8b3a860b))) (q (q (w 0x269620f89a49377 0x2b62661c4490c7d 0x13242814ad98926 0x31a45a383e0998b) (w 0x18943ee4b478c16 0x331e1f58b6898d3 0x2daa3e2c4490f89 0x1f1458e4cc39986)) (q (w 0x3326178836a8f8b 0x1a945b4840316d5 0x12641ea86250d4e 0x33363bc81869997) (w 0x196a596c4471659 0x132c09c4ccf85be 0x1e2c31c41398d4e 0xd9a668c48f0af2)))))) (q (q (q (q (q (w 0x40c0c74cd393da 0x335e51c835699ab 0x140266cc6a70da9 0x1b5266dc4c707d6) (w 0xb7c1954cdd8d46 0x338631286d499bf 0x160a671c0fd16c5 0x32c42bc4ce598f6)) (q (w 0x4942934cb1891e 0x9c07081e299cf 0x33ae085819499d3 0x322a676c3ef0a09) (w 0x14f435c4c8b8a86 0xed434786b899df 0xe042a88a4c99e3 0x22ee19f88ba99e7))) (q (q (w 0x141267ac373076d 0x7925f2c76517ca 0x289c6414cf780ae 0xdf435d4a278a86) (w 0xd5c11b829c99f3 0x141426f89c899f7 0x320a67ecb2507de 0x9541b54cff9742)) (q (w 0x340e3738b0e9a03 0x341628b833f18bd 0x1ae2683c7270519 0xdfe1bf83b50606) (w 0x342615282a90dbd 0x342e1ba8a091905 0x34362b5856707c1 0x15145fc4d0f8b26)))) (q (q (q (w 0xdbc19c83b497f3 0x344e2a28b8c9a23 0x345627384df0cb1 0xb2c14e4d1787c2) (w 0x6fc1578a269a33 0x4a464785809a37 0x3476160829c991f 0x2c4268fc0d30e61)) (q (w 0x2b241504b1189ca 0x1abc5754d21853e 0x348e34f87b095d7 0x2fb2692c1c50321) (w 0x28dc2924bed89be 0x4fc4354d278b06 0x29f422f4d298286 0x165a695c58314fb))) (q (q (w 0xb345f54d2d893e 0x34c617883669a5f 0x6a699c397078d 0x8ce0628233081e) (w 0x1412207c6970d69 0x45234bc193004a 0x9fc0394115801a 0x1f52039c17102e6)) (q (w 0x4840c14d35824a 0xe611780389a6f 0x2c0252cc6a114b1 0x2b761be87d515ba) (w 0x34e61f7809108e1 0x34ee1f7809108e9 0x34f6350855b0a6d 0x2c0269fc6a70cc1))))) (q (q (q (q (w 0x141253ac48f14ea 0x79a6a0c50119d2 0x2a5a6a1c0df0042 0x1e826a2c1f70582) (w 0xeda3d0cb0f047e 0x37c0f34d479412 0x196418782f29a93 0x2aa423a4d4b8cc2)) (q (w 0xa8402b8d209553 0x29ee0828a7a9a9b 0x19826a7c4c70cc1 0x35462638659061e) (w 0x320a19ac3351019 0xa82681c2bd1a06 0x21ea6a9c1e503c6 0x20426aac10b020a))) (q (q (w 0x2b341ab4d57837a 0x2b8e57188b09ab3 0xfbc59284df0a09 0x2b3656683529ab7) (w 0x63a3cdc79b0bbd 0x4144024d5d820a 0x5140c84d5f901e 0x358e57685e09ac3)) (q (w 0x7e411182f50659 0x2afa6b2cc7f042a 0x1622105c20b040e 0x15d22c4cb0f0f16) (w 0x1e2e36586c908a6 0xa2a55fc6291911 0xc3c3644d678e5e 0x137c27c89c89ad3)))) (q (q (q (w 0x1c9e393828a9393 0x1412651c2cf1945 0x2f526b5c40b0806 0x1bbc0304bd58bd6) (w 0xdf441f4d6d8dba 0x9dc141805c9adf 0x140c0128b049ae3 0x8c63f4b058a0e)) (q (w 0x2b341484c7f9aca 0x35ce1b68ac2959b 0x35d626184e50a05 0x331e1ea89ff198d) (w 0x287e0848103143d 0xd9a08ac0070229 0x287c0ca4c6198c2 0x32f623c8cbc9aef))) (q (q (w 0xd4c66fc20519bd 0x35e639786eb0516 0xcbc19581091a91 0x2dac20184749af7) (w 0x2b426bec6250932 0x7e4568c1f70442 0xcb41958109042a 0x16642b384969aff)) (q (w 0x360e30d86cc9b03 0x832593c205164d 0xfca6c2c6db0e3a 0x4c40c84d878802) (w 0x48c076815c9b13 0x17c422485f88247 0x237434288e68bf3 0x1f404287da9b17))))))) (q (q (q (q (q (q (w 0x214403c87e69b1b 0x1a1c4854d8d9b1a 0xfa61f484609b1f 0x258a6c8c4870c71) (w 0x161a6c9c8b90d0e 0x20d253ec48314fa 0x6a43f24d958702 0x63a6cbc8e1109a)) (q (w 0x47c4174d998266 0x20fa6cdc8c110a2 0x36764688861023e 0x258a6cfc5510b05) (w 0x1a1c45e4da18d0a 0x248a6d2c9691b47 0x1a8c6034da19b42 0x3c005875e980f))) (q (q (w 0xafc005495992b2 0xafc4234da78586 0x2c4364da98586 0xdaa6d5c8cb001e) (w 0x64a6d6c1470d5e 0x1d9c22f4daf813e 0xa6a6d9c5291b63 0x3c00581e503c6)) (q (w 0xa6c0288c1c9b6b 0x446d54c1d853a 0x36d60088db49b57 0x36de29684e1099d) (w 0x216c005800f0eb5 0x2c026dcc85b0022 0xe040d9854b0776 0x1b2427586748777)))) (q (q (q (w 0x196c54489f89b77 0x36fe04f88709b7b 0x2ada6e0c6270535 0x113e3208645089e) (w 0x21c26dfc0991b7d 0xd926e1c13f0286 0x36ec6424dc58622 0x32161c986130d3e)) (q (w 0x19d26ddc4e10999 0x189c30e4acb9596 0x1b2c364825b08a6 0x96a503c6d3140e) (w 0x1b3413b861d0c4e 0x281c36983db09d6 0x371e0718330940f 0x185c6a2c6271a89))) (q (q (w 0x372e35785389b93 0xa626e2c30b1b89 0x19ca6e6c2290446 0x123c48746739596) (w 0x15144224acb890a 0xf4432d4dcf8a86 0x18b414e4dd18da6 0x210c28b87fe9ba7)) (q (w 0x24e428b88109bab 0x37666b585d49baf 0x117a6edc61b0d91 0x1e540f04ddd8eca) (w 0x106422e4ddf8dca 0x378e0978d5c9bc3 0x15ac2cb845102f1 0x379e2648b069bcb))))) (q (q (q (q (w 0x4a6aec13f1ab9 0x37a604f80930132 0x37ae085809f0329 0x14941f18c170ef5) (w 0x37b60868868982f 0x121c3bd876908b9 0x84c198445d8a56 0x23ac20c845c9bdf)) (q (w 0xe6206803888bb 0x21a2261c4c307c1 0x37c60868087011a 0x14146f9c0250329) (w 0x37ce0858df29beb 0x1682698c6a91a61 0x154449d4df78bda 0xda26e7cdcf1066))) (q (q (w 0x37e60a1819100a6 0x15ea6fdc6230b41 0xd9a6fec595167a 0x350e6fc81911a86) (w 0x1d126ffc0551619 0x114c30e47458f96 0x380e1c783649c03 0x15ea5fdc66317f5)) (q (w 0x2a8a702c3d507ae 0x38145a24aa39b9e 0x1b2470086ca9c0f 0x14f428485949c03) (w 0x145c0dd8cb09c13 0x38360dc88009c17 0x383e25284ab07c1 0x1134524855b0ae9)))) (q (q (q (w 0x168a708c4eb1886 0x168e2fa85f30d4a 0x384e217813d0a71 0x12ca70ac5171001) (w 0x120c2c24e1787b6 0xa7c029825c9c33 0x38762e286349c37 0x1ec270fc38b0789)) (q (w 0x1b323d8c60b1876 0x53261dc6c91c22 0x17543234e1180b2 0x388e0de88009c43) (w 0x14a2712c4a30b25 0x12b41f04e278832 0x16542758dfc9c53 0x8340f582e29c57))) (q (q (w 0x344370871f0e6a 0xa341a983570032 0x1d2c4d5873d0516 0xd5a0f5c23f0766) (w 0x26ac39e828d0082 0xecc0f5874b0083 0x8fc02041eb847e 0x177611f85dc8083)) (q (w 0x1b3238fcdbd0659 0x1640ab47358a7a 0x127c04b84729c5b 0x38c631286449c5f) (w 0xe961d281fd074d 0x35021d3c09715dd 0x2a5a577c0070056 0xb2719c1ff0502)))))) (q (q (q (q (q (w 0x38d604f81090426 0x143a71bc1e31af5 0x14344a4450b8a16 0x2462285c50b1042) (w 0xd141e5450f937e 0x33524dfc2c31233 0xbd26e3c1031b8e 0xc3c32980e781ce)) (q (w 0xf5c1ed84b4861f 0x54c22e88e89c73 0x249a0a9c62b0c4e 0x14d222ec50b0a1e) (w 0x1402285c555084a 0xe741e2450f993a 0x14c14d4535857e 0xcac06f82f48aab))) (q (q (w 0x187436840df865e 0x323264ec3db0aca 0x155414f4e3b8c56 0xb4c1678db88aab) (w 0x12742578d8c9c7b 0x390633d885c9c7f 0xd7606f835d0655 0x390e1168227053d)) (q (w 0x27cc0a1813f10d1 0xf546be4e45821a 0xf5421b89829afb 0x325e0cc8c969c8f) (w 0x27ac3ed81bf10ad 0x271e2ac89c693d7 0x161a724cb210b31 0x6dc5144e4b8906)))) (q (q (q (w 0x14745884a2986e6 0x39361d186cc9623 0x36da5f6c4fb17d9 0x16cc30f4db781ca) (w 0x1c2e04b870a8c3f 0x287a128c62b04a1 0x27ac6cb4a1f821a 0x365e3168e2e93d7)) (q (w 0x108a6a7c6a71a9d 0x1aa466444238d56 0x32363118c8c9993 0x3722423c011108d) (w 0x1a7c3d84dc983fe 0x37be0878dee8f63 0x32126bbc9f31aed 0x29ac5e64c8583fa))) (q (q (w 0x22563548894979b 0x2d1a3b6c3cf0ed9 0x16b43dd4b478d3e 0x33ce0db8cf28f77) (w 0x82a717c0211609 0x189c36a420b83b6 0x2e1634e8b849c9f 0x2ba0a9c28702a5)) (q (w 0x3542056c0ad000e 0x18b458340af8d4e 0x35160ff8d449aa3 0xeea682c1bd1a09) (w 0x14bc21b43bb857a 0x232c6d5452f80b2 0x2a2433b865a9b57 0x30f60108c3c9ca3))))) (q (q (q (q (w 0x532729c6e90305 0x30020a6c0070012 0x39560ca8c01800e 0xf1272bca230b05) (w 0x1ff272cc3430732 0x97272dc915090a 0x397614d855504ee 0x2ada72fc3430789)) (q (w 0x10645d44ab787aa 0x398e22284329cc3 0x227a732c5b317b5 0x85244fc3450686) (w 0xc341ae82f50012 0x16c42d9864085eb 0x399e1f8850486bb 0x1752734c021065d))) (q (q (w 0x4bc66a4ab7956e 0xfce72383f29cd7 0x3072736c1b11059 0x17144bc4e6f80ae) (w 0x31b466a4e7192d2 0x2646c44c6d8206 0x17bc02d82569ce7 0x70c5cc4e758be2)) (q (w 0xc601d80309733 0x34ca2e7c7970b9d 0x42471b47978386 0x35ec10981e29c6f) (w 0x40c0848d529af7 0x1fb424389049cef 0x27be04989ee9cf3 0x188273dc1bb1001)))) (q (q (q (w 0x1d722f8c5f10bf2 0xafc6d3800f0022 0x443c646218586 0x25746d3c00b001e) (w 0xafc73fc3431cfb 0x10b436c4e818452 0x17f46584e83800e 0x3a1e20c852a9d0b)) (q (w 0x3152744c4190bc1 0x19c432f4c558d3a 0x3a2e09881d88ce3 0x1ae2271c4e30a05) (w 0xd9a746cc37147e 0xe140fe8a9b1116 0x2be61698af89d1f 0x36f2748c6a906c9))) (q (q (w 0x1e742f04e9385da 0x3a5630b86cc8f3b 0x328274bc5a11ca1 0x1b32650c6170ce6) (w 0x15ac5904e998aae 0x3a7601481129d37 0x3a7e652822118ed 0x2c007801103d1)) (q (w 0xb944234ea18b5e 0x3a9600881e29d47 0x3a9e421854b1271 0x1962754c62d0da9) (w 0x131c5d34eab898e 0x3abe07d86e29d5b 0x1eb45874eb18ec2 0x189c68c47ad9602))))))))) (q (q (q (q (q (q (q (q (w 0x3ace5508b0e9a33 0xcb2748c2ed1d21 0x9e1768c77004e 0x1b2275accb70ec1) (w 0x1443ad4eb78d46 0x3aee18a865a9d73 0x2c5a339c6731d6d 0x2c5e28185070802)) (q (w 0xe1c1258e911909 0x3af629684cc990b 0x39a275fcc990c39 0x8475c4e698046) (w 0x3b0615987da9d73 0xcb255bcab7089d 0x26e442e4ec3820e 0x149c5fd86b89373))) (q (q (w 0x3b16314885e97f7 0x3b1e351838f06cd 0x2ef63548bbd1699 0x3b2602b805b1619) (w 0x357e278810b1abd 0x3b2e08181091009 0x2012766ca130765 0x2c40b800f0022)) (q (w 0x2c3c84ecf902e 0x3b464a98011001e 0x2f9c55085b91b21 0x121c4f281290e12) (w 0x2c0f24ed380f6 0x3a847284ed58022 0x2c43a4ed7868a 0x3b664848011001e)))) (q (q (q (w 0x34aa76dc4450c8d 0x20ca695c07d0832 0x60c4f28edd823e 0x233250aca151dbf) (w 0x1e6c4f44ee18d02 0x1a7c570479b847e 0x3b8e351836495c3 0xd5411f811f1079)) (q (w 0x3b7c3828a3b06a6 0x3b9e1cf81d49dcb 0x1f8c46085451a55 0x233c41588c7118a) (w 0x241420c892a9a57 0x3bae2e084609dd3 0x3b72776c68112c1 0x10645b14eef8252))) (q (q (w 0x3bce1c58ee29de3 0x1d72570c62315c1 0x189c5ca4ef58d0e 0x1a0c34289649def) (w 0x3bee34388189df3 0x1e3277ec0f70a05 0x44005875f0cf2 0xb3c2da8315001e)) (q (w 0x1b4c5b786410da2 0xd0c4c5475f8d3a 0x19e44ac498b9b4e 0x22d41a189598022) (w 0x151443d498b9316 0x4400587811486 0x2c5214da7801e 0x1f5a77fc00f0022))))) (q (q (q (q (w 0x22d2780c1b50362 0x207a4c5c98b068a 0x19e44a4481f8cf2 0x16cc4c54947928e) (w 0x49409488249317 0x24dc33c89389e07 0x3c16090882a926f 0x1a743af86171315)) (q (w 0x1b0636086408ebf 0x2cda1dec6d3077a 0x24bc41c87291502 0x2a0c71f8a49051a) (w 0x262e29e84a90ada 0x3c1e0d081a50fd9 0x3c2614689d713c9 0x1e43f889590ff5))) (q (q (w 0x262c78389371e12 0xa8c34e86a11c7a 0x3b4411f8ecf05aa 0xb3c3518dab0d3e) (w 0x1f4007801292b3 0x1b642598ed907b2 0x14bc0818109021a 0x113403b81910326)) (q (w 0x24fe49f8efe8a5f 0x16044c5ca670519 0x14f42bf85170a5e 0x1f46d9452f88f2) (w 0x20e43f88419024a 0x15b45418a49125e 0x39f4297893f0952 0x36ac767823f12b2)))) (q (q (q (w 0x1a8c1a1889f1da2 0x2dbc29e869f0d42 0xb2416a83c30546 0x18fc23c8641059e) (w 0x1b4c1de875f0d7e 0x44005875c877b 0x22d2297c94f001e 0x1b041e243bd877a)) (q (w 0xf1a35fc3bd0da6 0x1dac22f46c18732 0x12ec06a475f851a 0x82c07680f905c2) (w 0x28543828239047a 0x20f403c8d371e12 0x74440d885f1e06 0xe641e381970396))) (q (q (w 0x25b44b087f505ee 0x356768895111fa 0x11cc2fd84130bbd 0x1dc71f8d8d0c7e) (w 0x1d043958aed13d2 0x35411f8f0306b2 0xa8c34e869f0da6 0xb245ca82cf05aa)) (q (w 0x1a841de86bf05a6 0x3b677088d281ab 0xf1c0e581d101aa 0x1a745d782df05ea) (w 0xef435f82d30592 0xbd45d740d58d46 0x1a7435181cb078e 0x1afc16482d3077a)))))) (q (q (q (q (q (w 0xe7c76e83568417 0x74476f423d86da 0x1ba411e83c7032e 0x27a4394872d1476) (w 0x8fc105885500f2 0x35449988c50fd6 0x1a7c35086a3172a 0xb2416a82a3077a)) (q (w 0x1e478440d58d7e 0x22d406a89468417 0x1a0c48040d58d3a 0x42408686d91222) (w 0x8142098419065e 0x27a4145852900ee 0x1d043a1872b0efa 0x395c396423d847e))) (q (q (w 0x8140cb845d0516 0xcb419583c7021a 0xd641ab82df06da 0x8f611f857f047a) (w 0xb8642186791081 0xb8211ec23d0a8a 0x8f645a823d024a 0x1b4c11e8eed12d9)) (q (w 0x2e54151869d0d3e 0x2e6435f82c901aa 0x1214695423d877a 0x1f8c0da857f1182) (w 0x8f407642e19056 0x1a8449b86a30d3a 0x6a4105423d8d3a 0x1fe443182f5847e)))) (q (q (q (w 0xbd443243bd92da 0xef433c896f0ff6 0x24dc07682d50546 0xb2406a8b95047a) (w 0x1a8c350869d0d7e 0x128471840d58d3e 0x2d7c58b853681db 0x102c4bd423d898e)) (q (w 0x101c4bd43bd8806 0x2144da440787fe 0x18b45c4440b9c32 0x1a0e08f8c968977) (w 0x3a4235fc1c70791 0x139c4fc424b8496 0x1dae010818e8e5b 0x204a3fcc2b1076d))) (q (q (w 0x218e47088418346 0x5cc0b7806f0ae5 0xabc03c8a9280df 0x19a439b87bc82e7) (w 0x23aa334c2ff05c6 0x258239bcaff0fbe 0xa3c4f488b70412 0x165435e8e2a8413)) (q (w 0x1ef65d089f68d7b 0x177216cc22905b1 0x68c42e489f8bfa 0x92474848d39032) (w 0x152c7464249870e 0xbb432e49118702 0xf442f6825a926f 0x25660fe8b28928f))))) (q (q (q (q (w 0x60a4b6ccd70a51 0x82a50ac12900f2 0x1e44294a67847e 0x2ca62a687569507) (w 0x63a5afc33f1891 0x90a5b7c1331a86 0x15343b04b998086 0x198c6674ba18a9e)) (q (w 0xa2c5cc828e9893 0x2ca62a78b289733 0xa2c14680190419 0x18cc1fe8586992f) (w 0x103c2c043fd891a 0x333e59486b4881f 0x153c2a684830835 0x2c0458783fd0a86))) (q (q (w 0x1d4c3e58aa11446 0x17f41db874d0ea2 0x1b7c38a8c9687fb 0x153607b81808837) (w 0x64238ac4cb15d5 0x94c14e4aeb8126 0x34ae4ac825c99af 0xa726a1c5430b09)) (q (w 0x4c459c4db3813a 0x1f4434a8e569c57 0x317a71fc6b91566 0x317e71f868f0d1a) (w 0x20c271fc0231675 0x2b041db4e8d823e 0xa8c4fb4ac18d76 0xed43bb8bc89dbb)))) (q (q (q (w 0x183420f85f49dc3 0x3bfe24f85989ddb 0x16642ca85671c1d 0x198454484cc9e17) (w 0x1aec2ec85289e1b 0x2d6611b8b588bb3 0x2fee3e58a8117f5 0x3c3e1ab8a3d030d)) (q (w 0x1d626a1c48f1a85 0x1374063801707f6 0x161435c843f007a 0x5740c181810b06) (w 0x1ba451187c902be 0xd543a1873d0dfe 0xf61be811f0aa2 0x10fe094854318cd))) (q (q (w 0x1db226ec27b02dd 0x2a04626475989b2 0x3c4e24b85929e23 0xa1278ac54519cd) (w 0x13a40bc4f1780be 0x3c6e24786369e33 0x2b0a78ec70d17c5 0x114c1f04f1f810a)) (q (w 0x191a790c643153a 0xb540764f238466 0x3c962a186b881db 0x34b2793c66d0d95) (w 0x13947904d2d83a6 0x3ca60428f0e9e43 0xa32795ca490b29 0x4a45fd4f2d93ae))))))) (q (q (q (q (q (q (w 0x10644b64f2f8a86 0x3cce25c8b749e63 0x24964928679124d 0x3cbe0948a511e5d) (w 0x17d279ac5d906ad 0x177a79bc27104fa 0x8fc2fe804107fa 0xac41db874b0f32)) (q (w 0x129c714404186ea 0x129e11f835287fb 0x1eec0f682ff0f4a 0x1aec35c843d09b6) (w 0x1d341fd873d0f96 0xedc5138c8b0e96 0x2eba0f6c54306ea 0x34465d43fb85ce))) (q (q (w 0x266a068c35706a6 0x276c1aa47a581ee 0xc5418886c893b7 0x3ce64f189269c53) (w 0x37062aa825d1b81 0x315279dc07d08bd 0x1e9c3044f3d85ce 0x1e9e20c875e8c13)) (q (w 0xcaa79fc6930c69 0x2792186c30d0622 0x152c5fd4f41810a 0x2bce20c8af29e87) (w 0x18d27a2c20f01bd 0x16ec1474f478b6e 0x8fc6ac89e89e93 0x150c5ad8a149ab3)))) (q (q (q (w 0xfc1378d6c9e97 0x1aec07c80fb0886 0x1f2c5bf815f06ae 0x1e1438687010dd6) (w 0xfe08f837d0f1e 0x9be4bc85431271 0x31aa6b6c9b50b0d 0x9cc1d54c6b849e)) (q (w 0xa427a6c36706d6 0x1c124ebc18513ae 0x13dc4d94f4f97f6 0x304a27bcb8d0b06) (w 0x13d627b84f309ea 0x2bc227bc48f12e9 0x1e450c49b3813a 0x1fda7a8c2af15e3))) (q (q (w 0x2b2e56587e70906 0x240a5aec12116b9 0x160c2c38543090a 0x3d5603e87a69ea7) (w 0x22ee19b88bb100d 0x3b527abc0850309 0x16cc75b4ed5801e 0x107c2d14eb78b6a)) (q (w 0x3c0a74f598c22 0x15145ae4f5b8022 0xabc03e8ac296bb 0x3a561c98e949ebb) (w 0x1f927afc1e30655 0x294a7b0c8db00fa 0x106455e4f638aea 0x1ff42a187ea9ecb))))) (q (q (q (q (w 0x190c22684b29ecf 0x14f40bb4f698812 0x20fc1c089749ed7 0x3dbe51289d09edb) (w 0x3b541b54f719c32 0x1c3469b4f73908e 0x13d609484f49eeb 0x20ba68dc4851a35)) (q (w 0xcba7bbc903024a 0xa241ab4f798666 0xa263a98743076e 0x3dee414867f1085) (w 0x3c327becaa10c69 0x3a8c5d74f7f83d2 0x1c004814e9f03 0xed44e88f6c829f))) (q (q (w 0x52c0a488749edb 0x1c00481569f07 0x3e1e1578a669f0b 0x3d7a06fc22701bd) (w 0x150c27a4f5f83ce 0x25ba27ac93912f2 0x1c1f84f8995ae 0x1bd637a81009f17)) (q (w 0x337e1aa8cdf051d 0x3e360db81bf0fb1 0x25a2492cef91249 0x17f44874ef98a86) (w 0x26040b84f8f921a 0x3e4670c897282e3 0x3c00580110f01 0x3e562b186cc9f27)))) (q (q (q (w 0x3c00580110ee1 0x3e6629f87609f2f 0x3e6e4b885431265 0x3e76095812d0dc1) (w 0x20b27cfc7671791 0x8fc5e34fa1833e 0x3e8e2a2882c978f 0x2f227d2c545166d)) (q (w 0x19023cec23f0f3a 0x15d436646418502 0x3ea61388ed49f4f 0xfa442e4fab845a) (w 0xe746504fad90a2 0x3ec604282909f5f 0x3e940cf8f750efd 0x1bac1ac4f75810a))) (q (q (w 0x28e651c852a9f67 0x3ed620c81211805 0x233c42f8a150fe9 0x2140cf8ede9f6f) (w 0x231448188551066 0xe741cc8ea09f73 0x15145188d369f77 0x24e433f88ae9463)) (q (w 0xe741cc8e7c915f 0x60c7d688529f7b 0x1e3c3c1870d0eca 0x3b0676088609f5b) (w 0x1cbc386828f0306 0x3f0618c865a9f7f 0x25e44218d351271 0x1f527e1c8d512de)))))) (q (q (q (q (q (w 0x25e44218865023e 0x34dc7dc4fc591aa 0x234411f896a9f8f 0x235c4f288669f93) (w 0x7e40fe82da9f97 0x2304042884a9f9b 0x2b3611f8acc9f9f 0x3f4648782b30fcd)) (q (w 0x2dfa518c4831461 0x1d143214fd3833e 0x3f1e7e3882a8e8b 0x19fc46a4fd59dbe) (w 0x8142e14fd79152 0x3a3446145c3805e 0x3f6621781f09d1b 0x2c027dbcfb71265))) (q (q (w 0xb4c70f4fdb8f92 0x3d2e0d48f4a9fbb 0x19a27efc2cf0789 0x193435c80c909b2) (w 0x1f2c0ae87cd186e 0x1c1437e8a3b1502 0xdf403c819b1a6e 0x6ac0d2880a89b3)) (q (w 0x19a60d58e228c9b 0x20444048f411001 0x3bec4034c37901a 0xb341688e7e9c47) (w 0x21ea73fc3c9078e 0x3bee008800f0016 0x3f8649c8b5d1085 0x75207fc0ff123d)))) (q (q (q (w 0x247e1e383c505aa 0x161a7cbc9571f2d 0x3f8e04284831f5a 0x3f9640685171225) (w 0x242a518c0851461 0x3fa64898fe78cf6 0x3fae489867d1201 0x3fb63f18f410fd5)) (q (w 0xa3c2e681db1b09 0x24d26c2c2b30c72 0x36127f7c8d11e82 0x24bc77d4d858cf6) (w 0x3fc628b88d49df7 0x375c7f28c371e82 0x3b3c28b8e7c986f 0x1fec28b87d69fe7))) (q (q (w 0x160c2c28fe5090a 0x3fde2e28cd09feb 0x23b6476868111cd 0x3fe6473867b11dd) (w 0x3fee48b867d1271 0x3adc7518ed51de5 0x1ffc0dd87d89ffb 0x145c4bc4f019e02)) (q (w 0x3d044dc4fff9046 0x212c7e78fc6a003 0x3fc67f888089f8f 0x612801c5511085) (w 0x150c72d500580f2 0xfa803c5870b06 0x3d04417891510e6 0x3ffa804c78f0e1a))))) (q (q (q (q (w 0x25e2805cff50a86 0x402c8035003a006 0x40362d08e92a017 0x7341e5500f8496) (w 0x24e2809c2d12023 0x120c4cc501593e2 0x15fc2c185851fca 0x6a60d48e7aa02f)) (q (w 0x6a43ed81a50fad 0x28ae1a28a2a8353 0x1fec4b98a7512dd 0x25cc2c4896e9cf7) (w 0x20c469a8920a033 0x19f44ee8a551ff6 0x1f43f549dd9f86 0xacc1474ffb9206))) (q (q (w 0x406e49a87eb1ff6 0x20fa80ec2df0f99 0x1aea80fc81d0362 0x389a810c9151f1e) (w 0x3ca811c1830ef2 0x5d60b7817509da 0x40962a18b5b1335 0x2b2a813c4f11309)) (q (w 0x211a814c2cd059e 0x2e243c6502b92ba 0x2fae0e68beaa05b 0x240a817c1cd1685) (w 0x35b2812c8c1204a 0x3a12818cd8d1596 0x3e6c49a8e858566 0x40ce35885431ece)))) (q (q (q (w 0x225265fc39f197d 0x3746648b610bda 0xcb4089800d1122 0x225617680271702) (w 0xb3413e8f9503a9 0x3eba7cac3c7078a 0x182c73a4faf83fa 0xe1c1254e758c46)) (q (w 0x40de0108b3aa06b 0x1ec41e38163123d 0xd9c76a83431d1e 0x1a8c7d78ea31dc6) (w 0x44a48fc38b1d6e 0xcb433082110996 0x1b32771c3451772 0xc3c0ea85631d7e))) (q (q (w 0xf1c1e28e0105a2 0xe6c4184ebf83ee 0x230c167803d078a 0x24a443b88f51236) (w 0xf6c21a503990f2 0xb3c1e286770f52 0x3aac26385b5108e 0x2ebc16f82e72072)) (q (w 0x40ee3538bb70b42 0x27e481ec4e70a05 0xc944c28eab098e 0x2edc2d0903b1b7a) (w 0x1e0c80b503b8d4e 0x3dc81fc181131a 0x14f40b1814d160e 0x410629d8533023a)))))))) (q (q (q (q (q (q (q (w 0x10bc0f9810f179d 0x29ac4238b432082 0xb9c1778985098e 0x409c81d86a7175e) (w 0x2c1a5e7c287034a 0x410619785070056 0x14cc08e853d207d 0x18bc66c503f8a76)) (q (w 0x2146cd5043850e 0x2f326cdc1850302 0x139c5d550459a2a 0x2f3c821504787ae) (w 0xa1c0d290272076 0x27e42758532979f 0x1a9c6de865d0bd6 0x412e2f58532a093))) (q (q (w 0xfb429085611a2a 0x141c2818b07029a 0x33648248325047a 0x18bc35384c714d6) (w 0x40ec2bf8cd9130a 0x411c4fc503b850e 0xf6c2758434a08f 0x40ec5e7504993f2)) (q (w 0x117a5e7d027034a 0xb7c24283530e7e 0x248477187e9047e 0x104c26388c31202) (w 0x5b46c685390a6e 0xdb41d48c5702c2 0x2edc1e583c50b42 0x7dc0fc86a705a6)))) (q (q (q (w 0x3f6481f473f868a 0x410407b810f020e 0xd14771c4c70d4e 0x1cfc4c290431fb3) (w 0x1cfe81381a5179e 0x1e424782b30f41 0x25ec2368532979f 0x131c3538d15140a)) (q (w 0x1a9c66c85a1179a 0x752236c995098e 0xea41e383c505a2 0x352281dc1f703f2) (w 0x11b44c25043951a 0x2f4c491446d8e7e 0x1e0c7138e191242 0x3d04382898d1502))) (q (q (w 0x230c48081290a86 0x3ee239fc9171252 0x1e3c3868fc71336 0xa0413e83c4a09b) (w 0x102a827c24d0bee 0x3b6444b8f970a86 0xcbc07b904f1df6 0xa1c5d7821503ce)) (q (w 0xf1413d8176a09f 0x9fc1e250518736 0x752829c2cd017e 0x2d0c829857320a2) (w 0x26a41ea83d9108e 0xac00e85050a42 0x3e140878e69065e 0x36ac2a18b6283ab))))) (q (q (q (q (w 0x405a829cefb112e 0x4144826caa3209a 0x38b407b857320a6 0x413c19784270826) (w 0x3cc0ea821503ce 0xa1c5d782e70cae 0x132436a86230afe 0xf0c0bc44278982)) (q (w 0x413e1cd8069050a 0x319a826c57f2099 0xf0c814816f023a 0x1a482782850a7a) (w 0x7a407b904d0736 0x3fba814c287165e 0x1c341478fed0566 0x3fa42c3878f0e5e))) (q (q (w 0x3ee2827cd8d1596 0x1c3451a8fd5194e 0x413480b878f0f06 0x1ba653c57f1546) (w 0x1414284904f039a 0x43c19882050056 0x178c1cd90291f0a 0x15fc6de8ed70bda)) (q (w 0x1be1a180f30c46 0x39f4814c67b129d 0x402c6eb5051908e 0x60c4c687830b0e) (w 0x4740e68d8d1596 0x2efa0bcc17702f2 0x9340bc857308a6 0x2efe1cd857f00d2)))) (q (q (q (w 0x1c414184330bed 0x14845f2427584ea 0x36345658fe90f06 0x15cc0e6901707aa) (w 0x9d40bc816f0a7a 0x41441cd8bbf02ae 0x329c0378657064a 0x1304213834301e6)) (q (w 0x188c2bf84b90992 0x11b4813873f0daa 0x10fc6eb406f834a 0x40c40abcff11ffe) (w 0x2d0c82681cd1596 0x4104173884701ee 0x3fa20b7c287175e 0x5e66c68acb14fe))) (q (q (w 0x1c347e390091f71 0x329c80b83cf0f1e 0xb3405f806d1546 0xf6c25881790162) (w 0xfb400f85090a42 0x2c14283850307c6 0x19747508325160e 0x5bc1a190470cb2)) (q (w 0x15fc311806f14d6 0x694813846d0e7e 0x1064829406f8daa 0x5be77d8ed91da2) (w 0x235c4158c751189 0x5e67ea8ee50e0a 0x240c13ac41316c5 0x1dc0428fcf00ba)))))) (q (q (q (q (q (w 0x9cc551815102f2 0xf141b6839b04fe 0xcbc07b816f059e 0x3cc0ea821503ce) (w 0xa1c5d782df05ce 0x130426484b90afe 0x396c7a987ea82f3 0x26343c18587200e)) (q (w 0x10c46b8811d0306 0xb41ea864703ce 0xe427c85211352 0x3d4a01cc57f0a12) (w 0x402c7b3893b1bae 0x15cc0bb44279fea 0xfc403483d50867 0x1c41424a7f83ce))) (q (q (w 0xfb412f83e10c32 0x60c08e8a7f000e 0x1414213878f0e1a 0x7346c680ad0072) (w 0x15fc143839b0792 0x3f0a01cc2cf03fe 0x263451d8783172e 0x1c62bf8aa30e0a)) (q (w 0x3f1c7dc81291719 0x15fc5518071186e 0x145c5c6425f834a 0x36ac73e85430252) (w 0x29fe0d28efb112e 0x13725cbcfcb1275 0xe226ec39b0786 0xc9482880f31bb2)))) (q (q (q (w 0x5e46de83430646 0x130412f862f0b42 0x1bc36a84b90992 0x11b40d290270e7e) (w 0x211c76b4039850e 0x34545d541798686 0xe42d08bcd07ae 0x409c236873f00de)) (q (w 0x26d42134039834a 0x3f94812406f9b1a 0x361480c49b5922a 0x40cc15983cd008e) (w 0x3fbc7f6846108be 0x2a8461b8183172e 0x3ec397870d0eca 0x1e3c3c1878901f2))) (q (q (w 0x2b2c213806f1fd2 0xf12023c1a51b1a 0xf3636982cf0c82 0x2140c28beb00e1) (w 0x1bc4da816f059a 0x3dc820416f834a 0x2ebc173865502de 0x409c236873f050e)) (q (w 0x190601c86a5034a 0x2a741e481cd008d 0x3cc290839b09ba 0x12e4260825f14fe) (w 0x245778f85162a 0xa1c18e8331165e 0x694813873f0afe 0xd0c0b780f70da6))))) (q (q (q (q (w 0x11b401c86a50c82 0x3ee41e7900889bb 0x2a8c12f89b59f8e 0xa043c781770e1a) (w 0x2a5c2c380b10506 0x1f1c16784790966 0x405a12fc1a50afe 0x2a8c6538071136a)) (q (w 0x2c416680c3039a 0x211c12f80470962 0xf7c1ed84e909ca 0xfb42848f850a42) (w 0x140c5838b05003e 0x3dc26e86550a0e 0x1a94320834302de 0x15fc18e80390da6))) (q (q (w 0x694813846d0e7e 0x40ec809806e803f 0xb44808903a8073 0x15fc07b8038808f) (w 0x112476d4039868a 0x3f42058cbb70862 0x104c0588acb08be 0xa3c148823700ba)) (q (w 0x1e3c3c1872f0eca 0x5846c680ad084e 0xf2c1e2804702d6 0x21a42bf82872076) (w 0x81411382110442 0xe4196832f05de 0x19548204039868a 0x11c03780f7065a)))) (q (q (q (w 0x1cfc00f83450072 0x11b481381a50afe 0x144428a876c803f 0x2f1c293858301a6) (w 0x10ec51d8a810f06 0x2d8c21f8705131a 0x4a42a181a51336 0x288c6a187e88073)) (q (w 0x20c43a18923205e 0x211c01e8bc72072 0x3dc19682df05ce 0x230c4ca89210072) (w 0x21dc47a891b123a 0x19240d289171252 0x3d9c81984f6807b 0x1fd2037c5870b06))) (q (q (w 0x1e43f587e3178e 0x1c3437581850163 0x1fea061c06f0f1e 0x145c4cc896f179e) (w 0x15fc0618ff11ffe 0x169401c40c3834a 0x3b4444b8dab02df 0x375212fc8471df6)) (q (w 0x3f82141cff11fa6 0x60454c82830cf6 0x97c817828380e2 0xb7c17380c30877) (w 0x6941438ce1175e 0x26542368649204e 0x10fc6d544b3803e 0x1fac13a87e289bb))))))) (q (q (q (q (q (q (w 0x61403b807908ee 0x6942bf8aa300e2 0x9d61438bae80e3 0x30c66585d50799) (w 0x9d416f82e704be 0x409c25989950c92 0x97e07b846d003e 0x97c13a82e70875)) (q (w 0x7c32481a5132a 0x97e07b902708da 0x161c2bc89b71311 0x26646a187fa84eb) (w 0x15fc7ff85171bae 0x356c07981d48877 0xbbc173832f042a 0xa1c01e825f065a))) (q (q (w 0x7c23690270afe 0x230c01c8920807b 0x75648b89291236 0x130453f81ff15b1) (w 0x139c5e5425f8972 0x297c12f865f0a02 0x137477d44b38afe 0x55c5bc44dd912e)) (q (w 0xb3c54b8d71023a 0x11ac23284dd03e6 0x27e41ed8b6b08f2 0x12cc27f865f0b6a) (w 0x69466585d501da 0x41c08780f70686 0x26542d08dbd0da6 0x11142194157864a)))) (q (q (q (w 0x11342b944339c5a 0x11dc02881770967 0xe6c0f980690866 0x11e425b84dd01e6) (w 0x15fc1438a5f00e2 0x1c66de86d3034a 0x3b446d587490071 0x10ce00788971df6)) (q (w 0x5da141c1a50505 0x7cc5c4839b00d2 0x13bc27584b70866 0x13fc32f85b513f2) (w 0x3dc0ea857f00e2 0x1a66de86d30c92 0x10ca038c1cd1a5d 0x3bec7688dab02de))) (q (q (w 0xa0c0348071112e 0x43c08385a102ae 0xa1c07b832503aa 0xd0c2368649204e) (w 0x1a600f8995007a 0x1fa401f80711061 0x11742a18f4b0b06 0x21dc47a88c310f2)) (q (w 0x6942bf89171252 0xfbc12f8b86807f 0x18941988b2f164a 0x1bac058818282af) (w 0x35c43c7811d0e1a 0x11ac2328a970b0e 0x211c5b582cf08f2 0x21a429083df07b6))))) (q (q (q (q (w 0x141c2818b250a12 0x55c16f82ef0caa 0x33846658dd901da 0x6942bf82870c4a) (w 0xfc034801f132a 0x409c236803d0686 0x1b4c4d48b868163 0x1c7c1f78d5b15de)) (q (w 0x1faa076c331165e 0x4a414689350566 0x1cbc375835902fa 0x5be21d806e82af) (w 0x55e4ec823f02ad 0x5bc3c7870d1f6e 0x15fc07682df0186 0xa1c00f846d034a))) (q (q (w 0x391c29040c38b42 0x356c0488aef0da6 0xcc4597871f000e 0x2b7441d40ed8b42) (w 0x23344b489611532 0x1bac7e1867b12c6 0x1c455185830f1e 0x142429083df108e)) (q (w 0x1b5466386550a06 0x29aa0bec9950afe 0x97e4238a7f0972 0xdc5b8840d0a09) (w 0x125468b85048507 0x10ce36984690936 0xa0c0458065017d 0x1034290406590d2)))) (q (q (q (w 0x356c04885051562 0xb34219806507de 0x5f4369825f03fe 0x30c07682ef0646) (w 0x1a401f80b10b42 0x6942bf8287132a 0xd0c00f846d204e 0xe443d403d807a)) (q (w 0x1d243c8886d1482 0x1f8c21f87fc807f 0x1c340c280790fd6 0x140428485870f1e) (w 0x18943e2847908ca 0x297c2848bde80d3 0x150c46240b18a02 0x3b67cd84a711ae))) (q (q (w 0x3b42c186bb1ffd 0x2c423586430bf6 0x263451d87cb0f06 0x17403b81850e0a) (w 0x2ee416f865500d2 0xdb40b58161044e 0x332c1e583c5089e 0x7ec169862519c2)) (q (w 0x15fc1a280472076 0xa1c0fb899504b2 0x1fac09487e280d3 0x2c60c2818100f2) (w 0x1a40b7878f0e1a 0x7540878107007e 0x192481381a501ee 0x11c00f899508da)))))) (q (q (q (q (q (w 0xfe2bf803d068a 0x230c3f4845d1e95 0x1a62bf89171252 0x1a40618625089d) (w 0xfc19782270442 0x409c2bf8995008e 0xd140fb801f08da 0x7e474b401f807a)) (q (w 0xfe1a18ed6807b 0x1e3c59f870d185d 0xe24551901703c6 0x22547ec83c5020e) (w 0x15fc4ca8ca51d3e 0x3dc0138c77176e 0x1aa481a803f065a 0x4034196404785da))) (q (q (w 0x3a5a034c2ed0d52 0x1aa402380c39d1e 0x43c0f4404785da 0x11c00f40ed820e) (w 0x2d6a00fc1a5050e 0x19ec4b240478a7a 0x3f144b7416b8cf2 0x262433d87fa82df)) (q (w 0x26343c1858704ea 0x7560428a7c82fb 0x97e46b823f12e1 0x150c8018e131271) (w 0x259a1c4c9790a7a 0x11960b589770d02 0x1192234c23f1f61 0x120c6b6401f803e)))) (q (q (q (w 0x11ae4918901010a 0x3772236c2e51d1d 0x1b3224ac783090a 0x21430b8185008e) (w 0x11e7de89131cfa 0x211a25bc39d1fbd 0xa1c5d784b72052 0x185c39a8b8c89bb)) (q (w 0x24c40078129073a 0x16d433d88cd0eba 0x198432d8d4f0972 0x43c26e8107064a) (w 0x3cf407b8047130a 0x1a743ee86251bf6 0x191c4ff8c3a808f 0x3764167c617059e))) (q (q (w 0x3ef44ae89271cfa 0x211c0058b2e89bb 0x13bc1ce82ce89df 0x37646fd8f3d0d3a) (w 0xe7c2ba42cf8fba 0x16cc5298eab0d92 0x314c16785b507ba 0x15fc1438047130a)) (q (w 0x11e3ee8dfb0d3a 0x3e24421811f06ad 0x8fc79444f791aa 0x23344b0890b1532) (w 0x1c1451d84f70cf6 0x169614380f71b36 0x244c320c0851599 0x242a38fc8d512de))))) (q (q (q (q (w 0x19ec46689610c82 0x81419682df0e3e 0x131c8204641865e 0xe7c2d286408e3f) (w 0xd1416983c506da 0x1f743128c8d008e 0x58c296814e808f 0x30a430b8c070b4b)) (q (w 0x224402b81e504b6 0xe2c5b08ef306ce 0x1a746fd804705da 0x11e64682870fba) (w 0x1cfe007800b1d49 0x69400f804708c9 0x247c1a28fdc808f 0x47c07b8f0e8e93))) (q (q (w 0xdb41cf8dd50c82 0x12dc73e82d3078a 0x32341438f891fe2 0x3f940428dfb1e7a) (w 0x375a25bc7dd0c4a 0x198429e85bf1e66 0xc9436689d71a9e 0x39f426e861701ee)) (q (w 0x21425b83451f7a 0x37ec4c98fe51e7a 0x11743ee869d0c4a 0xa1c7c4896f0afe) (w 0x2df225bc465191a 0x375c25c81830832 0x353c3308085023a 0xbb46fd8fe506ce)))) (q (q (q (w 0xe2c3a48cdd19c2 0x32344b784b70d46 0xa1c023851708ba 0x7c81381a50afe) (w 0x14dc02c8d48808f 0x2d7441744b7a07e 0x13764e984831206 0x2147e781291205)) (q (w 0x369a30bc1850302 0x2eba320c39f073a 0x3dc77184c7096e 0x1a7408787dd0c5e) (w 0x161c29e84dd096f 0x366c4c687830b06 0xa1c2359031197e 0xe747ca44dd81ee))) (q (q (w 0x3afc3d490428e93 0x3aac5358749108e 0x265434e84c71a9e 0x21de0be80b08f8f) (w 0x225641d8b5d1261 0x32fc47acfe10cf6 0x261408787c710ee 0x13744ca85a11e7a)) (q (w 0x40fa26ec0f70afe 0x17ae2638d4f0bd6 0x178e7dd85e30d99 0xf8430886410d99) (w 0x2a2427d84ff0822 0x11e452985e30cc2 0x160c2c3802f0a7a 0x263437c87830236)))))))))) (q (q (q (q (q (w 0x11ac2f586170e0e 0x6942bf82870c5e 0xbe2e980f70d3a 0x39f408dc67b0eb9) (w 0x1c447a446b801e 0x43c6a7887708d6 0x196c44885b5130a 0xbc4ca85a10cc2)) (q (w 0xccc1a18345064a 0x69414380f709ba 0x1f7434e8047204e 0xe7c746402f803e) (w 0x8842c383c51f5a 0x240443c80850906 0x15fc3a4871f1246 0xcb4173832f0d3a))) (q (q (w 0x245c0948fe288d7 0x137649188c31202 0x40aa2e9c39d1955 0x17ae19684ef2052) (w 0x25cc49c8a311085 0x2e3449a46419226 0x3f9a38fcd9d13a6 0x3d0449847498906)) (q (w 0x19ec38688cd1216 0x1c7c3a485870f1e 0x8841e2839f0c82 0x12e418785d30bd6) (w 0x18bc23584dd2082 0x11c81381a5050e 0xcbc00f87dd0d3a 0x11ae017832d05ce)))) (q (q (q (w 0x13762818c590a0d 0x16844c284c718a6 0x1c7e21b8b1a8bd7 0x350429089a907aa) (w 0x11c23a4c00707de 0x19c02783e107d6 0x10ce219808b017e 0xf2c2198ee70789)) (q (w 0x8540fd82250442 0x2614629874910d2 0x11ac4ca85a10bd6 0xa1c196832f05de) (w 0xbc00f87dd0afe 0x5342ad8c86844b 0x141c11e84ef0802 0x131c5358b070a06))) (q (q (w 0x1c47d3446b8d3a 0xf64277839d0c26 0x413c6a0852107aa 0x2cbc10280070056) (w 0x11ac34e857f0662 0x21e614387dd0c5e 0x21e4828830f0ba5 0xd0c017869d0982)) (q (w 0x1f74143862f068a 0x11c1128f39003e 0x311a43cc1a5204e 0x141c27784010c26) (w 0x3ce443c8a6b0a06 0x409c2bf82870c5e 0x7c34e87dd008e 0x8941a28343005e))))) (q (q (q (q (w 0xcc43a48b2e90f3 0x23d633d88cc9187 0x160c7db81570f1d 0x1c429e817d10ee) (w 0x6941cf8e010d96 0x211c1ee8f6282af 0xc3c0ab878b073a 0x137426388c305be)) (q (w 0x26542d0898518a6 0x8941a1834510f2 0x11c2bf8287005e 0xf12017c01f0d3a) (w 0x11841cf85b9184a 0x12dc55087690c82 0x102c0c2853d0e12 0x259c7f280850906))) (q (q (w 0x15fc143899908ba 0x184c39a415781ee 0x3f947de8e7d0816 0x55c1a183451332) (w 0x1f742bf82870c5e 0xf120abc0f70d3a 0xdb41958baf0442 0x28ec5e3835705be)) (q (w 0x375c094899b0e0a 0x3e244b7810f0f8e 0x15fc143845d1fe2 0x26542d08f3d01ee) (w 0x150438d8746844b 0x3c5429382fb0706 0x28ec5408bc706ae 0x12e4094899b0e0a)))) (q (q (q (w 0x353c33082611bae 0x256c7c4896f1cfa 0xc9422e8ff111fe 0x168479e8225068a) (w 0xa1c07b8157132a 0x1a7435883ad0afe 0xf8c5438c3682af 0x21424184c7044b)) (q (w 0x11747f290410a0a 0xe0e284857f1332 0x141404284830449 0x266422e8fe508d6) (w 0x18bc1c18343068a 0x14243ee857f050e 0x285421987fa844b 0x1e3410a86e90442))) (q (q (w 0xfac1f7874313fa 0x375c2828c53178e 0x3fc44b782df05de 0xcb419785eb08ba) (w 0x1f742bf828712ba 0x8944ca85a10a12 0xf841878dda8707 0x314c1f584c71186)) (q (w 0x3ef473e85050a06 0xe0c1a2845d12ba 0x8944ca85a11e7a 0x144428a851702ae) (w 0xa1c34e802f0a12 0x11c00f81a50afe 0x2f88ca 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,14794586003383372562438),(5,1026919682631073927),(7,1026919682631073931),(8,1026919682631073939),(9,657604719695413264),(13,62871522110316105037914252),(15,623980117222848017455126929433),(19,1094477526137757831),(23,477901076966988819415974535193),(24,3122293541407430269144091266337316039026720785),(25,7121280982050149761170),(26,954875282531164297),(28,1393951761447932819056810514858050677622644758),(30,9298285046662824345769),(31,623997346629544489140610285740),(32,20771479611373918284407259527203119136),(35,596745436358569651407346196505),(50,2397613258168847298367318510239881030127460486),(52,9298253516514476351638),(55,58491143576038367689573320933884944416),(56,106114483200145),(57,544755278406032920444406988938),(86,927837191354318991),(87,1094498968963571893),(88,708167595791243854139286085654),(97,5111786263590741124084920021827758),(104,52174511276858908223245567086349860904),(106,1139548710609158337),(107,66498742218955219549765772),(108,544757697290793403921059717260),(111,73148609107194111763841193),(115,1089987120784113843),(118,1022435325195247754),(127,963826397430882327),(138,117659959222411),(141,80273610948729),(145,703177750965524787600633831443),(156,1094495670428213395),(166,837756402579759239),(167,981871590655615111),(168,981886983952629915),(169,4847971317141697102244052499382289),(181,1982585),(183,777502515631768517173306130479),(184,564566249851307184059699069068),(185,19647110815760756311769105),(186,56826155070416369027793036),(188,5111786263590519763154935995531432),(190,10589512041391199027232),(212,86871083065377),(234,279803768576604378913216659487),(240,194621209362531),(241,91819019944070),(242,94018043199622),(243,98416089710726),(244,124804368777350),(245,1271288134118283426971757827006145081196797986),(246,11419319741546961422224856298497859665496098856992),(247,14905419600110310195234),(248,92918531571846),(249,95117554827398),(250,99515601338502),(257,15637995687),(260,91282533276818569756532750),(261,225322920576877649162462814225),(262,10847144912192706764806),(266,95668787273862),(281,8597119583838905966732),(286,75566829870475272254603414),(288,2150183021712667094620374800023562),(289,10994736881380184383498),(292,8965986917367544127627),(293,8966176069101918019757),(296,1062978718233223343),(299,837765199746654346),(300,1053944579064430763),(301,1053937981860438154),(302,1053944578930204810),(303,9298212957725321977899),(311,1135026960918650973),(314,106394327211814426520059921),(321,7932933209995214921862),(324,1059696320886729280101571313679),(342,13577348635934796931113),(359,42041764588987667476736490867946487958),(364,8855301948225745174700),(368,38884340952089902338810253204984905775),(369,11289920813158069854226),(377,837769598330101906),(378,264948488215770193770485899281),(386,517249969341432039186687935647780430217282),(388,128150416794022560659816468),(390,103916131229862),(391,134704335896755),(410,927784408554348599),(411,4362543159),(416,36269877760486248263516184),(419,12886417590),(421,11806208971939372072977),(430,132507124932784),(447,114859759342597481028821024),(452,76171551066180829326352477),(466,1135012671898730652),(467,8781582528124206555281),(477,309519165923762277076787503121),(478,1094502817254269129),(486,9261351020068693541037),(488,16040878255),(489,14499591248083033849922),(500,12322888959833724805134),(505,4827792907501836426683470109032582),(509,8965946382771740328104),(510,1085492868750647441),(515,1094495120404390089),(516,1085498367919333552),(519,7708187196958688130282974519984208),(525,411078048925814595148352666896638757109794),(529,1058469622188753101),(531,106394770266998495117058080),(538,75566497793053148128592076),(541,7140032174808780426753548086411289),(543,309514329630138465305336471574),(551,76171219038350535755694252),(558,15034138713),(562,242),(564,91277847339953085844078623),(566,75566497671438364191400110),(586,13023838208638473871374),(587,1026944424327389391),(593,1085492869623087313),(595,11585037196439035723823),(601,9298167940976811344081),(605,936862533691859083),(606,12470512451469814947858),(609,8412683687543608770707),(620,170161123746613011926532778396934891323409),(622,1008924528259776662),(625,1103500670391722134),(631,68915524037108442636550294),(634,623987670684656130526042914847),(635,777497073694638775968446513183),(645,8302021236950171861131),(647,1049457474863251662),(663,98967590600806),(666,1139516820946280621),(678,1288112508703596570),(681,1026944424931451080),(682,1071953480082833547),(685,1139536064883155144),(688,1026942225773822109),(699,1135030266232520860),(700,12987016787981636993041),(708,2535581007247682056356713288040480),(719,8818327372738400362545),(720,1917155),(721,1071986469458493610),(722,8154411228622287495303),(737,6789194545575311499273),(743,2434149150677748454006948261855266),(745,9335178535360066494637),(746,15638003880),(748,7708172341677700124820318760296474),(749,13356005721448725102666),(750,13355929156955920621615),(753,626473226560730471377309016232),(760,623997346519066714172260974762),(764,9224444022773874532522),(768,4237577169922119083631047376055497164277121058),(770,13429734148749316948012),(771,2515288693821595256373964144181282),(772,2515296122368525333366585419956258),(779,5801308950768048777592174132060182),(782,1080994218401956012),(783,1135037413930541228),(784,8412584591307564245094),(800,4868318108998964962336880957063199),(806,105559626096671),(820,86867928686625),(821,13724936101522781667380),(824,8966135550450710519986),(825,76473782552663014889709748),(826,134706416484532),(827,138554908508340),(833,10551803352778528759833),(843,7969961801734012715143),(844,1020099166546597742856454406176),(862,75869135098843875815719068),(863,869298093987979409),(864,1139516820946329760),(875,14351864145614343323654),(876,8781614063219014484102),(877,14499438098204019736582),(878,14647012050793696149510),(879,14315123789751604543522),(880,14942159955973048975366),(881,15089733908562725388294),(882,15089887040847405711394),(883,3023169),(884,3514655),(885,3547451),(886,37782916774058281973399612),(888,3481873),(889,14499591230488700059682),(890,118477903405421912725274630),(892,3449113),(893,3547417),(894,3416349),(895,3514653),(896,3547421),(897,3023135),(901,932325396946477102),(902,3547423),(903,972895730502123655),(904,14794739135668052885538),(905,3187043),(906,1094495670428459155),(907,3186987),(908,788217906391629963),(911,579421832517504857890245132423),(912,3350823),(913,3285357),(915,1445681871819456550),(917,3481903),(918,138554908549305),(919,3547439),(920,282280554095039643588122443794),(923,8855301942176215605295),(924,282276323961615250046836957202),(925,932333094467485835),(926,3383611),(927,1026919682631073959),(930,1032514839326225955247297888316),(932,579423646275205194505948291207),(938,3547457),(939,14942313105852063088706),(940,282280555275770889639756472338),(941,711649014735487006),(942,80273610948710),(943,24181431311148993462222862),(944,15052993570294320398402),(945,1013416029702013078),(946,3383631),(947,2842959),(948,3481935),(949,720663361889624199),(950,282280555275775397087943393298),(952,1080944184179867760),(955,2842945),(956,2842911),(958,3514715),(960,702641815480746012),(965,626473226745148367570164220060),(966,80273610948728),(968,1053922586415644778),(971,869295895300268189),(972,3383659),(973,32644945066125572801159182),(974,264948790484262715057731133471),(976,309519165923712734181814820878),(977,16443400371),(978,10552217703737335218207),(979,264946674421302474197661204494),(980,16443482301),(982,37783101309053563100954672),(984,1139543212648267957),(985,1058466873409683663),(989,297140974714950986839901093940),(990,309517654212968340240143417392),(991,557139818393957665187208216715),(992,3449209),(993,3579064710499651502097),(994,623994626362167586713771794632),(997,3416445),(998,11585118278274758623261),(1002,94905289007684416478355482),(1006,16980533486),(1007,864786795631353905),(1020,11806425149670160719904),(1026,80273610948632),(1039,16241336344),(1043,824256598411174023),(1056,1008859097451470879),(1059,1026919683100868776),(1060,12215107614),(1073,1008911876089978911),(1076,824241204979908742),(1077,819735405792378934),(1078,837749804301860922),(1080,864771402066083904),(1082,927821796849270862),(1085,981864992377716826),(1087,554655474912231328254576558126),(1088,11806208973589243494429),(1089,7822338331537795268742),(1091,8892402621749313249456),(1093,1053937981860438171),(1095,6826119563872555942022),(1096,116010759078035),(1098,539789008998963458975094530070),(1099,1135006073687965820),(1100,101716503879814),(1101,1139544861244612796),(1102,1085473625686253728),(1103,109412398870107956040917039),(1105,1080959577744744497),(1107,9298028305192797995054),(1109,12886392896),(1111,14631223386),(1114,182),(1117,12214345785),(1121,38884462676266851970193239864623087766),(1129,86868264230945),(1142,16241918016),(1146,12483239994),(1160,37783211917454912755327005),(1164,869295345208991904),(1170,1982678),(1179,9224471048768611377335),(1183,1008905284121591904),(1187,1076485117055426698),(1196,12886417581),(1206,27808651491857247890653210),(1213,1094495120471548102),(1214,12322934001327489499206),(1215,100954161383896490955063366),(1216,125359158403281),(1217,1071970524325290126),(1218,214),(1219,118761685925959),(1220,1080943082252017745),(1221,1589797059895312398),(1222,3383583),(1223,2629919),(1224,123152886472800),(1225,15033221209),(1226,16309379279),(1227,1292568831210160160),(1228,131956428636249),(1229,10551947470165694996502),(1230,708167595791306944670606041110),(1231,991256),(1232,1835104),(1233,6420237140058287759494),(1234,8781708638811390615694),(1235,1292568830941724704),(1236,123159866671313),(1237,3383599),(1238,16107118704),(1239,1966192),(1240,12986944725439260139551),(1241,932341341543014539),(1244,1294366),(1245,8965959893570152480902),(1246,15033376864),(1247,869295345141883040),(1248,109411771653769707727052827),(1249,100615380738099),(1250,128655075254378),(1251,75566276454642258394980506),(1252,71939498959767378251604110),(1253,15704465514),(1254,13825917006),(1255,1026937277300465809),(1256,11806425149669892284448),(1257,8855419025868775497821),(1258,7084373982004269875350),(1259,14206428078128464511811598),(1260,1523770),(1261,94907466065759236446699543),(1262,777502515631912663149721124911),(1263,864744459064320017),(1264,12885893184),(1265,1753209),(1266,10551947470165694996494),(1267,86441775180659589822799886),(1268,11142315338119512449038),(1269,1008911880251637793),(1270,1094477525801844870),(1271,1013406134097330321),(1272,14630723674),(1273,968374535870169230),(1274,76473450493250892904112328),(1275,11806479192865622130736),(1276,138554908508345),(1277,14020088512500382261301),(1278,13423141001),(1279,118211527385238),(1280,8892357580805304279174),(1281,1364608281359892494),(1282,1126033512673812693),(1283,76473376688251951876759690),(1284,1445688469694529562),(1285,309514328670813196232205615135),(1286,1013416029701980302),(1287,8154325639884241059904),(1288,1139543212648366288),(1289,1445681871819423758),(1290,86441553675605619815735313),(1291,14508844000472858901004302),(1292,19647258394216945615552526),(1293,1860004240370614286),(1294,3121505),(1295,824246153117778006),(1296,76168193357941247314985006),(1297,3514721),(1298,2892097),(1299,309514329630138468605683433504),(1300,29319845686888028321480733),(1301,1085473625350676640),(1302,1085491219751575712),(1303,24181431293134594952708110),(1305,3121473),(1306,3383643),(1307,2892123),(1308,1418683915904303130),(1309,3416379),(1310,2580767),(1311,3121499),(1312,1134987379708313724),(1313,1008886590141939808),(1314,2028448957264014187371642338213922),(1315,9335079445721628926112),(1316,1139536065151606984),(1317,1139531116141191322),(1318,29319845722916825407553568),(1319,9335178527110843547804),(1320,1414228693312036890),(1321,139105000005852),(1322,16913186940),(1323,1139516820342284448),(1324,9335079442422691348680),(1325,1139543209829310624),(1326,14315123807345938333762),(1328,10603913246),(1329,1126033512875180210),(1330,9224214307851964899467),(1331,264946673646399610962649014289),(1332,7084265876919165763648),(1333,137455262802130),(1334,788217356300238987),(1335,932341340804694166),(1336,15033876576),(1337,1085473625686343855),(1338,2535581007247682056356711945732113),(1339,16980492507),(1340,19647258394225192422604814),(1341,986406526632845459),(1344,3416411),(1345,7895918079570966880271),(1346,24181431311140196295327758),(1348,1126033512673747122),(1349,1876182),(1350,9224362949183415115915),(1351,1134992872366907451),(1352,837755299443515453),(1353,19647110820264355939139598),(1354,972895731307430035),(1355,8892402629996992397480),(1356,837756402579324955),(1357,9224241334399477915818),(1359,594283158208368342341235376270),(1360,3481969),(1361,1135030266030686301),(1362,9224444022772263788717),(1363,1135039063399211180),(1364,589330188904001239532652576906),(1365,623994626362167563072124059817),(1366,75566497788544600430035082),(1367,7084382987553988771984),(1369,37783211921949166198521888),(1370,9298010295746184970396),(1371,623994626362181100809041051816),(1372,1126002723596443802),(1373,19647258443769736931311642),(1374,23879015370781403396653070),(1375,15772278971),(1376,63144820767615710193695396619493015584),(1377,19647258394225192691040270),(1378,1711502556964683836),(1379,1418669620776534048),(1380,1053944579265749130),(1381,1080977169931051089),(1382,32340979549720044529565710),(1383,1418669620776599584),(1384,623980117333645621125616820380),(1385,5111763965556690314089785361506460),(1386,76171218835662161023672476),(1387,837765196256469035),(1388,1085492868750647503),(1389,8043483046404751335483),(1390,309519165923766777377276010522),(1391,932333094467453063),(1392,1139543212648317098),(1393,1008906378532102201),(1394,134706416525492),(1395,8264789916147932979215),(1396,8264852992934283698191),(1397,788217906391629969),(1398,3481963),(1399,118761685573767),(1400,160950340765492773027376709649),(1401,109411771653779054783848495),(1402,3416427),(1403,72846045714492564115300508),(1404,1085473625686335657),(1405,1085491220020134095),(1406,65591900464948588764602508),(1407,1080943079768596527),(1408,14020088508102268911676),(1409,68917073721256414755258518),(1410,968389382431228047),(1411,968389382431228038),(1412,1013428127551529110),(1413,68917073721254765286482070),(1414,1094495120404332698),(1415,13577366650333239574576),(1416,8412728729038447386839),(1417,7084252354570109820987),(1418,118211594215559),(1419,8412710711340798935190),(1420,936862535503962271),(1422,8892402629996992659656),(1423,1103507267595632840),(1424,1026944424662982860),(1425,7084401006900703273116),(1426,968389382498336903),(1427,100615380688935),(1428,122408351372412926619615298),(1429,8412728725738905714838),(1430,1026942225236975816),(1431,824256600021844102),(1432,6752292045284460093574),(1433,106115020226720),(1434,8855306449626147848336),(1435,104576031414278396255133725),(1436,720663361889640587),(1437,1094477526070509718),(1438,123709555318944),(1439,8966176068551893532811),(1440,1094477526070542490),(1441,106115221528736),(1442,123709823721632),(1443,9335137998015148269772),(1444,1013397337668722827),(1445,9039899997201130422428),(1446,9224471048769685119159),(1447,1094495120471548054),(1448,104577987070891935062900751),(1449,1094498968963555482),(1450,8855450584058294812829),(1451,118211594494102),(1452,8781519470030828453931),(1455,11806461196059701379097),(1456,1094498968359362743),(1457,27808651491856696322809878),(1458,1292566082363932698),(1459,15975443353523779272733),(1460,71939720325196013834436806),(1462,9224358428539813773471),(1463,9224218816399797379229),(1465,623994626362167588914137374928),(1466,32342381650910976496230442),(1467,1126034609567867050),(1468,29319698112917294823981078),(1469,29319698112917294823981070),(1470,1292583126337929242),(1471,10551803340134145040406),(1472,16309403835),(1473,702640708921843736),(1474,5132053817914142915542930924675276),(1476,1071971074416271499),(1477,1562802403186245664),(1478,29319845736440270149648410),(1479,13577312604388663763017),(1480,986376289995956366),(1481,29319698112943136233275424),(1482,1425454),(1484,747805852612901954708832616486),(1485,6752310067379282534534),(1486,16309403883),(1487,932332544376094859),(1488,123315045737123898500644930),(1489,1585381974309830688),(1490,1020134531095282268665092472864),(1491,118761685926023),(1492,4612172457219889520669),(1493,972895731106562248),(1494,9298262511618834710702),(1495,828762948696916136),(1496,1562802403186180128),(1497,240188176272891670370858786847),(1498,130307229155533),(1499,16779190507),(1500,869295345343209638),(1501,37783212016548400826384464),(1502,73450582312183786861117594),(1504,12765561280203929632787),(1505,1855536378965262368),(1506,16779141327),(1507,94904624852840169098043423),(1508,12765561280205473407007),(1509,8265109735504090824902),(1510,9298285046662287753426),(1512,1013428677173059743),(1513,16309428459),(1514,619042261631404263712740778194),(1515,8892393622247982104776),(1516,8302003224201265791176),(1517,619041959436878880848242917580),(1518,123709354016928),(1520,87971601760395),(1521,10551893412126692425745),(1523,24181431293125797785845777),(1524,1022417731398590602),(1526,119861331779735),(1527,1126033504149856307),(1528,123708816728209),(1529,1053937981860438159),(1530,1441249191900184608),(1531,2312442300053332916468614301057042),(1532,29319808829428677921341469),(1533,8458383848191200402402953375744026),(1534,1126034063569346611),(1535,1950076232918024206),(1536,981886983818403975),(1537,34155069322960886986653713),(1538,1094475876803010707),(1539,1139540462862344379),(1540,828762948696940713),(1541,106114684551229),(1542,106113609998385),(1543,1932094823784398874),(1544,309519165923766794971811274812),(1545,27808651527870649867649046),(1546,940907276419107786865001332785),(1547,60147454136610015368790030),(1548,1292568831210225696),(1549,19647258430245742634549270),(1550,8781442908838840983698),(1551,5132068672590077647826769537515724),(1552,720663361621205127),(1553,86441110953739604382162961),(1555,72542670448848202592682128),(1557,111225787599529900205940815),(1558,12802603387139589029917),(1560,118761685434451),(1561,86441553765684209432911889),(1562,34155991687204313848217632),(1564,594269556353898501132059508880),(1566,118211594018951),(1567,75566645439072129009819853),(1568,1932097572630626384),(1569,1139536064882999453),(1570,15034163405),(1572,1126033512672960563),(1573,104580053358429769665429575),(1574,1558361475721682970),(1575,1085473625686147217),(1576,1085498367919333575),(1577,1139544311555875029),(1578,1139544311555596466),(1579,1085473625417687185),(1581,5071204107479863054537018412777619),(1582,37783211944482009621430304),(1583,37783396411922745173442592),(1584,626473226376046830916977508490),(1585,138554908508349),(1586,9335137998014275797193),(1587,29319845686869884500394006),(1588,139104530342095),(1589,9224218816400803995787),(1590,828762947488833683),(1591,8892357587952868188320),(1592,1085495067505197165),(1593,15973834971),(1595,1094477526137757862),(1596,2434178864865468816020628893401122),(1597,1589839395187032124),(1598,37782916796570231252451357),(1599,73146875099734884410867855),(1600,11806479192865622130720),(1601,11806479192865622065184),(1602,9335110953324888121517),(1604,15973834939),(1605,309514329630174497402702397472),(1606,16980517099),(1607,240188176272918691969226989599),(1608,1126031863943119022),(1609,1445708812606111776),(1610,9335178535360200933549),(1611,747804643539490373091471999016),(1612,1126030213669077197),(1613,66497856851808571939332244),(1614,626471413208890032881357258924),(1615,9224466514930870706330),(1616,76473782552665763668721837),(1617,1085473625619234989),(1618,8965959894120512471208),(1620,16980467919),(1622,1103511116020621519),(1623,9224218816399394660499),(1624,34156139337730741036646417),(1625,8781587041621250498699),(1626,8265136760399987286172),(1627,123616834470152191827386402),(1628,8296297843674519892463142905856032),(1629,282280554205729115229634494482),(1630,1071970520297775179),(1632,1094493471136735379),(1633,76171219038350535755956427),(1634,1094493471136465043),(1635,71939720325199862125109398),(1636,1094477525197996179),(1637,9298289550262921715913),(1638,1562766114872803342),(1639,8215316761691995404733564278341698),(1640,34155991763778151360233489),(1641,75566829690313690879967366),(1642,824246703410593939),(1643,8781708621766947094667),(1644,16309403867),(1645,8966104026902922125513),(1646,16980492475),(1647,52178324577875495843084797248106872846),(1648,16779190479),(1649,227808473021290068920909422617),(1650,37782916796576830268604448),(1651,12765561280206010277917),(1652,116009685147786),(1653,968361341394993287),(1654,972895730904776839),(1655,1711489362825216060),(1656,940931148534689183821508083744),(1657,4612122915974116933661),(1658,11806208973588706623517),(1659,94018647244934),(1660,14020088505352482938909),(1661,777498282251528005022449623066),(1662,71939498950755776856178823),(1663,309517654212968340240143351840),(1664,9224430485583491711115),(1665,309519165923712737481087778833),(1666,4464548965583463874585),(1667,1445681871819456526),(1668,117269494144196338226946082),(1669,37781330205425513064038426),(1670,1026944424931295389),(1671,8412728726288929980573),(1672,11806208973589042167833),(1673,29319808829438021958082586),(1674,1126033512673779925),(1676,1085463728873414798),(1677,309514329630133965006056054801),(1678,8892402596458196713614),(1679,282280555164959807612756787240),(1680,71939720181062681064751242),(1681,1139544862318485724),(1682,1013397337870123150),(1683,29319845736440270149992480),(1684,6899902026121131114550),(1685,8633941019891523215498),(1686,1013430876330533009),(1688,1094478076094660755),(1689,869295895300276381),(1690,94905289007702009469853725),(1691,10551947455322220896270),(1692,7933036814230610911367),(1693,8781618567368733237383),(1694,9335079442422691332250),(1695,1094498968963530930),(1696,972895730300936330),(1697,106390084321065885076029457),(1698,132506990272685),(1699,19647258443765338347929626),(1700,98416425255046),(1701,75566829861463123251609746),(1702,71939720181062681064857742),(1703,1094498968963571890),(1704,8818512056613516525702),(1705,8781438389294415822982),(1706,8043748777478558138458),(1707,981838051121045537),(1708,32340979549718945017839630),(1709,968391031765778567),(1710,968376734960574611),(1711,968361341193633816),(1712,986376289995833483),(1713,1914088672081821738),(1714,73146875099734884410867846),(1715,1950085030084952102),(1716,9335178530958865768627),(1717,128107534688406),(1719,8855139785649448001595),(1720,8744666513181148037259),(1721,57124143269719434202447886),(1722,995413729444282515),(1723,6752224487990373728342),(1724,1072111691360620170398830813226),(1725,6789226074074862731402),(1726,9298244509316563935374),(1727,5111645121197224941776800146776220),(1728,68917073748281311054004381),(1729,9335178522163913654445),(1731,119311374540934),(1732,720663362090942603),(1733,14362869824),(1734,927828394320977935),(1735,13825065015),(1736,13577312602188029493265),(1737,16107618416),(1738,8264843975289668640829),(1739,1013423729169260689),(1740,842261101920100502),(1743,12987070831177165439005),(1744,16107880560),(1745,138550679928935),(1746,16912924796),(1748,68915892971992665942253714),(1749,837768498281513018),(1750,986391134678106271),(1751,788217906391597191),(1752,1562793056464879630),(1753,8781582520977380950155),(1754,71939498793112749145948328),(1755,133055739748507),(1756,810742502202261534),(1757,995415378779332754),(1758,9298285046662287532210),(1759,7084337941660231131200),(1760,596759038655734355732802666662),(1761,7084391984856363483200),(1762,1126002723596443818),(1763,824250002012627091),(1764,139104395583661),(1765,990912328102273178),(1766,833262149740863630),(1767,1135026963334570077),(1768,1099011915781652655),(1769,932341891634380942),(1770,85768417255452),(1771,119853277724761),(1772,128107534418070),(1775,282281160255261575416230772770),(1776,12322906976431257542726),(1777,968361891486474387),(1778,8301958174457740894356),(1779,8966086007002491936902),(1780,788217355763310608),(1781,968370137823658119),(1782,7932924197847889428614),(1783,968374537145409671),(1784,7932924197847889485967),(1785,968383331963191431),(1786,7969961801183921356935),(1787,16040878251),(1788,9224218816399797379211),(1789,16175194339),(1790,76170628652458287555674268),(1791,8966104026349072146571),(1792,76473782561672416254722220),(1793,9335178504020361101482),(1794,1135028616763613340),(1795,9298172442926029996188),(1796,123705796304985),(1797,36574175493945280184918033),(1798,711604477467279377),(1799,1026944424327389329),(1800,7490215850328657715346),(1802,711635268088307742),(1803,8265100726655300206736),(1804,12987016787981905813536),(1805,589330187723269991831885406374),(1806,13577348635934797389872),(1807,1139516821147680944),(1808,8892393607402695819432),(1809,1490968),(1810,8892357587952868196564),(1811,12765628834750780792858),(1812,1139548160517415093),(1813,720663362090967179),(1815,968389382431170695),(1816,1085495067505451184),(1817,8892402604154979459240),(1818,7305734908138730094727),(1819,6789226065278232838282),(1820,1080981022584717456),(1821,16980467887),(1822,8892199937224012447774),(1823,8965959893568541810823),(1824,10604191774),(1825,1071984816164249742),(1826,7932942225441410891910),(1828,8412728725739174199456),(1829,12987016787981637378080),(1830,5132068671078256096845052765372572),(1831,16779190447),(1832,9298285046662287491250),(1833,1932061834408574990),(1834,65893320073950822701056135),(1835,1932097572630626336),(1836,1139516820879220912),(1837,9298086833846011830353),(1838,71939831077705953421156518),(1839,869298094457921712),(1840,37782916841612276182507549),(1841,981899631557959818),(1842,619041959399958371103059591372),(1843,7969961827025531617414),(1844,101167351849095),(1845,824246703410618515),(1846,7084252339176946802713),(1847,8781442908837834277003),(1848,138546787524713),(1849,788217906391654539),(1850,626473226634517447120109551788),(1851,71937838563618769689755786),(1852,8265069165717538734161),(1853,39881586313959245351701369235456884768),(1854,98967590600824),(1855,7121289989797885124728),(1856,7121276479000144109688),(1857,8781708642659815506059),(1858,309519165923789311318331490321),(1859,12765628834200420999194),(1860,13355924648408021327914),(1861,67706930173310499835478155),(1864,1094478076094898346),(1865,76171551102257459598139575),(1866,9335178533709792370861),(1868,9335178530961349107900),(1869,8412728729038313152669),(1870,963879732268687506),(1871,8965959894120512495790),(1872,124806650757288),(1873,8412557571359201657000),(1875,981870489063325789),(1876,16778911919),(1877,9224471048769685381335),(1878,1094495120471548039),(1879,1012654900665982928595003260938),(1880,136126905203972540193729921790144319471626),(1881,15680295474736128458800),(1882,18777373889419200718953653516160606242),(1883,139103590383803),(1884,5829869268257387700254),(1885,9224466535821457399986),(1886,8154424767462272884882),(1888,8855148803289835233310),(1889,968375087236792467),(1890,1076474120999092254),(1891,1139513522210095258),(1892,1094495120404078731),(1893,824246153117777944),(1894,19647258430254539801411598),(1895,98967590600728),(1896,1053941280395296874),(1897,2292167328366708793777896890294289),(1898,1026919682631098536),(1900,927840490828922958),(1902,11806713413031996907576),(1903,86446239585456102966550542),(1904,1866207010990629628061817726304287),(1906,38884340828257813667862648739894386702),(1908,8265123242997524987979),(1909,12322888955985366671374),(1910,75566756128543769246671018),(1911,981870484633411611),(1912,264946977058585753522872246294),(1914,80273610948663),(1915,16175194158),(1916,1134963187700703323),(1917,981883686357368922),(1918,118761685925911),(1919,1013428677307007121),(1920,85771571437601),(1921,711654509138894875),(1922,6862891406993494630427),(1923,1008885483583037465),(1924,225322920576877649162462814222),(1925,8412728726285708402833),(1926,75566829861467523177136274),(1928,1878117049264988186),(1929,8412728728488490205391),(1930,12765583798204147130397),(1931,8707709976289488486413),(1932,66498926925102680015872140),(1933,13577312604388260708369),(1934,15975236169797300600849),(1935,195614173465484308626752667679),(1936,72846562308902719162286256),(1937,72846488431829688939323532),(1938,14020088509750865256508),(1939,9335178534809304211644),(1941,9335079445721628868768),(1942,1292559484488859662),(1943,69292378575947752997978706248991203359),(1944,264946977058585754074440089626),(1946,63145348290970494991996903881989120026),(1947,9224444022772263690413),(1949,12322785372643845857297),(1950,1139544311555612853),(1951,13577348635934797013040),(1952,86441553765684210439553055),(1953,8458383848191200402402401539301402),(1954,73146875104243433854066857),(1955,13577312604388663779376),(1956,11142306355109513519118),(1958,623997344747949569275357003930),(1959,5821670599716483247289810708561946),(1960,19647258389713345988182033),(1962,264946674421302474197661204497),(1963,10551893420373096783894),(1964,9335124487214856773802),(1965,564566551012904980684949651611),(1966,23878683284360327426474001),(1967,828762946549137542),(1968,7600923328665922953231),(1970,264946674384368444856428871694),(1972,596759038729692493554572984464),(1973,6936682921528617173085),(1974,792357796324418850233786949664),(1975,13023910258534722691104),(1976,279803768724178326555694850080),(1977,75566276283484032883556506),(1978,32342344752912630030786589),(1979,8043708243427744768027),(1980,100616455241785),(1981,12215091228),(1982,1914091971288039472),(1983,619043469929976010495881199750),(1984,68915671629080378759020712),(1985,8080601748622762098766),(1987,264946673867810079443064709137),(1988,1053944579064004651),(1989,113263121064075),(1990,702640713217089569),(1991,8855491110951476633678),(1992,106394327103728035731988512),(1993,8412526040113757782044),(1995,1080962878159519856),(1996,1010189298781447905144931418178),(1998,122407096840672632358789126),(1999,12359732910583863271455),(2000,7084252339176946802719),(2001,7084252339178893434944),(2002,104576031436796394391986205),(2004,1026919682966642856),(2005,1049464069583937707),(2007,9335178534260957520045),(2009,1950091077600231450),(2010,279806791001833856837592784913),(2014,1139516821281767544),(2015,8782877617357913024862267493269518),(2016,9224466535821725835442),(2017,777502515631912647754544775215),(2018,777502513860754984205695148079),(2020,8855491099955487432747),(2022,1080963428250927248),(2023,7600896314764337471503),(2024,8855364976073895190575),(2027,12483739706),(2029,15200680128819680215100),(2036,1687630),(2037,14362984526),(2040,102261091672122),(2041,810742502201761881),(2042,12987435648586110173216),(2043,299615645461932316529529192465),(2044,1572928),(2045,8043708236831480209423),(2046,626455997486016870419141066920),(2047,138546787393625),(2048,86444025683444278969622560),(2049,1134992876058189917),(2050,10551749296938616537105),(2055,623997346629521972242119319725),(2058,1785946),(2059,12987588805058301231136),(2061,747788327321254800621033611302),(2062,11585361491348481859613),(2063,1080949679992872993),(2064,940910601039015841510602686524),(2065,264946977058585738679398121486),(2069,810746350761476216),(2070,71938761044935443884327032),(2074,8966176071850697089197),(2075,8965959893569615552647),(2078,1103500120501665942),(2080,7933045820878902190230),(2082,9298285046662287794386),(2083,9298262513269914321081),(2084,623997346703516131713680523449),(2085,75566682328052278352371922),(2088,98968060395688)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2542921,get4 s2542921 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2542921 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x19d20abce570e85 0x792112cae509c6 0x3b544488345004e 0x40d42f68f3d16c2) (w 0xd9c02b8eb70c5e 0xe2c74886a305da 0x102e3ee82870707 0x301c1e485a503c9)) (q (w 0x9dc13888910867 0x26542d0825b16c2 0x3a441b380570816 0x1a8c023828705da) (w 0x7e00f802f0716 0xcb419782211d45 0xbe1c58eb71c3e 0x1192023c34509dd))) (q (q (w 0x16e4230401f803e 0xb9c6dc440b8c72 0x7c4dc446b975e 0x9dc0728432803f) (w 0x3a445b0836704e2 0xe2c35182ed0492 0x9de03c8d588493 0x1362219c27d05b5)) (q (w 0x1fec4218939023e 0xa3a25bc97911aa 0x1eac39787651dd6 0xacc6c884d98f6e) (w 0x123c159863889c7 0x267c41045a58b8a 0xb441fd83a88bd7 0xfee1e383cb1686)))) (q (q (q (w 0x25ea00fc01f0bd5 0x161c1f189270a12 0x1da43c1846107d2 0x120c0c18709131a) (w 0x259c4898641010a 0x210c0cf89731952 0xfa62638930833f 0x20ca33ac2b319a1)) (q (w 0x40aa38dcb7f1336 0xf2c5a183990442 0x280c1464735878e 0x1d1e41c8f92851b) (w 0xe2c75b8ca31f01 0x1fec78d89728f8f 0x277422e81569073 0x13720abc57f1546))) (q (q (w 0xb9c32a884707be 0x2eba1efc10d065a 0xf2c1cd82d320a2 0xa1c0e18797078e) (w 0x258434289208f2f 0x21e611f8f3090ef 0x1c73481551aed 0x410419784c7042a)) (q (w 0x240660284f1021a 0xf341ef4917930a 0x332c66c85d502ae 0xa1c48b862519c2) (w 0x2f4c3cb8f010afe 0x7dc5694157803e 0x1e5c6bf82e702ae 0x1f620abc01f050e))))) (q (q (q (q (w 0x3fec3f187fd0f9a 0x55c23243cd80fa 0xf7e2fe8e0a82af 0x8fc6bc8b0f1add) (w 0x207428689228f2f 0x1f64247883e922f 0x247658089349237 0xcbc48fc10d1309)) (q (w 0x70c61383cb0442 0x24861438157003e 0x20c239dc1310e75 0xcba418c83b0d0a) (w 0xb9c086890115a2 0x26544c289239afe 0x24a64908287003e 0x36843428a750fd1))) (q (q (w 0x246c2a8837d10ee 0x17f463e49659312 0x259443b8da11062 0x233c74288d09063) (w 0x117452a88310fc6 0x39ea22ecf010afe 0x246c2a8837d0cf6 0xacc3cb48319312)) (q (w 0x1e5e3ec883d107e 0xdf473d84a71395 0x1bac55087970aa2 0x20c42c3878f0f12) (w 0x1e5e33d89688aa3 0xacc1ef483192f2 0x1f8c46788d111aa 0x30b478a43df9012)))) (q (q (q (w 0x140c25c84c71bae 0xf7c2a885091baa 0x55c22e810d1062 0x24846bf82df1e02) (w 0x55e494801f050e 0xf7e3fe867512e9 0x3d7a0abc15708c9 0x63c0c981311cd2)) (q (w 0x25d473883de88bb 0x301471b845c87bf 0x35fa22ec1c71c56 0xf2c16683a905ce) (w 0x11740e38287078e 0x358222ec01f02ae 0x4246104551810e 0x37c408681928ceb))) (q (q (w 0x1174636892510ef 0x55e0ab801f038e 0x21a43c6867d143d 0x117600f81c31cd6) (w 0x5d41cd8a8b001d 0x63c0c8810d0092 0x39ac1a283430262 0x326c1e4491b8386)) (q (w 0xf642b9800b0736 0x130429080f307aa 0x15fc4c28505187a 0x4d473583450686) (w 0x4240c98025031e 0x55c48d845d0386 0x247c00f445d803e 0x25c463e883c9237)))))) (q (q (q (q (q (w 0xbbc4344921919e 0xd1414382150662 0x2cba494c91b02ae 0x2bcc417496585de) (w 0x24524cfc833107a 0x33e44b8893b15e6 0x1f2c3c18799133e 0x3384823499f8f0a)) (q (w 0x16843538eab098e 0x26a428249b597a6 0x414432381ff1402 0x109c4cf84c10bf6) (w 0x2a8c6ec8f01160e 0x8fc7d949b78afe 0x17ec2c289210f1e 0xd7454b8479023a))) (q (q (w 0x26c3128e3113e6 0xf0c7808343136e 0xd146ec801f17a6 0x246c1438b2f05be) (w 0x24a44c289b51546 0x276422e857f02ae 0x514535823c9243 0x382a4dbc6a7098e)) (q (w 0x1f6441f88430566 0x17dc2fd8cf90ffe 0xf7c1ec800f049a 0x104c28285090a42) (w 0xf34230845f07c6 0x1e1437587650f96 0x130432b878f0f06 0x2b2c7f48b07084e)))) (q (q (q (w 0xb7c78089950d4a 0x15fc55189d9130a 0x18bc32a86d4849b 0x20ea230cb07079b) (w 0x3f0c1aa867b06fa 0xf7c037878f0dd6 0x2b7433d896e80df 0x264c7ff8dd51332)) (q (w 0x26c4f9811d00de 0x26dc551824d08c2 0xcc416f89d9130a 0x246c4948921042a) (w 0xd0c00f857f050e 0x55c22e8f01068a 0x654353815480df 0x2400380a119c2))) (q (q (w 0x26a4638899e849b 0x141c28484c105c2 0x5542138df30a0a 0x26144da8dd91546) (w 0x3c042bf8bd3049a 0x3452126c009000e 0x131c75684dd17aa 0x19ec41d43df8d4a)) (q (w 0x3c5480a44619086 0x141c51a84b908c2 0x5542138df30f06 0x15fc4ca8b9d07be) (w 0x42400480071e02 0x2c94824465793b2 0x246e35384c71d56 0x8c05083cd0661))))) (q (q (q (q (w 0x5546f981950a0e 0x261432b85a11236 0x1c0048109049a 0x7c14383c300de) (w 0x1be22e8157068a 0x93600482151b8d 0x30f21e6c05102a9 0x5544348657898e)) (q (w 0x4340c7819300a2 0x1174037824d130a 0x55c1a2801f050e 0x93443b898480df) (w 0x7c143806f038e 0x2272037c157068a 0x31fc0c9445d8736 0x119244ec10d049a))) (q (q (w 0x1f4489406f80de 0x188c644491b8ff6 0x24a634e8cca9243 0x24da4cfc6a71d55) (w 0xa1c39b49378d52 0x27760c68eb88e6f 0x18822e9c69f0ba5 0x1aa45a64621929e)) (q (w 0x269631489a49407 0x38aa518c6291dd9 0x18a47414a558382 0xb961728bbc94bf) (w 0x2a5a53ac69f1ce9 0x15945c24a7d86ba 0x29fe3518c608acb 0x173a543c6a91d25)))) (q (q (q (w 0x7f465045a98b52 0x19ce35186728b9f 0x5ca545c1a71ea1 0x66c7da4173834e) (w 0x18262d58608952f 0x8f24eec0dd13b9 0x19b42b2423d8d4e 0x1ef61ba87bc8acb)) (q (w 0x117a54ec35d1e41 0xf5c70b4ab1890a 0x2e046fb8e5095a3 0x6241b3836b070a) (w 0xe1617686a9065a 0x92c1b3818900d1 0xbb41c2803f077e 0x7c03789250d52))) (q (q (w 0x42408181e480d3 0x50c59f803c870b 0xbb43548f5f194a 0xf2a569cc05004e) (w 0x1bc14389251d3e 0x9c41e44ae580d2 0xbb401f83871d22 0x1a457289250d52)) (q (w 0x284317406980de 0xd9c02982eb10d2 0x27cc08683690daa 0x241758b2e924b) (w 0xe1c8074ae5850e 0x1aa4176832d007e 0x1bc034810d08ca 0x15143ec4069803e))))))) (q (q (q (q (q (q (w 0x494689406f8fd6 0x1f8c1598ff6870f 0x2c6e46888cd11aa 0x2d363f181bb1011) (w 0x2d6e1cc8fcd1cbd 0x51c09f8df71e19 0xe2c1768e9106ce 0x9c412d4b5d8d3a)) (q (w 0xe2c74883c91bf2 0xb4448c4b6b8d3a 0x1b061a186c09233 0x114c4928db7162d) (w 0x43411286730d96 0x1a8c1c58eb716b6 0x21a43a4862e924b 0x15c5038147027e))) (q (q (w 0xbb459d8e9106ce 0xe2c3518cdd124a 0x405a492c1c7021a 0x375c2a28f15146e) (w 0x9d40378582940f 0x4741aa87431446 0x1d24434809b032a 0x1e2c1b683bf065e)) (q (w 0x132446182df0ca6 0x18bc62984dd098e 0x65c08685a11636 0x7c49281c70386) (w 0x1f7434e82870afe 0x1be034898508ca 0x1d263fd867b0fe5 0x28d43c18585091e)))) (q (q (q (w 0x131c6eb8f150a8a 0x3fc44cc85030972 0x119403785091baa 0x1a42bf8287124a) (w 0x70c0cb8985021a 0xba037c01f038e 0x3adc642802f808e 0x169449a40478716)) (q (w 0x169649887eb1272 0xf7e26383df160d 0x2dc65828e55160d 0x2a842308f150b49) (w 0x161c3c18789146a 0x3fc22d2cacb1636 0x12e42d28dd5140e 0x11c23283df16e2))) (q (q (w 0x1bc34f8ca90daa 0x1a42bf828716b6 0x70c0cb8985021a 0xba037c01f038e) (w 0x173a017c38b1d6e 0x11b401781f7059e 0x32341c58eb70d46 0x7e41a280de805f)) (q (w 0x39c82040df9bb2 0x16cc36440e7865a 0x39c1a283bf09de 0x18ec6b440e7844a) (w 0xd0c1cc8e5f065a 0x1b546708faf01ce 0x35601780df01aa 0x2b3206fc38708c1))))) (q (q (q (q (w 0xb8406f89331ff6 0x1dfc375835481bf 0x3fc46eb8f15024a 0x1e2c1b680df1baa) (w 0xcbc16f8653040a 0x314c34e857f065a 0x37e26384b90b42 0xefc16785b50f15)) (q (w 0x137426380df068a 0x35434e8c5319c2 0x70c0cb857f0b42 0x1bc0178c8d038e) (w 0x1a44c2801f021a 0x37c461c406f850e 0x35741e383c904fa 0x356360838b0ce6))) (q (q (w 0x227463f834518d9 0x35406fc10d0326 0x2daa06ac10d0326 0x11e360810d008e) (w 0x1446368e6910d1 0x39e086818f0326 0xe7c36484330791 0x131c19881550ca6)) (q (w 0x37c44348c3d0046 0x4340c7819300a2 0x93434e80e7068a 0xd1406a8047044b) (w 0x59c2ba404781ce 0x16cc529899f0d92 0xb3c62985b507ba 0xbc75080df0d3a)))) (q (q (q (w 0x63c360804714b6 0x1bc0738345021a 0x15fc00f8069130a 0xbbc7084047850e) (w 0x1a633085370a66 0x18d442885fd1d89 0x219c3ed8ec11b22 0x35652a8a4280df)) (q (w 0x37e2cc8bdd0a3d 0x2aa13ec1251089 0x3c642ca42cf80a2 0x68440842e18ace) (w 0x1f621efc8550fd6 0x66c69b44618342 0x1ff449d884500f2 0x2e0c400446d90ce))) (q (q (w 0x219c0cc884489df 0x21840cc883e8b4b 0x19ce0cc8b7e8c77 0x118244ec3971cf9) (w 0x1d8a230c4ef0332 0x3872167ca0d059e 0x169c6ef47638bfa 0x17f444f82ad13f6)) (q (w 0x294e24387a0940f 0x2bf62cc8afd0035 0x3a441e482711ff9 0x24c258dc6c10716) (w 0x18825adc83b024a 0x19ec29747638ec6 0x29f655b8a7c96d7 0x25244bc900319c9)))))) (q (q (q (q (q (w 0x2e0e31586d4956f 0x160a5c2c62b1739 0xb1c6054b878a86 0xe5c3b18ed0972f) (w 0xf1c15182c3057e 0xafc44e47638796 0x22761e583c70586 0x2a1c313803d175d)) (q (w 0x16845c082ed0d52 0x38cc53e403d97a6 0x189c1648a7315aa 0x29f41138dc095ab) (w 0xe6c5dec627089e 0x2e541648a7315aa 0x2072539cbd3007a 0x1694411463b8c76))) (q (q (w 0x21742e2806e8b4b 0x30a037c86110ca 0x1fca061c6a905da 0x2fea56ac9630566) (w 0x2b5433d89791d4e 0x1c14384872b2036 0x1edc0378a1702fe 0x26840e98d8d1f7e)) (q (w 0x52c5ca8197008e 0x2cfc09d836d023a 0x8141e583c501ee 0x2b4c761832d03c6) (w 0xfc0138c771d3e 0x1aa40618abf206a 0x26142328b8105da 0x1be3158c88807f)))) (q (q (q (w 0x31dc14a8a9b1ca1 0x2a1c5c082ed0d52 0xfc03785a108ca 0x17242e38a44807f) (w 0x30e1038a4480df 0x5fe339811f13b5 0x20ec59481d11281 0xdec1be83c703de)) (q (w 0x172c35b86b506da 0x23ec442868b0b9a 0x81e4fd867b129a 0x24c42e3c663133d) (w 0xdf467c854b0d6e 0x1fcc7058940948b 0x2a6e0e681d11032 0x2e54569c23f1af1))) (q (q (w 0xdb41cb86211653 0x291441d8a9b078e 0x233410386350f6e 0x81e15185fd0cf6) (w 0x122c3ae80f70061 0x37bc1968ec31032 0x188416382e70fe6 0x22141be8ad3172a)) (q (w 0x1bec151894d11f6 0x1d8c1b68b288063 0xc441d8a9b078e 0x18d458786910d26) (w 0x81c3e987cf1542 0x17f446685a10546 0x24c2018c67b12c2 0x7444cf89410a86))))) (q (q (q (q (w 0x2c0435b883b0cc6 0x19ca103c5fd148a 0x206442e8a9913b6 0x122e41d88cd0396) (w 0x122c4a089931b3d 0x2502245c1971076 0x7444c987f30af2 0x1bac511848b039a)) (q (w 0x81c3e987d10e1a 0xf2c1e2819706da 0x25a446689610062 0xfc2d089850cf6) (w 0x353a018c9ad08ca 0x34d4253893105be 0xdf452287d30dd6 0x3e745e08358840f))) (q (q (w 0x198c359899f1262 0x1a6a245c8fb110a 0x1b8424586b51c12 0x177c0f080450f26) (w 0x28d43cc87c10bba 0xab42e687ab0f5e 0x27a414580190836 0x2214324872f0dd6)) (q (w 0x27ec11f894d11f6 0x281a00cc37b0bfa 0xdec00c879f0f6e 0x177a00cc8850c92) (w 0x1bac3cc83570a46 0x18d449887b70f56 0x1adc331868b133e 0x17f433d80191602)))) (q (q (q (w 0x1c843ca4019847e 0x177415681e1192e 0x1f3c39787991542 0x250400c87d30f92) (w 0x17f45ca8047047e 0x25a446689610c42 0xc7415183c30cf6 0x192401f85a1130a)) (q (w 0xc41a1833308ca 0x291450e8d9e8033 0x172c66781ee855b 0x1f2c31989fb0d16) (w 0xaec3c487851542 0x1fcc4c48275056e 0xab441d8a9b039a 0x23ec44289411326))) (q (q (w 0x9d60cb867b129a 0x242c03b82371ba5 0x1bac5f1818306ae 0x81c3e988a10e1a) (w 0x2a643f9837d148a 0x72c0e9883b10ba 0x23340cb827503a2 0xab213ac5fd0cf6)) (q (w 0x20644a089930362 0x1a9c3169048855b 0xade4cf8cd9098e 0x197c4fc84e70d79) (w 0x106e16f84b91d52 0x389c3e68ce71216 0xadc4988b5b0a96 0x22843758a35055a)))))))) (q (q (q (q (q (q (q (w 0x291410387d30f92 0xf24297839b1076 0x23344b085fd04ea 0x261400c867b12d2) (w 0xd0c232803f0b42 0x664d68031068a 0x33e435b85c71d4d 0x24e2018c84306fa)) (q (w 0x7c6a188a5056e 0x65c0e881c31292 0x1c43fd8979130a 0x81e1a183451cfa) (w 0x25c49c8f0319f5 0x1fec66c82c7038e 0x229480b848f0c5a 0x25cc0ab900318fa))) (q (q (w 0x23544bc884306fa 0x5fc4324157832e 0x20840ab89490396 0x23544bc884306fa) (w 0x20840d6812282af 0x1fec3988ea71272 0x172417b80af0476 0xea41ab8355058e)) (q (w 0x9e408f84f70c6a 0xf1c1e588650546 0x192418e815701ce 0x1c34421837d12b6) (w 0x2a843e986eb0e02 0xc43e88a230f9e 0x23544b9896f0bfa 0x1920abc98512f2)))) (q (q (q (w 0x25c69d829f064e 0x11e43fd8cc10c5a 0x123c28488a5202e 0x2adc023900318fa) (w 0x210c1be89731292 0xd0c1a28e7d12f2 0x374a032c3c3032e 0x60c11b891300ee)) (q (w 0x47c27b835717c6 0x72c0e988650ff6 0x17f40cb83c300ca 0x210c1be897312de) (w 0x39fa032c8d512f2 0x405c3fd862d074e 0x6c463e848f114a 0x25cc4bc80472006))) (q (q (w 0x227a04bc8211086 0x3a0431a8b950b6e 0x63a0bfc5fd0546 0x1f547e2811d021a) (w 0x9d642188d512f2 0x1f34673841b1225 0x3a9c49c81251c4e 0x252413a88a5056e)) (q (w 0xd1473e8065012e 0x28d451181570686 0x1f243e8870d0dd6 0x261442180310fa6) (w 0x25cc4b785fd11aa 0x288c21d403192f2 0x32c473e87b5015e 0xa8c15f82c3161e))))) (q (q (q (q (w 0x1fec24789790bfa 0x267c49c406592e6 0x2c0435b85430cc6 0x131c29b40978bfa) (w 0x15542bc843b0da6 0x1f440878d491446 0x83c04b832b065e 0xe6c1cb81611cfa)) (q (w 0x1941e2836d02da 0x1fec00f8821114a 0x7440e681c31292 0x25cc4bc8985032e) (w 0x1edc7a3889e803f 0xa8c5ca8ad30f3e 0xf1c1e5889d06da 0x25cc2fe88d5003e))) (q (q (w 0x135c3ab401f92f2 0x4a420b86b50a4e 0x24e42ed81ef0a86 0xadc15d85b706f2) (w 0x20e45c78633012e 0x1e6455087cb114a 0x1e14023848f146a 0x252443287830f12)) (q (w 0x26140e881c3040e 0x17f44ad88ff1126 0x9844bc897312de 0xd1473e80710ff6) (w 0x43450640658686 0x25e03b807910ca 0x26ac57a87ab02fd 0x252404b89e90e52)))) (q (q (q (w 0xa8c7408b95008e 0x1c43fd80650792 0xd0c1a28e7d0736 0x23544b78031003e) (w 0x644bc897312ce 0xfc4c285a108ca 0x168c14984728033 0x2cd41d4401f8c56)) (q (w 0x2e141e383fb1686 0x28ec3958cde8063 0x60c56a87050e12 0x25041be808503a6) (w 0x390441d8a991216 0xc447a81970cf6 0x26545ca8923008e 0xfc4c28465170a))) (q (q (w 0x3c5a032c7970032 0x1bc431b80b30bf6 0x121c11b87091542 0x1fcc56a828d0306) (w 0x74c7208a991b1a 0x14bc48589410396 0x65c1e183bf0cf6 0xd545fe8ce682af)) (q (w 0x6a0b0c73d146a 0x1fcc59082cd08aa 0x11e424385990b2e 0x13045d5401b929e) (w 0x2bf42528e0f1642 0xa8c56a83c904fe 0x242c4a7801b0c72 0x381c20385988037)))))) (q (q (q (q (q (w 0x12e4823417f8a3a 0x1f2451a816119ce 0x2d6c498854b0d72 0x2eaa0f7c83b06fa) (w 0x81e26384231642 0x1a2c0b087ab0035 0x24c40f7854b0cc6 0xdf40bf820716b6)) (q (w 0x19ec4a7883b0a5e 0xd0c0ab88f5137a 0x1a940328995068a 0x2e145ca8047130a) (w 0x26b401f801908ca 0x7e47a2401b8f2e 0x55e0e889bc80cb 0x2ffc3db41ef808e))) (q (q (w 0x1f8c07b8d910342 0x171411082d1065e 0x36ac460884b1f9e 0x9d615188cd1012) (w 0x9e649f82d11cf1 0x47402f841300b9 0xd54059845f046e 0x28ec378876906a6)) (q (w 0x6840c287050e12 0x3dc0878d49090e 0xcbc3f980ad05be 0x21411082d10656) (w 0x2064485852f10ba 0x39c5ca82750cf6 0xa8c1e3839706da 0x7bc5a189ad0796)))) (q (q (q (w 0x379459541ef972a 0x283416780f3004a 0x9fe0e8810d1cd6 0x60c2808f110e09) (w 0x156408e83ff1262 0x16540ba83e10a7a 0x253c6608b3d0b32 0x3646f2417585c2)) (q (w 0x6840ba8b210ad6 0x1f4170827f10ba 0x1c41e487f304f6 0x2064485852f0736) (w 0x2e544ca867b129e 0x26145c283450686 0x6c0f789bd03a2 0x2e540238985132a))) (q (q (w 0xfc00c8465170a 0x219461187fa8037 0x3660cb81cb03a6 0xa3a0bac62b18e5) (w 0x121c3958be70b82 0x1fec384811f0566 0x74c06c88651b1a 0x36648981970396)) (q (w 0x7be0c78be102a9 0x2fea149c10d049a 0x3d043828a3b203a 0x49414988650332) (w 0x81c4108ea71272 0x364018817f068a 0x25cc4ae884306fa 0x1a944bc88d512ce))))) (q (q (q (q (w 0x25244c289951226 0x11945c28b95008e 0xc600d803f0032 0x68450b85bb09c5) (w 0xcbc3fd80f7090e 0x39f411082d11042 0x21941cb82a3010a 0x39c1e383cb1686)) (q (w 0x11c4a481d112ce 0x15645a282068527 0x21940d08ed31272 0xa8c13d82e104fe) (w 0xe6c03883c90ff6 0xd0c1a281791042 0x252401881d10526 0x26545ca8913008e))) (q (q (w 0x23542328b850d4a 0x6c4ae897312ce 0x664c2803f0032 0x14ca00dc2b314a5) (w 0xd52018c4c70d4e 0x5e61be803f823e 0x34ca13fc4b91755 0x1c343d242938686)) (q (w 0x2e5402389bc855b 0x1f5451e8a14856f 0x20ec54c87f31262 0x19ec4b48961119a) (w 0x72c0cb8e410577 0x28145e642bf83a6 0xb0e26386a700d2 0x168415b81cb057e)))) (q (q (q (w 0xf45ca898517a6 0x11c0ab84650032 0x25c7294157972a 0x21943fd811f0e86) (w 0x72c0e9884302de 0x55c46a894903a2 0x11c4c28bd3032e 0x119400c803d172a)) (q (w 0x9344da83cc82af 0x434073818f0326 0x390423082ba82df 0x38841408ab4849b) (w 0x313c16a84af0796 0xadc0bf824d0503 0x28ac0b782c3172a 0xf45e985a102ae))) (q (q (w 0x9364c284650032 0x3a9c0bf8281096d 0x9344bc894910ca 0x168418e816f0586) (w 0x2e54023898517a6 0x55c5158465007a 0x2dac73e403d8032 0xf422e829302df)) (q (w 0xf600c81571456 0x1cc438e80010419 0x1772000c1df0de6 0x85c00085a70b56) (w 0xd5c148826905f6 0x55e11f89e9178e 0xb8c30287230e65 0x1ae411c8443060e))))))) (q (q (q (q (q (q (w 0x57c0ae81230d76 0xdf40bc854b06ae 0x5e64b8883d1036 0x28ec57a872b02ad) (w 0x5fe09487050e12 0x197a032c34500c9 0x27fc1f084c1207a 0xc9c1918dd90c8a)) (q (w 0xd146a286191cba 0x2e0453985a1177a 0xa1c4c28465170a 0xf431382c906ba) (w 0x24945ae40198032 0x7dc58d82490396 0x15c4ca85a104b6 0xbb4748838306ce))) (q (q (w 0x1a8c1c584651702 0xd0c3e3403d8032 0x2be435185cf1ffa 0xbc5ae420d8716) (w 0x22440f282490212 0xd9c330805704b6 0x2e041768e910b42 0xe2c01e820d17a6)) (q (w 0x3ff2017c0190d46 0x315414a82451772 0x2e041768e910b42 0xe2c0178465170a) (w 0x155c034402f8032 0x8366048bae807b 0x1fec08f80970519 0x25e5ca8f891086)))) (q (q (q (w 0x131c46186530f15 0x4340e581c309ba 0x8e62d08c530d3a 0x2922124c2df178d) (w 0x1b2c19281ff1612 0x93634e865b1c02 0xf634e84c70079 0x25cc3fd82b3012d)) (q (w 0x299c4984281972a 0x19ec4b087f315aa 0xf44dc89d90502 0x8e44d081d103a6) (w 0x261402385a10c5e 0x11943ee802f172a 0x240211cc1970032 0x4340e1832f0442))) (q (q (w 0xaee02389a0856f 0xcbc02e810f1ebd 0x179c2f2822100ea 0x1b2416d81510ad2) (w 0x1a742e9889b0d96 0x36442142bf878a 0x3660e8867b12e6 0x1a4434981590231)) (q (w 0x1fcc2438d910166 0x258c40c890b1076 0x1bc41aa80d912ce 0x1c2451d86f91542) (w 0x185c77787050e0e 0x410407b89b913b2 0xafc3288653007a 0x7440e980ad1b1a))))) (q (q (q (q (w 0xb7c17782b70576 0x1f741e282a3041a 0x8e44ca81970032 0x11940178b95130a) (w 0xade0e589a082b3 0x3a842d988470cb5 0xafe34e85d30d92 0x1a742ab85e30079)) (q (w 0x2cc11b8f16859f 0x121c10586130de2 0x2b54498852f0e12 0x3b7c4b1890b0fe6) (w 0xb3c4dc89d901b2 0x26840e881d31b1a 0xd0c1a283c3056e 0x11c11c899502b2))) (q (q (w 0x1f740178b95130a 0x5660cb801908ca 0x9da11cc047056d 0x19ec4b087f315aa) (w 0x26e44ec82811dde 0x8e44d081d3007a 0x26140cb80470b42 0x1f42714239972a)) (q (w 0x24143f68e791322 0x72c0e389451282 0x412c01e41c7808e 0x9de34e84c70aae) (w 0x2d46c885c3051d 0x121c55086f10e56 0x1fcc56a852f0e12 0x36476f89631216)))) (q (q (q (w 0x363413b89b913b2 0x26540e389a103a6 0xe741e083bf0472 0x5641b6839f0732) (w 0x2e544c28047032e 0x6423287dd005e 0x8845b58734816b 0x13ec32c40d99686)) (q (w 0x11846968eff0d8a 0x36419780f70e36 0x3bbc1aa87430dd2 0xb7c01e89b913b2) (w 0xdb41cf820d1342 0x11c07383c70796 0x1a740178b95130a 0x5662d080190d82))) (q (q (w 0x125c28e8a490b2d 0x71e62985b5148e 0x8861ce8b6b1f79 0xd144d081c7049a) (w 0x11c2d0862f02b2 0x11943ee8b95130a 0x56600c80b50d82 0x18e43f6870317c5)) (q (w 0x2644168811f1e0e 0x24fc41a881304f2 0x231c4a2890510ae 0x9d446841c78546) (w 0x6b43ed423991aa 0x93623084ef104a 0x11ac76781990e8d 0x1c6a13ac24d05a2)))))) (q (q (q (q (q (w 0xd5407b87430dd2 0x26e406c8eef065e 0x71c13b823904ea 0xdb41cf820d05be) (w 0x39c1e383cb1686 0x2d436087dd008e 0x26140ac89950032 0x366232802f172a)) (q (w 0x1b342cb8e0f0865 0x6646dc41c78ada 0x9341668ecf0e8e 0x1fec6c88912841b) (w 0x8e633d85bb12e6 0x17dc02e80ed162d 0x300c67384130972 0x242c41d87f31262))) (q (q (w 0x1cac147823912c6 0x14f42b48a811542 0x9ec13887050e12 0x10cc16d81830d9a) (w 0x3bbc15180ad1b1a 0xb345b540ad9372 0x8344ec80ad1cfe 0x26840e3827702a2)) (q (w 0xf2415f85b50cda 0x1b0434e87dd008e 0xd141128159132a 0x261423280b501b2) (w 0x88400c802f172a 0x2d436080d9068a 0xe1c49840478032 0x2d611b8352815b)))) (q (q (q (w 0x1f6a06cce1b0535 0x56643288571fee 0x20ec25c84c70159 0x65c08681c309ba) (w 0x3dc26384dc815b 0x3e945bf8931038f 0x3dc11e8930841b 0x2f8c0c289e5023a)) (q (w 0x20ec0e687f300f6 0x28d405689b9041a 0x161c3c787830e1a 0x253c4b0890b0906) (w 0x1f7431685a118a6 0x11c71d819708ca 0xbc4ec8019130a 0x131c1c38938815b))) (q (q (w 0x70c26e88430972 0x24e2106c197021a 0x65c7d28b7f038e 0x3dc11e8938838f) (w 0x2f8c0c289e5023a 0x210c0e687fb00f6 0x28d41068865038e 0x161c3c787830e1a)) (q (w 0x25744b789130906 0x168462980ad0cf6 0x65c23287dd0c5a 0x644c280471c76) (w 0x26bc4d0802f13b2 0x295c4df816e815b 0x11c05681c78d82 0x8d442340ad8032))))) (q (q (q (q (w 0x14d41de84051b52 0x140c192832907e2 0x353c756897b14d6 0x330479e869d098e) (w 0x386451b8e26841b 0x300a110c1250a8a 0x70c3fd88650252 0x10641108843039a)) (q (w 0x25bc4a489131272 0x264c10689d90cf6 0xbc23287dd0c5a 0x11c4c28e3b0b42) (w 0x65c05685090032 0x26fc7f9887e841b 0x266410686c114ae 0x11c14386b1015a))) (q (q (w 0x2a5c48540ad8032 0x217441d87f31262 0x2a5c489420d92c2 0x219442187fb1272) (w 0x18b4106867b12de 0xbc23287dd007a 0x11c4c28e3b0b42 0x74c0e881cb0032)) (q (w 0x49471340ad815a 0x11c05681c6841b 0x2e52023c9af0032 0x55c49840ad8576) (w 0x1104304415792c2 0x389c15382ab06ee 0x244c04b84f715e6 0x25bc42187fb1272)))) (q (q (q (w 0x1cac0ab867b1126 0x1c2451d8a8115ea 0x26e476f8eef0e0a 0xf43128d8d13b2) (w 0x74c23286490fba 0xc740cb81cb03a2 0x32342d086310d62 0x2e540238019130a)) (q (w 0x5ba01ec0ad005e 0xf451586c114b6 0x36d201ec0470032 0xd7472c87dd00ca) (w 0xf416486271b92 0xbe00c802f008e 0xf6042817f1e81 0x1552023c2eb1d85))) (q (q (w 0xbbc7614065841e 0xa7460e8dfe812f 0x22466b40ad9d92 0x5be0f285f082af) (w 0x132466082ef18b5 0x1934334884c838f 0x8d60dd87e4844b 0x37a211cc13f19a9)) (q (w 0x201213acdbf037e 0x50c6e18277837a 0x8940cb82750322 0x8e60cb82250472) (w 0x394463b829516ed 0xbb41e88dd1150e 0xb9472842758d52 0xbb43548b3f0b42))))))))) (q (q (q (q (q (q (q (q (w 0x21c2140c14304f3 0x40c1408ecb037a 0x8e611282391376 0xa9e1758107165d) (w 0xaae38681811371 0x373c15bc5830f1e 0x9e408e814b0276 0x19ec4c942bb8236)) (q (w 0x3dc08682bb057f 0x8e413a81c7165e 0x11945c086a905da 0x8e64c2802f0afe) (w 0x1d4c4858a231c95 0xdd44b08b5f132a 0x239c4b188190082 0x19ec47d894d12d2))) (q (q (w 0x2e54232802f13b2 0x2f8443442bb8472 0x65c1128b31021a 0xaee4c2802f0576) (w 0x24c43e58ac5133d 0x34145af85430e9a 0x20644b085fd06ea 0x19ec4b488e712c6)) (q (w 0xaec5c285a113b2 0x8e44c28465005e 0x3d7a11cc57f057e 0x1dc215dc1e9150e) (w 0x120c6f042cd94aa 0x3c343628538859f 0xdac2d0805b1406 0x31da168cb3f06ce)))) (q (q (q (w 0x1447ad820f1b9a 0xdac1c783930296 0xbb4351824f1d22 0xb4617682d085b7) (w 0x13fc2ad849b08e1 0x22c215853b0a72 0xc1e01789e085cb 0xb4600686a305a1)) (q (w 0x247c191c9bb08c9 0x217419f8172864f 0xca633d88190fe6 0x120c0428a1b0d31) (w 0x3ac7b543438562 0x160c1ca806301d7 0x1be451188950232 0x242c3a7875305ca))) (q (q (w 0x217419f834313a2 0xca433d894f1032 0x3435180f70226 0x8e45ca83270646) (w 0xa9c4c24327860e 0xc9e193811b068b 0xd4e33d889510b9 0xd4c07b89bb02d5)) (q (w 0xdde0a1813b0296 0x207c33d80ff10b9 0x4dc09f89bb06a6 0x46c15380dd0292) (w 0xf8207fc32706ee 0x3fa08dc3eb1496 0x2dba07fc57f057e 0x6f411287ff072a))))) (q (q (q (q (w 0xbc07f8197036e 0x3fe18382390d46 0xdac1b382371ae5 0x8147bc89d0860f) (w 0x50c09d8824864f 0x4fc099878086a7 0xe0e39383b686ef 0x274207fc0ff1359)) (q (w 0x24c419f899b131e 0x276433d89b91032 0xb941a1890a872f 0xca433d894f10ba) (w 0x44c4f083970d42 0x2e5411c802f123e 0xb9607b800d01fe 0x29a43f285c509c5))) (q (q (w 0x3dba194c07711ce 0x20642c38343867e 0xe662bf867b1326 0x26c5658b950652) (w 0x340178195010e 0x1b8c2468f988653 0x145c07c85870b06 0x288c4d884890737)) (q (w 0xcfc07d89d10ea6 0x264c40c885d1262 0x19ec44288fb129a 0xec5ca857f072e) (w 0xe7634e8d64872f 0x22c216862908e5 0x18e437389d0873f 0xe9e15886910d2a)))) (q (q (q (w 0xca4017839713c1 0x29321d4c0ff05ca 0xef629e85631522 0x104c21581d51215) (w 0x75615883bd0a72 0x46c4858483074d 0x26142818505097e 0x253c42e81d50a12)) (q (w 0xe741d489e10cf6 0x8e401782e50652 0x46e00680ff172a 0x6f41128b390fad) (w 0x8d440541d5837e 0xb960cb8b39046b 0x46c0cb81d5044a 0x3354112411b805e))) (q (q (w 0x1a740e341d5832e 0x1d742bf89e302d6 0x46c194c2390cf6 0x20b40d8880a8237) (w 0x3e8442641b18262 0x20ec0988396873b 0x2334158893117f2 0xbc08d89e10cf6)) (q (w 0x5aa1cbc0ff172a 0xef429989e3098e 0x16415883970d42 0x3fc08d89e10cf6) (w 0x264c11c8b95005e 0x261207fc57f0cf6 0x2e6a1cbc5090a06 0x19ec3ae83a781c6)))))) (q (q (q (q (q (w 0x21a207fc0ff0236 0x1ffa1d4c141143e 0x6f40db82250262 0x46c01789e101fe) (w 0x1d74097883a877b 0xef44dc81b70cf6 0x46c4f080ff0356 0x261207fc9ad005e)) (q (w 0xef604c811b93e6 0xbb423243bf81fe 0x1a8c127836b0783 0x160c1b680ea8787) (w 0x1e0c03183b50232 0x5f419f86f90e96 0x60440c8707131a 0x1372075c0f7112a))) (q (q (w 0x1b8c3b984bd09a2 0x266c4f28017019e 0x2e343c784b90e1a 0x5f6094857f0b06) (w 0x1d2c3b08d111971 0x6045bc898d091a 0x3444335869a878b 0x29743aa87c10b96)) (q (w 0x1b5c3c787870f72 0xf1407c80fb0736 0x14fc40c8129067e 0x4a4075817d0a82) (w 0x278c01d86b11262 0x23ec442867d0cf2 0x3412075c67b129a 0x14f42b188191522)))) (q (q (q (w 0x3ee34e84c70a6e 0x26e407d899301d5 0x278c0b589d90cf6 0xf0c2bf802f13c2) (w 0x3ae07f8239077e 0x24c42a28d051031 0x278433d883b1522 0x50c0988145005e)) (q (w 0x120c25d890a8473 0x18b423b439b88f2 0x14ac22d890b077f 0xf0e1f185070972) (w 0xf161dc86930c71 0x25841f483c3059d 0x18b43158d511216 0x60c1e282a3183a))) (q (q (w 0x1c343b28a351542 0x1e0c3c480f70eaa 0x2de44f1816b0f1e 0xe6c4c9811d0b0e) (w 0x8e44f0867b10ba 0x3407f857f005e 0x3ac02b805100b2 0x5ae260865c81d7)) (q (w 0xd32075c0eb0651 0x3d7c11cc1f103ea 0xca67d188de859f 0xe740db81ab1049) (w 0x236c0d588508737 0xf0e2b18536873b 0xf2e0cb87190449 0xf3647381ab10b9))))) (q (q (q (q (w 0xf2c13bc27710e1 0xf2c01781d48797 0x3fe07580ff005e 0x4c40db81bd0ffd) (w 0x75611281b18362 0x1d740db8e6b1075 0x7540cb867b11ce 0x89401780eb01fe)) (q (w 0x3fe4d680eb005e 0x2e8a0eac27908c9 0x24e432084710a8a 0x1d4c5118b0d1086) (w 0xdb41ca84ff076e 0x21945b0807700b6 0x1684183836b06ce 0x26ec59f82ed021a))) (q (q (w 0x754351898508ca 0x7564b988a50562 0x7560ea83450f19 0x11e4247839f0ff5) (w 0xe2470c85851226 0x1d4c4b786a51446 0x25e4641804108ca 0x106158895b11fe)) (q (w 0x1cf41cf8f8906ad 0x120c3a587fb1226 0x28a41db8479091e 0xac41b98545024a) (w 0x28ba183c8d5114a 0x138c1a2c5b90b76 0x26c24789130713 0x29544f987fb00ee)))) (q (q (q (w 0xf2e01788ef0562 0x14a42df8d670efd 0x126c23884130f3a 0x5dc29e8c4307d6) (w 0x1fec03b806301e6 0x314c79e8a671e12 0x25742d0896f1f12 0x25cc45282b112ce)) (q (w 0x11944c2800d11de 0x219465488d50252 0x261418388430796 0xbc47788d50082) (w 0x5de4b98967114a 0x1c2455087690815 0xfa62418f41010a 0xd5407b82df165d))) (q (q (w 0x1d2c4c6873d133a 0x244c0bb836d076e 0xf2c432812907d2 0x229446a89850562) (w 0x24e4183884312ce 0x25cc01788ef03aa 0x2143af417781fe 0x244c7c488650906)) (q (w 0x104c215842f021a 0x11940bb8b0d047a 0x2294158895d130a 0xbc47781d512e6) (w 0x41c4b2417781fe 0x1e340eac98508ca 0x11920bbc0ff02ee 0x5dc12783cb9682))))))) (q (q (q (q (q (q (w 0x914107801087d3 0x1aa46648b3b1572 0x26142328107008e 0x3fc4ae83e90f1a) (w 0x1c344ce404782ee 0x5f42c180f70f1e 0x24e446a88ff1126 0x10845d243e990ca)) (q (w 0xfac29383e1146a 0x140c28284b90982 0x2d8c65e8c6687f7 0xfa428483fb01ee) (w 0x2194094803b12ba 0x1ba1fdc93911aa 0xedc31c837106de 0x1e243aa806f9542))) (q (q (w 0x25e2202c5870f1e 0xfec2a1840b8fba 0x23bc316809d13e6 0x26140238177005e) (w 0x259c340868508ca 0x27ca20bc0ff1272 0x3134583441b8132 0x319c3c180f7146a)) (q (w 0x25ba219c4831c32 0x104c20c805d04a6 0x2c1c03184b90a56 0x1e0c07b87fb146a) (w 0x244c2c38b790f86 0x1d2c037870880c7 0x344475a406f931a 0x1d2c03788210a2a)))) (q (q (q (w 0x256c47f8893131a 0x10ee489848312ce 0x1dd437180f90a31 0xfc41fa83d30ec2) (w 0x279407b80830a0a 0x18c284843b133a 0x23bc4ad88ff1126 0x259c342803b005e)) (q (w 0x210c29f85410906 0x244c09484330a8a 0x5dc20d8865082e 0x25cc02388d5130a) (w 0x1ba031c0ff1272 0x2244f287fb057a 0x150429f806300ee 0x244c24181290866))) (q (q (w 0x23fc4498939082e 0x23bc4b3897312b6 0x219402388d5005e 0x3fc0bb89850836) (w 0x47c2b1884280c7 0x267c5a98c670cee 0x244c2d08483015e 0x3dc215842f0a7a)) (q (w 0x1a9c11e8b0d0a6e 0x106c4328063098e 0x25cc4ae898508ca 0x3fc02388d502ee) (w 0xbbc2658d3e808f 0x83c189834c80c7 0x132404b833101d2 0x1194189c10705de))))) (q (q (q (q (w 0x5dc023878d130a 0x9e2023c0ff005e 0x18ac0ab417785a2 0x22943aa87f882af) (w 0x394429382db0efe 0x280c5b08b770972 0xdb417686a912ba 0x10cc48943d39d22)) (q (w 0xf4c2d08abf082f 0x24e42a2898508ca 0x4ec0a588651086 0x25cc01788ef0286) (w 0x11c02b811d01fe 0xa741518a2887a7 0x244c58c862d08f2 0x4c442183070442))) (q (q (w 0x14402c802f11de 0x2f1a110c8d500ae 0x1c1451d8a811782 0x1d8437180f9133a) (w 0x122424688210a22 0x25cc4ad88ff1126 0x219449c88d511de 0x1bac1244433914a)) (q (w 0x161407b878f165e 0x3c24040843318ce 0x21944528f890562 0x1a044b7822107d2) (w 0x259c08e88d51272 0x25cc023898509e2 0xbc47783d30076 0x18b41fd408181fe)))) (q (q (q (w 0x2194040841709e2 0x1194028896f0442 0x23bc4c289390d02 0x11c08e83d3005e) (w 0x20607f896712e6 0x4c44218b85060d 0x88601788ef12e6 0x105c278862907f5)) (q (w 0x1a04040822110ca 0x14408e896708ca 0x23bc02383d3130a 0x3fc49c8973005e) (w 0xdc41b780c28103 0x1cac144848d0516 0xac438486e900de 0x1d2c193828a8187))) (q (q (w 0x2f1c3a0873d0e56 0x3dc1588b2f05be 0xac478480c3133a 0x23fc44988a51f12) (w 0x235408e896712b6 0x4c443285410a7e 0x2044b785451086 0x23bc02383d31272)) (q (w 0x30e07f8973005e 0x3782110c62d0fb9 0xf8c29582498ece 0x3dc28185050972) (w 0x1bc202899d0a12 0x23544ad88ff1126 0xc1e49c84190906 0x23544ce843b16f1)))))) (q (q (q (q (q (w 0xc9e489848310ca 0x1e8c05f82830659 0xc9c07b8b0713fe 0xa14365861b07c2) (w 0xa641078e7d0742 0x300c3fd83070546 0x30c11089130832 0x16844b78f3d18a6)) (q (w 0x12c08e896712ba 0xf4c4c2805700a2 0x14f44b9802f11de 0x4c443285410a7e) (w 0x1a7402385451086 0x2042a1897908ca 0x3bf2061c0ff1272 0x1014260899d0a12))) (q (q (w 0x184423c83e100de 0x18a42fa8b891306 0x25744ad88ff1126 0x235402b805100b2) (w 0x1bc7a042218d3a 0xac411089130906 0x23544ad88ff1126 0x3ac2037c8651272)) (q (w 0x2084202851501f2 0x88448983270906 0x2294315829d0546 0x219423280c300de) (w 0x150c42189790262 0x20429f85450a82 0x256c47f88931272 0x14401d811d12ce)))) (q (q (q (w 0xf4c4c288d500ae 0x25cc01788ef008e 0xac4563406f81fe 0xdcc45284f70103) (w 0x405a061c8d51086 0x1b543a1862d1446 0x1a416f853d06aa 0x119426386a71a9e)) (q (w 0x21944b985a10186 0x23bc46a884306e6 0x67c2324069805e 0x2292020c9730082) (w 0x1a435580411706 0x1bc0a2813d10ca 0x23bc1e988d5130a 0x11c08e802f01fe))) (q (q (w 0x1041d3878c8083 0x1cb2034c04701fe 0x1be330865f0d3a 0x11940378b850b41) (w 0x261428180691d86 0x1e3407280dd01c6 0x10607f80470082 0x21947358a550f19)) (q (w 0x6fc0d588430ff6 0x23bc0208197036e 0x399a020c02f01fe 0x2c1426783d709be) (w 0x106c086809b1376 0x26e4023c00d13e6 0x16c6594069930a 0x3fe0448d188187))))) (q (q (q (q (w 0x3dc33d89931129 0xdac1ca824f1376 0x1aa4176827906ce 0x1a6034857f08ca) (w 0x2e020cfc2a7059d 0x67c4c242218c4e 0x10401784650442 0x189423b406980d2)) (q (w 0xa0e4fa83e0833f 0xe44858c6912d1 0x4344dc8819007a 0x13c4324831d01ee) (w 0xdd462f4039929a 0x1d7a14cc543050b 0x1dc3f98485055e 0x217441d89f314aa))) (q (q (w 0x12e420c803d070e 0x1f743128b071216 0x1924020831d0072 0x264c11f802f11ce) (w 0x239c4b0829912d2 0x2e544c289d90cf6 0x1194034857f005e 0x239c14c8968854f)) (q (w 0x1f74183c9d90cf6 0x10401782a70c4e 0x1e3a153c46500d2 0x5f62c1817d055a) (w 0x239c14c8c8d12d1 0x1a401789d90cf6 0x192034c041054e 0x1bc6604065858a)))) (q (q (q (w 0xb3c04b82ef1122 0xbc2d0846513c6 0x2b8472842a780d2 0x7a40f281f503ce) (w 0x71c4c242ad8d4a 0xa9c23286a5055a 0xa9e03480410afe 0xf541ee84491639)) (q (w 0xb3a162cb6908de 0x11944c283278626 0xbc03482a706e3 0x9cc53a406993e2) (w 0x189c53b42a795c2 0x9e613c82ba870f 0x1a9c29b84c71309 0xe9e03483a188ca))) (q (q (w 0xd9c26587a9126d 0xf4e35382ed04f2 0x19ec473828512d1 0x14f41e983e993b2) (w 0x1a4232802f074e 0x29fc76482d0874f 0x10161768b411242 0x278c33d80fb11cd)) (q (w 0x11941d38041080a 0xe9c1c3802f00d2 0x1042034c0690082 0x1c5201ac5d1006a) (w 0x11ba07dc27907a6 0x18945c443a795b2 0x10463138b2e87a7 0x105e02c80510db1)))))))) (q (q (q (q (w 0xea627881450751 0xd43238aaf1d3d 0xd622b83e10ba2 0x11e415f8b791371) (w 0x3dc5f684ff006a 0xe4c36184111eb6 0x1ea472887dd05b6 0x50c09d8e9116ee)) (q (w 0xb3c02c804b00ae 0x2a2407285b5099a 0xbb43548b611406 0x474020857f005e) (w 0xd62d0846500d2 0xd6420c84b91471 0x189416f890b160e 0xe411f87dd165e))) (q (q (w 0xc1c4ec867b12c2 0x2614034811d0082 0x11944f88b95005e 0x3be44984039806a) (w 0x1f74183c67b07d2 0x10423280390c4e 0x3b0a01ac02f006a 0x394330403980de)) (q (w 0xafc15b43e981c6 0x14f42af8b1701ee 0x16409e85330586 0xea45b08a6b03ce) (w 0x15fc4c284c71a9e 0xd435383e9023a 0xd603484650b42 0x119401a8bd30081)))) (q (q (q (w 0x6fc0de87d6806b 0x65c1728b3900d3 0xade0cb8cd504ee 0xafe01a802f044a) (w 0x2842161c4a1073d 0xa0e31182831ad6 0xbc0d88b31059d 0x182c2d142e5832e)) (q (w 0xafc17282248753 0xf0a172c035005e 0x16845e643c38d42 0x14dc29d8563085e) (w 0x6d43f244118d4e 0x64c0498f8d105a 0x6c413b80dd025e 0xbc15f8225032e))) (w 0x1ac2e5006a 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,2312447264809442618846977190068263),(2,14794586003383372562438),(5,1026919682631073927),(7,1026919682631073931),(8,1026919682631073939),(9,657604719695413264),(12,16913014967),(13,309519165923708230582120095758),(15,71335294263840300300902575),(19,1094477526137757831),(23,1581239),(24,1094495670428688586),(25,7121280982050149761170),(26,100614307520609),(28,601707171408358357520178626707),(30,18943669410329915909079727572120764447),(31,11584825526706189361181),(32,131953677353057),(35,539806843791136615894850035846),(49,1094498968963309715),(50,8892402600856377434251),(52,79171347292193),(55,8966135552649733808306),(56,106114483200145),(57,544755278406032920444406988938),(64,11621957708933065203744),(75,1094492919300546707),(86,601710798259604159010306146443),(87,1094498968963571893),(88,708167595791243854139286085654),(90,1414224295265525810),(97,1071971074416402571),(104,52174511276858908223245567086349860904),(106,67705712670180088998838368),(107,66498742218955219549765772),(108,71939720181063231424790694),(111,1013427577862815904),(115,968375087236645023),(117,72542301288757606283485216),(118,1022435325195247754),(125,76171292739732595862093958),(127,1085463728873414795),(138,117659959222411),(141,100615985512590),(145,703177750965524787600633831443),(156,1094495670428213395),(166,837756402579759239),(167,981871590655615111),(168,981886983952629915),(169,4847971317141697102244052499382289),(171,1058442681200550027),(172,4543650983795887289337504411680798),(176,68626466488985379665682959290887020570),(181,9224471048768947134642),(183,41875753063908921528313134326201008262),(184,564566249851307184059699069068),(185,2398328957001978265617),(186,15772377263),(187,8966081492959718752395),(188,19084314302511888419666334550352924327344275944697978987733018),(190,19640199526155170542073910205450928668862614593546),(191,47688366808428672603897123629693132814),(207,1085481323207377038),(212,86871083065377),(227,9224466534723959054483),(234,100616992088198),(240,194621209362531),(241,91819019944070),(242,94018043199622),(243,98416089710726),(244,124804368777350),(245,1271288134118283426971757827006145081196797986),(246,11419319741546961422224856298497859665496098856992),(247,65893320078456071998587026),(248,92918531571846),(249,95117554827398),(250,99515601338502),(257,15637995687),(259,601709891897325901003655594184),(260,91282533276818569756532750),(261,225322920576877649162462814225),(262,104576031414278396255363101),(266,95668787273862),(272,133606837543087),(274,105563720261665),(281,8597119583838905966732),(282,864770299802419233),(284,864792843079729286),(286,8966144560948835467414),(288,2150183021712667094620374800023562),(289,10994736881380184383498),(292,12802522322347705884742),(293,8966176069101918019757),(294,86871888756769),(296,1062978718233223343),(299,837765199746654346),(300,1053944579064430763),(301,1053937981860438154),(302,1053944578930204810),(303,9298212957725321977899),(311,1135026960918650973),(314,9298253519263255421103),(316,76171292595615206816759942),(318,9297861642867312123931),(319,972895730838077523),(320,9298253490675684466827),(321,626470506330030854076991406230),(322,37783396411922745173434400),(324,1059696320886729280101571313679),(326,14508844018487257410519054),(329,869295345544462493),(332,37783396411922195417620512),(339,76473450479738993235148974),(341,1950145502217715734),(342,8966203116535453663366),(347,58035191565990190222417953),(349,76171292595615206279823494),(353,1085496716705276043),(354,72846562335922667055079622),(358,72541415948638605697663088),(359,864791743568101510),(360,76473524172118255018918027),(364,8855301948225745174700),(365,5132051337498636936644635561001099),(368,8301994203254759858316),(369,11289920813158069854226),(377,837769598330101906),(378,264948488215770193770485899281),(386,517249969341432039186687935647780430217282),(387,76170370280931166528479264),(388,128150416794022560659816468),(390,103916131229862),(391,134704335896755),(393,73450176506332162984984723),(401,842273747310395526),(403,601703845939873079172994777222),(404,8043645193034236928064),(410,927784408554348599),(411,4362543159),(416,36269877760486248263516184),(417,106692168201999357554458649),(418,31738103154494604124217358),(419,12886417590),(421,11806208971939372072977),(425,842258351797813276),(430,132507124932784),(440,7084373979253879947398),(443,6899798441129537486876),(447,114859759342597481028821024),(449,19647258394225192691089440),(450,824252750724522122),(451,139104395944111),(452,279805581670185881383974608910),(459,14094090329),(460,36574175444396339576037408),(461,864778000343506977),(462,7600923336364719194145),(463,1058460275534078091),(464,14765744282),(466,1135012671898730652),(467,72846562308897770688823494),(468,9335137999664885350570),(477,309519165923762277076787503121),(478,824254949747802251),(479,932356186829086862),(480,12550856883),(481,1139531116342124698),(482,911220587444230069240163860512),(485,102816619511962),(486,864777996719628321),(488,16040878255),(489,1085481873298382987),(495,981871589849776161),(500,1126033512673271955),(505,4827792907501836426683470109032582),(509,12204144872493219720047950295313435375819575794804046967611424),(510,1085492868750647441),(514,626471111014261042484337819802),(515,1094495120404390089),(516,1085498367919333552),(517,133606635700344),(519,7708187196958688130282974519984208),(520,73450324170371587407822987),(523,8781614063215860342918),(525,7932924206644854997131),(529,1058469622188753101),(531,106394770266998495117058080),(538,75566497793053148128592076),(543,309514329630138465305336471574),(551,76171219038350535755694252),(558,1085473624679514269),(562,242),(564,91277847339953085844078623),(566,708177872841365309530366246959),(586,13023838208638473871374),(587,1026944424327389391),(593,1085492869623087313),(595,11585037196439035723823),(601,9298167940976811344081),(606,12470512451469814947858),(609,8412683687543608770707),(620,111527207249060129654824974),(622,1008924528259776662),(625,279805884750195533073965260814),(634,623987670684656130526042914847),(645,8302021236950171861131),(647,1049457474863251662),(678,1288112508703596570),(680,986376289995858059),(681,1026944424931451080),(685,1139536064883155144),(688,1026942225773822109),(690,76473524289237686672859340),(699,1135030266232520860),(708,2535581007247682056356713288040480),(719,8818327372738400362545),(720,1917155),(721,1071986469458493610),(722,1134993977985957921),(724,297137347494716228791800496162),(746,15638003880),(748,7708172341677700124820318760296474),(749,13356005721448725102666),(757,24),(764,9224444022773874532522),(768,4237577169922119083631047376055497164277121058),(771,2515288693821595256373964144181282),(782,1080994218401956012),(783,1135037413930541228),(797,1080950782457413665),(811,1094495120403849351),(820,86867928686625),(824,8966135550450710519986),(826,824246703410520199),(827,138554908508340),(833,10551803352778528759833),(843,7969961801734012715143),(844,1020099166546597742856454406176),(863,869298093987979409),(875,14351864145614343323654),(876,8781614063219014484102),(877,14499438098204019736582),(878,14647012050793696149510),(879,14315123789751604543522),(882,15089887040847405711394),(884,3514655),(885,3547451),(886,37782916774058281973399612),(888,3481873),(890,118477903405421912725274630),(892,3449113),(894,3416349),(895,3514653),(896,3547421),(901,932325396946477102),(902,3547423),(903,972895730502123655),(904,14794739135668052885538),(905,3187043),(907,3186987),(908,788217906391629963),(909,86446239585456102966550550),(911,579421832517504857890245132423),(917,3481903),(919,3547439),(920,282280554095039643588122443794),(923,1080969473349263407),(924,282276323961615250046836957202),(925,932333094467510411),(926,3383611),(927,1026919682631073959),(930,1032514839326225955247297888316),(932,1179664),(938,3547457),(940,282280555275770889639756472338),(941,711649014735487006),(942,80273610948710),(943,24181431311148993462222862),(944,15052993570294320398402),(946,3383631),(948,3481935),(949,720663361889624199),(950,282280555275775397087943393298),(952,1080944184179867760),(955,2842945),(956,2842911),(958,3514715),(960,702641815480746012),(966,80273610948728),(968,1053922586415644778),(971,16912449657),(972,3383659),(973,32644945066125572801159182),(976,309519165923712734181814820878),(977,16443400371),(979,264946674421302474197661204494),(980,16443482301),(982,37783101309053563100954672),(984,1139543212648267957),(985,1058466873409683663),(989,297140974714950986839901093940),(990,37782916774043986778587184),(991,557139818393957665187208216715),(994,623994626362167586713771794632),(997,3416445),(998,11585118278274758623261),(1002,94905289007684416478355482),(1006,16980533486),(1007,864786795631353905),(1020,11806425149670160719904),(1026,80273610948632),(1043,824256598411174023),(1048,2064508),(1056,1008859097451470879),(1059,1026919683100868776),(1060,12215107614),(1073,1008911876089978911),(1076,824241204979908742),(1077,819735405792378934),(1078,837749804301860922),(1080,864771402066083904),(1082,927821796849270862),(1083,7932924198398517723281),(1084,264946977058585754074440130586),(1085,981864992377716826),(1088,11806208973589243494429),(1089,7822338331537795268742),(1091,8892402621749313249456),(1093,1053937981860438171),(1095,6826119563872555942022),(1096,116010759078035),(1099,1135006073687965820),(1100,101716503879814),(1105,1080959577744744497),(1107,9298028305192797995054),(1109,12886392896),(1111,14631223386),(1114,182),(1117,12214345785),(1129,86868264230945),(1142,16241918016),(1160,37783211917454912755327005),(1163,1080981565830078553),(1164,869295344739156113),(1165,927820696128970767),(1166,940906973449409311594649436220),(1167,12282224791),(1172,1130537113307701449),(1179,1099011913835569335),(1187,1076485117055426698),(1196,12886417581),(1206,27808651491857247890653210),(1214,12322934001327489499206),(1215,100954161383896490955063366),(1216,125359158403281),(1217,1071970524325290126),(1218,214),(1219,118761685925959),(1220,1080943082252017745),(1221,1589797059895312398),(1222,3383583),(1223,2629919),(1226,16309379279),(1227,1292568831210160160),(1229,10551947470165694996502),(1231,1099011914909573335),(1232,1835104),(1233,6420237140058287759494),(1234,1058459725644046478),(1235,1292568830941724704),(1236,123159866671313),(1237,3383599),(1239,1966192),(1241,932341341543014539),(1243,8966104026349407748235),(1244,1294366),(1245,8965959893570152480902),(1246,15033376864),(1248,109411771653769707727052827),(1249,100615380738099),(1250,128655075254378),(1251,75566276454642258394980506),(1252,71939498959767378251604110),(1253,15704465514),(1254,13825917006),(1255,1026937277300465809),(1256,11806425149669892284448),(1257,8855419025868775497821),(1258,7084373982004269875350),(1259,14206428078128464511811598),(1260,1523770),(1262,85222285762590),(1263,864744459064320017),(1265,1753209),(1266,10551947470165694996494),(1267,86441775180659589822799886),(1268,11142315338119512449038),(1269,1008911880251637793),(1270,1094477525801844870),(1271,1013406134097330321),(1272,14630723674),(1273,968374535870169230),(1275,11806479192865622130736),(1278,13423141001),(1279,118211527385238),(1280,8892357580805304279174),(1281,1099011914909311159),(1282,1126033512673812693),(1284,1445688469694529562),(1285,309514328670813196232205615135),(1287,8154325639884241059904),(1289,1445681871819423758),(1291,14508844000472858901004302),(1292,19647258394216945615552526),(1296,76168193357941247314985006),(1297,3514721),(1298,2892097),(1299,309514329630138468605683433504),(1302,1085491219751575712),(1304,9224457533571481575594),(1305,3121473),(1306,3383643),(1309,3416379),(1310,2580767),(1311,3121499),(1312,1134987379708313724),(1313,1008886590141939808),(1316,1139536065151606984),(1318,29319845722916825407553568),(1319,9335178527110843547804),(1320,1414228693312036890),(1322,87421711687819),(1324,9335079442422691348680),(1326,14315123807345938333762),(1327,1058463574068936843),(1328,10603913246),(1329,1126033512875180210),(1330,9224214307851964899467),(1331,264946673646399610962649014289),(1333,137455262802130),(1334,788217356300238987),(1335,932341340804694166),(1336,15033876576),(1340,19647258394225192422604814),(1341,986406526632845459),(1342,76171219038350531997565096),(1344,3416411),(1345,7895918079570966880271),(1346,24181431311140196295327758),(1347,9298253512116429856951),(1348,1126033512673747122),(1349,2398346971400487747601),(1350,9224362949183415115915),(1351,1134992872366907451),(1352,837755299443515453),(1353,19647110820264355939139598),(1354,972895731307430035),(1356,837756402579324955),(1358,8892402621749917253808),(1359,594283158208368342341235376270),(1360,3481969),(1361,1135030266030686301),(1362,9224444022772263788717),(1363,1135039063399211180),(1364,589330188904001239532652576906),(1365,623994626362167563072124059817),(1366,75566497788544600430035082),(1368,12322861933837510909966),(1369,37783211921949166198521888),(1372,1126002723596443802),(1373,19647258443769736931311642),(1374,23879015370781403396653070),(1375,15772278971),(1376,63144820767615710193695396619493015584),(1377,19647258394225192691040270),(1380,1053944579265749130),(1381,1080977169931051089),(1382,32340979549720044529565710),(1383,1418669620776599584),(1384,1008923428546789520),(1387,837765196256469035),(1388,1085492868750647503),(1389,8043483046404751335483),(1390,309519165923766777377276010522),(1391,932333094467453063),(1393,1008906378532102201),(1394,842273745699758127),(1395,8264789916147932979215),(1396,8264852992934283698191),(1397,788217906391629969),(1398,3481963),(1399,118761685573767),(1400,160950340765492773027376709649),(1401,109411771653779054783848495),(1402,3416427),(1403,72846045714492564115300508),(1405,1085491220020134095),(1406,68009751991583458383241356),(1407,1080943079768596527),(1408,14020088508102268911676),(1409,68917073721256414755258518),(1410,968389382431228047),(1411,968389382431228038),(1412,1013428127551529110),(1413,68917073721254765286482070),(1414,1094495120404332698),(1415,13577366650333239574576),(1416,8412728729038447386839),(1417,7084252354570109820987),(1418,118211594215559),(1419,8412710711340798935190),(1422,8892402629996992659656),(1423,1103507267595632840),(1424,1026944424662982860),(1425,7084401006900703273116),(1426,968389382498336903),(1427,100615380688935),(1430,1026942225236975816),(1431,824256600021844102),(1432,6752292045284460093574),(1433,106115020226720),(1435,104576031414278396255133725),(1437,1094477526070509718),(1439,8966176068551893532811),(1440,1094477526070542490),(1442,123709823721632),(1443,9335137998015148269772),(1444,1013397337668722827),(1445,9039899997201130422428),(1446,837748702038147105),(1447,1094495120471548054),(1448,104577987070891935062900751),(1449,1094498968963555482),(1450,8855450584058294812829),(1451,118211594494102),(1452,8781519470030828453931),(1453,981870487519322139),(1456,1094498968359362743),(1457,27808651491856696322809878),(1458,1292566082363932698),(1459,15975443353523779272733),(1462,9224358428539813773471),(1464,539806844639790440920661590166),(1465,623994626362167588914137374928),(1466,32342381650910976496230442),(1468,29319698112917294823981078),(1469,29319698112917294823981070),(1470,1292583126337929242),(1472,16309403835),(1474,16309379247),(1475,12987070831177367224352),(1476,1071971074416271499),(1477,1562802403186245664),(1478,29319845736440270149648410),(1480,986376289995956366),(1481,29319698112943136233275424),(1482,1425454),(1483,869290946088542269),(1484,747805852612901954708832616486),(1486,16309403883),(1487,932332544376094859),(1488,123315045737123898500644930),(1491,118761685926023),(1492,4612172457219889520669),(1493,972895731106562248),(1494,9298262511618834710702),(1495,828762948696916136),(1496,1562802403186180128),(1497,240188176272891670370858786847),(1498,130307229155533),(1499,16779190507),(1501,37783212016548400826384464),(1505,1855536378965262368),(1506,16779141327),(1507,94904624852840169098043423),(1508,12765561280205473407007),(1509,8265109735504090824902),(1510,9298285046662287753426),(1512,1013428677173059743),(1513,16309428459),(1515,8892393622247982104776),(1516,8302003224201265791176),(1517,619041959436878880848242917580),(1520,87971601760395),(1521,10551893412126692425745),(1524,1022417731398590602),(1526,119861331779735),(1527,1126033504149856307),(1528,123708816728209),(1529,1053937981860438159),(1530,1441249191900184608),(1531,2312442300053332916468614301057042),(1533,8458383848191200402402953375744026),(1536,981886983818403975),(1537,34155069322960886986653713),(1538,1094475876803010707),(1542,106113609998385),(1543,1932094823784398874),(1544,309519165923766794971811274812),(1545,27808651527870649867649046),(1546,940907276419107786865001332785),(1547,60147454136610015368790030),(1548,1292568831210225696),(1549,19647258430245742634549270),(1551,5132068672590077647826769537515724),(1552,720663361621205127),(1557,111225787599529900205940815),(1560,118761685434451),(1561,86441553765684209432911889),(1562,34155991687204313848217632),(1567,75566645439072129009819853),(1568,1932097572630626384),(1569,1139536064882999453),(1570,15034163405),(1572,1126033512672960563),(1573,104580053358429769665429575),(1576,1085498367919333575),(1577,1139544311555875029),(1578,1139544311555596466),(1579,1085473625417687185),(1582,37783211944482009621430304),(1583,37783396411922745173442592),(1585,138554908508349),(1586,9335137998014275797193),(1587,29319845686869884500394006),(1589,9224218816400803995787),(1591,8892357587952868188320),(1595,1094477526137757862),(1596,2434178864865468816020628893401122),(1597,1589839395187032124),(1600,11806479192865622130720),(1601,11806479192865622065184),(1604,15973834939),(1605,309514329630174497402702397472),(1606,16980517099),(1607,240188176272918691969226989599),(1608,1126031863943119022),(1609,1445708812606111776),(1610,9335178535360200933549),(1612,1126030213669077197),(1614,626471413208890032881357258924),(1615,9224466514930870706330),(1618,8965959894120512471208),(1622,1103511116020621519),(1623,9224218816399394660499),(1626,8265136760399987286172),(1627,123616834470152191827386402),(1629,282280554205729115229634494482),(1632,1094493471136735379),(1633,76171219038350535755956427),(1634,1094493471136465043),(1635,71939720325199862125109398),(1638,1562766114872803342),(1641,75566829690313690879967366),(1642,824246703410593939),(1645,8966104026902922125513),(1649,227808473021290068920909422617),(1651,12765561280206010277917),(1652,116009685147786),(1653,968361341394993287),(1654,972895730904776839),(1655,1711489362825216060),(1656,940931148534689183821508083744),(1657,4612122915974116933661),(1658,11806208973588706623517),(1659,94018647244934),(1660,14020088505352482938909),(1662,71939498950755776856178823),(1663,309517654212968340240143351840),(1664,9224430485583491711115),(1665,309519165923712737481087778833),(1666,4464548965583463874585),(1667,1445681871819456526),(1668,117269494144196338226946082),(1669,37781330205425513064038426),(1670,1026944424931295389),(1671,8412728726288929980573),(1672,11806208973589042167833),(1676,1085463728873414798),(1677,309514329630133965006056054801),(1678,8892402596458196713614),(1679,282280555164959807612756787240),(1680,71939720181062681064751242),(1681,1139544862318485724),(1682,1013397337870123150),(1683,29319845736440270149992480),(1684,6899902026121131114550),(1685,8633941019891523215498),(1688,1094478076094660755),(1690,94905289007702009469853725),(1692,7933036814230610911367),(1693,8781618567368733237383),(1694,9335079442422691332250),(1696,972895730300936330),(1699,19647258443765338347929626),(1700,98416425255046),(1701,75566829861463123251609746),(1702,71939720181062681064857742),(1703,1094498968963571890),(1704,8818512056613516525702),(1705,8781438389294415822982),(1706,8043748777478558138458),(1707,981838051121045537),(1708,32340979549718945017839630),(1709,968391031765778567),(1710,968376734960574611),(1711,968361341193633816),(1713,1914088672081821738),(1717,128107534688406),(1720,8744666513181148037259),(1722,995413729444282515),(1725,6789226074074862731402),(1726,9298244509316563935374),(1728,68917073748281311054004381),(1729,9335178522163913654445),(1731,119311374540934),(1732,720663362090942603),(1733,14362869824),(1734,927828394320977935),(1735,13825065015),(1737,16107618416),(1738,8264843975289668640829),(1739,1013423729169260689),(1740,842261101920100502),(1745,138550679928935),(1746,16912924796),(1750,986391134678106271),(1751,788217906391597191),(1752,1562793056464879630),(1753,8781582520977380950155),(1754,71939498793112749145948328),(1757,995415378779332754),(1758,9298285046662287532210),(1761,7084391984856363483200),(1762,1126002723596443818),(1765,990912328102273178),(1766,833262149740863630),(1768,1099011915781652655),(1776,12322906976431257542726),(1777,968361891486474387),(1778,8301958174457740894356),(1779,8966086007002491936902),(1781,968370137823658119),(1782,7932924197847889428614),(1783,968374537145409671),(1784,7932924197847889485967),(1786,7969961801183921356935),(1789,16175194339),(1790,76170628652458287555674268),(1793,9335178504020361101482),(1794,1135028616763613340),(1798,711604477467279377),(1799,1026944424327389329),(1800,7490215850328657715346),(1802,711635268088307742),(1804,12987016787981905813536),(1806,13577348635934797389872),(1808,8892393607402695819432),(1809,1490968),(1810,8892357587952868196564),(1811,12765628834750780792858),(1812,1139548160517415093),(1815,968389382431170695),(1818,7305734908138730094727),(1820,1080981022584717456),(1821,16980467887),(1822,8892199937224012447774),(1823,8965959893568541810823),(1824,10604191774),(1825,1071984816164249742),(1826,7932942225441410891910),(1828,8412728725739174199456),(1829,12987016787981637378080),(1830,5132068671078256096845052765372572),(1831,16779190447),(1832,9298285046662287491250),(1837,9298086833846011830353),(1838,71939831077705953421156518),(1840,37782916841612276182507549),(1841,981899631557959818),(1842,619041959399958371103059591372),(1843,7969961827025531617414),(1845,824246703410618515),(1846,7084252339176946802713),(1847,8781442908837834277003),(1849,788217906391654539),(1851,71937838563618769689755786),(1852,8265069165717538734161),(1854,98967590600824),(1859,12765628834200420999194),(1860,13355924648408021327914),(1861,67706930173310499835478155),(1864,1094478076094898346),(1866,9335178533709792370861),(1868,9335178530961349107900),(1869,8412728729038313152669),(1870,963879732268687506),(1872,124806650757288),(1873,8412557571359201657000),(1875,981870489063325789),(1876,16778911919),(1879,1012654900665982928595003260938),(1881,15680295474736128458800),(1885,9224466535821457399986),(1886,8154424767462272884882),(1891,1139513522210095258),(1894,19647258430254539801411598),(1895,98967590600728),(1896,1053941280395296874),(1897,2292167328366708793777896890294289),(1898,1026919682631098536),(1900,927840490828922958),(1902,11806713413031996907576),(1903,86446239585456102966550542),(1904,1866207010990629628061817726304287),(1906,38884340828257813667862648739894386702),(1908,8265123242997524987979),(1911,981870484633411611),(1912,264946977058585753522872246294),(1914,80273610948663),(1915,16175194158),(1917,981883686357368922),(1919,1013428677307007121),(1921,711654509138894875),(1922,6862891406993494630427),(1923,1008885483583037465),(1924,225322920576877649162462814222),(1925,8412728726285708402833),(1926,75566829861467523177136274),(1929,8412728728488490205391),(1930,12765583798204147130397),(1934,15975236169797300600849),(1935,195614173465484308626752667679),(1937,72846488431829688939323532),(1938,14020088509750865256508),(1939,9335178534809304211644),(1941,9335079445721628868768),(1942,1292559484488859662),(1943,69292378575947752997978706248991203359),(1946,63145348290970494991996903881989120026),(1947,9224444022772263690413),(1949,12322785372643845857297),(1950,1139544311555612853),(1951,13577348635934797013040),(1952,86441553765684210439553055),(1953,8458383848191200402402401539301402),(1956,11142306355109513519118),(1958,623997344747949569275357003930),(1959,5821670599716483247289810708561946),(1962,264946674421302474197661204497),(1963,10551893420373096783894),(1964,9335124487214856773802),(1965,564566551012904980684949651611),(1966,23878683284360327426474001),(1967,828762946549137542),(1968,7600923328665922953231),(1970,264946674384368444856428871694),(1972,596759038729692493554572984464),(1974,792357796324418850233786949664),(1976,279803768724178326555694850080),(1977,75566276283484032883556506),(1978,32342344752912630030786589),(1979,8043708243427744768027),(1981,12215091228),(1982,1914091971288039472),(1983,619043469929976010495881199750),(1985,8080601748622762098766),(1987,264946673867810079443064709137),(1988,1053944579064004651),(1989,113263121064075),(1991,8855491110951476633678),(1992,106394327103728035731988512),(1995,1080962878159519856),(1999,12359732910583863271455),(2004,1026919682966642856),(2005,1049464069583937707),(2016,9224466535821725835442),(2020,8855491099955487432747),(2024,8855364976073895190575),(2027,12483739706),(2029,15200680128819680215100),(2036,1687630),(2037,14362984526),(2040,102261091672122),(2042,12987435648586110173216),(2044,1572928),(2048,86444025683444278969622560),(2050,10551749296938616537105),(2058,1785946),(2059,12987588805058301231136),(2063,1080949679992872993),(2064,940910601039015841510602686524),(2065,264946977058585738679398121486),(2070,71938761044935443884327032),(2075,8965959893569615552647),(2080,7933045820878902190230),(2082,9298285046662287794386),(2088,98968060395688)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2542921 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x6c642d81ab11c9 0x1e9a023c04702ed 0x3e24489891b090a 0x1f74646862512de) (w 0x11c46a81ed12f2 0x1fec15784650c92 0x256c47f80410c62 0x22943c68939056e)) (q (w 0x11e017803511de 0x1e3402380870235 0xd43c683bd006a 0xbbc4478c04808f) (w 0xdc4023810308ca 0x11e0178047001a 0x8f207dc40501f5 0x25742328985021a))) (q (q (w 0x210a023c035008e 0x18941ca89131eea 0xbb43ee896f06ce 0x1e343548279167e) (w 0x25e421683a88237 0xa340f6896f046e 0x18c403c82af14ce 0x4a40d5895b11fe)) (q (w 0x25e20bbc62510ca 0xfac2a183e118a6 0x11d41fd85a10842 0x128404582c308e6) (w 0x257431281770ff6 0x24e432488650356 0xbec68f417791aa 0x2f1c29582690552)))) (q (q (q (w 0x3e2420c89e906ae 0x2354094895b12de 0x3cba0dac8a5010a 0x2af2134ca3b06ea) (w 0x9a420542778826 0x1cac0da86230d4a 0x1c143848a3b1502 0x23540bb89131e82)) (q (w 0x24e44c286850236 0x6ac4b38041063a 0xbc477804710ca 0x192401a88a50f1a) (w 0x47c55e411b88ca 0x10444eb88430b82 0x3e244898b53010a 0x10bc21580f70b42))) (q (q (w 0x131c586823d0826 0x259c452895d130a 0x119408d80fb11aa 0x11c43281ab0082) (w 0xd43c6802f11de 0x6ac04e83fa81f7 0x1fea08dc64910ca 0x1c3411b8be301fe)) (q (w 0x389c20c877f12da 0x1e1421341778252 0x1a94129826901fe 0x46c489817712de) (w 0x24e42a184f5130a 0x25e41ba88650356 0x23bc46a86270fba 0x3fe0208035005e))))) (q (q (q (q (w 0xb042d080af1cf9 0x261458680ad085e 0x194232822101fe 0x1043c680fb0c4e) (w 0x754056c047006a 0x3fe083823c81f7 0x1d0c1da89c306a9 0x13d4493411b8ea6)) (q (w 0x88419387dd11aa 0x11c43281ab08ca 0x34017803511de 0x10407d8627015a) (w 0x2b60e28192808f 0x348207dca87004d 0x5de10980a30c5a 0xb120dac02b0a09))) (q (q (w 0x5145cf41d58c4a 0x18b40528d528443 0x5ae336816a84a7 0xade28d8bed1799) (w 0x2c0a15fc2e70ce1 0xb1624884970982 0xb9617784c90cc1 0x2334548833f03d5)) (q (w 0x221447d881912c2 0xbee6e6834c83d7 0xc9e58484c31605 0x330a1b8c4250a65) (w 0x18fa1d4c7c50b62 0x190a1dec5b10b66 0xac450943fb8c3e 0xdc421a440593a2)))) (q (q (q (w 0xbb40a18a6486e3 0x1074590440b9c8a 0x2c743068b208823 0x10763148afb0a3a) (w 0x12742488565092d 0x14744ae83e0884b 0x2c8466d83e08867 0x10d635384c714d6)) (q (w 0x22a421dc4871a05 0x22f445688b70fc2 0x6cc3eb44419172 0x115e0858c208887) (w 0x116e0d781b90fb1 0x1ffa230c1051989 0x6e440e44438886 0x7cc0b7446b8fee))) (q (q (w 0x122615e87ac82df 0x2c020b7c1e902dd 0x6e4009448b8702 0x235a24dc8050923) (w 0x20ac46788d10916 0x1384275865e8917 0x12ee0858696896f 0xf8225fc3ff0a01)) (q (w 0x36c07944c392ae 0x3ce0a18b4881b7 0x652266c4e11755 0x3e2c0aa44cf8142) (w 0x140c28284c909a3 0x16640e281891c0a 0x35d20c4c6a90d3a 0x137e6fe8155020a)))))) (q (q (q (q (q (w 0xdd445187ad1f2d 0x1e4452084a90956 0x7c46a981f503e6 0x42c0c6888310da) (w 0x94441418d88f2 0x27fc28281930953 0x137c2b3812f031a 0x636226858f0a7a)) (q (w 0x106411f837512d9 0x1fd43f587fd0fc6 0xa745ca82af0fce 0x116c22144ef8546) (w 0x13d61588d928887 0x13de151829d172a 0x146640481af1055 0x3814291c4cd1bf9))) (q (q (w 0x1b4c0c6852f8262 0x163c35486a50d3a 0xd241e3418d8312 0x42c0f881f510e2) (w 0x14121a4c193021a 0xd244ee89ff0952 0x137c2b3812f02ce 0x4be226858f02f6)) (q (w 0xd264b7891b1ab1 0x22dc3f0807d1ab1 0xd261a4867f115a 0xf1e7bd837d1b49) (w 0x245449d825f1ea9 0x389a254c9710ffa 0x2b7442142498492 0x137e4b7897912e6)))) (q (q (q (w 0x22dc4148add1171 0x389c49d4535917a 0x14d22a2c971122a 0x4ba26fc4df0cfe) (w 0x1aa434e818d0a5e 0x21aa097c1890b1e 0x37d443441899dea 0x12da0c6c10d1982)) (q (w 0x22d2297cd4903d2 0x17520c6c12f031a 0xef45b98e051c86 0x1a742c786a50da6) (w 0x16c6b882588a6b 0xd2415184ef0c86 0x14f45478535172a 0x1aa4352869d0da6))) (q (q (w 0x9663548fd70b1e 0x2d213ec27d1275 0x2d618d805d05be 0x15ec0788455088e) (w 0x1d405a40f1801a 0x3c41ed84ed0862 0x2d672182c1001e 0x172078c4470861)) (q (w 0x2d416b827b04e2 0x1aec2fd8643045a 0x1d2c3a6873d0f96 0x9f455983b50cc6) (w 0x2dcc078853d151e 0x22ec12c8fd7077a 0x163c0cb86a50da6 0xd1c354869d074a))))) (q (q (q (q (w 0x2e5413d829c816b 0x13bc22a834900ea 0x14f41ab823700ba 0x3dea03aca8f01e2) (w 0x1cf403a88af024a 0x1d654783b50e96 0x235c41583bb11a1 0x1d446288cf0fc6)) (q (w 0x62c45588bb016a 0x1a9434e86d3021a 0x72c0cb8b490d52 0x1a7470280071cce) (w 0x2d6567835680eb 0x632078c91d1265 0x3814291812f00ea 0x8fc3af40758d3a))) (q (q (w 0x149c078418b8832 0x1f2c5408545031b 0x8b608688b48397 0x1d40e28259831e) (w 0x2ed458e4075825e 0x1404097c4e10af6 0x1b4c1de869d1c0a 0x381401483f084e3)) (q (w 0x9c62c7869d04e2 0x1a74702812f0a05 0x163c13886d3077a 0x350457783f0825f) (w 0x381435286d31a42 0x137a138c6a90d3a 0x9c45ca88491dde 0x1d4352869d0a7a)))) (q (q (q (w 0x86c3884271825e 0xdfc13185ad0ede 0x1ae426b84bd1906 0x77c2a2827b876a) (w 0x1d2c1aa835701a6 0x28ec54087cb0396 0x3bbc76f8705131a 0x3f5c3248a8f1092)) (q (w 0x77e34e86a50d52 0x8601280210a09 0x77c45581d30152 0x13c47eb827100ee) (w 0x65c03a86a90a7a 0x3d044864025825e 0x1d2c11f898d1266 0x3982054c3b71a16))) (q (q (w 0x236c478812f8bfa 0x23ac41688df11d2 0x20cc713883c83bf 0x2a041ab837d105e) (w 0x3bbc38d87051476 0x2094097886084e3 0xb5e42a885110be 0xd540ee80d304f5)) (q (w 0x28ec54783570396 0x1c144c6874b0f96 0xb5c7778edf0637 0x8dc3df857a868f) (w 0xfc408885048693 0x1c03a869d1c0a 0x2b6a012c025001a 0x44654081cb0a4e))))))) (q (q (q (q (q (q (w 0x1cf43be87c90319 0x13841a483570e86 0x80c198418d8972 0x80e28185050caa) (w 0x1e4443a8ef110f5 0xd2607b810f0eb6 0x21a432a8aef0661 0x330435283490a06)) (q (w 0x1f24678884c8693 0x1dfc51a802f0eaa 0x21947818e2706fa 0x2154428885f104a) (w 0x2a3c56043a58d4a 0x26343a587050f96 0x8fc0bc89328777 0x17520bcceef172a))) (q (q (w 0x28ec3e5817900ca 0x1c6c13887050dfa 0x192410180f7074a 0xc74352869d0da6) (w 0x5e631881970692 0x25c448a8ef11275 0x80c0bc80f710ce 0x1a9436983bd16e6)) (q (w 0x942c7869d1c0a 0x5e629e8075032e 0x1c6c07b818d0a05 0x2a3c1a380770636) (w 0x1a74324853d09e2 0x1a9416b8eef0d52 0x63401781de831b 0x65c1a486a50d3a)))) (q (q (q (w 0x3dc733418d8a7a 0x245449d841916c6 0x5e40c6886712e2 0x1a9429e8349000e) (w 0x65c34e8e0500ea 0x15341014179804a 0x1b4c5b986a91096 0x163c0cb86a50d3a)) (q (w 0x22fa0c6c6a91196 0x1f240c6848b005e 0x2cdc3bf8a350e1a 0x2304467882b0242) (w 0x940bc884b118a 0x1d435486a50a7a 0x4bc40840258d3a 0x66431d881b101a))) (q (q (w 0x94291412f85ae 0x2132012c69d1c0a 0x217c43087db0876 0x3bc44a9417990a2) (w 0x25ba0c6c92f1212 0x3f440b42718cfe 0xcdc1da43499166 0x149a19bc3750882)) (q (w 0x300c3fe43a58252 0x1ff2218c197039e 0x11e4707845f00f6 0x1dec3b484310b32) (w 0x25d420c81290a52 0x219c4b889151276 0x1de41d2443192be 0x26e480a84419336))))) (q (q (q (q (w 0x35ac28080f70972 0xef45b98d0d0806 0x100e29e81970b1e 0x106403d8db11c4d) (w 0x216c4a987f10252 0x128c257892f1212 0x100c2cc445f88f2 0x100e2b3853d08be)) (q (w 0x254c3f8843b11c9 0x137e68784c31212 0x203415e833f0f79 0x243c3f3891311b6) (w 0xdd430044ed9f1e 0x2544474896f12d6 0x10643e5874b1112 0x2d8c382898d079e))) (q (q (w 0x2c021e7c99b0882 0x1fd43fb87e506ea 0x28d438687c917c6 0x140c25c83a50efe) (w 0xf3e09483cf01ee 0x1fac49a843b11bd 0xf3e27683cf1266 0x73c0bc84df07ea)) (q (w 0x14f40cb858f03a2 0x94201856b0ace 0x1b4c34e86a500ea 0x5e4706884c89bf) (w 0x216c70787db005e 0x1d220bcc5670d4a 0x1dfc386818700f6 0xf3c1ef8129074a)))) (q (q (q (w 0x3dc01784ed0972 0xfd41ff89ff0a02 0x3f6a1e7c6a5096a 0x389c4728a3506ea) (w 0x254c4ab8129005e 0xf3c707892f1212 0x14f426f859902f2 0x100c45a856b0ace)) (q (w 0x1a743528075004a 0x14f420184310da6 0x1d4352869d0da6 0x1aa44ec80250ace) (w 0xdd46828912804b 0x1d648288db101a 0x29c20bcc0250a7a 0x320c3a98a23084e))) (q (q (w 0xa8c3a2874c879f 0xdd445d83cf076a 0xdd468243cf9156 0x23a44b7881b07bf) (w 0x43410144279286 0x1a7436983cf0863 0x1d5464188aa879f 0x12d620c85250efe)) (q (w 0x23a43fa8485144d 0x841f844df9286 0x13b608689f30a0a 0x22bc277c4b509bd) (w 0xef41e78b728a47 0x70435286d30a7a 0x1a7401285770386 0x2b4425943cf832e)))))) (q (q (q (q (q (w 0x15dc0e083cf0967 0x190a1e7c69d004a 0x1dfc2fd87551dba 0xdd436985250dda) (w 0x28d45a884628a6b 0x30544fb45458eca 0xdd4369874b0f92 0x12e44c385448a9b)) (q (w 0x106445d85350a9a 0x14d621388ab115e 0xf3c29e843102f2 0x1a9436983bd16e6) (w 0x78a2a6c0250d3a 0x13b4198813115de 0x19fc3f04555821a 0x1cbc4f4807d1236))) (q (q (w 0x157e20c85250efe 0x22ba138c271116d 0x157e4e682710abe 0x14f4218850f0972) (w 0xa8c1648b950d4a 0x153422e861f0c86 0x2dcc1e780250aee 0x1a9434e86d3077a)) (q (w 0x1a9429a80748a9b 0x117416a83fa80eb 0xfec218807487f7 0x14f41de8b730a9a) (w 0x942bb86a50da6 0x14ba03ac3cf0d3a 0x138452a8503020a 0x1d4226857315a2)))) (q (q (q (w 0x942bb83cf0976 0x312c6f040758d3a 0xf3e20c8765146a 0x1612218c1970b09) (w 0x14be4a588f1037e 0x3da415184a9114d 0x10c4297845d0c3e 0x1ff472d83cf0f06)) (q (w 0x18c42bb86d30a7a 0x24ec48a89711296 0x12ec2308a408863 0x10c40e0852f94aa) (w 0x15dc35486a500ea 0x75c03ac69d004a 0x12e428741d7804a 0x240c29e84410863))) (q (q (w 0x3f401788ac8a6b 0x1d4428880d0a6a 0x1a7436983bd16e6 0x338c42b45358d4a) (w 0x22c44a188131dd2 0x10645e488488a9b 0x217c61987f48acb 0x1e0c3868a350aca)) (q (w 0x22bc2a68ff50f1e 0x75c29a802f0a9b 0x12cc03a853d032e 0x75e352869d004a) (w 0x114c32182a30a45 0x143c25c84e10ae6 0xef45b9853d139a 0x148e4f586d30966))))) (q (q (q (q (w 0x213443283df1001 0xa1446f43df90ae 0xa16778892b1272 0x109c10180f707be) (w 0x148c0bc89eb0d4a 0xef45b980750a7a 0x1a7436980250966 0xbd43f345238d4a)) (q (w 0x2414428890d1206 0x3bec11f8f0885eb 0xb4c1518e3d1da2 0x2e542a682f48a6b) (w 0x215a2a6c2a30592 0x6a60d488131e0e 0x6a429a82930a99 0x190c1648b951b1a))) (q (q (w 0x75c291845d0c3e 0x12cc03a85770a7a 0x1a9434e86d3004a 0x1ec7cf8ab083af) (w 0x245449d87fd0832 0x75c4a5886712e2 0x94352869d0a7a 0x12d445741d780ea)) (q (w 0x114c32182a304e2 0x143c25c84e10ae6 0x2dcc01289cd0a7a 0x1a9434e86d3077a) (w 0x12d626685728593 0xb24256c44d095a 0xb26012869d03ae 0x22aa1cec39d1209)))) (q (q (q (w 0x23a2287ca710356 0x237a291c9430356 0x143c42445358356 0xb2601280750592) (w 0xf7a124c1290491 0x3dc14243df8a7a 0x5e43528203084e 0x1b4c1de8b730a7a)) (q (w 0xb241ef86a50d3a 0x218a0bcc02500ea 0x941ef8179044a 0x9434e84ad00ea) (w 0x12dc441417983ae 0x3c2048847089a 0xfec008800b1d42 0x2ccc30f844f0462))) (q (q (w 0x1c462b81cd06ba 0x1a9434e86d305aa 0x15cc16588868023 0x16142708b9508f2) (w 0x1c343c185031e82 0x2d8c3bf8a3501ee 0x23c420c81ab1792 0x219c4b889151276)) (q (w 0x75c00881791296 0x1a94369853d00ea 0x1d634e80250aee 0x1f4c3aa83350769) (w 0x236c45683752042 0x1fb473c8d0282f3 0x2f0a0ebc8e1128a 0x75c5658203879e)))))))) (q (q (q (q (q (q (q (w 0x1fd415e84de8463 0x8c611888e912d6 0x24d446f8acb1a05 0x8c449589330fd6) (w 0x38641e787828463 0x1dc452187910906 0x70452a84bb10f6 0x1f9a0bcc1790462)) (q (w 0x8c648288db037e 0x1fb41ba8e790911 0xa1647089451286 0xdd40df8b010fed) (w 0x4c438c87de8593 0xb244758871161e 0xb260cb87ab0f92 0xcd63f581bf11bd))) (q (q (w 0x65c25d83cf0591 0x23a40df87f48593 0xa1456583350592 0xf3c7ed42318462) (w 0x1e4424183750593 0x21ec3b888711486 0x12ec1188a5510ea 0xf542aa4231832e)) (q (w 0x140c27086550ae6 0x11841188179021a 0x1d42bb86a50a7a 0x1cc20bcc0250d3a) (w 0xbe418f8231819a 0x266c1aa821b056a 0x1c343758c83076a 0xdd481087d30eaa)))) (q (q (q (w 0x243c48188db0252 0x2c0219ac851120e 0x215c1ba8bc9147e 0x251449589431dd2) (w 0x3204475435d91c2 0x2f243bf831f0eaa 0x120c43088b91de2 0xc7e45784190406)) (q (w 0x3dc1fdc77d0235 0x4a47788bc906ea 0x80c241886111d6 0xdd463d44098832) (w 0x24d446f8e190bfa 0x72a18fc31f0812 0x319c3c280f71862 0x4a41ba84831c32))) (q (q (w 0x217c49988e912d6 0x1a743248335063e 0xb220e5c6a506ba 0x6ac43082c98906) (w 0x16e42d4431f86ea 0x98c10e83f906f2 0x30ac2ef840f1602 0x2bb43c187c9161e)) (q (w 0x1dec51a82491542 0x21bc5e484830bfa 0x106418f884d11d6 0x92629a8854843b) (w 0x87418fc52310bd 0xd740e5839d0492 0x1d4352853d02f2 0x14bc4334179804a))))) (q (q (q (q (w 0x65c0df81ab0ffa 0x25d447884830406 0x252c4b889151276 0x15dc352853d02f2) (w 0x5e603a869d004a 0x2e5403b8fd10f41 0x295438c8d891596 0x243448788750262)) (q (w 0x1dc00d41cb920a 0x36243f6801b972a 0x290c0988a550e32 0x2b2a10ec9451286) (w 0x22ba166c483059a 0x82219ac203005e 0x2e5403b810d0566 0x1c646c4818f0fea))) (q (q (w 0x25ac3c8813114aa 0x16143c7872f066a 0x12ec0e5821d059a 0x82635284610386) (w 0x140c51a84b90749 0x10fc2c280f70f06 0xa4c48c8ed887f3 0x1c40e68d8f115a)) (q (w 0x214448183f91596 0x2d645ca4071920a 0x27947a085df00ee 0x300c3868aed0fda) (w 0x2f24094877f0ef6 0x250c77488570bfa 0x302149c9451256 0x1dc5ca8455058e)))) (q (q (q (w 0x13844f28f410ae6 0x3dc3bf85030e1a 0x21840e68ef11792 0x106423c84831596) (w 0x7362bb853d0406 0x73449a84830669 0x120c1fc41cd8a7a 0x73442f893312d6)) (q (w 0x14f410480710526 0x1a742bb86a50da6 0x118425d81ca80e3 0x69440641cb8d4a) (w 0x65c48281cb10a2 0x1fdc0dd881c8397 0x2c020e6c77114aa 0x1eac3e48637181a))) (q (q (w 0x6c3f542098bfa 0x4c452a8d890e32 0x12ec10483cf10f6 0x1fd40dd881a8037) (w 0x73400d879114aa 0x118425d821d059a 0x2e5200dc6a5032e 0x2bcc5808e79172e)) (q (w 0x28d457687c90412 0x215c2fe8bc90ef6 0x251449589431dd2 0x21840d2881c8377) (w 0x120c1e78208839b 0x20420e6c197039a 0x7360e68855034a 0x73442f81a51035)))))) (q (q (q (q (q (w 0x65c0e5801b0376 0x15dc352853d00e2 0xacc254401b8d3a 0x29546c487fd1442) (w 0x1a7423084bb1482 0x208a038c6a90d4a 0x1c443381cb834a 0x25d42418203032e)) (q (w 0x252c4b889151276 0x14f403a81790036 0x1a7401285770d4a 0x295425d886c8037) (w 0x6fc10140718382 0x11840384075890a 0x10c429240718d52 0x80c23c8b730832))) (q (q (w 0x1f8c038884b0356 0x2304467857700ea 0x14f401288c7118a 0x1a9434e86d31196) (w 0x160a0bcc6a90036 0x5e451a87831fe2 0x1f8c038884b0356 0x230435288cf00ea)) (q (w 0x1aa429e88c7118a 0x1a7401285770036 0x1c600d86a9117e 0x1f8c2428b4d0405) (w 0x15dc29e80710022 0x1a9446788c1118a 0x1a7400d8025118e 0xec445f40718d52)))) (q (q (q (w 0x1f241048b0f1602 0x80c1e781970f56 0x235c03888d10906 0x231c46288c1119e) (w 0x1a7429e80250036 0x176200dc6a90d4a 0x1d2c3a68a350f96 0xcfc7bb80b51902)) (q (w 0xdd4489880d1a1a 0x242448188db0a3a 0x14f4482890d122a 0x49451a8e26804b) (w 0x1c66418f7b0e96 0x2dcc54e863d1639 0x1b4c2c5851d077a 0x1d600d86a50d3a))) (q (q (w 0x151424081c10fd9 0x1dbc00283e71bc2 0x4ac26b84bd0eda 0x389c29286b9025a) (w 0x1d343b28a350f96 0x2a741518c830e96 0x238421c844d06ea 0x252c49e88f910fa)) (q (w 0x106403a85770ae6 0x1b4c324853d09e2 0x1a9400d802509ca 0x114c58e412b8d3a) (w 0x162c28e8b21025b 0x4ac495892f02f3 0x5e2095c01b0da6 0x1a94369894312a6))))) (q (q (q (q (w 0x1f92095c01b0256 0x34d45f18b950596 0xa8c641882d109a 0x33d447841799e06) (w 0x1c343758179108a 0x3c0c713877f0eaa 0xb2c3f541798546 0xeec0548be3172a)) (q (w 0x24ec46f8eef06ea 0x1fd20e6c2a310aa 0x2a45f18b950596 0x25c447483750776) (w 0x734781817910be 0xef454e8d0d0546 0x5e629e858b0a3a 0x1dfc15187551905))) (q (q (w 0x215c2268bc9153a 0x24ac4a188e11dd2 0x4ac0bc85731296 0x9427286d30a7a) (w 0x4ae34e86a50036 0x28d40c7811d1c4d 0x320c038874b021a 0x414085878082f3)) (q (w 0x474092818f0e32 0xcdc086811a839b 0x389c3bf877d0eaa 0x5e41ba88a3039a) (w 0x2e5407384f48407 0x3040628093045e 0x5e4151820315fa 0x14f42bd81df08aa)))) (q (q (q (w 0x80e5198c8082f3 0x17f419f83750d76 0x130c21988e5102e 0x14f40bc856b1a1a) (w 0x163428e858b09ca 0xed43bb8e2682f3 0x3434547833f04fa 0x257c47889791046)) (q (w 0x5e628e853d02f2 0xcfc419820319f1 0x24e44088d0d0bfa 0x24bc49d893511be) (w 0x147429e81790407 0x19fc091873882f3 0x1cf437e811106aa 0x199c332874b0e9a))) (q (q (w 0x20f45598c81024a 0x206c6868375067e 0x25c449988e912de 0x13c428e817912a6) (w 0x1aa434e86490a7a 0x2b8a088c6a50036 0x1d54640833301ce 0x7041ba8b010fa6)) (q (w 0x250c0eb88e1128a 0x14f408885771296 0x1a74352801b004a 0x13dc03841118256) (w 0x3dc3be82370236 0x3bc45e4896d00ee 0xb5c7818375068e 0xfea038c41903be))))))) (q (q (q (q (q (q (w 0x2f2407b834906ea 0x216c0c688e50252 0x106429e80711a1a 0x2a3c19f8ee080e3) (w 0x25e441188671a1a 0x1064038895f11e2 0x1c629e82030a7a 0x1efc189801d10d1)) (q (w 0x3dc45b82a1017a 0x1a0c5ca87f5046e 0x21403d80b50e36 0x54441e831b00ee) (w 0xdd41a3833f08aa 0x206c5908d0d1dde 0x217c4b888e912de 0x14742c6807112a6))) (q (q (w 0x192429e84f10b16 0x1aa4352869d0da6 0xd744a540718036 0x4ac0888071016b) (w 0x1a9434e853d004a 0x6bc41740258036 0x236c28e8d0d101a 0x3dea038c9051212)) (q (w 0x20f2088c8af041a 0xf54290412b835e 0x1a7403a81798ae6 0x364a03ac01b09ca) (w 0x75e51a87c91602 0x1dc2fe82b10f35 0x7340c8883f172a 0x11aa0e6c11d024a)))) (q (q (q (w 0x4345ca8b0113de 0x28d40eb823f0f92 0x10640e68e2712da 0x20ca0e6c375032e) (w 0x7360e68811035e 0x39c101c67f1165 0x10cc10081fb069a 0x14f40e6856b1a1a)) (q (w 0x73628e819709ca 0x208c68681af1089 0x73628e81cd12be 0x77e0ef88e51a19) (w 0x254c40d8d0d0255 0x4ae28e81df039a 0x2bcc08e8aeb1729 0x1f2451a87991c4e))) (q (q (w 0xa141ba85fd1602 0x24ac4a188e1128a 0x14f403a812b1296 0x1c40cb86a50d3a) (w 0x25b203ac01b004a 0x20ca095c4191e06 0x2a3c0958855033a 0x202c0cc884c839b)) (q (w 0x8fc0e64199905a 0x217c0ce883c839b 0xb2c5ca8199039a 0xef454e8d0d049a) (w 0x73629e858b0a3a 0x25b4165823f1729 0x11341ba8129153a 0x2384774885713d6))))) (q (q (q (q (w 0x15cc4a5892b1286 0x1c4272853d039a 0x7360d187fe80e3 0x16940fdc12f05ae) (w 0x216c0d18816841b 0x14740ef820d1a1a 0x9403a8071016a 0x1a9434e86d30a7a)) (q (w 0xdf44b640258036 0x1d620c8071824a 0x2dcc54e82d30ba9 0x1b4c2c5851d077a) (w 0x2d600d86a50d3a 0x6c272869d02f2 0xbc4e641df804a 0x75e1e381d6841b))) (q (q (w 0x3692088c02f0222 0x2712088c111005e 0x444142c96f005e 0xbc1014111841a) (w 0x80e2b58d0d0866 0x139429e851d0222 0xdb416386be8223 0x2bcc5808e79172a)) (q (w 0x28d457687c90412 0x8262fe89050ef6 0x63c082810b0439 0x70c1048e27023a) (w 0x24ac4828943128a 0x77c08885771296 0x6c352869d0a7a 0x2d40124111804a)))) (q (q (q (w 0x1fb478e877e816b 0x215c0088bc90252 0x24ac48289431dd2 0x1a7429e80b50aee) (w 0x2d608880250d4a 0x3bbc0eb8e27115d 0x22f20ebc2d7005e 0x219c77880fd005e)) (q (w 0xa140eb893b1046 0xbc1a440fd841a 0x3f4686885b031a 0x241207ec53d0a3a) (w 0x2d407e894b0526 0x1a9434e86d30a7a 0x2d608880250036 0x2a7468682d50499))) (q (q (w 0x1b4c2c5851d077a 0x15dc00881a881fb 0x20f2008c69d01fa 0x8342d281d7025e) (w 0x139429e851d0406 0x252c0dd890481fb 0x2d40cb801101fa 0x1a7429e80250222)) (q (w 0x2032008c01b0d4a 0x15fc0bc4025837a 0x6f445540b589ca 0x355c46f40fd9c46) (w 0x4be0de881a8223 0x1a7400880b50035 0x23ac24185888023 0x17fc63c40b59916)))))) (q (q (q (q (q (w 0x86c446895509ae 0x32045808f250d76 0x27020c6c37506fe 0x6344758b010bfa) (w 0x389c20c8525016a 0x1e6451a878f0eaa 0x160c3c287cb0f06 0x237c1ba80f0816b)) (q (w 0x63662087d081e3 0x6ee49a80f10906 0x2d45e482991099 0x160c3c18a350832) (w 0xd5c067827a816b 0x4a44cd83a506ea 0x2d442f888911d2 0x1c343758a350f96))) (q (q (w 0x1e3c3c187850eaa 0x63458040b58b06 0xdd40d588610906 0x21342418c8e819f) (w 0xc7c20c80cf11d6 0x2d62bf81bb016a 0x1482067c4e502f1 0x19fc454417989ca)) (q (w 0x26043698b1c831b 0x232c59084530a3a 0x2d9c3e941d78d52 0x20ac19f81d70916) (w 0x343446a88090a32 0x232c352853d0a3a 0x75e354869d11ae 0x75c2b983d502f2)))) (q (q (q (w 0x4445f801b09ca 0x2e5200dc6a90d3a 0xbc0c641798582 0x1aa4008801b11aa) (w 0x34340e28a2c8023 0x2f44266857a8037 0x3d743ec418d9c0a 0xdd420c823f00e2)) (q (w 0x77e4e5896e83af 0x37f40cb81c903ae 0x37ec3138a05172a 0x1faa0ebc53d0daa) (w 0x8fc0cb81c91eba 0x189c5028b951bfa 0x12bc3f542039bf6 0x80c36a42098b32))) (q (q (w 0x75e1ba81d71266 0x8fc101cef70da9 0x237c474882d00ea 0x3d720ebc53d03ae) (w 0x237c3f5823f06ea 0x75c7f4420d9266 0x2a3c4b641d78022 0x23c413e825f0832)) (q (w 0x14f40eb89711276 0x447278b951fd2 0x16fc4a741d7869e 0xb7c5ba807d159a) (w 0x8fc25c83750fe2 0x29ac47284af1ca2 0x16bc497895312be 0x71400d85990402))))) (q (q (q (q (w 0x2e547f4853d03ae 0x25720ebc0111c9e 0x6c10ec94f0cf6 0x445db81d7031a) (w 0x1d2c33181608037 0x5861be8c811566 0x1d0c3be827f19cd 0x24347278b950faa)) (q (w 0x2454481882f1eee 0x4ae11f812a831b 0x3b947a082df1e9d 0x217c41e8085033a) (w 0x75e1ba8f030256 0x44702818d0406 0x80a13dc01b0a7a 0x20b41be827f8256))) (q (q (w 0x38140c6827b11d2 0x9ee29e80110036 0x2143ea8a3d1dbd 0x67410182939dde) (w 0x215449988df1066 0x6c702818d04f6 0x213dc53d0022 0xa442de82170642)) (q (w 0x2144f4818708c6 0x20dc4128bc70bc2 0x1c34375876915da 0x1c41bc837b0e5e) (w 0x8fc095877f0ef6 0x678184191c4e 0x38140c68649050a 0x9ec7278b950a7a)))) (q (q (q (w 0x822038c01b0022 0x20cc14981970336 0x2e5403888551266 0x6c702818d1c9e) (w 0x9fa038c53d0022 0x61e29e8971151e 0xdb415181d30791 0x4ac04289e908da)) (q (w 0x61c4788e4f172a 0x389c3bf872f0e1a 0x25c449d886704fa 0x4429e818d00e2) (w 0x445db8e050036 0x8fc2cf8d0a80e3 0x214448688db0252 0x4ae5ca89151206))) (q (q (w 0x25b47ae81290fb5 0x61e11f841906ea 0x21344f287791791 0x2a20c3c419030e) (w 0x1fd40948375055e 0x36340c3885f11d2 0xabc78440a9841a 0x219c478825f0ffa)) (q (w 0x363409580a91276 0x2e540cb81d1039e 0x100c22f86270b32 0x4ae2b3834f0a7a) (w 0x2fea0c3c5af1cc9 0x2edc095418d94a2 0x6e03880110036 0x1f9c68282af03d9))))))))) (q (q (q (q (q (q (q (q (w 0x23cc48381c1101a 0x4436a407186ea 0x66e14c81ec8257 0x2954060802110e9) (w 0x15cc22684550b3e 0x15dc0088dfb140a 0x15ca0f6c2a308c2 0x4aa104c3d507ae)) (q (w 0x14f4038819b03da 0x24142bb86310c92 0x240c47989070036 0x940088e4f172a) (w 0x9646d801b120a 0x1c63f086870fe5 0x3d720f6c4ef055e 0x24cc3f5820d847e))) (q (q (w 0x2eac27684b903da 0x15dc29e81630382 0x2e54012801b0412 0x85e1ba80111c9e) (w 0x129c2f08bef0a49 0x28d439e8419047e 0x23f40cd427b8f32 0x1ae42d6827b1286)) (q (w 0x320c3a5874d0f96 0x2aa13fc3750c92 0x4340c98be10042 0x191c1198b9503da) (w 0x2e54318827f0546 0x1a5c43d41ed9c9e 0x3d743f58a551aaa 0x11540f68933047e)))) (q (q (q (w 0x15cc25c844d08a6 0x4ac6fd8a051756 0x8242bb853d042e 0x2e54012801b08c2) (w 0x7b61ba80111c9e 0x22d2097c12f1285 0x8fc4b6811d09da 0x82429e812f0832)) (q (w 0x393c5ca80250036 0x4be0f683750022 0x7b409781111255 0x12542c241118036) (w 0x22aa097c48500fa 0x1f940e081ed90ee 0x11842bb853d025e 0x10644708e4f172a))) (q (q (w 0x1f92097c8df11d2 0x4bc0cb89df03da 0x1184008811111c2 0x1fb2012c0250036) (w 0x1a603488130372 0x4aa088c1bd1485 0x2cca012c0250c46 0xcc2af8e510546)) (q (w 0x16841a78b95005e 0x2f4c72781c308c2 0xcc16a8f228067 0x12e42b9844d08aa) (w 0x187c2d08bab140a 0x940e1845d17a6 0x8242bb80110a7a 0xabc25440258036))))) (q (q (q (q (w 0xce1a78e5b0ffa 0xcc0e088771b49 0x6c4a584610aee 0x447278b9511e2) (w 0xce0088bb7004a 0x245472d8f3b0ff9 0x3141178896825f 0x4bc16a8c571666)) (q (w 0x113422a877b0ed2 0x12e420c85730a4a 0x16845d58971140a 0x70c22e8bd3172a) (w 0x245449d80331c9e 0x4429e80251296 0x9600d82090aee 0x236c3f382af05e9))) (q (q (w 0x393a019c9eb0152 0x940198b950022 0x4b2019c53d0036 0x28142b983dd089a) (w 0x6c10480110b42 0x1c3414489e48153 0x4a41d2877f0efa 0x320437580d0818b)) (q (w 0x14943a5877f01a3 0x9ec34382a9054a 0x21740cd8419047e 0x2164427885110be) (w 0x2e5425c80c510ae 0x14f405486271756 0x82431880110c92 0x2a61ba801b004a)))) (q (q (q (w 0xb2c5ca823f1e3d 0xbfc505412d8546 0x11fc26d87bb0606 0x1f4c2c285830d72) (w 0x342097c3750f1e 0xa94343812f0eaa 0x8fc0428ac30552 0x4b43218627172a)) (q (w 0x15cc21c844d08a6 0x317c2d08931140a 0x24b442a89331206 0xdd4054892b11ee) (w 0x9400886490a7a 0xc12054c0330036 0x190c2fd86b50d1a 0x11ec23f86270596))) (q (q (w 0x16142c18b9508f2 0x1c343c187c91e82 0x4a4713877f146a 0x2364470884d11d2) (w 0x2a447188df11b6 0x6c01286490a7a 0x89442b40a98066 0x1134270857281a3)) (q (w 0x198c2fd86430cba 0x1ae435d82cb05be 0x1bac3e48b9506aa 0x25b43bf8a35047e) (w 0x148c09484191c4e 0xcc00880d10a7a 0x6c01280a9073a 0x4a443c403386ea)))))) (q (q (q (q (q (w 0x189c5ca80d10a46 0xe7429e83750066 0xce00d80250152 0x6c012822511c1) (w 0x24aa019c0a90066 0x6c05480330492 0x1d143c24033804a 0x121451385850546)) (q (w 0xdd442b88510fb6 0x1bac528865c8153 0x15cc3e984e109d6 0x14f42fd84530d76) (w 0x1d3439e818c825b 0xa8c641812f8e96 0x2a4094812d0c86 0x2a61ba853d0966))) (q (q (w 0x2e543a5898d1e81 0x63615182cb1906 0x634321844d0969 0x4b400d82091fd2) (w 0x9405483df0252 0x4400d80330c46 0x94068803386ea 0x6ac42040a98036)) (q (w 0xce00d80330152 0x1c1425c8a810749 0x393c5ca8f411756 0x6c46d82090a7a) (w 0x94019884d0022 0x9401988e1044a 0x317c49c40338036 0x24ac46f824906ea)))) (q (q (q (w 0x6c012853d0066 0x389c3bc8f408037 0xce01788b4804b 0x1f5a00dc8310036) (w 0x134427640a98346 0x34608685051c0a 0x63c0108131059d 0x43406881c50326)) (q (w 0xd5462486b8825b 0x6341ba8ff8831b 0x1dfc51a86eb0f92 0x4b44dc8129074a) (w 0x2f3425c84c9116a 0x4429e85a1140a 0xcfc640418d869e 0x6360c690148337))) (q (q (w 0x29c46c982c904e1 0x7b60b186968387 0x43428284ed07e2 0xdd429e81c3042f) (w 0x1a343488bba8387 0x218443285fd0906 0x1e147c8423390be 0x8cc13481ab18be)) (q (w 0x3fa40e1835d016a 0x15dc32484f106ea 0x3fe429e80110412 0x2a843488c2a816b) (w 0x24e449981bb0f9e 0x24ac481893501e2 0x6c29e818d016a 0x12ac2cc40b58066))))) (q (q (q (q (w 0x24443478c8081e3 0x1dfc7208755033a 0x12e42648ce7025a 0x2eac45a883b11ce) (w 0x19ec1a7853d1c0a 0x3dc469899a831b 0x28d429384b90a06 0x18043e987c90e1a)) (q (w 0x4a444288fb129a 0x3904094812f11ce 0x3304686812d07ea 0xd3c29e88b5129e) (w 0x4433d818d12c6 0xdd4473418d8036 0xd020c6c67b031a 0xdfc301821b022e))) (q (q (w 0x1c6c640815d1906 0x1c043e4819d19f2 0x1dfc51a88650e1a 0xc740978ce7025a) (w 0x22d409284b90992 0x14f470288431756 0x6c4b98011069e 0x45e0c688ef06ea)) (q (w 0x68c3a186e91335 0x3dc16f882106aa 0x6ee09485030cba 0x320c4cd821b0461) (w 0x68c41041c39902 0xd5417f81c30463 0xe943bf870d0dd6 0x192433181bb0972)))) (q (q (q (w 0x4a4097831d12b6 0x2eb20ddc53d06ea 0x12e42fa865d0c56 0x149c11b82df0826) (w 0x28d41ab83550a52 0x1ae43e987c90dd6 0x14f42fd86030376 0x6ee094856706ea)) (q (w 0x140c07b82311335 0x1c3451a85270972 0x6ec35d87d30f92 0x330409688650252) (w 0x23bc1ba8117116a 0x4429e818d12e6 0x2d605a801b069e 0xf343f9846110ed))) (q (q (w 0x239c18381bf032e 0xd3c45a867b1282 0x4340f68040822f 0x1e1470c412d89da) (w 0x4b443282690356 0x244c4b988ef116a 0x15dc10481171292 0x6c008853d016a)) (q (w 0x8042d78e50816b 0x2d601980b4822f 0x214440681a5202d 0x2d480a412d920a) (w 0x7141ff8598816b 0x43406885051a1a 0x2c0451f8e26831b 0x6ee51d8f2e834b))))))) (q (q (q (q (q (q (w 0x2145ca41bf8e0a 0x219c0d184408387 0x7b607b810d1046 0x8c60d58bb11791) (w 0x314119cdef1729 0x1414433819707e2 0x22f40f680d11bfa 0x1bac1aa868705be)) (q (w 0x13242708ce70efe 0x9f45478bab0972 0xd3c29e8e05108a 0x2d44b488f11276) (w 0x3460c68da2818b 0x257c4b4834f08c2 0xaf4769418d816a 0x7b60cb81cf0ffa))) (q (q (w 0x1ff415e81a71da5 0x219c0f685991c1e 0x257c0628567031a 0x25d4478893b122a) (w 0x31605a89690036 0x6364b482171b45 0x12e40c68bb310cd 0x8244a58bab0906)) (q (w 0x24ec29e80c50aee 0x2d44ba88f1122a 0x2f8c3fe40c58036 0x65c0e9870d10ce) (w 0xf846fe877f17a2 0x2eac25c84e119ce 0x14f4702884504fa 0x74e49d891512be)))) (q (q (q (w 0x140426480d112d1 0x34340e8859907fe 0x33341d240d192be 0x344433812900f6) (w 0x1ff428080f70972 0x166470783ff13fe 0x74c2b381d11a1a 0x24544af834f0a7a)) (q (w 0x31606280b51276 0x28d43c181cb1c31 0x12e40c68867074a 0x15dc104894b1756) (w 0x25d449d853d018a 0x6e05a89150036 0x7bc0eb800111d1 0xadc5e68b950992))) (q (q (w 0x2f5c58e85a10c4e 0x628e834f0c92 0xcfc0d7812502c1 0x23ac4b9881d107e) (w 0xd3c1168b70816b 0x2fb426481ee818b 0x206a062c34f018a 0x3460fd896f0336)) (q (w 0x2e520b0c19d0399 0x58464182b1170a 0x69409789b901a2 0x3fe41ba80c51e06) (w 0x3fa480a8001016a 0x14f42bd83dd08a6 0x16342c584e50022 0x87474d40018036))))) (q (q (q (q (w 0xcc00d8001016b 0x4067801a8003 0x6e12b85f48003 0x1a407e82e510ed) (w 0x39ac43b40c5832e 0x27cc0b18192819f 0x10642ed40d1821a 0x6000883081fb)) (q (w 0x4be0d58b8b1791 0x1184281810d1a95 0x1fcc15781ea831b 0xdcc7ae419b92ce) (w 0x19ec4218f890ff6 0xc741a78b950336 0x210a0cdcff9116a 0x2a441b981cb8cf6))) (q (q (w 0x22d41a7811b039b 0x7440a987e483a3 0x47480a85270efa 0xf8c1f682cf14da) (w 0x66c08685050fba 0x16840c684b9116a 0x19240cb81c91fd2 0x27fa0a9c461069e)) (q (w 0x54c0cdc599045a 0x15b45278a490a7a 0x54e0008011069e 0x7420e9c3730ff1) (w 0x11040ebc77d01ee 0x75c77841eb8a4e 0x3fe40ef90151c4e 0x75e7f489b91dde)))) (q (q (q (w 0x75c0cb80f10499 0x293c524853d02a6 0x4008834f0ada 0x5547c5850481e3) (w 0x54e45a84ed021a 0x1684629857507aa 0x305a0ebc34f08c2 0x34420c850500ee)) (q (w 0x14f445a81df021a 0x63425c8fe9202a 0x400881d70b42 0x20420c6c0f1069e) (w 0x215a0ebc3731a0a 0xe6c4708835033a 0x77c094802483db 0x14f47278b951372))) (q (q (w 0x96008818d1fd2 0x940f7c2251341 0x9680a818d01e2 0x19ec4a0897d12c5) (w 0x14143b483e312fe 0x3bc471380f70ef6 0x26e40ef81290832 0x3c40f7853d1fd2)) (q (w 0x9680a8025031a 0x1102078c1d71065 0x63625c850501ee 0x2d6a0e8cc0f03a1) (w 0x12e40e881250396 0x22d47fc810d0a06 0x10543ac41cb8a7a 0x149c294815d0246)))))) (q (q (q (q (q (w 0x1d2c3a68a350dfa 0x2a4440c833f076a 0xd3c33d894d1076 0x574091875883a3) (w 0x2d8c38284150dfa 0x12e428180f70e36 0x2084421837303d6 0x192427881d112b6)) (q (w 0x7361a781cc8247 0x12e45d583f50245 0x26e47fc8fe903d6 0x48e29e81cb1e06) (w 0x40e5c56d1341 0x32d2091d0150246 0x3c446f41d187aa 0x11840a940f19272))) (q (q (w 0x15fc0e8834f02a7 0x7ac4dc41d78246 0x75c0788f031ff2 0x14f40e88bab0972) (w 0x196a078c1230afe 0x8042d785b505e6 0x1020ebc2171886 0x3444ff82830042)) (q (w 0x7ae1ec856f021a 0x4423081d7116a 0x3c40918025069e 0x31440c641fb8002) (w 0x636305862318ca 0x24e2100c10f0e1d 0x8040208035031a 0x22d44dc821d1886)))) (q (q (q (w 0x429e80f103f6 0x2922078c123004a 0x48e1a789a1149e 0x383c12681970335) (w 0xf5c1ec81d10b32 0x65c00080110246 0x48e00081cb01e2 0x3c41cd81d102a5)) (q (w 0x54e091857f069e 0x310c0d8846103ad 0xfb4402418d8022 0x1a452a8d5f0a0a) (w 0x634230857f037a 0x4078812302a6 0x6340f588ab069e 0x3c40918153069e))) (q (q (w 0x48c1128001004a 0x8d4470402581e2 0x38ec5ca40f180d2 0x9601980248247) (w 0x14820a9c51d1491 0x293c0a984e503a2 0xd3c0088001004a 0x66e00081cb031b)) (q (w 0x106425c80c51a4d 0x77c7fc8fe9160a 0x43406887dd1bf6 0x3162b685090a7a) (w 0x5f44f28045025d 0x23cc43988db10a2 0x1e3c386864909e2 0x1e3c38690010b06))))) (q (q (q (q (w 0x142429e82250b06 0x393c45a80c5172a 0x9400080110336 0x61c5a34045831a) (w 0x11480a40c58c46 0x440c68571018a 0x262a022c0250002 0x2e342c08a4d06a2)) (q (w 0x12e439b8acb00d2 0x34458b80771be2 0x2e52062c53d021a 0xe944dc80c51c6a) (w 0x2c5c3c184b9146a 0x104241810f0b02 0x3fe44d78fe9038e 0xf642068401116a))) (q (q (w 0x1394284853d0a42 0x11401280110336 0x40c685710ada 0x2eb2000c033202a) (w 0x22d4012ca0305da 0x168458e8627008b 0x114c22683dd018b 0x4702857b13b2)) (q (w 0x2762068ce05099a 0x15ec1ee8453018a 0x406884e50b16 0x3f2062c5771c0a) (w 0x12e43cc8bcd0b3a 0xe042458c110f92 0x235c41588bf11a2 0x1f5a068c8c1119e)))) (q (q (q (w 0x6bc0d9880501e6 0xd4c5a4845a81e7 0x5ec07987ff0f02 0x20040d7882481e7) (w 0x64c046844281fb 0x3ce6ae80f30216 0x3f60cc816101f9 0x22d45c082750049)) (q (w 0x406280d10b42 0x2f62062c53d0022 0x381406280d189c2 0x44ec40c58aee) (w 0x2cec0da89ba825f 0x5f645a810d02c3 0x26ec3bf80f70555 0x2d0408e814f0a4e))) (q (q (w 0x22d45c080250bda 0x111c128853d02fa 0x16340cb857b08a6 0x16345d584b90aee) (w 0x15dc06280d1025e 0x38fc167417d9c0a 0x22d408682810326 0x5f46fe41879aba)) (q (w 0x636702857701a2 0x2d045f6814f165d 0x945d685ed0cba 0x63445a8b8105da) (w 0x111c0978251030e 0x44068857b08a6 0x5f47028577018a 0x6445a40c5a02a)))))))) (q (q (q (q (q (w 0x102c4344019818a 0x28cc3fc40c5821a 0x5f66358cd281a3 0x327c02b813703c9) (w 0x4dc0f441879d22 0x66652a8804831b 0x27b409b81e506c9 0x6320becc6b02fa)) (q (w 0x1fe44ba418d8276 0x344580419b91e2 0x5f407d88b481a3 0x642d0801113b2) (w 0x280c45a417d8002 0x1120d8c5a10f52 0x28144ec81b102fa 0x600880010b42))) (q (q (w 0x792022c13319d5 0x18ac095417d849e 0x111c128412b8002 0x63413c41b188a6) (w 0x3a6c6868cc10402 0x22d41768117004a 0x4bc00c80110ace 0x13945d541178256)) (q (w 0x17b4728418d89c2 0x6ce1b3836b071a 0x3b40dac52102c1 0x3a420e5c5f504aa) (w 0x72c0d985ed02ce 0x15cc0128453088e 0x41048019031a 0x24da000c2ed0022)))) (q (q (q (w 0x22d200cc4e109d6 0x4bc09581170002 0x9624383888003 0x45e25581c90b31) (w 0x2192079c19701e5 0x33da095c9490356 0x54c64f8e910402 0x280c2da87a91492)) (q (w 0x442d0816785ca 0x63609788b50002 0xb3c12d8959004d 0x1ea464f8e9100ae) (w 0x393c6fd82e51406 0xd0c09641ab9702 0x236c489890f101a 0x327c02b8e90825b))) (q (q (w 0x37bc3d482cf0367 0xbb42d0862f1406 0x22d409781ab1702 0x440c681c70022) (w 0x263c3fc418d916a 0x243c0e5c1810357 0x30620ebc8db10a2 0x218440e8f57067e)) (q (w 0x3d5c4dc41eb92e6 0x7ac3fc874b131a 0x2e5407e81d71ff2 0xdb408e80c501ee) (w 0x2d04660820102c2 0x17b452481531d22 0x59c6448b850b5e 0x6340008c8d0022))))) (q (w 0x6d20a9c8b5025e 0xdb450c4167821a 0x6cc1588085036b 0xb3c470894510ae) (w 0x58407b810f0082 0x2e540e38521025a 0x12d82ce 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,9298253509369731408078),(2,14794586003383372562438),(5,1026919682631073927),(7,1026919682631073931),(8,9261360021222312304846),(9,657604719695413264),(12,1094496219781619895),(13,5071191731706911683804820590133386),(15,71335294263840300300902575),(16,118761685377159),(18,34155954789203220348674062),(19,1094477526137757831),(23,1581239),(24,1094495670428688586),(25,193),(26,100614307520609),(28,601707171408358357520178626707),(30,18943669410329915909079727572120764447),(31,11584825526706189361181),(32,131953677353057),(34,7932942212247137140871),(35,981885334416572513),(49,1094498968963309715),(50,8892402600856377434251),(52,123154966519841),(55,8966135552649733808306),(56,12214992912),(57,544755278406032920444406988938),(58,309517351981630540618521722909),(64,11621957708933065203744),(75,1094492919300546707),(84,648554082684100624),(86,1013397337870090382),(87,1094498968963571893),(88,708167595791243854139286085654),(90,1013431426757615773),(97,1071971074416402571),(98,619043469819173951613336436870),(103,7932924198398517813393),(104,309519165923766780676683456544),(106,67705712670180088998838368),(107,66498742218955219549765772),(108,71939720181063231424790694),(109,116562393989269),(111,1013427577862815904),(115,968375087236645023),(117,72542301288757606283485216),(118,1022435325195247754),(120,123158188392481),(121,68010010295535138146623521),(125,9298253512116429840519),(126,105563720744993),(127,73450656243292862095245459),(136,67705232969259177191153689),(138,117659959222411),(139,1013428676904345745),(141,1059731987518848873676346228762),(145,16980467758),(149,1008893186003181601),(150,187094408810866889169880582545968280799476966270664736),(151,8966113035201688486074),(156,1094495670428213395),(166,837756402579759239),(167,981871590655615111),(168,981886983952629915),(169,601706869324490920001766162588),(171,1058442681200550027),(172,4543650983795887289337504411680798),(176,73450213503405301393899670),(179,4929180195812540887978649954140319),(181,9335178534808968667314),(183,623997346519066714166891987078),(184,564566249851307184059699069068),(185,2398328957001978265617),(186,15772377263),(187,70729798237272470224715911),(188,132503030833198),(190,842269349062525062),(191,47688366808428672603897123629693132814),(195,75566829690313692826280070),(196,100065357152390),(197,264946674421302480245042307086),(198,73450877613230597279957184),(204,5866771760855215292440),(205,792357796324581012256233742368),(207,1085481323207377038),(210,309519165923766794971609792538),(212,123155906691105),(213,10588940040805330313248),(216,1058467422225785007),(217,9224466514930870706315),(218,57124143269711187126960142),(221,8458383848189244921429798760701983),(223,5821670599714527766316656093519903),(225,95662813470735),(229,279794096136885655473190289430),(230,85766269542459),(232,1008927827197239452),(233,96718234826097406861639709),(234,8892384605701536342214),(235,39881018525342558964644665672843083798),(239,1917034),(240,194621209362531),(241,91819019944070),(242,94018043199622),(243,98416089710726),(244,124804368777350),(246,1008911880251736097),(247,123158188507169),(248,92918531571846),(249,95117554827398),(250,99515601338502),(257,16779190318),(259,601709891897325901003655594184),(261,225322920576877649162462814225),(262,264943047090355745753244368913),(266,95668787273862),(270,229),(272,986402128519151755),(280,240188176272882659873069162527),(281,968374537145081902),(284,864792843079729286),(286,8966144560948835467414),(288,2150183021712667094620374800023562),(289,10994736881380184383498),(293,8966176069101918019757),(297,7637740263871517638790),(299,837765199746654346),(300,118208238706842),(301,1053937981860438154),(302,1053944578930204810),(303,9298212957725321977899),(311,1135026960918650973),(315,61355900246275644908060686),(326,14508844018487257410519054),(332,37783396411922195417620512),(339,76473450479738993235148974),(342,8966203116535453663366),(349,76171292595615206279823494),(351,8966135550450710536373),(353,1085496716705276043),(354,73450656270314461604733078),(359,864791743568101510),(360,76473524172118255018918027),(364,8855301948225745174700),(365,5132051337498636936644635561001099),(368,8301994203254759858316),(369,11289920813158069854226),(370,9224466535823470682259),(381,7084382989203323306126),(388,128150416794022560659816468),(390,103916131229862),(391,134704335896755),(401,842273747310395526),(403,68917073721254765286047891),(404,8043645193034236928064),(416,36269877760486248263516184),(418,31738103154494604124217358),(421,11806208971939372072977),(440,75566497793053148128592011),(443,6899798441129537486876),(449,19647258394225192691089440),(450,824252750724522122),(451,139104395944111),(459,14094090329),(460,36574175444396339576037408),(463,1058460275534078091),(464,14765744282),(466,12765561280206010277919),(467,72846562308897770688823494),(468,76171219038350534145302728),(478,132507124932816),(479,932356186829086862),(480,12550856883),(481,1139531116342124698),(482,911220587444230069240163860512),(485,102816619511962),(488,16040878255),(489,1085481873298382987),(500,1126033512673271955),(505,4827792907501836426683470109032582),(510,1085492868750647441),(514,34154552733070276633559054),(515,1094495120404390089),(517,619043469819173951613336379526),(520,68917073739274662092333259),(523,8781614063215860342918),(525,7932924206644854997131),(526,596758131740184380453814927567),(529,1058469622188753101),(530,76473524262212790373720271),(537,8302012232500166361208),(538,73450545562828421784527052),(541,309519165923708233881460408337),(545,85771571175457),(555,968361891486376071),(562,242),(564,91277847339953085844078623),(584,44131105699797613446176793),(587,1026944424327389391),(589,5387097863744825860129),(593,1085492869623087313),(606,12470512451469814947858),(607,972895731106586825),(615,932332544376094855),(620,111527207249060129654824974),(622,1008924528259776662),(625,279805884750195533073965260814),(645,8302021236950171861131),(680,986376289995858059),(681,1026944424931451080),(685,1139536064883155144),(688,1026942225773822109),(720,1917155),(721,1071986469458493610),(724,297137347494716228791800496162),(757,24),(764,9224444022773874532522),(771,2515288693821595256373964144181282),(782,1080994218401956012),(811,1094495120403849351),(820,86867928686625),(826,824246703410520199),(827,138554908508340),(844,1020099166546597742856454406176),(875,14351864145614343323654),(876,8781614063219014484102),(877,14499438098204019736582),(878,14647012050793696149510),(879,14315123789751604543522),(882,15089887040847405711394),(884,3514655),(885,3547451),(888,3481873),(890,118477903405421912725274630),(892,3449113),(895,3514653),(896,3547421),(901,932325396946477102),(905,3187043),(907,3186987),(909,86446239585456102966550550),(911,579421832517504857890245132423),(917,3481903),(920,282280554095039643588122443794),(923,1080969473349263407),(925,932333094467510411),(926,3383611),(927,1026919682631073959),(932,1179664),(938,3547457),(941,711649014735487006),(942,80273610948710),(944,15052993570294320398402),(948,3481935),(949,720663361889624199),(950,282280555275775397087943393298),(952,1080944184179867760),(958,3514715),(960,702641815480746012),(966,80273610948728),(971,16912449657),(976,309519165923712734181814820878),(977,16443400371),(980,16443482301),(984,1139543212648267957),(985,1058466873409683663),(997,3416445),(998,11585118278274758623261),(1006,16980533486),(1007,864786795631353905),(1020,11806425149670160719904),(1026,80273610948632),(1043,824256598411174023),(1048,2064508),(1076,824241204979908742),(1077,819735405792378934),(1078,837749804301860922),(1080,864771402066083904),(1082,927821796849270862),(1083,7932924198398517723281),(1085,981864992377716826),(1088,11806208973589243494429),(1093,1053937981860438171),(1096,116010759078035),(1100,101716503879814),(1109,12886392896),(1114,182),(1142,16241918016),(1163,1080981565830078553),(1165,927820696128970767),(1167,12282224791),(1172,1130537113307701449),(1187,1076485117055426698),(1196,12886417581),(1214,12322934001327489499206),(1217,1071970524325290126),(1218,214),(1220,1080943082252017745),(1222,3383583),(1223,2629919),(1226,16309379279),(1227,1292568831210160160),(1229,10551947470165694996502),(1231,1099011914909573335),(1232,1835104),(1233,6420237140058287759494),(1234,1058459725644046478),(1235,1292568830941724704),(1236,123159866671313),(1237,3383599),(1239,1966192),(1241,932341341543014539),(1243,8966104026349407748235),(1244,1294366),(1245,8965959893570152480902),(1246,15033376864),(1251,75566276454642258394980506),(1252,71939498959767378251604110),(1255,1026937277300465809),(1256,11806425149669892284448),(1257,8855419025868775497821),(1258,7084373982004269875350),(1260,1523770),(1265,1753209),(1266,10551947470165694996494),(1267,86441775180659589822799886),(1268,11142315338119512449038),(1269,1008911880251637793),(1271,1013406134097330321),(1272,14630723674),(1273,968374535870169230),(1278,13423141001),(1280,8892357580805304279174),(1281,1099011914909311159),(1282,1126033512673812693),(1284,1445688469694529562),(1287,8154325639884241059904),(1291,14508844000472858901004302),(1297,3514721),(1298,2892097),(1304,9224457533571481575594),(1305,3121473),(1306,3383643),(1309,3416379),(1312,1134987379708313724),(1313,1008886590141939808),(1322,87421711687819),(1324,9335079442422691348680),(1326,14315123807345938333762),(1327,1058463574068936843),(1328,10603913246),(1329,1126033512875180210),(1331,264946673646399610962649014289),(1334,788217356300238987),(1335,932341340804694166),(1340,19647258394225192422604814),(1341,986406526632845459),(1342,76171219038350531997565096),(1344,3416411),(1345,7895918079570966880271),(1346,24181431311140196295327758),(1347,9298253512116429856951),(1348,1126033512673747122),(1349,2398346971400487747601),(1350,9224362949183415115915),(1351,1134992872366907451),(1353,19647110820264355939139598),(1354,972895731307430035),(1356,837756402579324955),(1359,594283158208368342341235376270),(1360,3481969),(1361,1135030266030686301),(1362,9224444022772263788717),(1363,1135039063399211180),(1364,589330188904001239532652576906),(1365,623994626362167563072124059817),(1366,75566497788544600430035082),(1372,1126002723596443802),(1373,19647258443769736931311642),(1374,23879015370781403396653070),(1375,15772278971),(1377,19647258394225192691040270),(1380,1053944579265749130),(1387,837765196256469035),(1388,1085492868750647503),(1391,932333094467453063),(1394,842273745699758127),(1395,8264789916147932979215),(1396,8264852992934283698191),(1400,160950340765492773027376709649),(1402,3416427),(1403,72846045714492564115300508),(1405,1085491220020134095),(1407,1080943079768596527),(1410,968389382431228047),(1411,968389382431228038),(1412,1013428127551529110),(1413,68917073721254765286482070),(1414,1094495120404332698),(1416,8412728729038447386839),(1417,7084252354570109820987),(1418,118211594215559),(1419,8412710711340798935190),(1422,8892402629996992659656),(1423,1103507267595632840),(1424,1026944424662982860),(1425,7084401006900703273116),(1426,968389382498336903),(1427,100615380688935),(1430,1026942225236975816),(1431,824256600021844102),(1432,6752292045284460093574),(1437,1094477526070509718),(1439,8966176068551893532811),(1440,1094477526070542490),(1442,123709823721632),(1444,1013397337668722827),(1445,9039899997201130422428),(1447,1094495120471548054),(1449,1094498968963555482),(1450,8855450584058294812829),(1451,118211594494102),(1453,981870487519322139),(1456,1094498968359362743),(1458,1292566082363932698),(1462,9224358428539813773471),(1468,29319698112917294823981078),(1469,29319698112917294823981070),(1470,1292583126337929242),(1472,16309403835),(1474,16309379247),(1475,12987070831177367224352),(1476,1071971074416271499),(1478,29319845736440270149648410),(1480,986376289995956366),(1481,29319698112943136233275424),(1482,1425454),(1484,747805852612901954708832616486),(1486,16309403883),(1487,932332544376094859),(1488,123315045737123898500644930),(1491,118761685926023),(1492,4612172457219889520669),(1493,972895731106562248),(1495,828762948696916136),(1498,130307229155533),(1506,16779141327),(1509,8265109735504090824902),(1510,9298285046662287753426),(1513,16309428459),(1515,8892393622247982104776),(1517,619041959436878880848242917580),(1521,10551893412126692425745),(1524,1022417731398590602),(1528,123708816728209),(1529,1053937981860438159),(1530,1441249191900184608),(1531,2312442300053332916468614301057042),(1533,8458383848191200402402953375744026),(1536,981886983818403975),(1537,34155069322960886986653713),(1545,27808651527870649867649046),(1549,19647258430245742634549270),(1551,5132068672590077647826769537515724),(1562,34155991687204313848217632),(1567,75566645439072129009819853),(1570,15034163405),(1577,1139544311555875029),(1578,1139544311555596466),(1582,37783211944482009621430304),(1583,37783396411922745173442592),(1585,138554908508349),(1586,9335137998014275797193),(1587,29319845686869884500394006),(1591,8892357587952868188320),(1595,1094477526137757862),(1600,11806479192865622130720),(1601,11806479192865622065184),(1606,16980517099),(1608,1126031863943119022),(1609,1445708812606111776),(1610,9335178535360200933549),(1612,1126030213669077197),(1614,626471413208890032881357258924),(1615,9224466514930870706330),(1618,8965959894120512471208),(1622,1103511116020621519),(1623,9224218816399394660499),(1627,123616834470152191827386402),(1629,282280554205729115229634494482),(1632,1094493471136735379),(1635,71939720325199862125109398),(1642,824246703410593939),(1652,116009685147786),(1654,972895730904776839),(1655,1711489362825216060),(1657,4612122915974116933661),(1662,71939498950755776856178823),(1663,309517654212968340240143351840),(1664,9224430485583491711115),(1667,1445681871819456526),(1668,117269494144196338226946082),(1669,37781330205425513064038426),(1670,1026944424931295389),(1672,11806208973589042167833),(1676,1085463728873414798),(1677,309514329630133965006056054801),(1678,8892402596458196713614),(1681,1139544862318485724),(1682,1013397337870123150),(1684,6899902026121131114550),(1685,8633941019891523215498),(1688,1094478076094660755),(1692,7933036814230610911367),(1693,8781618567368733237383),(1694,9335079442422691332250),(1696,972895730300936330),(1699,19647258443765338347929626),(1700,98416425255046),(1702,71939720181062681064857742),(1703,1094498968963571890),(1704,8818512056613516525702),(1705,8781438389294415822982),(1709,968391031765778567),(1710,968376734960574611),(1713,1914088672081821738),(1725,6789226074074862731402),(1726,9298244509316563935374),(1728,68917073748281311054004381),(1729,9335178522163913654445),(1731,119311374540934),(1732,720663362090942603),(1733,14362869824),(1734,927828394320977935),(1738,8264843975289668640829),(1739,1013423729169260689),(1740,842261101920100502),(1750,986391134678106271),(1751,788217906391597191),(1753,8781582520977380950155),(1754,71939498793112749145948328),(1757,995415378779332754),(1758,9298285046662287532210),(1761,7084391984856363483200),(1762,1126002723596443818),(1765,990912328102273178),(1766,833262149740863630),(1768,1099011915781652655),(1777,968361891486474387),(1778,8301958174457740894356),(1779,8966086007002491936902),(1781,968370137823658119),(1782,7932924197847889428614),(1783,968374537145409671),(1789,16175194339),(1793,9335178504020361101482),(1799,1026944424327389329),(1800,7490215850328657715346),(1802,711635268088307742),(1804,12987016787981905813536),(1806,13577348635934797389872),(1808,8892393607402695819432),(1810,8892357587952868196564),(1811,12765628834750780792858),(1812,1139548160517415093),(1815,968389382431170695),(1820,1080981022584717456),(1821,16980467887),(1828,8412728725739174199456),(1829,12987016787981637378080),(1830,5132068671078256096845052765372572),(1831,16779190447),(1832,9298285046662287491250),(1838,71939831077705953421156518),(1841,981899631557959818),(1845,824246703410618515),(1846,7084252339176946802713),(1847,8781442908837834277003),(1849,788217906391654539),(1851,71937838563618769689755786),(1859,12765628834200420999194),(1860,13355924648408021327914),(1861,67706930173310499835478155),(1864,1094478076094898346),(1866,9335178533709792370861),(1868,9335178530961349107900),(1870,963879732268687506),(1872,124806650757288),(1873,8412557571359201657000),(1875,981870489063325789),(1876,16778911919),(1879,1012654900665982928595003260938),(1881,15680295474736128458800),(1885,9224466535821457399986),(1886,8154424767462272884882),(1891,1139513522210095258),(1894,19647258430254539801411598),(1895,98967590600728),(1896,1053941280395296874),(1897,2292167328366708793777896890294289),(1898,1026919682631098536),(1911,981870484633411611),(1915,16175194158),(1919,1013428677307007121),(1921,711654509138894875),(1922,6862891406993494630427),(1925,8412728726285708402833),(1926,75566829861467523177136274),(1929,8412728728488490205391),(1930,12765583798204147130397),(1938,14020088509750865256508),(1939,9335178534809304211644),(1941,9335079445721628868768),(1942,1292559484488859662),(1946,63145348290970494991996903881989120026),(1947,9224444022772263690413),(1950,1139544311555612853),(1951,13577348635934797013040),(1952,86441553765684210439553055),(1953,8458383848191200402402401539301402),(1956,11142306355109513519118),(1958,623997344747949569275357003930),(1963,10551893420373096783894),(1964,9335124487214856773802),(1965,564566551012904980684949651611),(1966,23878683284360327426474001),(1967,828762946549137542),(1968,7600923328665922953231),(1970,264946674384368444856428871694),(1974,792357796324418850233786949664),(1976,279803768724178326555694850080),(1977,75566276283484032883556506),(1982,1914091971288039472),(1983,619043469929976010495881199750),(1985,8080601748622762098766),(1987,264946673867810079443064709137),(1988,1053944579064004651),(2004,1026919682966642856),(2005,1049464069583937707),(2016,9224466535821725835442),(2020,8855491099955487432747),(2036,1687630),(2037,14362984526),(2044,1572928),(2050,10551749296938616537105),(2058,1785946),(2063,1080949679992872993),(2065,264946977058585738679398121486),(2070,71938761044935443884327032),(2075,8965959893569615552647),(2080,7933045820878902190230),(2082,9298285046662287794386),(2088,98968060395688)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2542921 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4b20e3c3930495 0x15d40d8816703da 0x4429e815303a2 0x6340008c8d0032) (w 0x218200cc8b5025e 0x1cdc146885d02b2 0x142405d89eb1b1a 0x58416c801d0046)) (q (w 0x9c11b8b951676 0x4cc0b18165021e 0x327c0c38e91023a 0x642b683951c76) (w 0x4bc0e38011191a 0xcc00088b5031a 0x37bc08381e48003 0xb7c55d40118662))) (q (q (w 0x128a00cc3310666 0x3cdc321401d8b5e 0x266c78240bb8c1e 0x2a0c3f4412d8302) (w 0x54e7ad8f72825f 0x56628885150ec1 0x32020b0c1050325 0x1db20b1c9e5131e)) (q (w 0x33b20b2c4d309e6 0x15042c24167821e 0x189c68e418788f6 0x1e47968184831b) (w 0x244488b068363 0x7ae649834a83a3 0x1b320f6c21f0b51 0x2640c641fb8d46)))) (q (q (q (w 0x50c3568d00831b 0x8260068e6e8403 0x366210bc0851579 0x51c6e5421f838a) (w 0x8b64138b2e844b 0x8d617580dd06d5 0xefa124c1a11015 0x5b429c424b9552)) (q (w 0x16841688f0d0756 0x9363548c9f05da 0x2e24061809d00b9 0xb7c1ac42518856) (w 0x383c2cb4255847e 0x73c2ca42698392 0x45c79542718ada 0x47454241178392))) (q (q (w 0x1a842998d3d0826 0x4a45be89e484eb 0x1c6c09688c484f3 0x17bc2228bda825b) (w 0x9f615e863684f7 0x20ba13fc3931b05 0xdb41c883b5033a 0xa0e3548c9e8503)) (q (w 0x5c2142ce3901ad 0x21468340b7816e 0xd920b8c2b113a2 0x3af2144c3671116) (w 0x1aa41b3866107d2 0x37ec7e082888527 0xba40fe86a90c46 0xaa65908afa854b))))) (q (q (q (q (w 0xaae2998e110a6d 0x3be07784d502b5 0xa2a0adc19d1101 0xdbc65b428b8562) (w 0x156c6568d22856f 0x32ba160c49915b2 0x2d5425842c781ba 0xb360e28b448593)) (q (w 0x4012168c079142d 0x265c5f142d3834e 0x121c27142d5857a 0xedc5198f2485af) (w 0x15a4351827e85d3 0xbae48b894484ff 0xba2179c2871921 0x213443388550562))) (q (q (w 0x2382174c86110ae 0x4ec55142f59b2a 0xe5407e42ff8296 0xc160e488768607) (w 0x60a10bc2171729 0x3b520bfc12902fe 0x642183c2231572 0x105a126c05b049a)) (q (w 0x2e45c44313800e 0x361a05cc62d0412 0x83c06c420989fa 0x111423a40d99b6a) (w 0x6c4433431b88ee 0x3fa212fc25f0ffa 0x2cea18fcb810c4a 0x40da015c02b0052)))) (q (q (q (w 0x9cc16340238046 0x3a845314321846a 0x1aa45a08273060e 0xc1e188822305da) (w 0x21544128f4310cd 0x1d2c3a6898d0306 0x60c7a187048623 0x213441688df11e2)) (q (w 0x792188c311076a 0xb1e3548e91058e 0x2134174866910ad 0xc844a38b6085d3) (w 0x34354823501c2 0xcc41838282846b 0x26ea183c2ed065a 0x8d418383e907a2))) (q (q (w 0x203211ac6a90012 0x21440ce818101f2 0x10c39281470dba 0x3d0c1458b991206) (w 0x2454417898d1356 0x71c1c8874b0e9a 0x3a8476683b304c2 0x3a446e282b106da)) (q (w 0x23cc439890f11b6 0x542eb8abf0bda 0xf445ca88990b42 0xc7c354834f005e) (w 0x88c19982051702 0x4741768331065a 0x14346794015860e 0x1f5c3fe87d90087)))))) (q (q (q (q (q (w 0x2982130c7ed0fca 0x1cdc097826100f2 0xcc4111834c825f 0xcb4354865b062a) (w 0x5600a802f05da 0xa047c18333004d 0x26347a1874b1206 0x21440ce81810e0a)) (q (w 0xdb446d882f122a 0xbb41c88f4d023a 0x1aa401781fd0726 0x23ac75988e8833b) (w 0x9860c08a930e12 0x215c400804310a5 0x3f4130884d104a 0x23c454988668087))) (q (q (w 0x125c39b812f0086 0x14c42388479139e 0xac011810f029e 0x1aa4544811d01ee) (w 0x3f42d08b6105da 0xba46338ae68087 0x11e44e7849705fe 0x14427f831108e2)) (q (w 0x7cc089814b00b2 0xccc33180fd0086 0x2ebc5b0865b1512 0x18b43148b950b42) (w 0xdb407b8235033a 0x3d3408e81ff03ee 0x7f41c982ed0722 0x3dfa021c6a9005e)))) (q (q (q (w 0x50c0a38109021a 0xe4c1c88f4d0086 0xbb4354802f03fa 0x374410a4043846a) (w 0x4be0fc8319061a 0xbb410080530499 0x52e5a081e51682 0x52c0a181471efd)) (q (w 0xbc084810d025e 0x10c11a82ed0d52 0x52e18f8b81002a 0x52c00a82350225) (w 0x2afc0eb414f9702 0x6761e885a1172a 0x1fb442b8af111c1 0x11c44e784970e6e))) (q (q (w 0xb6c2fb8b950c5e 0x13fc2da86c30082 0x5ac0ce8b610cb6 0x16402883ab01fa) (w 0xdb407b802f0276 0x4bc0a5831f0086 0x47435482ed1702 0x10e00a814f06be)) (q (w 0x18b40d181cb1729 0x1dc43ad8875100a 0xbc08e804310e2 0x3dc5c08235063e) (w 0x10e0a5836d002a 0x4be561804115d1 0x4bc42681b10fc9 0x273c24b87370352))))) (q (q (q (q (w 0x3dc08984ff08e2 0x2d8432d8a890b6a 0x93c2d08b950c5e 0x794029805b167e) (w 0xbc0218b41046e 0xc7c00a836d046a 0x1aa41768b810296 0x4be3168fea8087)) (q (w 0x54021810f1309 0x43c0978b808087 0x10c35481b3058e 0xa4c0fd412f802a) (w 0x251c72885e71512 0xbb40fc81f70512 0x52e74886a90366 0x25641a689471d75))) (q (q (w 0x9c087812f0296 0x10c0d98e91058e 0x1aa41768b81002a 0x18941d34015805e) (w 0x4be03d87fa8087 0x44e26584c70225 0x1920a5c51b0865 0x50c1bb40658c4e)) (q (w 0x67635481b2829f 0x2db20d4c6270549 0x1a740b541b38d5e 0x636123818c82d7) (w 0xdc20e5c19d058d 0x1c20541d7951a 0x1d62a5807483f7 0x94205dc6230175)))) (q (q (q (w 0x189c02041fd8c5a 0x8561de8b1c83ff 0x1072126c0091661 0x1aa40624251893a) (w 0x98634f8c1e818b 0x902125c62d0495 0xf5c164424183ba 0xa2603e82d68503)) (q (w 0x3bfa13ac55b04e9 0x7240c980290412 0xa624f809508e2 0x9820fdc6a903f5) (w 0x41c0e842098c46 0x9861ed828083a3 0x1e415789970305 0xa4e15781b08503))) (q (q (w 0x3a82152c449086d 0x34ea163c393071e 0x68453342c9939e 0x62e157818a85af) (w 0xba6087810703e5 0x279a17fc62d1b65 0x18fa0dfc375037e 0x183413d86431f56)) (q (w 0x4a4743427b8bf2 0xc6664a86c68623 0x46a18fc41904f1 0x3d940ef43218dd2) (w 0x23ba19ac1291fd2 0x9ec104412b8256 0xcde273867684f7 0x2a3c415838111ad))))))) (q (q (q (q (q (q (w 0xd1e0e086748687 0x164a1a4c37519fd 0x21c21a5c2150a3a 0x19821a8c1450282) (w 0x14dc6a480dd03d2 0x131c5d3842f0a06 0x11fc5d040dd8062 0x9021a9c5830b0e)) (q (w 0x2192001c7310006 0x434120c801067e 0x3a421acc333065a 0x26ea12dc19d04b6) (w 0xe2c181435d804e 0x2a8479f83b28607 0xd9e3e987cf0eaa 0x98670784af04c1))) (q (q (w 0x15b41388b45163d 0x2c8424f826084e3 0xe2130cbf11c92 0x330417784c90b42) (w 0x484781882a8073 0xb52090ceef118a 0xccc60d42d5834e 0x9f21b8c32b01ee)) (q (w 0xbf45fb427d890e 0xed41db82670192 0x1c043aa815f02ba 0x57e0048de68193) (w 0x1f5a133c02f00e1 0x1fbc18e80c9035e 0x1ae432580710fca 0x28d437587c90f9a)))) (q (q (q (w 0x1d40928e270efe 0x99c3f283810a96 0x1d62dd81ec80e3 0x3261b98a0902b5) (w 0x3c9a0adc1a70501 0x202a0f6c69d0ade 0x6de3ff8813036e 0x2e7a133c1af1069)) (q (w 0xc1c47642fd9712 0x30fc1044377821a 0x826311869f0c16 0x2e42124c2490fc9) (w 0x266a1bcc1350ed6 0x1d221bdcc81131e 0x5da1bfc9b900f2 0x2a9400d4177800e))) (q (q (w 0xe260878b248703 0xc6636583190745 0x3c3407280e1060d 0x17d2072c2ed16c2) (w 0x30e314842d0186 0x392a176d045174d 0x22d21c5c9d1144a 0x1a94518438f863a)) (q (w 0x190c00f82568737 0xe6c20f860d0176 0x7e24986250d4a 0x168212bc4bf1755) (w 0x1c43ec439d978a 0x71473540718fd6 0xec61738f0c874f 0x25ca1d9c3951d21))))) (q (q (q (q (w 0x4a420c8c031c9e 0x2c340d388d51272 0x14448987fb1682 0x1e3404e80550112) (w 0x16844b788ef05ca 0xd52044c02f10ca 0x151c51d876d01a6 0x9e438283e50a92)) (q (w 0x65c4f283352046 0x116420c800118de 0x1e32172c12909e2 0x408a19ac039013a) (w 0x21944a4812b04de 0x73c130412b9272 0x6943fd8ea704c3 0x4ac172897305aa))) (q (q (w 0x25e449c812906ea 0x1aa434e86a711aa 0x25744ad88650112 0x25bc4b3802f11de) (w 0x25dc19a891300ee 0x4340af878c8113 0x25dc19a80890132 0x24e40d3831e8113)) (q (w 0x1fec46a89130972 0x28c717865710ca 0x22404f808f0046 0x25dc01788ef00ee) (w 0xc2c17d408992de 0x37bc1978b3b1a56 0xbc0038213021e 0xa8c044829c811f)))) (q (q (q (w 0xd5c1db823715ae 0x1c144c68a3b0e96 0xd3c01788ef12de 0x4ae18889388133) (w 0x18b46a780d31226 0xb7c17c821b0e62 0xedc1da823b15ae 0x2a043a5835706aa)) (q (w 0x1c144c680991476 0x23bc18e897712b6 0xd3c01788650b42 0x131c095409992de) (w 0x46c583877d0972 0x244c0428b95011e 0x25bc017886511de 0x12841e940d380ee))) (q (q (w 0x22943fc837f12e6 0xedc151805705fe 0x229202bc02f11de 0x11cc36b8d511a12) (w 0x2084210833901f2 0x11c4a482c51642 0x1d2c1db83b500ae 0x23fc44983550e7a)) (q (w 0x2194477895d12b6 0xec00b8077005e 0xcb2095c0f70a06 0x140c09582df00de) (w 0x26cc4ea406f81ee 0x1cf41ab823715ae 0xb8c17b8d110e96 0x1437b87330202)))))) (q (q (q (q (q (w 0x23fc44982df019a 0xbc477831d09e2 0x1601d80f7069e 0x14f423884f91e25) (w 0x14ac1d282c50826 0x11c25c84c11292 0x15c11e893900de 0x1d0c39e877d0e96)) (q (w 0x25743c6800506aa 0x5c03b864910ca 0x2044b9400581ee 0x22947c4862506ae) (w 0xe4002808f19fa 0x60403b80f701a6 0x257432480990306 0xbc43285a111de))) (q (q (w 0x16232896f069e 0x25244898261025d 0x210c3ee81ff0c5a 0x25741ba837312f2) (w 0x2f3200bc02f11de 0x1a9c2638b530786 0x47c09488431272 0x17ec13e4057823a)) (q (w 0x15b413086cd0ff6 0x252448989731542 0x7fc31686270e12 0x257400b87dd0306) (w 0xdcc421836d10ca 0x23bc1ba89790d3a 0x39743674017805e 0x2b2414b830f0002)))) (q (q (q (w 0x84c0448b050cae 0x43c04781771bde 0xd3c3248017000e 0xdd44bc869d06da) (w 0x21942d08057000a 0x3272002c02f11de 0x383c13882e100da 0x5e2b6859717e2)) (q (w 0x6f419f851703d5 0x1b621e860680af 0xdda037c07b02c5 0x2372040c02f1b86) (w 0x1d545fa40898cfa 0x14a42fd877f0c86 0xdd42a58ba9024a 0x1d443458f7c811f))) (q (q (w 0x130412b40998d6e 0x34e57d85931c4a 0x154a080ccc108c9 0xd9c04c412b880e) (w 0x1a244074099876e 0x115c6f18804825f 0x39ac0cc416394aa 0x58c09741998cea)) (q (w 0x19a40cb8199100e 0x1a440983ad036e 0x4be6a7846480d3 0x244a0b1c1bb08c9) (w 0x11920ccc7fb00f6 0x127423941a58d52 0x198423241b78c4a 0x7ae3ee84648377))))) (q (q (q (q (w 0x6c615981a10361 0x11920ffcb9d08c9 0x57c2324015802a 0x95e034880a82bf) (w 0x2002054c0a90fb5 0x2a605481b9034e 0x69e094837506a9 0x1192138ce1510c9)) (q (w 0x1a9c232427d898e 0xb861738464852f 0x1192171c66f08c9 0x196423242e58cb6) (w 0xbde32e846485cf 0x119217dc65f08c9 0x193c232431f8d4a 0xd3e34e8464866b))) (q (q (w 0x11921b3c66d08c9 0x131423243778982 0xe96264846486ff 0x1192178c2f108c9) (w 0x2c3423242ef85de 0xeee5b08464875b 0x11921decbcd08c9 0x2cfc23243c79702)) (q (w 0xf3659d84648793 0x11921e7cc5308c9 0x2a2423243d1940a 0xf665e9846487a7) (w 0x11921eecca508c9 0x24a423243df932a 0x4e609c846487cb 0x1192057c0af08c9)))) (q (q (q (w 0x36f423243e79a62 0xfc6543846487db 0x11921fcce5108c9 0x9c23243fb933e) (w 0xffe5018464804f 0x1192200ce9108c9 0x3154232440398ee 0x8f611e8464880f)) (q (w 0x1192204cf3d08c9 0x1924232440b97f6 0x10565c28464881f 0x1192103c20708c9) (w 0x18c2324417936e 0x5ae0b5846480c7 0x119220ec43508c9 0xab42324097812e))) (q (q (w 0xb161628464855b 0x119207dc0fb08c9 0xb6c23242bb8576 0x3fe07f846485b7) (w 0x119215fc2bf08c9 0xfa423241fb83f6 0x6000846487d3 0x1192018c03108c9)) (q (w 0x71c232419d833a 0x3160628464838f 0x1192141c28308c9 0x3d0c23241a98352) (w 0xc1e1838464884f 0x11920e5c1cb08c9 0x44c2324235846a 0x8e01184648227)))))))) (q (q (q (q (q (q (q (w 0x1192015c02b08c9 0x96c23240dd81ba 0xe601c846484b7 0x11921aec35d08c9) (w 0xe6c23241bf837e 0x7b60f684648737 0x11921d9c3b308c9 0x1423243b18762)) (q (w 0x10c65a78464800b 0x1192176c2ed08c9 0x7c2324425884a 0x3960728464803f) (w 0x1192219c65708c9 0x4ac23240d381a6 0x10d610988b48257 0x10d408583cd1169))) (q (q (w 0x13e4206802c8217 0x2aaa016c4dd0a42 0xe3c694440d83ee 0x31609f810b018a) (w 0x13a40b4831701e9 0xf9c1d2850301d2 0x5a60828d5d05e2 0x31408586870eba)) (q (w 0xc5e6f6886a85e3 0xbc418b80c502d1 0x106c45a410b8216 0x3cd2062c0c50216) (w 0x42e092854b06fa 0xc420b4c13114d9 0x6f403442f18972 0x35622b80d480d3)))) (q (q (q (w 0x35a1bec4831725 0x1ca1f3c3e108a2 0x146c2748115016e 0x34940c783e707b6) (w 0x4d42ac82cd0b2e 0x38c17b4073838a 0x4d414b89c6816f 0x4560e78f0a81c7)) (q (w 0x1652071c1c501c5 0x156400042cd9b02 0x10d63518e9487cf 0xbfa21bc1bd04ad) (w 0x49449c4247848e 0x115c43841259086 0x99a17fcde314aa 0x39b44704267837a))) (q (q (w 0x22aa133c25704ce 0x370c1e5443d8046 0x10f443880531156 0x9be137894880a7) (w 0x10f61a18b1311e1 0x11c421fc377139d 0x19ec3c64441843a 0x384220808b0eba)) (q (w 0x90a220c4fb02ce 0x16ec38b86350bfa 0x320c46488cd0dbe 0x11e431b41db83b6) (w 0x18a42d1846f0bf6 0x268c4ec89e903be 0x1cac550828715fe 0x61603b81850e12))))) (q (q (q (q (w 0x7c417482dd0535 0x18b404e8ce903ca 0x13ec0b3802f01c2 0x61402088e08487) (w 0xbc07b849703de 0x116400a804302ce 0xb5c47442dd843a 0x237c45f880b0fca)) (q (w 0xb5c054818485af 0x1f7c16e846f0c52 0x2e540b3802f01ee 0x8740218459002a) (w 0x44c10e8043135e 0x110412184fb02ce 0xddc10e80431372 0x6161518a928087))) (q (q (w 0x4c7af833302e5 0x542121c02f10e2 0x1b2c12f42dd802a 0x4ec7e481db061e) (w 0x1cdc22c827d05ba 0xee054803b005e 0x161429384971255 0xec29e84e10a5a)) (q (w 0x2cc02f805d023a 0x1bc43a587830656 0x81410c8a811542 0xdb41808265046e) (w 0xb443828709131a 0xb4c03c8a8b0526 0xbc39b84790972 0xccc05481670486)))) (q (q (q (w 0xcfc3fd403b843a 0x2c201dc03b0fae 0x1d2c00a8113131a 0x1164054803b0772) (w 0x59c4dc80e101ee 0xee017873709f6 0x8fc02ec015117d 0x202c3f288e90362)) (q (w 0x18a45ca803b11d6 0x11c423b83bf0da6 0x11642208043033e 0xee4dc802f01ee) (w 0x10e017801505ad 0xda44ec823f03bd 0x17e545829306da 0x2c4089c12916f9))) (q (q (w 0x2c600a87eb0fc6 0x16402180a900be 0x1cdc121842b00b6 0x18b43148625172a) (w 0xbc25c84590da6 0x10ac05840438826 0x4e20984590026 0x3f2431c83c500e9)) (q (w 0xddc1f08ad907ea 0x17e10e81dd08f2 0x10a4436827910f5 0xb4400a805f085a) (w 0x104c25c84590526 0x1d2c55081730602 0x1bc4059826b131a 0x11e403c82d30e12)))))) (q (q (q (q (q (w 0x12e40098a8b055e 0x237c13c805c8027 0x21c43f2842b00f2 0xbc25c84590026) (w 0x2a412440138826 0x11d4017801300bb 0x59c01d80430636 0x3dc07089b909f6)) (q (w 0x2764089899a8027 0x54017805d0972 0x10c6a9842b202a 0x2e5407084fb02ce) (w 0x26e401d84130026 0xa6a009c45901ee 0x29c7af8333030a 0x15467481e510e2))) (q (q (w 0x10c02e801300ee 0x26e401780e101ee 0x4e01d84fb02ce 0x59c01780e10471) (w 0x38a41f6404389f6 0xb6405f822f069a 0x7ba02ec9590c3a 0x17202fc1970b32)) (q (w 0x18b431284670b42 0x1084045802f0da6 0x11d2027c04f085a 0xc94027805d887e) (w 0xec02180130116 0x22c02e4043843a 0x2682027c21d0026 0x74c419405d808e)))) (q (q (q (w 0x283c3a589af13b2 0x484358898d1826 0x45429e857b025a 0xddc023805d0b26) (w 0x59c01784b9002a 0x17c10e8459172a 0x13c316862508ce 0x3dc210842b00b2)) (q (w 0xec27d89b9005e 0x59c0218f5f0026 0x4e4c280e109f6 0x38400984ff1d39) (w 0x10f41a188be8027 0x4e00988b48077 0x4e009891f1169 0x10e18f85a105f5))) (q (q (w 0xf82027c21d04c1 0x8745004059843a 0x17e10e8b0a80bb 0x3a03ac21d1641) (w 0x874005400f843a 0x1e610e8c6e8017 0x33f2045c21d0ac1 0x87452c40a7843a)) (q (w 0x2ce10e89c88163 0x2cb2070c21d1c1d 0x8747514113843a 0x48610e8b16822b) (w 0x3b52096c21d0479 0x8741034173843a 0x67e10e82c4830b 0x3fa0d8c21d064d))))) (q (q (q (q (w 0x87420840ff843a 0x76e10e825083a7 0x2f5a0eec21d1a19 0x8741fe4207843a) (w 0x54e10e81528433 0x9a208bc21d022d 0x87413a422f843a 0x8f610e8e488473)) (q (w 0x273a121c21d1f51 0x8741604249843a 0x97e10e82c884a3 0x1cfa06cc21d01b1) (w 0x87413d4261843a 0x9a610e8f1284cb 0x109200bc21d002d 0x874069426b843a))) (q (q (w 0x4ae10e812a81a7 0x1ca13ac21d05b5 0x8740714073843a 0x9ee10e82cc81c7) (w 0x2c42149c21d0551 0x103453e421d843a 0x10e02182f68537 0xaa647d867b11fd)) (q (w 0xfa160c54318bd 0xc341a6403f86e6 0x1fc0938182858b 0xaa407c8eae824f) (w 0xf3407689848593 0x9c00583f10422 0x21a40d18370859b 0x1d6c438880503c6)))) (q (q (q (w 0x4cc09d8137023a 0xe4416683c1005e 0x10041d9836d071a 0x269c0c141378276) (w 0x23604681948277 0xe9428383eb02bd 0x18a405080a6832b 0xb3621483ac8347)) (q (w 0xb4631284a11a75 0x602067c1c1019d 0x68442642d396ca 0x2a6054880b0fca) (w 0x9f406e842300e9 0x99410487b081bb 0x2c08a8e028343 0x4563148f588017))) (q (q (w 0x2c2104c287165d 0x160a0cac1950852 0xe2132c9d3203e 0xbac13242d787be) (w 0x101c1a64265928a 0xb6e11a83c685b3 0xb7611e85690b2d 0xb260c081270591)) (q (w 0x2972174c2a90db9 0xaa43b042eb8552 0xc0615486da85f7 0xd4a0acc2a902b1) (w 0x4dc1e542a98552 0x3960d280e4826f 0x2a18dc0011b75 0x18c4075400b8d46))))))) (q (q (q (q (q (q (w 0xb3e01782ce81d7 0x14ea0d0c69f0341 0x10ac0a282210026 0xc9613e89848443) (w 0xc9e21583ad1309 0xf5c1ea841d1309 0xd4e02089a08687 0x1c4c186250686)) (q (w 0x14619380510856 0x234446b80d1119d 0x1ae40cd40d1917e 0xd5439e874b0f92) (w 0x6ec33182df01a2 0x16843128b9505ce 0x11340618b8903fa 0x3f4025811d1932))) (q (q (w 0x88400682ab0a7a 0x144058803b052e 0x5401783250856 0xee193813d08b2) (w 0xec02c839d07a1 0x3409e82ab00a2 0x116400a8327064a 0xee45a82970442)) (q (w 0x12e14b827d0a6d 0x1462f986d30bed 0x28e051862d014d 0x124c30680c3003d) (w 0x13641a28638803f 0x9c0e5832c8163 0x98c65d40278782 0xb5c0af40c38436)))) (q (q (q (w 0x43c05340d18206 0x4f607b81b4814f 0x266c04183010de9 0xfe2093c12713ca) (w 0xbda0cdc6d31bf6 0x3520dac3150616 0x2d406b40d59bc6 0xe9405b40d78a36)) (q (w 0x1f940d6882c816f 0x65c22b41ad8886 0x3fe40dc87488397 0x6e601981cb0bd6) (w 0x2a20e5c5a10779 0xcc0fec0fd009e 0x6e401981ef0372 0xcc0fe81ee8373))) (q (q (w 0xa84114824283fb 0x1cc2ca4221853e 0x4ac2cc40738ab2 0x21c2095c1970b2a) (w 0x874117850b0886 0x6e4095851b00ea 0x63c086807314f6 0x17aa039c033032e)) (q (w 0x4d41a88781035e 0x6e40198073028a 0x1ce13e819714f6 0x7cc0f881af1d9d) (w 0x10dc438412b83ea 0x29ec0dc80331486 0x5160fe8073032e 0x5140cb855101e1))))) (q (q (q (q (w 0x1ce0fe80730066 0x3520a2c03304cd 0xbfa0d7c145032e 0x514019819700d2) (w 0x8ac01b4069835e 0x16201bc0bd0182 0x1a407840bd96ae 0x42ca40698066)) (q (w 0x6be03a827b0183 0x6bc0d6c1ad0bd5 0x6b20d7c1970066 0x65c11e41ad8066) (w 0x4c403580d68453 0x1ac248887080d7 0x15ac6f1859b0bd6 0x8a40dc8033032e))) (q (q (w 0x126c438406b835a 0x378c0dc803301af 0x1e41424229832e 0x8ac2b581ae8457) (w 0x4c439d8d890092 0x6b403581970452 0x165a024c06900e6 0xda035c1970002)) (q (w 0x65c28e80750896 0x25401485990372 0x22d2014c19700d6 0x65c0b0819710ee) (w 0x2560828a9480d7 0x2a9c3d080511da1 0x7c452087710562 0x79443681f503e6)))) (q (q (q (w 0x2e5404a887103d2 0x45c03580770126 0x11e40dc803301c2 0x12947318075095e) (w 0x1a40398029093e 0x65c06040298092 0x124252807500e6 0x19c01b405180d2)) (q (w 0x6e42cc851d00ea 0x14201bc197010e 0x1240148037093e 0x13c07e402980d2) (w 0xcc05480290066 0xa401981ef0052 0xfac00985008053 0x50c12c40379612))) (q (q (w 0x1260fe81970052 0xa40fe8d5d01ad 0x1460dc8033032e 0x3574438804f01e5) (w 0xcc0cb802903fa 0xa602480510372 0x6f417f4049828a 0x12412b80f101aa)) (q (w 0x65c01981fd0052 0x378c06781888053 0x12652a81c108ae 0x14628280b30a0d) (w 0x102a033c2451729 0xf8c55e40698a7a 0x23bc0df897880d7 0x21e19f85ea80e7)))))) (q (q (q (q (q (w 0x2a7c247807716f5 0x24e28489490ff6 0x1a6460d82b705f5 0x14fc2a086950a26) (w 0x266c6338b79131a 0x1da418440958252 0x31c65b897d06de 0x49c17d83e3019a)) (q (w 0x145c2898505186a 0x1424348868d0d2a 0x14fc04a80f70cfe 0x25624182310a82) (w 0xf8c51a82f10a0d 0x254725837d0f06 0x2ce0bf8b94812b 0x30623d854f0b09))) (q (q (w 0xce437281590551 0x2e52060c3410182 0x2ec00d40c7882a 0x1aac305838704a2) (w 0x25ba00dc03b0852 0x4ba05dc91308d2 0x4e40eb81e703d2 0x35613e82970ac6)) (q (w 0xc205dc0bb11a9 0x188c0d040d783a6 0x244053803481e7 0x9b4036409181d6) (w 0xcf41d78e1d0c72 0x200c40c85c50676 0x1b619f881d102a 0x5e3f981cf002d)))) (q (q (q (w 0xde0ee80b5006d 0x37a05ac1670069 0x13c0e780e1168a 0x4a480a40df8ada) (w 0xe82082c9d901d7 0x4744bc88430ac6 0xf0c54c4117823e 0x278c33d827d12d2)) (q (w 0x4144ec8117023a 0x43c01a410582f6 0xa9a093c12d022f 0x182c69186cd066a) (w 0x51610c87fa8273 0xd9c1b682070502 0x4e469186cd18ca 0x5665ca834f0c16))) (q (q (w 0x3e2405d85bf1d11 0x2bd4395815903be 0x47a087050e12 0x2e5449c89671226) (w 0x56631281ea8177 0x26141a78e4f0176 0x842848b7a8177 0xb84110416180ee)) (q (w 0x18ac1098def065e 0x214058417f821e 0x62648989730562 0x6245ca817f0009) (w 0x5ec020848302c2 0x586489897312ce 0x1d2c02781cd0ff1 0x3d04769898d0ff6))))) (q (q (q (q (w 0x244c4b989670562 0x2e5420a80048313 0x5ec0b089490312 0x25cc12f80928313) (w 0xa94366409387de 0x1fec1b682491a72 0x25bc7c48f871a8e 0x14f415880930c52)) (q (w 0x14240518b8d172a 0x59c08784b906ee 0x15fc02080070712 0x24e4b9834f1272) (w 0x15b408a807504d1 0xdb40e6823703da 0x4565ca815b0416 0x3a402182e301e9))) (q (q (w 0xbbc1d2810702d6 0x34ec1cf81510f1a 0x4543fd849f009e 0x2e54158817b0c52) (w 0x62404989491d52 0x2ec4b9834f1272 0xdcc0e7884281d3 0x3e1c6a382dd0ff6)) (q (w 0x3a44b78f8904d6 0x25247548b950562 0xd3c49c81890126 0x22d44c280bb12e6) (w 0x24e4ec810512f2 0x2f2c1c0800700b9 0x85402c801d088a 0x348c3668c6506ce)))) (q (q (q (w 0x188c30580f30272 0x76000834f1c9e 0x3fa40ef803d1261 0x744c2405d8cf6) (w 0x393c5ca831d00ba 0x103c45a8159069e 0x1fe403689d0803b 0x2a843a58123135e)) (q (w 0x1762eb8709131a 0x60c7f480850245 0xcfc08c405d80ba 0x206407b85090196) (w 0x1be428385010eda 0x13541f183f708fa 0x2af454287070972 0x13c40c1902304f2))) (q (q (w 0x392a036c419129a 0x13c4a08117072e 0x6ec16f803f1076 0x2a043c183110972) (w 0x2ee382898d1476 0x25620c84f10129 0x18418880ef0979 0x1bbc11d86ff0efa)) (q (w 0xba4064811b0872 0x20ec0e680750ee6 0x164c19f82c901f2 0x250440c80df01c2) (w 0x2ec0c080f7012a 0x1fcc036807f0106 0x221449884191806 0x26bc7f481df129a))))))))) (q (q (q (q (q (q (q (q (w 0x4278834f0cf6 0x7402e85a1079e 0x103c08289d90126 0x358a030c8b5130a) (w 0x14ac0ef877b047e 0x1c4c209862903c2 0x12341758d390122 0x14fc2a084791312)) (q (w 0x12e45ca8b8d0732 0x2d41c480a30a12 0x26bc4f18035022e 0x6c2036c67b129a) (w 0x306c3ae89a501ee 0x73469d839f00ee 0xcfc027849f0276 0x18a408a88190fe6))) (q (q (w 0xac433d894113c6 0x73203fc9af172a 0xb743f98d47039e 0x77c1358f87047e) (w 0x3aa45ca82b100fe 0x26bc498806d1282 0x103c1a789e30cf6 0x4144ec8093003a)) (q (w 0x24c3cb88b500c2 0x182c6328206803b 0x18423c823880c3 0x954097406198ca) (w 0x28ec03085a103be 0x9f404281830e0a 0xe1c5ca89851fd2 0xe240f3812e80c3)))) (q (q (q (w 0x18e031803b04fa 0x189400d85a1130a 0x155c06e401b80c2 0x5844a44061852e) (w 0x1764c2806100ba 0x3e2415880850519 0x1860bd8005172a 0x43c209806b0a0d)) (q (w 0x20ec2b180d50062 0x60c3828a3b007e 0x168409782df04fa 0x5c08784dc80d7) (w 0xd5441d836d01aa 0xb7c1e7827d007e 0x250200bc5a1025e 0x14240a68bf11c96))) (q (q (w 0x4b42188b07017a 0x1ba4511818101ee 0x1ec3f980170e86 0xf3c030867b00d6) (w 0x5ec7f4805d0b42 0x261413e801b135e 0x7a40768194802f 0xec1c480630b42)) (q (w 0x5e4c2827d002e 0x20c200dc1771729 0x7408289d9002e 0x9dc0184017916a) (w 0x2d5c283808b07c6 0xd40938117029a 0xd2a00ec27d02f6 0x16440a5803f8c1a))))) (q (q (q (q (w 0x176311807901a6 0x346404b815703c9 0xb2c640817f0666 0x2140cc874d172a) (w 0x2524039816300ee 0x24e418f86b100ba 0x17622c800106ea 0xbe415a82b90005)) (q (w 0x1d2c0d38c830ff2 0xb4c382898d1476 0x4a41ba837b1336 0xc847a080c68007) (w 0x1744b9800301ee 0xdd44ad85d7063a 0x235449c8129002e 0x1a4149405d881e))) (q (q (w 0xe6c0d3894905be 0x1c1411b8a3b02c6 0xdd418f899b05a6 0x33406140618252) (w 0x69c1ab8c811906 0x1c144c68a3b0e96 0x40b2034c12906ea 0x161428484790202)) (q (w 0x58c0238785170e 0x24e4358894904de 0x7c089812080d7 0xfac03581db036e) (w 0x60c03b80a700a2 0xc7c03080f700d2 0x24e4094837512b6 0x146314831d11aa)))) (q (q (q (w 0x10b420f81b102dd 0x1ac0cf806188e6 0x1a40c18077014e 0x1444b9800301ee) (w 0x175c02e89130c52 0xc744ad840f063e 0xdd449c8129116a 0x261400b86b111aa)) (q (w 0x276409489f080a3 0xdd416089bc80bb 0x1d2036c9f100d7 0x1e40698591007e) (w 0x1164000862300da 0x6ac0c1403f93b2 0xfc0638085135e 0x14402e89d906ea))) (q (q (w 0x404156403f802e 0x7c16882c300ea 0xc7c33d8fe90fe6 0x1b47278b950502) (w 0x27641ba805d063e 0x1dc0538060803f 0x3dc034819f0306 0x3fa44a686290006)) (q (w 0xc7c2eb89af0cf6 0x1b44f8831d0d62 0x17401f89d9003e 0x22d42078051002e) (w 0xea40db4003930a 0x11c4a4401f8c4a 0x1e346638b89003e 0xe4250862505a2)))))) (q (q (q (q (q (w 0x60c7a080771226 0x3dc03487fb135e 0x342c16982810562 0x24e40028ad7172a) (w 0xc74358817b12b6 0x1fca002c1df06ea 0x20ec19f804f00de 0x189c2c8808f0bd6)) (q (w 0x20ea01fc0d300f2 0xb545d487f3009e 0x2e5401f89af0bfa 0x116420c803d0002) (w 0x19ec4988375063a 0x1dc04e80b2807b 0xfac1f7801f0eba 0xfe498849d03aa))) (q (q (w 0x365c14e805b1aa5 0x2e54385862d02ee 0xa8c15e82b10fe6 0xfc4d785fd0132) (w 0x1ac01e8fe90072 0x77c002867b1262 0x3ac1ba831d0d62 0x103c001801713b2)) (q (w 0x12746be801e8007 0x22d40018984800b 0x157421781ca8007 0x7e14b88430f1a) (w 0x2a644a0803707cd 0x43c00f81270cf6 0x3fc09683ad0096 0x47c4c2811d04fa)))) (q (q (q (w 0x27640bd80030d62 0x98c060401f802e 0xd5464182f90436 0x263451d874b0f06) (w 0x60460d82d30e0a 0xde449895b06ea 0xc40bf8413042d 0x53404583e30b42)) (q (w 0x2d5c582850705da 0xdc07b812d160e 0xc7414b86b108b2 0x3172018c27d02f6) (w 0x2dc29e85090cc6 0x1e3416687b30862 0x18c1c485a101da 0xa5c01889130076))) (q (q (w 0x372018c27d06ea 0x10c2d0866319de 0x1f2c1aa82df025e 0xde13e82971476) (w 0x244a01ec4592081 0x10c410e803d01ae 0x32040c0833301ee 0x252401b874d0e0a)) (q (w 0xc613e83750062 0x168400e817f0385 0x10cc1c482ed1fd2 0x7613e8297006a) (w 0xdc3a680871901 0x1ac433d801d1282 0x7c4c2803106ea 0x22d4001801713b2))))) (q (q (q (q (w 0xb8410790508007 0x17a00bc32d065e 0x18a40cf8473083e 0x9f45ab8184803b) (w 0xe0018ff8803f 0xc018c0291309 0xde083815e8007 0xa24159807d1e91)) (q (w 0xfe0858930807b 0x2e52021c20f1729 0x27c5ca40478426 0x13e14380aa8097) (w 0x2e52028c24f1729 0xa1c317405d814a 0x1863168b9480bf 0xf72034c2951729))) (q (q (w 0x354c5ca406b850e 0x1be6e68b9480db 0x2e52039ca6f1729 0x39dc5ca407b9af6) (w 0x20e4f78b9480ff 0xc8a043c28717e5 0xa1c126408b850e 0x24620d8b94811f)) (q (w 0x2e52032c0651729 0xa1c11640118022 0x25614381d08127 0x2e5204bc24b1729) (w 0x2e45ca4099831a 0x27e06c8b94813b 0x96a051c1751729 0xa1c1ae40a5850e)))) (q (q (q (w 0x2ce7398b948157 0x2e5205acdeb1729 0x5f45ca40b784ea 0x2ee1238b948173) (w 0x2e5205ec2531729 0x5a45ca40c1818a 0x3166a68b948187 0x2e52064cdaf1729)) (q (w 0x5fc5ca4017802e 0x35604d8a5e819b 0x1ca03cc00100f1 0xc4dc40d78282) (w 0x6c1a940038066 0x1b206cc0c7116a 0x18401d807f01ae 0x2ec04f403b80ba))) (q (q (w 0x1840ff407f80c2 0x1841f98096813f 0x2f40cf82fc812f 0x261403082d7021a) (w 0x36445a801b0006 0x274745409f813e 0x174086819313e6 0x3c0bc807e813b)) (q (w 0x1b2007c09f00ca 0xe603080970072 0xf9400982bf00b1 0x1b641d880730842) (w 0x34007809d0626 0x1684002803b0072 0x7ac01983df0036 0xc02e8061013e))))))) (q (q (q (q (q (q (w 0xd1c600400d916a 0x3fe2007c109011a 0x43400e40138066 0x40c17782088037) (w 0x6c06a801d859e 0x3400180411342 0x68c4c2401b916a 0x22d4001801b0212)) (q (w 0x28404d801c8037 0x22d400680030036 0x4c40e68d468037 0x43418b8b9f023a) (w 0x2614158823f05ae 0xc1c789af13b2 0x6c45a801303be 0x1c7c016400d801a))) (q (q (w 0x5540e28c451352 0x26140b38d5b00c6 0x42405084cf15be 0xc00680070012) (w 0xc445a801b0b42 0x2431281fe8013 0x1457b8192801b 0x2e7c04d82fd0262)) (q (w 0x7ac16b810d062e 0xe3c019800d130a 0xc45a80090c4a 0x3602b8818800b) (w 0x1405080a71309 0x243128003116a 0xd3412e806e800b 0x1ec170800992b2)))) (q (q (q (w 0x1c02580cd0466 0x6e01980d10082 0x22d200ec04b0199 0x6e4c280030036) (w 0x1424199838b1fd1 0x43413e84312082 0x27cc0678c00805b 0x259c05880771236)) (q (w 0xb47f484830732 0x22d402080130562 0x2614002801b0006 0x22009c9a1135e) (w 0x2c1400f8417036a 0x22d413e810d2082 0x261414b80050066 0x322004c0030026))) (q (q (w 0xe9c05982cf0212 0x88c16c401b838a 0xb3c0aa80b4805b 0xcb402182d88073) (w 0x102418c830f0662 0x1c201dc033069e 0xec41840578876 0xe40038b0700ae)) (q (w 0x6c06385a103be 0x408680d10106 0x26147fc89af13b2 0x1401988b51fd2) (w 0x1e00480030026 0xef2004c0b51bd9 0x146c02f85a103d6 0x9f40868431003e))))) (q (q (q (q (w 0x154027401b852e 0x4d45c883790a72 0x379200fc1c50ab2 0x1d41aa80db06da) (w 0xb3c3a580210e7a 0xb7c17083770772 0x2c14199811d0262 0x2b4073818f0126)) (q (w 0x27640028013038a 0x22d44c280d1021a 0x1c4d782b10006 0x1fea010c0331ff2) (w 0x29e201dc67b007a 0x2d6c03e8355164e 0x26ac39e803b0fe6 0x840e687f90e96))) (q (q (w 0x34400d82b1060a 0x3fe44d789d9021a 0x4c01989851fd2 0x22d40018007000a) (w 0x1f947b08024800f 0x1e01880068027 0x44200dc0351485 0x3c412b867514aa)) (q (w 0x4340964021832e 0x22d409a8985004b 0x47400c40358006 0x948208b07162a) (w 0x26140e6810d04fa 0xcc01a8ff913b2 0x6600188b5000a 0x19ec3f984850019)))) (q (q (q (w 0x24e4242818a801b 0x77c00687fb1236 0x1c1a78c8d0406 0x27640198ff91fd2) (w 0x74062400d800a 0xb3c004804b008e 0x4340038ef70186 0xa6449840098006)) (q (w 0x24e200ec67b12d2 0x743fd89791a36 0x3fe40028fe9001a 0x2402489d90066) (w 0xc00c898501a2 0x1e8c1044009916a 0x3c3a4400d960e 0x8fc18c8f5d001a))) (q (q (w 0x80c6fd81df0812 0x1c1a781eb191a 0x2614000810d1fd2 0x268400481cd000a) (w 0xc00c8ff913b2 0x592006c033116a 0x16145c380cb08fe 0x288c0ae8f15030e)) (q (w 0x49408d86ff0efa 0x256c4bc88431272 0x7340068aa3003a 0x261408689a10012) (w 0x647f48ff913b2 0x22d420780050066 0x256472640098006 0x1d482083370c2a)))))) (q (q (q (q (q (w 0x9f41fd80af043a 0xcc07182970862 0x1c1ec85a1000a 0x3882006c003021a) (w 0x1b341d18b2303ee 0xcc1a784090c2a 0xfc41d400f800e 0x3a9c39e87cb0cf6)) (q (w 0xd243be874b0e9a 0xccc151811b1902 0x17ec00b829b023a 0xe41a580990122) (w 0x43406881df1dee 0xcc7fc89d9039a 0x1d428e800f1062 0x1e40e280d30b22))) (q (q (w 0xf642d080050002 0x244c2800d0006 0x1c410688b5000e 0x14740e6800f1062) (w 0x34c0e2859100ea 0xc14006800100f2 0x3fe44ec898501a2 0xf642d081df1fd2)) (q (w 0x1401988b50012 0x60188003000e 0x51c00040038292 0x1e0a18000800b) (w 0x2004c3610001 0xd8c000400d8266 0x5e09f8000801f 0x200cc3650001)))) (q (q (q (w 0xdac000401d872a 0xd60d28000804b 0x201cc3c10001 0x144000403b80ce) (w 0xfe1ad8000807b 0x2023c3930001 0xeec000404986be 0x13e1e380008097)) (q (w 0x2028c3c90001 0x1ac0004055879a 0x1666e1800080af 0x202ec3ff0001) (w 0x100c00040618802 0x196763800080c7 0x2033c08b0001 0x3ec000406b95ca))) (q (q (w 0x1be15d800080db 0x2038c14f0001 0x6740004045808a 0x1de7a6800080e7) (w 0x203cc3cb0001 0x804000407b82a6 0x20e112800080ff 0x2045c2830001)) (q (w 0x9fc000408d8352 0x5600a80008123 0x204bc2c70001 0x6cc0004099860e) (w 0x27611a80008137 0x2011c0230001 0x294000402b8056 0x2861818000813f))))) (q (q (q (q (w 0x2052c0ab0001 0x39400040a7886a 0x2b60fd80008157 0x2040c0810001) (w 0x2dc00040af838e 0x2ce6d680008163 0x205ac0b90001 0x87c00040b78182)) (q (w 0x14e02980008173 0x205dc1370001 0xb6c000400b8016 0x60138000817b) (w 0x2a013c4590029 0x4bc4c24047808e 0x28c45a85a10072 0x6e00d878c8147))) (q (q (w 0x1cc05d80b118c5 0x8cc01b801b016a 0x2ac02e845907a6 0x168401a80150072) (w 0x6e45a80a3018e 0x6c01bc0b71309 0x8601082668037 0xfc039cc6305c9)) (q (w 0x1cc00c403f806a 0xa5c74c4019806a 0x9e01388b480e7 0x5cc02180111309) (w 0xec45a803900ca 0xf4c01f4043807a 0x22d401a80390116 0x1e402180c70b42)))) (q (q (q (w 0xb14195403f916a 0x147c5da402f805e 0x187411983d507b6 0x22d40018073016a) (w 0x124004803b018e 0x42001c01b007e 0xc05581eb00d2 0xf406385a1116a)) (q (w 0x1ba001c03f0012 0x22d4001806d07d2 0x3c01e80c70b42 0xfc0078203007e) (w 0x78c0f8802e8007 0xfa405889850466 0xd3c01c80610176 0x22d4001803f0b42))) (q (q (w 0xf4c00c4009818e 0x22d400480350072 0xdc00180c70b42 0x14ec02d80248007) (w 0x14a004c297155a 0x65c0c88cd50042 0x1c40958058801f 0x37a003c017000e)) (q (w 0x3f405480a103da 0x215c138838a8023 0x8dc08e8078802f 0x5c04281710276) (w 0x5e00182b1002a 0x29400080850279 0x5c00cc3330482 0x26bc00a80030562)))))))) (q (q (q (q (q (q (w 0x26200bc1ef1ff2 0x3d5c0c180f7023a 0xc04280150006 0x26344dc801b802a) (w 0x4400189d10e96 0x26bc7fc82b10032 0x5c0088003002a 0x2ea008c8b5191a)) (q (w 0x8141d58291046e 0x18c00081f903ee 0x26ba000c00300ae 0x1d2c000833313a2) (w 0x6c384898d0e56 0x26e400a8003010a 0x22d41ec80111ff2 0x81403140118062))) (q (q (w 0xac44e8828f0666 0x51432340178006 0x18c0528227022e 0x1ec19982a3055e) (w 0x7436183b5076e 0xc6c053809f06da 0x2684025805d025e 0x7ac04e8dfb011a)) (q (w 0xd4001816b135e 0x3fe400b89850072 0x1c244c6872b0e96 0xc008801b010a) (w 0x26e40f788b5002a 0x16841f68000802f 0x5c01c8011006a 0x1cac00a8003010a)))) (q (q (q (w 0x22d40f7801b0e12 0x84413040019372 0x66c048805500ce 0xc6c069807509f6) (w 0x37ec046804b025e 0xe4001804f017a 0x5c01a82f2802f 0x400888b50006)) (q (w 0x2e3446f4001930a 0x1425c83290a12 0x2c540228d41023a 0x15404c80230056) (w 0xa4056810d0102 0x4647088ab0002 0x1405983850131 0x446c540198072))) (q (q (w 0x168416c83ec8023 0x20402a832d0422 0x22401c8035021a 0x72439b80128037) (w 0x239c43881090326 0xf6403f88eb00a6 0x27401c800311b6 0x23bc00d80350daa)) (q (w 0x4600088ab0022 0x5b45a585a100b9 0x16c04380830322 0x2cc04d805104e6) (w 0x400180050032 0xa2a009c8b50072 0x1d2c00589ab046e 0x1544e882050422))))) (q (q (q (q (w 0xd6404a89af10d2 0x1fc0bd8003021a 0x1b4200dc0af0072 0xc540da85e91b76) (w 0x8441a6800b012e 0x10402a832d00d6 0x6c05589a117d2 0xd4001807f015e)) (q (w 0x22d401c80110002 0x1684016400b8026 0x40868055065a 0x2aa00ec8b50072) (w 0x2c00e80258b42 0x109a005c013116a 0xae41a892b05ea 0xee4551874d1ee2))) (q (q (w 0xac408e800d0666 0x4344d78099065a 0x5401c80350006 0x3864015402d9062) (w 0x1d343a98a2304ca 0x341998aa31eda 0xc04c832d023a 0x20c400a8039006a)) (q (w 0x22d4009800b005a 0x1682015c0010022 0x2ac0158be900fe 0x44000800b005a) (w 0x2e00988b50072 0x2c133800d001d 0x14e2005c8b50002 0x2cc04d805b0f52)))) (q (q (q (w 0x17405580050032 0xd4646801d0b42 0x3e45a80390002 0x43419685a107d9) (w 0xe0a009c039006a 0x27f405f82050546 0x1dc1ea844d061a 0x6440b6857d03b2)) (q (w 0x1341b6837f0106 0x8dc139805b010e 0x64059809b0012 0xc01c8035000a) (w 0x22d4005800f07b2 0x13a004c0010022 0x4c00480ab1bf6 0x2c007800107b2))) (q (q (w 0x39ac0104009916a 0x4004819704ce 0x11a004c8b50022 0x17b402a80610422) (w 0x6416780ab0212 0x27401c807f0036 0x4400081eb00be 0x1d22005c003116a)) (q (w 0x814199840500fa 0x25402a832d060a 0xe4001810d135e 0x1a143f4401b802a) (w 0x26ac147807d0fe6 0x3db40e4874b0e6e 0x24c10283330326 0x2fa402a80b9065a)))))) (q (q (q (w 0x1fc00c801b0156 0x5600180150072 0xeac1c182050619 0x9cc1b6801f0e6e) (w 0x2cc04d8b49046e 0xe401a80050032 0x5400980250006 0x22d400880010016)) (q (w 0x38c03b400b8012 0x37ec04680ab000a 0xd400b800f009e 0x2445a80390002) (w 0x2fa40118192800b 0x6404780ab03d2 0x2601c800300fe 0x22c0c88273010d))) (q (w 0x110a001c00300f2 0xc00680070cea 0x2c0cb80290012 0x400888b5000a) (w 0x33004e 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1.H1 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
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
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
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
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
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
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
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
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1753 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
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
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1990 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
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
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2186 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2602 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2603 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2614 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2916 := (m.upC 56 0 [57, 58, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2957 := (m.upC 56 1 [60, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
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
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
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
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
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
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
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
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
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
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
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
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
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
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h59 h76 h95 h97 h111 h115 h124 h128
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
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
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2542921 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z3919 u76 76),(R u1 Z9 1),(R u1 Z9 1)⟩,(R u82 Z914 82),(R u98 Z1827 98),Z2767⟩,⟨⟨Z317,Z4003,Z317,Z317⟩,(R u82 Z1120 82),Z2018,(R u63 (R u59 Z3029 59) 63)⟩,⟨⟨Z536,Z4103,Z536,Z536⟩,(R u18 Z1299 18),(R (R Z2217 u111 111) u123 123),Z3458⟩,⟨(R (R Z747 u31 31) u47 47),Z1516,(R (R Z2456 u47 47) u64 64),Z3756⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z3938 u76 76) u124 124),(R u65 Z125 65),(R u65 Z125 65)⟩,(R u82 Z997 82),Z1882,Z2805⟩,⟨⟨Z344,(R Z4028 u115 115),Z344,Z344⟩,(R Z1181 u95 95),Z2047,(R u127 Z3153 127)⟩,⟨⟨Z622,Z4119,Z622,Z622⟩,(R u59 Z1361 59),(R (R Z2275 u76 76) u124 124),Z3506⟩,⟨Z782,Z1546,(R (R Z2537 u97 97) u115 115),Z3813⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3958,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1046,(R u34 Z1922 34),(R Z2907 u128 128)⟩,⟨⟨Z403,Z4053,Z403,Z403⟩,Z1212,Z2093,Z3212⟩,⟨⟨Z657,(R Z4135 u115 115),Z657,Z657⟩,Z1418,Z2331,Z3594⟩,⟨Z805,Z1646,(R u59 Z2614 59),Z3860⟩⟩,⟨⟨⟨(R Z270 u2 2),Z3977,(R Z270 u2 2),(R Z270 u2 2)⟩,Z1076,(R (R Z1983 u47 47) u55 55),(R Z2964 u123 123)⟩,⟨⟨(R u65 Z447 65),Z4070,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1254,(R u98 Z2148 98),Z3325⟩,⟨⟨Z700,(R Z4153 u115 115),Z700,Z700⟩,Z1490,Z2364,Z3641⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 (R (R Z1745 u66 66) u97 97) 98),(R (R Z2726 u55 55) u61 61),Z3901⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3924 u76 76),(R u65 Z25 65),(R u65 Z25 65)⟩,Z935,(R u98 Z1837 98),Z2779⟩,⟨⟨Z329,Z4007,Z329,Z329⟩,Z1132,Z2025,(R u63 (R u59 Z3037 59) 63)⟩,⟨⟨Z555,Z4107,Z555,Z555⟩,Z1311,Z2223,Z3464⟩,⟨Z751,Z1529,(R Z2461 u64 64),Z3761⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3944,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u82 Z1007 82),Z1892,(R u127 Z2846 127)⟩,⟨⟨Z348,Z4034,Z348,Z348⟩,Z1187,Z2054,(R u127 Z3163 127)⟩,⟨⟨Z634,Z4123,Z634,Z634⟩,Z1381,(R (R Z2300 u47 47) u61 61),Z3538⟩,⟨Z786,Z1551,(R u34 (R u18 Z2557 18) 34),Z3823⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3964,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1057,(R u98 Z1937 98),Z2912⟩,⟨⟨(R u1 Z414 1),Z4057,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1217,Z2106,(R Z3225 u128 128)⟩,⟨⟨Z663,(R Z4139 u124 124),Z663,Z663⟩,(R (R Z1444 u76 76) u124 124),Z2337,Z3613⟩,⟨Z812,(R (R Z1656 u95 95) u128 128),Z2654,Z3873⟩⟩,⟨⟨⟨Z281,Z3982,Z281,Z281⟩,(R u18 Z1087 18),Z1990,Z2989⟩,⟨⟨Z455,Z4074,Z455,Z455⟩,Z1268,(R u98 Z2158 98),Z3337⟩,⟨⟨Z709,(R Z4157 u115 115),Z709,Z709⟩,(R Z1497 u95 95),Z2369,Z3684⟩,⟨(R u82 (R u65 Z866 65) 82),Z1763,Z2733,Z3907⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z3930 u76 76),(R u65 Z31 65),(R u65 Z31 65)⟩,Z951,Z1850,Z2787⟩,⟨⟨Z333,Z4012,Z333,Z333⟩,(R (R Z1155 u31 31) u55 55),Z2039,(R u59 Z3079 59)⟩,⟨⟨(R Z559 u76 76),Z4111,(R Z559 u76 76),(R Z559 u76 76)⟩,(R u82 Z1325 82),Z2236,Z3489⟩,⟨(R (R Z774 u95 95) u111 111),Z1534,Z2479,Z3765⟩⟩,⟨⟨⟨Z146,Z3950,Z146,Z146⟩,(R u82 Z1011 82),(R Z1899 u97 97),Z2859⟩,⟨⟨Z353,Z4041,Z353,Z353⟩,Z1191,Z2058,Z3177⟩,⟨⟨Z646,(R Z4127 u115 115),Z646,Z646⟩,(R (R Z1393 u95 95) u123 123),Z2320,Z3553⟩,⟨Z790,Z1620,(R u98 (R u82 Z2583 82) 98),Z3829⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3969,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1064,(R u98 Z1944 98),Z2947⟩,⟨⟨(R u1 Z423 1),Z4061,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1225,Z2117,(R Z3229 u128 128)⟩,⟨⟨Z667,Z4143,Z667,Z667⟩,Z1455,Z2345,Z3617⟩,⟨Z819,(R u34 (R u1 Z1669 1) 34),Z2692,Z3878⟩⟩,⟨⟨⟨Z293,Z3988,Z293,Z293⟩,(R u82 Z1103 82),(R Z2006 u111 111),Z3001⟩,⟨⟨(R (R Z507 u66 66) u76 76),Z4078,(R (R Z507 u66 66) u76 76),(R (R Z507 u66 66) u76 76)⟩,Z1280,Z2170,Z3395⟩,⟨⟨Z719,Z4161,Z719,Z719⟩,Z1502,Z2375,Z3704⟩,⟨(R u82 Z901 82),(R (R Z1795 u97 97) u115 115),Z2748,Z3911⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),(R (R Z3934 u76 76) u115 115),(R u1 Z100 1),(R u1 Z100 1)⟩,(R u18 Z972 18),Z1866,Z2795⟩,⟨⟨Z340,Z4019,Z340,Z340⟩,(R Z1176 u95 95),Z2043,Z3091⟩,⟨⟨Z588,Z4115,Z588,Z588⟩,(R u82 Z1332 82),Z2247,Z3496⟩,⟨Z778,Z1539,(R (R Z2486 u111 111) u128 128),Z3801⟩⟩,⟨⟨⟨(R (R Z193 u66 66) u76 76),Z3954,(R (R Z193 u66 66) u76 76),(R (R Z193 u66 66) u76 76)⟩,Z1025,Z1905,(R (R Z2884 u55 55) u64 64)⟩,⟨⟨Z399,Z4046,Z399,Z399⟩,Z1200,Z2064,(R (R Z3200 u61 61) u64 64)⟩,⟨⟨Z651,(R Z4131 u124 124),Z651,Z651⟩,Z1406,(R Z2326 u111 111),Z3568⟩,⟨Z794,(R (R Z1631 u31 31) u64 64),(R u59 Z2602 59),Z3842⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3973,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1071,Z1958,(R Z2959 u123 123)⟩,⟨⟨(R u65 Z437 65),Z4065,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1230,(R u34 Z2126 34),Z3318⟩,⟨⟨Z688,Z4148,Z688,Z688⟩,(R (R Z1473 u31 31) u61 61),Z2359,Z3632⟩,⟨(R Z829 u76 76),(R u98 Z1737 98),Z2710,Z3896⟩⟩,⟨⟨⟨Z308,Z3996,Z308,Z308⟩,(R u82 Z1113 82),Z2011,(R u63 (R u59 Z3019 59) 63)⟩,⟨⟨Z513,Z4085,Z513,Z513⟩,(R u18 Z1290 18),Z2198,Z3434⟩,⟨⟨Z723,(R Z4167 u124 124),Z723,Z723⟩,Z1507,Z2379,Z3735⟩,⟨(R u82 Z907 82),(R u34 Z1802 34),Z2752,Z3915⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z3920 u76 76),(R u1 Z12 1),(R u1 Z12 1)⟩,(R u82 (R Z916 u66 66) 82),(R u98 Z1828 98),Z2768⟩,⟨⟨Z318,Z4004,Z318,Z318⟩,(R u82 Z1121 82),Z2019,(R u63 (R u59 Z3030 59) 63)⟩,⟨⟨Z550,Z4104,Z550,Z550⟩,(R u18 Z1303 18),(R (R Z2219 u111 111) u123 123),Z3460⟩,⟨(R (R Z748 u31 31) u47 47),Z1526,(R (R Z2458 u47 47) u64 64),Z3758⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z3939 u76 76),(R u65 Z126 65),(R u65 Z126 65)⟩,(R u82 Z998 82),Z1886,(R u127 Z2834 127)⟩,⟨⟨Z345,Z4030,Z345,Z345⟩,Z1182,Z2051,(R u127 Z3154 127)⟩,⟨⟨Z625,Z4120,Z625,Z625⟩,Z1369,Z2285,Z3517⟩,⟨Z783,Z1547,(R (R Z2538 u97 97) u115 115),Z3814⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z3959 u124 124),(R u1 Z206 1),(R u1 Z206 1)⟩,Z1048,(R u34 Z1924 34),(R Z2909 u128 128)⟩,⟨⟨Z404,Z4054,Z404,Z404⟩,Z1213,Z2094,Z3221⟩,⟨⟨Z658,Z4136,Z658,Z658⟩,Z1421,Z2332,Z3595⟩,⟨Z806,Z1649,Z2647,Z3861⟩⟩,⟨⟨⟨Z275,Z3978,Z275,Z275⟩,(R u18 Z1077 18),(R (R Z1984 u47 47) u55 55),Z2965⟩,⟨⟨(R u65 Z449 65),Z4071,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1259,(R u98 Z2151 98),Z3327⟩,⟨⟨Z701,(R Z4154 u115 115),Z701,Z701⟩,Z1493,Z2365,Z3661⟩,⟨(R u82 (R u65 Z859 65) 82),Z1746,Z2727,Z3902⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3925 u76 76),(R u65 Z26 65),(R u65 Z26 65)⟩,Z936,(R u98 Z1839 98),Z2781⟩,⟨⟨Z330,Z4008,Z330,Z330⟩,(R (R Z1151 u31 31) u55 55),Z2027,(R u59 Z3073 59)⟩,⟨⟨Z556,(R Z4108 u115 115),Z556,Z556⟩,(R u82 Z1316 82),Z2229,Z3465⟩,⟨Z755,Z1530,Z2472,Z3762⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3945,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u82 Z1008 82),Z1893,(R u127 Z2847 127)⟩,⟨⟨Z349,Z4035,Z349,Z349⟩,Z1188,Z2055,(R u127 Z3164 127)⟩,⟨⟨Z637,Z4124,Z637,Z637⟩,(R (R Z1389 u95 95) u123 123),(R (R Z2302 u47 47) u61 61),Z3540⟩,⟨Z787,Z1552,(R u34 (R u18 Z2560 18) 34),Z3826⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3965,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1058,(R u98 Z1938 98),(R u59 Z2916 59)⟩,⟨⟨(R u1 Z415 1),Z4058,(R u1 Z415 1),(R u1 Z415 1)⟩,Z1218,Z2109,(R Z3226 u128 128)⟩,⟨⟨Z664,Z4140,Z664,Z664⟩,(R (R Z1445 u76 76) u124 124),Z2339,Z3614⟩,⟨Z813,(R (R Z1657 u95 95) u128 128),Z2664,Z3874⟩⟩,⟨⟨⟨Z282,Z3984,Z282,Z282⟩,(R u18 Z1093 18),Z1991,Z2990⟩,⟨⟨Z459,Z4075,Z459,Z459⟩,Z1273,(R u98 Z2160 98),Z3339⟩,⟨⟨Z711,Z4158,Z711,Z711⟩,(R Z1499 u95 95),Z2370,Z3686⟩,⟨(R u18 Z891 18),Z1777,Z2738,Z3908⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R Z3931 u76 76),(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z960,Z1852,Z2788⟩,⟨⟨Z334,(R Z4013 u124 124),Z334,Z334⟩,Z1158,Z2040,(R u59 Z3080 59)⟩,⟨⟨(R Z560 u76 76),(R Z4112 u124 124),(R Z560 u76 76),(R Z560 u76 76)⟩,(R u82 Z1328 82),Z2240,Z3491⟩,⟨(R (R Z775 u95 95) u111 111),Z1535,(R (R Z2482 u111 111) u128 128),Z3773⟩⟩,⟨⟨⟨Z159,Z3951,Z159,Z159⟩,(R u82 Z1012 82),(R Z1900 u97 97),(R (R Z2880 u55 55) u64 64)⟩,⟨⟨Z377,Z4043,Z377,Z377⟩,Z1192,Z2059,Z3196⟩,⟨⟨Z647,Z4128,Z647,Z647⟩,Z1394,(R Z2323 u111 111),Z3559⟩,⟨Z791,(R (R Z1628 u31 31) u64 64),(R u98 (R u82 Z2586 82) 98),Z3830⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3970,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1065,(R u98 Z1948 98),Z2948⟩,⟨⟨(R u1 Z426 1),Z4062,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1226,(R u34 Z2119 34),(R u127 Z3254 127)⟩,⟨⟨Z668,Z4144,Z668,Z668⟩,(R (R Z1469 u31 31) u61 61),Z2356,Z3618⟩,⟨Z823,(R u34 (R Z1729 u2 2) 34),(R (R Z2695 u115 115) u124 124),Z3879⟩⟩,⟨⟨⟨(R Z296 u66 66),Z3993,(R Z296 u66 66),(R Z296 u66 66)⟩,(R u82 Z1107 82),(R Z2008 u111 111),(R Z3013 u124 124)⟩,⟨⟨(R (R Z509 u66 66) u76 76),Z4079,(R (R Z509 u66 66) u76 76),(R (R Z509 u66 66) u76 76)⟩,Z1282,(R u59 Z2173 59),Z3403⟩,⟨⟨Z720,(R Z4163 u124 124),Z720,Z720⟩,Z1503,Z2376,Z3706⟩,⟨(R u82 Z902 82),(R (R Z1796 u97 97) u115 115),Z2749,(R Z3912 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),(R Z3935 u76 76),(R u65 Z115 65),(R u65 Z115 65)⟩,(R u18 Z981 18),Z1874,Z2799⟩,⟨⟨Z341,Z4022,Z341,Z341⟩,(R Z1177 u95 95),Z2044,(R Z3097 u64 64)⟩,⟨⟨Z590,Z4116,Z590,Z590⟩,Z1337,Z2250,Z3498⟩,⟨Z779,Z1540,(R Z2487 u128 128),Z3803⟩⟩,⟨⟨⟨Z194,(R Z3955 u115 115),Z194,Z194⟩,Z1032,(R u34 Z1906 34),Z2889⟩,⟨⟨Z400,(R Z4048 u124 124),Z400,Z400⟩,Z1201,Z2083,(R (R Z3201 u61 61) u64 64)⟩,⟨⟨Z652,Z4132,Z652,Z652⟩,Z1407,(R Z2328 u111 111),Z3582⟩,⟨Z795,(R Z1632 u64 64),(R u59 Z2603 59),Z3848⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3974,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1072,Z1971,(R Z2960 u123 123)⟩,⟨⟨(R u65 Z441 65),Z4067,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1231,(R u34 Z2131 34),Z3319⟩,⟨⟨Z693,(R Z4149 u124 124),Z693,Z693⟩,Z1478,Z2361,Z3633⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1739 98),(R (R Z2721 u55 55) u61 61),Z3897⟩⟩,⟨⟨⟨Z309,Z3998,Z309,Z309⟩,(R u82 Z1114 82),Z2013,(R u63 (R u59 Z3023 59) 63)⟩,⟨⟨Z517,(R Z4091 u115 115),Z517,Z517⟩,(R u18 Z1293 18),Z2200,Z3439⟩,⟨Z724,Z1509,Z2380,Z3738⟩,⟨(R u82 Z909 82),(R u34 Z1810 34),Z2753,(R Z3916 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z3921 u76 76),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z917,(R u98 Z1829 98),Z2776⟩,⟨⟨Z320,(R Z4005 u115 115),Z320,Z320⟩,Z1126,Z2020,(R u63 (R u59 Z3035 59) 63)⟩,⟨⟨Z551,Z4105,Z551,Z551⟩,(R u18 Z1306 18),(R (R Z2221 u111 111) u123 123),Z3462⟩,⟨(R (R Z749 u31 31) u47 47),Z1527,(R (R Z2459 u47 47) u64 64),Z3759⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3940,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u82 Z999 82),Z1887,(R u127 Z2840 127)⟩,⟨⟨Z346,(R Z4032 u124 124),Z346,Z346⟩,Z1184,Z2052,(R u127 Z3161 127)⟩,⟨⟨Z628,Z4121,Z628,Z628⟩,Z1370,(R (R Z2297 u47 47) u61 61),Z3521⟩,⟨Z784,Z1549,Z2541,Z3816⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3960,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1051,(R u98 Z1932 98),(R Z2910 u128 128)⟩,⟨⟨Z405,Z4055,Z405,Z405⟩,Z1215,Z2096,Z3222⟩,⟨⟨Z659,Z4137,Z659,Z659⟩,Z1425,Z2333,Z3596⟩,⟨Z807,(R (R Z1654 u95 95) u128 128),Z2652,Z3866⟩⟩,⟨⟨⟨Z276,(R Z3979 u124 124),Z276,Z276⟩,(R u18 Z1081 18),Z1985,Z2977⟩,⟨⟨(R u65 Z450 65),Z4072,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1262,(R u98 Z2154 98),Z3328⟩,⟨⟨Z706,(R Z4155 u115 115),Z706,Z706⟩,(R Z1495 u95 95),Z2367,Z3680⟩,⟨(R u82 (R u65 Z862 65) 82),Z1752,Z2729,Z3903⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z3928 u76 76),(R u65 Z28 65),(R u65 Z28 65)⟩,Z941,(R u98 Z1840 98),Z2782⟩,⟨⟨Z331,Z4009,Z331,Z331⟩,(R (R Z1153 u31 31) u55 55),Z2028,(R u59 Z3074 59)⟩,⟨⟨Z557,Z4109,Z557,Z557⟩,(R u82 Z1319 82),Z2230,Z3467⟩,⟨Z761,Z1532,Z2474,Z3763⟩⟩,⟨⟨⟨Z139,Z3946,Z139,Z139⟩,(R u82 Z1009 82),Z1894,(R u127 Z2852 127)⟩,⟨⟨Z350,Z4038,Z350,Z350⟩,Z1189,Z2056,(R u127 Z3165 127)⟩,⟨⟨Z638,Z4125,Z638,Z638⟩,(R (R Z1390 u95 95) u123 123),Z2309,Z3542⟩,⟨Z788,Z1606,(R u34 (R u18 Z2561 18) 34),Z3827⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3966,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1059,(R u98 Z1942 98),Z2922⟩,⟨⟨(R u1 Z420 1),(R Z4059 u115 115),(R u1 Z420 1),(R u1 Z420 1)⟩,Z1222,(R Z2112 u97 97),(R Z3227 u128 128)⟩,⟨⟨Z665,(R Z4141 u115 115),Z665,Z665⟩,(R (R Z1446 u76 76) u124 124),Z2341,Z3615⟩,⟨Z817,(R u34 (R u1 Z1663 1) 34),Z2665,Z3875⟩⟩,⟨⟨⟨Z287,Z3986,Z287,Z287⟩,(R u18 Z1094 18),Z1996,Z2997⟩,⟨⟨Z460,Z4076,Z460,Z460⟩,Z1274,(R u98 Z2161 98),Z3341⟩,⟨⟨Z713,Z4159,Z713,Z713⟩,Z1500,Z2371,Z3697⟩,⟨(R u18 Z894 18),Z1781,Z2739,Z3909⟩⟩⟩,⟨⟨⟨⟨Z88,(R Z3932 u76 76),Z88,Z88⟩,(R Z966 u115 115),Z1854,Z2793⟩,⟨⟨Z335,(R Z4014 u124 124),Z335,Z335⟩,Z1168,Z2041,(R u59 Z3081 59)⟩,⟨⟨(R Z562 u76 76),Z4113,(R Z562 u76 76),(R Z562 u76 76)⟩,(R u82 Z1329 82),Z2241,Z3493⟩,⟨(R (R Z776 u95 95) u111 111),Z1536,(R (R Z2484 u111 111) u128 128),Z3774⟩⟩,⟨⟨⟨Z186,Z3952,Z186,Z186⟩,Z1021,(R Z1901 u97 97),(R (R Z2881 u55 55) u64 64)⟩,⟨⟨Z378,(R Z4044 u115 115),Z378,Z378⟩,Z1197,Z2060,(R (R Z3198 u61 61) u64 64)⟩,⟨⟨Z648,Z4129,Z648,Z648⟩,Z1400,(R Z2324 u111 111),Z3560⟩,⟨Z792,(R (R Z1629 u31 31) u64 64),(R u98 (R u82 Z2587 82) 98),Z3831⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3971,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1069,(R u98 Z1949 98),Z2957⟩,⟨⟨Z429,(R Z4063 u124 124),Z429,Z429⟩,Z1228,(R u34 Z2122 34),(R (R u127 (R (R (R Z3263 u95 95) u111 111) u123 123) 127) u128 128)⟩,⟨⟨Z669,Z4145,Z669,Z669⟩,(R (R Z1470 u31 31) u61 61),Z2357,Z3619⟩,⟨(R Z825 u76 76),(R u98 Z1735 98),(R (R Z2697 u115 115) u124 124),Z3881⟩⟩,⟨⟨⟨(R Z299 u66 66),Z3994,(R Z299 u66 66),(R Z299 u66 66)⟩,(R u82 Z1108 82),(R Z2009 u111 111),(R Z3015 u124 124)⟩,⟨⟨(R (R Z511 u66 66) u76 76),Z4081,(R (R Z511 u66 66) u76 76),(R (R Z511 u66 66) u76 76)⟩,Z1286,(R u59 Z2180 59),Z3424⟩,⟨⟨Z721,Z4164,Z721,Z721⟩,Z1504,Z2377,Z3726⟩,⟨(R u82 Z903 82),Z1799,Z2750,Z3913⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),(R Z3936 u76 76),(R u65 Z117 65),(R u65 Z117 65)⟩,(R u18 Z983 18),Z1880,Z2802⟩,⟨⟨Z342,Z4025,Z342,Z342⟩,(R Z1179 u95 95),Z2045,(R u127 Z3151 127)⟩,⟨⟨Z618,Z4117,Z618,Z618⟩,Z1341,Z2254,Z3500⟩,⟨Z780,Z1541,Z2488,Z3806⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3956,(R u1 Z195 1),(R u1 Z195 1)⟩,Z1037,(R u34 Z1917 34),Z2898⟩,⟨⟨Z401,Z4049,Z401,Z401⟩,Z1202,Z2088,Z3209⟩,⟨⟨Z653,Z4133,Z653,Z653⟩,Z1412,Z2329,Z3589⟩,⟨Z796,Z1643,(R u59 Z2608 59),Z3849⟩⟩,⟨⟨⟨Z244,(R Z3975 u115 115),Z244,Z244⟩,Z1074,(R (R Z1979 u47 47) u55 55),(R Z2961 u123 123)⟩,⟨⟨(R u65 Z443 65),Z4068,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1234,(R u34 Z2137 34),Z3321⟩,⟨⟨Z694,(R Z4150 u124 124),Z694,Z694⟩,Z1480,Z2362,Z3635⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1740 98),(R (R Z2722 u55 55) u61 61),Z3899⟩⟩,⟨⟨⟨Z310,Z3999,Z310,Z310⟩,(R u82 Z1115 82),Z2014,(R u63 (R u59 Z3024 59) 63)⟩,⟨⟨Z518,Z4093,Z518,Z518⟩,(R u18 Z1296 18),Z2205,Z3452⟩,⟨Z735,Z1510,Z2381,Z3739⟩,⟨(R u82 Z910 82),(R u34 Z1813 34),Z2755,Z3917⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),(R Z3923 u76 76),(R u65 Z24 65),(R u65 Z24 65)⟩,Z924,(R u98 Z1836 98),Z2778⟩,⟨⟨Z328,(R Z4006 u115 115),Z328,Z328⟩,Z1129,Z2021,(R u63 (R u59 Z3036 59) 63)⟩,⟨⟨Z554,Z4106,Z554,Z554⟩,(R u18 Z1308 18),(R (R Z2222 u111 111) u123 123),Z3463⟩,⟨(R (R Z750 u31 31) u47 47),Z1528,(R (R Z2460 u47 47) u64 64),Z3760⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3942,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u82 Z1000 82),Z1888,(R u127 Z2841 127)⟩,⟨⟨Z347,Z4033,Z347,Z347⟩,Z1185,Z2053,(R u127 Z3162 127)⟩,⟨⟨Z633,(R Z4122 u124 124),Z633,Z633⟩,Z1375,(R (R Z2299 u47 47) u61 61),Z3536⟩,⟨Z785,Z1550,(R u34 (R u18 Z2551 18) 34),Z3817⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3962,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1052,(R u98 Z1936 98),(R Z2911 u128 128)⟩,⟨⟨(R u1 Z408 1),Z4056,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1216,Z2102,(R Z3224 u128 128)⟩,⟨⟨Z660,Z4138,Z660,Z660⟩,(R (R Z1443 u76 76) u124 124),Z2335,Z3601⟩,⟨Z811,(R (R Z1655 u95 95) u128 128),Z2653,Z3868⟩⟩,⟨⟨⟨Z277,Z3980,Z277,Z277⟩,(R u18 Z1082 18),Z1987,Z2978⟩,⟨⟨(R u65 Z452 65),(R Z4073 u115 115),(R u65 Z452 65),(R u65 Z452 65)⟩,Z1265,(R u98 Z2157 98),Z3335⟩,⟨⟨Z707,(R (R Z4156 u115 115) u124 124),Z707,Z707⟩,(R Z1496 u95 95),Z2368,Z3682⟩,⟨(R u82 (R u65 Z864 65) 82),Z1753,Z2730,Z3906⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z3929 u76 76),(R u65 Z29 65),(R u65 Z29 65)⟩,Z948,(R u98 Z1841 98),Z2783⟩,⟨⟨Z332,Z4010,Z332,Z332⟩,(R (R Z1154 u31 31) u55 55),Z2031,(R u59 Z3075 59)⟩,⟨⟨Z558,Z4110,Z558,Z558⟩,(R u82 Z1323 82),Z2233,Z3488⟩,⟨(R (R Z773 u95 95) u111 111),Z1533,Z2476,Z3764⟩⟩,⟨⟨⟨Z141,Z3949,Z141,Z141⟩,(R u82 Z1010 82),Z1898,(R Z2855 u115 115)⟩,⟨⟨Z351,Z4040,Z351,Z351⟩,Z1190,Z2057,(R u127 Z3166 127)⟩,⟨⟨Z645,Z4126,Z645,Z645⟩,(R (R Z1392 u95 95) u123 123),Z2311,Z3543⟩,⟨Z789,Z1617,(R u98 (R u82 Z2577 82) 98),Z3828⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3967,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1063,(R u98 Z1943 98),Z2946⟩,⟨⟨(R u1 Z421 1),Z4060,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1223,(R Z2115 u97 97),Z3228⟩,⟨⟨Z666,(R Z4142 u115 115),Z666,Z666⟩,Z1447,Z2343,Z3616⟩,⟨Z818,(R u34 (R u1 Z1668 1) 34),Z2671,Z3877⟩⟩,⟨⟨⟨Z288,Z3987,Z288,Z288⟩,(R u18 Z1095 18),(R Z2005 u111 111),Z2998⟩,⟨⟨Z472,(R Z4077 u124 124),Z472,Z472⟩,Z1277,(R u98 Z2163 98),Z3375⟩,⟨⟨Z718,(R Z4160 u124 124),Z718,Z718⟩,Z1501,Z2374,Z3703⟩,⟨(R u18 (R Z900 u2 2) 18),Z1790,Z2747,Z3910⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),(R Z3933 u76 76),(R u1 Z99 1),(R u1 Z99 1)⟩,(R u18 Z971 18),Z1860,Z2794⟩,⟨⟨Z336,Z4016,Z336,Z336⟩,Z1171,Z2042,Z3085⟩,⟨⟨Z568,Z4114,Z568,Z568⟩,(R u82 Z1331 82),Z2242,Z3495⟩,⟨Z777,Z1538,(R (R Z2485 u111 111) u128 128),Z3800⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u76 76),Z3953,(R (R Z191 u66 66) u76 76),(R (R Z191 u66 66) u76 76)⟩,Z1023,(R Z1903 u97 97),(R (R Z2883 u55 55) u64 64)⟩,⟨⟨Z383,Z4045,Z383,Z383⟩,Z1198,Z2063,(R (R Z3199 u61 61) u64 64)⟩,⟨⟨Z650,Z4130,Z650,Z650⟩,Z1401,(R Z2325 u111 111),Z3561⟩,⟨Z793,(R (R Z1630 u31 31) u64 64),(R u59 Z2596 59),Z3832⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3972,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1070,Z1955,Z2958⟩,⟨⟨(R u65 Z434 65),Z4064,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1229,(R u34 Z2125 34),Z3317⟩,⟨⟨Z670,Z4146,Z670,Z670⟩,(R (R Z1471 u31 31) u61 61),Z2358,Z3620⟩,⟨(R Z828 u76 76),(R u98 Z1736 98),Z2700,(R Z3895 u76 76)⟩⟩,⟨⟨⟨Z300,Z3995,Z300,Z300⟩,(R u82 Z1109 82),(R Z2010 u111 111),(R Z3017 u124 124)⟩,⟨⟨Z512,Z4083,Z512,Z512⟩,Z1288,(R u59 Z2186 59),Z3427⟩,⟨⟨Z722,(R Z4165 u124 124),Z722,Z722⟩,Z1506,Z2378,Z3733⟩,⟨(R u82 Z906 82),(R u34 Z1800 34),Z2751,Z3914⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),(R Z3937 u76 76),(R u65 Z118 65),(R u65 Z118 65)⟩,(R u18 Z985 18),Z1881,Z2804⟩,⟨⟨Z343,Z4027,Z343,Z343⟩,(R Z1180 u95 95),Z2046,(R u127 Z3152 127)⟩,⟨⟨Z621,(R Z4118 u115 115),Z621,Z621⟩,(R u59 Z1351 59),(R (R Z2273 u76 76) u124 124),Z3505⟩,⟨Z781,Z1542,Z2512,Z3809⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3957,(R u1 Z200 1),(R u1 Z200 1)⟩,Z1038,(R u34 Z1918 34),(R Z2906 u128 128)⟩,⟨⟨Z402,Z4050,Z402,Z402⟩,Z1210,Z2091,Z3211⟩,⟨⟨Z656,Z4134,Z656,Z656⟩,Z1413,Z2330,Z3591⟩,⟨Z797,Z1644,(R u59 Z2609 59),Z3854⟩⟩,⟨⟨⟨Z247,Z3976,Z247,Z247⟩,Z1075,(R (R Z1982 u47 47) u55 55),(R Z2962 u123 123)⟩,⟨⟨(R u65 Z446 65),Z4069,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1235,(R u98 Z2145 98),Z3323⟩,⟨⟨Z695,Z4152,Z695,Z695⟩,Z1481,Z2363,Z3639⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1742 98),(R (R Z2724 u55 55) u61 61),Z3900⟩⟩,⟨⟨⟨Z315,Z4000,Z315,Z315⟩,(R u82 Z1119 82),Z2016,(R u63 (R u59 Z3025 59) 63)⟩,⟨⟨Z519,(R Z4099 u124 124),Z519,Z519⟩,(R u18 Z1297 18),Z2211,Z3456⟩,⟨(R Z745 u31 31),Z1513,Z2435,Z3741⟩,⟨(R u82 Z912 82),(R u98 Z1826 98),Z2762,(R Z3918 u76 76)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
