import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H3_R1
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
private def s2568065 : Store4 := (node (node (node (node (node (lf 155655) (lf 1630279) (lf 100065759117336) (lf 155655)) (node (lf 50029859676187) (lf 133605361361107) (lf 50029859676187) (lf 50029859676187)) (node (lf 12416524455) (lf 15705358563) (lf 12416524455) (lf 12416524455)) (node (lf 16443220149) (lf 7986798679) (lf 16443220149) (lf 16443220149))) (node (node (lf 13758603405) (lf 14027399305) (lf 113260301500446) (lf 13758603405)) (node (lf 6936696433977169445004) (lf 3468384250458863616022) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 12550791339) (lf 1925227) (lf 12550791339) (lf 12550791339)) (node (lf 3825655833) (lf 1941725) (lf 3825655833) (lf 3825655833))) (node (node (lf 114910844690577) (lf 7315529805) (lf 119858981978166) (lf 114910844690577)) (node (lf 18144022470673) (lf 119311374647496) (lf 18144022470673) (lf 18144022470673)) (node (lf 4058562945234340462606) (lf 7449960551) (lf 4058562945234340462606) (lf 4058562945234340462606)) (node (lf 1548349) (lf 3285391) (lf 1548349) (lf 1548349))) (node (node (lf 100615985504407) (lf 936862535504150670) (lf 119861129461846) (lf 100615985504407)) (node (lf 1482925) (lf 121510733455517) (lf 1482925) (lf 1482925)) (node (lf 11289920813158069854226) (lf 134156727894226) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 4228341807) (lf 3285391) (lf 4228341807) (lf 4228341807)))) (node (node (node (lf 1171597) (lf 127007486189767) (lf 128653061865496) (lf 1171597)) (node (lf 102815008792731) (lf 133055538430163) (lf 102815008792731) (lf 102815008792731)) (node (lf 11879653513) (lf 57731273252903) (lf 11879653513) (lf 11879653513)) (node (lf 4353710855362368126998) (lf 64878971519064) (lf 4353710855362368126998) (lf 4353710855362368126998))) (node (node (lf 43432789811215) (lf 1663051) (lf 126454441230366) (lf 43432789811215)) (node (lf 8117414155484147122316) (lf 119311441748119) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 4094042157) (lf 129758144512202) (lf 4094042157) (lf 4094042157)) (node (lf 101717107875993) (lf 134156258083004) (lf 101717107875993) (lf 101717107875993))) (node (node (lf 7674638256168252850316) (lf 14832771277) (lf 133053121708086) (lf 7674638256168252850316)) (node (lf 2214846481) (lf 4501428942933745811482) (lf 2214846481) (lf 2214846481)) (node (lf 96768768655502) (lf 7449927727) (lf 96768768655502) (lf 96768768655502)) (node (lf 11658617006051033448476) (lf 3227941) (lf 11658617006051033448476) (lf 11658617006051033448476))) (node (node (lf 100066162573463) (lf 1712209) (lf 1785946) (lf 100066162573463)) (node (lf 10847144907794660253702) (lf 14832803997) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 133603213615283) (lf 2007157) (lf 133603213615283) (lf 133603213615283)) (node (lf 4228243487) (lf 3219847) (lf 4228243487) (lf 4228243487)))) (node (node (node (lf 1269903) (lf 126457663258823) (lf 117658213859356) (lf 1269903)) (node (lf 120409073885339) (lf 14832804051) (lf 120409073885339) (lf 120409073885339)) (node (lf 15637749897) (lf 127008828350631) (lf 15637749897) (lf 15637749897)) (node (lf 100617327796375) (lf 8255332459) (lf 100617327796375) (lf 100617327796375))) (node (node (lf 11745239183) (lf 129206509478091) (lf 102266258800686) (lf 11745239183)) (node (lf 88521357615247) (lf 118761685827734) (lf 88521357615247) (lf 88521357615247)) (node (lf 12685025453) (lf 1941613) (lf 12685025453) (lf 12685025453)) (node (lf 4501284810151336230938) (lf 1007679) (lf 4501284810151336230938) (lf 4501284810151336230938))) (node (node (lf 117108525703317) (lf 8707854109071898132620) (lf 126456320278586) (lf 117108525703317)) (node (lf 88521357631641) (lf 120960977617098) (lf 88521357631641) (lf 88521357631641)) (node (lf 401455) (lf 60480387940400) (lf 401455) (lf 401455)) (node (lf 12685107373) (lf 3211559) (lf 12685107373) (lf 12685107373))) (node (node (lf 84122774184073) (lf 114912791199944) (lf 1884262) (lf 84122774184073)) (node (lf 127005875314855) (lf 6376087631) (lf 127005875314855) (lf 127005875314855)) (node (lf 133053390684339) (lf 134706416484532) (lf 133053390684339) (lf 133053390684339)) (node (lf 34088887451680) (lf 113259361976336) (lf 34088887451680) (lf 34088887451680)))) (node (node (node (lf 1663131) (lf 15638012103) (lf 128653330300956) (lf 1663131)) (node (lf 14698373275) (lf 16443449557) (lf 14698373275) (lf 14698373275)) (node (lf 129204361732267) (lf 127008761233574) (lf 129204361732267) (lf 129204361732267)) (node (lf 100617260679318) (lf 8255266875) (lf 100617260679318) (lf 100617260679318))) (node (node (lf 13892837519) (lf 14698537163) (lf 128654538260526) (lf 13892837519)) (node (lf 87971601793166) (lf 5973401673) (lf 87971601793166) (lf 87971601793166)) (node (lf 61026184060971) (lf 909419) (lf 61026184060971) (lf 61026184060971)) (node (lf 103366643826858) (lf 909407) (lf 103366643826858) (lf 103366643826858))) (node (node (lf 30238650343447) (lf 4058707078566841466894) (lf 119860592590926) (lf 30238650343447)) (node (lf 88521290514576) (lf 120410617757850) (lf 88521290514576) (lf 88521290514576)) (node (lf 97318524493969) (lf 4501537041969656250418) (lf 97318524493969) (lf 97318524493969)) (node (lf 516155) (lf 3293509) (lf 516155) (lf 516155))) (node (node (lf 7969822190145161576584) (lf 1728595) (lf 133056342933606) (lf 7969822190145161576584)) (node (lf 126456052383911) (lf 6375989279) (lf 126456052383911) (lf 126456052383911)) (node (lf 12685058227) (lf 974903) (lf 12685058227) (lf 12685058227)) (node (lf 1679561) (lf 126453501706256) (lf 1679561) (lf 1679561))))) (node (node (node (node (lf 92919001391241) (lf 56630687948871) (lf 117657945423896) (lf 92919001391241)) (node (lf 50031738724379) (lf 133605361377491) (lf 50031738724379) (lf 50031738724379)) (node (lf 11342766217) (lf 16242229475) (lf 11342766217) (lf 11342766217)) (node (lf 1499191) (lf 7986798647) (lf 1499191) (lf 1499191))) (node (node (lf 95118293082253) (lf 15638143177) (lf 117658348077086) (lf 95118293082253)) (node (lf 8117288054694580748428) (lf 4353854988144777773078) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 129205167055019) (lf 67627280851019) (lf 129205167055019) (lf 129205167055019)) (node (lf 466997) (lf 1941693) (lf 466997) (lf 466997))) (node (node (lf 6493974569610265067656) (lf 14027432139) (lf 1490998) (lf 6493974569610265067656)) (node (lf 2214846493) (lf 4501428942933745877066) (lf 2214846493) (lf 2214846493)) (node (lf 792729753094504590) (lf 7449960527) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 4094124061) (lf 3350935) (lf 4094124061) (lf 4094124061))) (node (node (lf 118208171548823) (lf 114363102478478) (lf 1753174) (lf 118208171548823)) (node (lf 12081004712) (lf 14832853197) (lf 12081004712) (lf 12081004712)) (node (lf 11289920815357093109778) (lf 134156727894194) (lf 11289920815357093109778) (lf 11289920815357093109778)) (node (lf 4228341791) (lf 3342709) (lf 4228341791) (lf 4228341791)))) (node (node (node (lf 1269901) (lf 127008023060679) (lf 86871887822876) (lf 1269901)) (node (lf 120407194837147) (lf 133055538446547) (lf 120407194837147) (lf 120407194837147)) (node (lf 15637815465) (lf 4353927054535982596166) (lf 15637815465) (lf 15637815465)) (node (lf 4353710855362368028694) (lf 64878971519032) (lf 4353710855362368028694) (lf 4353710855362368028694))) (node (node (lf 43433863553039) (lf 50033081294923) (lf 128653464518686) (lf 43433863553039)) (node (lf 8117414157133615890572) (lf 118211661586583) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 7315365933) (lf 129758144512170) (lf 7315365933) (lf 7315365933)) (node (lf 101717040857256) (lf 1007735) (lf 101717040857256) (lf 101717040857256))) (node (node (lf 7674638256168252833928) (lf 15906513101) (lf 113262180548666) (lf 7674638256168252833928)) (node (lf 2214830105) (lf 4501428942383386017818) (lf 2214830105) (lf 2214830105)) (node (lf 96218677297294) (lf 7449731119) (lf 96218677297294) (lf 96218677297294)) (node (lf 103916399665309) (lf 3260709) (lf 103916399665309) (lf 103916399665309))) (node (node (lf 117658348617879) (lf 5436465169) (lf 126458467762266) (lf 117658348617879)) (node (lf 10847144912192706764806) (lf 14832738461) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 133603213631667) (lf 1675403390463148084) (lf 133603213631667) (lf 133603213631667)) (node (lf 4094107697) (lf 86871082516496) (lf 4094107697) (lf 4094107697)))) (node (node (node (lf 1400975) (lf 126458200129735) (lf 119857237147676) (lf 1400975)) (node (lf 12550660251) (lf 16443416787) (lf 12550660251) (lf 12550660251)) (node (lf 1400875) (lf 127558852821190) (lf 1400875) (lf 1400875)) (node (lf 101167352135846) (lf 8255332443) (lf 101167352135846) (lf 101167352135846))) (node (node (lf 13892722831) (lf 13893214411) (lf 113261375242286) (lf 13892722831)) (node (lf 88521357582479) (lf 118211594469526) (lf 88521357582479) (lf 88521357582479)) (node (lf 11879686285) (lf 1639370194860736556) (lf 11879686285) (lf 11879686285)) (node (lf 4501284810151336165402) (lf 974959) (lf 4501284810151336165402) (lf 4501284810151336165402))) (node (node (lf 116560313385109) (lf 1695823) (lf 128655343566906) (lf 116560313385109)) (node (lf 88521357631633) (lf 990912328639266970) (lf 88521357631633) (lf 88521357631633)) (node (lf 3288719377) (lf 60480119504944) (lf 3288719377) (lf 3288719377)) (node (lf 12685107357) (lf 3162419) (lf 12685107357) (lf 12685107357))) (node (node (lf 119307280490633) (lf 114912791199888) (lf 1917034) (lf 119307280490633)) (node (lf 127005875364007) (lf 6376087583) (lf 127005875364007) (lf 127005875364007)) (node (lf 4094074931) (lf 974963) (lf 4094074931) (lf 4094074931)) (node (lf 34088887386144) (lf 117657408552976) (lf 34088887386144) (lf 34088887386144)))) (node (node (node (lf 1663147) (lf 13490512009) (lf 95668115193886) (lf 1663147)) (node (lf 981886983952629915) (lf 14564368533) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 12550774955) (lf 1908841) (lf 12550774955) (lf 12550774955)) (node (lf 1515577) (lf 8255135803) (lf 1515577) (lf 1515577))) (node (node (lf 13892968591) (lf 15772278987) (lf 102266795671606) (lf 13892968591)) (node (lf 87971601760398) (lf 5973401625) (lf 87971601760398) (lf 87971601760398)) (node (lf 4058562945784431853606) (lf 909415) (lf 4058562945784431853606) (lf 4058562945784431853606)) (node (lf 103366643826842) (lf 909375) (lf 103366643826842) (lf 103366643826842))) (node (node (lf 47830836387863) (lf 4058707078016750108686) (lf 1687630) (lf 47830836387863)) (node (lf 88521156264080) (lf 1810525) (lf 88521156264080) (lf 88521156264080)) (node (lf 97318323159184) (lf 134706483716307) (lf 97318323159184) (lf 97318323159184)) (node (lf 516151) (lf 3293511) (lf 516151) (lf 516151))) (node (node (lf 7969822190145161560200) (lf 50033618214931) (lf 133056611369066) (lf 7969822190145161560200)) (node (lf 126456052433063) (lf 1859683) (lf 126456052433063) (lf 126456052433063)) (node (lf 16443154611) (lf 7986896999) (lf 16443154611) (lf 16443154611)) (node (lf 1745097) (lf 128652524994576) (lf 1745097) (lf 1745097))))) (node (node (node (node (lf 110511187435657) (lf 12027736546106405347334) (lf 119856968712216) (lf 110511187435657)) (node (lf 50031738740763) (lf 119861130461395) (lf 50031738740763) (lf 50031738740763)) (node (lf 15637749927) (lf 16242262243) (lf 15637749927) (lf 15637749927)) (node (lf 65424633258023) (lf 7986667575) (lf 65424633258023) (lf 65424633258023))) (node (node (lf 1171471) (lf 14564270217) (lf 119857371365406) (lf 1171471)) (node (lf 8117414157133615939732) (lf 4353854988144777674774) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 15772016811) (lf 4501501009324950503466) (lf 15772016811) (lf 15772016811)) (node (lf 466985) (lf 1810621) (lf 466985) (lf 466985))) (node (node (lf 7674566190327676371080) (lf 14832738507) (lf 126456051843126) (lf 7674566190327676371080)) (node (lf 18144022437905) (lf 3468402267056396386330) (lf 18144022437905) (lf 18144022437905)) (node (lf 96768768688294) (lf 7449960495) (lf 96768768688294) (lf 96768768688294)) (node (lf 4094074909) (lf 3178789) (lf 4094074909) (lf 4094074909))) (node (node (lf 118209782161559) (lf 114363102445710) (lf 126458199326806) (lf 118209782161559)) (node (lf 1368103) (lf 121510733389981) (lf 1368103) (lf 1368103)) (node (lf 102816619602099) (lf 134156727763122) (lf 102816619602099) (lf 102816619602099)) (node (lf 4228309039) (lf 3252619) (lf 4228309039) (lf 4228309039)))) (node (node (node (lf 1400973) (lf 127008023109831) (lf 102265050841116) (lf 1400973)) (node (lf 12550643867) (lf 7852466261) (lf 12550643867) (lf 12550643867)) (node (lf 12416524425) (lf 4353927054535982596134) (lf 12416524425) (lf 12416524425)) (node (lf 4353710854812276670486) (lf 64878971387960) (lf 4353710854812276670486) (lf 4353710854812276670486))) (node (node (lf 43433863667727) (lf 58829979639883) (lf 133051511095326) (lf 43433863667727)) (node (lf 1302559) (lf 118761685926086) (lf 1302559) (lf 1302559)) (node (lf 11879686315) (lf 129758144315562) (lf 11879686315) (lf 11879686315)) (node (lf 1531963) (lf 1007727) (lf 1531963) (lf 1531963))) (node (node (lf 5570453523) (lf 14027432077) (lf 119859250413626) (lf 5570453523)) (node (lf 2214830097) (lf 121510733439179) (lf 2214830097) (lf 2214830097)) (node (lf 1450033) (lf 60480388137040) (lf 1450033) (lf 1450033)) (node (lf 12685107381) (lf 3309861) (lf 12685107381) (lf 12685107381))) (node (node (lf 117659959230615) (lf 114912858316945) (lf 128657491050586) (lf 117659959230615)) (node (lf 100617059377319) (lf 995415378645057692) (lf 100617059377319) (lf 100617059377319)) (node (lf 102266796671155) (lf 16443662549) (lf 102266796671155) (lf 102266796671155)) (node (lf 3825606689) (lf 100065222246416) (lf 3825606689) (lf 3825606689)))) (node (node (node (lf 1663119) (lf 14027399367) (lf 1277980) (lf 1663119)) (node (lf 14698143899) (lf 14295916693) (lf 14698143899) (lf 14698143899)) (node (lf 58827831894059) (lf 127558852821158) (lf 58827831894059) (lf 58827831894059)) (node (lf 101167352135830) (lf 8255332411) (lf 101167352135830) (lf 101167352135830))) (node (node (lf 113811198713999) (lf 14698520779) (lf 1425454) (lf 113811198713999)) (node (lf 720663361889681550) (lf 1777753) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 15906250925) (lf 15906726093) (lf 15906250925) (lf 15906250925)) (node (lf 4501284809600976371738) (lf 974943) (lf 4501284809600976371738) (lf 4501284809600976371738))) (node (node (lf 116560313417877) (lf 4058707078566841499718) (lf 133053390143546) (lf 116560313417877)) (node (lf 88521357598865) (lf 120960977617050) (lf 88521357598865) (lf 88521357598865)) (node (lf 401425) (lf 1990771) (lf 401425) (lf 401425)) (node (lf 12685058205) (lf 3277107) (lf 12685058205) (lf 12685058205))) (node (node (lf 6789122479188201341064) (lf 114912791167120) (lf 1982578) (lf 6789122479188201341064)) (node (lf 100067236446375) (lf 6376054863) (lf 100067236446375) (lf 100067236446375)) (node (lf 7852171315) (lf 974951) (lf 7852171315) (lf 7852171315)) (node (lf 34088618950688) (lf 119856431841296) (lf 34088618950688) (lf 34088618950688)))) (node (node (node (lf 909820593553129612) (lf 14564335817) (lf 100066161770526) (lf 909820593553129612)) (node (lf 1286173) (lf 9003002018649834406036) (lf 1286173) (lf 1286173)) (node (lf 129205167038635) (lf 860263) (lf 129205167038635) (lf 129205167038635)) (node (lf 3825655833) (lf 2007261) (lf 3825655833) (lf 3825655833))) (node (node (lf 113811198828687) (lf 15772377291) (lf 113261912113206) (lf 113811198828687)) (node (lf 87421510402190) (lf 119311441764505) (lf 87421510402190) (lf 87421510402190)) (node (lf 4058562945784431853582) (lf 909391) (lf 4058562945784431853582) (lf 4058562945784431853582)) (node (lf 103366643761306) (lf 778303) (lf 103366643761306) (lf 103366643761306))) (node (node (lf 47832447000599) (lf 113813078204559) (lf 126457662455886) (lf 47832447000599)) (node (lf 160532187676712) (lf 51133398229021) (lf 160532187676712) (lf 160532187676712)) (node (lf 1466419) (lf 134706483585203) (lf 1466419) (lf 1466419)) (node (lf 516143) (lf 3318163) (lf 516143) (lf 516143))) (node (node (lf 1269787) (lf 120410953392339) (lf 1269787) (lf 1269787)) (node (lf 3288670247) (lf 63229100089443) (lf 3288670247) (lf 3288670247)) (node (lf 12685090997) (lf 7986896983) (lf 12685090997) (lf 12685090997)) (node (lf 1745101) (lf 85772107743256) (lf 1745101) (lf 1745101))))) (node (node (node (node (lf 109962438246537) (lf 118211393167559) (lf 1245208) (lf 109962438246537)) (node (lf 10671595675) (lf 133055269994707) (lf 10671595675) (lf 10671595675)) (node (lf 12416589993) (lf 1892455) (lf 12416589993) (lf 12416589993)) (node (lf 4353710855362368127014) (lf 7986815033) (lf 4353710855362368127014) (lf 4353710855362368127014))) (node (node (lf 25840603766799) (lf 15638012041) (lf 1294366) (lf 25840603766799)) (node (lf 8117414157133615939724) (lf 4353854987594686316566) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 15772115115) (lf 4501501008774590709802) (lf 15772115115) (lf 15772115115)) (node (lf 466969) (lf 16443482301) (lf 466969) (lf 466969))) (node (node (lf 7674638247921714299016) (lf 15906480331) (lf 128655075131446) (lf 7674638247921714299016)) (node (lf 2214846489) (lf 4501428942933745877018) (lf 2214846489) (lf 2214846489)) (node (lf 96768768688270) (lf 7449927759) (lf 96768768688270) (lf 96768768688270)) (node (lf 4094009373) (lf 3195173) (lf 4094009373) (lf 4094009373))) (node (node (lf 118209782210711) (lf 113813011087502) (lf 133055269191766) (lf 118209782210711)) (node (lf 56628540203047) (lf 14832853149) (lf 56628540203047) (lf 56628540203047)) (node (lf 133602945179827) (lf 133605831098546) (lf 133602945179827) (lf 133602945179827)) (node (lf 4228309023) (lf 3187075) (lf 4228309023) (lf 4228309023)))) (node (node (node (lf 1663117) (lf 117661570236615) (lf 113260167282716) (lf 1663117)) (node (lf 14698127515) (lf 14564368595) (lf 14698127515) (lf 14698127515)) (node (lf 15637881001) (lf 4353927054535982366758) (lf 15637881001) (lf 15637881001)) (node (lf 101717107957927) (lf 64878166081592) (lf 101717107957927) (lf 101717107957927))) (node (node (lf 10671497359) (lf 120410416455883) (lf 100067235512366) (lf 10671497359)) (node (lf 88521357615255) (lf 118761685926038) (lf 88521357615255) (lf 88521357615255)) (node (lf 12684992683) (lf 129207784521898) (lf 12684992683) (lf 12684992683)) (node (lf 67624059232299) (lf 1007711) (lf 67624059232299) (lf 67624059232299))) (node (node (lf 99516339658901) (lf 15906611405) (lf 1523770) (lf 99516339658901)) (node (lf 2214797329) (lf 121510733439131) (lf 2214797329) (lf 2214797329)) (node (lf 3288719377) (lf 60480388137008) (lf 3288719377) (lf 3288719377)) (node (lf 103916399599773) (lf 3326245) (lf 103916399599773) (lf 103916399599773))) (node (node (lf 117659959279767) (lf 114912858284177) (lf 133055537627226) (lf 117659959279767)) (node (lf 127005338443943) (lf 6376087639) (lf 127005338443943) (lf 127005338443943)) (node (lf 133053122248883) (lf 16443662517) (lf 133053122248883) (lf 133053122248883)) (node (lf 34088887451696) (lf 102264245534736) (lf 34088887451696) (lf 34088887451696)))) (node (node (node (lf 1400987) (lf 14564270279) (lf 126454307012636) (lf 1400987)) (node (lf 120409073901723) (lf 14832836821) (lf 120409073901723) (lf 120409073901723)) (node (lf 102816082665643) (lf 127558852591782) (lf 102816082665643) (lf 102816082665643)) (node (lf 101167352037526) (lf 8255266907) (lf 101167352037526) (lf 101167352037526))) (node (node (lf 11745353871) (lf 129207314800843) (lf 126455514972206) (lf 11745353871)) (node (lf 87971601793174) (lf 5973401685) (lf 87971601793174) (lf 87971601793174)) (node (lf 1433647) (lf 15906726061) (lf 1433647) (lf 1433647)) (node (lf 103916399583387) (lf 974911) (lf 103916399583387) (lf 103916399583387))) (node (node (lf 1237015) (lf 4058707078566841499662) (lf 117661569302606) (lf 1237015)) (node (lf 88521290514584) (lf 120960977551514) (lf 88521290514584) (lf 88521290514584)) (node (lf 97318524526737) (lf 67627817787443) (lf 97318524526737) (lf 97318524526737)) (node (lf 12684992669) (lf 3277117) (lf 12684992669) (lf 12684992669))) (node (node (lf 7969714099905612644488) (lf 114912656949392) (lf 128658296356966) (lf 7969714099905612644488)) (node (lf 126455515512999) (lf 6376054815) (lf 126455515512999) (lf 126455515512999)) (node (lf 12416622771) (lf 974935) (lf 12416622771) (lf 12416622771)) (node (lf 178126521466952) (lf 1179664) (lf 178126521466952) (lf 178126521466952)))) (node (node (node (lf 10537279629) (lf 15638077641) (lf 102265185058846) (lf 10537279629)) (node (lf 121506840682651) (lf 1761367) (lf 121506840682651) (lf 121506840682651)) (node (lf 15772000427) (lf 15638003880) (lf 15772000427) (lf 15772000427)) (node (lf 466999) (lf 2007229) (lf 466999) (lf 466999))) (node (node (lf 114910844559497) (lf 1053962173398221003) (lf 117659958689846) (lf 114910844559497)) (node (lf 1318945) (lf 119311441666201) (lf 1318945) (lf 1318945)) (node (lf 4058562945784431820814) (lf 909359) (lf 4058562945784431820814) (lf 4058562945784431820814)) (node (lf 102816283967642) (lf 549504033107984446) (lf 102816283967642) (lf 102816283967642))) (node (node (lf 47832447049751) (lf 114363102478534) (lf 128656685744206) (lf 47832447049751)) (node (lf 1482921) (lf 14832853205) (lf 1482921) (lf 1482921)) (node (lf 63225878470707) (lf 133605898215603) (lf 63225878470707) (lf 63225878470707)) (node (lf 516127) (lf 3244397) (lf 516127) (lf 516127))) (node (node (lf 32437673631771) (lf 133605092925651) (lf 32437673631771) (lf 32437673631771)) (node (lf 11879653543) (lf 133606435250403) (lf 11879653543) (lf 11879653543)) (node (lf 12416622741) (lf 7986896951) (lf 12416622741) (lf 12416622741)) (node (lf 14228750536) (lf 86871619387416) (lf 14228750536) (lf 14228750536))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x10d223ec2830559 0x117223fc3f702a6 0x7fa240c33b067a 0x8541314483843a) (w 0xcfc21b448584ce 0xc7423844378676 0x12260098262890f 0x122e01a826d04c5)) (q (w 0x7fa246c2ff0625 0xdd41c4448f857e 0x76c2174389863a 0xe6c1df449183ba) (w 0x12560cf81868927 0xc7a24bc0e50619 0x90c2414499820a 0x9b413781fe8937))) (q (q (w 0x99c2428212893b 0xf241f283de893f 0x48c0a543338666 0xf7e073813a8793) (w 0x11321f2c15103e9 0x1192250c3970732 0x11a2251c37506ee 0x10fa252c46305de)) (q (w 0x1112253c37706f2 0xb5a254c37506f2 0x8e4255c2670022 0xc5c0878192895b) (w 0xbcc21344af81e2 0x45409e44b188d2 0x12d606483f68967 0xf141e9c3e707a5)))) (q (q (q (w 0x2f20b0c0dd02c2 0x54409d43e780ce 0x85410e82b0896f 0xdd418e838e8973) (w 0x12f607983148977 0x2e225fc1df03e5 0x7640f944c1807a 0xbbe17784248987)) (q (w 0x1316046808f0899 0xb5a263c20d04bd 0x123a117c2e3045e 0xe422d448f857a) (w 0x132e17a84628993 0x133622d82390039 0x115e21082f708ad 0x115c17c82f50845))) (q (q (w 0x133e1bc843c88af 0x134620e83850845 0x7fa269c0f30331 0x67c22144d585c6) (w 0x13661bb846289af 0x24c26dc0390171 0x58c1e083d489bb 0xddc21143c18796)) (q (w 0x138619e842089bf 0xf0e06e83c3079d 0x4841e7c03b0295 0x1396008814a89c7) (w 0x109a273c1db0839 0x5c0dc44e985ee 0x48421a44eb8376 0xe401b843289db))))) (q (q (q (q (w 0x13be09181448867 0x24c278c0370179 0x13d6091832c89e7 0x110a27bc1db0885) (w 0xccc06e44f986f2 0x13ee17f832a8667 0x13f6132801504bd 0x1284229839b08d9)) (q (w 0x106c0f184308943 0x7a40f0841e83c7 0xbbc21141e183c6 0xbdc179846083c7) (w 0xce421541e383c6 0xbde079831685df 0x6c218c0f30295 0x11440e1841688c3))) (q (q (w 0x1406090814a89ff 0x106a271c4e3083d 0x7d2281c1df03ba 0x13a4231450583be) (w 0x10b417e842a89d3 0xbf617e84728a0f 0x4840a3450988ea 0x7a409f450b8076)) (q (w 0xcfc19c84388a1b 0x6419683048873 0x14461a284728a1f 0x144e0fd81fd04ed) (w 0x10a28ac15f0361 0x2da28bc00d0026 0x6ea28cc06301a2 0x11a228dc17702fa)))) (q (q (q (w 0x15228ec45b05e2 0x9a41a8451f8536 0x148e0ce818a8a43 0x6ec292c1c103e1) (w 0x14a6072818a8a4f 0x5740af81bf089d 0x14b600c832e8a57 0x8dc133452f802e)) (q (w 0x4c00a832e8a63 0x14d60cf81f48a67 0x109a0c3c0e7030d 0x8dc29bc45b05f2) (w 0xb7c26a45398962 0x116a29dc2d109ab 0x4c40a3453d8996 0x3fc0a3453f825e))) (q (q (w 0xd6613c83588a83 0x14742a1c2530991 0x151e1b4838c8a8b 0xb622a4c3690715) (w 0x4040ca454b8506 0x834133454d81ee 0x154600882628a9f 0x98a2a9c29703fd)) (q (w 0x85c1574555807a 0x1566070815a8aaf 0x6d22adc24505a9 0xc741a7455d82ba) (w 0x158601e82668abf 0x6622b1c10101ed 0x151c1b2454d8a9a 0x159601780b88a8f)))))) (q (q (q (q (q (w 0x6322b3c16b037d 0x15a607383b5077a 0x99a2b5c217041d 0x70c261456d8032) (w 0x15c61d881f08adf 0xaca2b9c23704bd 0xf0406e45578aae 0xb620bac17506ae)) (q (w 0x5ac1b343578ab6 0x156e18883028783 0x15d610f8215062d 0x15de16a801905a1) (w 0xd760bd835d06e1 0xc9a1b8c0850591 0x8341594579845a 0x15062a0814a8af7))) (q (q (w 0xefa2a8c0190aa1 0x5ac1b1457d86ea 0xda40ae83648aff 0x160e09385668b03) (w 0x10ba2c2c0ff01ed 0xe405e442f83ce 0x162601c82668b0f 0xcbc2c5c2fb0615)) (q (w 0x163e1b683608b1b 0x7fa2c8c2110559 0x41c0cb4593866a 0x165e07883148b2b) (w 0x126618984990631 0x7da2ccc0850369 0x32c0f841f787b2 0x166e014825687b3)))) (q (q (q (w 0xdc22cec09905b1 0x20c16443718736 0x14414e459f8736 0xcac00d8328853b) (w 0x10be217841a8b43 0x13ea2d1c20d0559 0x169617f83290036 0x12c22d3c19d03e9)) (q (w 0x79c0c445458a8a 0x16ae19d834c8b53 0x3721e2c3c501b9 0xf2c06e43c7878e) (w 0x3761e680dc8797 0xf2a1e3c3e9078d 0xf741ed43cb87c2 0x7de1ee81f6879b))) (q (q (w 0xdc21aec29306b9 0x5c28742f385e6 0xae415b81f686e3 0xade1cb83be83ef) (w 0xb5a161c22d0585 0xa4c1b343db846a 0x17c2d443dd86c6 0xade1a182b687c3)) (q (w 0xefa1f4c26b0b35 0x20c163450f86f2 0x166e19e83be858f 0x9561a1822d04a9) (w 0x7fa2d4c31d0b55 0xa722d5c2e905d6 0xab214ec36d04fe 0x18c15845ad8512))))) (q (q (q (q (w 0x16c617f83288b5f 0x16ce1b6827f06c1 0xd8a2dac0650561 0x152a0b3c16706de) (w 0x8f416b45b7811e 0xcb22ddc0990b73 0x49c11e85bb0742 0xc6410c83148b7b)) (q (w 0x16fe04881ba8433 0x6fc0de817902dd 0x170e093832c8b83 0xdbe1b7816906c5) (w 0x49c2e2c08d0379 0x7ec10585ac8b8f 0x172e0b581928b93 0x173617282e103fd))) (q (q (w 0xc522e7c0250171 0x5dc0b845d181ea 0x126a2e9c199032e 0x924241449b851e) (w 0x5bc0dc4483852e 0x175e00180788bab 0x6ea2ecc24903fd 0x83418945db82d6)) (q (w 0x177e01982668bbb 0x1786263801504c9 0x21c05c45e3841a 0x6060c081ba8bcb) (w 0xcba2f3c5cd05ad 0x1262244c23b0912 0x7ec17645e98446 0xcc11d82628bd7)))) (q (q (q (w 0x7e40fe82c08bdb 0x99c00c80b88583 0x17c611d82668bdf 0x99a2f4c5e90625) (w 0x7fa2f9c22f0022 0x8e424245f58496 0x16be24785ae8bef 0xc322fcc0610175)) (q (w 0xc6c1a945fb85f6 0x17fe26b838a8bfb 0x111a300c3a50379 0xbc2f24603872e) (w 0x181e17f832e8c0b 0x122a304c15103e5 0x5e40df448b8462 0x6f2306c1bd0c17))) (q (q (w 0xa3c1b0460f8122 0xcf421e42998532 0xa6617f82988c23 0x52a309c03b04cd) (w 0x156a07cc54101f2 0x3bc18a455b86aa 0x185e07781448c2b 0x7fa164c22d0591)) (q (w 0xb5a30cc22f0412 0x81c258801109aa 0x976274853704ba 0x4fa30dc4d505a9) (w 0xbec193461d81ca 0x120c00882d2864f 0xb4e11c825f04ce 0x81c0ff824b0911))))))) (q (q (q (q (q (q (w 0x14e429b832909d2 0x14a629483188913 0x12c427482d30559 0x8e429d42d38a6e) (w 0x14dc16982070962 0x121c18542d389d2 0x14dc2f984b08617 0x1224284830a8a73)) (q (w 0x80410684710606 0x14dc1da83b90a72 0xb4c13e81ff0506 0x12aa185c4b109d2) (w 0x13a429b830b040e 0x12c429b82390962 0x97c12e82628617 0xb4c18582cd0a6e))) (q (q (w 0x121c1a9425d8962 0x9bc23f82690772 0xc2c12481ff0a6e 0x12c4169825d04fa) (w 0x18742ba448989d2 0x11fc1dc83bd0912 0x9bc1fb8435004e 0x9f4185824903fe)) (q (w 0x97425884e905a6 0x81c30984270a6e 0xb3412e824903fe 0x12c4169827d0616) (w 0xdc12ec4e90a6e 0x2fc0a6856e84df 0x97404a851c859b 0xef40ce81f085a7)))) (q (q (q (w 0x122613e861a8617 0x622255c1c30615 0x6761da83bd033a 0x101c033844300ae) (w 0x9bc16980bd00c6 0xb52258c25d0a7a 0x11d41418365073a 0x110c258815d02be)) (q (w 0xb4c05e851d00ce 0x12c612e853d04de 0x13a60de81c10615 0x101c258844f09da) (w 0x19c03180bf0886 0x14f416980bd0172 0x12c6137825d026e 0x1554242824d04ed))) (q (q (w 0x3542768239099a 0x93604b8253026e 0x93420380bf0615 0x97413784b1089e) (w 0x13360c881be849b 0x93422184ed0296 0x9bc09b8097017a 0x101a126c25d089e)) (q (w 0x19c03184430616 0x2f2185c0bf04ba 0x129418585098126 0x974227826f049a) (w 0x113c284825c849b 0x142627681bc8617 0x9bc09b830b015e 0x6f2185c25d089e))))) (q (q (q (q (w 0x70418545378242 0x24c05c424d849a 0x934185c44f04ba 0xa442ec424d84de) (w 0x85429cc2d905ae 0x2542b085550bb3 0x12c6258825d0472 0xd9c1b0817b02d9)) (q (w 0x5c16681468aab 0x97405e80bb049a 0x2f4043841504de 0x52a126c26f04ba) (w 0x126c15842cd802e 0x2fc2d3449b84ca 0x52c0a680170172 0x18c20383bd0292))) (q (q (w 0x129412e80670886 0x9be137824d0962 0x15c1da83bd0a45 0x19c2218063080e) (w 0x93425884a504ba 0x2e2126c26f01ca 0x9be28e825d012a 0xacc15782170421)) (q (w 0x148e14183668963 0xa0c1b0817b06cd 0x15840b683668ac3 0x4842e045618506) (w 0x65e07981968b83 0x3d22f7c0390bdd 0xc4e1898319020a 0x21c20a80cb0955)))) (q (q (q (w 0x18c03384070886 0x151405d80b90616 0x15ba185c4a504ba 0x150c12e44ab819a) (w 0x9722a1c25d0172 0x150e2a1830b012a 0x152c23a852b0339 0x110c20380150026)) (q (w 0x2dc02b806700c6 0x150c29e826f05a6 0xc5a0cec30b04ba 0x83418c426f8446) (w 0x99c2ec82628617 0x150e10581fe8a57 0x6522a2c20d0625 0x3dc06f810102e2))) (q (q (w 0x15742a645d98ba6 0xc1c03e83af077a 0x24c2278435022a 0x974126819d015e) (w 0x15760a884348a9b 0xf7c22145f3849a 0xee41de81150a9a 0x934049844f086a)) (q (w 0x16a21efc5f304ba 0x1544134832d0662 0x6400b83df08e6 0xf7e00c854f08e2) (w 0x169a2a6c15307dd 0x92413b45a782a2 0xf7c1f3844284ef 0xef42d345a984ba)))))) (q (q (q (q (q (w 0x10d42d4819d017e 0x974031824d080e 0xf7e1ef825d017a 0x15ea274c0bf09d1) (w 0x126e106854f0936 0xc5a187c0e7061d 0xb4c05e457b841a 0x1582169c3df04ba)) (q (w 0x19c1d783b9064e 0x10d408a81ad0452 0xb6411e8473049a 0x974169819d015e) (w 0x622193c3df0a3a 0x11d40af83af833e 0x15c1da83bd064e 0x97416980670886))) (q (q (w 0xc9c274844e864f 0x2bc28e82d90036 0x101c0338443033a 0xf7c12e82d300c6) (w 0x15a41898470864f 0x5e40de8127060a 0x93421a815d02de 0x110c0ce80af00ae)) (q (w 0xb4c155825d00ce 0xf7c28e83270506 0x6c1d282d682df 0x2bc0b781bf0376) (w 0x1474169825d033a 0xef41d740af87be 0x113c0af8057076a 0x110c1418475015e)))) (q (q (q (w 0xc9c12e82d300ce 0x1252057c3df0a3a 0x11c407383b5077a 0x1764221815f086a) (w 0x12c41418475049a 0x2bc0ce825d0166 0xb5a059c44f0a3a 0x2c400a80130c02)) (q (w 0x1474057819d04ba 0x82c15840b38166 0x82c2d780da82df 0x2cc26a82e305ce) (w 0x67405882d7005e 0x2bc00a851d04ba 0x2be12e80af0072 0x14aa058c2e705ad))) (q (q (w 0xa4416b40b38472 0x7d2126c59d050e 0x67405f83bd034e 0x105406884070be6) (w 0xb4e0ce825d0386 0x67405f85f30985 0xa44143419d85a6 0x132c264825c85a7)) (q (w 0x25c0594327815e 0x67422783270a7a 0x2be05784a504ba 0x186a0cec0e708e1) (w 0x7ca12ec1ff0502 0x85c1094327829e 0xcac123832e8427 0xac01683ea848f))))) (q (q (q (q (w 0x108401383f0875f 0x9ac1a943b5875e 0x7a40f2841c8773 0x6760ce844287bf) (w 0x10ba24ac011028d 0x12540de43df87be 0x12960ef84e6885f 0xa22264c1d101c5)) (q (w 0x83a167c2cf0522 0xbfc18a44cb8432 0x13a60be81b889cf 0x147608381010289) (w 0x6aa29ec1d10ba9 0xa4414245698202 0x16a619b832a8b4f 0x14fc0de41198232))) (q (q (w 0x77421a45af822e 0x13a60bb84e88bab 0x17ce08381010285 0x962300c093089d) (w 0x764227461b84d6 0x187e04981be8c3b 0x24c05c80130379 0x1e428f80748c43)) (q (w 0x8f404782d680eb 0x9cc0fc82748a3f 0xd240a8855e84e7 0x183e0e9860e84eb) (w 0x1232163c39b058d 0x16c2311c223042e 0xefa118c231066a 0x106c0f0839b067e)))) (q (q (q (w 0xcbc0938125083e 0xa0421281e30476 0x8c40ff858f05fe 0xbfc106820909be) (w 0x8c611e828483c7 0x3c02383af04b5 0x3bc20d82290a66 0xcdc27080e301fe)) (q (w 0x8c41b0836702f6 0x82c10d821908ae 0x108410081fb042a 0xbfc00d832b03c6) (w 0x7fc2d9820e82f7 0xbfc00d824702f6 0xbfc2d9417b83c6 0x16c40f1820f0b26))) (q (q (w 0x534023420f82f6 0xd2c0a0813b076a 0x49c006841b03c2 0x44c2108533024a) (w 0x86c10a817b065e 0x83c10c80e503c6 0x59c071413b85fe 0x414092811f0626)) (q (w 0x4ec24682ff0632 0x9ac02383ea823f 0x13841a7834d029a 0x14cc11d800f0842) (w 0xc6c18f821f044e 0x4ec2468319020a 0x47c1958331065e 0x87c18f404785fe)))))))) (q (q (q (q (q (q (q (w 0x4ee15d8406823f 0x64a0bdc0130289 0x5ec0a4417182e2 0x786023842c82f7) (w 0x78e08581050291 0x12ca107c4b5084d 0xaf414e4231868a 0xa7619e83b884b7)) (q (w 0xf92195c2f907d1 0xde4294434d83ba 0x96e174825a869f 0xada174c3430af1) (w 0xcf419542b785e2 0xd0e10882b08657 0xc7a1d7c0170929 0x17921dac3150432))) (q (q (w 0x13541ed43b9806e 0xd7c181425d84ba 0xfa603080b687b7 0x9ae1fb826b08b5) (w 0x127a18cc4cb0631 0xd7c16c441b8476 0x5940714457860a 0xf5e1e583d6891b)) (q (w 0xd82259c0190379 0x24416b43618506 0x132e11d832e896b 0xfaa26fc16b0371) (w 0x484281429d853a 0x154a294c1d9083e 0x154e15782b3042e 0x76420f85290371)))) (q (q (q (w 0x45c27281bc8af3 0x76420f8503091a 0x163e0be84c889cb 0x107c2c7818f09c9) (w 0x107c2c7857903b2 0x14a40a2418f83b2 0x63c28181070202 0x4429f418f894a)) (q (w 0x1322272c1b9037e 0x140c07684c9839a 0x63c0ec841f0326 0xc41f5418f894a) (w 0x15e60a681550286 0xa722c7c0310539 0x10842c7814302b2 0x3b42bc81d909c6))) (q (q (w 0x50e214831d094a 0xbdc1f582010c35 0xec08581590842 0x50c2188617004a) (w 0x123425283bd0776 0x107c0c784a503a2 0x6f20a1c50303b2 0x76420f818f8a5a)) (q (w 0x44218429d8286 0x42c1da43bd894a 0x4424b814a89c7 0xc0c18e829d0a0e) (w 0xedc28183bd0852 0x50c26f81bd0776 0x14a40ec841f094a 0xa7607981928287))))) (q (q (q (q (w 0xef6009801b04c5 0x11e21680470855 0x125e274851d01c5 0x15fa252c1cd0375) (w 0x6c2a541818302 0xd1423b44e9802e 0x1fc20945038692 0x8c60ec82308a0f)) (q (w 0xc92294c0270a19 0xc961cc8115068a 0x14b622d822d08d1 0x14522bcc3990365) (w 0x2142834515872a 0xbce11682f28a0f 0x163e1ca839108a5 0x100a2c9c38308f1))) (q (q (w 0x102a02cc05f00b2 0x10fa201c083010a 0x16602c840100b6 0x4f202dc0c507ed) (w 0xefa062c02703b2 0x45406245e5815e 0x154c16a40c5868a 0x11f21abc28306ae)) (q (w 0x62a2a9c215043a 0x7640d8461b80be 0xcb41d082d08363 0x11d414184e9047a) (w 0x11cc1cd8469072a 0xe8416b44e98732 0x8f40098011065a 0xe842c583288c4b)))) (q (q (q (w 0x8f424383ab075a 0x189420d845b0406 0xe64239839b08d2 0x162e2748463060e) (w 0x162c16b80170b19 0x189420d845b0406 0x121c2748463047a 0xe6c1cc846908e6)) (q (w 0x13a61d583ad060e 0x49c19783db037d 0x13b21edc59d0132 0x110c26b815d030e) (w 0xe942bf8363037a 0xc041c88475073a 0x26416b83db08e6 0x113c1d583b1060e))) (q (q (w 0x150421a418789d2 0x440718275073b 0xcdc0dc81bd02d2 0x49c19683310746) (w 0xe5c1c9847308ea 0x13a4227818708d2 0x16bc07f80e2830f 0x5e413ac1470296)) (q (w 0x7ba1edc1bf037a 0x11ca0f7c3b109ae 0x11d418183910b42 0x5ac0a881ee8b17) (w 0xf6c21a83a30b16 0x6c0de81bf0382 0xc1c0c38019002a 0x16a20c3c4e9089e)))))) (q (q (q (q (q (w 0xb422d411d823a 0x77e0ef814283df 0x9621b2c16b06c9 0x2ea12cc203068e) (w 0x48c0c743db805e 0x5ac1cf84ea831f 0x8f419744e98afe 0x162e079817a8aff)) (q (w 0x138a2c6c35502e1 0x12f62c584bd01e6 0xed2271c3390bc9 0x13920f1c31503c6) (w 0x8640ff43158242 0x3cc09283ce89cb 0x189e0b584ea8b53 0x187a314c125028d))) (q (q (w 0x7641df462b8242 0xd9c1ee8284877f 0xf760ec849286cf 0x98a249c1d90a29) (w 0xefa13bc48504ee 0x8b419245158732 0x18b60168140864b 0x139617f836d09c9)) (q (w 0x124a317c0590845 0xbfc18c46318382 0x14cc00b852a8c67 0xdcc2334635865e) (w 0x165e087859688cf 0x12fa0b3c2ff02cd 0xcd427246378382 0xe3c146836a89cb)))) (q (q (q (w 0x5f40c9428d8716 0xcec23b417982f2 0x67c0f841938672 0xe2e09085c486d7) (w 0x7221c7c14f097d 0xec2a041c987ae 0xf861c283e087af 0x11122e2c34b08b5)) (q (w 0x51a31cc3850702 0x100208bc11702ae 0xffa200c19f034e 0x18ee14f805900ba) (w 0x18f61c9839708f5 0x11ca31fc19f07c9 0xe5c22f4641872e 0xadc239464388b2))) (q (q (w 0x191e0cf83ec8c8b 0x19260f981f1029e 0x1072325c23d0659 0x4e4261464d86d6) (w 0xc3a09cc3ad0366 0x1340ba41b38406 0x11e023842882eb 0x11ba0b8c0f102e1)) (q (w 0xc3e31e846d0722 0x29a31ec11b0379 0x123425240238046 0xbfc21c448d81c6) (w 0x75c01144a5886e 0x193e00c82508047 0x1122ebc1a90bad 0x193c0534651803e))))) (q (q (q (q (w 0x15f62be84708c9f 0x10fa233c37708cd 0x10fe31c84650706 0x1942232c1dd03e5) (w 0x40c07b4639800a 0x166608a859881ef 0x1112096c12d01c5 0x1122329c37f06f6)) (q (w 0x11ea2c9c6530b26 0x11ee2c784550732 0x107a32ac3790881 0x111a32bc42b0732) (w 0x10b232cc43b0732 0x143c21e442d872a 0x10ee1bc843a887b 0x1152060c0c10829))) (q (q (w 0x11ba22ac3930736 0x115622a844d072a 0x72164c3970591 0xdd4228446f848a) (w 0xdcc1ba84788a1f 0x196e11d85de88f3 0x47c2e48239098d 0x8342ee85e90932)) (q (w 0x5c606f8170823f 0xcba24cc20d0561 0x21c26d465d824e 0x105c1c0841089b7) (w 0xbc03380ba8823 0x198601c849a8cbf 0x2ea331c09506ad 0x2da332c0b70022)))) (q (q (q (w 0x60c31d40b7810e 0x6d60ec81b48c77 0x9622bcc1d90af1 0xbc412a425985ea) (w 0xbd6069860484ab 0x186a174c39705d1 0x5940c04605870a 0x606064838e82cb)) (q (w 0x18fa0d9c3470365 0xe5c2cc41e583ca 0x16661a5813c871f 0x166a29ac1db0a69) (w 0x50c32642f985f2 0x18160f386048b37 0xb222afc33b0abd 0xe040d942c985e2))) (q (q (w 0xbc60ec838e8367 0xfca09cc3bb0271 0x61c238438f86ee 0x4540a983fa830f) (w 0xfce07684ee8777 0x109a277c0f30769 0x106a060c3f70182 0x41408f461b8076)) (q (w 0xb42082c5dd0616 0x4075411f8506 0x3f41e3816107a2 0x15e40a0812902e6) (w 0xd1408a823105e2 0xcec23840eb810a 0xbc6216841e82c3 0x10b6227839508e9))))))) (q (q (q (q (q (q (w 0x113c2bcc39908e5 0xb2604182c88c7f 0x3aa326c02b0b31 0x199e01680eb83b2) (w 0x179a334c1a70699 0xe9c16b45e7811e 0x744246466b86ce 0x17cc2e5466d837a)) (q (w 0x74400880e301da 0x48426f81bf039a 0x74c31045f382d6 0x19b408d848c8cdf) (w 0x81c11781fe891b 0x64c2658480845f 0x15fe092857e8997 0xe1e0fa838706a5))) (q (q (w 0x112336c14d0929 0x3441f44671800a 0x7ec14783428ce7 0x127a1a1c4b10512) (w 0x161a258c0190022 0x2641264587812a 0x19d60e08464849b 0x19de11a809905ad)) (q (w 0x9320b8c59702e1 0x18ec317424d8472 0x2f603680bc8b2f 0x7d22dcc0950b71) (w 0x150c23e462f8802 0x18ee09080f88a87 0x15233cc5330171 0x15603b807902fe)))) (q (q (q (w 0x117233dc1150b31 0x16c213445d86ea 0x30c209405b880e 0x31c1fe4413884a) (w 0x19fe05783be8cfb 0xfda1dfc45d077d 0x11ca067c407019e 0xcf422f42f385e6)) (q (w 0x30c33e445d8672 0xbce179842688bf 0x19c1f3809f0175 0xabc0338554813f) (w 0x11de1ba84768177 0xfc621080c907e1 0xb6c2f282c308ed 0x1052161c469015e))) (q (q (w 0x14b42cf42c98592 0x11a40578473082a 0x82c2d5452d85b6 0x179427c80670562) (w 0x6b425081d908ba 0x2bc1df42b18a5a 0x117425081d90586 0xac418080bb04f2)) (q (w 0x30c21340bb835a 0xbcc22d42b1882a 0x2ee05d82db08d2 0xf72161c3a10b49) (w 0x12042be42f3815e 0x2bc05d81d90586 0x16cc17640bb8736 0x93e2d282ff049e))))) (q (q (q (q (w 0x17aa05dc0bb08d1 0xb1c20a41f983f2 0xb2422d42c3815e 0x116c0ec82b6858f) (w 0xb1c23942b788e6 0x16040d842c785b6 0x20c0e182790712 0xe6c20a82c308e2)) (q (w 0xad416d82c7049e 0x16620d8c4690176 0x27e22d809f004a 0x45404f8667084d) (w 0x11c417b843502a2 0xadc27c837906ea 0x116c0ec835508e6 0x188c25d8470813f))) (q (q (w 0x85c20381a7013e 0xad42d5848f0446 0x11a40d882eb0176 0xffc065840a813f) (w 0x77430440bb88be 0x88e04485188363 0x7c40a681c1085d 0xa4414b8590856f)) (q (w 0x27e04f844e852f 0x10f2161c1550a09 0xb1e057845d0c86 0x13e4164c64508d1) (w 0x7d2163c4f7058e 0x9142e142b7856e 0x93c0fc829705da 0x7e604f82c70742)))) (q (q (q (w 0x171c22d83790591 0x7e404f81d30886 0x9141c58490848b 0x7e604f81f903a6) (w 0x91620483970809 0x13aa127c6030881 0x7e404f816b074a 0xde41b98448813f)) (q (w 0xa5e05782c483f3 0xa9a152c0af0549 0x2bc15142a7815e 0xb1605782ca8547) (w 0x95a150c0af0541 0x2bc28a4257815e 0x1642cb841c815f 0xb261168446858f))) (q (q (w 0x1ea165c0630cc9 0x179216dc0a30906 0xcf42f242eb8696 0xbde0ee85e485db) (w 0xbda165c0d50595 0x48413a4389867e 0xe2e1c985e484eb 0x9521d2c15f07c1)) (q (w 0x31421343bf84d2 0x124a062c3f708e6 0xa412b43dd8386 0xb1604282c48053) (w 0xada202c5030bc9 0x77c2f242b78246 0x10be00980bc8817 0x179221ec33f0a19)))))) (q (q (q (q (q (w 0xeec2a644478692 0x6fc0a0c13f0282 0x10d42ba84a501ca 0x181c1ef853908ae) (w 0xe401980110626 0x99c012825f0026 0xf7e083817a8627 0x7d219dc33b0cfd)) (q (w 0xddc2f2444983be 0x1246141859288bf 0x124e27c806709b1 0x11d228ac3e1084d) (w 0x494197451986f6 0x17c153432f8476 0x15361d6813c8a5b 0x6be2a681af0985))) (q (q (w 0x79c0a1454d805a 0x15360a8854c8afb 0x6ba2c0c2370c69 0x15320d7c15103b2) (w 0xb9c25a454d83b2 0x171c0de830f0036 0x147a187c08d03a6 0xc3c22a847b05ce)) (q (w 0x10d40a88350861f 0x11ee11b848488ab 0x48c0a380ff0791 0xe4e1c98468828f) (w 0x10dc2f244b588ea 0x101c06384268b23 0xbf617e8470818f 0x14022c9c4b50bc9)))) (q (q (q (w 0x8ec18245978072 0xfe22cfc30b0a9e 0x11a22d2c4290302 0xb2419545c38736) (w 0x40428d80e28593 0x2b42be85e48657 0x15f609284308a37 0x24c09084cd0b2d)) (q (w 0x113c2ea814309ee 0x13cc30e459783b2 0x165e2ea81430b2e 0x171e00b84310961) (w 0x17ae1d780410aa1 0x112c2ea84f30285 0x112a279c1d90b2e 0x4dc21981d90a02))) (q (q (w 0x13342cb81430baa 0x112c27980930242 0x50c2ea84f70b2e 0x2b40ef414383b2) (w 0x10ce2f281438286 0x1336133824304c9 0x10f623f843d084d 0x13ce1f78529083d)) (q (w 0x13de07884c90c4d 0x6c40f9866d0869 0x24c20784210186 0x5ac0a181bf011a) (w 0x145c05c83f0881f 0x7cc1f8c0bf0026 0x10d407b858502a2 0x70420781b70242))))) (q (q (q (q (w 0x5ac27584f70286 0xfc40d8843481ef 0x38c083810d07be 0x5f420781b7025e) (w 0x3dc2e584eb0382 0x9e415040f782d6 0x118c09d839f06ca 0x15c27483010a9e)) (q (w 0x6a4071410d8c4e 0x6c1338201021a 0x172c09781270026 0x7c2086c62702f2) (w 0x6fc04680930562 0x7042e5819b021a 0x1572086c16b0c4e 0xac40f9814d075e))) (q (q (w 0x24c04686270382 0xc0415583c08363 0x38a1b2c267093e 0xd94078831102ca) (w 0x4bc009801b04ce 0x4340d885670b06 0x4bc195410d8c4e 0xe7c1b141658ace)) (q (w 0x158a195c16b0363 0xcac18880e3062a 0x59400c801104ce 0x6640ca810102fa) (w 0x3dc0b58627021a 0x5942ed40f78286 0x4060b581950332 0x11ca070c0e10a79)))) (q (q (q (w 0x59623a810d8722 0xdaa0ccc1fb0911 0x189c0b241fb8762 0xc040d84315839a) (w 0x6a41ec84088363 0x6c2195c3b10336 0x106419585cb01e2 0x5940e881d301c6)) (q (w 0x59431381c1062a 0xeb41d8862c8363 0x189c0db848c862b 0x5942e580f102ca) (w 0x189c1f3866a8657 0xc5407b436586c6 0xd941d382d7084a 0x10d4195830106c6))) (q (q (w 0x6dc09080130036 0x3940d883970226 0xc560b285cb0c4e 0xd9c021806501ad) (w 0x3c40c0830107ea 0x38c21a80ff0206 0x10940e681d10be6 0x131404c80110016)) (q (w 0x70418a85670126 0x5942e581950c4e 0x35e0d88397035a 0x6561d8841303e1) (w 0x24c26280990382 0x59426f8567035a 0x35c0cd81b1072e 0x35c0cd85708363))))))))) (q (q (q (q (q (q (q (q (w 0x2ec0b286270382 0x2ee0b2862703a6 0x4c05c80bf03e1 0x7040cd83b10176) (w 0x4bc07181a9036e 0x5940d8862702fa 0x151a05dc63f01ae 0x15da06bc2a304f2)) (q (w 0x11f4180820b09aa 0x16fa097c5230506 0x4c05c417d83a6 0x5f41588097037e) (w 0x11a20bec63f017e 0x5f60be81a98c82 0x4f20d8c1dd096d 0x79c0c5413d83d2))) (q (q (w 0x7660ec867a83cf 0x171a0f4c37d0549 0x24c13a43158022 0x7760ee864884eb) (w 0x6c2195c3b7070d 0x32416141b1867e 0x9d601b82748193 0xe32161c3b30655)) (q (w 0x5d61d582a302ea 0xeac15d81a101ad 0x2ec127805d02ca 0x10bc0df405d848a) (w 0xa7c05d805d012e 0x2e406a81dc80bb 0x5f40e081b70026 0x17431584350176)))) (q (q (q (w 0x17404981ba80bb 0x107202ec63f0c3e 0x5442824097833e 0x5f41d8852681af) (w 0x68605d84d70c7e 0xa9a0dbc3090409 0x6820dbc1b7009a 0x6da0d0c63f0132)) (q (w 0xf4c14681630002 0xf0c1e283cd07c6 0x3f40b981c701ba 0x18141f081f103ea) (w 0x10920dbc19f00be 0x5d20ddc42b072e 0xae40e381dd81fa 0x79c0db81f103ea))) (q (q (w 0x67c1d583b107c2 0x3f40e4420580be 0x7c40fa81730252 0x4a602f83e103ce) (w 0xd541d583b1040a 0x18fc0d6817d02ca 0x6ec05d824f033e 0x4a20b9c05d0342)) (q (w 0x6b40be83ab0762 0x1740dd819f0c7e 0x72605d81a1049e 0xb74115827b052d) (w 0x5d41ea81f702c6 0x71c07e83cb01ba 0x79c0f881f5038a 0x5cc0e4808107c2))))) (q (q (q (q (w 0x5941aa83ab0762 0x67c31f81ad02fa 0x93c02e81bb00be 0x3a206ec0bb0342) (w 0x134153820301ae 0xf541e881630002 0x7d407e83cb078e 0xf840f381c5038e)) (q (w 0x27402f83ab032a 0x5941aa83b1033e 0x93c31f81ad02fa 0x37402e81bb0176) (w 0xeac1d881290342 0x67c31f81ad02fa 0x2ec127805d0376 0x7740fa40018342))) (q (q (w 0x79c0e381b70572 0x72404e819507c2 0x6ec02f80dd0002 0x6b40d0824f033e) (w 0xeac1d8805d0c7e 0x5f40b283550176 0x409784628003 0x135433b404d82ca)) (q (w 0x93c02682bf091e 0x118c200819f0cb2 0x1282000c0bb0002 0x5f41d8852509d6) (w 0x98a000c1a10002 0x1052026c4850bea 0xbf4186405d8106 0x108a041c4750a32)))) (q (q (q (w 0x8fa04ec4290702 0x20c23840bb8486 0x4400a85388107 0x26c00580aa81bb) (w 0x26e1bc85e48017 0x3a630a810b0c2d 0x101a07ec0ff0b29 0x29c1584129834e)) (q (w 0x121c2ff412f817e 0x9ac01441638952 0x8b4213845b07ee 0xa6234845b08e6) (w 0xfaa0b9c26b04ad 0x25c0fa417582aa 0x41c2e5417d83be 0x109a076c0ed07e6))) (q (q (w 0x5440be419583de 0x1d606c807482fb 0x2600480110151 0x7ea005c00b0149) (w 0xb4c16c40a58382 0x8e42f341a185ae 0x6ee1a2867e836f 0x33620a80cd07ed)) (q (w 0x10d20e2c23d0b6d 0x170c22741c781f2 0x7760d383fe8393 0x79e0b283730bc9) (w 0x114a0f7c2c907d9 0x5fc03b41f18672 0x440de417f80f2 0x204201840c83ef)))))) (q (q (q (q (q (w 0xff2040c507089a 0xaf415741fb834e 0x32c20a420384fe 0x81628a84428197) (w 0x7fa115c23b0c25 0x10ca116c2990c46 0x94c07b423f84a6 0x1de14780768487)) (q (w 0x1da122c669080d 0x6bc2274077852a 0x12d20d7c435004a 0x59612181650b7a) (w 0xcc422a42438392 0x18fc303841a84af 0x47c16b80170022 0x18fa13dc23902ca))) (q (q (w 0x3040d7428d82ca 0xec01c803305ce 0x59413d84d508f6 0x18942a741658486) (w 0x9a412b41af846e 0x15441b8831504af 0x59418181af0342 0x90c1d682370b02)) (q (w 0xec31d4165851a 0x90e06f8558846f 0x13ec30383a30965 0x89c088831e84f7) (w 0x2d601780b48223 0x4843054227810e 0x7fa13ac53704ea 0x60c254428d899a)))) (q (q (q (w 0x89e0698226851f 0x168c13f820d0519 0xa5e0e984de851b 0x134a120c2410665) (w 0x6c133417782ee 0x42c07f83168533 0x6e4098849681ff 0x42e0798145053a)) (q (w 0x1792098c1e708e9 0xce405741e786fe 0xa760cf818a815f 0x11d2113c06d044d) (w 0x11fc326429f8a46 0xae621a83f708b6 0x6741fb80270879 0xb2607b84788577))) (q (q (w 0x25e04b81750891 0x44418f810f00f5 0x43e19e835280f7 0x11d20bac4fb08e9) (w 0x5a423a42838506 0xb4e1b1847482d3 0xc1216ec2ff08e9 0xd7c23a42fd86aa)) (q (w 0xc161ad847485ff 0x11d2144c3550511 0x9fc23a430986da 0xa06140847484ff) (w 0xa2a143c355050d 0x5ac23a428b86aa 0xc362a5847482d7 0x16b2181c3550605))))) (q (q (q (q (w 0x16cc23a431786aa 0x96e12d8474863f 0x1722195c5b108e9 0x158423a433386aa) (w 0xd7e1aa85d886b7 0x17021b1c3550ba5 0xd54167436586aa 0xd861b08474859f)) (q (w 0x11d212ec25d08e9 0x172c23a436789be 0xdc62aa847486db 0x11d21c3c55308e9) (w 0xdbc23a435786ae 0x59e0b3847486df 0x11d21c6c60708e9 0x129423a439189ca))) (q (q (w 0xeae1aa8466873f 0x4121d8c35508f1 0x198c23a410586aa 0xf061aa842c876f) (w 0xbc21a1c3550685 0x17cc23a42f186aa 0x5c61aa81708787 0x7e2126c3550499)) (q (w 0x27c23a41f986aa 0x47e08f8474813f 0x11d21e2c62708e9 0x139c23a43c78a86) (w 0xc4e18984748797 0x11d207bc0f708e9 0xd5404141018202 0xf361aa859e8107)))) (q (q (q (w 0x682070c35501c1 0xd5418741a186aa 0x7160e28474861f 0x11d2076c0ed08e9) (w 0xa5c23a427b84f6 0x8b61168474852f 0x11d2146c28d08e9 0xd542c942038406)) (q (w 0xf4e319847487a3 0x1792098c3550261 0x76c1b543558952 0x9d6049827483b7) (w 0xdae0ac815701c5 0xf5601b812501f1 0x10d21ecc08709e1 0xce423643df868a))) (q (q (w 0xf8e1bd85e487c3 0x1121f3c4390bc9 0x178c253407380e6 0x17423443eb8952) (w 0x39c10c842880bb 0x85c13740e781ca 0x32e0658406842f 0x37c07a80370c51)) (q (w 0x9be2a2865281eb 0x113c1fb84ab0829 0x78c01e831887e3 0x78e019820e807b) (w 0x94c07b824d0515 0xcc24e82608633 0x97c198852084c3 0x143c1188477065a))))))) (q (q (q (q (q (q (w 0x54419f80130bca 0x5941298143004a 0x8c621a825301ee 0x143407285fd0af5) (w 0x178c1c682690872 0x54400980250462 0x8c6213803b086a 0xec42f185750a71)) (q (w 0x50c28685e501ca 0x10e21f9c16504a6 0xc5c1f98437035e 0x10d40a882310022) (w 0x9421382a90076 0x99c12f85df0a26 0x8c61f180f6835f 0xf8e1fa82c507dd))) (q (q (w 0xfe411c83490462 0x8a40b282530286 0x179413482c28463 0x53c0b282530286) (w 0xfbe11d85028587 0xfbc13c82c30461 0xf342ba828c8463 0x9c21c850c8587)) (q (w 0xf8a013c137029e 0x3940c88027037e 0x8ec00d80190586 0x59413c82310472) (w 0x6bc132820f0452 0x1792013c4270552 0x94c0a1846b06ea 0x143c205414f82ca)))) (q (q (q (w 0x123413c8165058a 0x6421883d7029e 0x9c21a82390036 0x64c21381af0452) (w 0x10d411d801b0862 0x6bc00a81af004e 0x11ac1628450804f 0x10dc2f2837b0592)) (q (w 0x94c0a1814b0586 0x9fc154816504f2 0x11c418e8082829f 0x53c08280e50326) (w 0x99424e827f05fa 0x9c0198229084e 0x6bc00d823b0472 0x20e2028434804f))) (q (q (w 0x41611c81e304cd 0x83c00f856d0145 0x53e15880bf03c6 0x64600780190145) (w 0x169c1428295029d 0xb142274105820a 0x59413c814f88d2 0x8a40138319084e)) (q (w 0x7040048266835f 0x60630984350302 0xfec1ef838f0bc9 0x50c30981650302) (w 0x111a0c0c5df04a6 0x7042d282318702 0x99c0098009071a 0x118c0b285df0302))))) (q (q (q (q (w 0x94c0a18613086a 0x8c427f85a48013 0x99c0198013071a 0x94c0a18613086a) (w 0x8c601384d88303 0x114c20c81c30271 0x8c42f242c987be 0x2404081810592)) (q (w 0x118c0d78613086a 0xa1414582950632 0x59412981430b4e 0x262138027020a) (w 0x184c21a815107e1 0x2c2040c23904c2 0xa040408105811e 0x2411c80270632))) (q (q (w 0xa1c14884ac8103 0x2601380090102 0x80413c84d9054d 0x9e155805708c6) (w 0x20603780098012 0x97c196839f04ad 0x8ec299803b0026 0xaac2f880810556)) (q (w 0x8ec12f41818102 0xaac0c083170a26 0xaac32d80810552 0x39421e41818102) (w 0x37418184350aea 0x14c401285810456 0x9f42b9849d0ae6 0x20415581810506)))) (q (q (q (w 0x10e413785e481bb 0x2412981430c26 0xa0c17e810d0556 0x60611c80dd0102) (w 0xbbc12981430135 0x2420e81810352 0xb141f041af81ba 0x3ea118c44f0bca)) (q (w 0x640a783650a8a 0x144c01982670452 0x6a4004827909fa 0xc5c06e82fd035e) (w 0x60404082a90556 0x2fc0c882b081f7 0xec14c814a829f 0x6a412981430106))) (q (q (w 0xc2c32981810556 0x37417e808101f6 0x50c1aa40838012 0x6fa07dc19304a6) (w 0x87c2ee819185fe 0x1784133828d0036 0x4c0c88544843f 0x15b20c8c21f0076)) (q (w 0xaa407d81910022 0x20c06e81810352 0x3ee00480810556 0x64600481810ca9) (w 0x54c0da818507d9 0xc6c1d983530776 0x940a080e50af6 0xecc12981430a9e)))))) (q (q (q (q (q (w 0x184c21a84a9010a 0x982042c2c50452 0x10ec16280850452 0x9fc0d482790322) (w 0x6040d7808301f6 0x2404082ab01ba 0x20c13483ea8107 0x8a411840838012)) (q (w 0x9e412981430c26 0x3ec04183e70352 0x6040d482530286 0x20415581af01ba) (w 0x3c33881fe8103 0x127401982610466 0x21615585ee8107 0x376040806708c5))) (q (q (w 0x11cc2278493015d 0x20403383190102 0x80409d82a081f7 0x15c07d823b04ce) (w 0x20403080dd04f2 0xa8a06ec0810072 0x10041f240fb8276 0x3741298143038e)) (q (w 0x110a0a0c0810072 0x3941298143053a 0x15c0a085e30586 0x20401c82a901ba) (w 0x1b406e801b09f2 0x2940de414181ba 0xbda052c24f0942 0x10fc07c843507de)))) (q (q (q (w 0xb4a0a9c01b0072 0x394188818d02ba 0x60428984fc8303 0x94c0a1814b0886) (w 0x10e400d80390526 0x2940a984a7047e 0x37402b80b901aa 0x6401c82850516)) (q (w 0x2040a080630036 0x10fa052c2390476 0xa9c23140b98922 0x9e402b82010556) (w 0x29401385888283 0x21403640278102 0x20401380bf01ba 0x50405f85ee810b))) (q (q (w 0x2140318463070a 0x37401384430102 0x8423780a6804f 0x20618785e48043) (w 0x11a042c04f0141 0x11e21a83df0692 0x2962d180270931 0x38a06ec31b0a91)) (q (w 0x48c1b7811d01d2 0x120c263411d85ba 0xce428d4141814a 0x16bc30680e28287) (w 0x197a0a3c123028e 0x37416940d381a6 0x39400082dd0796 0xde40c4818b02ba))))) (q (q (q (q (w 0x155c00c853a81bb 0x54e0d4828306ae 0x5be0ff822d02dd 0xcd4123801b0655) (w 0x6e16e831f02de 0x9d42ea415382a6 0x17940b7c61d03be 0x6160b781888303)) (q (w 0x17a20c4c49d0bd9 0xd240c04191841a 0x6d60b7845e835f 0x16420e3c1930301) (w 0x57c0c241df82de 0x4fe0b7813e843f 0x7ca0fac16f03e9 0x5bc0c541f382de))) (q (q (w 0x6360b7818c8317 0x1662114c16f069d 0x5bc17c423182de 0x8fe0b7862e8467) (w 0xada123c16f0715 0x5bc193425782de 0x26e0b7809a84c3 0xbb2137c16f07a1)) (q (w 0x5bc15c427d82de 0xa160b782ea84ff 0x202098c16f0261 0x5bc271408182de) (w 0x79e0b781e6850f 0xca206ec16f01b9 0x6020b7c439073e 0x3740c0428b88ba)))) (q (q (q (w 0x8de11b8434851b 0xa4e240811d08b9 0x6ea13dc12704f5 0x94c0b941bb86fe) (w 0x10dc30d819282e7 0xc440088530852b 0x3cc21c85810342 0xb6214ac2950472)) (q (w 0x8e404a8587004e 0xe2414184d8853b 0x5941418315086a 0xa8e1c081808543) (w 0xa8c1fc42a78692 0x1fc0e182610272 0x10440d7841680ff 0x1fc15384508273))) (q (q (w 0x60203fc4630272 0xac403f8047013a 0x127431c407f886a 0x6dc10780c703c6) (w 0x2c204ec0bf0562 0x7ec1a640b18472 0x39427984650386 0x120c110857500aa)) (q (w 0x8241c6825f0872 0xec21a807f08fe 0x94c07b81650026 0x2c4059803301b2) (w 0xa0404e8009061a 0xa7411c82d705b2 0x442fb400984ba 0x24150853b0012)))))))) (q (q (q (q (q (q (q (w 0x6d423140098472 0x276013835e80ff 0x77a058c4b904bd 0x3f40a0850b0762) (w 0x167424682d7004e 0x59411c824d0132 0x8bc05840fd8012 0xb5c0cc802709aa)) (q (w 0x2411c81a105b2 0x99410e82ac8163 0x4e616784d5040e 0x153c09c809d05a1) (w 0x4407e80090472 0xa540c0409d8162 0x118c1be816506c6 0x3f404e82d1004e))) (q (q (w 0x1352013c2390012 0x2c40088027090a 0xec40c040278472 0x5c21883030996) (w 0x24013803b0a56 0x3e2004c23902ca 0xec11c854f002e 0xec11c852b0012)) (q (w 0x16409d82a4804f 0x6ac1bb809700ea 0x127406080070486 0x118c1318201090a) (w 0x2404a806f011e 0x184c00b83af0a82 0x1e11c803b004e 0x1dc163813b03d1)))) (q (q (q (w 0xfc231853b0502 0x121400385130bd6 0x25403782630402 0x9c30983af0012) (w 0xec29582390076 0x4340c040078472 0x10d415d8426804f 0x1660f38442807f)) (q (w 0x16043298503004d 0xc3416b81410606 0x2400384350472 0x15416380fa80eb) (w 0x1864109821b0172 0xe4004806f08c6 0xa4413c80750166 0xb5c17384d505b2))) (q (q (w 0xc4c01f40558472 0x1c17380d900aa 0x2405980390066 0x8e416b80750342) (w 0x13416f811e807f 0x1604196841b0606 0xfc00880170472 0x1d62c7818080ab)) (q (w 0x2403a835b0961 0x140c180803f0132 0x1d6003843500aa 0x1d4329835b087d) (w 0xfc04c80550602 0x195c33f40558012 0xbec1ac853a80eb 0x6ec0af842b0b02))))) (q (q (q (q (w 0x9e429d407785e2 0x1c03b8434813b 0x24268841d090a 0x4411c80550a9e) (w 0xfc04c8095083e 0xe34023807480ef 0x24268841f00ee 0x25404c8017000e)) (q (w 0xfc00880550a9e 0x5bc0c040478472 0x4411c8007009a 0xa0429d4007807e) (w 0x8e40088485000e 0x153c2534007807e 0xfc11c80090022 0x18fc003404d80aa))) (q (q (w 0x26400b838d009a 0x1e01f823900aa 0x14b2026c3df0cfd 0x99c1008485013a) (w 0x118c003837d008e 0xfc00882390a9e 0x1e004844300aa 0x602004c28305a9)) (q (w 0x128c0c0403f86ea 0x1561a38180808f 0xdc203ac33d08b5 0x10fc0c0407785ba) (w 0x2c60378078813b 0x16e41d081250c95 0x2e627081808167 0x1162060c3730301)))) (q (q (q (w 0x5dc0cb40d9867a 0x3ee02881fe81f3 0x10d207ec37f0101 0x18042b2411f8712) (w 0xe540c04139835a 0x5060ce818a8277 0x110a0b7c0570315 0x41c09641778136)) (q (w 0xac2096c1490296 0x39c0c64105820a 0x110c016837f02be 0x45402b80650462) (w 0xdac083843500f2 0x38c0028043029a 0x11cc17e848f03fe 0x13c028845b0046))) (q (q (w 0x8f400a82350012 0x7c0a78007011e 0xac406380bf05ce 0x8e082844f041e) (w 0x110c22d837f0509 0x1c031867306ae 0x23e05f83b9086a 0xee421a85c501f9)) (q (w 0x112073c007017e 0xc041c383c7044a 0x71417082e50b9a 0x110c073800906b6) (w 0x33c32f802f003e 0x23e01180bf011e 0x32c06680630169 0x25401180bf011e)))))) (q (q (q (q (q (w 0xf6c06640238046 0x23e05f80cb00c6 0x155c0ff40b585ea 0x18c05f80b681cf) (w 0x23e04780b5019e 0x2d620680c3083d 0x9c205bc1fd0511 0x30e00d828903fa)) (q (w 0x3f60eb81d501c5 0x9a4061825508e5 0x80422d802308d2 0x31c03282150422) (w 0xefc23440c3811e 0x416100845b0046 0x6c2d0831106c5 0x123c125810508e6))) (q (q (w 0x31c03280c3055e 0x30e10a8211011e 0x168416e833d0101 0x110c1bc825508e6) (w 0x11a422d82690402 0x23c15882150422 0x92c13840818046 0x20610a80c30102)) (q (w 0xc1425780fd0751 0x43a061c5e905fe 0x11c425d848703da 0x26c22180c3056a) (w 0xac413482b3016e 0x31c247824b0906 0x2dc0328176816f 0x31c040845b0046)))) (q (q (q (w 0x2de22d833d011e 0xde4061c0750301 0x2dc06385b50886 0x602040c081011e) (w 0x19410140b78952 0xcec1c1837b0886 0x127424780a508e2 0x31c107844f04da)) (q (w 0x11c2040c081011e 0x17b4239403f807e 0x204107803f0682 0x152082c08f08e2) (w 0x41422d847106ea 0x27c19985aa80ab 0xac402a8023014a 0x3f40054105811e))) (q (q (w 0x175c157828900a2 0xac401180bf00ca 0x43e082808f041e 0x28c005807d0c61) (w 0x9441d180a680fb 0x1c402280150022 0x14414481ff055e 0xac400f8081017e)) (q (w 0xccc082808f041e 0x110c03e80550046 0x113c01180bf021e 0x23c10782b1003e) (w 0xc07e407d820a 0x2c008810f808a 0x8c04080bf0146 0x23c10782b1003e))))) (q (q (q (q (w 0x764239400b820a 0x540098435071a 0x1140a6836b004a 0x20405f80710096) (w 0x154052845b089e 0x13c03e820f003e 0x15604782b10016 0xc025810700f1)) (q (w 0x20405f805501fa 0x23c158820f003e 0x7fc09a864e8097 0x124001800501c6) (w 0x12c0978011008a 0x414005804f00a2 0x2fc158820f003e 0x1ca005c081011e))) (q (q (w 0x2fc09780ab0022 0x16aa024c20f0562 0x20402482b1057e 0x2c10782b1003e) (w 0x16ac1584049811e 0xcd419284728097 0x113c02582510662 0x10d410782b1003e)) (q (w 0x78c00a803108b6 0x7fc01184690102 0x2c10782bd057e 0x7c024810f011e) (w 0x23c05f82b1041e 0x2e04780c70102 0x22c18782e70011 0x2c06381c90196)))) (q (q (q (w 0x2c1db81c88047 0x2c1e0802300c6 0xc3c1ca80b48047 0xe640e284728093) (w 0x124158844f0392 0x1942005c00b0046 0x17340028387002a 0x2fc0488009061a)) (q (w 0x2c10782b1018e 0x7c04f80a6800b 0x2c05f808d0312 0xac4107800503a6) (w 0xac4063825b0016 0x8e0e9812e8013 0x740f18049813e 0x83c00f808d000a))) (q (q (w 0x28200ec2b10016 0x122025c04f0396 0x41c16d8051093a 0x38c0018517008a) (w 0x12c002811b0026 0xac4046820f003e 0x12605f800b018e 0x41c24e805105b5)) (q (w 0xc02280430176 0x20c10381fe8087 0x284010809f00a2 0x10c07181cf014e) (w 0x12c024801d002a 0x14046801f0012 0xac4063800b017e 0x23431e4005841e))))))) (q (q (q (q (q (q (w 0x26158800b039e 0x2a00ec1bd0015 0x175a010c2b103a6 0x8400e404380ca) (w 0x7600582b1011a 0x2fc10e804300b1 0xd14002820f018e 0x7fc12480228043)) (q (w 0x41c16d80510042 0x10d4239810d008a 0x48409380130a2e 0x12c0718003003a) (w 0x31c00580bf011a 0x24002820f0562 0xe158820f003e 0xc05f81390199))) (q (q (w 0xbd406740058016 0xc00282230013 0xe4c0f340038016 0x2e2d78434800b) (w 0x10d2009c2570869 0x47421a401d828e 0x8e0b884ee8043 0x65a021c1f10301)) (q (w 0x5541fb4045825a 0x7040f9404983ea 0x3cc07c80448097 0x13e001807e808b) (w 0x15c02f801b08c5 0x57c0cf820480a3 0xa6421840558886 0x8ca01dc20d0076)))) (q (q (q (w 0x9f202cc45b06e6 0x162038c45b06e6 0x90c2c640598726 0xd42be40738b16) (w 0x1240cd807280fb 0x8c17e807d01e6 0x164137833f086a 0xbcc227402386e6)) (q (w 0x1f601181f900e7 0x87a024c4d70091 0x20624d844300ae 0x135c040805508c5) (w 0x10d42278049006a 0x164056807d067e 0x8e234802303f2 0xc1d583930185))) (q (q (w 0x16a423940498046 0x13c19f8339086a 0x110c26b83a4809f 0x118c1c9844f009e) (w 0x8e02480230006 0x10c2024c0450869 0xa417481130062 0x12f417d82dd08e6)) (q (w 0x101a014c3b3015a 0x11cc0d3801b00ca 0xa421a8667069a 0xddc2318183060e) (w 0xa627c845b089e 0x11a2018c2dd0979 0xcf403940298052 0xc421a404f8052))))) (q (q (q (q (w 0x112c179833f08ba 0x1562348029009e 0x166250805101b9 0x13e22d8023009d) (w 0x11040cf80590301 0xa402a804f01b2 0x64405240298046 0x8c16e837708c6)) (q (w 0x2a420a404f8052 0x7040e18019001e 0xa6c01284c30a9e 0x314239849d01d6) (w 0x178c21a81510906 0xddc23180a50076 0xc1c056844f009e 0x11a401481830046))) (q (q (w 0x594018811e801f 0x60419c84728033 0x8c00c8165004b 0x3e27c800f0052) (w 0xbcc19f832f0869 0xb74014844f001e 0x3c02140198046 0xbca014c0190942)) (q (w 0x6400784730672 0x9f2007c4690052 0x66001845b09b2 0x7c03581790109) (w 0x10c4022836b002e 0x6200bc0f30292 0x11a4007844f0736 0x86407d807a8033)))) (q (q (q (w 0xa611682dd0796 0x38c089833702e9 0x59c07280f10362 0xc426c811e8077) (w 0x59400780230006 0xd400b40438032 0x1364239804d002f 0xc05f844f041e)) (q (w 0x59400780ad0562 0x181201ac0430032 0x10d4245802901ca 0x83c26b851b067e) (w 0xac405f80c70392 0x129c00c8023015a 0xc23180350886 0x50c2394019801e))) (q (q (w 0x12840018443094e 0x3e00780350032 0x66227839500e1 0x6c03281290a09) (w 0x15340a8838909b2 0x9f2011c031086a 0x110c26b805101ba 0x64227802309f2)) (q (w 0x66007800708b6 0xac2011c19f0519 0xac4007851f05ce 0x4c400cc019015a) (w 0x3c003801908ba 0xb7c10b83c68053 0xa0c2bb82e309aa 0x4f2018c0f300fe)))))) (q (q (q (q (q (w 0x2b40ca811502a2 0xd40188434806b 0x113c22e863f08e6 0xc60148019001e) (w 0x54c0ae80570309 0x8a01ac09b0002 0x67c01a402380be 0x110a01ac44306f2)) (q (w 0xd423184a70046 0x6422e80310052 0x9a007c00f000e 0xec40e340238326) (w 0xd4c0958240804f 0x68c0d281eb0abe 0x3c0c34029863a 0xc4007803e8063))) (q (q (w 0xc400781608063 0xc6160822c801f 0x2e201ac52f0cf1 0x5b4169404386f2) (w 0x1360928434808b 0x10d2027c1230869 0x52421a4051828a 0x1660a5843480ab)) (q (w 0x10da032c0f30869 0xdc21a406b826e 0x1c60778434806f 0x10d2039c1590869) (w 0x14fc21a407b82ae 0x1fe09b85d080fb 0x10d2040c4f50869 0x185c21a408386ca)))) (q (q (q (w 0x22e24a8434810b 0x10d2047c51d0869 0x5ec21a409b8792 0x28e21884348143) (w 0x10d2052c4bd0869 0x13c421a40a7822e 0x2b630d84348157 0x10d205ac18f0869)) (q (w 0x130421a40b98232 0x30e1e784348177 0x10d2062c0e90869 0x4dc13f40d981da) (w 0x3a6085843481bb 0x10d2075c3c30869 0x8ac21a403d807a 0x3be1ea843481db))) (q (q (w 0x10d2078c2750869 0xb3421a40f387b2 0x3ee2bf843481f3 0x10d207ec2930869) (w 0x118421a40b38166 0x5e00b8434820b 0x1602083c00308c5 0x3c213410b8bf6)) (q (w 0x34606884da801f 0x3be007818301dd 0x42c0e4410f83ca 0x11c40ce84870302) (w 0xa3c0c180ef00d6 0x116c24381b28217 0x42c087810708e2 0x83407640ef81de))))) (q (q (q (q (w 0x34403680f281db 0x1741ee40d18306 0x1c21380d1082a 0x3b40778019089e) (w 0x64021405d81de 0x12021c39501de 0x17422780430166 0x4ea002c05d00ea)) (q (w 0x141bc844f067e 0x10041558228800b 0x6c02b806300ee 0x140f082dd0306) (w 0x1b2021c0ef0032 0xd40ad80ab01aa 0x1c407180f50a5e 0x10c16e80b9007a))) (q (q (w 0x60c077801903c2 0xf60f28035800a 0x4441e5810300fd 0x5fc2b4404385ba) (w 0x3940b7805780f2 0x10c01e80bf06f2 0x60c0778005006a 0x16841c88044806b)) (q (w 0xb7401a83b501be 0xd60c180ef000a 0x11606782270195 0x640f0819f006a) (w 0x3bc01e80030062 0x602002c0050306 0xde414340198a22 0x142bc800508e6)))) (q (q (q (w 0xdd433f4005889e 0x594227847102c2 0x2ba01ac0050886 0x113c238847306ea) (w 0x1760028442807b 0x144c029804b0151 0x10406d82770486 0x341de80bb029a)) (q (w 0x3e4082805500c2 0x17403280490146 0x3601a800f0072 0xf400680030159) (w 0x83c00b82b08073 0x142218003017e 0xdc07c80ba802f 0x110c01c8065002e))) (q (w 0xe24002800d017e 0x19ca006c05d02ca 0x19c3304017810e 0xd4007805d09b2) (w 0x17e4065400d801a 0x19c04a80aa806b 0x19c1b180650686 0xe60028443001a)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,15704932475),(1,1761313),(2,1523767),(3,1794255),(4,87421711745057),(5,842268248410013742),(6,1695930),(7,1523870),(9,1058448720527736864),(11,100615985537177),(12,128651048697903),(13,1058472920454709362),(14,1058448727105191982),(16,1058472918575366190),(17,128658296455283),(18,15704473718),(19,128658296488051),(20,495454240039739449),(24,1058472920589451378),(26,6752228994339719725089),(27,10671480878),(28,968376185137291310),(29,8671010146773933899823),(31,15436038254),(33,8671010146222164820015),(34,963870386486968353),(35,126458199490670),(36,1040432129304018990),(38,15771983918),(39,129205167022126),(40,96768433111086),(43,65288709626221914680901768),(44,93469629595694),(45,86871620321313),(50,127005875298350),(53,15435948079),(56,127004935774254),(57,97318121644078),(58,1687663),(61,97318390079534),(62,103915459821614),(64,1062978718233223214),(65,842273196212117550),(66,1040428282355720238),(69,96768433020974),(71,101716235460654),(75,819742003263963166),(77,1058448727910498350),(78,1035945574254198894),(79,995415378846400626),(80,11812519982),(82,127008761110574),(83,842268247806033966),(88,534854781291855223646099546248),(90,1058470169864003630),(91,126456052007022),(94,7896026206101379940494),(96,8188223598),(97,113810863341614),(98,1040455770146414638),(99,10604445729),(100,3758350353),(101,10470228001),(102,10470162465),(103,10201727009),(105,968374535870193809),(107,30789479956511),(108,8670811988390463815726),(110,113259361722410),(112,842273197487636595),(115,968390482211733654),(116,8523238035801391841326),(117,102816619053102),(120,12550660142),(123,102816619053134),(125,129207784661038),(126,927844335226839086),(127,127006882013353),(128,842273745968218226),(131,704545),(134,15704481907),(151,8117414156033902870561),(152,15704416366),(159,495422350444249102),(160,69519949774139553869062166),(176,1884271),(177,15436529780),(180,102816485367922),(181,102816619585650),(185,648578824783085582),(190,819741996754403358),(192,8188248174),(195,1884283),(201,15705358447),(212,15705260155),(218,8188182615),(227,128658296488054),(237,4026982432),(238,86871619608606),(240,1058472916629209118),(242,3691372576),(247,70728875710867016419557407),(250,3758489632),(251,103366643761295),(252,12214788211),(258,819741999438954546),(263,10604380193),(283,1035941726299537454),(287,100065759068192),(289,12148154512),(290,10200932384),(291,64878904459355),(295,1053962171786944566),(300,463918595744325646),(309,13825605713),(313,14027440272),(317,129208119943282),(321,120410953375858),(325,128656685875318),(331,842273747042017394),(335,1017933926738837618),(344,10604478497),(357,118208171548817),(366,129208120270962),(378,10671595665),(379,67078129041455),(382,15705333875),(385,15436898419),(388,16443416690),(422,3758481440),(430,16443400371),(432,1099002568590942322),(435,846779546565165170),(438,842274297670320242),(452,8188248111),(457,14630740083),(462,93469830922286),(472,15436013683),(480,12483256435),(482,103366643867762),(489,8671010163818981802098),(500,824246703410593945),(512,12215058489),(555,8634098664021563957402),(576,15436726383),(595,14362787959),(596,15436529783),(601,111613048217770),(607,32988570320927),(612,12685107368),(615,113261912449102),(619,1491001),(620,1753207),(622,113812004143263),(630,12550758446),(636,1491063),(642,30789547065375),(644,103366643630126),(648,15704383535),(666,3691380768),(685,124807925784691),(690,87971601793169),(693,119311374598343),(695,32438814507037),(699,14765744338),(717,819741997626818590),(733,129207382007995),(743,87971601793039),(774,102816485294234),(775,120409073991837),(776,113261912383542),(784,103366643679391),(795,103907070312479),(799,15704998011),(803,100065222270992),(809,126456051982451),(810,119858982215770),(814,129207784521915),(823,102815075917981),(826,103907070435360)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2568065,get4 s2568065 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2568065 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (w 0xe423183c10369 0xe6007800d00ea 0x30201ec56f0829 0xe41e08041867e) (w 0xde01b80488073 0xee006803b07a5 0x3403a8187007d 0x101c0d381f4807f)) (q (w 0xdc03080a1029a 0x14221800f00ca 0x34c01e4037807e 0x6c239811501ba) (w 0x6200dc15100ce 0x110a00cc0370c7e 0x136400c80050076 0x113c01f80370036))) (q (q (w 0x3c01c80050886 0xbd401a400d801a 0x110c00780bf005e 0x33a00cc005001a) (w 0x3422180cd002e 0x1600c800f000a 0x3600284d70025 0x14027860f0562)) (q (w 0x5e11b8004801f 0x132200cc30301f5 0x3c00c836701b2 0x8c007c005009e) (w 0x5a400240198ca6 0x8e0e680048037 0x1201ac1270009 0x24400240378132)))) (q (q (q (w 0xee04980048073 0x1201ec08d0009 0x6e4002403f8112 0x12e0de80048093) (w 0x12027c1d30009 0x5ac0024053837e 0x176276800480ab 0x12031c1d10009)) (q (w 0x16ec0024067839e 0x1d6040800480db 0x1203bc0830009 0x2c00240798136) (w 0x1fe28480048017 0x12040c4b30009 0x29c002408386da 0x2261e28004810f))) (q (q (w 0x12046c65d0009 0x18840024091816a 0x4e00980048127 0x1204ac0f70009) (w 0x38400240998202 0x2860fb80048137 0x12051c27b0009 0x183400240a781d2)) (q (w 0x2ae07580048153 0x12056c66f0009 0x137400240af81e2 0x8601080048167) (w 0x1205ac2970009 0x3f4002401d803a 0x2e61ce80e2800b 0x12a40e3400b8016))))) (q (q (q (q (w 0xd841b481628177 0x3c0c9809d0602 0xe9c03f409d8032 0xa0c1b080370aee) (w 0x6600780190602 0x40ae84d70409 0x3c04e801908c6 0x43402a80008033)) (q (w 0x11a013c0270003 0x64c0138055053e 0x3c00c80010602 0x1340d480ba8003) (w 0x5403a400f8002 0x7600e80198746 0x2dc00e81db049d 0xac40e080170902))) (q (q (w 0x3c0258001009e 0x2dc00681a8801f 0xac2006c1610002 0x3c0068017807a) (w 0x11a40b08246801b 0x3405583b10002 0x3601980868003 0x4a000c0af0001)) (q (w 0x24065400f833e 0x2e054800a8013 0x4e084810300a1 0xa2a00ec05d00a5) (w 0x135c0644027894e 0x18c025403d87ee 0x7bc32a404780ba 0x166c0c08535099e)))) (q (q (q (w 0x53402581c10352 0x1c4061800500e6 0x2c042801508ae 0x11c07180c50042) (w 0x403b801d0036 0x15ac058400580ba 0x30c03980ff00b6 0x1c4042808f0026)) (q (w 0xc158806701c6 0x6c0258005017e 0x400e805d00ee 0x2e0fc8024800b) (w 0x26c01180110171 0x99a009c05d000a 0x28404080c30ab6 0x4e02e80130122))) (q (q (w 0x184200ac0370009 0xe4c0fc8181001e 0x2a007c013002a 0x12005c00f021a) (w 0x122005c00b002e 0x2e4007c01b0046 0x25a006c00d0066 0x2c02e800d007a)) (q (w 0x1402e808a801b 0x1ec00780e28027 0x2c02e801300e6 0x82c15f82ac801f) (w 0xc2407381ff00d2 0x27c12883a906ba 0x840d4802704e6 0x20402481350266)))))) (q (q (q (q (q (w 0x16403880e300fa 0x3c00880130486 0x140008037001a 0x1400b805d0016) (w 0x13400c804a800b 0x19405282fd00f2 0x1e40088001000a 0x14052806505fa)) (q (w 0x174053400b8002 0x4002800b00aa 0xd41964001815e 0xd340004005847a) (w 0x3606b80008017 0xd32007c1e50001 0xe84002401189ae 0x104000400580da))) (q (q (w 0x4c2002c0050726 0x160028001067e 0x2f2009c23b0119 0x562b280d5005e) (w 0x2200bc151047d 0x2ca004c0bf07d2 0x31c00b4019817e 0x1405140178002)) (q (w 0x77431b80888037 0x1400081510016 0x782005c017018e 0x20a006c005001a) (w 0xd3409f819b01ca 0xb4002800102a2 0x5e00280950002 0x100400080030699)))) (q (q (q (w 0x74022834c803b 0x7600580010802 0x22010c2450001 0x2c01080cb007e) (w 0xb740094009803a 0x67c006400b800a 0xa425f400d8886 0x419081510a0a)) (q (w 0x4035800f088a 0x36000817d001a 0x254000834b002d 0x34213800f800a) (w 0x4e00283d2801b 0x10c009806f00ad 0x24000800b0062 0x140068003017e))) (q (q (w 0xe1402f819f0282 0x400681070886 0xd405a400b884e 0x34158800b000a) (w 0x3600880008017 0x4ba007c427001e 0x11a401c82e7003e 0x11cc1588397009e)) (q (w 0xbdc007820f0016 0xe1400580010a22 0x2e00781070886 0xac4005804f0111) (w 0x24a005c005001e 0x3e00081510cea 0x11cc0b9832306a1 0x7d2008c151075a))))) (q (q (w 0x544008802b0c8e 0x3c06a826b08b6 0x2c00d80090002 0x7941274007800e) (w 0x1e00d80070002 0xe22007c03b0029 0x6003800109f2 0xc056800f0199)) (q (w 0x60058001017e 0x3c00482cb0015 0xfc2e740038016 0x33422d826b04b2) (w 0x41c00c800308e2 0x4005800d017e 0x18401d80988003 0x24002800b0002)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 5 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H3_R1.H2 := by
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
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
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
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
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
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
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
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  intro h48 h67 h69 h73 h95 h126 h128 h143
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := posOk (f:=f) (i:=69) ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mpr h69)
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u143 := posOk (f:=f) (i:=143) ((endpointIff z 14 (by decide)).mpr h143)
  have u1 := Z1
  have u65 := Z2
  have u81 := (R u69 (R u65 Z29 65) 69)
  have u97 := (R u69 (R u65 Z30 65) 69)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u124 := (R u128 (R u127 (R u126 Z3291 126) 127) 128)
  have u120 := (R u128 (R u127 (R u126 Z3292 126) 127) 128)
  have u112 := (R u128 (R u127 (R u126 Z3293 126) 127) 128)
  have u96 := (R u128 (R u127 (R u126 Z3294 126) 127) 128)
  have u205 := (R u143 Z3460 143)
  have u208 := (R u143 Z3462 143)
  have u210 := (R u143 Z3463 143)
  have u212 := (R u143 Z3464 143)
  have u213 := (R u143 Z3465 143)
  have u215 := (R u143 Z3467 143)
  have u216 := (R u215 Z3620 215)
  have u167 := (R Z3688 u216 216)
  have u171 := (R Z3724 u216 216)
  have u173 := (R Z3741 u216 216)
  have u214 := (R u213 Z3763 213)
  have u179 := (R Z3791 u214 214)
  have u181 := (R Z3808 u214 214)
  have u211 := (R u212 Z3830 212)
  have u184 := (R Z3831 u214 214)
  have u185 := (R Z3840 u214 214)
  have u209 := (R u210 Z3861 210)
  have u188 := (R Z3863 u214 214)
  have u207 := (R u208 Z3875 208)
  have u206 := (R u205 Z3881 205)
  have u191 := (R Z3885 u214 214)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3999 u48 48) u112 112)
  have u32 := (R (R (R Z4070 u48 48) u96 96) u112 112)
  have u33 := (R (R Z4085 u48 48) u112 112)
  have u50 := (R (R Z4133 u48 48) u112 112)
  have u114 := (R (R Z4134 u48 48) u112 112)
  have u56 := (R (R (R Z4137 u48 48) u112 112) u120 120)
  have u60 := (R (R (R Z4139 u48 48) u112 112) u124 124)
  have u151 := (R Z3540 u211 211)
  have u155 := (R Z3575 u209 209)
  have u157 := (R Z3591 u207 207)
  have u160 := (R Z3614 u206 206)
  have good : Claims4 f s2568065 := ⟨⟨⟨⟨⟨(R u1 Z9 1),Z1746,Z3923,(R u1 Z9 1)⟩,⟨Z622,Z2096,Z622,Z622⟩,⟨(R u82 Z998 82),(R (R (R Z2537 u81 81) u97 97) u114 114),(R u82 Z998 82),(R u82 Z998 82)⟩,⟨(R u82 Z1332 82),(R u63 Z3035 63),(R u82 Z1332 82),(R u82 Z1332 82)⟩⟩,⟨⟨(R u69 Z282 69),(R u98 Z1838 98),Z3969,(R u69 Z282 69)⟩,⟨Z718,(R Z2192 u171 171),Z718,Z718⟩,⟨(R u69 Z1063 69),Z2700,(R u69 Z1063 69),(R u69 Z1063 69)⟩,⟨(R u60 Z1404 60),(R u128 (R u126 Z3217 126) 128),(R u60 Z1404 60),(R u60 Z1404 60)⟩⟩,⟨⟨Z399,(R u34 Z1917 34),Z4040,Z399⟩,⟨Z779,(R (R Z2270 u112 112) u124 124),Z779,Z779⟩,⟨(R Z1155 u151 151),(R u63 Z2817 63),(R Z1155 u151 151),(R Z1155 u151 151)⟩,⟨Z1500,Z3324,Z1500,Z1500⟩⟩,⟨⟨Z544,(R Z2006 u111 111),Z4114,Z544⟩,⟨(R u82 Z910 82),Z2362,(R u82 Z910 82),(R u82 Z910 82)⟩,⟨(R Z1259 u17 17),(R (R Z2959 u123 123) u125 125),(R Z1259 u17 17),(R Z1259 u17 17)⟩,⟨(R u63 Z1568 63),Z3823,(R u63 Z1568 63),(R u63 Z1568 63)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z221 65) 69),Z1778,Z3935,(R u69 (R u65 Z221 65) 69)⟩,⟨Z647,(R (R Z2115 u73 73) u97 97),Z647,Z647⟩,⟨(R u82 Z1008 82),Z2604,(R u82 Z1008 82),(R u82 Z1008 82)⟩,⟨(R Z1364 u155 155),(R (R (R u60 Z3092 60) u64 64) u188 188),(R Z1364 u155 155),(R Z1364 u155 155)⟩⟩,⟨⟨Z309,Z1852,Z3975,Z309⟩,⟨Z722,Z2200,Z722,Z722⟩,⟨(R u18 Z1087 18),(R (R Z2747 u119 119) u125 125),(R u18 Z1087 18),(R u18 Z1087 18)⟩,⟨Z1428,(R u126 (R Z3228 u125 125) 126),Z1428,Z1428⟩⟩,⟨⟨Z403,(R u98 Z1942 98),Z4047,Z403⟩,⟨(R u32 Z785 32),(R Z2300 u173 173),(R u32 Z785 32),(R u32 Z785 32)⟩,⟨(R (R Z1180 u95 95) u119 119),(R u63 Z2824 63),(R (R Z1180 u95 95) u119 119),(R (R Z1180 u95 95) u119 119)⟩,⟨(R Z1525 u62 62),Z3491,(R Z1525 u62 62),(R Z1525 u62 62)⟩⟩,⟨⟨(R (R Z559 u67 67) u73 73),Z2011,(R (R Z4124 u48 48) u112 112),(R (R Z559 u67 67) u73 73)⟩,⟨(R Z940 u17 17),(R u126 Z2374 126),(R Z940 u17 17),(R Z940 u17 17)⟩,⟨Z1268,Z2965,Z1268,Z1268⟩,⟨(R u63 Z1573 63),Z3868,(R u63 Z1573 63),(R u63 Z1573 63)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z231 65) 69),(R (R Z1795 u67 67) u97 97),Z3950,(R u69 (R u65 Z231 65) 69)⟩,⟨Z654,(R u98 Z2148 98),Z654,Z654⟩,⟨(R u82 Z1012 82),Z2636,(R u82 Z1012 82),(R u82 Z1012 82)⟩,⟨Z1381,(R u63 Z3135 63),Z1381,Z1381⟩⟩,⟨⟨(R u69 Z329 69),Z1881,Z4018,(R u69 Z329 69)⟩,⟨Z752,(R (R Z2221 u111 111) u123 123),Z752,Z752⟩,⟨(R u82 Z1113 82),Z2753,(R u82 Z1113 82),(R u82 Z1113 82)⟩,⟨(R Z1470 u157 157),(R u63 Z3240 63),(R Z1470 u157 157),(R Z1470 u157 157)⟩⟩,⟨⟨Z498,Z1955,Z4059,Z498⟩,⟨Z804,(R (R Z2323 u111 111) u125 125),Z804,Z804⟩,⟨(R u56 (R u32 Z1191 32) 56),(R (R (R u56 Z2883 56) u64 64) u184 184),(R u56 (R u32 Z1191 32) 56),(R u56 (R u32 Z1191 32) 56)⟩,⟨(R u126 Z1535 126),Z3500,(R u126 Z1535 126),(R u126 Z1535 126)⟩⟩,⟨⟨Z593,(R (R Z2058 u112 112) u120 120),(R (R Z4135 u48 48) u112 112),Z593⟩,⟨Z952,(R u63 Z2396 63),Z952,Z952⟩,⟨(R (R Z1286 u73 73) u81 81),(R (R Z3015 u114 114) u124 124),(R (R Z1286 u73 73) u81 81),(R (R Z1286 u73 73) u81 81)⟩,⟨(R (R (R u32 Z1629 32) u64 64) u160 160),Z3906,(R (R (R u32 Z1629 32) u64 64) u160 160),(R (R (R u32 Z1629 32) u64 64) u160 160)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z238 65) 69),(R u98 Z1828 98),Z3956,(R u69 (R u65 Z238 65) 69)⟩,⟨(R u69 Z664 69),(R u98 Z2157 98),(R u69 Z664 69),(R u69 Z664 69)⟩,⟨Z1053,(R (R Z2646 u119 119) u123 123),Z1053,Z1053⟩,⟨(R (R Z1393 u95 95) u123 123),(R u63 Z3139 63),(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩⟩,⟨⟨(R u69 Z341 69),(R u69 Z1893 69),Z4029,(R u69 Z341 69)⟩,⟨(R (R Z774 u95 95) u111 111),(R u60 Z2231 60),(R (R Z774 u95 95) u111 111),(R (R Z774 u95 95) u111 111)⟩,⟨Z1133,(R u63 (R u56 Z2808 56) 63),Z1133,Z1133⟩,⟨(R (R Z1495 u95 95) u125 125),(R u63 Z3244 63),(R (R Z1495 u95 95) u125 125),(R (R Z1495 u95 95) u125 125)⟩⟩,⟨⟨Z518,(R Z1983 u167 167),Z4104,Z518⟩,⟨(R (R Z827 u96 96) u112 112),(R (R Z2328 u111 111) u125 125),(R (R Z827 u96 96) u112 112),(R (R Z827 u96 96) u112 112)⟩,⟨Z1214,(R Z2938 u185 185),Z1214,Z1214⟩,⟨(R u63 (R u32 Z1557 32) 63),Z3639,(R u63 (R u32 Z1557 32) 63),(R u63 (R u32 Z1557 32) 63)⟩⟩,⟨⟨Z616,Z2064,Z4155,Z616⟩,⟨(R (R Z967 u67 67) u81 81),(R u63 Z2402 63),(R (R Z967 u67 67) u81 81),(R (R Z967 u67 67) u81 81)⟩,⟨(R u82 Z1319 82),(R u63 (R u60 Z3025 60) 63),(R u82 Z1319 82),(R u82 Z1319 82)⟩,⟨(R u98 Z1735 98),Z3912,(R u98 Z1735 98),(R u98 Z1735 98)⟩⟩⟩⟩,⟨⟨⟨⟨Z184,Z1763,Z3929,Z184⟩,⟨Z628,Z2102,Z628,Z628⟩,⟨(R u82 Z999 82),(R (R (R Z2538 u81 81) u97 97) u114 114),(R u82 Z999 82),(R u82 Z999 82)⟩,⟨Z1341,(R u63 Z3036 63),Z1341,Z1341⟩⟩,⟨⟨Z287,(R u98 Z1839 98),Z3970,Z287⟩,⟨Z719,(R Z2193 u171 171),Z719,Z719⟩,⟨Z1064,Z2708,Z1064,Z1064⟩,⟨(R u60 (R u32 Z1407 32) 60),(R u128 (R u126 Z3218 126) 128),(R u60 (R u32 Z1407 32) 60),(R u60 (R u32 Z1407 32) 60)⟩⟩,⟨⟨Z400,(R u98 Z1932 98),(R (R Z4041 u48 48) u112 112),Z400⟩,⟨(R u32 Z780 32),(R Z2297 u173 173),(R u32 Z780 32),(R u32 Z780 32)⟩,⟨(R Z1176 u95 95),(R u63 Z2820 63),(R Z1176 u95 95),(R Z1176 u95 95)⟩,⟨(R u32 Z1503 32),Z3328,(R u32 Z1503 32),(R u32 Z1503 32)⟩⟩,⟨⟨Z545,(R (R Z2008 u111 111) u119 119),(R (R Z4115 u48 48) u112 112),Z545⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u126 Z2363 126),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨(R Z1260 u17 17),(R (R Z2960 u123 123) u125 125),(R Z1260 u17 17),(R Z1260 u17 17)⟩,⟨(R u63 Z1569 63),Z3849,(R u63 Z1569 63),(R u63 Z1569 63)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z225 65) 69),Z1780,Z3940,(R u69 (R u65 Z225 65) 69)⟩,⟨Z648,(R (R Z2116 u73 73) u97 97),Z648,Z648⟩,⟨(R u82 Z1009 82),(R Z2615 u179 179),(R u82 Z1009 82),(R u82 Z1009 82)⟩,⟨(R Z1366 u155 155),(R (R (R u60 Z3093 60) u64 64) u188 188),(R Z1366 u155 155),(R Z1366 u155 155)⟩⟩,⟨⟨Z310,Z1854,Z3976,Z310⟩,⟨Z723,Z2211,Z723,Z723⟩,⟨(R u18 Z1094 18),(R (R Z2748 u119 119) u125 125),(R u18 Z1094 18),(R u18 Z1094 18)⟩,⟨(R (R Z1442 u96 96) u124 124),(R u63 Z3237 63),(R (R Z1442 u96 96) u124 124),(R (R Z1442 u96 96) u124 124)⟩⟩,⟨⟨Z405,(R u98 Z1943 98),Z4053,Z405⟩,⟨(R u32 Z789 32),(R Z2302 u173 173),(R u32 Z789 32),(R u32 Z789 32)⟩,⟨(R (R Z1181 u95 95) u119 119),(R u63 Z2826 63),(R (R Z1181 u95 95) u119 119),(R (R Z1181 u95 95) u119 119)⟩,⟨Z1532,Z3493,Z1532,Z1532⟩⟩,⟨⟨(R (R Z560 u67 67) u73 73),(R u56 Z2021 56),Z4127,(R (R Z560 u67 67) u73 73)⟩,⟨(R Z941 u17 17),(R u126 Z2375 126),(R Z941 u17 17),(R Z941 u17 17)⟩,⟨Z1274,(R (R Z2990 u50 50) u62 62),Z1274,Z1274⟩,⟨(R u32 Z1617 32),Z3897,(R u32 Z1617 32),(R u32 Z1617 32)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z232 65) 69),(R (R Z1796 u67 67) u97 97),Z3951,(R u69 (R u65 Z232 65) 69)⟩,⟨(R u69 Z658 69),(R u98 Z2151 98),(R u69 Z658 69),(R u69 Z658 69)⟩,⟨Z1023,(R (R Z2641 u119 119) u123 123),Z1023,Z1023⟩,⟨(R (R Z1389 u95 95) u123 123),(R u63 Z3136 63),(R (R Z1389 u95 95) u123 123),(R (R Z1389 u95 95) u123 123)⟩⟩,⟨⟨(R u69 Z330 69),(R u69 Z1882 69),Z4022,(R u69 Z330 69)⟩,⟨Z755,(R (R Z2222 u111 111) u123 123),Z755,Z755⟩,⟨(R u82 Z1114 82),(R (R Z2778 u50 50) u62 62),(R u82 Z1114 82),(R u82 Z1114 82)⟩,⟨(R Z1471 u157 157),(R u63 Z3241 63),(R Z1471 u157 157),(R Z1471 u157 157)⟩⟩,⟨⟨(R (R Z509 u66 66) u73 73),Z1958,Z4060,(R (R Z509 u66 66) u73 73)⟩,⟨Z805,(R Z2324 u111 111),Z805,Z805⟩,⟨(R u56 Z1192 56),(R (R (R u56 Z2884 56) u64 64) u184 184),(R u56 Z1192 56),(R u56 Z1192 56)⟩,⟨(R u126 Z1536 126),Z3553,(R u126 Z1536 126),(R u126 Z1536 126)⟩⟩,⟨⟨Z606,(R (R Z2061 u112 112) u120 120),(R (R Z4136 u48 48) u112 112),Z606⟩,⟨Z961,(R u63 Z2398 63),Z961,Z961⟩,⟨(R u18 Z1293 18),(R u63 (R u60 Z3019 60) 63),(R u18 Z1293 18),(R u18 Z1293 18)⟩,⟨(R (R (R u32 Z1630 32) u64 64) u160 160),Z3907,(R (R (R u32 Z1630 32) u64 64) u160 160),(R (R (R u32 Z1630 32) u64 64) u160 160)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z239 65) 69),(R u98 Z1829 98),Z3963,(R u69 (R u65 Z239 65) 69)⟩,⟨(R Z667 u73 73),(R u98 Z2158 98),(R Z667 u73 73),(R Z667 u73 73)⟩,⟨(R u69 Z1057 69),Z2647,(R u69 Z1057 69),(R u69 Z1057 69)⟩,⟨Z1394,(R u63 Z3140 63),Z1394,Z1394⟩⟩,⟨⟨(R u69 Z342 69),(R u69 Z1894 69),Z4034,(R u69 Z342 69)⟩,⟨(R (R Z775 u95 95) u111 111),(R u60 Z2233 60),(R (R Z775 u95 95) u111 111),(R (R Z775 u95 95) u111 111)⟩,⟨(R Z1151 u151 151),(R u63 (R u56 Z2811 56) 63),(R Z1151 u151 151),(R Z1151 u151 151)⟩,⟨(R (R Z1496 u95 95) u125 125),(R u63 Z3245 63),(R (R Z1496 u95 95) u125 125),(R (R Z1496 u95 95) u125 125)⟩⟩,⟨⟨Z519,(R Z1984 u167 167),(R (R Z4105 u48 48) u112 112),Z519⟩,⟨(R (R Z829 u96 96) u112 112),Z2329,(R (R Z829 u96 96) u112 112),(R (R Z829 u96 96) u112 112)⟩,⟨(R (R Z1234 u96 96) u120 120),Z2946,(R (R Z1234 u96 96) u120 120),(R (R Z1234 u96 96) u120 120)⟩,⟨(R u63 (R u32 Z1560 32) 63),Z3649,(R u63 (R u32 Z1560 32) 63),(R u63 (R u32 Z1560 32) 63)⟩⟩,⟨⟨Z617,Z2077,Z4159,Z617⟩,⟨(R (R Z969 u67 67) u81 81),Z2488,(R (R Z969 u67 67) u81 81),(R (R Z969 u67 67) u81 81)⟩,⟨(R u82 Z1323 82),(R u63 Z3029 63),(R u82 Z1323 82),(R u82 Z1323 82)⟩,⟨(R u98 Z1736 98),Z3913,(R u98 Z1736 98),(R u98 Z1736 98)⟩⟩⟩⟩,⟨⟨⟨⟨Z185,(R Z1769 u33 33),Z3930,Z185⟩,⟨Z634,(R (R Z2112 u73 73) u97 97),Z634,Z634⟩,⟨(R u82 Z1000 82),(R (R (R Z2539 u81 81) u97 97) u114 114),(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨Z1356,(R u63 Z3037 63),Z1356,Z1356⟩⟩,⟨⟨Z300,(R u98 Z1840 98),Z3971,Z300⟩,⟨Z720,(R Z2195 u171 171),Z720,Z720⟩,⟨(R u69 Z1065 69),(R Z2724 u181 181),(R u69 Z1065 69),(R u69 Z1065 69)⟩,⟨(R u60 (R u32 Z1412 32) 60),(R u128 (R u126 Z3219 126) 128),(R u60 (R u32 Z1412 32) 60),(R u60 (R u32 Z1412 32) 60)⟩⟩,⟨⟨Z401,(R u98 Z1936 98),Z4044,Z401⟩,⟨Z782,(R Z2298 u173 173),Z782,Z782⟩,⟨(R (R Z1177 u95 95) u119 119),(R u63 Z2821 63),(R (R Z1177 u95 95) u119 119),(R (R Z1177 u95 95) u119 119)⟩,⟨(R u32 Z1512 32),Z3488,(R u32 Z1512 32),(R u32 Z1512 32)⟩⟩,⟨⟨Z548,(R (R Z2009 u111 111) u119 119),Z4118,Z548⟩,⟨Z917,Z2364,Z917,Z917⟩,⟨Z1262,(R (R Z2961 u123 123) u125 125),Z1262,Z1262⟩,⟨(R u63 Z1571 63),Z3854,(R u63 Z1571 63),(R u63 Z1571 63)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z226 65) 69),Z1789,Z3945,(R u69 (R u65 Z226 65) 69)⟩,⟨(R u69 Z652 69),(R u34 Z2131 34),(R u69 Z652 69),(R u69 Z652 69)⟩,⟨(R u82 Z1010 82),(R Z2616 u179 179),(R u82 Z1010 82),(R u82 Z1010 82)⟩,⟨(R Z1367 u155 155),(R (R (R u60 Z3094 60) u64 64) u188 188),(R Z1367 u155 155),(R Z1367 u155 155)⟩⟩,⟨⟨Z320,Z1866,Z3978,Z320⟩,⟨Z724,(R (R Z2217 u111 111) u123 123),Z724,Z724⟩,⟨(R u82 Z1103 82),(R (R Z2750 u119 119) u125 125),(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨Z1447,(R u63 Z3238 63),Z1447,Z1447⟩⟩,⟨⟨(R u1 Z426 1),(R u98 Z1944 98),Z4055,(R u1 Z426 1)⟩,⟨(R u32 Z791 32),Z2307,(R u32 Z791 32),(R u32 Z791 32)⟩,⟨Z1182,(R (R (R u56 Z2880 56) u64 64) u184 184),Z1182,Z1182⟩,⟨(R u126 Z1533 126),Z3495,(R u126 Z1533 126),(R u126 Z1533 126)⟩⟩,⟨⟨(R (R Z562 u67 67) u73 73),Z2041,Z4128,(R (R Z562 u67 67) u73 73)⟩,⟨Z948,(R Z2377 u112 112),Z948,Z948⟩,⟨(R (R Z1282 u73 73) u81 81),(R u126 Z2997 126),(R (R Z1282 u73 73) u81 81),(R (R Z1282 u73 73) u81 81)⟩,⟨(R u32 Z1623 32),Z3901,(R u32 Z1623 32),(R u32 Z1623 32)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z233 65) 69),(R u98 Z1826 98),(R (R Z3952 u48 48) u112 112),(R u69 (R u65 Z233 65) 69)⟩,⟨(R u69 Z659 69),(R u98 Z2152 98),(R u69 Z659 69),(R u69 Z659 69)⟩,⟨Z1038,(R (R Z2642 u119 119) u123 123),Z1038,Z1038⟩,⟨(R (R Z1390 u95 95) u123 123),(R u63 Z3137 63),(R (R Z1390 u95 95) u123 123),(R (R Z1390 u95 95) u123 123)⟩⟩,⟨⟨Z336,(R u69 Z1887 69),(R (R Z4025 u48 48) u112 112),Z336⟩,⟨(R Z772 u111 111),Z2223,(R Z772 u111 111),(R Z772 u111 111)⟩,⟨(R u82 Z1115 82),(R u126 Z2787 126),(R u82 Z1115 82),(R u82 Z1115 82)⟩,⟨(R Z1473 u157 157),(R u63 Z3242 63),(R Z1473 u157 157),(R Z1473 u157 157)⟩⟩,⟨⟨(R (R Z510 u66 66) u73 73),(R Z1979 u167 167),Z4062,(R (R Z510 u66 66) u73 73)⟩,⟨Z808,(R (R Z2325 u111 111) u125 125),Z808,Z808⟩,⟨(R u56 (R u32 Z1202 32) 56),Z2912,(R u56 (R u32 Z1202 32) 56),(R u56 (R u32 Z1202 32) 56)⟩,⟨(R u126 Z1545 126),Z3559,(R u126 Z1545 126),(R u126 Z1545 126)⟩⟩,⟨⟨Z612,(R (R Z2062 u112 112) u120 120),(R (R Z4138 u48 48) u112 112),Z612⟩,⟨(R (R Z964 u67 67) u81 81),(R u63 Z2399 63),(R (R Z964 u67 67) u81 81),(R (R Z964 u67 67) u81 81)⟩,⟨(R u18 Z1297 18),(R u63 (R u60 Z3023 60) 63),(R u18 Z1297 18),(R u18 Z1297 18)⟩,⟨(R (R (R u32 Z1631 32) u64 64) u160 160),Z3908,(R (R (R u32 Z1631 32) u64 64) u160 160),(R (R (R u32 Z1631 32) u64 64) u160 160)⟩⟩⟩,⟨⟨⟨(R u69 Z244 69),(R u98 Z1836 98),Z3964,(R u69 Z244 69)⟩,⟨Z671,Z2166,Z671,Z671⟩,⟨Z1058,(R u60 (R u56 Z2652 56) 60),Z1058,Z1058⟩,⟨(R u32 Z1400 32),(R u128 (R u126 Z3215 126) 128),(R u32 Z1400 32),(R u32 Z1400 32)⟩⟩,⟨⟨Z346,(R u69 Z1898 69),Z4038,Z346⟩,⟨(R (R Z776 u95 95) u111 111),Z2253,(R (R Z776 u95 95) u111 111),(R (R Z776 u95 95) u111 111)⟩,⟨(R Z1153 u151 151),(R u63 (R u56 Z2814 56) 63),(R Z1153 u151 151),(R Z1153 u151 151)⟩,⟨(R (R Z1497 u95 95) u125 125),(R u63 Z3246 63),(R (R Z1497 u95 95) u125 125),(R (R Z1497 u95 95) u125 125)⟩⟩,⟨⟨Z522,Z1997,Z4108,Z522⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z2338,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨Z1235,Z2948,Z1235,Z1235⟩,⟨(R u63 (R u32 Z1562 32) 63),Z3756,(R u63 (R u32 Z1562 32) 63),(R u63 (R u32 Z1562 32) 63)⟩⟩,⟨⟨Z618,Z2091,Z618,Z618⟩,⟨(R u18 Z971 18),Z2499,(R u18 Z971 18),(R u18 Z971 18)⟩,⟨(R u82 Z1325 82),(R u63 Z3030 63),(R u82 Z1325 82),(R u82 Z1325 82)⟩,⟨(R u98 Z1739 98),Z3918,(R u98 Z1739 98),(R u98 Z1739 98)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z190 u66 66) u67 67),Z1777,(R (R Z3931 u48 48) u112 112),(R (R Z190 u66 66) u67 67)⟩,⟨(R u69 Z646 69),(R (R Z2114 u73 73) u97 97),(R u69 Z646 69),(R u69 Z646 69)⟩,⟨(R u82 Z1007 82),Z2594,(R u82 Z1007 82),(R u82 Z1007 82)⟩,⟨(R Z1363 u155 155),(R u60 Z3080 60),(R Z1363 u155 155),(R Z1363 u155 155)⟩⟩,⟨⟨Z308,(R u98 Z1841 98),(R (R Z3972 u48 48) u112 112),Z308⟩,⟨Z721,(R Z2196 u171 171),Z721,Z721⟩,⟨(R u69 Z1069 69),(R Z2726 u181 181),(R u69 Z1069 69),(R u69 Z1069 69)⟩,⟨(R u60 (R u32 Z1413 32) 60),(R u126 Z3222 126),(R u60 (R u32 Z1413 32) 60),(R u60 (R u32 Z1413 32) 60)⟩⟩,⟨⟨Z402,(R u98 Z1937 98),Z4045,Z402⟩,⟨(R u32 Z783 32),(R Z2299 u173 173),(R u32 Z783 32),(R u32 Z783 32)⟩,⟨(R (R Z1179 u95 95) u119 119),(R u63 Z2823 63),(R (R Z1179 u95 95) u119 119),(R (R Z1179 u95 95) u119 119)⟩,⟨(R u32 Z1514 32),Z3489,(R u32 Z1514 32),(R u32 Z1514 32)⟩⟩,⟨⟨Z557,(R (R Z2010 u111 111) u119 119),Z4121,Z557⟩,⟨Z935,(R u126 Z2365 126),Z935,Z935⟩,⟨Z1265,(R (R Z2964 u123 123) u125 125),Z1265,Z1265⟩,⟨(R u63 Z1572 63),Z3866,(R u63 Z1572 63),(R u63 Z1572 63)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z227 65) 69),(R (R Z1794 u67 67) u97 97),Z3949,(R u69 (R u65 Z227 65) 69)⟩,⟨(R u69 Z653 69),(R u98 Z2145 98),(R u69 Z653 69),(R u69 Z653 69)⟩,⟨(R u82 Z1011 82),(R Z2619 u179 179),(R u82 Z1011 82),(R u82 Z1011 82)⟩,⟨Z1369,(R (R (R u60 Z3096 60) u64 64) u188 188),Z1369,Z1369⟩⟩,⟨⟨(R u69 Z328 69),Z1880,Z4017,(R u69 Z328 69)⟩,⟨Z751,(R (R Z2219 u111 111) u123 123),Z751,Z751⟩,⟨(R u82 Z1107 82),(R (R Z2752 u119 119) u125 125),(R u82 Z1107 82),(R u82 Z1107 82)⟩,⟨Z1456,(R u63 Z3239 63),Z1456,Z1456⟩⟩,⟨⟨Z497,(R u98 Z1948 98),(R (R Z4056 u48 48) u112 112),Z497⟩,⟨(R u32 Z794 32),Z2309,(R u32 Z794 32),(R u32 Z794 32)⟩,⟨(R u32 Z1190 32),(R (R (R u56 Z2881 56) u64 64) u184 184),(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨Z1534,Z3496,Z1534,Z1534⟩⟩,⟨⟨(R (R Z564 u67 67) u73 73),Z2044,Z4130,(R (R Z564 u67 67) u73 73)⟩,⟨Z950,(R u63 Z2394 63),Z950,Z950⟩,⟨(R (R Z1285 u73 73) u81 81),(R u126 Z2998 126),(R (R Z1285 u73 73) u81 81),(R (R Z1285 u73 73) u81 81)⟩,⟨(R (R (R u32 Z1628 32) u64 64) u160 160),Z3902,(R (R (R u32 Z1628 32) u64 64) u160 160),(R (R (R u32 Z1628 32) u64 64) u160 160)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z237 65) 69),(R u98 Z1827 98),Z3955,(R u69 (R u65 Z237 65) 69)⟩,⟨Z660,(R u98 Z2154 98),Z660,Z660⟩,⟨Z1051,(R (R Z2645 u119 119) u123 123),Z1051,Z1051⟩,⟨(R (R Z1392 u95 95) u123 123),(R u63 Z3138 63),(R (R Z1392 u95 95) u123 123),(R (R Z1392 u95 95) u123 123)⟩⟩,⟨⟨(R u69 Z340 69),Z1892,Z4028,(R u69 Z340 69)⟩,⟨(R (R Z773 u95 95) u111 111),(R u60 Z2226 60),(R (R Z773 u95 95) u111 111),(R (R Z773 u95 95) u111 111)⟩,⟨Z1129,(R u126 Z2788 126),Z1129,Z1129⟩,⟨Z1481,(R u63 Z3243 63),Z1481,Z1481⟩⟩,⟨⟨Z512,(R Z1982 u167 167),Z4103,Z512⟩,⟨(R (R Z826 u96 96) u112 112),(R (R Z2326 u111 111) u125 125),(R (R Z826 u96 96) u112 112),(R (R Z826 u96 96) u112 112)⟩,⟨Z1211,Z2919,Z1211,Z1211⟩,⟨(R u126 Z1546 126),Z3602,(R u126 Z1546 126),(R u126 Z1546 126)⟩⟩,⟨⟨Z613,(R (R Z2063 u112 112) u120 120),Z4153,Z613⟩,⟨(R (R Z966 u67 67) u81 81),(R u63 Z2401 63),(R (R Z966 u67 67) u81 81),(R (R Z966 u67 67) u81 81)⟩,⟨(R u82 Z1316 82),(R u63 (R u60 Z3024 60) 63),(R u82 Z1316 82),(R u82 Z1316 82)⟩,⟨(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R Z3909 u48 48) u112 112),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50)⟩⟩⟩,⟨⟨⟨(R u69 Z275 69),(R u98 Z1837 98),Z3965,(R u69 Z275 69)⟩,⟨Z701,Z2170,Z701,Z701⟩,⟨(R u69 Z1059 69),(R (R (R Z2699 u114 114) u120 120) u124 124),(R u69 Z1059 69),(R u69 Z1059 69)⟩,⟨(R u60 (R u32 Z1401 32) 60),(R u128 (R u126 Z3216 126) 128),(R u60 (R u32 Z1401 32) 60),(R u60 (R u32 Z1401 32) 60)⟩⟩,⟨⟨Z398,(R Z1899 u97 97),Z4039,Z398⟩,⟨Z777,Z2258,Z777,Z777⟩,⟨(R Z1154 u151 151),(R u63 (R u56 Z2815 56) 63),(R Z1154 u151 151),(R Z1154 u151 151)⟩,⟨(R (R Z1499 u95 95) u125 125),(R (R (R u63 Z3247 63) u64 64) u191 191),(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩⟩,⟨⟨Z531,(R (R Z2005 u111 111) u119 119),Z4109,Z531⟩,⟨(R u82 Z907 82),(R u126 Z2361 126),(R u82 Z907 82),(R u82 Z907 82)⟩,⟨Z1248,Z2958,Z1248,Z1248⟩,⟨(R u63 (R u32 Z1563 32) 63),Z3813,(R u63 (R u32 Z1563 32) 63),(R u63 (R u32 Z1563 32) 63)⟩⟩,⟨⟨Z621,Z2093,Z621,Z621⟩,⟨(R u82 Z997 82),Z2525,(R u82 Z997 82),(R u82 Z997 82)⟩,⟨(R u82 Z1328 82),(R u63 Z3031 63),(R u82 Z1328 82),(R u82 Z1328 82)⟩,⟨(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z3919,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
