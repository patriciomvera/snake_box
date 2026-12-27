import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1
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
private def s2568065 : Store4 := (node (node (node (node (node (lf 548875) (lf 35737416572945) (lf 972895731106496662) (lf 9664593936)) (node (lf 1728691) (lf 66524816023577) (lf 436900847076180000) (lf 786467)) (node (lf 8117288054694580748428) (lf 125358554317000) (lf 62129856716849) (lf 1876035)) (node (lf 127005338443943) (lf 4058707078566841499662) (lf 778303) (lf 127005338443943))) (node (node (lf 2885902347) (lf 133603213615283) (lf 119311374549144) (lf 15369175064)) (node (lf 12282175639) (lf 4501284809600976371738) (lf 1876195) (lf 128654538260526)) (node (lf 87971601793166) (lf 1646665) (lf 13724904574675183108148) (lf 119861129461846)) (node (lf 12416524425) (lf 62128917192777) (lf 3162407) (lf 12416524425))) (node (node (lf 43433863536647) (lf 12416622741) (lf 120960977617098) (lf 10469769244)) (node (lf 119309428072601) (lf 103916399665309) (lf 66528037642343) (lf 133053121708086)) (node (lf 53328528777233) (lf 1663051) (lf 66527500640313) (lf 14630715482)) (node (lf 1417261) (lf 14698586323) (lf 3211601) (lf 1417261))) (node (node (lf 114910844559501) (lf 828762948696850582) (lf 14832803997) (lf 119857371365406)) (node (lf 10671595675) (lf 4228243487) (lf 1941613) (lf 13825065024)) (node (lf 10773348927599370633250) (lf 6241787981) (lf 1941725) (lf 128658296356966)) (node (lf 4058562945784431820814) (lf 16443482325) (lf 3244411) (lf 4058562945784431820814)))) (node (node (node (lf 2617368583) (lf 97318524493969) (lf 1777753) (lf 86871619387416)) (node (lf 12147990677) (lf 101717040857240) (lf 63229100089443) (lf 983075)) (node (lf 8117414157133615890572) (lf 47834057990151) (lf 67627817787443) (lf 16241279043)) (node (lf 126455515512999) (lf 113813078204559) (lf 3195139) (lf 126455515512999))) (node (node (lf 112161729937549) (lf 16308953267) (lf 51133398278171) (lf 133051108442136)) (node (lf 118209782161559) (lf 102816351084699) (lf 1892455) (lf 102266795671606)) (node (lf 18144022470681) (lf 5436416009) (lf 8121147507) (lf 126458199326806)) (node (lf 32438747504683) (lf 114912858316945) (lf 3277107) (lf 32438747504683))) (node (node (lf 113810124972175) (lf 1499191) (lf 120410617757850) (lf 128653330300956)) (node (lf 7969822190145161576596) (lf 12685107357) (lf 1925227) (lf 113262180548666)) (node (lf 53330676293657) (lf 99740291233316286277107722) (lf 545000433077911608) (lf 15704342624)) (node (lf 12684992683) (lf 16309215443) (lf 3342675) (lf 12684992683))) (node (node (lf 7674638256168252850316) (lf 101167352037526) (lf 6510338135) (lf 126454441230366)) (node (lf 14698127515) (lf 292768064398032928) (lf 1067481769849749676) (lf 827456)) (node (lf 1482925) (lf 13758980237) (lf 16443482301) (lf 15704391786)) (node (lf 96768768688294) (lf 48934106587159) (lf 95667175669776) (lf 96768768688294)))) (node (node (node (lf 4765048839) (lf 63225610018867) (lf 53332287348761) (lf 102264782405656)) (node (lf 1237015) (lf 67624059232307) (lf 133606435250403) (lf 11677491246)) (node (lf 3468267126628559273998) (lf 118211393167559) (lf 134706483716275) (lf 13825212494)) (node (lf 3825606697) (lf 113813011087502) (lf 3326211) (lf 3825606697))) (node (node (lf 25840603766799) (lf 7852171315) (lf 4501428942933745877066) (lf 95667980976156)) (node (lf 118209782210711) (lf 103366643761306) (lf 4353927053985891008550) (lf 117659958689846)) (node (lf 35736342749209) (lf 13490512009) (lf 7986896999) (lf 14362280022)) (node (lf 90068884532266470469812234) (lf 1728595) (lf 3195205) (lf 90068884532266470469812234))) (node (node (lf 113260302041231) (lf 65424633159703) (lf 53332555816989) (lf 10603487262)) (node (lf 1269787) (lf 4362592311) (lf 130307900334283) (lf 12483076154)) (node (lf 88521357598865) (lf 129207314800843) (lf 8255332411) (lf 15436914790)) (node (lf 15906250925) (lf 6241820755) (lf 3309923) (lf 15906250925))) (node (node (lf 1269909) (lf 66524279136309) (lf 6376087631) (lf 10604183582)) (node (lf 120409073901723) (lf 811075) (lf 7584210991) (lf 917568)) (node (lf 1368103) (lf 15906611405) (lf 1007727) (lf 983152)) (node (lf 1450033) (lf 4353854988144777773126) (lf 9664225296) (lf 1450033)))) (node (node (node (lf 109962438312073) (lf 102816619602099) (lf 66526963769369) (lf 117657945423896)) (node (lf 30238650327047) (lf 2287666513556575436826) (lf 1876069) (lf 11677728814)) (node (lf 88521357582479) (lf 117661570236615) (lf 134156727894194) (lf 128656685744206)) (node (lf 15637749927) (lf 53331750412305) (lf 3195173) (lf 15637749927))) (node (node (lf 43432789794827) (lf 12416622771) (lf 121510733439179) (lf 10469531676)) (node (lf 3246879176145877778440) (lf 35738222026797) (lf 1044962122311188646) (lf 15369420854)) (node (lf 53330676293663) (lf 15638143177) (lf 7986798647) (lf 126458467762266)) (node (lf 129205167055019) (lf 120410953392339) (lf 3162439) (lf 129205167055019))) (node (node (lf 97316511015053) (lf 4353710854812276670486) (lf 121510733455517) (lf 10603724830)) (node (lf 50031738724379) (lf 4228341807) (lf 129758144512202) (lf 12483166266)) (node (lf 319523) (lf 128657491869899) (lf 13946292525157864652858) (lf 16241279077)) (node (lf 61026184060967) (lf 16443416787) (lf 3252619) (lf 61026184060967))) (node (node (lf 1466519) (lf 66524279136297) (lf 6375989279) (lf 548899)) (node (lf 103914386186389) (lf 1876169) (lf 7449927759) (lf 14362001475)) (node (lf 88858040197222780681601030) (lf 61028331806791) (lf 974943) (lf 88858040197222780681601030)) (node (lf 35737416622097) (lf 119311441748167) (lf 9664462864) (lf 35737416622097))))) (node (node (node (node (lf 1161964990027087878) (lf 62126769446953) (lf 118761685926038) (lf 133050571571216)) (node (lf 945853788618670228) (lf 101717107974297) (lf 436900847076114464) (lf 1876003)) (node (lf 8117414157133615939732) (lf 1630279) (lf 1990771) (lf 15435874371)) (node (lf 127005875314855) (lf 4058707078566841466894) (lf 549504033107984446) (lf 127005875314855))) (node (node (lf 95118293082253) (lf 16308936883) (lf 119311240331416) (lf 126454038577176)) (node (lf 14429659287) (lf 103916399648939) (lf 1908965) (lf 11677859886)) (node (lf 87971601760398) (lf 5436416071) (lf 16443662549) (lf 14362083414)) (node (lf 15637881001) (lf 53331750363153) (lf 3211559) (lf 15637881001))) (node (node (lf 43433863667727) (lf 16443187381) (lf 990912328639266970) (lf 10469810204)) (node (lf 119309428007049) (lf 12685107381) (lf 66527500755017) (lf 12214796342)) (node (lf 53330676293661) (lf 50033081294923) (lf 545000433883349080) (lf 827488)) (node (lf 4094009387) (lf 16309199059) (lf 3244369) (lf 4094009387))) (node (node (lf 114910844690577) (lf 101167352135846) (lf 14832738461) (lf 10603986974)) (node (lf 102815008792731) (lf 292768064666533936) (lf 62129722712109) (lf 14362001472)) (node (lf 1417385) (lf 14027432139) (lf 1941693) (lf 15435956326)) (node (lf 4058562945234340462606) (lf 9003002018649834406036) (lf 83572547584016) (lf 4058562945234340462606)))) (node (node (node (lf 4764852231) (lf 97318457409704) (lf 53332287348821) (lf 10200834072)) (node (lf 99516339658901) (lf 101717040758936) (lf 106993846205060452603936802) (lf 100067235512366)) (node (lf 1302559) (lf 98530627489893313900199942) (lf 4501537042520553046098) (lf 983107)) (node (lf 126456052383911) (lf 114363102478534) (lf 3227907) (lf 126456052383911))) (node (node (lf 112161730035853) (lf 16308986035) (lf 51133398212635) (lf 10201530392)) (node (lf 12282224791) (lf 846779546229620890) (lf 4353927054535982596166) (lf 12214337590)) (node (lf 35736342749213) (lf 14027399367) (lf 8121147495) (lf 128657222615126)) (node (lf 58827831877675) (lf 114912858284177) (lf 3309875) (lf 58827831877675))) (node (node (lf 113811198713999) (lf 31339772796951) (lf 1810525) (lf 10469900316)) (node (lf 7969822186296669536392) (lf 12685058205) (lf 4501501009324950700106) (lf 117660227125306)) (node (lf 53330676293649) (lf 120410416455883) (lf 544999333566283832) (lf 917600)) (node (lf 11611234445) (lf 16309248211) (lf 3318163) (lf 11611234445))) (node (node (lf 7674638256168252850312) (lf 100617260679318) (lf 6510338127) (lf 128653464518686)) (node (lf 120409073885339) (lf 581699) (lf 7584211051) (lf 1876032)) (node (lf 1876141) (lf 14832771277) (lf 15906611389) (lf 133056611369066)) (node (lf 96768768688270) (lf 48934106488855) (lf 100065222246416) (lf 96768768688270)))) (node (node (node (lf 92919001391241) (lf 63225878470707) (lf 66526426882073) (lf 10201071640)) (node (lf 30238650343447) (lf 33539064422427) (lf 128658297356515) (lf 113261375242286)) (node (lf 3468267126078467915790) (lf 127007486189767) (lf 134706483585203) (lf 13825253454)) (node (lf 11879653543) (lf 1712209) (lf 3350935) (lf 11879653543))) (node (node (lf 43432789811215) (lf 4094107701) (lf 4501428942933745877018) (lf 100066027552796)) (node (lf 1253401) (lf 102816283967642) (lf 127008828350631) (lf 119858981978166)) (node (lf 53328528793625) (lf 14564335817) (lf 7986896983) (lf 14630518874)) (node (lf 102816082665643) (lf 50033618231379) (lf 3227973) (lf 102816082665643))) (node (node (lf 113261375783055) (lf 4353710855362368127014) (lf 53332555767837) (lf 95668115193886)) (node (lf 17044376608779) (lf 4362592303) (lf 130307900334251) (lf 15369453626)) (node (lf 88521223381137) (lf 119860593524939) (lf 8255266907) (lf 15705350250)) (node (lf 15906349229) (lf 6241820693) (lf 3342691) (lf 15906349229))) (node (node (lf 1466517) (lf 35737953558569) (lf 6376087583) (lf 12214255651)) (node (lf 14698373275) (lf 11953940565911115726914) (lf 7449960551) (lf 16241279040)) (node (lf 30239724216359) (lf 8707854109071898132620) (lf 1007711) (lf 16241328242)) (node (lf 35737416622125) (lf 4353854988144777773078) (lf 113259361976336) (lf 35737416622125)))) (node (node (node (lf 1812062219) (lf 12282405043) (lf 119311441764505) (lf 119856968712216)) (node (lf 47830836371463) (lf 4501284810151336230954) (lf 827491) (lf 11677769774)) (node (lf 87421577519247) (lf 126457663258823) (lf 134156727763122) (lf 13825343566)) (node (lf 12416589993) (lf 62127843434513) (lf 3260709) (lf 12416589993))) (node (node (lf 43433863536651) (lf 12685058227) (lf 121510733439131) (lf 113260167282716)) (node (lf 101715631349909) (lf 35738222026781) (lf 127558852591782) (lf 126456051843126)) (node (lf 35736342732825) (lf 14564270217) (lf 7986667575) (lf 128657491050586)) (node (lf 102266259734699) (lf 133605092925651) (lf 3211591) (lf 102266259734699))) (node (node (lf 114908697059465) (lf 101717107957927) (lf 14832853197) (lf 10603749406)) (node (lf 32437673615371) (lf 4228341791) (lf 129758144512170) (lf 133053390143546)) (node (lf 352291) (lf 1679437) (lf 2007277) (lf 16242221170)) (node (lf 61026184060943) (lf 14832836821) (lf 3342711) (lf 61026184060943))) (node (node (lf 1728663) (lf 66524279136281) (lf 53332555800657) (lf 13825064995)) (node (lf 103914654638229) (lf 1745101) (lf 7449927727) (lf 14630469699)) (node (lf 88859811084653856798556166) (lf 44535523106831) (lf 974911) (lf 88859811084653856798556166)) (node (lf 62126769446959) (lf 119311441649815) (lf 15369109520) (lf 62126769446959))))) (node (node (node (node (lf 1006706695) (lf 62126769446929) (lf 118761685827734) (lf 9664659472)) (node (lf 10537345173) (lf 101717107875993) (lf 436900846807679008) (lf 917539)) (node (lf 8117414157133615939724) (lf 56630687899719) (lf 67627817787491) (lf 15704342595)) (node (lf 127005875364007) (lf 4058707078016750108686) (lf 3162371) (lf 127005875364007))) (node (node (lf 112710479126669) (lf 12550856883) (lf 1794139) (lf 128653061865496)) (node (lf 100615985504407) (lf 103916399648923) (lf 1941733) (lf 133052584837166)) (node (lf 87421510402190) (lf 5973286983) (lf 16443662517) (lf 14362124374)) (node (lf 15637749897) (lf 62128917192721) (lf 3326247) (lf 15637749897))) (node (node (lf 81605370723237347941498886) (lf 12685058197) (lf 120960977617050) (lf 15369207836)) (node (lf 6789122479188201341064) (lf 103916399599773) (lf 128108608430249) (lf 12482773050)) (node (lf 35736342700049) (lf 58829979639883) (lf 545000433883349048) (lf 1876064)) (node (lf 4094042157) (lf 133605361377491) (lf 3162451) (lf 4094042157))) (node (node (lf 7674566190327676371080) (lf 101167352135830) (lf 995415378645057692) (lf 10604027934)) (node (lf 120407194837147) (lf 292768064666533920) (lf 15906726093) (lf 14630469696)) (node (lf 1482921) (lf 14832738507) (lf 1810621) (lf 133056342933606)) (node (lf 97318524510375) (lf 1761367) (lf 85771570872336) (lf 97318524510375)))) (node (node (node (lf 2617434119) (lf 97318323159184) (lf 53332287348809) (lf 95667712540696)) (node (lf 117108525703317) (lf 101716906541208) (lf 106994141352965631956762658) (lf 102266258800686)) (node (lf 3468267126628559306774) (lf 98531217785703672605851654) (lf 4501537041969656250418) (lf 117661569302606)) (node (lf 1384489) (lf 114363102478478) (lf 3285391) (lf 1384489))) (node (node (lf 1171471) (lf 1089973376620331187) (lf 67626206978075) (lf 86871887822876)) (node (lf 14429708439) (lf 103366643826858) (lf 4353927054535982596134) (lf 12214362166)) (node (lf 53328528793629) (lf 14564270279) (lf 8121147479) (lf 14362214486)) (node (lf 32438747488267) (lf 114912791199944) (lf 3350935) (lf 32438747488267))) (node (node (lf 113811198828687) (lf 65424767508519) (lf 53332555817045) (lf 133051376877596)) (node (lf 7969822190145161576584) (lf 12684992669) (lf 4501501009324950700074) (lf 119859250413626)) (node (lf 88521357631641) (lf 129206509478091) (lf 8255332459) (lf 16241279072)) (node (lf 15906218155) (lf 1744981) (lf 3162467) (lf 15906218155))) (node (node (lf 7674638256168252833928) (lf 1515577) (lf 6510338079) (lf 10604118046)) (node (lf 12550660251) (lf 614467) (lf 7584211047) (lf 15435874368)) (node (lf 1876149) (lf 15906513101) (lf 134156258083004) (lf 15704457322)) (node (lf 96768768655502) (lf 65426915254295) (lf 102264245534736) (lf 96768768655502)))) (node (node (node (lf 110511187435657) (lf 11289920813158069854242) (lf 66526963769429) (lf 10201096216)) (node (lf 47830836387863) (lf 67624059232299) (lf 133056343867619) (lf 117659421818926)) (node (lf 88521357615255) (lf 127008023060679) (lf 133605898215603) (lf 15369617486)) (node (lf 12416524455) (lf 53331750412361) (lf 3244303) (lf 12416524455))) (node (node (lf 43433863553039) (lf 7852204085) (lf 4501428942933745811482) (lf 102265050841116)) (node (lf 48930482233367) (lf 1548349) (lf 127558852821190) (lf 12214599734)) (node (lf 35736342749201) (lf 15638077641) (lf 7986896951) (lf 14630559834)) (node (lf 129204361732267) (lf 63228026216531) (lf 3293509) (lf 129204361732267))) (node (node (lf 113261375897743) (lf 4353710855362368126998) (lf 53332555702301) (lf 100066161770526)) (node (lf 32437673631771) (lf 4362592287) (lf 130307900137643) (lf 126456320278586)) (node (lf 88521290514576) (lf 128656686547147) (lf 8255266875) (lf 917605)) (node (lf 1433647) (lf 14564368595) (lf 3309941) (lf 1433647))) (node (node (lf 1728661) (lf 35737953558553) (lf 6376054863) (lf 12482723875)) (node (lf 51131384569883) (lf 1679561) (lf 7449960527) (lf 983104)) (node (lf 30239724199943) (lf 1695823) (lf 1007679) (lf 30239724199943)) (node (lf 62125695688749) (lf 4353854988144777674774) (lf 117657408552976) (lf 62125695688749)))) (node (node (node (lf 2885804043) (lf 133602945179827) (lf 119311441666201) (lf 10201333784)) (node (lf 47832447049751) (lf 4501284810151336230938) (lf 860261) (lf 15369355310)) (node (lf 720663361889681550) (lf 126458200129735) (lf 133605831098546) (lf 133054732320846)) (node (lf 11879653513) (lf 62128917192781) (lf 3309861) (lf 11879653513))) (node (node (lf 25840603750407) (lf 16443154611) (lf 121510733373595) (lf 117658213859356)) (node (lf 119307817394325) (lf 35738221977629) (lf 127008761233574) (lf 128655075131446)) (node (lf 53328528777241) (lf 15638012041) (lf 113038991888536552793096246) (lf 14630649946)) (node (lf 128654538801323) (lf 14430150867) (lf 3342663) (lf 128654538801323))) (node (node (lf 97317584773263) (lf 101717107957911) (lf 121510733389981) (lf 113260301500446)) (node (lf 50029859659787) (lf 4228309039) (lf 129758144315562) (lf 12483231802)) (node (lf 417827) (lf 5436448843) (lf 2007261) (lf 983141)) (node (lf 4058562945784431853606) (lf 16443449557) (lf 3187075) (lf 4058562945784431853606))) (node (node (lf 1466523) (lf 66524816023605) (lf 53332555735073) (lf 14362001443)) (node (lf 121506572181645) (lf 1876173) (lf 7449731119) (lf 786499)) (node (lf 88859811120682653817520134) (lf 61028331806735) (lf 909407) (lf 88859811120682653817520134)) (node (lf 62125695688721) (lf 118211661586583) (lf 126453501706256) (lf 62125695688721))))) (node (node (node (node (lf 1543626759) (lf 97318524526737) (lf 118211594469526) (lf 85772107743256)) (node (lf 14295441557) (lf 101717040857256) (lf 1859683) (lf 16241279011)) (node (lf 8117414155484147122316) (lf 56630687948871) (lf 67627817787475) (lf 917571)) (node (lf 100067236446375) (lf 114912858300615) (lf 3187075) (lf 100067236446375))) (node (node (lf 112711552868493) (lf 133603213631667) (lf 67626206978131) (lf 10201464856)) (node (lf 118208171548823) (lf 103916399583387) (lf 2007269) (lf 11677925422)) (node (lf 1318945) (lf 5973352521) (lf 1103514964915290292) (lf 15369683030)) (node (lf 1400875) (lf 101553901283135817486237712) (lf 3162411) (lf 1400875))) (node (node (lf 96217938927759) (lf 16443154581) (lf 120960977551514) (lf 126454307012636)) (node (lf 7969714099905612644488) (lf 12685107373) (lf 128108407095464) (lf 12482797626)) (node (lf 53328528744465) (lf 58829979607051) (lf 545000433883217976) (lf 15435874400)) (node (lf 11879686315) (lf 14698602707) (lf 3293523) (lf 11879686315))) (node (node (lf 7674638247921714299016) (lf 828762948696850582) (lf 6510338139) (lf 15369224222)) (node (lf 12550643867) (lf 292768064666468384) (lf 15906726061) (lf 786496)) (node (lf 1876137) (lf 15906480331) (lf 16443613405) (lf 15436021862)) (node (lf 96218744414351) (lf 65426915254355) (lf 86871082516496) (lf 96218744414351)))) (node (node (node (lf 4764917767) (lf 1466419) (lf 66526963769431) (lf 100065759117336)) (node (lf 954862087519273109) (lf 1531963) (lf 106994141370980030466244642) (lf 11677466670)) (node (lf 3468267126628559306766) (lf 98531217821732469624815622) (lf 134706483716307) (lf 119860592590926)) (node (lf 3825541159) (lf 114363102445710) (lf 3293443) (lf 3825541159))) (node (node (lf 17043571204107) (lf 3825639475) (lf 67626072629275) (lf 10469269532)) (node (lf 14429905047) (lf 103366643826842) (lf 4353927054535982366758) (lf 113261912113206)) (node (lf 18144022437905) (lf 15638012103) (lf 8121147447) (lf 133055269191766)) (node (lf 58827831894059) (lf 114912656949392) (lf 3178821) (lf 58827831894059))) (node (node (lf 95668115996815) (lf 65424767508503) (lf 53332555817037) (lf 10469965852)) (node (lf 7969822190145161560200) (lf 4362592315) (lf 4501501008774590709802) (lf 12483035194)) (node (lf 88521357631633) (lf 129207314784459) (lf 8255332443) (lf 983136)) (node (lf 12685025453) (lf 5973385299) (lf 3228003) (lf 12685025453))) (node (node (lf 1237141) (lf 35737953558581) (lf 6376087639) (lf 133051511095326)) (node (lf 14698143899) (lf 680003) (lf 7584211023) (lf 15704342592)) (node (lf 125356406571176) (lf 14027432077) (lf 1007735) (lf 16241279088)) (node (lf 96218677297294) (lf 47834326425623) (lf 9664200720) (lf 96218677297294)))) (node (node (node (lf 109962438246537) (lf 11289920815357093109794) (lf 66526963769417) (lf 113259898847256)) (node (lf 47832447000599) (lf 67624059232283) (lf 133056612303075) (lf 119858445107246)) (node (lf 88521357615247) (lf 127008023109831) (lf 134156727894226) (lf 126457662455886)) (node (lf 11342766217) (lf 62128917192783) (lf 3178789) (lf 11342766217))) (node (node (lf 25840603750411) (lf 7852236853) (lf 4501428942383386017818) (lf 10469507100)) (node (lf 3246879176145877778452) (lf 35738222026805) (lf 127558852821158) (lf 12214640694)) (node (lf 53328528793617) (lf 14027399305) (lf 7986798679) (lf 15369715802)) (node (lf 129205167038635) (lf 12470512451469814947906) (lf 3342661) (lf 129205167038635))) (node (node (lf 1187857) (lf 4353710855362368028694) (lf 14832853205) (lf 102265185058846)) (node (lf 50029859676187) (lf 4228341815) (lf 129207851638955) (lf 128655343566906)) (node (lf 88521156264080) (lf 128657491853515) (lf 8255135803) (lf 1876080)) (node (lf 26941189316623) (lf 14832804051) (lf 3342709) (lf 26941189316623))) (node (node (lf 1269911) (lf 66524816023607) (lf 6376054815) (lf 524323)) (node (lf 121506840682651) (lf 1745097) (lf 7449960495) (lf 13825065027)) (node (lf 56628540203047) (lf 61028331806795) (lf 974959) (lf 56628540203047)) (node (lf 35737416622121) (lf 4353854987594686316566) (lf 119856431841296) (lf 35737416622121)))) (node (node (node (lf 5033287691) (lf 12550840499) (lf 119311374647496) (lf 10201374744)) (node (lf 10671562903) (lf 4501284810151336165402) (lf 958565) (lf 126455514972206)) (node (lf 87971601793174) (lf 126458200178887) (lf 2007157) (lf 13825409102)) (node (lf 15637815465) (lf 53331750395921) (lf 3326245) (lf 15637815465))) (node (node (lf 43432789794823) (lf 12685090997) (lf 120410684874907) (lf 119857237147676)) (node (lf 119309428007061) (lf 35738221912093) (lf 1908841) (lf 12214730806)) (node (lf 35736342732817) (lf 8560262142083443769480) (lf 66528440164409) (lf 133055537627226)) (node (lf 128655344107691) (lf 133605361361107) (lf 3342667) (lf 128655344107691))) (node (node (lf 114909770817679) (lf 101717107859607) (lf 14832853149) (lf 117658348077086)) (node (lf 50031738740763) (lf 4228309023) (lf 129207784521898) (lf 548928)) (node (lf 811043) (lf 6241755211) (lf 2007229) (lf 1876088)) (node (lf 4058562945784431853582) (lf 14564368533) (lf 3219847) (lf 4058562945784431853582))) (node (node (lf 1728667) (lf 66524816023593) (lf 436900847076180048) (lf 14630469667)) (node (lf 6936696433977169445004) (lf 1876181) (lf 62129856913489) (lf 827459)) (node (lf 100617059377319) (lf 4058707078566841499718) (lf 909375) (lf 100617059377319)) (node (lf 62126769446957) (lf 118761685926086) (lf 128652524994576) (lf 62126769446957))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1a623bac3c507fd 0x1a3a3bbc5f903fa 0x17ba3bcc1fd040a 0x1de63bc85e903f6) (w 0xdfa3bdc4ef06fd 0x1df61cb84ef08d6 0x1dfe27684ef0e2d 0xd343c0c3330601)) (q (w 0xe323c1c391071e 0xcac1c647858726 0xf241ff47878722 0xc043c5c3110f13) (w 0xc0c1ff478d869a 0x1364243850f0956 0x129c37786e30f1a 0x12aa3c7c5230ab6))) (q (q (w 0x13c434f47918a56 0x13ec35147938ec6 0x12aa3c9c79309da 0x1e563b386c30a72) (w 0x17f4168803103bd 0x1e4435d86690d3e 0xba23cbc7790f2a 0xb4409c879983f2)) (q (w 0x19b435186010a82 0x1e6e3b8874b0d7e 0x19a4168813905d1 0x15062a084c10d76) (w 0x14e43cec1770961 0x1e7e3b386c30d4e 0x1e7c26085410e8d 0x100a2a0c79b0ef2)))) (q (q (q (w 0x1364287879b8146 0x148c1888301069a 0x1e86204855b094e 0x72c1b983a90a81) (w 0x2b403b82af0376 0x13043a745418f26 0x106431147a38e8e 0x1e9e06f810c8f4b)) (q (w 0x1b74233813905aa 0x189a3d4c7410ce2 0x1eae3b8874b0832 0x121c26e80af0a81) (w 0x188a2a0c34d09b2 0x1d3a3d6c4190f22 0x1e5a3d7c7470f22 0x1e4c3d581a7015e))) (q (q (w 0x1ec603b82ae8f2f 0xea41b980270376 0x136424385410f2e 0x15061a684dd015a) (w 0x12c3cbc3a90719 0x1ebc3d687948f67 0x1d9c3d287468f2b 0x1e8c26087a88f4b)) (q (w 0x2bc3d284ed0f2a 0x1eac05685410372 0x100c22080910f42 0x1364243850f0a22) (w 0xc44180834d09ba 0x156c2538303062e 0x1024291855f0aba 0x1e5606882ae8a83))))) (q (q (q (q (w 0x15123d0c20505d1 0x1ebe29587ad84ee 0x150620485410f11 0x108a3dac0df0d9d) (w 0x124425a47b78666 0x1d2c25f87a30f73 0x1e2619c87888f77 0x18742a5c2810a95)) (q (w 0x1eec3a785410a3e 0x1ef605184068f77 0x1e343dfc41d0601 0x1ef428784d9069a) (w 0x1e36291855b094e 0x1f06260852b0a85 0x1f0e16982d10d15 0x151a3e2c28105d1))) (q (q (w 0x1afc29587c784ee 0x4e423684848f93 0x1824260854a8f97 0x1e428e454b8cd2) (w 0x1f3e1e484070f9b 0x4423e8c5570b05 0x4e423687d385aa 0x19b42a586708fab)) (q (w 0x14bc2a3454b8faa 0xb4056854a8fab 0xffc20387830122 0x1eec3e784910a1e) (w 0x148c28f84a70f1a 0x9dc3ea454b8a82 0x17f23c1c7670d76 0x1f423ddc763074a)))) (q (q (q (w 0x1b7423382d10a72 0x13b43e087410d86 0x1f3c3e487708f9f 0xc5c28f87830a3e) (w 0xc041a6855d0882 0x1e7a3e7c4a70622 0x1f043e4479f8f26 0x1f3c0dc87830f3e)) (q (w 0x137418b83030a3e 0xc041a684d9090e 0x1e0e2ad84a70622 0x6223cfc19504c9) (w 0x9940ca816f036a 0x1e0c05787c984d6 0xd342ad84dd062e 0x1e0e25383110602))) (q (q (w 0x1d2c3a787c10e8d 0x136428785110f06 0xc5c1888301069a 0x147c25385410a96) (w 0x150629285230ab6 0x1ac436582d10fa1 0x61a2a5c2290456 0x6640b781b50452)) (q (w 0x1e0e18984bd096a 0x1a543e7c4f103c5 0x5bc1c781b5005a 0x12d40b88199066a) (w 0x160a3eac313097a 0x1f6629587d789da 0x155c3ec87d50e51 0x1fc15786cb059e)))))) (q (q (q (q (q (w 0x1cc4292855f0a26 0xc0426d81a70e5a 0x119c2538523069a 0x1c8c26c83510e42) (w 0x94a3eac55b0a82 0x152a3edc2d104ee 0x1e0c394852b09da 0xc0423387d50a3a)) (q (w 0x136c1a8834d0e42 0x149429184a709b2 0x150439687230e62 0x5c4256454b8ab6) (w 0x151413682630fab 0x121c27684c10a56 0x1f7e1a884408fbb 0x13043d787dd0d61))) (q (q (w 0x152c24885110e52 0x147c2a087310e5a 0x152e13682648a83 0x1af23d7c199098d) (w 0x9dc20186250152 0x1f042a284090832 0x11023eec52b0982 0xd8c3c047e1878a)) (q (w 0x101a3f2c38f0fc7 0x1f743b047e780f2 0x147c28e87e7062e 0x1cac3a4876d0ed2) (w 0x150439583c90a82 0x111417a83568fbb 0xffc05180770846 0x1f2c33547e7880e)))) (q (q (q (w 0xe4c1998423014e 0x101c20487e70716 0x124c287831707fe 0x15043a4872b0fba) (w 0x1506291855d094e 0xc023eec14b0909 0x9923f3c3a90756 0x1fae05087e98452)) (q (w 0x9b413b87e90d79 0x1474259826a8fdb 0xe943ee47ef8452 0x189405086bc8fbb) (w 0x151c14082770fda 0x1db4207852d0a3e 0x1afa3f6c5410e92 0x6e40f747c78f8e))) (q (q (w 0x1fce0bb81dc8fe3 0x12123fac22704c9 0x143c26c47f78726 0x15742ad83510882) (w 0x1fee11382ac8ff3 0x192a3fec1fb05d1 0x15123ffc73d08a2 0xb3c3e748018a5a)) (q (w 0x20043b886dd0d4e 0xb40c3826504da 0x5bc1c782af036a 0xcd40b8807b00fe) (w 0x12f428e84bf0332 0xc041898783096a 0x129c24884d9069a 0x1494291855f0a3e))))) (q (q (q (q (w 0x4823c1c1a70ab6 0x8a43e447cf81c2 0x188c35d88018142 0x103c2a3828104ee) (w 0x129c3b387470a5a 0x200e3c185250a3e 0x189a402c51f0f81 0x9dc40286bf1002)) (q (w 0x1494253840f0502 0x1ea2400c8030f06 0x24403b80ab055e 0x1f42403c2290f92) (w 0x1fca404c74108d2 0x1b740dc86a703f6 0x13b429b81a71012 0x201e40386c30ee2))) (q (q (w 0x14942af84a71002 0x200640187830ff2 0x11a409c809d0f4d 0x202e15d864a9013) (w 0x482406c303071d 0x151a407c12300ee 0x20044038811881e 0x14942af851f094e)) (q (w 0x200c29b87830ff2 0x201e07682ae9003 0x14dc3e848138456 0x205e237881589da) (w 0x1dc3e487ad0d69 0x205c367822b055e 0x1d2c3a787a30e66 0x157c28f84a71002)))) (q (q (q (w 0x14dc3c187f90a4a 0x6e432b47ad9006 0x2ac3e448018ca6 0x200440986a90452) (w 0xb4c16a82cf05a2 0x157c25387830f5a 0xeac1c747838a4a 0x1b6420787c08f5b)) (q (w 0x1f2636786d50dba 0x188c35d809f04c9 0x151c136828104ee 0x2006296840f0f82) (w 0x200e3b388150e81 0x11a4167851f1002 0x99413685469003 0x103c3e380ab102b))) (q (q (w 0x147c40087710a5a 0x13b423787d08f8f 0x1d3c3a387330a5a 0xb3c3e388018e96) (w 0x157c156851f0f92 0x205e05082648f8f 0xa0413b86230d76 0x103c3e0854704da)) (q (w 0x5c413548198a5a 0x2064401481b8962 0x2052401c469059e 0x202408686bf0122) (w 0x103c2968469059e 0x1cf433680df0272 0xb3c40088030ee2 0x144415687c70f92))))))) (q (q (q (q (q (q (w 0x147c3c184db0922 0x1fe42ad85410abe 0x1f0437645118fda 0x1bd420786f10a3e) (w 0x150a2a0c5110dce 0x150418984b5097e 0x1b9c28f852d081e 0x13641a683010dea)) (q (w 0x148c28886ef0ab6 0x51c2424541894e 0x10643e04783874a 0x1e3425a86130dda) (w 0x150437183110f12 0x129c26c834d0602 0x1bc4291855b0a3e 0x144437386ef0dea))) (q (q (w 0x1e2616c868e8a83 0x2014204840f0f1d 0x1bb427684c10a56 0x1bc437a85410922) (w 0x144628886e70dde 0x150635582df0cb1 0x1e362a985550d99 0x1e3e16782d10d51)) (q (w 0x1f1e295852d0e51 0x1f2627584f30ec5 0x1fb623384690e41 0x1f1c3b385370e61) (w 0x200607784448ff3 0x1fb4391846f0e65 0x201606f810e9007 0x13432b48098272)))) (q (q (q (w 0xb4c16a82cf0d1a 0x1a9c2968694902b 0x14b429d86c29033 0x1cc429786b0903b) (w 0x1f941c8481f903a 0x14ac29786ba8fcb 0x1b0c29c87669043 0x68c13148219042)) (q (w 0x1982411c1830976 0x198a412c46708da 0x209e412873308e6 0x17e2414c1af03bd) (w 0x1a32415c139026a 0x1212416c2d3059e 0x1b3c36e882f881e 0x53431e48318d96))) (q (q (w 0x1064390861908a2 0x49c2428483081e 0x1c8418b87389067 0x20de0588124906b) (w 0x101241cc1fb03b9 0x152241dc32b0666 0x20fe295883d8982 0xb7c09980930221)) (q (w 0x210e0c284b69083 0x1b12422c2d505cd 0xb2415748478592 0x212e05381229093) (w 0x194c34a80a7023d 0x213e0268120909b 0x2146345804d0d5d 0x195a429c2cf05cd))))) (q (q (q (q (w 0x3a4366485585ae 0xc5c1c5485781ce 0x116c1a5844690b3 0x1efe20d87be90b7) (w 0x217634b804d0e1d 0x217e23584750e45 0x2186388804d0d31 0x218e37384690dc5)) (q (w 0x11a4386804d0d29 0x11a434c486190c2 0x14bc35748658d2a 0xb6c32c48678e3e) (w 0x14ec3554869859e 0x9dc398486b8dc6 0x9aa436c6e30d62 0x116c180486f830a))) (q (q (w 0x1ac420786c290e3 0x13c40f048738d6a 0x1b9c13b874e90eb 0x1d3a43cc6b510ef) (w 0x16a243dc7230a5a 0x16362cd82170b1a 0xbca2cdc72702dd 0x14b436e45a98b5e)) (q (w 0x14b4338487d8d96 0x14bc338487f8cbe 0x13bc32e48818caa 0x164c2cf48838cda) (w 0x1f4156459382c2 0x22160d9859f8562 0x47a443c2d10ca9 0x222e0768889813e)))) (q (q (q (w 0x11a4331488d8d8a 0x129c28c488f88ee 0x492449c4a11123 0x11a4365489581e2) (w 0xf1c20148978d9e 0x226e1e386e49133 0x1a3a44ec1b903d1 0x1aac026889f85ba)) (q (w 0xb4442848a18dc2 0x1372450c8a105a6 0xb4435a48a38372 0x13409248a58dce) (w 0x1bd429486f2914f 0x1aac29786f49153 0x1ad4297874e9157 0x1b8c29986f2915b))) (q (q (w 0x22c624884da915f 0x1472459c0ef023d 0xc5c1c748b58922 0x22e6188838e916f) (w 0x1e3436b85570e75 0x19b4275866a9177 0x22fe0c284ba917b 0x1ce2460c18503dd)) (q (w 0x191a461c765076a 0x1b6a462c6d50576 0x1b82463c64d0576 0x194a464c68f09fa) (w 0x1a3a465c65905a6 0x232e46582d505c2 0x223c391846d0cbd 0x1d1c2368668911f)))))) (q (q (q (q (q (w 0x19bc244866a919b 0x1d342448748919f 0x1d12468c8cf08da 0x145a469c66708da) (w 0x78246ac4a1094e 0xef420148d785c2 0x1da246dc41b11b3 0x1cba46ec4f309da)) (q (w 0x191a46fc5370a62 0x238636a866901aa 0x284471c22504c9 0xccc1b183ae91cb) (w 0x1a8a473c38f0722 0x1a82474c76909ee 0x23a647484f109d6 0x23ae34a840f0d4d))) (q (q (w 0x1372476c4f70e91 0xa22477c1c903a6 0x1e62144c28b02ca 0x104c2a3428b8b02) (w 0x23ce109829c91e3 0x29c47ac14d023d 0x58c0b4828691ef 0x12414585f691f3)) (q (w 0x119c38786e510ba 0x5dc39c48fb88d6 0x10642a348fd8d66 0x240610782ac91ff) (w 0xe3a481c0e1023d 0x8fc15749058726 0x84c12c49078472 0x242e0d781e29213)))) (q (q (q (w 0x243638884710e65 0x165c487c5dd0b09 0x5a488c1610006 0x1614001433b8676) (w 0xcac18e45858b0e 0x23fe13d88fe8b0f 0xe32489c27b04ad 0x6fa2c3c3910b0e)) (q (w 0x7c41734915838e 0x24661078254922f 0x95a48dc2b505c9 0x9dc315491d82e2) (w 0x6bc353491f84ea 0x11ac35749218dba 0x3c422249238d6a 0x119c235870e924b))) (q (q (w 0x9ec2a3490d921a 0x15cc10982a0924f 0x5dc0f149298b02 0x218c13a86189257) (w 0x12562508494925b 0x1c32497c3510721 0xd44498c71108d2 0xba2499c85f1006)) (q (w 0x11b432e493584ee 0x11e4331493788d6 0xd4449bc9370e22 0x69c0f74939904e) (w 0xaec172493b82e2 0x7aa49fc581127b 0x84c12949418372 0x1824236861c9287))))) (q (q (q (q (w 0x251e13b8658928b 0x252635a846d0ca9 0x14324a5c56b09b1 0x253e397894d8426) (w 0x1104438c45710e1 0x254e077844892a3 0x1122498c85f1261 0x24aa4aac0f3078e)) (q (w 0x47a4abc5810afa 0x24c12a495980f6 0x28c200495b84f6 0x11b432944018f7e) (w 0x3cc222495d8d32 0x2586188887092bf 0x258e3a4846d0cd5 0x1d3436781af1251))) (q (q (w 0x7240e781ea92cb 0x25a60c981ea92cf 0x14324b5c57d0961 0x83c129496d8762) (w 0x25c615a82e692df 0x1b3a4b9c04902ad 0x3bc07686cd08ce 0x1d1c233873892eb)) (q (w 0x16bc2ee85c492ef 0x25e607787408b8b 0x15224bdc3510891 0x246c157497d897e) (w 0x1e862c087a092ff 0x260635181f90c01 0x26024c1c1d503f6 0x147c2a249818ef2)))) (q (q (q (w 0x261e13d86f4930b 0x20c12083df011d 0x262e18884049313 0x11224c6c2430519) (w 0x1e7c0c4498f878a 0x264618b83908f3f 0x100c4c9c3db0601 0xe2a4cac36b1076)) (q (w 0x119c44d49978622 0x266619684029137 0x4924cdc3651001 0x119c373499d81de) (w 0x11b4373499f8dca 0x267e4cf80ef0cb2 0x2686370846b0dcd 0x1b9c23681250cb1))) (q (q (w 0x226c203499f933e 0x267c1c488630dce 0x268e0b1828c933f 0x26824d2c3650889) (w 0xabc362499f933e 0x3bc44d84489343 0x1b944cf846d0cb2 0x226e43186e708ce)) (q (w 0x1b9c23680ad0cb1 0x5dc256489b9136 0x269e1368254933f 0x26a62be8579095d) (w 0x12da431c89b10c5 0x1341c8489b830e 0x26b60ca81889357 0x1f44d7c79f04d5)))))))) (q (q (q (q (q (q (q (w 0x26ce05589b1823e 0x146c4dac51f0a8d 0xc48785ae936f 0x13044cf490f85e6) (w 0x26e6113826a933f 0x1a5a4ddc2270565 0x124a4dec69508de 0x11ac34c44938942)) (q (w 0xe9424249bf8d26 0x270e1e284029383 0x271622d834f088d 0xefc22283e10a2d) (w 0x272615d8852938f 0xe2a4e5c57505c9 0x104424049cd86a2 0x266420349cf8ae6))) (q (q (w 0x274601885ea9333 0x16340b049d38d16 0x8c611885090b1b 0x155c3b783c50e79) (w 0x269422445098aa2 0x23fe29788fe934b 0x275623b80950219 0x12524ebc2270a39)) (q (w 0x86c13249d98966 0x2776294858293b7 0x149a4efc3550881 0xaba289c23d0a26) (w 0x147c2a149e181e2 0x13bc1cb838093c7 0x684198801893cb 0x68616d810c8033)))) (q (q (q (w 0x37c21a49e781be 0xece1d9890e93d3 0x154c1a280d70869 0x27b61a284ce93d7) (w 0x4324f7c033021d 0x15224f8c2db01aa 0x203a4f9c4c10832 0xee41a949f5829e)) (q (w 0xc5c20349f78602 0x27ee288851a93f3 0x15224b4c96903dd 0x27fe30689fd8502) (w 0x1362500c52b0b05 0x28161a68a0389ca 0x130429589fd0d1d 0x281e0a8812293fb))) (q (q (w 0x1f742f44a098092 0x27c50447dd8d1e 0x283611385189417 0x194c02480e30241) (w 0x146a507c1270272 0x25c1fa4a11841e 0x246648c851a9427 0x1a32508c51f1421)) (q (w 0xcc3e94a15855e 0x285e04e83f48067 0x43250cc4510901 0x121250dc2df013a) (w 0xe642424395872a 0x287e2258480943b 0x18c2510c1930311 0x4cc3064a23825a))))) (q (q (q (q (w 0x289e18383f4944b 0x28a632989e70d19 0x1144515c2c90c61 0x28be06889d4945b) (w 0x12022dbc5b705e5 0x4cc5144a239446 0x1e42514c65308e6 0x1a8c3c98a318982)) (q (w 0x28d61818a338d3e 0x121c28d8079080e 0x28de35385230a2e 0x31404e82df134d) (w 0x12402f805b0ca6 0x83c34f8537075e 0x8ac0398a290c1a 0xeba02dc653013a))) (q (q (w 0x1a2c03c805b0092 0xbec28d82290d2a 0xc741c583910a46 0x17e13d854880b7) (w 0x1a5c51b805b0d31 0x9ec41f86a280b7 0x28a24d3c60d0d16 0x1a9c4d382270162)) (q (w 0x106c34c851b0c1a 0xffc048840907ba 0x47a4d3c69f080e 0x1f443464a29824e) (w 0x12ae26084aa946f 0x121c3518a3989f2 0x14dc18385230a2e 0xc6c4d386a70d2a)))) (q (q (q (w 0x1a7c34b805b0d26 0xf8403e851a80b7 0x16e02d84490882 0x13444d3c5230a2d) (w 0x28f603e84449477 0x120202dca3b00b5 0xe4c23f4a3b8292 0x29060a18480947f)) (q (w 0x249a521c13905c9 0x12444d34a458826 0xc6c1ff405b80b6 0x17a40248652948f) (w 0x292e18e838a9493 0x16c526c4e50601 0xe5c23f405b8d3a 0x294606f8432949f))) (q (q (w 0x16ba529c1390ca5 0x16be17985cd0bba 0x12da52ac07b04c9 0x16cc1794a578306) (w 0x296618c84b48b67 0x12f252dc1270909 0x29323d7c4b50f5e 0x16e02d83c30d3a)) (q (w 0x194a52ec10d0ca5 0x289605680a3144a 0x160a52fc0df0541 0x2a42114a618f26) (w 0xbca531c3ff080e 0x29c02745b58b6a 0xe2c1c884230752 0x1e4418183ff080e)))))) (q (q (q (q (q (w 0x16c1a684d9090e 0x2996353869d0602 0x14ac24389e30a2d 0x278e351869f0982) (w 0x278c51983030f79 0x299452384090846 0x1a8c35384c10f26 0x4ec17247bd8d3e)) (q (w 0x299e1a7895094cb 0xd3452583a90fb9 0x278e4f18a329497 0x23ac5258693060e) (w 0x1a5435386a30d3e 0x1a6434e8a67137a 0x1ef634e83010f7a 0x26f609c814b1491))) (q (q (w 0x100c524c0a30c19 0x18c2525c4090832 0x50c426865301c2 0x29a61f281270272) (w 0x37c06b8a2b0d19 0x17162e282f29457 0x27a2507ca0f0c61 0x36421a49e98aae)) (q (w 0xc1c5194a6b8aae 0x28e62958a389467 0xa72536c08d07c5 0x89c3e14a6f8aae) (w 0x4e42404a71905a 0x29d6519869e94e7 0x29ce3478a730d31 0x282c306828113e5)))) (q (q (q (w 0x1a3c2958a730ca6 0x1a7c35186990fba 0x2344fe860c94e7 0x112c22883e30c62) (w 0x23ac53a869314e6 0x145c24386a30d32 0x1a5435387bd0d3e 0x29de1a984d893fb)) (q (w 0x27f63de852313f9 0x194c3468a2b14dd 0x1a4c5398a0b145a 0xad43ee8a7514e2) (w 0x1a8c34c84210d1e 0x146c243820f0ada 0x10241ee83db0a2e 0x1ef402d869513fa))) (q (q (w 0x28d41ff44218d4e 0x145c24386a70842 0x27fa3eec7bd0a46 0x13043ee84090f7e) (w 0x1a7421086a30d1e 0x1a9c29587bd05f6 0x50c24244218d3e 0x1a4c07c83970c62)) (q (w 0x11143ef856d0d1e 0x16c351845707c6 0x108434b869911d6 0x3e63de85230f7a) (w 0x1f7c2438a330d25 0x3e41ee83db0a2e 0x1a9c3de869f0d2a 0x291a07cc4210d2e))))) (q (q (q (q (w 0xf6c51e43e38fbe 0x108434b80f9148e 0x1f7a3eec51b0f7a 0x1a5c3de87dd08ae) (w 0xf841f147dd8842 0x1a5c07c87dd07ba 0x254a07cc7bd0842 0x119c34b83e386a2)) (q (w 0x3e44df869912ba 0x1086096810c81f3 0x47a3dec4d70721 0x131c44d47dd80f2) (w 0x8ac0dd822902c6 0xc5c1ff49bf8d3a 0x14744df88b093fb 0x3e607c805b0922))) (q (q (w 0xb924dfc3030ef9 0xc0c1c149ff8502 0x28b613a82e89417 0x13a2293c4a70a4d) (w 0x128c26344e9894a 0x144e2538512898f 0xc3a290c49f0a41 0xbb41a4430f85d6)) (q (w 0x6c60ad81b08693 0x85210bc15d042d 0x5640bc421582ba 0xede17783b682f3) (w 0x5ea0bec15902f9 0xbac186417b82b2 0xc2e175830a861b 0x122a246c15f0919)))) (q (q (q (w 0x57c247448b82be 0x21062368840891f 0x236a430c861111d 0x11cc4f348db8146) (w 0x2026236880893cf 0x8c24b5c53912d5 0x1fb44194231893e 0x20ce44685408fdb)) (q (w 0x256a412c8fb1049 0xb7c12a488d85be 0x256e23483f491f7 0x27ba519c46b0909) (w 0xbbc1d949ef88f2 0x28d6236810c8767 0x285a537c4670865 0x10445094a178a76))) (q (q (w 0x29c629d85829427 0xa2c7c58f0005 0x162400145918b22 0xe2c580028b13) (w 0x5822c5c59702c1 0x16740b045978b32 0xbce2d882f282c3 0x156229ec5db0a79)) (q (w 0x17742e645598bc2 0x16762ee85b88b33 0x169a2d0c5dd0b41 0x177c2c445a78bba) (w 0x165e2ef85968b13 0x173a179c5df05e5 0x176400145b18bb2 0x16ce2ec85b28007))))))) (q (q (q (q (q (q (w 0x163a2dcc5cb0b8d 0x172c2da458f8b96 0x16962d685a48b6b 0x12322c8c5ad0b21) (w 0xbc4245448d85e2 0x123e178848e8917 0x122a246c49b0919 0x126c247448b8936)) (q (w 0x125e2508496891f 0x2182289c3d90a25 0x14bc3ed45ad90be 0x172e23b8a1a8b8f) (w 0x27922e6c2db1011 0x57411845cf88d6 0x176623989e88463 0x285a2edc13713dd))) (q (q (w 0x14ac4f945dd88ee 0x178629d8a128bbf 0xe2a3edc8971061 0x13cc2c148098606) (w 0x217e2a985829063 0x26ba430c3450861 0x7240de49e580f6 0x1fc4f4c2b3055e)) (q (w 0x27ce2c785aa93df 0x172a509c09707e5 0xf6428e4a1781ae 0x27447d4a1b8a32) (w 0x29d627a885e94e7 0x1a8253cc8e90b05 0xaba53dc8e910be 0x26c2c84a7d81c6)))) (q (q (q (w 0x16442e94a7f8222 0x2a0e14085469503 0xe02542c52f0b05 0x4c44ea4a878736) (w 0x2a26055826493ab 0x2740884a8b8452 0x2a3e2aa8582951b 0x10ca548c0a90805)) (q (w 0x153c2c14a9381b2 0x2a5e2778582952b 0x101254cc7af0d3d 0x5141744a9b8122) (w 0x2a7e140883c953b 0x100a550c3b107e1 0x15342c14aa380ee 0xc0c1838a98954b))) (q (q (w 0x9b41744a998d3a 0x2aa62758582954f 0x100c555c0770889 0x1a9c2948a96955b) (w 0x2ac62a88582955f 0x2ace27a834506fd 0x142a55aca970d45 0x254088450b876a)) (q (w 0x16442de830c956f 0x2aee06884449573 0x100a55ec0d10b95 0xaec1734abf8762) (w 0x279604089e49583 0xeda561c69d02dd 0x293c35145c58b8a 0xc3e005830e958b))))) (q (q (q (q (w 0xe5c27783810efa 0x2b260538402958f 0x2b2e23084630601 0x2b1a566c4870a19) (w 0x154c1a285830a56 0x103c20b805b0d42 0x148c1dd8a6c80b7 0xdfc2dd830e94db)) (q (w 0x105c23d82f30702 0x2b1e534860c861f 0x1014567c07b07fd 0x2b1e0a48ac695a3) (w 0x1a3a557caaf0d45 0x1a8c1cb848314d2 0x1a9c20c860d11d6 0x2b4e053840494d3))) (q (q (w 0x12341db85b90ba1 0x174614182648b73 0x1a3a534ca69149d 0x29a43514ac7958e) (w 0x2b5624884d894d3 0xc3c1a083450d42 0x113c348869b0d3e 0x1012187c40f089a)) (q (w 0x102402d8ad7862a 0x1a6c20b82f30b76 0x1a7c226844f0d22 0x2a435286a3061e) (w 0x15dc295852f0d16 0x23ac20c860d156a 0x16e5348aaf0d4e 0x8d62a482350a41)))) (q (q (q (w 0xc3e29183bb0a2d 0x101211ac2350a85 0xc5425d45bb8152 0x2abe292851894d3) (w 0x2b1c2424ad9843a 0xe5c55a881900b6 0x143c531405b8d46 0x7c003859095b7)) (q (w 0xd5256ec38306fe 0x25642224adf86ce 0x2b8e0a1868e95c3 0x192572c8191569) (w 0x99c1b480c10186 0x17a43f189df0846 0xf74248832d0966 0x146c28e84070bb6))) (q (q (w 0x1f4057865300aa 0x11140688aa301de 0x1a2c35283c50882 0x14ac29785290d3e) (w 0x1a9c1ba869d156a 0x16c34b8ae50896 0x2b961818404956b 0xffa556c3c51559)) (q (w 0x2ad45624ae7862a 0x1ee419c83fe956b 0x292a574c0f9062a 0x16c4758697078e) (w 0x121202dc6a7156a 0x3c43188653025a 0x11fc225844501d6 0x1a8c1cb85510d1a)))))) (q (q (q (q (q (w 0x194c078811e9497 0x12143e58091024e 0x15bc52583b107e6 0x1a5447586a3072e) (w 0x1a942a8868d0d1e 0x8f42934a4b80b6 0x2bae115851c956b 0x1244576ca3d0a39)) (q (w 0x12da577ca4b0796 0x2b12578c4bd065e 0x23ac5778af38896 0x2bd61cb848495df) (w 0x18c4329812d0d46 0x1a3422280eb01e2 0x6f257bc6a10aaa 0x2bda57cc2b3058e))) (q (q (w 0xf2c02d8aef11d6 0x15a41574a4b9496 0x2bcc5254aef8a36 0x1df43514a4b91d6) (w 0x1a7c18384410682 0xaba57bc6951496 0x2bcc57b4afb81d6 0x1a7c1838aa111d6)) (q (w 0x1a5402d856f1496 0x156c53b4a4b91d6 0x3e417a84910a2e 0xfc4213847e95ef) (w 0xe5c57b869f060e 0x1a942b783750d46 0x1a5c2a986a10a9e 0x2bf62b783f095ef)))) (q (q (q (w 0x156c57fc0810a31 0x124454c82f514ee 0x1a842a786a506ea 0x2bdc1d88afd0aa6) (w 0x1a544758a4b0d2e 0xc1c34f4a9980b6 0x2bdc1d88afd1532 0x292c475869500b6)) (q (w 0x2b541b28a769497 0xf1c4af4a998922 0x1a942a8868d15ef 0x101a57eca4b00b6) (w 0x1a8407c832d00ee 0xe5c3514b018aaa 0x18c4329812d1466 0x2c0434680eb01e2))) (q (q (w 0xf1455684450812 0x2bf6525805b15fa 0x29c32980d50841 0x1064201860d0122) (w 0x1a8c1cb847f0812 0x1a941e2845f0c62 0x1002210c44b0aa2 0xd043be4b018d3a)) (q (w 0x2c0418180f30892 0x1a8c56284190c1a 0x49c096884c958b 0x2bcc20c860d0906) (w 0x1a8c1cb8ac50876 0xf9422d845f0c62 0x2bf4210868d0896 0x1086353805b1496))))) (q (q (q (q (w 0x8d2426c27b0bbd 0x113411ac5b50baa 0x16d6260847f089e 0x1dec24783430b5d) (w 0xffc18183971472 0xe5c2da8409082a 0x2ba4190869f0d46 0x1a5c348869b01f2)) (q (w 0x292c1e486a50d42 0x1a942a986a70ade 0x16c21086970a9e 0x1494110851880b7) (w 0xc8604280828443 0x9921a1c07f088d 0x2044f7442180fa 0x16d618a8ad08b5f))) (q (q (w 0x277202dc05b0d31 0x175635088e90a9a 0x277c03f8355088d 0x277611382628ef7) (w 0xe024efc26d0a91 0x116418049ef868a 0xe5c241445988ba 0x3940a78ae088bb)) (q (w 0x2b1620484849497 0x494202802d1415 0x1f8e1ea87e295c3 0x2aee1d88abb0b95) (w 0x1e061ed836b0f01 0x1112579c3430881 0xd3c5014afd81d2 0x19e01580669407)))) (q (q (q (w 0x332580c22504d5 0xb345614b038026 0x2c452e4b058596 0xf2c28e4a5d8122) (w 0x2c260488a34960f 0xaba585c36b0601 0x50c2414b0d844e 0x2bfe57f8516961f)) (q (w 0x2c4624785990b15 0x482404c3411011 0x10c2589c049029e 0x12d2218c3f11012) (w 0x28940914809862e 0x51c32985e90092 0xfc2512c1270266 0xf543ef4b15876a))) (q (q (w 0x18345128480962f 0x2c661a58af2944b 0x6ea58dc34d0601 0xf643ef4b1d839a) (w 0x104450943e187c2 0x20c62a688309427 0x34c53f4b1f8d42 0x1e4c54a4a7f821e)) (q (w 0x2c8622c8446952b 0x21641a687bf1449 0x102402d86930d3a 0xfc4007830c944b) (w 0xed4218400f87e6 0xc5c03d8404861b 0xc44568443193fa 0x2c5e1ed8b169647))))))))) (q (q (q (q (q (q (q (q (w 0x16c3498a250861 0x2c96289856c944b 0x102420c8a490809 0x28941c9847f1493) (w 0x1a6402d8693062e 0x14a45308a258d4e 0x1a9434b854f0d4e 0x2ca61e387de964f)) (q (w 0x137c0e689550375 0x289424a835109b2 0x289602d8693164e 0x1a4c294854f0619) (w 0x288c329430d80b6 0x17a4579804908b2 0xe3434e847f074a 0x1f7a511c05b0d26))) (q (q (w 0x1a8a1a1c3510686 0xd441c583131446 0x1a4c352830d0d2e 0xc3651f869500b6) (w 0x1122511c5291529 0x6ec18180f31542 0x1a5435285290716 0xd4426c84df039a)) (q (w 0x12545118697147e 0x1a4c51288eb061a 0x1a9c352869900b6 0x21e0438082861b) (w 0x1a9a511c3870881 0xc36352830d0baa 0x164a2eac2f708c9 0xe32512c1ff0406)))) (q (q (q (w 0xc4407c4a3f8682 0x294e529868e81f3 0x1a2a593c3651325 0xf245744a85950a) (w 0x2b1e563848095d3 0x144457f4b2b8d32 0x1a4c596c4c90922 0x2cbe40c8a7b00b6)) (q (w 0x4b4318845f15f9 0x2cc602483cb0ca6 0x2cce1df8a3d0a35 0xd2c43883010a46) (w 0x2cc41c7838d0626 0x11fc1c983a50bd2 0x2cac59786970902 0x1a6402d86930d3a))) (q (q (w 0x283a595c30d0d46 0x17a451b868f0286 0x1a4c240847f074a 0x1a7c295879300b6) (w 0x2a844f14a0f8d46 0x17a4598838f0606 0x120423f8393074a 0x14ac351805b0d26)) (q (w 0x1a5c56386950d3e 0x1a643538b2b141e 0x2afc21949e3861a 0xf240578402941f) (w 0x3e607c83fe946f 0x2a861e580f30891 0x1a7c34583170b75 0x29ea563c52b0a5e))))) (q (q (q (q (w 0xc5c3ba869715d2 0x23ac20c860d158e 0x2cae02d86930812 0x3e23cbc34d0f2d) (w 0x3e602d86930792 0x2cbe25680110615 0x1a4c563cac70b05 0x1064306879300b6)) (q (w 0x2cae595840911d6 0x1a743ba89611559 0x1a5c2a98b2a92c3 0x23ac07c86a112c2) (w 0x1a4c4f184090d4e 0x3e6186869900b6 0x2022186c34d0715 0x100a287c9fd0a1e))) (q (q (w 0xd5c42c49618792 0xbd417d841e93c7 0x2cc604e89e69657 0xaca59ac51f0a35) (w 0x83c2864b378456 0x28ac06f8a149673 0xe242214a1581a2 0x112c1a14a2b880e)) (q (w 0x2cee02d869301f2 0x1a9a59ec3cb15f9 0x285259fc6a50a52 0x2104346868b044a) (w 0x27f250ac10f100a 0x28543064b4180f6 0xd3401686530f7e 0x2164218838f0092)))) (q (q (q (w 0x12144e083930bd2 0x1a5418b86a30d3a 0x1a6434b805b0d26 0x2cfc352854f14f2) (w 0x1dc4fc4a158d2e 0x285454a4b4380fe 0x285634b8b3f0d4a 0x1a6418b8a490d4d)) (q (w 0x2cfc352854f14c2 0x285402d86930d2e 0xce43d74a158d2a 0x16740074a49896a) (w 0x16c348869b0b52 0x121254ac3b50a66 0x11342278a950742 0x1a5c50a86a30952))) (q (q (w 0x298434c80f90d4a 0x1a9450a85330a9e 0x28541f288eb0d2e 0x112c5944a158d32) (w 0x298602d869301f2 0x27e40688a5d030d 0x12f40cc83c7088a 0xc5c53084971012)) (q (w 0x1a4c50a80f90896 0x2cec50a4a5d80b6 0x43c0778652942b 0x29e2530c02d01a2) (w 0x153452e86950a66 0x29763528a150d42 0x1a7c2988a15163d 0xc0250ac6a514ba)))))) (q (q (q (q (q (w 0x1fdc4f14a5d86da 0x123c597879094f3 0x217c2608417081e 0xdb41b388588f23) (w 0x14544118b050ada 0xbd417d87af14c6 0x112c53c83170d3a 0x3e434b84510c62)) (q (w 0x1a4c50a8ae90d32 0x2b6c3d7482380b6 0xccc19a850e90bf 0x148c42f82f513c6) (w 0x2ba418b869d1046 0x2a1402d8693142a 0x1a842a988e90d4e 0x143e34b8a1515d2))) (q (q (w 0x102420c8ac70c19 0x1a8447485530a1e 0x1a6402d869315d2 0x143e3538697142a) (w 0x143c40c8b2d14f5 0x1a5c50a805b0d26 0x12141d082348a1f 0x16642ce87908d43)) (q (w 0x113422784170b52 0x14ac26086a10a56 0x1a8c287869f0f26 0x1a5c227844d0d4e) (w 0x1a6402d86910d36 0x143e50a850301f2 0x2d0c249807d0a39 0x112c1e284450fbe)))) (q (q (q (w 0x1a4c2878a1501f2 0x2984222459980b6 0xc04189838f0796 0x3e4225869d1632) (w 0x16c349850f142a 0x1a7e29187f70d37 0x3e42258b330d35 0x1a643fb850f142a)) (q (w 0x23ac50a86990d3e 0x2bb22ccc5990d32 0x112c59d84930796 0x16642878a1501f2) (w 0x16661da83f28a1f 0x47234dc7bf15a5 0x52c347469f81c2 0x27d432945e98bd2))) (q (q (w 0x18c434789bd0272 0x1a6428780f908a2 0x143c2f4805b0d26 0x294a02dc6990d2e) (w 0x16c57186311496 0x1a6407c844b0a1e 0x16e28786990bd2 0xaba07cc7f90b05)) (q (w 0x2ac08f450f8456 0x194e18887748bd3 0x48a350c4510869 0xe9423f4791814a) (w 0x206624384ac8fef 0x1eba411c0490245 0x11a4240485f8922 0x195404f860e91d7))))) (q (q (q (q (w 0x11124dec1390292 0xe5c35f49e3943e 0x183c20889f5890a 0x248c056809f0d62) (w 0x28564de80490d5e 0x17aa525c5530d79 0x287c2234a539382 0x207c18b882094c3)) (q (w 0xec4564887294f3 0x29ee06c84090866 0x18cc32a89bd1205 0x26f609381430272) (w 0x534542c0e11111 0x2b1e0d381de952b 0x2b4e1a883cb0891 0xf9443989c10d7d))) (q (q (w 0x2b6e35a89bd08d2 0x11d4169881d0b05 0x3b435986a90aae 0x10442424ae381de) (w 0xe5c08f81510c1e 0x1afc23a89bd142a 0x17ac02486af15c6 0x1afa50ac6b515b6)) (q (w 0x285650a8adb89e2 0x1afa571c9bd0909 0xe945714ae989de 0x21cc23a86bf0d6a) (w 0x11c2f5885107ca 0x1ad250aca150d16 0x13c44284ae39382 0x28543554aed89de)))) (q (q (q (w 0x2bb657686be942b 0x50408f80e10c65 0xe242244b05824e 0x1b0a58fc3c7080e) (w 0x248c57a4b298502 0xcb443849238d5e 0xf1c5158403080e 0x270423386b301de)) (q (w 0x26f449180490bd6 0x2b435c86bf0d56 0x160a491ca150d62 0x10c435d85311142) (w 0x754576805306ea 0xf1c359854f08ce 0x102420183c90d82 0x248c50a86b1015a))) (q (q (w 0x2bb620c86c29457 0x47c51581510c1e 0x248c204840300fe 0x1ad450a86b1015a) (w 0x28ae22884829247 0x2b162358ac50805 0x28aa596c1b90565 0x2bb42424b2f88d6)) (q (w 0x2cbc3198a950c1e 0x2c1456283c70d66 0x17ac428846b0732 0x248c34580ad008e) (w 0x248e35a8a150d62 0x1ad250ac49109bd 0x100c3584aed88a2 0x2bb452084090822))))))) (q (q (q (q (q (q (w 0x3bc03f86b308ce 0x54430786ab0d6a 0x1dc091814f0c66 0x1aca582c5eb1246) (w 0x1202597c46701de 0x1aa4576855714f6 0x3b431981570d66 0x2c1402b80e101de)) (q (w 0x10444754a7b965e 0x248c53d880e91d7 0x4fc3554a7b8d6a 0x2c1453d80e10c66) (w 0x11a405686b094f7 0x1044234848495db 0x104453c895a960b 0x27c056860f0d62))) (q (q (w 0x1ad453d81250122 0x2cbe491838f0606 0x248c53d8a5b0241 0x296e59783930d6a) (w 0x2b430784110d61 0x49452d8b2f813e 0x296e35a892314f6 0x248c53d8aed0249)) (q (w 0x296e52d8aed8d6a 0x2bb4090812713e9 0x1ad45978a5b0d5e 0x27d64918a7b024a) (w 0xb9a52dc91703d5 0x7dc2c54aed83f6 0x11445204b2f83e6 0x2cee2988ab09667)))) (q (q (q (w 0xaca3d9c34d0f65 0x5ba59fc2b10476 0xe642f54b458d72 0x2d2613f8592968f) (w 0x27025a5c0eb0561 0x26f45294b4d826e 0x1a2c3f286ab0096 0x102435c86bf09e2)) (q (w 0x1abc19682f70afa 0x27e24dec6b515d2 0x13ac35f4a538792 0xf5428b4b4f8d7a) (w 0x10245714b5187ba 0x1ad2571c6bf0afa 0x27d432a8ae3026e 0x12c56d868a95c7))) (q (q (w 0x2b6e1c78ae30bd6 0x2b6c571cae90d5d 0x1f2e3e586aa95b7 0x2d42574c1b90561) (w 0x1f2c35a4b538922 0x195456d83930812 0x27c09247cb93ea 0x2c543604adb81de)) (q (w 0x25a40c581ee96ab 0x2d6628189d896af 0x26f45aa8b53083d 0x1aec18b86b10812) (w 0x1f2c18186bf09da 0x107a5aac57d0aee 0x26f45aa86b3162e 0x107c1fc8a66883f))))) (q (q (q (q (w 0x1acc58b83010f96 0x107e35c89bd16aa 0x1f2e0f6891503dd 0x12da20fc41f169d) (w 0x27d432a49158302 0x107e20f8ae2937b 0xd5a533c04d071d 0xd9c1a94b5586c6)) (q (w 0x2d7626f8b5b89b6 0x2d7e16480e70205 0x1c608280710211 0x151a5b0c22b160d) (w 0x6040f44b638af6 0x2d9e56382b296cb 0x1a2c4288047168d 0x1666299859890a3))) (q (q (w 0x43a5a3c3450869 0x11225b4c0d708e6 0x21c45794b6b80ee 0x101c18888d30696) (w 0x223c49b83c700ee 0x5c40f74b6d904e 0x25944b581a712ba 0xe243a688d11252)) (q (w 0xf7457989630a36 0x2db418083db162e 0x3cc06888d30d9e 0x2d0c466840300fa) (w 0x1dc20383110606 0x223c49b8827078e 0x1f2c4ae49659292 0xe244b5817102ee)))) (q (q (q (w 0x223c03b84070606 0x1224413843f126e 0x258e147893912c6 0x10f44b1895f0cad) (w 0x10f62368827087e 0x19bc28b851f11fd 0x24e42548493087a 0x1efc4a28671087e)) (q (w 0x223c41389370696 0x19a221ec46d11a6 0x24dc447843d1686 0x2654511443d88da) (w 0xee45b588ff880e 0x223c49b88270602 0x1e04555496391a6 0x23fc4b1838707fe))) (q (q (w 0x234c18083b9126e 0xea41d58827111e 0x1dc22148ff926e 0x209c46989508887) (w 0x23fc49b888f132e 0x13360d784cc91ff 0x223c41383c711fd 0x258e438844491ff)) (q (w 0xc044b5c3db0889 0x288e24384ce932f 0x1ff2555c0af111d 0x12c431895d0292) (w 0x2aac4a4827b0fca 0x101c20e89450ce2 0x198c469858107fe 0x24dc18882f70cda)))))) (q (q (q (q (q (w 0x2aac4a4495d911e 0x223c1e3895c96d7 0x10f45b5495d904e 0x2dae44783ff080e) (w 0x124c18788d10955 0x223c2bc857d0952 0x2db418b866896db 0x11145b583030ce2)) (q (w 0x257418088710772 0x24e4331888f11a6 0x24dc41388ff0696 0x110c41348ff8cda) (w 0x25761c584438f02 0x2dae44783c7104d 0x1f7c4e6878107fd 0x111421e8aa296db))) (q (q (w 0x10f6413888f0882 0x101c0b883031351 0x25144a480a904d2 0x1e84136828104ee) (w 0x19c443184c10296 0x179c331888f0cda 0x146a3d0cb6b11fe 0x125c03c88ff8aba)) (q (w 0x10f443883391012 0x27f45b68aab1292 0xc5c33188d313f2 0x223c49b87a10cd2) (w 0x12f221ecb6b104e 0x246424b47a1923a 0x25143a7827b0f42 0x15e42c0841b07ba)))) (q (q (q (w 0x2aac4a4809116da 0x10f4236831713fa 0x223c4fc88d3104e 0x249c3a74919926e) (w 0x10242bc851b0a3e 0x251403c8aab1292 0x10f423689fd0146 0x247649b888f13f2)) (q (w 0xc041a5844310b1 0x247424b84b50672 0x27e44fe8b6d1232 0x24dc44788d3062e) (w 0x25742034443904e 0x234c49b888f07fe 0x257c2b282ae9233 0x95410986cf123b))) (q (q (w 0x16043a6807700f2 0x1d3c13d80910af2 0x25142038aab1292 0x24dc48c834b0f7e) (w 0x234c44783ff104e 0x124c3e6843d08da 0x223c4698b6d080e 0xffe2218827126e)) (q (w 0x234c48cc34b12a1 0x223c49b83ff0622 0x2a8c4c74927904e 0xc044138939162e) (w 0x24dc1ff8311124e 0x100a4a2c8d3111e 0x2d4450d894980f2 0x249c18089450926))))) (q (q (q (q (w 0xffc188844311a6 0x100a493c88f126e 0x251603c807d12d6 0xffc18888d310e1) (w 0x25764478827126e 0x206e2bc857d1035 0x25924b5c1af099d 0x257422280771036)) (q (w 0x11b41818827128a 0x233449388d1087a 0x10f644783ff0886 0x24e458b8aa30891) (w 0x24dc4478827087a 0x10f448c8300887b 0x24dc46983ff0622 0xffe5b5888f104e))) (q (q (w 0x13448683c712a5 0x10f61ff81d50b5a 0x101c196899b132d 0xf1c07780ad0806) (w 0x13448681d50b5a 0x10f621e874507fe 0x24c4221c0ad1339 0x2724431481b921a)) (q (w 0x209e09381ed03e2 0x206e1ff843d1035 0x1604447c27505c9 0x234613a8254919b) (w 0x187409388cd10c5 0x1b3c0788125013e 0x27d2469c3ff087a 0x3c409288d30156)))) (q (q (q (w 0x234e1ff86cf087a 0x29c35a88cd0c39 0x233609383ff0162 0x233448cc9750249) (w 0x218c21e88d31006 0x24641ff48cd87fe 0x234e1ff843d015a 0x49448cc079055d)) (q (w 0x234c40180f1124f 0x10f41ff88cd056a 0x25d409048cd8d9e 0x233621e88cd07fe) (w 0x112422383d71615 0x1d3249bc32b11a7 0xbdc4b149099212 0x24e603b807b0e8a))) (q (q (w 0x62c4a2c163037d 0x11124aec7cb16ae 0x12d424b88ff91fe 0xe3c49c8301066a) (w 0x1dc03d80790e8a 0x2b4499895d0696 0x206c466828f0156 0x242219ac3ff087a)) (q (w 0xc4c2598301138e 0x1f2c0b8895d066a 0x15e42c089330696 0x1ad405680910e8a) (w 0x233414780770156 0x112421e83ff1036 0xffc4ce807700f6 0x2d541c74335887a)))))))) (q (q (q (q (q (q (q (w 0x101249cc9ab1213 0x26a23f1c38f0fc6 0x25dc0b8874b0f46 0x1fc20383031686) (w 0x206c21e83ff024a 0x190240dc3351006 0x48c40d80e1104e 0x233421e83ff024a)) (q (w 0xffc19a8803015a 0x10f622183fe866b 0x2b4459481b921a 0x24c448683ff119b) (w 0x100c196831a92cb 0xf1428e499b880e 0x26a60e18910933b 0x11a4235843d0e19))) (q (q (w 0x258a21ec90d066a 0x2aae2038403065a 0x10f408b8119078e 0x11ac386871507fe) (w 0x2594486833508d2 0x2c2e07783fe887b 0x26944cb4b55921a 0x2dae0c28268932f)) (q (w 0x1345b6c0ab0249 0x2dc61ff843d16df 0x125c4ae83130f41 0x11142b28351055e) (w 0x160449689630892 0x2dc435880910af2 0x27c03d80790e4e 0xffc21e804d024a)))) (q (q (q (w 0x962496c33508d2 0x15742224b7182e2 0x1ec47f892c96e7 0x10f4026812500f2) (w 0x10f4026844307fe 0x24b61ff80ef07fe 0x186c5baca9f0e79 0x994060886312f2)) (q (w 0x25dc03e857916ae 0x1fc20184091686 0x24b423487210246 0x134092833508ce) (w 0x19a4bbc3ff087a 0xa340ab82fb02d2 0x5fc06080190846 0x24a439f401984ca))) (q (q (w 0x257426b851d00cf 0x69c0f280190d66 0x344091882712ee 0x2d0c03e80ed0d9a) (w 0xc441c380e10c7e 0x49403f8403080e 0x1c841ff843d009a 0xcd42348467125a)) (q (w 0x15e45ba88628033 0x102400c89ab106a 0x134092807f0806 0x11a439083ff087a) (w 0x24b419a84670c36 0x1b34068806683cb 0x257426489fb01da 0xc5c076804d0d66))))) (q (q (q (q (w 0x19e03f807d1356 0x99406081e512f1 0x100c4bb81a700ce 0x494091807d00fe) (w 0xffc00c8721009a 0xcd4233892d08d2 0x24b439080ad087a 0xffc19a846908ce)) (q (w 0x2b45a1811e8033 0x19e401890d07fe 0x12d425e8199030d 0x7960a48a2c830f) (w 0x29c564807f0239 0x5242fb861b0092 0x9dc3a043358296 0x10f60568122870f))) (q (q (w 0xfec4114825904a 0x20940a583350bee 0x209e0a4861a866b 0x101a412c0a7104a) (w 0xcd4412811f00fe 0x200c48683ff070e 0x2c44d843358e66 0x19c401801907fe)) (q (w 0x1acc19a886280cf 0x6bc3a4406780ce 0xe1e09f89c8866b 0x3842fc864103f2) (w 0x48c08f804912ea 0x200c48683ff015a 0x6403384670d32 0x214064406790c6)))) (q (q (q (w 0x20d61e48320904b 0xffa494c341099d 0x19c1ff80ef0bd2 0x187413a8a9c925b) (w 0x1ad42c0811f013e 0x1242fc81f9125a 0x48400c869907fe 0x2c2c033492d87fe)) (q (w 0x2b408f492d925a 0x24b44988b5512bb 0x2c7426c492d87fe 0x24b4373497789be) (w 0x26ae0568618925b 0x46e1ff811b0bd1 0x2b42d687990be9 0x1604431814904ea))) (q (q (w 0x27d4024892d08d2 0x46e1ff89650236 0x11a408d809f1355 0xba208dc3ff125a) (w 0x20a439545ad90da 0x19a4b2c351125b 0x46e08d83ff1166 0xe32459c3030961)) (q (w 0xc0249bc391126e 0x3bc09049ab862a 0x19e03383ff0236 0x1b9a08dc317030d) (w 0x26c600c869903f6 0x19044318879127d 0x45400c89af024e 0x24fa54ec06707fe)))))) (q (q (q (q (q (w 0x49c431874104ee 0x18fc359846700ce 0x1f44d78a9d08ce 0x3bc5a1897501c2) (w 0x19c1ff81150032 0x24fe0fd8852822b 0x162a4bac1fd0bd9 0x7ec5164a9d8b4e)) (q (w 0xebe1b583ae945b 0x2c2e2fc84670bed 0x2c7634c84670d2d 0x28b25aac0ad07fd) (w 0x2d540924b758b02 0x1d4208ac11507fe 0x202625084a31012 0x27e258ec0191639))) (q (q (w 0x1f8e18b89910fc6 0xf561ea83f90fc9 0x2d563a584670e79 0x9dc43b84670e81) (w 0x2dde0bb84ae90ef 0x12ea5bcc4890959 0x11ac3a24b7b862e 0xcbc2024b7d8e2a)) (q (w 0x16045604b7f8672 0x206a5c0c067024e 0x6bc14d4115822a 0x4641e3899a9037) (w 0x243408a806707fe 0x100c18a89969707 0x7ec0ef4997880e 0x2e1e1e38996970b)))) (q (q (q (w 0x45c4868b7d1706 0x19c1ff81150232 0x49c43b828a921b 0x1245858b1d00ce) (w 0x21de1ff8115121a 0x248c134826d0ff9 0x2c7c58e8b5510ee 0x45c093858110c6)) (q (w 0x45448680670232 0x7f45aa487787fe 0x4540248b0b163a 0x16040f0890d07fe) (w 0x21dc0b8802d0afa 0x243458f8115163a 0xffc08a81170232 0x64432411580ce))) (q (q (w 0x1ec0924865822a 0x16044b2487781de 0x117c223490d8afa 0xe1c31e492381ca) (w 0x225c431890d1246 0x454401893107fe 0x243643281fd08d2 0x77c0d380790565)) (q (w 0x494432857d0b02 0x45440183ff01e2 0x243643281fd121a 0x994136828b10c5) (w 0xa2e09384490102 0x6bc13582250d95 0x1cac0f081df02e2 0x15f42c0828b06a2))))) (q (q (q (q (w 0xa2e08c811703fa 0x125c22483890979 0x1ca41598b370102 0x77c0b88177034e) (w 0x11a42be858103c2 0x2045b3496583fa 0x16044b289330892 0xa2c35881170afa)) (q (w 0x200c432890d03fa 0x11a41ff80671262 0xf2c4a74965822a 0x25dc22484870762) (w 0x642b985791266 0x24b408a88971006 0xa2c3588965112e 0x16040fe890d022e))) (q (q (w 0x24c403383ff0afa 0x11a443281151006 0x21940fd8b80822f 0x24c449989368517) (w 0x2dd405586b08ae7 0xa2c36580f1024a 0x53c43186190c7a 0x45c2fa804902a2)) (q (w 0x24c4033812707fe 0x11a443281151006 0x16044b88918822f 0x218c0788125024e) (w 0xffc08b802d00ce 0x218a145c1151006 0x272431e490d83f6 0x225c401812701ca)))) (q (q (q (w 0x2194234890d0516 0x218c08a83ff00ce 0x4542b98802925b 0x19c09388528ae7) (w 0x28b4358493390c6 0x18f40a6861916da 0x218c49689330576 0xb4486828b112e)) (q (w 0xffc2c08469022e 0x219408a8067024e 0xba4140874e822f 0x26c403381270b02) (w 0x19040a6861d022e 0x45c03383ff0576 0x24360b881dc8517 0x214a145c28b10c5))) (q (q (w 0x19c09381171362 0x98a033c8630516 0x218e134828b80f2 0x77c01685730379) (w 0xabc15981a70392 0x642be8581044a 0x45c4d8874510ca 0x19c44b83ff01e2)) (q (w 0x1d1a496c1151006 0xe2424b8957030e 0x2040d3844906a2 0x6415782b10456) (w 0x19c44b80f110ca 0xb449686b51006 0x45c08a83ff1262 0x2042b28444925b))))))) (q (q (q (q (q (q (w 0x200c033889701e2 0x2d9c496811507fe 0x21942be8581005a 0xffc07881171362) (w 0x4544018067112e 0x1e40788af88afb 0x45c3a285730032 0x225c078857d024a)) (q (w 0x45440183ff00ce 0x3c42be81251232 0x200c1ff8067112e 0x11a43a54019822a) (w 0x6600c81150e5a 0x146a033c1770e8d 0xefc4b1411580f6 0xb409241178602))) (q (q (w 0x15ce04b891287ff 0x137a2a5c54b05c9 0xe0a2bec4db06ce 0x227c3554803860e) (w 0x10c08848658f86 0x19e03386b4912f 0xfca44fc1fb11ad 0x17ba489c09d0a76)) (q (w 0x24b63738659026e 0x192a498c53b1425 0x24ce36c866d01aa 0x19624a7c1fb0dc1) (w 0x1a824abc6e10086 0xaca4b2c5810aea 0x215432a49b181e2 0x2226077888890ab)))) (q (q (q (w 0x1aa2509c3b514dd 0x2592537c2df05b6 0x29bc42a4965868a 0x199c442816e94df) (w 0x150416a88869617 0x2c2c163816e8a83 0x195c14282831196 0x221e333854110d2)) (q (w 0x5ba58ec66702dd 0x2d9e3758b558366 0x232c14182850b3e 0xb542a088690d8a) (w 0x1bac0b74b75910e 0x1b141638b7496fb 0x221c16a8b7d10d2 0x221e2a08283050a))) (q (q (w 0x4920c5c18b03d1 0x2e0604f8b7581da 0x48a5c1c48913d9 0x25925c4cac90182) (w 0x53431b86e701b2 0x2e2e026818892cb 0xb5c11c823f1341 0xaba4d0c6ab050e)) (q (w 0xa1a5c6c2b30392 0x2e3e0ca823904b6 0x1a3c07682d90d89 0x3b43624b91830a) (w 0x2e4435582d71727 0x2e561cc84829723 0x15fc4f7c39913dd 0x1e243624b978b02))))) (q (q (q (q (w 0x2e6657883188f13 0x1b925cdc0ed023d 0x1f42f44b9d972e 0x124425e4b9f84d6) (w 0x1bb418386e29743 0x2e9624884b69747 0x2df416b82830d55 0x6d40cd8ba78d8a)) (q (w 0x2ea60f781ed0372 0x1bc426d84c11031 0x6d45d341d183a2 0x8fc1564ba78372) (w 0x1b145c782871757 0x6545d386ab05ae 0x7443764b8f9752 0xa0c0c28b7d0dea))) (q (q (w 0x6545d381eb171e 0x15fc2bd8ba902e2 0x16042bf8a8683a3 0x1bc4543c3410dc2) (w 0x2df45d384e709ba 0x1340168283050a 0x221c0e880470bde 0x66c0ca81e883a3)) (q (w 0x8fc1638b7d171f 0xb5c36281b90b3e 0x1a820e8c1d10d56 0x18dc26e86e70682) (w 0x34407880e30dca 0x6dc27382c70562 0xa0c14286c516fa 0x744347886505b2)))) (q (q (q (w 0x74644385810aea 0xb1c4438225100d 0x1a86141828516fa 0x13042bf857b16f1) (w 0x1bcc4c2851896f3 0x1bb424984c116f2 0x15ec1358171030a 0x2940e886ef04da)) (q (w 0xb6434786f5110e 0x11243724b798de2 0x1b842f78965150e 0x47c016804d008e) (w 0x96c03e80810f96 0x74437786f116f2 0xb643478887014a 0x284a16cc6a10d8a))) (q (q (w 0x66c5b346a18aea 0x167a4b2c1ef03da 0x2df45b38a13858e 0x17ba543c965032a) (w 0xb402388a113de 0x1b9c43285810afe 0xa1e0ca828693df 0x3b44d0496592ca)) (q (w 0x1b944f7896502ca 0x21940e886ef110e 0xb6435582d70d8a 0xf1c41786e292cb) (w 0x1b9c15180830732 0x7a437a81270176 0x654419809f0bde 0x2df402388a10336)))))) (q (q (q (w 0x160411f82c7150e 0x221c4b280f110ca 0xb6435582d70d8a 0x269402683548177) (w 0x20454388338892 0x3c405d82af0472 0x1aac16b86c512ca 0x74444382d910ca)) (q (w 0xe6441786ca8177 0x17b43678ac90d92 0x49c0a880c1009a 0x221c2c0811f024a) (w 0x2ec41682cf0dba 0x9ac11280810183 0xacc0db85ae83a3 0x20b45c68ac285b3))) (q (q (w 0xa1414180bb05a6 0x2e02417c1d104b6 0x1fb24b2c2b303ce 0x136a4d0c3cb0792) (w 0x2a1e0da89ef89ce 0x130425684890dae 0x268424a86db0db2 0x1b742bf857b0732)) (q (w 0x4924d0c2cf0daa 0x4944434815902a 0x3044d086ce96f3 0x2de402385ed023e) (w 0x1b4c0b788150d92 0x96c417818512ca 0xb3c44381d102e2 0x30614282830176))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1787965338231586822),(7,6612357715470792692375182931247176),(12,95),(25,28412671639259001760432145),(45,95663820357678),(47,4464643547774251884569),(51,1035927976296177703),(56,990895282853224588),(67,7859258829188887683222),(93,101715093749823),(96,6826119550677007122495),(124,8486466111304243068990),(138,134156727500951),(139,8966144560948097646746),(141,8523413693780991590574),(176,14905419600110310195234),(188,10846928735012546469894),(189,10847144907794660253702),(190,10847144912192706764806),(195,1040455772025569454),(197,8486322025807343861928),(208,3468253615829677195286),(216,10994736881380184383498),(242,3578961118363983937561),(266,1378164161762459699),(267,1378164162030895155),(272,133605830910133),(280,4538425995178212163624),(282,20106967042861848192901968291642802242),(323,101717040857255),(324,12416630936),(325,101167352037527),(364,7785368270103962296474),(377,14499591248083033849922),(389,12027664488512367419398),(390,1058460275534569670),(391,133605831139541),(400,7748434238013682426006),(410,1053895093322637355),(413,119308287082633),(417,129207382008015),(420,12175328519691929477130),(451,292766414593564689),(458,3579091737048439660576),(471,121510062260368),(473,2028466291749516060052333485178886),(475,1522279351986061395),(490,8412692696942356586638),(496,1103511116020621519),(497,1058466323049865375),(511,87421510402063),(512,8412683686993852940441),(527,119309226336310),(528,101167351947414),(536,127008090284239),(542,118208238706830),(545,120410952949902),(556,1026942225773822109),(558,4169401061505434771488),(581,194620672491619),(582,194621209362531),(583,194621209395299),(585,15705358563),(586,16242229475),(587,16242262243),(597,36574359983911165934452806),(611,15638003880),(614,36876296268389996135145519),(628,130307833036972),(644,968389926616694843),(645,36876591452328370553708631),(647,133603280773274),(648,134706483552362),(649,16443400371),(656,1675403390463148084),(659,134706416484532),(670,123314861355260900778098742),(672,12215107647),(677,55314923963835207737901088),(684,14610375311811408511034),(697,36574359866791184122036249),(702,129207784546474),(706,1751936541212622854),(707,1035945575932575886),(708,1769950939722104838),(709,14315123789751604543522),(710,282280554242613596177798856738),(711,1823994135250550790),(712,1842008533760032774),(713,15089887040847405711394),(715,14499591230488700059682),(716,4243174525351855054870),(717,963869287847886934),(718,3187015),(719,12617998506),(720,3186983),(722,3350823),(723,3186987),(724,14315123807345938333762),(726,64684246351570797366476832),(727,128657021952174),(728,3252579),(729,14647165200672710262850),(730,127008090284233),(731,15052993570294320398402),(732,4206317070399367184467),(733,972895730301067417),(738,282280555275775397087943393346),(739,544971292731129894),(741,391843406298734618),(742,3579078213603831308302),(743,508960089509019662),(744,824258249557745814),(746,995415378108162204),(748,414381198463688735),(749,3579024168757156331537),(750,396364600662482975),(751,4464621029226963206169),(752,3579091736498079719449),(756,100616052662426),(809,8966104026902922125513),(845,8412683683694915084441),(847,720663362091008142),(848,34760196396652087761952794),(954,1094495120471548102),(955,783705507583754289),(956,95667176218673),(957,1053963273782280396),(958,508960089509019718),(959,126457662546031),(960,125359158403281),(961,4169401061505165893649),(962,113813010628689),(963,113813011112078),(964,102266258849855),(965,1094493471136932041),(966,119859250684011),(967,102266795728959),(968,824246703410585742),(969,15436464239),(970,103366643826715),(971,1058459725644046478),(972,2398355983548618637329),(973,118761685926041),(974,35667370426252419142180911),(975,8486326530506415726742),(976,571996609764096025585397456918),(977,126451421356128),(978,126454038577241),(979,28413114347620815381717014),(980,65893320069427428306984982),(981,10201464921),(982,932355637073027214),(983,1040456873416392902),(984,103366643826839),(985,1058459725644292241),(986,837722313356206107),(987,119311240405144),(988,1094503917638443206),(989,1035907085978312785),(990,8670992145571644792974),(991,1026940026482163865),(992,544999334170386520),(993,100067235602495),(994,4464404833901572522009),(995,126458199482487),(996,15435948139),(997,1053944579131490446),(998,133605831098519),(999,87971601817742),(1000,4353927049037618855995),(1001,3468280637427441385486),(1002,6161744005855139651682),(1003,4501537040870480265278),(1004,4501550551669362376766),(1005,963872580207853600),(1006,98417029406874),(1007,1058466873409683663),(1008,1094495670428688586),(1009,8523422700980246069390),(1010,8412692695292820635790),(1011,1026937277300465809),(1012,133603012305046),(1013,133603012305049),(1014,65894353100627797011603536),(1015,8966158066798841749654),(1016,1058448728514674830),(1017,33249260347934903160397866),(1018,1094477526137757846),(1019,4169401061505434845201),(1020,15436791927),(1021,1094478076094898346),(1022,4169256928722756689952),(1023,981870488190722141),(1024,120960977617055),(1025,33249260492067685570043918),(1026,28413114347620815381717006),(1027,103366643826847),(1028,125908511481958),(1029,702623118883528763),(1030,114363101986887),(1031,10738720910),(1032,4464643554371925893176),(1033,133603280773279),(1035,101167352135833),(1036,8375353294700285845542),(1037,36876185380734129878220847),(1038,12214788183),(1039,14362787959),(1040,15436529783),(1041,932333094467453073),(1042,7969822190145430036630),(1043,8043465016613079097377),(1044,33249407921889691860066318),(1045,79169199546399),(1046,102266258858047),(1048,4353949574183386857534),(1049,70730241067212231190724751),(1050,73450176443267473141342358),(1051,968374535870169230),(1052,34156212980577554080808998),(1053,118211527385238),(1054,4464643552723061112888),(1055,544997684231733304),(1056,436879402505281550),(1057,1044962122311065775),(1058,292766964349403167),(1059,103914385440826),(1060,102816283861146),(1061,968361891486441614),(1062,4464621029226963197977),(1063,932341340871843994),(1064,55011991501149145550733358),(1065,292766965087731744),(1066,837769596852756510),(1067,86322065391674),(1068,1040449725382910154),(1069,120410416455834),(1070,8043496567099238236206),(1071,8966176092744169619654),(1072,36876185524866912287866959),(1073,12349530278),(1074,12215238719),(1075,113261912449102),(1076,10603716667),(1077,117659958960192),(1078,117659958689849),(1079,1040432131183337622),(1080,125359158419656),(1081,117659958714422),(1082,4169243410226689130510),(1083,120410684514446),(1084,12214599737),(1085,14362271840),(1086,117660227395642),(1087,117658348347422),(1088,100066162303006),(1089,113260301770782),(1090,103366643802285),(1091,101715430023231),(1092,120407261962393),(1093,102815075917977),(1094,4464643520833666670617),(1095,2398355985748178763801),(1096,133606032556210),(1097,16309330098),(1098,986391133402873998),(1099,28412671625756449282711574),(1100,120411020517526),(1101,8560329705972183711912),(1102,1058448728581857446),(1103,34156212980569307139530766),(1104,819742552953045055),(1105,1062978718233223343),(1106,12214599743),(1107,932341340804694166),(1108,16241320000),(1109,12214788160),(1110,12214788192),(1111,133055269232704),(1112,1094504467595583658),(1113,7342335626572483805222),(1114,1094503917571162290),(1115,1040449725382910094),(1116,968388282987126926),(1117,128657491705979),(1118,128653464559646),(1119,1044962120432017583),(1120,1040432130981970062),(1121,8929260079443331440723),(1122,8486340029205837258813),(1123,8929061886975671803965),(1124,113261375512640),(1125,11678236735),(1126,120410952958111),(1127,8929278060856559296542),(1128,35665710034614559717924886),(1129,8412701700842472407194),(1130,16309330130),(1131,4058499894839288782862),(1132,118761685950614),(1133,14430150809),(1134,15704383591),(1135,133055269232743),(1136,8486340030308973068315),(1137,102816686727318),(1138,102816686727321),(1139,977394931881607310),(1140,15704899695),(1141,436899747228549145),(1142,128650310320175),(1143,129206173802669),(1144,4464643554371254550553),(1145,36876480528639309231087642),(1146,716158662750707862),(1147,968361341596418201),(1148,12416630957),(1149,4353683833214512390166),(1150,8486484158686758821927),(1151,1094495120068591770),(1152,103366643761203),(1153,87971601817750),(1154,113812742193233),(1155,102816753819802),(1156,8634058125027915120782),(1157,33249407921889691792883726),(1158,6161707950666083065898),(1159,247613398103517356855681695750),(1160,247607957051759260403119505414),(1161,3468384250458863493151),(1162,1044962122311000233),(1163,797172872333721632),(1164,103366643630231),(1165,851216067862134816),(1166,986403779665871002),(1167,83567246254135),(1168,837765196256469035),(1169,120410080534685),(1170,990912328639144095),(1171,846779544954421390),(1172,7489927593560938135594),(1173,33249260347934903093248014),(1174,86871082795041),(1175,1058466322848465038),(1176,3579091736498885025817),(1177,837756402579406875),(1178,4464404833902042415136),(1179,8412701699742960402574),(1180,70730204160225930347012238),(1181,96216797241383),(1182,2398355985198490058781),(1183,4169256927623446388768),(1184,1058448728581857422),(1185,35667554709024130099240998),(1186,128655344099497),(1187,711635265403674654),(1188,118761685926067),(1189,1058470172078719165),(1190,36876591447815424003498039),(1191,927803650880184367),(1192,1026941125658230984),(1193,120410617757855),(1194,120410953302203),(1195,927828388952268815),(1196,116009215451290),(1197,4353868498943659786262),(1198,118208238706842),(1199,120960977617083),(1200,133605160050838),(1201,1026941125658214554),(1203,103915594293390),(1204,96218677321870),(1205,36876296263881447094837295),(1206,7785075503138874343474),(1207,6604465837232668205094),(1208,851216067862069280),(1209,7637677213477405655183),(1210,6862837375892594237487),(1211,1058470170803519662),(1212,87421577265242),(1213,1058466323049865370),(1214,1049405241550372920),(1215,56523849801464235422056480),(1216,95667175825457),(1217,79169199677487),(1218,1103448437078949944),(1219,35188197744665),(1220,537329452481481841116341010582),(1221,972895730905194646),(1222,134702590918808),(1223,1094495120404332698),(1224,1040449725315760270),(1225,1026942225639637192),(1226,8412710711340798976150),(1227,69823878784448976383066262),(1228,118211594494102),(1229,1035946125889749142),(1230,1094498968963571890),(1231,299617156988200271335037263919),(1233,101716906582168),(1234,120410617782426),(1235,133605831123154),(1236,2028404386888390116774549011906566),(1237,8523422700980582056135),(1238,126456253759655),(1239,1035928531555958934),(1240,986391134678106271),(1241,1035928531287408799),(1242,1103448437078818872),(1243,73449991975806942420074552),(1244,1094477526070509718),(1245,1094477526070542490),(1246,12214255646),(1247,896278454763905098),(1248,4169401061505165950993),(1249,1094495120471548054),(1250,129207314784410),(1251,1094498968963555482),(1252,292766414593589277),(1253,553978492321464352),(1254,1058466322915647686),(1255,4538335941879778246681),(1256,6715263390866586460175),(1257,6715398548333900587023),(1258,3210026236888182112281),(1259,1094498968359362743),(1260,133056142303399),(1261,101167352160406),(1262,1094477526137757862),(1263,833232459436720216),(1264,986391685037965471),(1265,66196436950019580564799520),(1266,126457998663854),(1267,409860003831472150),(1268,1053945129088696474),(1269,32342234076958386618097693),(1270,36876296263881448235851818),(1271,129207784284330),(1272,3468253615829677219862),(1273,1382641371768242182),(1274,12215115830),(1275,68916704768358342830153928),(1276,1040449725517127830),(1277,1094490172064940138),(1278,1040450275608510671),(1279,4464404833902377828377),(1280,4501550550020094935102),(1281,129207784661197),(1282,129207784562893),(1283,716156463458951310),(1284,932332544308986001),(1285,7342299588977828159502),(1286,1099011914909311159),(1287,534855082268661278025188073498),(1288,133604756594739),(1289,12550774954),(1290,1094503917571096746),(1291,3357699264821437128733),(1292,3579091738698310746141),(1293,133605831123122),(1294,3579091737048439324689),(1295,995348850271780896),(1296,126455716888743),(1297,8375371309098996416554),(1298,123616834470152191827386402),(1299,35667112131297494145032214),(1300,87421510402081),(1301,3579091738697773875229),(1302,34154552760096273048272921),(1303,5718882510104550432793),(1304,4464621033075656900678),(1305,436897547735916576),(1306,3578947591070816616470),(1307,133605160050871),(1308,4464621029227030503494),(1309,3579091739248066830361),(1310,120960977617075),(1311,114363101986891),(1312,3579091739248066830365),(1313,3578961118364319547423),(1314,4464643554371254542361),(1315,8486475169637500305608),(1316,1040456873416532166),(1317,1053942376617959478),(1318,1067482319605629128),(1319,4169401061505434845263),(1320,36875705900513246224801823),(1321,1094501717474140310),(1322,116010826260658),(1323,1044962122311065769),(1324,8560329705974331457736),(1325,52896777140671973016698912),(1326,1067478470241165512),(1327,36875595084923220812709919),(1328,66196141802114401211973664),(1329,7933054830278254051511),(1330,2398355985748245848089),(1331,936862535235526815),(1332,1044962121573015718),(1333,3468402267055859392541),(1334,73450361081876885873598617),(1335,102266796490815),(1336,4501501001627026833463),(1337,4353823445353052389407),(1338,4353913538238736883774),(1339,8707921672962785788108),(1340,113812809629815),(1341,100066229706806),(1342,846779546229530781),(1343,67958688046428083658456201333865422862),(1344,1598814153882025990),(1345,4464643554371321733145),(1346,87971601817753),(1347,129207784300717),(1348,101167352135839),(1349,133603012305055),(1350,28412966773666026682048526),(1351,4353927056184645763131),(1352,972895731106373785),(1353,36875705900513246224801821),(1354,10671595673),(1355,4501537040869876162622),(1356,73450951463264434129682638),(1357,118761685827607),(1358,11031603344631304355874),(1359,36574359983907316636852249),(1360,133605361270971),(1361,118761685926043),(1362,4353949575832922734654),(1363,833201669352587296),(1364,4501537040870748700734),(1365,8412701704141543784598),(1366,1094495670428696791),(1367,133605830860978),(1368,4353949575832050057275),(1369,3948026620171965292614),(1370,134706416484531),(1371,28412966773653382231171086),(1372,252563344724350999822212349958),(1373,66499000144567690397483039),(1374,698105774689484831),(1375,118761685434451),(1376,2398355985197953187869),(1377,810743601982406702),(1378,64987511112390551941013536),(1379,6309281903255759478798),(1380,972895731106177177),(1381,125359158263965),(1382,8375371313497579864114),(1383,118761685827735),(1384,14497276102),(1385,1094503916765831322),(1386,1094504467595583690),(1387,1040450275608436886),(1388,133605830877365),(1389,120407194804366),(1390,8295777903114884582873340615868439),(1391,130307833053387),(1392,4381532836666137127547448691654735),(1393,113261912383542),(1394,118761685434439),(1395,1040450275608510665),(1396,1058449279075868826),(1397,133605831098555),(1398,4169256928723025125408),(1399,8966113030801762697370),(1400,127008761258150),(1401,14765744330),(1402,4169401061505166336032),(1403,120960977658043),(1404,8633927509641927180442),(1405,986391685037965469),(1406,120960977617053),(1407,16376553698),(1408,102816619479190),(1409,65288783422205408773849233),(1410,436896997979717657),(1411,133605831172274),(1412,5571353593511147724826),(1413,56826413414915290053197854),(1414,1094478076094898330),(1415,3579091739247529959453),(1416,282282369181081190045405478946),(1417,932332544577454225),(1418,35667554853156912508887110),(1419,1058466323519676623),(1420,120960977592525),(1421,8670996651920655474888),(1422,810742502202261534),(1423,8080642292014457733263),(1424,8412701696994047139994),(1425,118761685901513),(1426,1062970472500002995),(1427,1026942225639629000),(1428,819690870134980633),(1429,14564376781),(1430,1058448728716075162),(1431,117269494144196338226946082),(1432,3357699267022003896351),(1433,3579091738698311016477),(1434,133604757094517),(1435,133603213525146),(1436,6604483882421463040082),(1437,4243246589543365197883),(1438,133605428519069),(1439,102816485294234),(1440,1040450275608486039),(1441,127008023109787),(1442,819754099772031030),(1443,36876185524866912287842330),(1444,1012671525831125987457279295522),(1445,986391685037899933),(1446,4169401061505165942801),(1447,128655075172406),(1448,133605831155925),(1449,1094503917571219669),(1450,8412557569709665771688),(1451,1035927981598785678),(1452,124807925784691),(1453,8670987648019868508330),(1454,1058470171877425322),(1455,990894733097410708),(1456,133605831172283),(1457,544999332492337208),(1458,1040428282691272873),(1459,6899893027719043416128),(1460,3357586662186302021646),(1461,1040432681274695830),(1462,100615985512590),(1463,932345739924988058),(1464,6161743979463571816470),(1465,134704872964250),(1466,102815008735374),(1467,35667370430758767548620847),(1469,1044962121573064870),(1470,98967590600768),(1471,128107534688406),(1472,102815008759950),(1473,302092130261712345671345496106),(1474,34156212980577554080808974),(1475,8523422703179806228630),(1476,64987511270050628658970766),(1477,8486434611399444652175),(1479,101716571013289),(1480,8523147950613160525887),(1481,87421576806458),(1482,3579091739247462580241),(1483,32342344752912631104413710),(1484,8523413693231168807078),(1485,102815075917974),(1486,539774199473124661045256921102),(1487,824250002012627094),(1488,1094503917571063974),(1489,1035945567341568064),(1490,1094503917638443174),(1493,842274847292014762)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568065,get4 s2568065 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568065 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x7460d989670561 0x28aa40ac4511729 0xb4c44388510b02 0x12e2417c0bb05a2) (w 0x125c5a286bb0346 0x6e40d981e7060e 0x2041e382b30d62 0xc0c1a084491542)) (q (w 0x16042bf83830702 0x20bc3598907005a 0x53445088510c66 0x221c08f8125024e) (w 0x30435487c305a6 0x1ad405d82cf05a2 0x27c05d82d10182 0x8e45d540c1910e))) (q (q (w 0x30453d88868973 0x1c6a3e1c0bb05a2 0x1b3a417c399074a 0x52c515485181da) (w 0x17b431a86cd074a 0x3b407080ef0db2 0x81c42882cf0b02 0x30405d82cf03d6)) (q (w 0x52c40a4965910e 0x17b436486350d9a 0x160407680e101de 0x21440268047059e) (w 0x30405d82cf12ca 0x3b44164815910e 0x205405d80c1110e 0x25960528b88902b)))) (q (q (q (w 0x3b44b3c6d302dd 0x1a8622886a09343 0x2ec16788151341 0x1f0c14282830182) (w 0x103c5994815910e 0x1b2c36e858110a2 0x3bc36680e10c6a 0x2ec16780c1110e)) (q (w 0x2686060888701da 0x1fc13581e712c9 0x2684076882d00fa 0x3043e180a5102a) (w 0x26ba05dc8870176 0x2c403e826b1722 0x1bd42ef86f08183 0x1f0e30986ed0dce))) (q (q (w 0x9ac13680c1030a 0x30605880bb00fa 0x1b5436e8a9f0db1 0xb3c4168611030a) (w 0x9ac05d857b0182 0x1fc201840900fa 0x61402940c18162 0x27e45c548159336)) (q (w 0x18d450c86cc910f 0x193c20c860692cb 0x1d0420c861a9343 0x1e26416878894f7) (w 0x287254fc0bb02ad 0x10245704a1d8b02 0x17b43678399143a 0x49c2c0857f0d92))))) (q (q (q (q (w 0x20dc0268047023e 0x2b825bcc0b10182 0x2c42c0857f0732 0x11c2f786e10dce) (w 0x2e261678837009a 0xb3c41b80470bdd 0x1b825c5c0c116f2 0x47c2048127143a)) (q (w 0xb3c41b804d0162 0x3045c48b8b0dce 0x3063c48b79059e 0x1aaa5bcc5df0db1) (w 0x1e3e3c786c505ae 0x266a5c4c0e112b9 0x3043c74b8b8792 0x1e3e07681208183))) (q (q (w 0xaca4aec0ed12b9 0x8941358b8d83ce 0x26264c48402974f 0xd525d4c5811431) (w 0x17ba1aac449134a 0x2e9c5d5c5eb05a2 0x3b40568125008e 0x20cc2214ba78182)) (q (w 0x20ce0dc80f1078e 0x2eb637782d10d79 0x2a7e5d38057153d 0x2e725d7c0ad0249) (w 0x229445089f505a2 0x79c5808bad005a 0x2a7c0718baf0232 0x30441981b9174e)))) (q (q (q (w 0x2c0208cc0c112ba 0x2e9c02b8289102a 0x3040768125009a 0xaca02bc0bb015a) (w 0x3b402b82898102 0x2b0a02bc0c10232 0x205208ccb7d05a6 0x4940ca8887029e)) (q (w 0x25741128b011312 0x46240ac0b101da 0x219411282d9120e 0x2c40768b01032a) (w 0x30402b8865102a 0x14c09240578176 0x1aba16cc0790183 0x2cd45b14815860e))) (q (q (w 0x262616182ac910f 0x2d7254fc9f50a81 0xb445a24ac38372 0xb4431b4b3596fa) (w 0x6e426f4b5d8c66 0x1acc16886e496c7 0x25664ac8354973b 0x25645ce8b971149)) (q (w 0x3b415981b9175a 0x2eac450804d005a 0x1f74432878f008e 0x2e3a3c7c54101da) (w 0x31a3eec163037e 0xb245a54959802a 0x19bc2a786609697 0x2a4e2ab8a92973b)))))) (q (q (q (q (q (w 0x10445d3c0191475 0x2eb61da850c9757 0x131a5d7c0eb0889 0x19a25d8c1a30672) (w 0x19b444184ed13f2 0xce419687b89767 0xd342728ad4976b 0x6d4263889a976f)) (q (w 0xf0c4d34bb982c6 0x199c1898bb70602 0x11c43e843c38922 0x19824d3c3c30cba) (w 0xc645d989a7132e 0x2c740dd818115e2 0x195c1e184910cce 0x226c1978bb8934f))) (q (q (w 0x21544d38163036a 0x8a403e80791102 0x8ac24880810446 0xbd41e58a76865f) (w 0xcbc28e83c90632 0xcbe1e1849109aa 0xd4a42ac3cb06a5 0x145c28e8567147a)) (q (w 0x15f426d83c310aa 0xc3a197c491065e 0x2b543338a4d0922 0xd4e1e18319065e) (w 0x1d40658a450c11 0x25dc115851d00f6 0x6540c181810caa 0x2b540e68525163a)))) (q (q (q (w 0x2bfc28f849109be 0xcc4578865f10fe 0xcbc1a9832d062a 0x2bfa197c4910ce2) (w 0x73458e83538a4a 0x1ee424884bd0332 0x12441a943c3865e 0x2206114818690ab)) (q (w 0x131c17a851114ed 0xf2c28c83c30992 0x2c740da88810a3a 0x124425e819910aa) (w 0x61a1e1c32f0f72 0x139c58e485583aa 0x12f40cc82231103 0xf0c26d832f0f72))) (q (q (w 0x149444049a78922 0xf0c26d89a70a32 0xcbc3dc84bd0332 0xd441c6432f8922) (w 0x220605d80c88787 0x269e36e84130c21 0xb5c14789f514dd 0x103c209861c947b)) (q (w 0x18ac208874e948b 0x106430c4a4d948a 0x10643044a6f8e46 0x2e7e0558b9e9767) (w 0x29be5268a6f0e61 0x1d325dbc4511525 0x9925ddc6290822 0x2ef605884030102))))) (q (q (q (q (w 0x1bd25dfc4930a39 0xb3c30986e70832 0x220603988809783 0x1a6c371840f0de9) (w 0x32c00b82f50662 0x54437586e700e6 0x9a4132817f1102 0xb3c20489f5014a)) (q (w 0xb5c5e087890176 0xb3c16d8659051e 0xb5e197866e802f 0x1a6e29585290cd2) (w 0x22060cf819903d9 0xd5e17a83570f0d 0x1b8a5e0c0ab11c5 0x198a5e1c6b105a2))) (q (q (w 0x20ae41585e70296 0x2f1635f83970d5d 0x10c4e983a90d5d 0x10c35749d38d16) (w 0x16dc01b8590978f 0x20a627b88289793 0x2f2e15d814305cd 0x24b2450c8a10a81)) (q (w 0x11dc489482b9056 0x24b623785989227 0x29b24f5c47113d5 0x11cc4024a6d8836) (w 0x20162998b1488e7 0x2bd2546c4771519 0x15542664b1588d6 0x178623485e0899b)))) (q (q (q (w 0x28b22e2c2ef0b89 0xb4c5c24a2d85a2 0x2f3e2378436979b 0x2ada5e8c2d303bd) (w 0x11d41f84ab788ee 0x79616881e497a7 0x1e825eac2d30ff9 0x119c24047a18a5e)) (q (w 0x29b62308a6c97af 0x11ca498c4691261 0x11bc40242db85b6 0x201616f8a8c88e7) (w 0x133222ec46b08b9 0x119c59944cd89ee 0x27b627a89ec9667 0x29d254bc46b152d))) (q (q (w 0x5244ff4a7588e2 0x24e6026893897b3 0x2a92418c5311061 0x16540224aa58a66) (w 0x13b451840458006 0x28c622584448b2b 0x5e25edc351126d 0xe6431d4bdd8022)) (q (w 0x2044cd4bdf8bca 0x9925f0c05704ca 0xc6c2024be38476 0x200e40186e297cb) (w 0x9aa5f3c0e10bd1 0xc725f4c0ab0452 0xd5e49c831d86ae 0x2e44136883d0dd9))))))) (q (q (q (q (q (q (w 0x5c2bd826b04ca 0x21a4378807d0dea 0x2f3a00bc2cf147a 0x2fae1c68b918682) (w 0x18da4efc9df04c1 0x2ac00b4bed827a 0x28f200bc869147a 0x4945f7c8690156)) (q (w 0x22fa5f8c869002e 0x8e414681a31416 0x15fc134826b0176 0xe6c0168a3d0b02) (w 0x1b845f880470bde 0x21a400b8bef114e 0xa3c3c482cf0de2 0x1bb45f088029417))) (q (q (w 0xe6c51e85810afe 0xa3c3c488a70dc2 0x282a401c869059e 0x11c2f78803030a) (w 0x5c5f78bf1005a 0xa3c43486f10f12 0x131a00bca3d059e 0x1812167c4b715e2)) (q (w 0x15ec5134803943a 0x2c5433145818b02 0x2ac21085e890d3 0x289e023880e9417) (w 0x29408f4a3d8c02 0x2fbe0dd84da97c3 0xeca0bcc5a302f1 0xe6c3884305860a)))) (q (q (q (w 0xed45e74bf18bf2 0x1d94260877297e7 0x2fde4e0874697eb 0x5ba5fcc5df0dcd) (w 0x2e6425e4bfb8ebe 0x229c05584209733 0x2fdc2fe44218156 0x2ff602b826497ef)) (q (w 0x5ba5ffc0a904c9 0x8640b74c018942 0x30160dc859e9807 0x111a603c0d30b21) (w 0xec45484c0981d6 0x302e51285b69523 0x89458080770555 0x30360d981e9039e))) (q (q (w 0x19c2607c22504c5 0x197c28d851f11e2 0x89c4dc80af00f6 0x5c32b85410af6) (w 0x304605d860904da 0x104c496891d0cc1 0x1ec03b80910cbe 0x18241128b01015e)) (q (w 0x195c2a0866f0176 0x304e3388c11002e 0x15ec2a484c10cd9 0x19a260ac67104da) (w 0x125c2a08c151086 0x5c32b81b90a06 0x15ec4be4c179196 0x14624bec67104da))))) (q (q (q (q (w 0x61458e84930486 0x15041138c1102fe 0x195c46581b30372 0x25f460b4c11802e) (w 0x1024459840492fb 0x97c33488cf12fa 0x15fc2bd8171030a 0x232c00b86570372)) (q (w 0x22ce60985410a06 0x19a433884131829 0x232c2a08c13030a 0x22cc32f80bb0c12) (w 0x101c19689929167 0x22cc33748cf8806 0x25f6209892c9167 0xab4459cc111165))) (q (q (w 0x300a4c9c0170cae 0x195c4658667181a 0xb1c58e4c0d802e 0x96c6064c11847e) (w 0x5c32b8c111326 0x65445981e89327 0x15044c988cb0336 0x264e03b82b29167)) (q (w 0x5c32b822504ca 0xab2606c5411166 0x2a43044c11844a 0x5e62cb81789827) (w 0x195c154807704c9 0x30342a088b3002e 0x305e11282ae982b 0x305400b86570a82)))) (q (q (q (w 0x5fc1618b1c982b 0x150445982a304c6 0x305460688cb0366 0x992151c0170cae) (w 0x61413148b3815e 0x28c61d88a30981b 0x99413481831805 0x30662768668982b)) (q (w 0x2daa60dc3070cb9 0x2e3c6004c1d8162 0xa2c60a4c1f8972 0x30860c184b70346) (w 0x1842611c2c3055d 0x5ba612c0170f1e 0x1c540b74c278ea6 0x1c5c0bb86ae9853))) (q (q (w 0x30b600b829e9857 0x30be27d84f70ec1 0x30c602d80170d19 0x20a2619c0d50c7d) (w 0x5c40d4c35802e 0xa7e2aa829e9037 0x30ca479c55111e5 0xd142ec4c3381be)) (q (w 0x30e601a871c986f 0x30ee2a8854d0dad 0x30f604e80930c31 0x30fe0bb8539095d) (w 0x3106109853504a9 0x250a621c0910805 0x250a622c0170a6a 0x37c3164943802e)))))) (q (q (q (q (q (w 0x2543584c4781b2 0x17e261ecc3d0c1e 0x5ba624c12f0266 0x1d440b74c4b8e8a) (w 0x1b0c0bb8766989b 0x2aae1e28aaa989f 0x95a628c4790709 0x5c14e4c53813a)) (q (w 0x31560b88862853b 0x1514257826d10f2 0x1e8c3a7856f0ae2 0xc1c28f84a90e96) (w 0x155428887110e46 0x150a257c5510e9a 0x1d2c3d1874f0ade 0x2a8c204851f0952))) (q (q (w 0x157425783c5088a 0x155c39985510e9a 0x1f403c8aaa895f 0x1ccc1e2851b0e8a) (w 0x12bc2a8874d0aae 0x1c4418384aa9547 0x1ccc2b7857106a2 0x1d2c2aa87490aae)) (q (w 0x15443a68517090e 0x1d3c5518723095e 0x69c15d82989547 0x117c06884dd0c82) (w 0x2a8c22084490ac2 0x1d242ab87330aea 0x146c10786e70aaa 0xf2c25785510e9a)))) (q (q (q (w 0x155c39985510e9a 0xa6411586ce8533 0x12be03f8b2c8883 0x2a8e34c81fb05c5) (w 0x146428d8493095e 0x1b9c2ba84a90882 0x157c15a88790e96 0x2a8a220c2990d9e)) (q (w 0x15343a484db0372 0x158c220874d092a 0x1b3c2ba84a9056a 0x21e43a586e70532) (w 0x151428284ac8883 0xab2257c56f0ae2 0x15bc2ba81a712de 0x110443c82990d9e))) (q (q (w 0x5dc0ee86b502ee 0x1b9c2b8857503f6 0x171a282c6b50e96 0x3cc287496f841e) (w 0x154c2a687330e9a 0x141434c8c050e92 0x110614c86cf0882 0x1ccc3a683cb13ad)) (q (w 0x13242a9854d0926 0x9940ca8c4a8a0b 0x1dc16182c704d6 0x1d240dc8b2d0b3e) (w 0x27ba282c2250a0a 0x239430e49ef836e 0x198a551c26d0502 0x18740558bd50262))))) (q (q (q (q (w 0x1a64472826518af 0x894254874b0a0a 0x1d3c37384411546 0x315a62cc2990d9e) (w 0x31644d68b010142 0x110428286991546 0x12a43a786e70e96 0x275a14cc2990d9e)) (q (w 0x2a841e582b309ae 0x6dc3fd444181e6 0x2a8e0bb85728a0b 0x315e2e9848f0959) (w 0x9d462cc13105c9 0x8a408a826498b7 0x45603c811498bb 0x235a62fc0430e21))) (q (q (w 0xa8a630c4fd0086 0xb841514c6385aa 0x319e00b858298cb 0xa72634c0190b05) (w 0x1de43784c6b81aa 0x13dc38c47799306 0x66c105498389fa 0x1940ce820a98db)) (q (w 0x89c28d406580d2 0x82e040894880d3 0x252618384f90705 0x10d24d1c1691345) (w 0x9f41714c6f8aae 0xb3a638c57b056e 0x6ec0ee816302e2 0x15ec24888b1034e)))) (q (q (q (w 0x1212639c1d50aee 0x1c8c63ac01914de 0x31e601682da98ef 0x31ee09c89b30cbd) (w 0x282c32f4c7d824e 0x21b417381270272 0x31fe39182e304da 0x52c32f8a270be9)) (q (w 0x2c42640c1270272 0x1b2a588c5510572 0x1b2a641cb1111ca 0x9fc13e8b11180a) (w 0xad46348c8105d2 0x19f4392872318fe 0x13b439584a90ff2 0x1c8a588c7310e5a))) (q (q (w 0xb9c436812718f6 0x31ee58884a905c6 0x38c642c919023d 0xa044728618990f) (w 0x322e136886d1913 0x13b425487f918d1 0x1c5404c8d8e5a 0x78412b848f003a)) (q (w 0x1ac40bb84af03ba 0x1be439182e918fa 0x13b425487f90cfa 0x1a54398872d0982) (w 0x1862257cc8d1622 0x21b4140827d1906 0x31ec257826d04fe 0x1cc433e8725191a)))))))) (q (q (q (q (q (q (q (w 0x2a062b1859e895f 0xb92588c1b909b6 0x164c13e8c7b856e 0x1b2c2a8848f0ba6) (w 0x32343918c811622 0x7ec0ff82030d2a 0x121c33e8725095e 0x12be396872b0e62)) (q (w 0x1b8a63ec4a901f1 0x2c4434a44af895e 0x1b2c37182d31623 0x121c39584af002e) (w 0x1fd403d89d6895f 0x148451285d69907 0x15242a28415046e 0x13cc63e452185ca))) (q (q (w 0x18f22ebc019095e 0x4e40a1865f190e 0xb8c17482b5024e 0x9b4641886c98fb) (w 0x1a5464085209907 0x1b2c6418c7d03f6 0x1c8c37185d70aaa 0x121c33e87250982)) (q (w 0x1cbc39884a90ff2 0x1b2a2ebc4af0912 0x222c32f4c8d98fa 0x18640938139191f) (w 0x1cb2648cbd905ca 0x157c40945d78bae 0x318c5e18a0d1927 0x175c37180170d96)))) (q (q (q (w 0x121c25784890e5e 0x12be00e81b08913 0x6142ebc28b16d5 0x77425781e0992b) (w 0xe5620b8394895f 0x77264bcbe70d61 0x323c30c4c998352 0x323e09381490272)) (q (w 0x50c32f8c970c79 0x25140f44c978272 0x49c64b4945859e 0xb3c0b18c20992f) (w 0x240be4c9b830a 0xaba0bec1dd03be 0x251264ec0e7043e 0x210c0c282cf033e))) (q (q (w 0x16bc4eb4945903e 0x68c2eb4c9f8d96 0x32864218185059e 0x328e2448729090e) (w 0x21b43918c8105d1 0x2892653cca3194b 0x122c2e98ca718f6 0x1cb4244867d0e4a)) (q (w 0x328c43687231902 0x31ec2758a8e98f7 0x31ee365872d0032 0x9fc0be81a90b25) (w 0x1c94171827d04ee 0x7ec36587310cfa 0x1cb463d869509e2 0x122424585d30b4a))))) (q (q (q (q (w 0x5c414a81dc994f 0x164c0c682cf18d2 0x174c65382b9056e 0x121c33e87250916) (w 0x7ec36584890e52 0x1cb463d869509e2 0x31ec34a84f1151e 0x122e39680190d96)) (q (w 0x322c2458c7d0e45 0x2c42547c48b0e62 0x121c3958a8f03f6 0x1c82547c48b0e5a) (w 0x15342a9872f16c2 0x2c4627580190b06 0x121c245872d151e 0xae415b8b488917))) (q (q (w 0x2a3e0fd82e70ffa 0x1a5433e87250d96 0x174c396881f1946 0x325c2448529091a) (w 0x1c8c398848b0a5e 0x123464182e8891b 0x1cbc34a81fb192e 0x207c29785291946)) (q (w 0x1c8c39687310916 0x2204167448b890e 0x9c42c9448d896e 0x10c32f427184f2) (w 0x122e24586e29103 0x2f0c1698c9b0d29 0x1ca424387270dc6 0x122c00b86cb0912)))) (q (q (q (w 0x122e1368c548913 0x1fe424482e9095a 0x1c8c64087310982 0x1b8c650872909da) (w 0x32225a4c6e3194a 0xb41e14b6184da 0x5dc167872898ab 0x6ec0ee816302e2)) (q (w 0x58e34a84db034e 0x197a63dcc7f0dc5 0x2440528c7f821a 0x9b414082690c32) (w 0xa540ee81710ffa 0x1cc400c84f1052e 0x320e3918249192e 0x1cc43918b6118f9))) (q (q (w 0x2d8634a8c830d96 0xefc3948af10601 0x171c28b817102ee 0x13942ad87210e5e) (w 0x58c2ab85510522 0x1cc434a87270d96 0x2d84358886d18fa 0x13c4371858318f6)) (q (w 0x1c8c00c8b490d2a 0x1864052865e82c7 0x244390828113ce 0xc0413483bf05d2) (w 0x60c25b8af10346 0x146428b821d0b36 0x31cc27284e70ab6 0x1fe440f87270d96)))))) (q (q (q (q (q (w 0x1cbc391852f192e 0x166a1dfc7310a52 0x28342af85051842 0x1cbc1df87270442) (w 0x58c40f87f90a52 0x2d2434a86e30e56 0x2444dc41638e62 0x197c0ee810d02e2)) (q (w 0xab440980d1034e 0x2834113855f055e 0x15542a686cb0e5e 0x16840be43bf8032) (w 0x5c4167818d0b16 0x133463881dd09c6 0x327c29584f1035e 0x160c3fc85290e5e))) (q (q (w 0x1c941248c97077e 0x1a5427884890cfa 0x132439887230032 0x1c8c2aa8c8c831b) (w 0x13364cf8728877f 0x21b440f83bf0b05 0x1a5427886e3031a 0x58e0b180191692)) (q (w 0x89458080771659 0xba413685d6831b 0x138e050826a877f 0x6143918c81077d) (w 0x6321dfc4ed0e52 0x2734386418d830a 0x5e22ebc393072e 0xb9c13e827f0572)))) (q (q (q (w 0x12ac256801105d2 0x1cbc24887290982 0x122433e87250aa2 0x27720bcc6951902) (w 0x12b41638171183e 0x1ca424a84c10ff6 0x5e436581b9031a 0x6439187310b06)) (q (w 0x1cac2448249077e 0xad417141798d2a 0x5e46528694877f 0x13320bcc6e302c6) (w 0x21c43ef44cd8922 0xc4c4ec8b0100f6 0x1c9c1cb85d70e1a 0x9b44724813892a))) (q (q (w 0x204c63b82e913b3 0x15442a786cb0e42 0x92464b872b0e5e 0x29444048138e46) (w 0x105c0ef82690616 0x121414a826d0b7a 0x31dc17382e9151e 0x1c942ab87210bae)) (q (w 0x1cc400c84f10cfa 0xc0c3918249192e 0x27741368bd48617 0x440b8830b0d96) (w 0x1ca426084ab095a 0x92464b88130922 0x1cc4391872b0912 0x4627880190b06))))) (q (q (q (q (w 0x1c8c39785511919 0x44358886d099a 0x13c400c87310b06 0x58c371848902f2) (w 0x124439740118e56 0x5e639887f90a52 0x460b1872b0022 0x2772145c1850515)) (q (w 0x124c24b8185154e 0x1c8c3718c8f02c6 0x31dc4ec8c7c8617 0x1b2c266c723191e) (w 0xb41c745bd8aaa 0x175e0b884b303c2 0x27a406880f118fd 0x1c342eb89b90122))) (q (q (w 0x1a542de8393072e 0x124c24b82270616 0x154c39081630992 0x160c2aa86cb191e) (w 0x1b8c00884eb0032 0xf2c4af430b8e46 0x323c18585ac8b7b 0x1c8c2c185550d96)) (q (w 0x4427586e30032 0xba429f84848617 0x1c8c398852f192e 0x12c3e545798af2) (w 0xe5c38685ad830a 0x28fa409c3a50bea 0x6bc41484cf005a 0xe5c38688130d2a)))) (q (q (q (w 0x15e41c98723103e 0x13ac26484890d96 0x133440f45798ade 0xe340d38928899b) (w 0x204e0c2804b03de 0x175c4dc807713d1 0x1c342fa88130d2a 0x13341c98397074a)) (q (w 0x15e4391881f044e 0x125c249830b0ade 0x122400884c909d6 0x1ef2008c1630dc6) (w 0xd4c39741638966 0x1b2c2cd81631286 0x6e40da86b110da 0x7ac0b881850302))) (q (q (w 0x1ca4386804b03da 0x1a540f884ed09de 0x4410285f503f6 0x4820b1c72b0dc6) (w 0x2f74256430b808e 0x162c2d084c10956 0x58c634435384fa 0x12b622f8b3c8957)) (q (w 0x1cbc17282bb0c7a 0x21b42ab85510e42 0x1c8c6408ca10956 0x4437181fb0d2a) (w 0x640b18b3a8957 0xd4c2608520899b 0x7fe10181fb03fe 0x13340ff82770a41))))))) (q (q (q (q (q (q (w 0x12ac0ffc7290982 0x1cc4244867d0e4a 0x1a543918c8102c6 0xd4e371801103f6) (w 0x7fc2488ab10e5d 0x122433e872506a6 0x640b187310e56 0x7ec34a87231902)) (q (w 0x32420b1c6e30022 0xb0c2cd817f10da 0x167c0f482b5058e 0x1c8c0b186cb0372) (w 0x7ec34a81f10e62 0x58e39586e30022 0x207c3fc81791941 0x7ec34a872b02c6))) (q (q (w 0x2aa40b1c6e30022 0x13ac63441798032 0xd4e0b1855503ff 0x58c1a98b110d95) (w 0x3cc57785bc8913 0x154c390822b0796 0x125c1a986cb02f2 0x5e60b184c90912)) (q (w 0x440fd89450d29 0x5e40b184c90dc6 0xd4e0bc87f9051e 0x6fc11484e31345) (w 0x207c0c281e910c6 0xa3c1a984970926 0x440fd869503e2 0x5e40b184c90dc6)))) (q (q (q (w 0x207c65087f8837f 0x1dc2af82ae86a7 0x207c0c28b01022a 0xd4c24b84930456) (w 0x13240bc81bf0d96 0x440fd869502c6 0x12445cc40118dc6 0x5e60d3890c82c7)) (q (w 0x2dd2008c0110e59 0x2ac13581bf83ce 0xd4c07682b286a7 0x318c5e180170d96) (w 0x4437182d30d2a 0x5c3658bc3044a 0x135c22440118022 0x122600b82e486a7))) (q (q (w 0x1a7a255c34d09b9 0xb40f644cd813e 0x148604c858489c7 0x302a2bcc5c50865) (w 0x5c47945a1873a 0x175e2aa872a8b8b 0xebe3c383af0719 0x250a33ec5510e5d)) (q (w 0xa6a0ecc1d90aee 0x10c0f1429b802e 0x204e0bb85c68f7b 0x163a138c27118ad) (w 0x197a414c03d006e 0x5c59d486d987a 0x23ce294872e9103 0x319a486c01701f1))))) (q (q (q (q (w 0x68c52b49298aaa 0x25162488ad89287 0x2c52422c2b51089 0x112c22e49d98812) (w 0x295e00b87d6947f 0x2a3e11d823f04c5 0x2c1a553c04305b5 0x5fc4314aa98452)) (q (w 0x2b6601a8bd09563 0x1d8219bc337018d 0xb92577c7c911ba 0x9dc3194b0784ee) (w 0x14b429987729623 0x85e4f982169677 0x24b24f9c1f91269 0xbbc1fb4b498122))) (q (q (w 0x57410b4b6185d6 0x9cc10082e8842f 0x19b41978c188403 0x117435f432f917a) (w 0x2f7622e87689787 0x29ca605c3070f39 0x5c43f84a738a76 0x308602188049833)) (q (w 0x196402d89570221 0x31ce275873c98af 0x1c6a63bc02d1009 0x180263dc4f509d6) (w 0x20be41785f3072e 0x12041d2840f0ee1 0x14dc35d4c7d8906 0x81c0f54c7f8a76)))) (q (q (q (w 0x320e58a86be9903 0x1b825e3cbc70ca9 0x2ca43074c89962a 0x261c3094b29923e) (w 0x25c304491f923e 0x18324c3c3e5187a 0x7b2645c61305a6 0x1aaa646c20902fe)) (q (w 0x12aa647c6590b96 0xfa421944ab89ca 0x153c2a9876a87d3 0x2c6e58d84d89923) (w 0x325e16382c31895 0xf3c1ae803d1791 0xc9c219843516d2 0x35c22884830902))) (q (q (w 0x11445eb43cf8a9e 0x326e13b87fc9793 0xfa624083e90219 0x1204086842907e5) (w 0x327e46a875a8853 0x78a651c5530e91 0x153438e4ca5805a 0x1d6c0b74ca78e32)) (q (w 0x32ae40286be9953 0x32b64ab88050d55 0x32be38785530e31 0x1c6a56cc1f915b1) (w 0x17aa658c4fd09e2 0x1962659c60504ee 0x135456f4cad995a 0x32d62a6876e95bf)))))) (q (q (q (q (q (w 0x32de37080350bdd 0x2df265cc54d0ea5 0x29d43354cbb85ca 0x192c06b873c997b) (w 0x1d541e7876e997f 0x1c1c336873d0d0a 0x114c2db4cc18c96 0x155c1f44cc388aa)) (q (w 0xc1c5bb4cc581be 0x331e4e4863a96ef 0xb6a664c18310c5 0x2b0431f4ccb8062) (w 0x127c24e85429583 0x5c41368268893b 0x193a666c1e105d2 0x1b92667c6330a5e))) (q (q (w 0x4e42e54cd185b6 0x1c8404e86b299a7 0x2f460d38bd099ab 0x335e09c82d505d1) (w 0x113c241835d0869 0x1cec2a6873e86bb 0x8c0824c919922 0x1e4c24888e8820b)) (q (w 0x336e06f86a899b3 0x1c7266ec0250201 0xb340824cdf8aa2 0x22c1658102820b) (w 0x2486490876c99c3 0x3182126c24d18c1 0x14a438e4ce3989e 0x2c0e1428b0299cb)))) (q (q (q (w 0x2da2673cabd055d 0x28043a34ce98256 0x33b62a6866e99d7 0x17960a1814b0bc9) (w 0x23ce59d88f30e61 0x33be13b840f0a91 0x33c63b485530e79 0x2c72605c53b1815)) (q (w 0x193a679c2c50582 0x9dc38f4b119622 0x9dc5fd4cf58d5e 0x14e43584b45968a) (w 0x1172358cc7f0e52 0xb2c4b34cf788a2 0x14cc3b24cf9859a 0x19a246fc8df0e52))) (q (q (w 0x18ea67dc6710a56 0x65c0c44cfd8286 0xc042728b1a99ff 0x340645585829637) (w 0xfd2681c92d0dc9 0xc1629b83f3060a 0x297a682c12d0c6d 0x114431b4a5f835e)) (q (w 0x34262a886c49a0f 0x1952685c1c702dd 0x1aea686c66f0a6a 0x309a687c5350a62) (w 0x1daa688c9670aaa 0x344e61d86db0aaa 0x3456397854d0e55 0x1c6268bc8210b05))))) (q (q (q (q (w 0x1db268cc6c90aaa 0x1aca68dc6dd035e 0x1db268ec7410a5e 0x195a68fc6dd0aaa) (w 0x1d02690c66b0aaa 0x1af2691c76d0aa6 0x1da2692c6a90aaa 0x195a693c6d9035e)) (q (w 0x1b62694c6c90086 0x1544337497592ea 0x34b609689f09a57 0x34be32b85570cc1) (w 0x34c6354852f0db9 0x1bc2699c52d0e3d 0x1b6a69ac6270292 0x184a69bc54f0aae))) (q (q (w 0x1cfa69cc1390266 0x34ee69b86cd0aa2 0x34f609c81490c11 0x34fe30d85570c21) (w 0x1afc6a0c52f0ee1 0x186c2a786289a87 0x1acc2ab86a89a8b 0x104404a84289a8f)) (q (w 0x35261658b7c8853 0x352e29680950c55 0x1d8a6a6c75702dd 0x10c55b4d4f860e) (w 0x185c20c871e9aa3 0x33b6676866a9aa7 0x5ba5a3c553168d 0x106436e4d558e6e)))) (q (q (q (w 0x17ee2fd816e9aaf 0x166a6abcd570c21 0x117439e4d598a5a 0x354c1cb87aa9ab7) (w 0x18226aec4810906 0x178a09bc137028e 0x4de09b85e70266 0x1c822f3cd330e19)) (q (w 0x18f2390c7410a5a 0x1dc2699c64f0a5a 0x192a6afc72d0a5a 0xac26b0c627027a) (w 0x11743784d6381c6 0x359e1a889769acb 0x35a63b485550db1 0x1d826a8c1331aa1))) (q (q (w 0x101a6b5c6d50aaa 0x4cc4f34d6d8966 0x35c652484049adf 0x27e418b88090a2a) (w 0x14ac36e4d738952 0xbec2114d758daa 0x14a4295876485f7 0x35e629887729aef)) (q (w 0x35c618b88091ae1 0xc5c4048a491681 0x12a46b848098952 0x35dc6bc87669683) (w 0x12d625184b49ae3 0x1dc26bccd710b05 0x339438f4d7b8a52 0x35f6298876299cb))))))))) (q (q (q (q (q (q (q (q (w 0x1b2a6bfc3170809 0x6bc61645d78bae 0x1b242ab870e9b03 0x142628486d89b07) (w 0x100c203832d0845 0x1b745bc86d49b0b 0x2a6e18a8a9a96f3 0x276a6c3ca010cd1)) (q (w 0x279c31f49db8142 0x19140b74d8993e2 0x3636299865e9b17 0x1cb26c7c52b0ea1) (w 0x1cb26c8c6270822 0x1b2a6c9c7630a6e 0x18426cac6110822 0x14ac3b64b7996f2))) (q (q (w 0x366607785e89b2f 0x2ff261ccc390c05 0x7543bc4bfd8162 0x32761608c9c8ef3) (w 0x33e24c3c249130d 0x5c1504cf98592 0xa7e00b829e8543 0x2aca23ac4751291)) (q (w 0x119c5db494988e2 0x13360a684cc9567 0x27b2236c46d1a59 0x1e43d849ed8aa6) (w 0x2ede29d8c528f63 0x316a478c52d11e1 0x11ac1ca4c5385a2 0x11061158440872b)))) (q (q (q (w 0x802235c2d30f31 0x14bc677420185a2 0x302e27c8c0a8f33 0x15ca5f1c23f17c5) (w 0x155440d45738a5e 0x27ce16989f29037 0x326a5bbc4f916ed 0x154c52f4c5b85ba)) (q (w 0x326e27e81de94bf 0x225a677c2d11269 0x11a463e447988f2 0x1666233859888d3) (w 0xe1244bc52b0a91 0x11dc53f4c7d88e2 0xc16237830488ef 0xf3a11ac49d0469))) (q (q (w 0x124428b43cf88ce 0x11be16f8bb688cf 0x2d1a53fc0171881 0x14dc5bb447188e2) (w 0x297e00b8a5e8a6f 0x290a5a3c0171795 0xb8423c4a4385aa 0x2ede0968b6896ef)) (q (w 0x5ba1e7c12d079d 0x14b430241cd839a 0x35645fd45f58bea 0x306e60d86689797) (w 0x3106301854f0bed 0x180c696c5510bd9 0x366e2a886109ab3 0x15543084d9d8c52))))) (q (q (q (q (w 0x155c2fb4d9f8c4a 0x7f42ff4da18bda 0x1b2a0fec1af1a4e 0x4a432549a7934e) (w 0xe6c23a4da38cda 0x369e03d851c9b4b 0x1be26d2c0351b49 0x104c3124b6196c2)) (q (w 0x5fc44e4da98e56 0x17b44e086ce913b 0x1b3a6d5c0170db2 0x1c6a365c6cb081e) (w 0x1dfe3bf876309f2 0x1c426d6c40f1259 0x2ff26d7c74709f2 0x2c543644db1844a))) (q (q (w 0x36d63ec87469b67 0xc02404c8091681 0x102455f4ae795ce 0x36de27a8716957f) (w 0x36e636a85570e71 0x36ee36c84ed0da9 0x36f63a584ed0e8d 0x312a14dc1a70535)) (q (w 0x36fe2cd8bfb081e 0x32a2695cd2b0cad 0x1d324b3c9670aa2 0x17f26e0c6cf0aa2) (w 0x13b431187470f06 0x370e2a886d88f07 0x1d2a5fbc4ed17ed 0x37163b8872d081e)))) (q (q (q (w 0x1dcc6e3c5510db9 0x103c33e86ca9b93 0x1b7233ecdc11b92 0x15546d446cb8d96) (w 0x177a6d4c9a71a3e 0x15543a44dcb84da 0x1d026e7c6cf1b9b 0x14ac3a74dd19556)) (q (w 0x83c4b64dd38e8e 0x375606c847092db 0x22ca6ebc0351935 0x121c3ea4dd9844a) (w 0x377618185949bb7 0x1d9a6efc0911b11 0x22ca6f0c77109da 0x13b43d54de38452))) (q (q (w 0xf746c24de58f4a 0x28dc11480af0a36 0x2bc44c4de78792 0x1d9c27680f89bd3) (w 0x37ae1408bd481f3 0x37b669c8d3d0cb1 0x17ba6f7ca1f12bd 0x1ec6f74df1828e)) (q (w 0x37b407685e89bdf 0x5243084df3824e 0x1e7c4dc4df58d8a 0xa042ef4df7844e) (w 0x37ee0a785e89bf3 0xc76025831d071d 0x37f611280af135d 0x1bc416a8bc10545)))))) (q (q (q (q (q (w 0x26b45804dff8176 0x222a700c0a111ca 0x25c41574e0382a2 0x19b40718be09c0b) (w 0x381e0a181390c96 0x281a704c1271115 0x2041354a07808e 0x383650f87de9c17)) (q (w 0x2c02707ca07105d 0x2ac3cfc2250f3e 0x98a709c8cb1c23 0xacc5b3817f1b96) (w 0x385603c80771846 0x385e132826d112d 0x184c2608e15044a 0x5fc6e582609c2b))) (q (q (w 0xacc6118b669b97 0x1b94350863696cf 0x2d9c06880f301ce 0x385670a86ec9c33) (w 0x984371817f1c31 0x2ec05082251bb2 0x2ec4724e159c2a 0x385420c86131c33)) (q (w 0x11c0ab4e158de6 0x49408f82c91c37 0x89405580ed055e 0x387405d8bc09c3b) (w 0x37ca70fc2d50546 0x157c08a4df39c12 0x14940344e098f62 0x372c5b3828d00fe)))) (q (q (q (w 0x1bb43098e090fea 0x205a3fac2271c3e 0x385411387f50176 0x2de23face131c3e) (w 0x2de600b86110502 0x2de40528a071b55 0x1b1416a82a30f12 0x2ef23c4c0170fea)) (q (w 0x10246ab86cb0176 0x2de616a82a3002e 0x50c5f080e10c69 0x2de43c481271bea) (w 0x1fd436282d50546 0x37fc70e4789802e 0xb4c16a86a30546 0x1e243fac6f10db2))) (q (q (w 0x154c3724789802e 0x1b844bd86e496f3 0x27a43718d510852 0x894057807700f6) (w 0x1bb429580ab0cb2 0x4925dec05b0c26 0x36ae0768d518092 0xabc1a8894b15e5)) (q (w 0x10a437280f313d2 0x2bd43708dab0cb2 0x12541128dfd0dc6 0x27042f78bbd1bee) (w 0x184c20c86ed0a56 0x3b41648c84977b 0x4f46f686371b57 0x2ef63098bbd024e))))) (q (q (q (q (w 0x2ef26e5c2c9182d 0x38125dec7891c02 0x16c5de81fb044a 0xf3c3144dff8f12) (w 0x185430486070c36 0x37dc6f5861f0c16 0x1dc07980e701da 0x2ef43c4805b1bfe)) (q (w 0x37b46d58606879f 0xf3c09381430292 0x2f4415943cf977a 0x30440bc82628c17) (w 0x2f5413681fb044a 0x16c0fd897100b6 0x5e63c48bbd0f26 0x98e38e854f0e1d))) (q (q (w 0x18b230fccb90eb5 0x49c1e78be11b96 0x2ef40bc81390286 0x3b4073862c879f) (w 0x5e40a18139079e 0x38043134179977a 0x1e2460b82b517b2 0x33021e7c1790de2)) (q (w 0x3cc07380ed1bee 0x1e2402d83cf00ee 0x381c69a43cf82f2 0x5e437883cf024e) (w 0xa0469f8a0082f3 0x1e9c39c43cf97aa 0x14fe29f8bd48f4f 0x337c36449718b06)))) (q (q (q (w 0x30466f88612977b 0x184c44cc0a91131 0x102420784190022 0x330656986f29973) (w 0x28042aa85510dde 0x1f443728cb91912 0x40a644c52b0d8a 0x5456581051a92)) (q (w 0x3fa65cc6eb0026 0xa140b78023059a 0x21465c80c50506 0x1964050812d0c6e) (w 0x49c2f48ded1056 0x1e2437586ed1912 0x42644c1790f26 0x32e6204840f146e))) (q (q (w 0xf3c6d0815117c1 0x280469d8cb91382 0x337e5458d58879f 0x337c02481510c2d) (w 0xe5c055811f024a 0x2704242826d0502 0xf1c5644cdf97aa 0x106465c80111b3a)) (q (w 0xf3c66f8409081e 0x54c06243cf9402 0x155c5604cdf810a 0x99c67f8cdf12ca) (w 0x368469f82290142 0x2b4c6cf49659a76 0x344a560c6171b3a 0x1fa63f484951ace))))))) (q (q (q (q (q (q (w 0x288419f80bd00d5 0x20c00a81890332 0xf2c08b8267063e 0x1c744e28aab0452) (w 0x17cc2aa85510e32 0x1fa402a86c90e2a 0xe5c4b28ac10142 0x121413682810726)) (q (w 0x28040fd8bd51382 0x34ea08bc05b079e 0x103c0088de9146e 0x45e50081170812) (w 0x2bc6f382291069 0x1b543e887c71aee 0x102451b41898e72 0x160c59987c71aee))) (q (q (w 0x62639c81890c8e 0x287c22283cb1af1 0x1e9444c80108333 0x6240cc8409081e) (w 0x111465c8a1e8313 0x154439c87650796 0x45c36a81890aae 0x1e2464481790f26)) (q (w 0x40c165816e822f 0x4c00a8acb020a 0x17a46974189810a 0x6642568d2a8333) (w 0x18b46c381998bd2 0x49c0a181390bd2 0x1e243c98c89022e 0x100c008411782f2)))) (q (q (q (w 0x10ca133c409081e 0x341432c431f9522 0x1f403b89ae867f 0x331c3644117822e) (w 0x1f461e588fe879f 0x1cf43b787e98452 0x280441ac5570aa2 0x3843ff48998db2)) (q (w 0xaec2a548ff81de 0x1cf44b2c0e90c96 0x1f403b8a010aae 0x1bc43c487931132) (w 0x45c3b181790db2 0x192c5f3866c82f3 0x226609381430272 0x45e08b86f102f2))) (q (q (w 0x146a0bccdf91a7d 0x2bc5804a1f8776 0x5fc2c187c71443 0x305c61182c702de) (w 0x2a465008751044a 0x20a486c90d0da9 0x28dc6f18de7017e 0x160c6bb82290792)) (q (w 0x2a44500890d015e 0xaca486c1170f12 0x2b060dc8a91844a 0x12c2c383510f4d) (w 0x28405587830cd2 0x13b43bf8aef0122 0x1e9e11489fa8f07 0x1dfc3e483b11186))))) (q (q (q (q (w 0x2e465c8858695a7 0x2b4c5c8802d0b99 0x13b43bf873901be 0x24dc0258bf695a7) (w 0x229c3348ad306a2 0x1bb43bf80110f06 0x2b046dd84ed0ea2 0x1404174478395de)) (q (w 0x28143df4501890a 0x99431184950416 0x140413682811bc6 0x1dfc5778783015e) (w 0x188e27687510dda 0x236c24a8b231635 0x37940088783946e 0x1d443118409081e))) (q (q (w 0x2434577877f09da 0x136a311c1170f12 0x5ba486c5190ab6 0x129c5808ad382fe) (w 0x2c6e4eb8a0d00f6 0x2fde377854d0de5 0x103c1128def13bd 0x345430f816f02fe)) (q (w 0x124c1638b1b1922 0x8945608c171846 0x155c37249df8ade 0x2840bc4c898d8a) (w 0x34ec1148c891c2e 0x1bca0bcc40f0982 0x32e636285510fd2 0x331e2498aa91a25)))) (q (q (q (w 0x35624f1c08113c5 0x161c225804b0fee 0x1b223fbc35115e6 0x2c545de4cff8aa2) (w 0x278c3e887f78fee 0x442078179198e 0x187a0bcc4c113be 0xb1c0bf816f1636)) (q (w 0x305c5808c230926 0x1f4605782251582 0x8a41e489fb1335 0x277e0578d3b0f1a) (w 0x331c22483511335 0x2bc3e889df078e 0x153458d876493bf 0x308c2498761058e))) (q (q (w 0x278e1128ac1182e 0x36e42a887e90ec9 0x277c0bc89e30daa 0x1b920bcc1170c46) (w 0x132424946239a0e 0x13244fd47e993f6 0x2e4418e88c313bf 0xe4c3dd87170096)) (q (w 0x34439c848515ea 0x1fc03b826700fa 0x45c3ec872902f2 0x38343bf431d8f12) (w 0xc743ddc58315de 0x1fc03b82670ff2 0x160a18ec78902f2 0x1fa428e45018a02)))))) (q (q (q (q (q (w 0x9b42808d770fd3 0x1bb418e88b31336 0x1dc03f82670fb2 0xc760bc878900fa) (w 0x5bc0bf8b8f04c1 0x136c16182c7094a 0x125464881b90b3e 0x6e42af859e9187)) (q (w 0x230c4eb80690926 0x1fc03b807d01e6 0x9ac6ed851c9187 0x344c3fb8d3a93c7) (w 0x1f7c2b084d88fef 0x344c3fb899b06a2 0x13044f184951a76 0x1fde133856f0ae2))) (q (q (w 0x36e407488c50a95 0x1fc46187f70dda 0x5e418e807d00ee 0x18b20bcc1170f12) (w 0xc7619f81430272 0xcfe37081390cb9 0x19a23fbc45f0889 0x1f6457ac6ed0272)) (q (w 0x32419d80c48fb3 0x14ac3c487d68193 0x50c5f386468677 0x5e4093833b0dda) (w 0x2ef6073831c8677 0x5e43c4833b0fb1 0x36e426089e28677 0x1fc07787d99a76)))) (q (q (q (w 0x37cc2f4807d00ee 0x278e2b78571024e 0x66409c8cb91911 0x66618e81271b96) (w 0x1f6265cc1391911 0x1f403b807f01d2 0x278c18e8199177a 0x5e419d85710ade)) (q (w 0x10245708dc482f3 0x1dfc38d882f090a 0x2ac09288a7008e 0x12020ccc179022e) (w 0x1dc03f88ff04ce 0x1b642ab873c8677 0x5e419d81988fb3 0x189c05082608333))) (q (q (w 0x3534136828102fe 0xad416182c71486 0x1bc408b8c17044a 0x1212130c1790cda) (w 0x170c2c8802f074e 0x225c26185b30b6e 0xa042e689e7000e 0x189c240844d089e)) (q (w 0x1d5438386850de2 0xcee36c873d09f2 0xec41da87a70edd 0x2e42261c77f0f92) (w 0x1dfc39684c318f2 0x2c8c18044c381be 0x27ea3d3c8db0f7e 0x281424a82290792))))) (q (q (q (q (w 0x1cf419d84c30f4e 0x66433687630eae 0x1dfc3e481790db2 0xd44530433b95de) (w 0x2804577877f0676 0x5e43b1819904c2 0x1e0c6e241998f12 0x1dfc0cc84090f56)) (q (w 0x1d5c3c48a0115de 0x32d20ccc1790ec6 0xb1c24987691636 0x98660b8ac10586) (w 0x66413088350db1 0x37120ccc179022e 0x1202130c4090806 0x130e07380f30ffe))) (q (q (w 0x984261833b0b05 0x14ac0cc807700fe 0x1eec0bc87890ec6 0x1e2403b807f04c2) (w 0x6640bc87630a56 0x1f403b896484c3 0x230c36c85570e7a 0x45c3c4819904c2)) (q (w 0x1bc444c81790de2 0xb4c3eb411782f2 0x26ba0bcc6f50d4e 0x1fe46b880af0452) (w 0x45c3b3877102f2 0x1c7c023880282f3 0x2ec453812514de 0x19c46d88bc10156)))) (q (q (q (w 0x6cc569419985aa 0x376459b89b9120e 0x160c3fc8d71015e 0x13b437a875f0332) (w 0x5e408b87710ece 0x10245848a0e8333 0xae42c942618902 0x5c07c87708677)) (q (w 0x3e608b81990dba 0x10ce2408abf0865 0x5fc12080bf0519 0x378c51b826b0106) (w 0x35e405782290792 0x66436e801701f2 0x1dc43b384ed02f2 0x29bc50c40bf822e))) (q (q (w 0x2b046e58e010c9e 0x1d0469185570dba 0x5e61a8858681f3 0x2c6a0cccaed0d4d) (w 0x1db42a687730586 0x7240cc8ac10926 0x305c11282b50566 0x1dc437a80bf0aea)) (q (w 0x117438f4199822e 0x1114224844b06a2 0x66468f8dc90796 0x2fc08b877101f2) (w 0x6663e88dfc81f3 0x1b746e485571ba1 0x2fc07c80af0332 0x1b7205fc1170ebe)))))))) (q (q (q (q (q (q (q (w 0x1d9c27687f918ce 0x10cc058867081f3 0xfa4398419984c2 0x1d0416a84510332) (w 0x39c07986710c9e 0x45c06886f501da 0x1fa46b84199817e 0x1dc407c899b14ae)) (q (w 0x1fc03b807d0ece 0x45c0cc86dd017e 0x18ac4618e0081f3 0x15bc2ba87310852) (w 0x1d0405f80ed0ce2 0x37f20ccc11701f2 0x2fc07c81991186 0x1bd20ccc0bf01e6))) (q (q (w 0x3a432782bb0a96 0x155c3a0807d00ee 0x3e42ba81990dba 0x2fe08b86f5017e) (w 0x4e43278be70ce1 0x1bd405f81270286 0x5345f040bf822e 0x5740af850c81f3)) (q (w 0x1bb427986ee822f 0x98606f8a0e8333 0x32a1f4c08114a9 0x30b2065c32d0662) (w 0x2e8c37043318576 0x130e6db87608867 0x160e312854d0c51 0x1e0e3b2854d0ec1)))) (q (q (q (w 0x130c27984f90e31 0x1f403f851c8987 0x52c0a485e28f13 0x1e9e09c8b7c8bc7) (w 0x17ba3ddccb91a5d 0x17962f286370282 0x1f4633381390dd5 0x27323f4c0af1555)) (q (w 0x11aa401c35111a6 0x4c430b48358502 0x7bc0cd8b54912f 0x3c441b489983da) (w 0x148e2918a1e9187 0x8a4469c3c90a39 0x259611289e891ff 0x49c5ea49e381e6))) (q (q (w 0x12d625a8a48941f 0x29fa50cc9431991 0x261c4364a1f8122 0x261e04889f890db) (w 0xaca521c0f11909 0x29c5034a499066 0x1afc409876294ab 0x258605689609027)) (q (w 0xba2400c3cb1001 0x26ac3ba4a579652 0x2b4e0b88c449357 0x1362570c7570601) (w 0x1af258dc4a1094a 0x247c3554b238a5e 0x31ec2778768923f 0x2e4667786dc96ab))))) (q (q (q (q (w 0x100a5d1c0191b11 0x32f432e4bc19bbe 0x645284cb58cc2 0x1c7c295871694a3) (w 0x186c53d8ba69973 0x2c45f24cbd8dca 0x340600c8d00998f 0x4dc30e8c490cc5)) (q (w 0xcfe19f8710826f 0x31263a481390ddd 0x17ca682c1390dc9 0x341e38886e10296) (w 0x35262fb814b0dc9 0x19aa682cd050cc1 0x4ac31f4d599892 0x4a432c4d778cc2))) (q (q (w 0x181a094c6370c26 0x645354d798262 0x209e41386e494d7 0x361e37781490c49) (w 0x1db26c4c0190901 0x29c4814b239646 0x11726dbc1271bea 0x9ec3d04dd18272)) (q (w 0x376e54986488f43 0x17e25cac0191729 0x178e2f1861d028a 0x377e37084f50ddd) (w 0x1bb26f1cd050e65 0x1d226f2c6e109f2 0x23545734def986e 0x1bd429586ec95cf)))) (q (q (q (w 0x31ec5aa87189be3 0x37e65288cb49be7 0x319a6ffc01714e9 0x24c6b74e018032) (w 0x1d8c29c86be9adf 0x381e00c84829c0b 0x198a6bcc12b1af1 0x14ac3b14def9bde)) (q (w 0x1b8451d86169c1b 0x2186430866a9477 0x2c441b80f70245 0x1c3c1cb873c81ef) (w 0x5c53a8dda9c27 0x279c32e4ddb8032 0x2f043354e158e1e 0x311c6ed84710762))) (q (q (w 0x365c3b044718032 0x22ac0a18cce9783 0x128c44d4d97915a 0x1d226edc4a102ce) (w 0x37543204d879b0e 0x333c67b88ac9bab 0x11744564cf79a86 0x27ac3314e179a86)) (q (w 0xc7470ec7490c82 0x2a4130447188e2 0x319c5ec88670c2e 0x1c7c31d865d0576) (w 0x6400b87110dc2 0xc7c00c8d5c84c3 0x22ec67b8def0032 0xc7e2388c47051e)))))) (q (q (q (q (q (w 0x1b9c320812b0cc5 0xc7c1304471863a 0x11c46f9828f1176 0xc7e6ad873284c3) (w 0x112c23882610e1e 0x1f34201426192c2 0x33ec61b8bc08f9b 0x30de1d887cc9783)) (q (w 0xa3c45d80171bf1 0x2b9c24987cc98cf 0x2b2a67bcc670762 0x2a6e38a8e151536) (w 0x218600c8a5110c1 0x22ec57383b11536 0x112c2318461051e 0x29445e08cb894a3))) (q (q (w 0x1184231844b19ee 0x2b9c1d8886094a3 0x118623084630896 0x374a430cc3718cd) (w 0x218467d8df10272 0x294419f84610926 0x258414788bb0896 0x341422e426184c2)) (q (w 0x98438787330e7a 0x432130c44b12c2 0x38343b8410d8032 0x21405180c688c3) (w 0x29462b08a9890c3 0x5c5288daf19d5 0x155c00c874f04c2 0xdc418784649537)))) (q (q (q (w 0x1222573ca990922 0x2a6c39944898576 0x175617a85d49537 0x3f447c8c6d00d9) (w 0x6405f40fd819a 0x155c6ad8d82817f 0x1dfc05f882118d2 0xa3c00b844b14a2)) (q (w 0x380247cca9b04c2 0xe5c3364bc18aae 0x363c3af4c378cba 0x68600c81a098cf) (w 0x2a4e00c8a930c81 0x31b637281430c7d 0x1dfc66388211782 0x23e418e8a510baa))) (q (q (w 0x1f42663ca9b04c2 0x345a675cacb12c2 0x29443bf8557017e 0x6413080171536) (w 0x20ec07e80c699ef 0x29c00a8a27017e 0x33dc4138d491a0a 0x2a6c6638ceb14a2)) (q (w 0x3f647c812704c2 0x1b9a130cdd50e21 0x1b8241dc5e31822 0x365c24048f999fa) (w 0x11c42404a518032 0x1d246ff87109537 0x1b845d386169823 0x1c5453a8752974f))))) (q (q (q (q (w 0x1ccc3df8cbc998f 0x9843a44cbd8e6e 0x50c32542618896 0x120447c8a970de2) (w 0x23e42404ceb8032 0x2ccc3244cf78032 0x202c3784cfd8dde 0x2f840688c6e9017)) (q (w 0x641a28d89024e 0x294467b8cfd1536 0x5c225826119d6 0xf6c2ea84230812) (w 0x98600c855701fa 0xec43e08a110539 0x2a4c3a380d90576 0x1d3c37386410e96))) (q (q (w 0x293c65c47c18aae 0x1f04675846188c2 0x112c2ab826115ce 0x6407e8409002e) (w 0x1ccc520863e84c3 0x102422582610dca 0x326a130c01901fa 0x3de38880f7005a)) (q (w 0x3dc3318131154d 0x22fc61881fb035e 0x3044456852b0e8e 0x1c4414780170e92) (w 0x3de00c874f0c3a 0xcb407b8bb51b69 0x1d2c56587bf0672 0x5c3a2874f0dce)))) (q (q (q (w 0x155c130846301fa 0x2a5c51d40f78032 0x12043df83399a6a 0x1f0600c8409198e) (w 0x644338a4f1a85 0x2846204844b1bce 0x235463383f90969 0x1f0450887bf0942)) (q (w 0x118c07e80170896 0x1f0607b855704c2 0x6420483390901 0x1c5454b87568673) (w 0x118219cc3390f7e 0x10242258423176a 0x319a211c01907b6 0x108c3df84a51532))) (q (q (w 0x155c07b87c10672 0x118c07e80170896 0x9842318cbd04c2 0x1bba07bc0fd0896) (w 0x4ec31640fd94ea 0x4a60948d790c12 0x2e9a130c2d315d9 0x43a19cc7111aa6)) (q (w 0x8ac4f4410f8032 0x11860738b0c8847 0x1b3c09c8db70cad 0x38c47b44638d8a) (w 0x23560d38c9a8f83 0x28b2508c0e70a1d 0x1c6c35786170292 0xaba51dc7110dc2))))))) (q (q (q (q (q (q (w 0x3440874a4f81ce 0x2a4e15a859e94a3 0xd944514a9985ca 0xf6c523437186e2) (w 0x5dc35f43d787ae 0x117436c43db8ec6 0x291a231c463148f 0x18d40a186c90896)) (q (w 0x1192523c0f70d9e 0x291c3624a9b87ae 0x112c2314a4781ee 0x291c07b86cf0d92) (w 0x291e021810e88c7 0xca07ec0fd0dc9 0x10542bc40338032 0x120c240835d064e))) (q (q (w 0x18ec32e80d70032 0x32bc389870f0e3e 0x383c34943278e22 0x23e462d8483014e) (w 0x1b8438f871b0672 0x1d2219cc0190e22 0x112c53a876908ba 0x15e60a187488903)) (q (w 0x12062408a750c92 0x1cf43998397161d 0x6422584810c7e 0x365c70b40fd81fa) (w 0x3f6225833901fa 0xe5c61b89eb0c95 0x38745ee80190906 0x11c418f433988e2)))) (q (q (q (w 0x3f423883270672 0x3f6281844b07ca 0x1ad435581431785 0x112c07e86af0c66) (w 0x19240a186ee81fb 0xb446b286e0863f 0x1504452844b13ea 0x118c07e878f024e)) (q (w 0xc9e5ea871a81fb 0x8c42a3433999ea 0x2445f2840919d6 0x7dc0f9881304ae) (w 0x1d2c13b8177126a 0x208422587710ec6 0x316c22e874e83e7 0x175407b844b03e6))) (q (q (w 0x2f0c35a40f78672 0x1c4207bc33901ee 0x50c3a541f391f2 0x112c07b42318c96) (w 0x49c4ae847081ef 0x11941b8805b01ee 0x3f457385d507ae 0x1bc207bc01908c6)) (q (w 0x1bb437a86ab133e 0x136402d848701ee 0x1dfc232836506e2 0x2084231856107ae) (w 0x642ea80fd15ce 0x21941b88a9a81ef 0x3f457385d501ee 0x316c3a540f788c6))))) (q (q (q (q (w 0x19c219cc74f01fb 0x19521b8c74f0272 0x28421ebc6b50272 0x3dc23184658592) (w 0x18942a9861a81ef 0x175652586b28903 0x204e08f8e1b0249 0x118c2ae83c900d1)) (q (w 0x355c58a40f781ee 0x14bc29a877288c7 0x1b0429486c291f3 0xddc241493591f2) (w 0xdde00c84350032 0x442241c0af04d5 0x641f841118032 0x121600c848487e3))) (q (q (w 0x10d2089c0190225 0x6423f44358032 0xfd600c83f488ff 0xfca1fbc01907ed) (w 0x6421b43f38032 0xe0600c8380886f 0xdfa1c1c0190705 0x641c2437f8032)) (q (w 0x1f4e00c87d2870b 0x27c24cfc0191381 0x6453849c18032 0x27c600c8adc93d7) (w 0x16a440c0191101 0x64007405b8032 0x20c600c8830801f 0x24a2525c0191549)))) (q (q (q (w 0x6452049298032 0x29c600c8c309483 0x3312515c0191455 0x6462b4a758032) (w 0xd7600c835c9537 0x2802214c0190851 0x643eb4a018032 0x2a9600c8b608faf)) (q (w 0x25c2280c0190a01 0x6453049718032 0x6600c8b4c94c3 0x32a256ec0d1086d) (w 0x3540874ae78336 0x30f4436865495db 0x2c3e04b83f490db 0xfda5a6c9490cc1))) (q (q (w 0xd041c04b61860e 0x2f0e0168474974f 0xe0a5eec0930fa5 0x9345ea4be58606) (w 0x2f94202424d83f6 0x2b2403f811e97cb 0x15ec1744c11814e 0x30f6068810c9863)) (q (w 0x315e1368c9500b5 0xb92633c02d0221 0x1f4a62bc26118ae 0x5142354c6f805a) (w 0x326e09382e6828b 0xb402188b70e39 0x236605788d8916f 0x1c7265cc1fb0de5)))))) (q (q (q (q (w 0x54c4124cbd962a 0x15ec4b88772904b 0x1bcc09c856f0aee 0xe0a662c74d0cde) (w 0x33143b74cc78086 0x33de04887d2998b 0x2ac267ec075020d 0x37b43e94ab18336)) (q (w 0x24468bc0a90cde 0x1bcc3a68b6b183a 0x35c4460802d11e6 0x345a60ec8f90d82) (w 0x23e436080910162 0xba268bc6f30e9a 0x32a410386030296 0x345c135819b0472))) (q (q (w 0xb40f88c1d04da 0x1d342bd88c103d2 0x35c40c288f30de6 0x2b9a60ec8f90d82) (w 0x2b2c0834ae7838e 0x1dbc1cb8ac49a2f 0x22fc70583170e3a 0x9a4479874d0346)) (q (w 0x23e43608d71030a 0x1f45788d169ab7 0x72c463849700e6 0x356c65481b3036a) (w 0x15ec3ad82e5056a 0x8e41368c1d0de6 0x35c40c2826904d6 0x180a0e5c8f90d82)))) (q (q (q (w 0x4e40a5866f008e 0x8e457381ed0396 0x1bcc3a6826904d6 0x23e43608d71030a) (w 0x1b0447980af183a 0x331424241cb91f2 0x2b9e1c98484918f 0x52433780a50c51)) (q (w 0x1d3447c86c10272 0x2ac3374c1d8de6 0x1cba662c8f90d82 0xe4c4634b3b9676) (w 0x1a940858c1d0e9a 0x243a463ccc50396 0x22dc6b843d387a6 0x33140e586a5118e))) (w 0x2442bd81111676 0x45bccc5183a 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,1787965338231586822),(7,807172572689278726433099333704),(8,1753174),(11,516155),(12,508960090112647185),(25,2914878315216154837009),(34,193138595101796550231355113478),(43,118209916428351),(45,11677450286),(47,4464643547774251884569),(50,62870562861605474578579596),(51,1035927976296177703),(52,1099011913835569335),(56,990895282853224588),(67,7859258829188887683222),(93,12416393279),(95,15436537953),(96,7600842272125008134288),(100,55616786528941771532173456),(101,7416487435122425118868),(123,1094496220117393614),(124,824246153520562329),(126,4464544447139758333984),(130,8117346603139205382289),(134,279240771163602966),(135,279240771163602958),(136,279240771163570190),(137,279240221072211982),(138,16376553623),(139,549504033443430435),(140,810743601982406719),(141,8523413693780991590574),(148,86871888822305),(155,86871620321313),(162,292764765258981393),(176,14905419600110310195234),(177,8966176092743230144678),(188,8671005662968670707854),(189,10847144907794660253702),(190,5963300801112129927959924936359976),(195,1040455772025569454),(196,68914675383287264176119945),(197,8486322025807343861928),(198,1058472918575931567),(204,128658296397888),(208,265729972281491478),(216,10994736881380184383498),(223,6899870507521614798998),(229,133052651987058),(230,1067478468093370536),(232,842269349196808334),(236,34760712756848120325087279),(242,436884901674221593),(249,113260167282721),(254,70729023284802011896602667),(255,549504033309417534),(256,292764215100571665),(261,14497276083),(266,1378164161762459699),(267,34456821090472030252384262),(272,133605830910133),(280,85769423691809),(282,2454463750349346649189708462620738),(294,294663884419202946561789394975),(304,508942496047685664),(305,1089990970416521294),(307,945838393240854617),(312,11053922031468704976763639736124109587891098009634),(323,101717040857255),(324,116011027480730),(325,1040432681274695831),(332,8255234144),(333,770182610516664370),(334,549472143847866394),(335,481918149437243418),(336,549471593488007194),(337,10603716638),(359,127008760987814),(363,1058472916629209118),(364,7600864798369817772176),(365,409860003831472142),(377,14499591248083033849922),(381,119310770569368),(386,17115838912022843758725403590038470662),(389,788217906391629969),(390,1058460275534569670),(391,133605831139541),(398,86871888371745),(399,1053928081825996833),(400,7748434238013682426006),(403,7600409874877156548640),(407,133601266884638),(408,4501298320399321505818),(410,1053895093322637355),(411,65289705903524282327285908),(412,432381302046842912),(413,1012665177679282912195445588002),(415,113260301500449),(417,129207382008015),(420,12175328519691929477130),(425,8670992152169519866010),(426,1053962723422486682),(427,579425459663930110099156361358),(430,4501442453181932240922),(440,86869472190497),(443,302090920856209824533436432410),(447,495439944778072134),(448,495439944778072078),(449,495439944778039310),(450,495439394686681102),(451,292766414593564689),(458,544988886527975456),(471,995409330659524750),(473,2028466291749516060052333485178886),(475,1522279351986061395),(479,851216067862134832),(481,1058466322915647630),(487,62266542601553249636319264),(489,2028471240184721324206693374050310),(490,8412692696942356586638),(491,819741997962543137),(493,1035927977369919527),(496,1103511116020621519),(497,1058466323049865375),(500,14161477815),(504,531473140380483654),(505,531473140380483606),(506,531473140380385302),(507,531472590289027094),(511,87421510402063),(512,8412683686993852940441),(527,119309226336310),(528,932346290217803935),(529,1094503364862263450),(532,292183169080174668303407767577),(536,127008090284239),(537,1035945575864393792),(538,549489738181591066),(539,549489187821797402),(542,118208238706830),(544,1094503916765667511),(545,120410952949902),(556,1026942225773822109),(558,508960090381475872),(560,1094478076094898333),(561,56220658931238753836417056),(562,16308986013),(563,1099011915513651410),(564,436899747228549137),(565,292764765259038737),(566,436881601528569878),(567,391843957598109727),(568,10604478497),(569,517963990832963654),(570,463918595744325646),(571,8295720949409932432608761187901454),(572,2914864812663677116438),(575,53332488683600),(576,1053962169773678616),(577,118209782366374),(578,53332220182560),(580,292766415130460189),(581,12281389095),(582,1040455770481934478),(583,194621209395299),(585,15705358563),(586,16242229475),(587,16242262243),(590,66528373153880),(597,129206509478058),(598,16309248157),(599,6044430440735662447284741625708582),(602,127008761389254),(604,102816753819818),(609,128658297176175),(611,15638003880),(614,87421711753358),(625,96768768655375),(628,130307833036972),(640,2474746159650508610282520186388512),(642,8966176069101918019757),(644,968389930844643440),(645,36876591452328370553708631),(647,133603280773274),(648,134706483552362),(649,16443400371),(656,117570471175457090184601610),(657,133605092925618),(659,134706416484532),(667,3837386685927263756335),(670,123314861355260900778098742),(671,36574396877387765930909728),(672,12215107647),(677,55314923963835207737901088),(684,14610375311811408511034),(697,4464503913093844484121),(700,1053900591283314717),(702,129207784546474),(704,3800425643785434161174),(705,1089999762885664792),(706,1751936541212622854),(707,1035945575932575886),(708,1769950939722104838),(709,14315123789751604543522),(710,282280554242613596177798856738),(711,1823994135250550790),(712,1842008533760032774),(713,15089887040847405711394),(714,544997684231815238),(715,14499591230488700059682),(716,4243188036150737166358),(717,963869287847886934),(718,3187015),(719,12617998506),(720,153824247165813226898073070772647151149090),(722,3350823),(723,3186987),(724,14315123807345938333762),(726,70730683775565250262589585),(727,128657021952174),(728,3252579),(729,14647165200672710262850),(730,127008090284233),(731,15052993570294320398402),(732,4206317070399367184467),(733,972895730301067417),(734,133605428519099),(738,517946946456313882),(739,544971292731129894),(741,391843406298734618),(742,3579078213603831308302),(743,508960089509019662),(744,824258249557745814),(746,1053962171786944566),(747,1053959973032124502),(748,414381198463688735),(749,3579024168757156331537),(750,396364600662482975),(751,4464621029226963206169),(752,436896997308817433),(753,83572547919905),(754,85771571437601),(755,117661569572942),(756,100616052662426),(762,117657408823312),(765,810742502202146832),(773,463043377573797680209449050126),(783,133056612311163),(785,981870487184056384),(809,8966104026902922125513),(830,1089988770051088473),(845,1058432781971808286),(847,720663362091008142),(848,34760196392146287500435482),(856,126458199982199),(869,117660227149882),(912,119861129699418),(954,1094495120471548102),(955,783705507583754289),(956,9664077871),(957,1053963273782280396),(958,508960089509019718),(959,15436726383),(960,125359158403281),(961,1089999768120156262),(962,113813010628689),(963,113813011112078),(964,16309305499),(965,1094493471136932041),(966,119859250684011),(967,102816552321087),(968,824246703410585742),(969,15436464239),(970,103366643826715),(971,1058459725644046478),(972,4464580493531110973495),(973,118761685926041),(974,35667370426252419142180911),(975,1035930730914758806),(976,571996609764109536384212213782),(977,126451421356128),(978,126454038577241),(979,6641602578036832870431),(980,65893320069427428306984982),(981,10201464921),(982,932355637073027214),(983,1040456873416392902),(984,12617998487),(985,1058459725644292241),(986,837722313356206107),(987,119311240405144),(988,1094503917638443206),(989,8043618172537729196065),(990,33248374904214966652682271),(991,1026940026482163865),(992,968376734893449369),(993,126454038265912),(994,4464404833901572522009),(995,126458199482487),(996,15435948139),(997,1053944579131490446),(998,1094498968762245330),(999,87971601817742),(1000,125904685375521),(1001,292751570045681678),(1002,6161744005855139651682),(1003,549504033309384766),(1004,119859250684016),(1005,963872580207853600),(1006,1053944579802652841),(1007,1058466873409683663),(1008,1094495670428688586),(1009,8523422700980246069390),(1010,8412692695292820635790),(1011,1026937277300465809),(1012,8966144560948835704986),(1013,133603012305049),(1014,65894353100627797011603536),(1015,8966158066798841749654),(1016,1058448728514674830),(1017,33249260347934903160397866),(1018,100612830650426),(1019,120410617389210),(1020,15436791927),(1021,1094478076094898346),(1022,4169256928722756689952),(1023,981870488190722141),(1024,133605428519071),(1025,71032804604059206840533146),(1026,391843406298734606),(1027,103366643826847),(1028,127008761372879),(1029,85769423659067),(1030,114363101986887),(1031,10738720910),(1032,4464643554371925893176),(1033,6457076583911337951382),(1034,7600878270131204579382),(1035,101167352135833),(1036,8375353294700285845542),(1037,481918149437308975),(1038,12214788183),(1039,14362787959),(1040,15436529783),(1041,932333094467453073),(1042,7969822188495894134929),(1043,981868288160776225),(1044,14942159963120948469775),(1045,10604380193),(1046,102266258858047),(1047,113259362132049),(1048,63229100089406),(1049,8080642281020750913695),(1050,4464404825654161514513),(1051,968374535870169230),(1052,34156212980577554080808998),(1053,10201727009),(1054,4464643552723061112888),(1055,544997684231733304),(1056,436879402505281550),(1057,1044962122311065775),(1058,851216066922414111),(1059,103914385440826),(1060,102816283861146),(1061,968361891486441614),(1062,4464621029226963197977),(1063,932341340871843994),(1064,87421577068602),(1065,292766965087731744),(1066,1040455772025569327),(1067,86322065391674),(1068,1040449725382910154),(1069,120410416455834),(1070,8043496567099238236206),(1071,8966176092744169619654),(1072,7969961801733878521992),(1073,12349530278),(1074,12215238719),(1075,113261912449102),(1076,5829680082433924661278),(1077,117659958960192),(1078,963870386419859479),(1079,1040432131183337622),(1080,125359158419656),(1081,117659958714422),(1082,4169243410226689130510),(1083,120410684514446),(1084,12214599737),(1085,14362271840),(1086,117660227395642),(1087,117658348347422),(1088,63229301415995),(1089,113260301770782),(1090,103366643802285),(1091,73449991975806940406603832),(1092,120407261962393),(1093,102815075917977),(1094,4464643520833666670617),(1095,2398355985748178763801),(1096,133606032556210),(1097,16309330098),(1098,986391133402873998),(1099,7600743148397011410975),(1100,68915671633582329186009230),(1101,8560329705972183711912),(1102,8670811988390934077609),(1103,34156212980569307139530766),(1104,100065155334207),(1105,1062978718233223343),(1106,12214599743),(1107,932341340804694166),(1108,16241320000),(1109,12214788160),(1110,12214788192),(1111,133055269232704),(1112,1094504467595583658),(1113,118209849516210),(1114,1094503917571162290),(1115,133051041374322),(1116,968388282987126926),(1117,128657491705979),(1118,128653464559646),(1119,1044962120432017583),(1120,1040432130981970062),(1121,8080642281021287686286),(1122,8486340029205837258813),(1124,113261375512640),(1125,11678236735),(1126,120410952958111),(1127,8412710711340798935190),(1128,35665710034614559717924886),(1129,133605831139506),(1130,6309142291667310993422),(1131,4058499894839288782862),(1132,118761685950647),(1133,14430150809),(1134,15704383591),(1135,133056343752823),(1136,8486340030308973068315),(1137,102816686727318),(1138,102816686727321),(1139,977394931881607310),(1140,15704899695),(1141,436899747228549145),(1142,128650310320175),(1143,129206173802669),(1144,544999332425170969),(1145,16242098295),(1146,716158662750707862),(1147,968361341596418201),(1148,16241319991),(1149,4353683833214512390166),(1150,8486484158686758821927),(1151,133605831139511),(1152,103366643761203),(1153,87971601817750),(1154,113812742193233),(1155,102816753819802),(1156,8634058125027915120782),(1157,33249407921889691792883726),(1158,1094503917235355818),(1160,247607957051759260403119505414),(1161,396364601467789343),(1162,1044962122311000233),(1163,797172872333721632),(1164,103366643630231),(1165,851216067862134816),(1166,986403779665871002),(1167,100065759199289),(1168,1053944579064004651),(1169,120410080534685),(1170,990912328639144095),(1171,846779544954421390),(1172,64878568890427),(1173,33249260347934903093248014),(1174,517963990832963606),(1175,1058466322848465038),(1176,436896998114123801),(1177,837756402579406875),(1178,16241836151),(1179,8412701699742960402574),(1180,8634058125027579388063),(1181,96216797241383),(1182,2398355985198490058781),(1183,4169256927623446388768),(1184,1058448728581857422),(1185,1040455771153162409),(1186,1094503917570941109),(1187,711635265403674654),(1188,481935193277063238),(1189,1058470172078719165),(1190,36876591447815424003498039),(1191,927803650880184367),(1192,1026941125658230984),(1193,120410617757855),(1194,120410953302203),(1195,927828388952268815),(1196,65289410570967669760229521),(1197,4353868498943659786262),(1198,118210050654367),(1199,120960977617083),(1200,133605160050847),(1201,1026941125658214554),(1202,1053945129424240794),(1203,8929061900173704495227),(1204,96218677321870),(1205,36876296263881447094837295),(1206,7785332210516859183202),(1207,806210858115325990),(1208,2474753587291223942413685656772640),(1209,7637677213477405655183),(1210,837748699420827695),(1211,1058470170803519662),(1212,87421577265242),(1213,1058466323049865370),(1214,4464630029828476837910),(1215,56523849801464235422056480),(1216,95667175825457),(1217,128656685785135),(1218,1103448437078949944),(1219,1040449725517127703),(1220,102816485359786),(1221,972895730905194646),(1222,134702590918808),(1223,1094495120404332698),(1224,1040449725315760270),(1225,102816283967639),(1226,8412710711340798976150),(1227,69823878784448976383066262),(1228,118211594494102),(1229,1035946125889749142),(1230,1094498968963571890),(1231,508960090112655377),(1232,702645111263797276),(1233,12416557208),(1234,120410617782426),(1235,963872585039945786),(1236,2028404386888390116774549011906566),(1237,601708682971479263127449272524),(1238,126456253759655),(1239,1035928531555958934),(1240,986391134678106271),(1241,1035928531287408799),(1242,1103448437078818872),(1243,73449991975806942420074552),(1244,1094477526070509718),(1245,1094477526070542490),(1246,12214255646),(1247,896278454763905098),(1248,265729972281516054),(1249,1094495120471548054),(1250,129207314784410),(1251,1094498968963555482),(1252,292766414593589277),(1253,553978492321464352),(1254,1058466322915647686),(1255,4538335941879778246681),(1256,6715263390866586460175),(1257,63173938059685388611739663),(1258,3210026236888182112281),(1259,1094498968359362743),(1260,977343248056573984),(1261,101167352160409),(1262,1094477526137757862),(1263,1094503916161851570),(1264,986391685037965471),(1265,1053962721878794414),(1266,126457998663854),(1267,409860003831472150),(1268,1053945129088696474),(1269,549499633517707319),(1270,481939042305957930),(1271,129207784399021),(1272,1012668200547315341821214998551),(1273,4464404830053214715921),(1274,12215115830),(1275,68916704768358342830153928),(1276,1040449725517127830),(1277,1094490172064940138),(1278,1040450275608510671),(1279,4464404833902377828377),(1280,549505682375499838),(1281,129207784661197),(1282,129207784562893),(1283,788217356233130129),(1284,932332544308986001),(1285,101167351988383),(1286,1099011914909311159),(1287,725141666776154159),(1288,133603280773277),(1289,12550774954),(1290,1094503917571096746),(1291,3357699264821437128733),(1292,127008761110697),(1293,133605831123122),(1294,3579064710501799034897),(1295,680106769611423799),(1296,118210050842790),(1297,8375371309098996416554),(1298,123616834470152191827386402),(1299,96218006151313),(1300,87421510402081),(1301,436899197002973213),(1302,4169256924873861890073),(1303,5718882510104550432793),(1304,120406858768467),(1305,436897547735916576),(1306,3578947591070816616470),(1307,133605160050871),(1308,4464621029227030503494),(1309,927841588997636143),(1310,788217906391285776),(1311,995357646566055968),(1312,436899747295928349),(1313,986391685037818015),(1314,83571004612695),(1315,2914864812663677116442),(1316,66196621566123641020866714),(1317,517974437468495934),(1318,10201276503),(1319,103366643826845),(1320,698092029250625550),(1321,1094501717474140310),(1322,968370137823649937),(1323,6715299425711926149152),(1324,8560329705974331457736),(1325,52896777140671973016698912),(1326,1067478470241165512),(1327,3948013091778883608607),(1328,8080583716078418067488),(1329,7933054830278254051511),(1330,2398355985748245848089),(1331,936862535235526815),(1332,1044962121573015718),(1333,414381198463688733),(1334,1094492921246490777),(1335,14362542169),(1336,12483674158),(1337,391843957598208031),(1338,240188176272914178472988114975),(1339,8707921672962785788108),(1340,113812809629815),(1341,981868288160776281),(1342,846779546229530781),(1343,517946396499173398),(1344,15906332842),(1345,4464643554371321733145),(1346,87971601817753),(1347,129207784300717),(1348,101167352135839),(1349,133603012305055),(1350,3210012722241076453390),(1351,103916131229862),(1352,102816619511962),(1353,12550750269),(1354,10671595673),(1355,4501537040870077489214),(1356,6899847931242314399776),(1357,62266099888694983078969366),(1358,11031603344631304355874),(1359,12214329398),(1360,133605361270971),(1361,299617156619161784526542594073),(1362,117655663566870),(1363,3357663238224448061471),(1364,133605831172279),(1365,8966144560948835467414),(1366,1094495670428696791),(1367,133605830860978),(1368,100617193644201),(1369,436899197137412125),(1370,134706416484531),(1371,3210012709596625575950),(1372,252563344724350999822212349958),(1373,66499000144567690397483039),(1374,698105774689484831),(1375,118207567044691),(1376,1058448729051619482),(1377,8670987648019868377263),(1378,64987511112390551941013536),(1379,6309281903255759478798),(1380,972895731106177177),(1381,125359158263965),(1382,8375371313497579864114),(1383,118761685827735),(1384,14497276102),(1385,752164363649351735),(1386,1094504467595583690),(1387,1040450275608436886),(1388,4058639516323945988113),(1389,120407194804366),(1390,698125018559299658),(1391,130305953980587),(1392,116561924391024),(1393,113261912383542),(1394,118761685434439),(1395,114905475383328),(1396,1058449279075868826),(1397,133605831098555),(1398,2287661995112265916430),(1399,15705358447),(1400,127008761258150),(1401,14765744330),(1402,1035914782559707169),(1403,120960977658043),(1404,8633927509641927180442),(1405,986391685037965469),(1406,120960977617053),(1407,16376553698),(1408,102816619479190),(1409,65288746528717261354746001),(1410,436896997979717657),(1411,4464404833902378016800),(1412,5571353593511147724826),(1413,56826413414915290053197854),(1414,1094478076094898330),(1415,4353827965996116664345),(1416,819740898450939932),(1417,932332544577454225),(1418,508960090113040416),(1419,1058466323519676623),(1420,120960977592525),(1421,15772459210),(1422,810742502202261534),(1423,8080642292014457733263),(1424,8412701696994047139994),(1425,128655075237994),(1426,1062970472500002995),(1427,1026942225639629000),(1428,100065759207481),(1429,14564376781),(1430,1058448728716075162),(1431,117269494144196338226946082),(1432,3357699267022003896351),(1433,436899197540114461),(1434,819754099772031039),(1435,133603213525146),(1436,6604483882421463040082),(1438,133605428519069),(1439,102816485294234),(1440,1040455773166624918),(1441,127008023109787),(1442,6715425585332478287929),(1443,436884901942657053),(1444,680106771759169623),(1445,120409073991837),(1446,65892286822053728135725086),(1447,128655075172406),(1448,133605831155925),(1449,1094503917571219669),(1450,128656685785167),(1451,1035927981598785678),(1452,124807925784691),(1453,8670987648019868508330),(1454,100066027626524),(1455,990894733097410708),(1456,4353895519991332724758),(1457,1058470170803527855),(1458,1040428282691272873),(1459,6899884020519587233856),(1460,3357586662186302021646),(1461,1040432681274695830),(1462,100615985512590),(1463,932345739924988058),(1464,6161743979463571816470),(1465,134704872964250),(1466,102815008735374),(1467,355810211233259542),(1468,119855022694464),(1469,1044962121573064870),(1470,98967590600768),(1471,128107534688406),(1472,102815008759950),(1473,302092130261712345671345496106),(1474,34156212980577554080808974),(1475,8523422703179806228630),(1476,118208238706845),(1477,1094501167718318230),(1478,6899884020519520125071),(1479,101716571013289),(1480,6862481561285260869664),(1481,87421576806458),(1482,436899746691678225),(1483,32342344752912631104413710),(1484,1040455773099507878),(1485,102815075917974),(1486,1089990967195295774),(1487,100616455323807),(1488,1094503917571063974),(1489,8043483010116975058966),(1490,1094503917638443174),(1491,914291202865094670),(1492,3579078226248483471389),(1493,436899747228819481),(1494,36876591447815424607707186),(1495,990912328639144093),(1496,15638143161),(1497,5829855740962542395422),(1498,1094503917571219657),(1499,3579078211952684802062),(1500,71032915316044996990574763),(1501,1089954680358510679),(1502,842260002139545633),(1503,1094503367748239538),(1504,64878568759355),(1505,644071377401937999),(1506,927841585306673206),(1507,7600878300365559554063),(1508,436899197539844125),(1509,963869287847886967),(1510,4169459592354651783182),(1511,4501415429385480650778),(1512,6309281904905026920462),(1513,4353827965996922167366),(1514,508942495779250208),(1515,436899747497443360),(1516,4464548950739855573017),(1517,8670996655768945770638),(1518,2398324445156013711374),(1519,7600761199081552486428),(1520,824246703410593945),(1521,103916131229846),(1522,65289927034742093155786766),(1523,100616052662429),(1524,133602945056927),(1525,515045623493308057539496787994),(1526,702614872478982169),(1527,8707921672960638042284),(1528,927820695659610193),(1529,4501523517975896342554),(1530,1089997561312190569),(1531,133056611442752),(1532,4464621029224748613657),(1533,98967590600824),(1534,968374537145278527),(1535,968375087236792473),(1536,124806650757288),(1537,8412557571359201657000),(1538,129205234262191),(1539,123615100178952994481725446),(1540,990912328102273181),(1541,3800470679781707800623),(1542,1040432681274720431),(1543,102816686727334),(1544,972895727750733977),(1545,7932924197298468274200),(1546,69823878640316744065187990),(1547,103366643867802),(1548,1058448728514478119),(1549,8486430102296889712670),(1551,8375664084311025746090),(1552,3210089283435748392991),(1553,102816485359770),(1554,819743103312715800),(1555,1053941280395296874),(1556,927840490828922958),(1557,8486430115490425069607),(1558,549472143847800858),(1559,128658296397871),(1560,535964093543481376),(1561,981870484633411611),(1562,481917598943272974),(1563,927828391167139870),(1564,8929151952371149299727),(1565,128655343706227),(1566,698092029250625558),(1567,4058752127206894788655),(1568,1089990966255771664),(1569,118761685925911),(1570,517946396499173414),(1571,711654509138894875),(1572,128649974259743),(1573,98967590600800),(1574,1035926881885814886),(1575,1035927977906790439),(1576,4058639521273291726862),(1577,292766964819157017),(1578,1058466322915647503),(1579,69822218100018308717183008),(1580,2398355985748245864473),(1581,4464621008333423632416),(1582,134156727550135),(1583,927794302950825999),(1584,355810761995763743),(1585,10603733055),(1586,10603716655),(1587,644048833722179606),(1588,67078129041470),(1589,4501275802401721540637),(1590,981870487184031777),(1591,644050482989621270),(1592,4464648029931456340016),(1593,119854217388122),(1594,963853889651212320),(1595,644062579161038879),(1596,644064778452729887),(1597,13825335403),(1598,4058693567217867997198),(1599,126456051982423),(1600,788225053955334286),(1601,6715051740377945391136),(1602,846779545021571226),(1603,846779545021571229),(1604,119859250683968),(1605,95667712679960),(1606,824254950418817166),(1607,6715326459404452364314),(1608,133056612221051),(1609,134706483388575),(1610,127005942538415),(1611,103916399558752),(1612,33247747701406211737231398),(1613,725115278295793712),(1614,12550840477),(1615,15369650290),(1616,127008761110703),(1617,128651115626587),(1618,5276264235127957438502),(1619,1089999766509543502),(1620,1089970077414260850),(1621,6715119293819445829646),(1622,62266395036612806949855264),(1623,1053962173397557326),(1624,13825335343),(1625,819734301381173264),(1626,70730204155700336661086238),(1627,927820692370874383),(1628,1089933789570146351),(1629,54408008319258495233228832),(1630,73147612658715919842476064),(1631,981870488190181403),(1632,8670956116771672571968),(1633,123314123386407213708361757),(1635,4058644027621698297887),(1636,127005942538409),(1637,3357573159633824243729),(1638,3712052372727899697046269599154190),(1639,100066028085276),(1640,8043068678951256973326),(1641,3579060199205053390874),(1642,8043744286519219970071),(1643,436884901741330463),(1644,133605897912431),(1645,6863008500583537827867),(1646,66498483964537087903039633),(1647,6789108968389319205000),(1648,8117382631936224346265),(1649,69519949783159397037760543),(1650,133054732361806),(1651,56826413405859704702500895),(1652,3357600189477858549774),(1653,510078448794078675869901717566),(1654,1089999763288317982),(1655,544971292731113504),(1656,128657491189872),(1657,6973711525362110013470),(1658,927841584031473721),(1659,680079280008585230),(1660,103915124400186),(1661,126454441369630),(1662,8117517755318208249996),(1663,927843786075037774),(1664,819722209773223998),(1665,8043298378478862729238),(1666,981871586695659553),(1667,113259361976353),(1668,102262836715584),(1669,1026919682966642856),(1670,1089971175985963038),(1671,126456051982451),(1672,8633913994994351669371),(1673,133056611958907),(1674,1089999767046414422),(1676,1053955574985613390),(1677,1053944575439527979),(1678,119858982215770),(1679,128655343706232),(1680,1053944577990287390),(1681,128657491189880),(1682,1053944579600900150),(1683,1053944574902657067),(1684,7600896314764337471503),(1685,1089973375009251358),(1686,837748703783444496),(1687,981886983952359454),(1688,102266796171322),(1689,117658214129692),(1690,83570400698401),(1691,133053390217307),(1692,83569393541151),(1693,133055538217083),(1694,711652310518341665),(1695,981886983549706264),(1696,7986872375),(1697,12214788208),(1698,1089990966792642584),(1699,981886985562972214),(1700,981863890114265121),(1701,684612570140893207),(1702,98967590600816),(1703,1035889492785487943),(1704,932332544376094865),(1705,927825092632322126),(1706,981883686357368922),(1707,837753100084912186),(1708,128653464518689),(1711,14362271856),(1712,702645112270495777),(1713,846779545692659869),(1715,8670987648569691291822),(1716,128655343706224),(1717,1053968769125146726),(1718,8523418197380820164758),(1719,3579078210305027989529),(1720,16242229367),(1721,8966158069548157657238),(1722,126456320417850),(1723,8043492070646436339745),(1725,7986897008),(1726,126451824091248),(1727,1040450275608486038),(1728,4501487472134567878682),(1729,981897980947685454),(1730,968390482211307670),(1731,128653061865505),(1732,53332488683552),(1733,810742502202245148),(1734,963857189662777374),(1736,963853890657984601),(1737,126458199466096),(1738,7896044216647773003834),(1740,120408805474463),(1741,837753101829955608),(1742,1089973374606598168),(1743,1053944577587634200),(1744,981886983012835344),(1745,711654510547968025),(1746,4169428079254035619857),(1747,133605830836375),(1748,8634040099081110380633),(1749,102815075917981),(1750,4464630033127280664598),(1751,126457662529632),(1752,968376736504078399),(1753,62266542407908912563437600),(1756,1035947773545898086),(1757,126456320352314),(1758,15435948128),(1759,963869287847886937),(1760,133053390217312),(1761,102262836715632),(1762,14362214489),(1763,102262836756595),(1764,133053390217336),(1765,102816619405466),(1766,128651115626555),(1767,128655343706208),(1768,4169401060405050613791),(1771,2914864813214439653393),(1772,118210050850999),(1773,127008962429102),(1774,896282853884354658),(1775,128656685785152),(1776,15436021871),(1777,119857371365409),(1778,126457662529600),(1780,120411020517559),(1781,4464621008332886638617),(1782,86871619936289),(1784,15436013632),(1785,15705161839),(1786,837753100084658209),(1787,8966153550553756844182),(1789,824246153520562321),(1790,1035946124346056878),(1792,67078129041467),(1793,102815008759953),(1794,126456051982448),(1795,53332488618016),(1796,16308986007),(1797,116010759012502),(1800,1035930730914758815),(1801,981897974974726225),(1804,102816619372607)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568065 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x84006818f1351 0x44408781e103be 0xf1c4fc400d8466 0xba400682e68043) (w 0x8ce4f2899a801b 0x1212463c26d08d5 0x15bc2bb857b12e2 0x18a41408c30921f)) (q (w 0x35fc24b830d0f7e 0xe5c38e8809062e 0x1dcc24288f30726 0x22dc379874d0eb6) (w 0x72c352876f1972 0x1a9429f86f2916f 0x1dcc45b876f0396 0x10c00641cb9ae2))) (q (q (w 0x22de07080f88a7f 0x50c33786290c9a 0x1bcc0e581390292 0x72e47c86c10e9a) (w 0x58413782b705c5 0x5d40d481ad0b1e 0xb440f081df02e6 0x6a61c9847e82eb)) (q (w 0x19320d6c4f118d1 0x4e433781431206 0x72c63448f9824e 0x18a404f88f89207) (w 0x23e609c81490cde 0x18a24b8c0170359 0x23e437949a9813e 0x31c3c0806c91f3)))) (q (q (q (w 0x2cee030810893cb 0x1d3260ec4ef18d1 0x69c15548f991f2 0x2ad655a856c9973) (w 0x5a427385270ad9 0xb4c6344cc5859a 0x5446f586289a2f 0x356e02488f90246)) (q (w 0x23e46ad8deb1351 0x1dcc47c8cbd0d4a 0x18a40a88c109353 0x102420784190e5e) (w 0x31424d4c7731352 0x2f543b74c118086 0x356e1cb874c997b 0x15c40fd88f90a7d))) (q (q (w 0x1d6438486870aea 0x79466686c09abb 0x494016876f03f6 0xb4c47c872f015a) (w 0x7ec3b741e58de6 0x103c218872e9acb 0x13c468b4d798812 0xccc19689cc9b1f)) (q (w 0x10a663284288667 0x2622607c17f181d 0x26263ad8ca91806 0x25ce0928973023d) (w 0x5c36280ed114d 0x319620986f49807 0x17ba6cbc9070519 0x8944c94b97972e))))) (q (q (q (q (w 0x36d609786129327 0x232a1c8c9090721 0x5c3628541181e 0x36de1cd8382981f) (w 0x303c00b8b670d89 0x238c03c80771196 0x2d9e2a080170d8a 0x614607c0bf0dcd)) (q (w 0x150413585411196 0x150400b86c5044a 0x45428f88f09197 0x244136897d0de6) (w 0x1b8c37a80bb0c26 0x232c12e825f0906 0x1bca2a0cb670a82 0x15944af48f192fa))) (q (q (w 0x1ec3d885410dca 0x150600b86c51196 0x1b9a465c1b916ad 0x112c093861311d6) (w 0x1e3c04f807b12be 0x150400b86c50156 0x23c444386f491d7 0x184c37a891f0826)) (q (w 0x1ec04f88eb0dca 0x2442a080ab00f2 0x23ae2088b14910f 0x60c5f181c90231) (w 0x26e44dd8b0d030a 0x25f60c18b0091e3 0x1bac60a890716fa 0x1b14443854101e2)))) (q (q (q (w 0x7245484b67802e 0x1b140788b67182e 0x2d9e6078541002e 0x49c373840f1439) (w 0x228402385ef023e 0x3c40928b6710ca 0x150444380170d8a 0x1bc250ec6e50dea)) (q (w 0x2e6c362439b8736 0x1fb45b3c541002e 0x221c1f285410dce 0xe6e1cd8a1d084a) (w 0x2d9a3f6c1850979 0x2f2431b4b67910e 0x5440a786e7148a 0x2d9c50e8541024e))) (q (q (w 0x28741cd85ee943b 0x15044438c028737 0x60c05d8d96943b 0x2fc1128b0104ca) (w 0x287443286e701da 0x5c362839b0dc2 0xe6e37a88870a82 0x221e0168047172d)) (q (w 0x28762a080171725 0x15041cd8db10dc5 0xd525b3c0170d8a 0x2b42a04b93914e) (w 0x2b125cbc39b0dc6 0x11c2f78b9b8732 0x2044ae81270dce 0x1b8c09288651142)))))) (q (q (q (q (q (w 0x2d9c2a080790736 0x150407680170d8a 0x4925b3c0170d8a 0x228450e8b97972e) (w 0xe6c3718b6717fa 0x221c37348a18a82 0x1b9459686ef1142 0x2d9c5fe88651492)) (q (w 0x1b142a0839b0dc6 0x3b42a08b97002e 0xe6e00b86c50a82 0x10da2a0c54f18d1) (w 0xe4c4a44887868a 0x28761098a729143 0x29260748cfd0889 0x2d9e30980970d55))) (q (q (w 0x171248fcb29123d 0xc0c1c24b978576 0x300e421805a9793 0xe6a67ec54d18d1) (w 0x13cc3a44d9798c6 0x2196432805a9ba7 0xd8e26c836314ed 0x29de00b855118d1)) (q (w 0x2a626eac5e718d1 0x33d43704de78372 0x32060da8c809bdf 0xfbe08983ef0709) (w 0x36226fcc81f18d1 0xb40874dff8896 0x383e04281009c1b 0x381a127c24f1861)))) (q (q (q (w 0x6cc54c4c31874a 0x38560db859e9533 0x1f4a70bc2b51395 0xb43f84e1b90da) (w 0x13dc6344e1d821e 0x3886024838e9c3f 0x43c0888099180d 0x388e0de82ac980f)) (q (w 0x1fca712c4fb18d1 0x1e3c35447f389f6 0x7f44ba478f802e 0x1b920fec1e103c6) (w 0x24424bac6f30a9e 0xa7c00e80070356 0x7600b810d021e 0x6ae205840d0b6d))) (q (q (w 0x29aa205c0791659 0x364198491188a2 0x28ce0938a3294d7 0x16a21d9c3b307e1) (w 0x2c9a1cfc39f0746 0x2c9e1c6838f065a 0x19b2713cc350ed1 0x4ac49e4e29821e)) (q (w 0x1d2a631c10b18c6 0x3532715c185017e 0x8fc0f48b8f039e 0x38ae7158b009c5b) (w 0x38be14182851a99 0x2262718c0ab1c55 0x365c048875718ce 0x189c718866d0262))))) (q (q (q (q (w 0x38bc715825f0de2 0x4c4517890698cf 0x2ac396866d1b2e 0x97c63386f10906) (w 0x38bc3138e2b04ba 0x6cc71682ac945f 0x38ac12f825d145e 0x28be4c98e2a84bb)) (q (w 0x61403d849313ad 0x264c633c1b913ba 0x1dba716c25d1c56 0x33f6716876919fa) (w 0x97467e828b15dd 0x6e4517425d9c56 0xa2c6cb825c8517 0x38ac057872d0a66))) (q (q (w 0x38ac0558e2d0ede 0xa2e6bb86e484bb 0x11cc1fa8cd50cc1 0x1b7413b86c4945f) (w 0x35de03e844899fb 0x38ae37a812b0c9d 0x1b62716c52d18d1 0x1dca718c73d01be)) (q (w 0x38ce36086f318b6 0x229269ccd390dcd 0x1d32452cd970156 0x111408a87330a9e) (w 0x1ec03b85650abe 0x1e403b82af18d2 0x3802452c6cf114a 0x104c5874e358a6a)))) (q (q (q (w 0x38de2078d88961f 0x38e617382950fe5 0x16a71dc7e30e5d 0x13dc7004e3d835a) (w 0x24404e8e3a9c7f 0x2741fb4e3b8eb6 0x390e2b881de9c83 0x10c721829510a5)) (q (w 0x390e16f82a2852b 0x43a14ac1fb0529 0x5c14a4e45802e 0xf1c402872e852b) (w 0x392627783809c8f 0x392e07985af06a9 0x2c52726c40f1629 0x117c6044e4f8cfa))) (q (q (w 0x34ec22f8af29813 0x3a41e387f69ca3 0x19f42424e539a76 0x23e43b78d5b0e9a) (w 0x344c72883510e3a 0x25626adcd3b1ca6 0x355c541495982a6 0x34dc42b4a839b3a)) (q (w 0xc0442b89c49ca3 0x395625f87989ca7 0x34ec72883c10fed 0x34dc7298d5b0aa2) (w 0x15443698d3b1a26 0x15447284e539ab6 0xf1c7274e519ab6 0x211c36c8dc10272))))))) (q (q (q (q (q (q (w 0x111c1a886c90fee 0x34ec689845f1ca2 0x3722727cd5b0aa2 0x2a546ce8dc117b2) (w 0xad44238e4f1a56 0x211e6ad85510aea 0x40c01481531505 0x215c6e4856f020e)) (q (w 0x147c3628527048e 0x34dc423856d1b82 0x331417a8d5b0aa2 0x117c6898e5305ee) (w 0xd443c348479a76 0x40c0a980289507 0x117c3fb80751492 0x331469b885705ea))) (q (q (w 0x34ec22f8e5305ee 0x158c6ad85511a26 0x15442314029908e 0xd4442b8446908f) (w 0x1b1409c88470d92 0x117c69b80291b82 0x154468986d91a76 0x52458a40299ab6)) (q (w 0x1b146ce8d57108f 0x1b2436c8a951b82 0xa4695892306a2 0x356c2a88d3b1a26) (w 0x4840a78c408053 0x7ec0ef802d006a 0x2ba426a805b1246 0xac40d385710aea)))) (q (q (q (w 0x302242bc0e30592 0x13565fb897509aa 0x215c3b7854f0e79 0xdd456f89231922) (w 0x38c16482b109aa 0x53453d44d58052 0x1cf46a4899f190a 0x215e07182c90bee)) (q (w 0x5343148bbb03c9 0x180c3b78c85133e 0x2c4c42b854f11f2 0x3244574805b04c6) (w 0x38c16485710aea 0x2eba0f2c4d50052 0xabc0f2845f0102 0x79601482c901c6))) (q (q (w 0x2ebc55a83d90ad9 0x295a131c2c908be 0xb466643d98aea 0x26041ec80ab024a) (w 0x49c0a7814d12ea 0x3244574805b190a 0x38c15781e504c6 0xa416485710aea)) (q (w 0x32a42a78d5483cb 0xf662b5859e84c7 0x13562b885750a7d 0x6e40f581930fe1) (w 0x1934164859e8a7f 0x1d3439f8575176e 0x15ae69d8c910372 0xab43b9896f0d81))))) (q (q (q (q (w 0x14fc0b482c31312 0xb43f881710372 0x215e69d8c910ad6 0x14fc42b8a1302dd) (w 0x6e43ad856b005a 0x284a2b5cd3b1922 0x245c5b248578372 0x52c2cf8495056a)) (q (w 0x11c02686031586 0x6e43a685750a7e 0x98a4c4cd3b1922 0x215e6488d3b10ae) (w 0x262442b82c30b3d 0x34ec0dc856b0cde 0x1144618456b9922 0x52c0f2864d10af))) (q (q (w 0x1d320f2c66f0c06 0x1cfc0f2856b1352 0x7963b7866f0e9a 0xb9a39fc2c91ac5) (w 0x34ec54981390aea 0x15d42b5805b1aca 0x7724c4c74d03ca 0x15d41748e330916)) (q (w 0x15ac02d8d650ae2 0x1d340f281390aea 0x25d43b78989034e 0x198439f863e83cb) (w 0xc2a245c135027e 0x122c2fb8de301da 0x32440dc81e50a9e 0x122e4ba81271a76)))) (q (q (q (w 0x12c5b284951585 0x15ae29f81b90412 0x173c1a08a811145 0x1cf469d8c910372) (w 0xb40f2854f0e66 0x2e74422859e9313 0x6e40ea898910ba 0x7942a7848b12ea)) (q (w 0x98a245cd3b1922 0x98e69d82c3058e 0x83c2e382250d65 0x1fc40b88263055a) (w 0x25d40dc848b0a7e 0x153c3a08d3b1922 0x15ac131448b83ca 0x122c1028c050bee))) (q (q (w 0x153c69d89750e7a 0x2f52245cc9103ca 0x1cf22b5c73d1bc6 0x89469d484584c2) (w 0x1cd42b8800c90bb 0x153c016867f0df6 0x25d40fd8b9d03ca 0x34142ba848b00b6)) (q (w 0x7942a7873d0e66 0x15d458387409313 0x28a442e86b312ea 0x7942a7807d00f2) (w 0x34ec4c4859f056a 0x16c2b88b8490bb 0x69c4ba802d0aea 0x153c39e848b10ba)))))) (q (q (q (q (q (w 0x39c07f485d83ca 0x15d4528860a9353 0x182a524c1fb0ae2 0x3b470185f703f2) (w 0x153c2ba805b0ae2 0x25d4016848b03ca 0x17de69d898910ba 0x29f2305c8270e65)) (q (w 0xad442248278592 0x26242fb860b100e 0x153c69d897510ba 0x15d4245805b03ca) (w 0x21160fd873c8bef 0x211415a860b05cd 0x15d4245805b12ea 0x48a42ec1e50a9e))) (q (q (w 0x211442e809f1936 0x17dc2ba848b00b6 0x25d40f2854f056a 0xa141418d54908b) (w 0x34ec2fb8b8090bb 0x201c15481249313 0x34ec42285f70156 0x17de69d88450b3e)) (q (w 0x1cf44ba860b1459 0x35142ba848b00b6 0x153c2fb86b31312 0x49c09145f783ca) (w 0x201e2608c3e8c17 0x15aa422c0631675 0x122c02d874104ee 0x1acc4ba85f70aea)))) (q (q (q (w 0x12122b5c1e50a9e 0x15d43e24989881e 0x21723e2c1fb0262 0x25f447282631c2a) (w 0x15ac0f2854f1922 0x1ccc2b580bf1a76 0x15ac05081e50a9e 0x98c3e28d4484c7)) (q (w 0x2e742ba848b00b6 0x1d0439e89750bee 0x9920f2c1e50a9e 0x2f9210cc2830432) (w 0x141c2a3426393b2 0x122e2b7840f1226 0x34e2283c79318d1 0x1874331856b8262))) (q (q (w 0x28c41f945f79bda 0x363c37347c59b12 0x340c371485d8e96 0x389402d49758de6) (w 0x29f6169839a9463 0x36443a54a8198d2 0x21a6434866c9527 0x1d124a7c94f0e35)) (q (w 0x2fc43a547d18fa2 0x13c43a5482f905e 0x1a863508630956b 0x31a259dc1b909b5) (w 0x166439e4b858a52 0x2ebe29587d6973b 0x31a25dbc77f18d1 0x155c3994bbb8aae))))) (q (q (q (q (w 0x654483816e97cb 0x42c721811297e3 0x213c03b8122987f 0xb441cd484f809a) (w 0x34407186a09883 0x1a8634a80170d1a 0x305c00b80ed0d19 0x25ca642c0170d1a)) (q (w 0x305405f49738156 0x1a744b980bb014a 0x5c34682c70592 0x1a5c5fe86a092e7) (w 0x32144b980f1054a 0x1a9434980170d1a 0x23c43cf46938d32 0x1a4c00b868d0156))) (q (q (w 0x1a2c00b868d01da 0x29f4346cc410546 0x31044fa82a28d27 0x1a5c05582a28d2f) (w 0x1e7e07088a68d43 0x1e7c0ab80bb0841 0x1a5c350804d0246 0x3652350c6930546)) (q (w 0x1b3403e8ba917fa 0x2dd407788510c6a 0x229c0918127002e 0x48c0a78a07009a) (w 0xa8c35080ab009a 0x1b22350c6970d26 0x1a84151801701da 0x1a4a3cfc2a3024a)))) (q (q (q (w 0x1a8400b86c9171a 0x1e7c076822504d6 0xa8c00b86a10d92 0xa8c34b80ab0d2e) (w 0x1a4c0858d968d27 0xcd619a8c2c8d27 0x2f6234bc9330539 0x2bc20346a1856a)) (q (w 0x9aa3cfc3170792 0x89c08a8c5d17e2 0x23c658689bb0392 0x23c24b9c1470909) (w 0x1c42478c06900fe 0x12442d74b75817e 0x89c4378a0d00d2 0x101c6ea406984be))) (q (q (w 0x392c2d78caf0fde 0x89c437805b09e2 0x22c25c6c71b0d26 0x2e340db850503a6) (w 0x2dd4034824302de 0x1a638a825f032a 0x2e364c981c90f61 0x2ac3f588970cb9)) (q (w 0x319c02d81fb05ce 0x1c6c34982b51326 0x89c03482650dc2 0x89c03482650f62) (w 0x2ac62c865c80d3 0x1ec415a86e10d26 0x72461482850c2e 0x9b43d8823f1326)))))))) (q (q (q (q (q (q (q (w 0x1a603489b913ba 0x2fc4448cc011121 0x65411389bb0392 0x157c28c423f847e) (w 0x23c25d4c227112f 0xe425ecc4a10abe 0x37dc66c84b3194a 0x141407981a700b6)) (q (w 0x2f6458687fb110a 0x128447882431802 0x9ac132819502e2 0x1e245864505844e) (w 0x14162828c299752 0x14143d88bd91751 0x2c32034c69300d2 0x89c132826b047e))) (q (q (w 0x19ac5f08624847f 0x1416093812b0276 0x1dcc5fa87990531 0x2ea63c1876f17ee) (w 0x278a5ecc0431491 0x38cc6488d1303aa 0x1e0a5fac8f90ede 0x329c3d78bd3060e)) (q (w 0x15bc17a885b0632 0x11141d8861f092e 0x34543a6840f01e6 0x1dcc6488d1315ee) (w 0x2fc5d486c08f07 0x30b60c08af090b7 0x1d343c1830110b6 0xabc61182c71952)))) (q (q (q (w 0x2bdc04083c11a2a 0x3cc30f8497088a 0x15d45fa805b1922 0x30b45d447839a26) (w 0x20465488cf1a2a 0x305c15786c1043e 0x125c2b28919110a 0x15d45fa805b01e6)) (q (w 0x187c438845b1a26 0x160a3c1c7831922 0x3c4676458393fe 0x2fdc64885050256) (w 0x1e0c2a682c90c92 0xee44b145059a26 0xa1447242f785ee 0x1e0c2a682c7184e))) (q (q (w 0x14142c18d130586 0x1db45fb82b50aea 0x2492282c7830a9a 0x15e417245838b5e) (w 0xad42ba876d04ee 0x344c164864917ee 0x1e0c2a685050d7a 0x15e62ba8b068a0b)) (q (w 0x9dc6768c4917a9 0x344c64886bd0b06 0x2fdc2ba805b0eda 0x278c3c1854d0ed2) (w 0x13a22c1cd131922 0x6cc289856d06ce 0xac41578445088e 0x13a665080be86cf))))) (q (q (q (q (w 0x32442c180f306cd 0x233a1b3c5051a26 0x122c00887b1078e 0x116c2828d130c3e) (w 0x9dc3a48c9106ce 0x1e0c2a6876d0d7a 0x1ec45c9448b97ee 0x33b407882af0102)) (q (w 0x14146898c910916 0x15343a4849709d2 0x278c689448b8f06 0x1af2274c48b1922) (w 0x122c02d84e918b6 0xd9c22f86490286 0x1da45fb8c910aea 0x1e0c2a687490eda))) (q (q (w 0x122e633826486cf 0x23c2274c9d50cd5 0x1fec711848b0486 0xb0c0b4875306ce) (w 0xa14532862482d3 0x225a282c57504da 0x14144ee81830926 0xb243778c270c92)) (q (w 0xad40b48367058e 0x2ac274872a8a0b 0x1bbc4dc84830c4a 0x122c613817f050a) (w 0x1fec0b485750366 0xd9c2828b0d01a2 0x15c43de806882d3 0x1ec44dc8171034e)))) (q (q (q (w 0x15d40b4805b0ff6 0x19aa0b4c3670a0a 0x1414586816901da 0x2e340de416986ce) (w 0x275c24981851326 0x2774132836700f6 0x12940e641bd86ce 0x122e7048366839b)) (q (w 0x1ef2274c89102dd 0x1b9a282c5710aea 0x3cc11f45139022 0x35522a6c3670916) (w 0x12e63fd84b9058e 0x15d402d850500d1 0x12e40d3866102e2 0x122c0de89b9032a))) (q (q (w 0x15340b4855306ce 0x13a42498aae8a0b 0x26e40ca81b3030a 0x14140de83670916) (w 0x26e40ca854d0972 0x5a42a981bd0916 0x122c11f80ed06ce 0x1554377416986ce)) (q (w 0xec44db41bd8d8a 0x146a25cc3f30917 0x373436544e98796 0x124a282c011081e) (w 0x15364ce83c51ada 0xd9c28d80ef16e5 0x22ec1e581691176 0xfca2c1c16906ce)))))) (q (q (q (q (q (w 0x1cae04a861f8ade 0x146c28f85471a3d 0xd9c2b7872b0762 0x160e0b485831a42) (w 0x160a395ca3706cd 0x367c2eb8da90502 0x160e0b481bd1a3e 0x175e28d84091369)) (q (w 0xa042c183c50e56 0xd9c2b78d1f037a 0x160e0b48d9f1176 0x160a3c1c7f708e1) (w 0x15543674583902e 0x1ef60de8c490272 0x347c204872b0a09 0x15bc2a3472b82d2))) (q (q (w 0x347c2c1826d102f 0x13a22c1c72b02d2 0xd9c45d85830a3e 0x2004690416982d2) (w 0x13a645d83670f7a 0x160e31a85550c91 0x4f46cf88891175 0x1cae093812d1a42)) (q (w 0x1cac2c1845f09d1 0x2bea274cdcf1176 0x15942de472b8592 0x1cac23880f1055e) (w 0xc7a3dec4e906ce 0x1cca400cc6d0aa6 0x154c6ac485b9946 0x216c40088271a0a)))) (q (q (q (w 0x2d52274c7bd09d2 0x1a3402d47bd86ea 0x15ae059856a8d1b 0x37ea42dc28313b5) (w 0x13f4663489181c2 0x1fce16e87f2912f 0x3042478c2d513a9 0x5c576491989fa)) (q (w 0x26d62778db6924b 0x20e24eac13117b9 0xbfc17b483985a6 0x16062c0869285ef) (w 0x1502495c4fb1255 0x14cc1fa45418a66 0xd5e026835693af 0x11e24edc01714e9))) (q (q (w 0xa8c65a447985be 0x10a608584288547 0x28ba16fc2df180d 0xe6c54d49e387ca) (w 0x28be1698e3893ff 0x3332006c2d50019 0x13c441c42d385a6 0x20e616e892a85ab)) (q (w 0x2802019c1350065 0x2bc119492b89e2 0x10a609984288467 0x34024f1c53313c5) (w 0x172c0084a658736 0xabc2b4844494eb 0x15bc53783f29537 0x157c28d83b107ca))))) (q (q (q (q (w 0x49404882af06ce 0x2bee5bc86ee95db 0xad4274857505ca 0x2d561578169123e) (w 0x1345aa83cb06a9 0x2bb6076836715da 0x348c209827b0971 0x175404b83670ade)) (q (w 0x2782240c48102d2 0x120425cc0f115f2 0xf2c5c9448195da 0xd9c07884b9013e) (w 0x2c1c57d44818902 0x13a42ba82af056a 0x120469181690baa 0x154c3b0448181da))) (q (q (w 0x1d8607288f48973 0x1b1a30fc40f0c3d 0xd9a576c7050aaa 0x103c4db88bb0796) (w 0x347c13b83670ade 0x373c0b484811a4a 0x120624081bd0902 0x2741d8861f1b9d)) (q (w 0x5a469284811a42 0x151c1f285048c3f 0x9dc30f851b0a3e 0x34940de83670ade) (w 0x3002282cd1f02d2 0x348a30fc2c70586 0x1aaa57cc3670796 0x16f41b34b559226)))) (q (q (q (w 0x112c6c4874e96f3 0x102469184e916f2 0xd9c2de8d2296f3 0x2be428d85050aba) (w 0x20443314af986ce 0x103c2748b14971b 0x21e413b86bf15f2 0x2ea657c81691727)) (q (w 0x2ea42078b150de1 0x2be40b4887909d2 0x251e4a386549753 0x6041048c6f03d9) (w 0xcc2fc8a991802 0x151c04e8575081e 0x15bc2ba8c2100b6 0xcc43985468067))) (q (q (w 0x2e341f2856f0a26 0x13a40b4856f1752 0x149428e84930a3e 0x12042828af90a36) (w 0x38dc35a403386ce 0x2a6620786e68a27 0x2e3604e856f07e6 0x15d42e580d112fd)) (q (w 0x2be428284e9171a 0x1ad24bfc0330762 0xf944398b8d9906 0x25fe274816912fe) (w 0x25fc434840f0cc5 0x21a657c848109d2 0x25fe0b48af91726 0x1aac373840f1225))))))) (q (q (q (q (q (q (w 0xec4434894712fe 0x2be424081690066 0x1aac2748aba8067 0x38dc373486982d2) (w 0x21a457c84e90896 0x21a40b48b5490d3 0x244a434caf91532 0x122e1b3856f0916)) (q (w 0x25fe1b385bd0a09 0x2be427481690a25 0x122a289c97f0896 0x2be4434851304ee) (w 0x6c00482168917 0x172c2378a73057a 0x1904539c2e5100a 0x15d4245840f0dfa))) (q (q (w 0xa3c27483670a06 0x9dc4bf845f0a0a 0x122e57c88690a26 0x164c2e08201074d) (w 0xd8466182f3144a 0xe84336420188a6 0x194471b84850402 0xaf420786650cb6)) (q (w 0xba40e280330caa 0x251c2ba865905ca 0x5a42408af90916 0x1cac316866309d2) (w 0xce28284810916 0x71633585530cc1 0x1924100c2c919cd 0x175428284e9142e)))) (q (q (q (w 0x120401981c502d2 0x1bec53942f38aa6 0xd9c281857504ee 0x1754282828f09d2) (w 0x71457c8afb02d2 0x122e01982f30902 0x13a424582010c7d 0x175424081c50a0a)) (q (w 0xce01982f302d2 0x5ec254849311a5 0x16342d1825303ae 0x140c2b785750b2e) (w 0x8061b380330022 0x16c678854d03d9 0xb4100820303ee 0x43408780910132))) (q (q (w 0xba415e82bf03e2 0x44274857505ca 0x15bc24e83670066 0x13a42ba893c83ef) (w 0x17541e289b68403 0x442b7820103ee 0x7de1b381690066 0x124c18a807712c5)) (q (w 0xf144ce87750806 0xd9c01980111126 0xbce0f884e28403 0x13a42ba8c430219) (w 0x7dc20480330022 0xd9c01980110792 0x5642e3867283ef 0x5760b481f702ba))))) (q (q (q (q (w 0x80420e887115ed 0x247c13b8d250baa 0x5a401980111126 0x3bc55541f786ce) (w 0xf142eb82008903 0xd9c01980110ade 0x324c28d448b83ee 0xcc00888bb0792)) (q (w 0x57424581c506ce 0x154c31f415d83ee 0xb24527449d8c92 0x574245849d1176) (w 0xaba245cafb02bb 0x2bda24ec48b01e6 0xf1428d849d0ad2 0x122c1b380330022))) (q (q (w 0x8020aec15d037a 0x348c245cd1f16f2 0x29741c6415d82ba 0x1e540ae449d8f0e) (w 0x7dc17244e39176 0x138c15a8afb1a46 0x122a0fbc4e90aea 0x147c1008409102e)) (q (w 0x440fb83c50a36 0x367a271c3670066 0x138c54d8d2504f6 0x122c4d2851b0f7e) (w 0x3440fb83c50402 0xcc008889302ba 0x19020aec36702d2 0x89c45d41f781b2)))) (q (q (q (w 0x1214373416982d2 0x122e6fa86ce8403 0x138e30882810db9 0x2d92274c52f18d1) (w 0x1b22282c915033e 0x144e32e870f01be 0x2baa2b4c0df110d 0x24c5bb458d8792)) (q (w 0xdc61b886f48b27 0x1aa22cbc9470ce1 0x9dc3b845c199fa 0x151a2ebc6bf0de2) (w 0x2c543b845478f56 0x337a3c3c71f0e9e 0x1efc43047958146 0x365c2cb82e8902f))) (q (q (w 0x66c4ee48618cb2 0x1212434c17f113a 0x317c33148878f56 0x21860fd8860913b) (w 0x185a469c1fb05a5 0x1c6a49ec6af145a 0x1d4a4bfc66d0086 0x23f24dbc7370aa6)) (q (w 0x71225cc1770972 0x49c4008139190e 0x20041648afb1176 0x8ac0ae41c59176) (w 0x23f60f288bb1003 0x285e6788c5b1a45 0x57411384b90ba9 0x137a25cc8bb03ca)))))) (q (q (q (q (q (w 0x31a20e6c4d9039a 0x289637884eb0736 0x20ac527c12717cd 0x1b9c2f781410c6e) (w 0x1434107886e8283 0x29762818487092a 0x29ce37884ed0dd9 0x19a254ccd4f0e35)) (q (w 0x1b0254dc6bb013a 0x259a55dc6a90aa2 0x259e0b6816702d6 0x2bae36285510de5) (w 0x2be639b85570da5 0x17e2520c4091481 0x179432086e7027e 0x1bc41cb86e0827f))) (q (q (w 0x5245f2848a8bcb 0x2a6a5aacc891a7e 0xfcc1f88913102a 0x205614c874687e7) (w 0xfce1f883f31835 0x1d0254dc82f0909 0x19c25bcc6dd0aae 0x2c45c9c6090502)) (q (w 0x2ea6136826517fe 0x2c725eec0b11825 0xa8a5fac2070412 0x117c3c0806b0096) (w 0x372c5af80c71a1a 0x39c04287b108ca 0x11c41648c050cce 0x49c2fb801317ea)))) (q (q (q (w 0x2144d4406b82ca 0x33cc64e8b0a8547 0x2efa035c06b08e2 0x26a611483c90f3e) (w 0x1b5a585c4ed0ea1 0x365a5afc6d909d6 0x9040634bbf80ae 0x311c31a40c7819a)) (q (w 0x90661986cd01ae 0x1b825fbcafb14c9 0x225a5ffc63b0576 0x1cc0804c018606) (w 0x336c3594c0780fa 0x304e0218ce89823 0x306e181885f0865 0x3086336812b0c95))) (q (q (w 0x154c1a283ef086d 0x18da613c0431b2e 0x50c3a74c2d8502 0x1d3c0a586049867) (w 0x193c0a786049887 0x30b66168606988f 0x9cc5978c990b15 0x1dc4374c4984de)) (q (w 0x2ac4374c598452 0x319e248878898bf 0x100a642c8f30ff2 0x3121ddc3bb0836) (w 0x22b46c283971466 0x2fec48a81a51762 0x10241fd823d00e6 0x1f34233851d0376))))) (q (q (q (q (w 0x163447f83c91772 0xbd41a6885f0e3e 0x22c456a84910ebe 0x2ed4568423d8ee2) (w 0x50c30947cd862a 0x190242fc6070c3a 0xccc1804a338276 0x30643624ad1962e)) (q (w 0x210412b8a7f005a 0x247c35580930736 0xca41e94b178c26 0x95c00480370653) (w 0xd8442080b9016e 0x1ba41cd84851b12 0x15ac20c86770dbe 0xe6c58b805b0126))) (q (q (w 0x247c35586f50c26 0x37945c186ee8013 0x16c4538ac30dc2 0x1094376839b1072) (w 0xe6c51843d38a9e 0x1bb435585350a9e 0xe6c4648c688ad7 0x28c414489f89463)) (q (w 0x1aac29a854f0ad6 0x2045cd86e68513 0x17bc37081270566 0x47c14488a7008e) (w 0x2f2425e4289824a 0x125c6ef834507a6 0x79c0dc86e10dde 0x69c0168503114e)))) (q (q (q (w 0x21641c9820087a7 0x46c204849709ae 0x20e43768a310862 0xa240d383d300b6) (w 0x140c1cd86ab0a6a 0x49c092802d0a9e 0x6dc5f84201823e 0x1bbc27b81e28513)) (q (w 0x5c40f3805b0512 0xe6c0d38dd91442 0x494100802d0dd6 0x153e0588b0087a7) (w 0x894144c2890565 0x153e375854f1bb2 0xf4c372883312c9 0x8fc379854f1522))) (q (q (w 0xf2c1f143d38162 0x173c37843e38dc2 0xf2c22483410a9f 0xf8c373802d01de) (w 0x15ae27786f087c7 0x1b12419c22b1659 0x153c3734839924a 0x112437083410a9f)) (q (w 0x259601683cb12f6 0x196401684711071 0x12b44b280f30c6e 0x13ec25843e387c6) (w 0x2b1c26f44ad82ee 0x180409a866c9073 0x2ed418049658de2 0x262437a4a3196a6))))))))) (q (q (q (q (q (q (q (q (w 0x2c5e54a8612958f 0xd9a5a9c9890dc5 0x25ca5c1c15d0456 0x37c21b43998732) (w 0x2e6e6da811092e7 0x1a25dac5110ad9 0x142c3924c1986ea 0x127c24d87350eb2)) (q (w 0x103c1f8449b83ca 0x141e0ea8506893f 0xc630080310cd9 0x1ca43b389890e8d) (w 0x5a60b481e48a17 0xaa392cdeb0c39 0x1d2a015c16b05fa 0x321e33687298272))) (q (q (w 0x186031806101fd 0x1d2a031c34d12ed 0x139c5da4c919b1e 0x5ac6884bb58992) (w 0x2f943674c9382ce 0x7945068af897cb 0xa9c03d84489933 0xd9c0f283511326)) (q (w 0x2a424c9c7b11832 0x25f424a4a9181e6 0x2f8c0b7894b12fb 0x6dc58d8447182e) (w 0x7941a889931522 0x7940798c1906ce 0x6a44e649939832 0x2fc21883130cfa)))) (q (q (q (w 0x112c4388dc10666 0x7944b3835115e6 0x5720d4c99306ce 0x6a411483cb13be) (w 0x2c6e05f8be493bf 0x30664c9822910de 0x124428c855d1769 0xb522aec15d135e)) (q (w 0x7242ae4bb582e2 0x8a44ef8c190376 0x13720d4c1a91326 0xd443ef851b0ace) (w 0x6a4114815d0796 0x15764c98b1a8377 0x6ec114815d0922 0x6a4114815d121a))) (q (q (w 0x15862b08af28377 0xd9c0f2835109ba 0x369a0d4c1a90376 0x5a42ae849100f2) (w 0x25ea0ddc1a903ca 0x6ec26ec07b00ee 0x8a40ae41a98352 0x6a60d481bb86ce)) (q (w 0x217a2aec3030bc1 0x159e09381491116 0x345a486c1ff0c91 0x2dcc28b4993921e) (w 0x31a24efc7890796 0x2c425b9cccf16ba 0x190260cc26d07d2 0x34cc31e864f1022))))) (q (q (q (q (w 0x20428c851f0792 0x192a31ec6371832 0x157c28748118a02 0x13bc288863a9833) (w 0x145c5b9864b09d6 0x8ac31a85570452 0x277c31f863d0a3a 0x12dc0d182ce8a2f)) (q (w 0xcf40d284c68c7b 0x20064008582867b 0x27ec2af87b11715 0x2dce1e4822b0a36) (w 0x2e2c051884d0c0d 0x18fa303c6470c9e 0x1f45558baf0aae 0x181c28889fb022a))) (q (q (w 0x18cc6208b730c6a 0x193c32283c9017e 0x124c26486470c96 0x13043cc46078a2e) (w 0x30b43f58b108c7f 0x425b9c64f04da 0x1904327840f0c0e 0x193c25484c10a92)) (q (w 0x191c24888008c0f 0x2432400c5170c0e 0x145e40085170922 0x145e28b86070c8d) (w 0x181e093880f08e1 0x145e31b8b730a2d 0x365c07680ab047d 0x200600b863516ba)))) (q (q (q (w 0x1fbe1e487ef080d 0x333c6998647015e 0x193c40085170a56 0x2ff46cb45178c96) (w 0x10c431d480196ba 0x31a427684ef0c8e 0x193c32685291002 0x192c28b83c703ca)) (q (w 0x4405182670416 0x1024327840f1342 0x2fc4580420b8c82 0x200647189a301da) (w 0x19145ae8d970156 0x2d72486c0170c6a 0x18d448680bb11ca 0x6cc159490d802e))) (q (q (w 0xa140768d8b044a 0x866055821911c6 0x2394580828913d1 0x191410c80ed044a) (w 0x2ac32288010156 0xa2605f86408433 0x2006055807d10de 0x49c3208b150c95)) (q (w 0x2004453811f0c76 0x192a400c0ab0416 0x24343278529035a 0x145c32686350aa2) (w 0x26865ef848491c7 0x86440088e30c61 0x2006278864a8433 0xb42b381750c69)))))) (q (q (q (q (q (w 0x192c0fd87fd0c0e 0x18bc32186411002 0x2c44319890d0c72 0x4fa0bac6370432) (w 0x5d43188127144e 0x11c02689a08acf 0x102c09246078416 0xd9c2a8863501e2)) (q (w 0x204428b864d03ca 0x14a432085670c0e 0x82c32785170c9a 0x18dc10c8b11121a) (w 0x19020bac1750c62 0x18d42a882198a02 0x193c28b864d0a52 0x8622b3c90d0416))) (q (q (w 0x193c28b864d0a52 0xd9a105c90d0416 0x145c2b3820b1bce 0x82e31b864b121a) (w 0x2c440508b6b0511 0x193c105826d185a 0x13c4469420b8c6e 0x7040b088290c96)) (q (w 0x28405f8cc91b16 0x18e4317864310b6 0x30b413681750c5a 0x2c44327827f04fa) (w 0x82c31886370c82 0x24343fe864a82c3 0x18dc105863102c2 0x12020b0c17508e2)))) (q (q (q (w 0x14d40e5875f015a 0x5d6297853b0022 0x8f20e0c0490fc5 0xc041e484670ab6) (w 0x14bc3af87cd061e 0x72c248853b0022 0x82e12488210a6a 0x82c3b683451221)) (q (w 0x9240ba8d1d0a5e 0x1b740708ccf115a 0x1f8c38f812501da 0x1d7c410853b0022) (w 0x4405682490a5e 0x2b452942198a76 0xf245e48406847b 0xd140168577015a))) (q (q (w 0x208410c823d0e3e 0x14ec00885350396 0x3474297820b0eda 0x19c40bac24902ea) (w 0x69c150420b8a5e 0xa2663c838e8433 0x2082240c44b08fd 0x53c21e45178492)) (q (w 0x6fc159443d808e 0x18742b9874e837f 0xb243fd455b8d6a 0x181e05f874e8acf) (w 0x9aa317c2e70de5 0x1a94360817f0156 0x1bcc6cb8a7d05a2 0xacc0e48c2302de))))) (q (q (q (q (w 0x5c36d875b055e 0xb4411286c08c63 0x18c400b86db0de6 0x1b6c0768d9685a3) (w 0x240c168c2d1002e 0xd9c4bd81e48c63 0x1f364748c688c87 0x20d23fec1ad0edd)) (q (w 0x6a463448018292 0x23e465e86a49023 0xa043b948298de6 0xa0637986291052) (w 0x1bca314c4d50e39 0x792414c6a51aba 0x190a41ac3670686 0x11b2469c0f31c8e))) (q (q (w 0x1254722802d1c76 0x1d3436d8d6701aa 0x1b040f2836711f2 0x238e414871d0352) (w 0x7943ad80f317b5 0x238c414871d06ce 0x240c01688d29207 0x1c740d486c111c6)) (q (w 0x20a60f288f91052 0x18a40f2845f1069 0x1c2434388290c9a 0x1bcc0fd88f90eb2) (w 0x72c2788c690d4a 0x1122314c6a505a2 0x1d665288687974e 0x2222314c6290edd)))) (q (q (q (w 0x18a4337828102a2 0x6a461c82d29053 0x23e41408e33014a 0x180c0fc86290cde) (w 0x6b435284f10de6 0x20a416881cb0ede 0x7943fe41f98d4a 0xb440e586a503f2)) (q (w 0x23e46bc848483f3 0x1d943b984ef0e3a 0x8d2140c76f09da 0xc0439783cd081e) (w 0x1ecc1c78313062e 0xe7427f86030096 0xa041c983a50742 0x1c740e5875b0e12))) (q (q (w 0x13b43b2877309de 0x72e3a681f90ede 0x1dba11ac0f315d1 0xe0a140c76b09d6) (w 0xf3658a839707d6 0x2fa27fc23910dd 0x9b413b86c1192a 0x1dcc47c81f90912)) (q (w 0x18c436d80290c9a 0x2044bd46038de6 0x1a1a314c1e506ce 0x18a438e83970102) (w 0x2504079802d165a 0x18c41b381e50c06 0x18ba326c76f03f2 0x19340f888f905a2))))))) (q (q (q (q (q (q (w 0xd9c0fc8235056a 0x7e6301863103ca 0x72e0fc82810396 0x12ea0fcc37d0909) (w 0x1d320c9c19f0326 0x73c60f41cb8396 0xa060268b98846b 0xab2168c0ed07a5)) (q (w 0x6140f48c0d046a 0x4bc26e8cd0846b 0xb410385ef00a2 0x4a4088412f8cb2) (w 0x14402c805d01fe 0x146c209897512f6 0x2df41218a8f0dea 0x19643718613025e))) (q (q (w 0x1ec05780a100de 0x2e3c01680770156 0x6141cd88c103d2 0x244606818d0d8a) (w 0xd4c5cc405990de 0x1ec0c2848312f6 0x166437805900ee 0x25d202ecc650dc5)) (q (w 0x24402c805d116a 0x184c03d81850906 0x29da02cc86f0142 0x4a60e5805d89de) (w 0x1b844bd8bad0dc9 0x1bc431e84870252 0x61403e808110c6 0x72c02c820f0d8a)))) (q (q (q (w 0x1b8c347818d15d6 0x8a402c4129915e 0x22a42b58e00825f 0x1e470589f90dc2) (w 0x1640978aeb0252 0x1a3c0c2818d0d8a 0x4a60c2863c80b3 0x1a3c02c84971941)) (q (w 0x2440508b9a825f 0x13432c822910de 0x144097868f0736 0x6140978be90bde) (w 0xc0c4da418d8d1e 0xe940a08ac68487 0xc5c37185ef0dce 0x67c45f82430dc2))) (q (q (w 0x71c2f786f1041a 0x6140c681ed1182 0x1dc48341418d1e 0x1f2c4ee89b91132) (w 0x4bc02c802d0dd6 0x50634781850282 0x4bc10e80af10dd 0x1a3c103820916fa)) (q (w 0x38b4371418d8282 0x8740ae86f5031a 0x8243788b7d09d6 0x1bbc347839b040e) (w 0x6360a0812f00b2 0x120c3718e2d0de9 0x12c6ef822902ba 0x4bc0a0818d03da))))) (q (q (q (q (w 0xe6c347818500b2 0x5061a08a2280b3 0x29ca0c6c98d0a35 0x31a20e3c4f100b2) (w 0x13ac49442438a6a 0x185c0708b1286a7 0xdf6513860d09fa 0x10d21e9cba10395)) (q (w 0x16a223ec37f08fa 0x2d52227c44d089e 0x187469e81271b56 0x27ac30c448390be) (w 0x2f9c612860f1712 0x120c1be81271a7a 0x187469e885f084a 0x38821bec1270bc6))) (q (q (w 0x120e3f383010622 0x39408f807b0fed 0x217c093837d0c36 0x72a25dc61d1a7a) (w 0x267c2f545a9933a 0x1c443bb8dd68bc7 0x180e02d85f90e96 0x156a16cc97b05b1)) (q (w 0x25c35f455b80ce 0x1d2c5ce80978c4e 0x147628e81ca8c1b 0x383230cc8d509b5) (w 0x186e33883750d26 0x7ac0f882e70de9 0xad41ba86930c36 0x38ac07680d10b3e)))) (q (q (q (w 0x7ae07380ed0ce2 0x186e0f288b502b9 0xb402681110ce1 0x296a317c3750d26) (w 0x1bd415a83750d26 0x89415546318c5e 0x7ba326c63103d6 0xdd4349862f16e2)) (q (w 0xaac107864d0d86 0x18ba318c1eb0c62 0x13433886f5026a 0x4d64b4804b0c0a) (w 0x13b4159862918d1 0x2cdc1ba86930ece 0x1cc2317c1eb0ee2 0xacc04e808113f2))) (q (q (w 0x2443178b6b0d86 0x1343388b8f026a 0x1cc209ac96903d6 0x38ac4fc8631013a) (w 0x73c16286710316 0x2045fd86c3114e 0xacc59f822500f2 0x4d609a81eb0b3e)) (q (w 0x62e09a8b371269 0x23cc6b881851441 0x7ac09a818b1376 0x62e59b81ca826b) (w 0x14620e7cb8b0395 0x7ae11587891832 0x33a317c2671b11 0x131e19e84c70346)))))) (q (q (q (q (q (w 0x184a318cb2d00b5 0x1e9c5fa464d8976 0x72a103c2070412 0x2ecc338466f9162) (w 0xf161e281ca8d4b 0x72a10ec21d0395 0x14940e542238446 0x146628c81ca8a4b)) (q (w 0x72a28dc51b0395 0x140c29344918922 0x8ae11581ca8a4f 0x72a24bc503092d) (w 0x14440e545158a2a 0xf2e1e581ca8a23 0x72a1e4c3c90395 0x140c1164227844e))) (q (q (w 0x8a611481ca845b 0x72a360c5031151 0x140c24a46db931e 0x1bce4e381ca892b) (w 0x72a384c9b90395 0xc3c0e5471d93f6 0x1cbe3dc81ca861f 0x72a398ca6d0395)) (q (w 0x286c0e5474d9516 0x1d9656a81ca8eb7 0x72a3b5c7750395 0x28dc0e5476f95fe) (w 0x1dd655081ca8ee7 0x72a3bbcb510395 0x194c0e5478b8f16 0x1e9e59e81ca8ca7)))) (q (q (q (w 0x72a287c50f0395 0x1fec0e547b9941a 0x1ff655781ca8ff7 0x72a414cc5d0395) (w 0x2aac0e548359386 0x88611081ca90bf 0x72a220c4410395 0x25140e54115822a)) (q (w 0x22a650a81ca9133 0x72a2dec5bd0395 0xcbc0e547eb8fd6 0x22be66c81ca865f) (w 0x237a458c50311e5 0x140c6b848b58a06 0x234e6b981ca917f 0x72a46ac50319c9))) (q (q (w 0x140c6e0446788ce 0x238e47f81ca91bf 0x72a479caa90395 0x140c69545238a46) (w 0x1fa63f481ca91f3 0x72a33ec5030cf9 0x140c49a47898f12 0x3de07b81ca91ff)) (q (w 0x72a481ca110395 0x11840e547e18fc2 0x24364d581ca88c3 0x72a488c9610395) (w 0x2e940e544238846 0x24d658681ca9253 0x72a034c0690395 0x15340e5423f847e))))) (q (q (q (q (w 0x79628181e48a9b 0x72a1b3c50306cd 0x1e7c0e548939126 0x119623281ca8f3f) (w 0x2aea4a0caad0395 0x140c01449458a06 0x25864d481ca8053 0x259a2c6c58d0395)) (q (w 0x306c0e549678a06 0x21a643481ca92d3 0x72a2b3c5670395 0x1fbc0e5497598ce) (w 0x263651881ca8fdf 0x72a11ec23d0395 0x140c24d43e387c6 0x25f6281897c8937))) (q (q (w 0x72a419c8330395 0x31640e543bb8776 0x190e2818642931f 0x72a4cecc290395) (w 0x2fa40e549a193be 0x18a628186289347 0x72a097c503025d 0x6340e5416382c6)) (q (w 0x72e0f581ca831b 0x2de20f5ccb30bdd 0x1b62281cd4704ee 0x32c463449a99016) (w 0x2b8458583009357 0x2bbc3bf81cd069a 0x26d62988c68839b 0x1f8a4dcc0e1027d)))) (q (q (q (w 0x157c28c49bb809a 0x310463449c38c3e 0x27761b38c68938f 0x1b924efc3c506a9) (w 0x1bac1008de5132e 0x1bae2b28af68403 0x101c5ac891703d1 0x271c10086eb1586)) (q (w 0x257409388a71882 0xacc040859f056a 0x80605680ed0492 0x1bbc17282770ed9) (w 0x31042cf82b50402 0x271a100c95d024e 0x2b448bc8a71be6 0x80610081b901da))) (q (q (w 0x3ec20180bd02ad 0x8ac28783c90106 0x494023895d0402 0x23a100c0ed015a) (w 0x2f41ef80fb048a 0x2c1a041c4030106 0x132448b408f9882 0x2f6056820101da)) (q (w 0x8ac28783c90105 0x2f2041c0ad12ba 0xaaa05ec10b0416 0x2c0413681e71236) (w 0x37641688db1044a 0x2574092812713ea 0x2f607680bd015a 0x20cc57486eb03c9)))))))) (q (q (q (q (q (q (q (w 0x2f605e80ed1706 0x1b5a07dc0ef170d 0x31a2122c6c909ea 0x79463442ab91fe) (w 0x1ccc207874087bf 0x15fc27b805a8dd7 0x2444378cd48aff 0x1d3c559864e922f)) (q (w 0x114471b491b8dba 0x27ee639873a938f 0x1682482c02d1209 0x5241be45a18742) (w 0x28365be8c4b06fb 0xaaa508c2430d7d 0x10246ff4a15883e 0x4b44de4a1b8d6a))) (q (q (w 0x18cc35a8a1b1447 0x289e6c486b49437 0x36242288af70d65 0x286e50d86330812) (w 0x286a518c3a10909 0x286e35a86331446 0x251420f88ff1c01 0xbea50dca1b0d52)) (q (w 0x2b444ee42fb85ea 0x1afc58a86af1632 0x2a7c20f84090d72 0x112c50d80110a66) (w 0x277631984510d66 0x4f432a88890c1d 0x277409ec127025a 0x277631984510d66)))) (q (q (q (w 0x18cc204813d1b11 0x1504359413d93ba 0x4454f841f027a 0x14cc1ef413d9436) (w 0x4f609e86b487bf 0xb2422f80750205 0xa40f280eb0fee 0x1e3c50a49dd827a)) (q (w 0x7c5f9478f93ba 0x161406e810f13bb 0x12146c48323089e 0x1aaa50dc92d0136) (w 0x146a1ebc9f507ae 0x20140084a2380fa 0x1bd4619864e946f 0x296e62186f494a7))) (q (q (w 0x32245f2814b1b41 0x18d40a186ce94db 0x3645cb4a8b8d8a 0x7de0fb87329543) (w 0x11fa554c2dd18d1 0x524519447f873a 0x28cc5f686e69467 0x50c3234a338c9a)) (q (w 0x217a323c7470dda 0x2aae2d4878900f2 0x1f2c3454aad8d72 0x1534628802d178e) (w 0xc041a5834f0d5e 0xc0c196841f07ba 0x195420388350a36 0x16f4077807700fa))))) (q (q (q (q (w 0x1ae43f084450682 0xf5c513432d878a 0xd2e196844b0812 0xf144fe84dd0925) (w 0x15361a58835155a 0x1f861a580771069 0x1aa44e0845f0c65 0xf5c5bb868b1066)) (q (w 0x15343578091065a 0x20d43f080ad0caa 0xc54438454d8696 0xd2c3b58aad0926) (w 0xcb62a6832d0d72 0x16fc1a4835f08b9 0x1df41c189f1003e 0x10941eb86ad0ce6))) (q (q (w 0x1afc1cb84ef0992 0xf5c5c6401f8d6a 0x7c196801107d6 0xd261da800e803f) (w 0xd2e1b38ad103c9 0x1aba1afca9f1429 0x10241af834b1906 0xd2e35a86b907ae)) (q (w 0xbec09e81530f1d 0x12141d285eb0696 0x1ad41eb84090d7e 0x8ee11d822c827b) (w 0xd2e17c84a314b1 0x24b21afc82f1c0d 0x2e3435743eb94de 0x192a2a6c87307ae)))) (q (q (q (w 0xb4a2dfc6d91566 0x2441694035806a 0x42c423868c8bd7 0x1a3c35384130d32) (w 0x2ec64586a30d2a 0x2ac60a468b80b6 0x1a2e432869d0d16 0x328424b80ed1581)) (q (w 0xa06140848c8d1b 0x204c18c8c1f0195 0x1e4039861f0326 0x2ba40f4873f009a) (w 0x125c0dc87f1165a 0x32e34580ed0502 0x167c30f85631675 0x50c28041938372))) (q (q (w 0x36fc5be8b451a9a 0x167c59f8161192e 0x3b44fa8c410e7e 0x2df42808d4c8633) (w 0x247c1618c97024e 0x2e04493812114de 0x3104076831903ce 0x6040c9836713ea)) (q (w 0x1a3400885330196 0x153c37040cb8d16 0x79e5d7875e8327 0x18841be88eb0ead) (w 0x166c3a286931c32 0x5ac00b86d31b62 0xc6639b816702da 0x38642258bab0c41)))))) (q (q (q (q (q (w 0xbf43a283190ef6 0x36c42cd869306ea 0x5c36984a51676 0x5b40b3816b0942) (w 0x2df459a81191b2e 0x4660b5816d02ce 0xc6625384a11931 0x1294250835109b1)) (q (w 0x1946d5802a86fb 0x10c310866702a2 0x11d42fd85e1005a 0x376c6268da5060e) (w 0x128459d805b0492 0xbf41d68119094a 0xdf438a839705f2 0x5ac2cd87570e8a))) (q (q (w 0x3842015c16702da 0xbf625284a11676 0x12643e884d51639 0x59c5be87010d06) (w 0x16c17e816b02da 0x46425284a11676 0x1ae41a5837d0e2a 0x2cec02d81fb0056)) (q (w 0x2df408c84a50942 0xdf40b5816d02ce 0x230c333402b8eae 0x7ec30c802d0086) (w 0x12942508b3b00b6 0x5b40b38b7d0232 0xbf61be871502d6 0x313426d81a70fe5)))) (q (q (q (w 0xac17e86b91bb6 0x128459d805b03f6 0x5b40b38b7d094a 0xae3ab811902d6) (w 0xac4b383cb193d 0x5dc2e3875e8057 0x376c107805b189a 0xc644498b3b0d72)) (q (w 0x128401581e515f2 0x5b40b38b7d094a 0x2c1a015c11902d6 0xad467c86450286) (w 0x1d4c2aa87450232 0x1ee45be875f0d72 0x129c1b3816d1926 0x59c0b584a10056))) (q (q (w 0x15b421d850e85fb 0xd9c6498c9f05fa 0x129c0b6802b136e 0x14c4634802b894a) (w 0xbf608c805b09f6 0xc664498081193d 0x5b40e684f11805 0xbfc0b382f90942)) (q (w 0x7363ab81190946 0x313217ccbb5096d 0x12840b6884303ce 0x464251816b02ce) (w 0x14020f3c7570056 0xc2a17fc277081e 0x1f4432285fb01ca 0x2df409381430296))))) (q (q (q (q (w 0x1d140b5816d02ce 0x5b40b38cba8697 0x19121bec11902d6 0xad415d856d08be) (w 0xd2c0f38b4506fa 0x59c5be84a5094e 0xd2e369816b02da 0x112c67785a11c0d)) (q (w 0x105415a82b70ada 0x1264253850106fa 0x4643808683094a 0x14d43ab802b0e8a) (w 0x5b45be8b450ebe 0xdf60b5824902ce 0x1f445068a550bf5 0x5b40b38b7d0296))) (q (q (w 0x313220ac74502d6 0x1ae40e688431102 0x5b4393841506fa 0x128c0b581670942) (w 0xd2c39b83190da6 0x2df417f875e839b 0x4640b5816d02ce 0x14cc3ab802b0e8a)) (q (w 0x17ec02384cc86fb 0x52c3e88a0d0c8a 0x79c35c837d0286 0x5ac0b6816716fa) (w 0xd2c39b83190e8a 0xbe43a841cd839a 0x2df425184a105fa 0x1d5c0b5816d02ce)))) (q (q (q (w 0x1d4c08c805b035e 0x129425081cd17de 0x59e18c86d302d6 0x12843dc85290ebd) (w 0x1d7a0b5c167094e 0x5ae0b586b90a5e 0x128459d81ff0ea5 0x1d5c0158119094a)) (q (w 0x1d5c71e816b02ce 0xae015811902d6 0x1d1a08cc14b1861 0x1c943a541679ba6) (w 0x5b629983f682d7 0xb9a0e6c1390de1 0x2b1c37341e79302 0x1cf4276873885f3))) (q (q (w 0xc663d486f485fb 0x421a5c5110a31 0x24418183fd07ee 0x106c3f2437d8762) (w 0x31a21fdc02b07f6 0xac18043fd8052 0x105601587be8603 0x21c221dc02b1329)) (q (w 0xac20044998056 0x128601589f68803 0x5ba251c02b0f5d 0xac3c0416f8056) (w 0x11660158458894b 0x1f8a253c02b1595 0xac49b44b78056 0x136e0158950899b))))))) (q (q (q (q (q (w 0x265a2a7c02b12c5 0xac1ea459b8056 0x168601588ce87ab 0x2c822fdc02b10bd) (w 0xac3f446198056 0x191601588028c43 0x2792333c02b1219 0xac59346838056)) (q (w 0x1a360158d0a8d17 0x2fc2347c02b0fcd 0xac24e46958056 0x1a760158bda893b) (w 0x2632351c02b12d1 0xac0e046b98056 0x1b4e0158ad08383 0x3ea380c02b1375))) (q (q (w 0xac0c440fb8056 0x1c5601588168313 0x2aaa241c02b0905 0xca405c402b8056) (w 0x31a205bc361016e 0x14a4385425184a2 0x1ab411f8d8f0653 0x1f4c36f809104a2)) (q (w 0x29421b0c2e10dbe 0x1054333472585c2 0x18541e382f7134a 0x5dc4ea86f90e06) (w 0x89c37d86ad100a 0x1b7c0ae83670aa6 0x784264872506c2 0x15fc1708c350d8e)))) (q (q (q (w 0x27455242e183aa 0x15fc4b542f78df2 0x2bb417882ed14e2 0x196a1b0c6c70992) (w 0x154e17682eb1232 0x40a333c49f0df1 0x2532392c45901d2 0x1c9e17782f10aa2)) (q (w 0x1cde17782ed12e5 0x1bdc17682eb1231 0xbbc175849e8e7f 0x1cde2ab8736893f) (w 0x1bea3a2cb090875 0x1cdc32d47518e6e 0x1d4e25f89848e6f 0x12b617882eb0959))) (q (q (w 0x1df437b88d30ccd 0x1c1c17782ed05d6 0x95404886fd0e16 0x1b7c16e8277041e) (w 0x5741b3856f0e16 0x199c3ce87028ccf 0x1c1c27882f105d6 0x171a333c4c90ade)) (q (w 0x4e437e47579202 0x13c43338c688ebf 0x1c2a333c70705ba 0x199e333877b8a5e) (w 0x1c1c3c0c4f11551 0x1d7c174478f8a6a 0x1d7e38381fb05ba 0x1d7c32d8a0f1485))))) (q (q (w 0x1e3c0f282770e0e 0x1c2c13b83bf0e16 0xefe38381fb05ba 0x1b7a256c4ad0e05) (w 0x16521dfc691077e 0x1d7e38382f105d6 0x162c25f82370a89 0x1bfc0b881731252)) (w 0x6c42d387570cf2 0xa3c00081a70386 0x1c143af870304ee 0xc2b50d22))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,254560123620234042940260205742488478474283),(1,1787965338231586822),(4,581886830197262881222199607327),(6,18278913346430690420807794767205490702),(7,807172572689278726433099333704),(8,1753174),(11,516155),(12,508960090112647185),(14,145657469730896578290034604044681839108122),(15,71032472395981558443851799),(16,1040451924875927702),(20,102265118482547),(21,124259512541298),(24,711647913478316047),(25,128654806835287),(26,3712052372728416219391132348710929),(34,193138595101796550231355113478),(43,118209916428351),(44,127005874454574),(45,11677450286),(46,531487985532264507),(47,4464643547774251884569),(48,63173310847859545213141137),(49,8670987641972487307438),(50,62870562861605474578579596),(51,1035927976296177703),(52,102816619053134),(53,6899870500373311791134),(56,990895282853224588),(65,968376734893424754),(67,7859258829188887683222),(71,544971293066715168),(75,819738702582046743),(91,1115163859590176738422176077900127124339113990),(93,12416393279),(94,118210050777247),(95,15436537953),(96,7600842272125008134288),(99,7969808679346279465096),(100,55616786528941771532173456),(101,69823362131476081516896302),(123,995415378846400626),(124,824246153520562329),(125,1040451924875534486),(126,4464544447139758333984),(130,8117346603139205382289),(134,279240771163602966),(135,279240771163602958),(136,279240771163570190),(137,279240221072211982),(138,16375799922),(139,549504033443430435),(140,508960090381361169),(141,8523413693780991590574),(148,1040455771153162415),(151,1040432126954569774),(154,932347938948333688),(155,86871620321313),(158,119309226369078),(159,10470162465),(160,8375736107266084790314),(162,292764765258981393),(174,15704932475),(176,1277980),(177,8671010163818981802098),(179,128658296397920),(180,128657491681403),(181,5608355186743536115744),(182,517961791406915606),(183,12081004712),(186,10671284279),(188,8671005662968670707854),(189,10847144907794660253702),(190,5963300801112129927959924936359976),(195,1040455772025569454),(196,5903665253401217867913),(197,102815746965618),(198,7748465774756885626994),(201,113254664241166),(204,128658296397888),(208,265729972281491478),(212,13893034107),(213,123314123386405015691821122),(214,549504033309048879),(221,15704973435),(222,128655343706176),(223,56523849896095909200216214),(224,8523364149783822516369),(226,1053962167827308577),(227,100612898152512),(229,15168135282),(230,61579160985631),(231,1035946125620854898),(232,842269349196808334),(236,34760712756848120325087279),(242,14630740083),(243,6420115491735554457632),(245,100065222270992),(249,113260167282721),(251,981870487116668955),(252,4095614081911188881423),(254,579412158749327772184790482958),(255,549504033309417534),(256,532370740631857067337764913207),(259,54408192818277211983061025),(261,7986405406),(266,1378164161762459699),(267,34456821090472030252384262),(268,770182610449481754),(270,100617462112370),(272,124257364779122),(273,12148170866),(275,102816619585650),(276,12282388594),(277,12550824050),(278,837769598330101875),(280,85769423691809),(281,1035946125621125294),(282,69823841746828046554751146),(285,851282596369686643),(286,1040449725315407986),(287,842273745968218226),(288,8043618172539943247899),(289,549502383840280631),(290,1053955574985515066),(294,294663884419202946561789394975),(295,4390617853758443618327),(296,4501500984032693116951),(302,102816619552880),(304,508942496047685664),(305,4361089480953107879933768672477198),(307,945838393240854617),(312,11053922031468704976763639736124109587891098009634),(320,8523413693229088161951),(323,101717040857255),(324,62871780463769990797197343),(325,981871590655082529),(330,304567404733485990960005644319),(332,8255234144),(333,770182610516664370),(334,549472143847866394),(335,481918149437243418),(336,549471593488007194),(337,6936818032816577257612),(341,819722210109145150),(359,127008760987814),(360,968376736504078400),(361,453131393155261185790444830734),(362,508942495175229478),(363,1058472916629209118),(364,581898014901191381109397733520),(365,409860003831472142),(367,1012654901440759694338514198542),(368,279806790116250537957490155534),(377,96218407903247),(379,963835195940069407),(380,47834125041696),(381,14564303000),(382,126458467835994),(383,20273181399470013918718412642582978592),(384,14228750536),(386,17115838912022843758725403590038470662),(389,788217906391629969),(390,1058460275534569670),(391,124259244089458),(396,8043618172537527869462),(398,86871888371745),(399,1053928081825996833),(400,7748434238013682426006),(403,7600409874877156548640),(404,7986896963),(406,986406528108871734),(407,86869069914142),(408,4501298320399321505818),(409,1058466323519627465),(410,70726661885388345387114522),(411,65289705903524282327285908),(412,432381302046842912),(413,1012665177679282912195445588002),(414,1908873),(415,113260301500449),(417,129207382008015),(420,6612357719400096767539256075337800),(421,1017927327185518698),(425,64878770217019),(426,1053962723422486682),(427,70730646931632093517963423),(430,4501442453181932240922),(431,927820694585835552),(432,102266259202115),(433,8707921672962785812686),(435,15704481907),(440,10604183585),(443,302090920856209824533436432410),(446,116011832631414),(447,495439944778072134),(448,495439944778072078),(449,495439944778039310),(450,495439394686681102),(451,292766414593564689),(456,1053962173465280654),(458,544988886527975456),(460,436897547668365329),(461,524351),(463,117269494288329120636485649),(471,995409330659524750),(473,160629894382547443879281153818676974141446),(475,1522279351986061395),(477,968391028141899890),(479,842268795547967543),(481,1058466322915647630),(482,120410953375858),(484,14430134386),(485,14698569842),(486,279807697917595551329597710350),(487,62266542601553249636319264),(489,1058472919313989746),(490,977399330801049742),(491,12214255649),(492,130306960482474),(493,1035927977369919527),(495,981847948068053054),(496,1103511116020621519),(497,1058466318552809536),(500,14161477815),(501,7895891073919074623510),(503,2231280483056645078669690939850766),(504,531473140380483654),(505,569514684466311556304588169298),(506,531473140380385302),(507,531472590289027094),(509,8006855315719552426126),(510,6862895925440354828350),(511,87421510402063),(512,968389382297403545),(517,1058448728514576535),(522,119311441690777),(527,119309226336310),(528,932346290217803935),(529,1053945128820097138),(532,35666890756857258307739673),(536,127008090284239),(537,1035945575864393792),(538,549489738181591066),(539,549489187821797402),(541,995413729243439254),(542,968370137823682705),(544,1058466321506164850),(545,120410952949902),(551,117269494288334069109948482),(556,121510733349021),(558,508960090381475872),(560,846779546565058674),(561,56220658931238753836417056),(562,12550643826),(563,1099007517198532722),(564,436899747228549137),(565,292764765259038737),(566,436881601528569878),(567,391843957598109727),(568,10604478497),(569,517963990832963654),(570,463918595744325646),(571,8295720949409932432608761187901454),(572,2914833287466285522966),(574,2474726347773955364283272279629850),(575,508960090381549645),(576,121502545150032),(577,7933054828629254725777),(578,53332220182560),(580,292766415130460189),(581,102264782405665),(582,1040455770481934478),(583,194621209395299),(584,129208120270962),(585,15705358563),(586,15436898419),(587,15705333875),(588,14832853192),(589,981902374430728293),(590,1067469673812541582),(591,545000432608141379),(592,7933050324479871901896),(593,127008761249990),(594,14832836817),(595,14832697501),(597,129206509478058),(598,1035892789977997359),(599,6044430440735662447284741625708582),(602,127008761389254),(603,1040449725315334286),(604,8634112174265387573287),(605,83567246057496),(609,128658297176175),(611,8597155625830064529556),(614,986402131404865678),(618,20438908871767922594345081297543888927),(621,120410617757896),(622,129207314800791),(625,837753097937174585),(628,549505682375163959),(639,8523229028602338467990),(640,2474746159650508610282520186388512),(641,8043618185731868467257),(642,1040455770481967273),(643,1035894992423862319),(644,968389930844643440),(645,1035945568885145632),(647,103366643630194),(648,134704066871402),(649,8043708259925788049435),(650,124808731189362),(651,15436013623),(652,134155586650226),(653,134154512908402),(654,124258908258418),(656,117570471175457090184601610),(657,118211795632242),(658,16443154546),(659,134704402956403),(667,3837386685927263756335),(670,123314861355260900778098742),(671,1058448728514699406),(672,517974436394754110),(675,5608355198841587105848),(677,55314923963835207737901088),(678,117661570089014),(679,120410617741466),(681,86866720743471),(684,14610375311811408511034),(685,69519949927283933579821103),(686,896269657999597593),(688,15906595018),(691,842273747042017394),(692,36876185511350615042121759),(693,7449731136),(697,4464503913093844484121),(700,4538444013425616412704),(702,129207784546474),(703,11677851755),(704,463919145969770518),(705,1053944577856069660),(706,1751936541212622854),(707,1035945575932575886),(708,1769950939722104838),(709,14315123789751604543522),(710,124259243876466),(711,1823994135250550790),(712,1842008533760032774),(713,2914833287466285522969),(714,544997684231815238),(715,100066161795102),(716,4243188036150737166358),(717,8523382168583801094294),(718,3187015),(719,12617998506),(720,995413729243398294),(722,3350823),(724,1017933926738837618),(726,70730683775565250262589585),(727,128657021952174),(728,3252579),(729,14647165200672710262850),(730,127008090284233),(731,15052993570294320398402),(732,4206317070399367184467),(733,972895730301067417),(734,120960977428594),(735,6862891418540984459346),(736,102266795671609),(738,517946946456313882),(739,544971292731129894),(741,391843406298734618),(742,3579078213603831308302),(743,508960089509019662),(744,824258249557745814),(746,1053962171786944566),(747,12214730809),(748,414381198463688735),(749,3579024168757156331537),(750,396364600662482975),(751,4464621029226963206169),(752,436896997308817433),(753,55011437963718945912832032),(754,113256207884352),(755,117661569572942),(756,100616052662426),(757,453119302236781511120410304526),(762,117657408823312),(763,10604445729),(765,986406526230118514),(769,7600842263874777890858),(771,15436537976),(773,87421241901089),(774,65893172468450493094101079),(780,986399382491603098),(781,1040451374784331899),(783,124807254859944),(784,986406528176308338),(785,981870487184056384),(788,932343539492151411),(791,7748308117429081047072),(792,8670811985640677687342),(798,127008761127078),(799,36574175471427284665638967),(801,945869731537051763),(802,8670956116774760267930),(803,126454307012641),(806,10200817688),(809,8080646800015688802418),(819,58828368830511),(823,1062978720179241074),(830,963872583094001753),(833,4482848325663525781442146834940040),(835,66196436950026726450782222),(837,995414828620832910),(838,98967926169768),(839,116562259992721),(841,639039),(842,842274846687944858),(843,460561452939969891843472580658),(845,1058432781971808286),(846,1058466322848104590),(847,720663362091008142),(848,6973414248747798872089),(849,71032288036674493754171456),(850,711652310518538270),(856,126458199982199),(860,1058472920589369458),(864,7986896960),(869,117660227149882),(873,1058466323519627468),(877,986406529451376754),(885,119852807954519),(889,1017933926604423282),(896,8523364149784896331926),(900,842273746773524594),(906,7933018773990558343304),(910,945869733147590762),(912,119861129699418),(914,8080574727575089422484),(915,531487982445092919),(916,61577013501983),(917,120409074057373),(919,1058473471284658290),(920,968391028410359922),(923,86867526049851),(927,113254194339871),(930,4482944900100228582884642285412378),(934,101167351980146),(936,119851264204831),(937,1103510009931546680),(940,4442367671264627556832459066957838),(941,124259109585010),(943,8121016387),(944,986375740105891990),(946,1062978720179503218),(949,986407080079966322),(951,16376414322),(953,118761685704818),(954,120410080764018),(955,124259378307186),(956,9664077871),(957,7986503735),(958,508960089509019718),(959,15436726383),(960,549504033308991535),(961,986403777719517217),(962,113813010628689),(963,113257751445536),(964,15167873138),(965,972895730905194610),(966,119859250684011),(968,824246703410585742),(969,15436464239),(970,7932928700348474990728),(971,1058459725644046478),(972,4464580493531110973495),(973,118761685926041),(975,1040449725315604594),(976,571996609764109536384212213782),(977,126451421356128),(978,126454038577241),(979,120960977182834),(981,10201464921),(982,932355637073027214),(984,12617998487),(985,1058459725644292241),(986,837722313356206107),(987,119311240405144),(989,8043618172537729196065),(990,15704383567),(992,968376734893449369),(993,126454038265912),(994,542264285204920222572702072854),(995,126458199482487),(996,15435948139),(997,1053944579131490446),(998,1053937978504560702),(999,87971601817742),(1001,292751570045681678),(1002,6161744005855139651682),(1003,549504033309384766),(1004,119859250684016),(1005,963872580207853600),(1006,1053944579802652841),(1007,1058466873409683663),(1013,101167351930994),(1014,1040455772025577647),(1015,1040449723704721522),(1017,463901001410535466),(1018,100612830650426),(1019,120410617389210),(1020,15436791927),(1021,846779546565165170),(1022,124256962101362),(1023,981870488190722141),(1024,4464548950738848653329),(1026,391843406298734606),(1027,36574175502955779451183151),(1028,127008761372879),(1029,85769423659067),(1030,114363101986887),(1031,10738720910),(1032,932345736099381310),(1034,15436046432),(1036,8375353294700285845542),(1037,481918149437308975),(1038,12214788183),(1039,14362787959),(1040,15436529783),(1041,932333094467453073),(1042,7969822188495894134929),(1043,102816283877533),(1044,134152768118898),(1045,10604380193),(1046,102266258858047),(1047,13825605713),(1048,63229100089406),(1049,1058448728514576498),(1050,986407080079573106),(1051,968374535870169230),(1052,581900130225916991576710963214),(1053,10201727009),(1054,4464643552723061112888),(1055,544997684231733304),(1056,436879402505281550),(1058,66498631664601462463430801),(1060,102816283861146),(1061,968361891486441614),(1062,4464621029226963197977),(1063,113811198836895),(1064,87421577068602),(1065,292766965087731744),(1066,1040455772025569327),(1067,4169401059852140388369),(1068,1040449725382910154),(1069,12282405017),(1070,67078128926767),(1072,55011954472535414842589214),(1073,12349530278),(1075,113261912449102),(1076,8670811988390866919538),(1077,117659958960192),(1078,963870386419859479),(1079,1040432131183337622),(1081,117659958714422),(1082,4169243410226689130510),(1083,120410684514446),(1084,12214599737),(1085,14362271840),(1086,117660227395642),(1087,117658348347422),(1088,63229301415995),(1089,113260301770782),(1090,103366643802285),(1091,684608722521686048),(1092,120407261962393),(1093,102815075917977),(1094,4464643520833666670617),(1095,2398355985748178763801),(1096,100615985537169),(1098,986391133402873998),(1099,360331405596942367),(1100,1058472918307479666),(1101,8560329705972183711912),(1102,927828391099752463),(1103,34156212980569307139530766),(1104,941311152100073542),(1105,1062978718233223343),(1106,680108422301745210),(1107,932341340804694166),(1108,1058472919582457970),(1109,12214788160),(1110,12214788192),(1111,124806247628911),(1112,14362271859),(1113,118209849516210),(1114,126458199466099),(1115,100615985537177),(1116,968388282987126926),(1117,128657491705979),(1118,128653464559646),(1119,15436013683),(1120,1040432130981970062),(1122,8486340029205837258813),(1123,833201668345823249),(1124,113261375512640),(1125,8671005645374336917646),(1126,120410952958111),(1128,35665710034614559717924886),(1130,113257684557902),(1131,4058499894839288782862),(1132,118761685950647),(1133,14430150809),(1134,15704383591),(1135,102262836715616),(1136,8486340030308973068315),(1137,124259243843698),(1138,102816686727321),(1139,977394931881607310),(1140,15704899695),(1142,128650310320175),(1143,129206173802669),(1144,391848903789723673),(1145,124259512279154),(1146,716158662750707862),(1147,968361341596418201),(1148,837756400364838942),(1149,4353683833214512390166),(1150,15705260155),(1151,12214788211),(1153,103366643654770),(1154,113812741693455),(1155,102816753819802),(1156,8634058125027915120782),(1157,33249407921889691792883726),(1159,299617459219596615550576746528),(1160,118761685508210),(1161,396364601467789343),(1162,1044962122311000233),(1163,571994192503022884788084400151),(1165,837755300651688018),(1166,986403779665871002),(1167,12215058489),(1168,1053944579064004651),(1169,120410080534685),(1170,265729972281516046),(1172,1058473471284396146),(1173,4501550551669362114607),(1174,517963990832963606),(1175,1058466322848465038),(1176,436896998114123801),(1177,837756402579406875),(1178,846779546565034098),(1180,8634058125027579388063),(1181,96216797241383),(1182,510086307918688286936800813088),(1183,4169256927623446388768),(1184,990912329042026610),(1185,1040455771153162409),(1186,837769594504372278),(1187,819742001720664094),(1188,481935193277063238),(1189,1058470172078719165),(1191,113254932553775),(1193,120410617757855),(1194,120410953302203),(1195,927828388952268815),(1196,65289410557456870878118033),(1197,4353868498943659786262),(1198,118210050654367),(1199,120960977617083),(1200,1053960524197716082),(1202,86871083188257),(1206,7785332210516859183202),(1207,806210858115325990),(1208,549504033309024303),(1210,129208119681138),(1211,1058470170803519662),(1212,87421577265242),(1213,1058466323049865370),(1214,8375664083211111284851),(1215,927828392173494287),(1216,95667175825457),(1217,128656685785135),(1219,1040449725517127703),(1220,544988887064903712),(1221,972895730905194646),(1223,1040432130981847154),(1224,1040449725315760270),(1225,2474753587291223978450729214271520),(1228,118211594494102),(1229,1035946125889749142),(1230,124257364795506),(1231,508960090112655377),(1232,15168397426),(1233,100616455315570),(1234,120410617782426),(1235,963872585039945786),(1236,102265051283517),(1237,927808601366970415),(1238,126456253759655),(1239,1035928531555958934),(1240,986391134678106271),(1241,1035928531287408799),(1242,549502383840616510),(1244,87421577461793),(1246,12214255646),(1247,896278454763905098),(1248,265729972281516054),(1249,851283145856974962),(1250,129207314784410),(1251,4464548965035184226333),(1252,292766414593589277),(1253,553978492321464352),(1254,1058466322915647686),(1255,4538335941879778246681),(1256,6715263390866586460175),(1257,63173938059685388611739663),(1259,517962341498273814),(1260,977343248056573984),(1261,29319845736439718850330655),(1262,36876480659258539616886795),(1263,8634062633025789968498),(1264,986391685037965471),(1265,65893172495472089247703110),(1267,409860003831472150),(1268,1053945129088696474),(1269,549499633517707319),(1270,481939042305957930),(1271,129207784399021),(1273,4464404830053214715921),(1274,12215115830),(1276,1040449725517127830),(1277,128657491091546),(1279,7600842271569211555862),(1280,549505682375499838),(1281,129207784661197),(1282,129207784562893),(1283,788217356233130129),(1284,932332544308986001),(1285,101167351988383),(1288,6715164345214251679806),(1289,12550774954),(1291,70730203781850436070662176),(1292,127008761110697),(1293,11145232413626115765875190319543683994872231231519),(1294,4243142982560129671199),(1295,680106769611423799),(1296,118210050842790),(1297,134154512719986),(1298,67078129016896),(1300,87421510402081),(1301,436899197002973213),(1302,4169256924873861890073),(1303,304564381902401096526481186848),(1304,508960090112991264),(1305,10470228001),(1306,3578947591070816616470),(1307,963800558974787598),(1308,4464621029227030503494),(1309,927841588997636143),(1310,788217906391285776),(1311,995357646566055968),(1312,977334451627892765),(1314,83571004612695),(1315,2914864812663677116442),(1316,3793251339715486174726322009661454),(1317,517974437468495934),(1318,10201276503),(1319,100615985537057),(1321,10469965857),(1322,968370137823649937),(1323,6715299425711926149152),(1325,9664659489),(1326,562080092648846046909522927698),(1327,3948013091778883608607),(1328,8080583716078418067488),(1329,7933054830278254051511),(1330,100063746310208),(1331,936862535235526815),(1332,1044962121573015718),(1333,4501415417289308979229),(1334,981886983012835361),(1335,14362542169),(1337,15435948096),(1338,963800558974787610),(1339,64878904459323),(1340,113812809629815),(1341,981868288160776281),(1342,516143),(1343,517946396499173398),(1344,67078129041455),(1345,1058466322848489614),(1346,87971601817753),(1347,129207784300717),(1348,101167352135839),(1349,102265050841121),(1350,3210012722241076453390),(1351,103916131229862),(1352,120409074098346),(1353,117657945636953),(1354,10671595673),(1355,4501537040870077489214),(1356,1035941171509780551),(1357,927820694585802784),(1358,11031603344631304355874),(1360,4243161000257375363101),(1361,299617156619161784526542594073),(1362,117655663566870),(1363,3357663238224448061471),(1368,100617193644201),(1369,436899197137412125),(1370,7449870383),(1371,3210012709596625575950),(1372,252563344724350999822212349958),(1374,698105774689484831),(1375,118207567044691),(1376,1058448729051619482),(1377,8670987648019868377263),(1378,64987511112390551941013536),(1380,972895731106177177),(1382,8375371313497579864114),(1383,118761685827735),(1385,752164363649351735),(1387,1040450275608436886),(1388,4058639516323945988113),(1389,120407194804366),(1390,698125018559299658),(1391,130305953980587),(1393,113261912383542),(1394,118761685434439),(1395,114905475383328),(1396,1058449279075868826),(1398,128655343706179),(1399,15705358447),(1400,127008761258150),(1401,14765744330),(1402,1035914782559707169),(1403,120960977658043),(1405,128657491189824),(1406,120960977617053),(1408,102816619479190),(1409,65288746528717261354746001),(1410,436896997979717657),(1411,4464404833902378016800),(1415,4464643538427195088921),(1416,819740898450939932),(1417,932332544577454225),(1418,508960090113040416),(1419,87421711024152),(1421,1035947773546389627),(1423,8080642292014457733263),(1425,128655075237994),(1426,1062970472500002995),(1428,100065759207481),(1429,14564376781),(1430,1058448728716075162),(1431,117269494144196338226946082),(1432,3357699267022003896351),(1433,436899197540114461),(1436,6604483882421463040082),(1437,1062978719843836079),(1439,102816485294234),(1440,1040455773166624918),(1441,127008023109787),(1443,436884901942657053),(1444,680106771759169623),(1445,120409073991837),(1446,65892286822053728135725086),(1447,128655075172406),(1449,7895751452434283102240),(1450,981886983549706273),(1451,1035927981598785678),(1453,8670987648019868508330),(1455,128655343607866),(1456,4353895519991332724758),(1457,1058470170803527855),(1458,1040428282691272873),(1459,819738700904136727),(1460,3357586662186302021646),(1461,1040432681274695830),(1462,100615985512590),(1463,932345739924988058),(1464,6161743979463571816470),(1466,126457663119438),(1467,355810211233259542),(1468,119859250684024),(1469,1044962121573064870),(1470,98967590600768),(1471,128107534688406),(1472,102815008759950),(1473,15705006203),(1474,549505682711101502),(1476,118208238706845),(1479,101716571013289),(1480,6862481561285260869664),(1481,711652308370792478),(1482,436899746691678225),(1483,4243043903368260198426),(1484,1040455773099507878),(1487,100616455323807),(1489,8043483010116975058966),(1492,7932924208287813410846),(1495,549505682576826430),(1496,15638143161),(1499,1035941172181123134),(1500,71032915316044996990574763),(1501,531485235276660795),(1502,842260002139545633),(1503,14429921343),(1504,64878568759355),(1505,644071377401937999),(1506,927841585306673206),(1507,7600878300365559554063),(1509,963869287847886967),(1510,4169459592354651783182),(1511,4501415429385480650778),(1512,6309281904905026920462),(1513,4353827965996922167366),(1514,508942495779250208),(1515,436899747497443360),(1516,3793251339715486237786613404139551),(1518,968374535332282392),(1520,824246703410593945),(1521,103916131229846),(1522,119859250684000),(1523,100616052662429),(1525,515045623493308057539496787994),(1527,8707921672960638042284),(1531,1053962171786838080),(1532,4464621029224748613657),(1535,927827290380279867),(1536,896260311613825055),(1538,129205234262191),(1539,990890335050899596),(1540,120410080764061),(1541,3800470679781707800623),(1543,15436537920),(1544,8043618185727237677083),(1545,27505977274564523627634717),(1547,103366643867802),(1550,549504033309188158),(1552,711654510548230177),(1553,102816485359770),(1555,3204893096527730084613490517205018),(1557,8486430115490425069607),(1559,128658296397871),(1560,508960090381090833),(1562,481917598943272974),(1563,927828391167139870),(1565,128655343706227),(1566,698092029250625558),(1567,247715023680618510),(1568,516151),(1570,517946396499173414),(1571,725166959234351120),(1572,528136512374640449199211136474513553014818),(1573,98967590600800),(1575,1035927977906790439),(1577,292766964819157017),(1578,1058466322915647503),(1579,69822218100018308717183008),(1581,4464621008333423632416),(1583,1040432131183337631),(1584,355810761995763743),(1585,292766415130451997),(1588,67078129041470),(1589,4501275802401721540637),(1590,981870487184031777),(1591,644050482989621270),(1592,4464648029931456340016),(1594,963853889651212320),(1595,644062579161038879),(1596,644064778452729887),(1597,13825335403),(1598,4058693567217867997198),(1599,126456051982423),(1600,1058442131310518414),(1602,129206978830455),(1603,86868935319585),(1604,119859250683968),(1605,95667712679960),(1606,824254950418817166),(1607,6715326459404452364314),(1608,549504032168222767),(1610,127005942538415),(1611,103916399558752),(1616,127008761110703),(1621,6715119293819445829646),(1622,62266395036612806949855264),(1624,13825335343),(1627,927820692370874383),(1628,846779546229489707),(1631,981870488190181403),(1632,8670956116771672571968),(1633,123314123386407213708361757),(1636,127005942538409),(1637,3357573159633824243729),(1641,3579060199205053390874),(1642,8043744286519219970071),(1643,436884901741330463),(1646,66498483964537087903039633),(1648,8117382631936224346265),(1649,69519949783159397037760543),(1653,510078448794078675869901717566),(1655,544971292731113504),(1656,128657491189872),(1658,927841584031473721),(1659,680079280008585230),(1661,126454441369630),(1663,927843786075037774),(1667,113259361976353),(1668,102262836715584),(1671,126456051982451),(1675,549504033107746863),(1676,1053955574985613390),(1677,1053944575439527979),(1678,119858982215770),(1679,128655343706232),(1680,1053944577990287390),(1681,128657491189880),(1682,1053944579600900150),(1683,1053944574902657067),(1684,7600896314764337471503),(1686,837748703783444496),(1687,981886983952359454),(1688,102266796171322),(1689,117658214129692),(1690,83570400698401),(1695,981886983549706264),(1696,7986872375),(1697,12214788208),(1699,981886985562972214),(1701,684612570140893207),(1702,98967590600816),(1704,932332544376094865),(1705,927825092632322126),(1706,981883686357368922),(1707,837753100084912186),(1708,128653464518689),(1711,14362271856),(1712,702645112270495777),(1715,8670987648569691291822),(1716,128655343706224),(1717,1053968769125146726),(1719,3579078210305027989529),(1722,126456320417850),(1723,120410617757875),(1725,7986897008),(1726,126451824091248),(1727,1040450275608486038),(1728,4501487472134567878682),(1729,981897980947685454),(1730,968390482211307670),(1731,128653061865505),(1732,53332488683552),(1734,963857189662777374),(1735,549504033309073455),(1736,963853890657984601),(1737,126458199466096),(1739,1294399),(1740,120408805474463),(1741,837753101829955608),(1744,981886983012835344),(1745,711654510547968025),(1750,4464630033127280664598),(1751,126457662529632),(1752,968376736504078399),(1753,62266542407908912563437600),(1756,1035947773545898086),(1757,126456320352314),(1758,15435948128),(1761,102262836715632),(1762,14362214489),(1763,102262836756595),(1767,128655343706208),(1768,4169401060405050613791),(1772,118210050850999),(1774,896282853884354658),(1775,128656685785152),(1776,15436021871),(1777,119857371365409),(1779,71031291772808704465240096),(1780,120411020517559),(1781,4464621008332886638617),(1783,113261912113209),(1784,15436013632),(1785,15705161839),(1788,963870384003596350),(1790,1035946124346056878),(1791,121502545149984),(1792,67078129041467),(1793,102815008759953),(1794,126456051982448),(1795,53332488618016),(1797,116010759012502),(1798,644048833722179610),(1799,8117288054694580789388),(1801,981897974974726225),(1803,851247953900666912),(1804,102816619372607),(1805,529893348768790933456128565262),(1806,581888342203303770540000665626),(1807,549504032906395695),(1811,8633580662093150281742),(1812,5829675564537491963918),(1815,833266547921461360),(1816,981886980864598043),(1818,549502383840256055),(1819,544988887400505376),(1823,549504032906371119),(1824,4353823459647710224415),(1828,508950743660183566),(1830,4464621025927757422624),(1834,8596727727235715833911)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2568065 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x33412a80b50c29 0x119c28c837d041e 0x15142a4851f0812 0x12fc19e81270922) (w 0x5c41e989290c7a 0x13c416e800103ba 0x124413b870703f6 0x1a44385875f0e06)) (q (w 0x7ec16e82e30e0a 0x1a4438582770e0e 0x15bc385827705d2 0x1c1c36f81fb05ba) (w 0x61df86910cce 0x1dec38387810d21 0xbac3be40018002 0x1df437e40b585da))) (q (q (w 0x13c45dd86fa82e7 0xac24884ac8363 0x1c1c34882dd0362 0x1dec1b087050d8e) (w 0x1b1c3bd87270002 0x103c37e40018002 0x14ec17782eb07e2 0x438581b18df2)) (q (w 0x8de2488d668003 0x194a16ec4910235 0xf141a884db0666 0xbac2ca870a85c7) (w 0xd86383870305e2 0x5ca1bec7d70e05 0x1c1c1dfc2ed05d6 0xd0a256c6f707a7)))) (q (q (q (w 0x1bdc1a888a307b2 0x79436381b907a6 0xf66000855106ce 0x8844f7850502dd) (w 0x6c2282c4910372 0x155c38586fb0056 0x424885050d8e 0x2bb4115815c8363)) (q (w 0x6c61b083d90362 0x14320ffc1ff0e09 0x1bea1ecc2ef05e2 0x229c06880ef086e) (w 0xbdc552865b0122 0x6c400082ef05da 0x1b1c6b7865a85ef 0x2b430a86fb0dfa))) (q (q (w 0x12dc1fd892f0816 0x2d0c18b84310002 0x1bf2205c36105ee 0x12c32d85f10032) (w 0x4383840b009a 0xd8417b84310812 0x40b986f68003 0x7fc38382ed05d6)) (q (w 0x662087070362 0x20b9c4910055 0xbac1f840018ef6 0x2d403441b185de) (w 0x7fe37e80010d5a 0xbde00088110d59 0x1c141f8c49111e5 0x435682f709d6))))) (q (q (q (q (w 0x2d437b81a906fa 0x1ab40ff86c7002e 0x1c2a05ac6fd0002 0x1be438380b50a5a) (w 0x1d1470683c2816b 0x344077865b0272 0x1bf436f87df12f6 0x1bdc34980b5078a)) (q (w 0xf4c37b896107a6 0x2d600086ad016a 0x1a20ffc52d093d 0xbde00086ad07a6) (w 0x1be438581ff0df9 0x1b1c05a875083ff 0x1e7c4d7437d85ee 0x196c058804d0452))) (q (q (w 0x1bdc00086ad06fa 0x2b7441b437d83fe 0x435682ef05da 0x1bec17b86c70aae) (w 0x1cdc1be81ff016a 0xbdc36380b50df6 0x1c1a05ac707077e 0x18520ffc69109e2)) (q (w 0x5c36384111c32 0x1be45e980010d5a 0x15ec34986c71b62 0x1ab417782eb002e) (w 0x14cc0d842f78002 0x1df438341b1816a 0xefe1ec80b486fb 0x6c60d8840f0e15)))) (q (q (q (w 0xbac0d4837d0ded 0xdf600086ad05da 0x83c1be8329077d 0x12c21bec0b50dfa) (w 0x2d417882eb0a62 0x308c163816e87b3 0x79436380f113c2 0x1c1a205c0b50aa2)) (q (w 0x102c1948411835a 0xf64381886f0d22 0x994135819502e2 0x6c437c80b106fa) (w 0x435680b505ee 0x317c0ff41b18dfa 0x7fe0d880010d5a 0xbde0d884ed0e0d))) (q (q (w 0x7fe17b81ff0e05 0x7fa17bc49f0e15 0x6c42b885771672 0x6c605a82ef05e2) (w 0x1cda0ffc2bb18d5 0x365c20842f18362 0x8437c43298362 0xd8405a83290a66)) (q (w 0x25ea194c2f10df6 0xca4048807b187a 0x6c432d81391b2e 0xbc437d86fd0dbe) (w 0x128422242f18d8e 0xbc439f4329869e 0x154a178c1b10cb6 0x129442c437d8362)))))) (q (q (q (q (q (w 0x23bc34a43d98862 0x25ec60b8b0107d2 0x3cc1a880010d5a 0x102e178837d0dee) (w 0x241c31c82cd02dd 0x2d0c2288c170306 0x362458082251166 0x196c09c84310812)) (q (w 0xd8437e86df0362 0xb3637d80010d5a 0x2f3c16480d1182d 0xbb438589c70c72) (w 0x6c432d813905de 0x1ab437d86fd0dbe 0x1bdc16686f90002 0xb36178840b06fa))) (q (q (w 0xbb600080af0d59 0xbac176816d0df1 0xbb604880b505de 0xbac0b642cd859a) (w 0xb820b6c0b505de 0x6c432d813903f6 0xb438386fd0dbe 0xb861b08705096e)) (q (w 0xb8437c853305ed 0xb3437e80b505da 0x6c60d8865b0e7e 0xb3617482f30221) (w 0x14cc70589f90df1 0x2d4437820f077e 0xd840d88691030a 0xf4c37b80010d5a)))) (q (q (q (w 0x5b405786f8816b 0x435680b50122 0x2d40d484ac816b 0x2b02000c0010d5a) (w 0x8a43ad40b581e6 0x6c61a6830082db 0xb8601c80dd021d 0x3872175c25d0db1)) (q (w 0x2d41b342ed830a 0x2fc46f40b583ca 0x19f205ac0b505df 0x237c58a84091bd2) (w 0x2d41768cff05d6 0x6a42a8836703ca 0x42c694810e816b 0x2d402d81a90aa2))) (q (q (w 0xbb60988478816b 0xbc61e380af0b35 0x4cc6c442338466 0xf1c07d899a85e7) (w 0x79407783fe85ef 0x116c1e385a086c3 0x16821bec1e515e6 0x99c58a43bf8872)) (q (w 0x371c67f83c707a7 0xa423888df1b86 0xdf41a881e506c2 0x2bda1b0c36703ca) (w 0xd9c0f2834f077e 0x7941b0895506c2 0x2bdc2b287b086c3 0xbca1bec36103ca))))) (q (q (q (q (w 0x366c22588df0832 0x2b405184450cae 0x7946e383c700ee 0xbce1b0837d0aa2) (w 0x14fc0e88b3f02dd 0xc3c18041d18372 0x100a1b0c4e509a6 0xd4436d437d8792)) (q (w 0x21e1de808687ff 0xaaa205cb850ce1 0x10c67b441183ca 0xc5c2ee80108873) (w 0x2bc010445b8606 0x38444880c088f3 0x10bc08940c18156 0x44e2b88043070a))) (q (q (w 0x146209dc13b0911 0x57424889290ea6 0x95412b820f02e2 0x1f42fd442f8a5e) (w 0x1ae224fc8fd02ba 0x128624888351406 0x129618086b915ad 0x24540d28bb10189)) (q (w 0x2c545f7816f024e 0x88c03987d91772 0x238c28e8be51b06 0x102417a83c90b1a) (w 0xd342be837d05f6 0x129425084e50eca 0x127e24f8491061e 0x2ee45f7818102dd)))) (q (q (q (w 0x1ccc53586ce895b 0x114470944b18dce 0x2ee2269cd89090a 0x150c3c3450d85ea) (w 0x151658a88668a87 0x58425885431a86 0x314093855f020e 0x14340b781a50346)) (q (w 0x147c2568929097e 0x1474233822300e6 0x1e241e4858d11c6 0xd941be82fb0812) (w 0x69c3b2834d06d2 0x129417a857d09ca 0x127c248830f0942 0x10401d8584820f))) (q (q (w 0x208454041a38002 0x12da0d2c1d50f26 0xd9600882238122 0x1d2a1b4c1db05d1) (w 0x102420a830d15ce 0x189c0088d7f062e 0x1afc0488093013a 0x345c47483690222)) (q (w 0xda628385d703aa 0x2ae2250c14f0d3d 0xfdc206801b0016 0x14cc4968111021a) (w 0x1fd21fbc001076a 0x269c2c0440d802e 0x2ac09144a58022 0x12c605f86ce895b))))))) (q (q (q (q (q (q (w 0x12fe05d82390519 0x5c36e84e31079 0x1aa2286c39b0af6 0x12c662080170962) (w 0x2ac43184bf10dd 0x1aa425881851b2e 0xe6c4168c41002e 0x5fc3ee8862897f)) (q (w 0xe6c4168c410d52 0x1b322a1c017097e 0x135c1da886f1aee 0x2e3c24880ab0022) (w 0x150c4318943177e 0x20b425f817f1b2e 0x310400b86a90736 0x29405884a48a87))) (q (q (w 0x5fc6cb82690122 0x20b462086a9097e 0x9a636a80170736 0x143420644a5802e) (w 0x12941428bbf134e 0x1aa425f85430daa 0x268a252cc41002e 0x5c35484bf02fe)) (q (w 0xe6c4168d971882 0x1b5452e82808a87 0x269c2a180ab0a1a 0x15ec2ba8285177e) (w 0x20b425f817f1b2e 0x5c354840d0736 0x332425f417f9882 0x9a462080170d52)))) (q (q (q (w 0x9a6252801702fe 0xec40bf8cc90961 0x5c35484bf04d2 0x2a2411280179882) (w 0x3b400b417f9b2e 0x15c00842699b2e 0x2c0202bcd9702fe 0xa1600b8d970156)) (q (w 0x29f43498b150d31 0x365c08f840d024e 0x104c353439b84d2 0x2ec64580570736) (w 0x29f46cb80ab02fe 0x96c0df8d9680af 0x5c0bf828504be 0x31044fa805704d2))) (q (q (w 0x149423340179b2e 0x2ee00b8c6880af 0x130c05d417f9bbe 0x96e4178988837f) (w 0x172c01680d103a1 0x273c313425f900a 0x95600b825484d3 0x35a2142cb7f14d1)) (q (w 0xe6e1b3815d044e 0x41c113825d135d 0x15b2206c39b015e 0xf7431384d10d42) (w 0xd3c18084150eee 0x266424c84db0e96 0x1f642848771106a 0xe6c05786f1081a))))) (q (q (q (q (w 0x3cc11943dd802e 0xf740f28dc304ba 0x1f4c0c942338352 0x244056866d08e2) (w 0x1fdc3218341077e 0x3cc4aa8af7138a 0x7941e382f303ca 0xefe00b8b688327)) (q (w 0xf241eec4c90e39 0xbb4378440d8326 0x19b4596862700b6 0x24405680770146) (w 0x1244206871b039e 0x1afc0c983c90a3a 0x79411580170466 0x314c378419399e2))) (q (q (w 0x24244c842ed856a 0x104e6a18c68881b 0x104a233c7ff1b11 0x5c7144413802e) (w 0x12c6437805a894b 0x866f9802115dd 0x5c37889a905c9 0x368c04981a0897f)) (q (w 0x1cb20d0c6d90cda 0x7fc37844d18b96 0x3a432580ef0cda 0x3cc36c82131b86) (w 0x5746c045098d7e 0x3442e289750ed2 0x3cc4d486d900fa 0x349c14f450d81d2)))) (q (q (q (w 0x1b6406889750ed2 0x16c07480f31352 0x76c429429f802e 0x2d46bd80bb124a) (w 0x192c36c866d01a2 0x1bc461080f31352 0x143435f80e901de 0x5c02d829f002e)) (q (w 0xa7e0ea89ae83b7 0x1bc4132826d18c5 0x1b64336807d00ee 0x3a4077864b01e6) (w 0x5c6e18c688a1b 0xd4410c84de8a4b 0x370c0688aef0efe 0x1afc07986d90426))) (q (q (w 0x370c71a84950a1a 0x143435f80f30db2 0x1f7c1b583c28433 0x20d40e784930da6) (w 0x1fc03e80770b52 0x19b4068802d09a2 0x86428686bf01de 0x3bc33680d1021e)) (q (w 0x3bc0748471002e 0x19b4096874a8433 0x92c14e412d8c96 0x26a436c810d097e) (w 0x1afc4ba815d002e 0x3440ed886f0a12 0x19b4079807d00ee 0x3bc074812d0432)))))) (q (q (q (q (q (w 0x76c3108d5e83b7 0x14cc178872c8433 0x35040ed86bf0432 0x38146be86208433) (w 0x86610c81db1b26 0x1dc2125c25d13d1 0x189c3b8827b0a8e 0x28c03c851b0a3e)) (q (w 0xf2c0ed82190bf6 0x192c09689c084f7 0xbc63fb89a8853b 0x38da284ce370ee1) (w 0xf2c0ed84450896 0x9ec3a587710e5a 0x76c3fb82310d7e 0x26ac02d427b8796))) (q (q (w 0x9ee13d86f08a1b 0x1d2c28fcdc51b11 0x188422285438896 0x151e1e5827b03b6) (w 0x151c0938d99190d 0x121213dc27b0de2 0x44454989d706f6 0x4e43968627012a)) (q (w 0x1a5a04ac0170e96 0x76c3fb86d91352 0x9ec6e18081041e 0x7c426b81e88a8f) (w 0x1dfc5a381851732 0x14c22483550d0e 0x192c016874b105e 0x366407c812502a2)))) (q (q (q (w 0x1e40ed86f10a8e 0x151e38d86d90102 0x1d2c222844b0a11 0x3260ed80c9024e) (w 0x49c0a989c10c95 0x54392829c8aa7 0x1e40398553018a 0x281c336809d0cda)) (q (w 0x20403c80730192 0x59411d86bf0db2 0x143413d822d0472 0x9ec6e182190a8e) (w 0x1cb2064c0170e5a 0x2344378416593d6 0x83c10c86bf012e 0x5c06486270e5a))) (q (q (w 0x135c5c7828c845b 0x2dac0c284491732 0x31a438d87bd0efe 0x20403c821903b6) (w 0x86c064827b1b86 0x8642868017045a 0x32600b827b1b86 0x20403c859b0efd)) (q (w 0x8640ed80c918d2 0x32600b827b1b86 0x1e410c802118d1 0x3244bd827b1b86) (w 0x8600b808103b6 0x206a094c12916d5 0x86e3b486d905e2 0x1d2c37881390a11))))) (q (q (q (q (w 0x1cb433684450896 0x83c10d805b114e 0x76c064897b00f2 0x8600b80210102) (w 0x150a064c0170f99 0x86e2a787831332 0x257a116c3110801 0x1e40ed88a70436)) (q (w 0x18a406480810042 0x20413d821912f6 0x1e42d040c983b6 0x76c04089a512be) (w 0x25fc54642398042 0x2a4a11dc0170cda 0x33ac16c811f02a2 0x1e410c805b0476))) (q (q (w 0x89435f895f0896 0x1cb40ed808106aa 0x192c378874b0286 0x1594574428d802e) (w 0xd544af87f7051a 0x840ed80810192 0x544134428d8472 0x50c225821b023e)) (q (w 0x1fdc32586f10e96 0x1bc40a18b950c02 0xa343fb864b0e96 0x32438d82390e5a) (w 0x204010895f0896 0x32aa10dc1db00f2 0x247211cc66d12fe 0x9aa134c21b03b6)))) (q (q (q (w 0x2c1c35f80bf0306 0xad403d821b0ee2 0x6dc6a6874b002e 0x86c15982af1846) (w 0x2e0c0ed82690de2 0x1cac11886f084d3 0x18c2134c21b04d2 0xa3600b87bd09fa)) (q (w 0x244a14ec1cd0cd9 0xb6639683b11b8a 0x370c10c8acd1acd 0x92a178c3b104f6) (w 0x25ec3e64355844a 0x9ec0ed86430432 0x8643e64401802e 0x25ec13d86430a13))) (q (q (w 0x1d8c57788808a1b 0x1b6413d81db12f6 0x6141c487ca8a87 0xd542a184010fda) (w 0x76c4bd84970892 0x370c284435584f6 0x25ea1c4c01704f6 0x84c0ed838905e2)) (q (w 0x2012178c27b0db2 0x2dc43e5438992ca 0x150e41887628803 0x125c3b4807b0252) (w 0xb413d81db0d3a 0xb6435f4129802e 0x229c33683c70252 0xb62094c1db00f6)))))))) (q (q (q (q (q (q (q (w 0x1ec453866d078e 0x21bc2a142d983b6 0x1a743b482d90d7e 0x1ec0ed808104f6) (w 0x1f2463442d9802e 0x24943254543802e 0x1da41a1845f0a8f 0x21bc17589650a86)) (q (w 0x19b404082190352 0x4a403d81db114e 0x1afa175c2d90096 0xb6402582eb0712) (w 0x76c453866d0252 0x4a61e3872d00f6 0x76c027869d0b5d 0x4a40f342d98252))) (q (q (w 0x20416c89e1056a 0x1a72175c6f1002e 0x150e2d7838998ee 0x252a2a7c0491129) (w 0xd0c0e48d4d12fa 0x305c5f183511522 0x1ec13d81db0496 0xa743a541c98102)) (q (w 0x153c33685430497 0xf1c396807b03b6 0x7260e486bf0252 0x72416c8a2905d5) (w 0x28a20e4c07b03b6 0x4a417842d983b6 0x21dc01842eb8392 0x5c094805b005a)))) (q (q (q (w 0x5c713805a85e3 0xb6446382648a87 0x1a74175804f0d7e 0x76c37887790a86) (w 0x4a402d808100f6 0xbc430081c90db2 0x4a428442d9802e 0x5c13d81c91b86)) (q (w 0x4b449984a485d7 0x12424a83130c32 0x1a746b389cd005a 0xb6434782eb06a2) (w 0x76c1e081290392 0x76c286812984f6 0x24420041c9802e 0x25ec10c88a7009a))) (q (q (w 0x84c0e481db0252 0x72600b827b0db2 0xb660ed81290fed 0x682175caef0175) (w 0x2bbc70041a19266 0xbc440484d085e3 0x1b644bd84970c86 0x19b416c812d1266)) (q (w 0x76c09482190392 0x4a41aa412d84f6 0x1682096c12d0d7e 0x4a448e41c98146) (w 0x326064812d03b6 0x1b61c981f100d9 0x76c146826918d1 0x5c064871b0432))))) (q (q (q (q (w 0x86429241298436 0x12c2096c27b0252 0x2eda134c77f1962 0x254378428d802e) (w 0x44204ac66d0e36 0x5c04e813903f2 0x19b438d8dc50de2 0x324096874b0e5a)) (q (w 0x9a600b826883f3 0x149216cc86f017d 0x7e435f80a104d2 0x4a40648219012a) (w 0x68204ac21b04f6 0x2bc31386bf0fee 0x11144d2859b0392 0x2541e3812d0efe))) (q (q (w 0x25609480c903b6 0x24404b80fb0e59 0x324096877f012a 0x9ec059827514fe) (w 0x68635f81290db2 0x49c32585d70911 0x189c04f88890ec2 0x25409486d90342)) (q (w 0x8413441a18de2 0x32409681290156 0x4a60d08021812a 0x1d2c30087ff08d1) (w 0x222c7018127029a 0x229c0f3412d8252 0x68600b8143105e 0x16c08e80491355)))) (q (q (q (w 0x381c0d08a0702a2 0x14ec37887ff0286 0x192c4d487d90d7e 0x27c094874b002e) (w 0x14c5c0412d825a 0x32c463487d91c06 0x68600b805b0252 0x1cb404f88f50259)) (q (w 0x544024811c825b 0x1d2c4178a2a8393 0x47c47b81270c96 0x4a439e88a7140e) (w 0x684096c12d013e 0x175c0a5846a8343 0x6840e486010e96 0x1afc096805b02ea))) (q (q (w 0x4b600b809f0de2 0x1ffc3258a410de1 0x35fc05f41a18252 0x147a0d0c74b0342) (w 0x684094874b0ffe 0x3e42f48127013e 0x1d2c3ff835f025a 0x17a407c812702a2)) (q (w 0x18ba096c129025a 0x1bc432587ff0286 0x1fc070874b0ee2 0x4b604f8129025a) (w 0x41a0d0c1851345 0x36444ad41c9815a 0x1cb404b874b0e5a 0x37cc49c8303062e)))))) (q (q (q (q (q (w 0x6842bb812d0252 0x1cb4582862683b7 0x49c0a38a3c83cf 0x76c0e4874b03ce) (w 0x1cb20a3c12d0c4e 0xde40e481db8bc2 0x4b4313871b1be6 0x79e0a381a10d7e)) (q (w 0x299c181831703b5 0x1afc096862703ce 0x1d2c0a383930342 0x1bc44d4888e828f) (w 0x189c35f88cb002e 0x49c577877f009a 0x161c26b851c83b7 0x229c03d8079015a))) (q (q (w 0x2fc5ab81db01c2 0x2bbc427804d0e96 0x51e09681470efe 0x16c35f82750289) (w 0x8a41a541db802e 0x53c378860103b6 0x32c4457857f0c4e 0x5c0a3812d00b6)) (q (w 0x7246c8812708ce 0x1e4c474874b025a 0x36220edc129028e 0x61a0f3c7ff1ac2) (w 0x76c2f486bf0aba 0x25d40e4874b0e5a 0x51c3c988e9115e 0xc2a0a3c12d0c4e)))) (q (q (q (w 0x20bc5824187829e 0x189c658805b030e 0x229a0edc0170e5a 0x384094873d1692) (w 0xe7c2ce800e83f3 0x113458280010746 0x7e402d84fb17ae 0x15dc31387550c02)) (q (w 0xdd43968d91076a 0x51c0708d3503b6 0x5c094873d025a 0x224449886be801f) (w 0xed40968627001e 0x4a439e81470e5a 0x3544134400f8e96 0x183404880ed044a))) (q (q (w 0x1d2c54985990b7e 0x51c39683b5025a 0x76e00781290e7a 0x183407681570bd1) (w 0xed43a58a930b7e 0x4b4094873d0e5a 0x3e0a3800f03b6 0xe3425b834d15dd)) (q (w 0x516136814482af 0x16c3c989f907d2 0x189c024804d0c02 0x3c05686f1025a) (w 0x12dc05f41db802e 0x3c056874b03b6 0x102454d874a83b7 0x17a42018047024e))))) (q (q (q (q (w 0x16c03e8081106e 0x2b40ed8cb104d2 0x17120edc017001e 0x47c06881f99352) (w 0x1b6405681471712 0x15c42bb8c7b0402 0x16c0ed86bf001e 0x7e210cc0171962)) (q (w 0x1b6439e864b01b2 0x10f4417888681b3 0x1d2c10c812701b2 0x32c463d805b0402) (w 0x15dc2b8812d0252 0x76c35f800f028e 0x229c4c040d9802e 0xba432580e1029e))) (q (q (w 0x36400780ad0276 0x76c35f8275024e 0x4ee00b812d0c4e 0x27e408d83b11599) (w 0x7e62bb85710f26 0x216209dc13b0de1 0x20415984d70f6e 0x10c44fc811b077a)) (q (w 0x3b405e879311d2 0x76c00780ad025a 0x213c0fc420181b2 0x80436c82130276) (w 0x2b40ed86bf01b2 0x2844007c147001e 0x5c094873d0aae 0x49c13684be81b3)))) (q (q (q (w 0x2dbc427842101c2 0xb4a09dc0d9051e 0x20dc01680491302 0x26bc4d9807d024e) (w 0x5c02d86f1001e 0xfa40a28600828f 0x16c0a389f90382 0x189c06c86f10276)) (q (w 0x258206cc017025a 0x4ee1e4822907ba 0x27e409d8e0518d1 0x155c00780d90792) (w 0x36600b81290e7a 0x2f0209dc02d05a5 0x516094873d001e 0x79a06cc0d91abe))) (q (q (w 0x1afa0a3c74b1526 0x36405580ad02ca 0x4a439e8557001e 0x2eec39e40d9802e) (w 0x5d40a24165802e 0x2ac0d081ce828b 0x76e7058ac48383 0x3040e08d7d030a)) (q (w 0x51435f80ab0e36 0x53c417874b024e 0x2c1439641c181b2 0x53c3a5882f0382) (w 0x3640968627024e 0x31a40a286bf17ce 0x3c094873d0aae 0x2afc55940d9802e))))))) (q (q (q (q (q (q (w 0x1cf43a5814703ce 0x36409680ab0c96 0x5d40b240d98252 0x3c09480d90d7e) (w 0x3b429a808281b3 0x4a40c9800f18d2 0x51600b80d90db2 0xb9415a8cb903c5)) (q (w 0xb441368171002e 0x1afc1128dd91442 0x16c093802d028a 0x2b405e895d024a) (w 0x36436c80ed001e 0x209c3ff4145802e 0x4a41128d351b12 0x2a4c3a580d90db2))) (q (q (w 0x51a0b2c12d028a 0x25c496822b104e 0x5143968a9302ca 0x1b6409681290e7a) (w 0x5c55140d981b2 0x5164ac8300825b 0x19b402d8031021d 0x84c12a4031802e)) (q (w 0x152a0a3c5350db2 0x19b437881390452 0x5c050874b01b2 0x1e7c553871a82cb) (w 0x1bc409c81290e7a 0x5d63a580d90cda 0x8c038844b13b5 0x4a439e803102a6)))) (q (q (q (w 0x36433686f10272 0xad423086d90e96 0xb643f58e2f02ca 0x2843a582290e5a) (w 0x2fc0ba805a8063 0x118436c803105b2 0xad405082290e96 0x31a2018c01702ca)) (q (w 0x186c3f788af1abe 0x9744d6807f0f12 0x26a44728b01047e 0x4a405081650062) (w 0x3612018c0170452 0x8a41e480af0a46 0x23c439640718062 0x1bc4018862700e2))) (q (q (w 0x1bc2018c0d90cda 0x1cb4038c6bf19a6 0x1d2c06c866d02cb 0x5c08641758062) (w 0xb8401783a6821b 0x113c2d985210b86 0x7060008017089a 0x55c3cb8cf118d1)) (q (w 0xe541d1871b0c02 0x1a1424283930382 0xd6c048873d0eaa 0x10540878017005a) (w 0x189c1e480910806 0x1dc46a1810d0126 0x36433681290e96 0x5c0ba80310d7e))))) (q (q (q (q (w 0x55e0c987d88063 0x7340188d890e95 0xc63a580d90cda 0xc4204879b0f55) (w 0x782018c1750792 0x5c0ef4175802e 0x70600b81dc8327 0xba20e6c01703c5)) (q (w 0x5c17341dd802e 0x44600b811083bf 0x95a087c017021d 0x5c17241e1802e) (w 0x79e00b825283c7 0x176a0fcc01704b1 0x5c51a4201802e 0x86e00b8a968433))) (q (q (w 0x163a001c0010005 0x42c842538002 0x96600085b684af 0x1622134c0010b09) (w 0x5c02d427b8002 0xb6600b8ab680b7 0x15ca172c0171495 0x5c25742e7802e)) (q (w 0x5f600b817c85d3 0x330a178c0010a41 0x410b434b8002 0x400b8476842f) (w 0xd5600b8a00869b 0x14021adc017175d 0x5c495435f802e 0xe7e00b8a5686f3)))) (q (q (q (w 0x21d21d1c0170f41 0x400643a7802e 0xef600b8540801b 0x7f21e0c01718ad) (w 0x400e41fd802e 0xb7e00082de803b 0x379a0d5c0010355 0x402243dd802e)) (q (w 0xfa600084d4808b 0xfba200c01709d1 0x5c62443ef802e 0x6b600b81ac887b) (w 0x1d62230c0171071 0x5c70f4467802e 0x11ae00b860288d3 0x291a23bc0171839))) (q (q (w 0x422744a5802e 0x12be00b855a889f 0xbfa155c0170555 0x5c4da42ff802e) (w 0xff600b83fc8963 0x37e21efc01707bd 0x5c48544bf802e 0x400b8a1a89a3)) (q (w 0x13a600b8c1289ab 0x942000c001016d 0x5c16640b7802e 0xb3600b82e084a3) (w 0x2d2121c0170485 0x5c20540b5802e 0x102e00b841085c3 0x10ba089c0170225)))))) (q (q (q (q (q (w 0x5c2834411802e 0xda600b8368885f 0x2ea00bc01707ed 0xf6c0f043f799e2) (w 0x140670286bf00b6 0x19b2283c1570175 0x83c12a450981b2 0x4e43e0866c8a1b)) (q (w 0x1d2c37882311a6a 0x134c232864a8a3f 0x102428f874b0252 0xf244fc437d86fa) (w 0xc42328cbe89a7 0x10bc02d80bd0cda 0x1a46a1815709a6 0xdf6094837d06ea))) (q (q (w 0x1dc2c688330925 0x175c280451f86fa 0x1a41be80910a3e 0x22bc209451f86ea) (w 0x1a409481570236 0x1ec208dc51f06ea 0x19b435f862705da 0x1a408d80bd0146)) (q (w 0x37ca08dc37d06ea 0x104a176c77f0a0a 0x46c176812902ae 0x13f409485068827) (w 0x16c6a1811b0e36 0x4c408844138826 0x16c313866d12fe 0x104c12e80a90162)))) (q (q (q (w 0x1bc41be80910236 0x4c608582408237 0x2ef2120c0af0fdd 0x14b4587425d81da) (w 0x104e29d81f886fb 0x201a096c52b0259 0x31fc1f9450589da 0x141e277838287e7)) (q (w 0x2ea17fc52d05fd 0x23fc004451f8a52 0x148605e80ca8013 0xf32291c4f5184d) (w 0xa4c0c943cd89de 0x832149c10f03be 0x22fc05d420d9562 0x22f404e8b4e8a4b))) (q (q (w 0x150e27586488a83 0x10ba2a5c3670175 0xd4c354454f86ce 0x38021a9c6bd0d7e) (w 0xfd22a9c6571a42 0x4421bdc11106f6 0xf14222455b8122 0x15d627e80ba8ae7)) (q (w 0x43a258c1e50961 0x35c086457b81a2 0x15fe06882188afb 0x2ea2c0c02d021d) (w 0x220c05d45858ff2 0x13e627c80ba8b13 0x2ea2c7c1e50175 0x51a2c8c53511ba))))) (q (q (q (q (w 0x422cac2750126 0x172c1b24599896e 0x1d8a0a3ce31028e 0x37cc05d43658b22) (w 0x14d41b288090b23 0x172c0088dc3092e 0x37400043659c62 0x21046c48485000a)) (q (w 0x24c09980b9021a 0x1342f940018832 0x5242b54005808e 0x2e442786e08173) (w 0x2cc2fb8149024e 0x37605985f68173 0x232451980490f9d 0x3740a480b3024e))) (q (q (w 0x2ce059883b0172 0x4fc41581271509 0x281a05cc0b30c9a 0x32c406ec05b013e) (w 0x2ce059864d0172 0x16c05cc4f101b1 0x2ce0598127109e 0x195a099c09f0941)) (q (w 0x2112250c6c50272 0xb2e18e82070596 0x2ea18ec39708cd 0xbec369456b8352) (w 0x2b407d42fb8862 0x1c3c277873c81f7 0x13fe27f8b6a8b37 0xa862e3893b0541)))) (q (q (q (w 0x113a2d0c2131119 0xe8422745a785e2 0x16be64a805a8b53 0x3201fc03f0221) (w 0x37c36245b383f6 0x9a422745b78dca 0xdfc1c0800b064a 0x16a005c2cd0856)) (q (w 0x147c3a742cd894a 0x2360468300864b 0x2ea1bfc5c507ad 0x14d40d6442b8a2e) (w 0x176e29a8a768b87 0x7822f0c1ad00b5 0x23f405d45f180ce 0x183665880ba8c07))) (q (q (w 0x20d230ac09103c1 0x13c453b461b8146 0x12dc1fd84308c43 0xc5618a830087f7) (w 0x2ea317c3c91445 0x52c3a3463194da 0x152a2fec6ed0bfa 0x1f2c02d46399a1e)) (q (w 0x196e57a87468ca7 0x1a32250c4a10d9d 0x199e0f681ef0336 0x1e0a33cc7bb17c9) (w 0x1a3623883c701d2 0x1a34348c1271199 0x16c27e8e348d27 0xe0c03681748d2f))))))))) (q (q (q (q (q (q (q (q (w 0xc0c0b7802709fa 0x298c0b881830186 0x216c5cf8a0b1366 0x2a2c093869707ae) (w 0xb40538a0700b6 0x107420a841b03e6 0x4fc03f80491592 0xd1418f40279466)) (q (w 0x25d42038303070a 0x7cc27e8027039e 0x281c02d802d0092 0x1fc51980a7027e) (w 0x49c091869318da 0x182a013ca33014e 0x25d419a406d814e 0x362061c0d1039e))) (q (q (w 0x30c29481f3835a 0xaec03680490e9e 0x2a2c01386e70c82 0x29c09f8a0700b6) (w 0x29c093811f1466 0x102421840279466 0x49c5c4802680db 0x18d40958656804f)) (q (w 0xdac1b78e0e8187 0xc7c46c8300863f 0x1fc2fb8471024e 0xcd61fc80270656) (w 0xcfc34988a11bc5 0x9aa1b5c0270606 0x35641b184b3180e 0x10541b7836d06d6)))) (q (q (q (w 0x2a419a84030876 0x1a4c23885f7024e 0xcd6195831b004e 0xdc218fc07f063d) (w 0x13bc125436b8a5e 0x35641b1849107fa 0xc0c1eb836b1292 0xc6c6f1833f0726)) (q (w 0x1a4c01384710656 0xc6c1b683ac8637 0x101a18dc32b066a 0x10542388127063e) (w 0x17dc18d80a30bee 0x28c202431f804e 0x9c2fb831b063e 0x2a421583d68637))) (q (q (w 0x10c4539868f0776 0x20ac2fb83a9082a 0x29cc258831b004e 0x1054218865b0d26) (w 0xc6c2fb882b0752 0x33ec05d431f804e 0x196c14e84ed0272 0xf5c05483ba8657)) (q (w 0xcaa19ac5390a62 0x13b405d432b8862 0xcd4195874b06c7 0x1054218865b063e) (w 0x17dc41583a90d1e 0xc0218dc31b004e 0x16a18fc7b311b6 0xd541b8432b8096))))) (q (q (q (q (w 0x356219ac0270cb6 0x13ec279805b063e 0x9c32d882b066a 0xbd400a8714863f) (w 0x20ac0938471063e 0x5601385f7004e 0x13e20e7c0a3039d 0xcfc32d83710a56)) (q (w 0x337200ac027002a 0x236c201830100fe 0x256217ac0a3010a 0xf442dc431f883a) (w 0x138421a84370996 0xd6427a834506e6 0x34425489751ab2 0x19219ac33f1bc6))) (q (q (w 0x17141eb886f00aa 0x15615a812703a6 0x13f463e847d1139 0x16c437837e80cb) (w 0x1541b9834100ca 0x101c19f8303066a 0x2d0c15a84a11bc6 0x424068807f00fa)) (q (w 0xc0425380250202 0x1a4c09383e5063e 0x236c051831b004e 0x9c4158085002a) (w 0x2ea00ac02708e2 0x81c02d40558d82 0x9c00a85f680cb 0xa422f8572802b)))) (q (q (q (w 0x17dc5aa8a3301ca 0x1e5c2414027802a 0x23f453681cf0092 0x541dd849f0d22) (w 0x2a2a013c027014e 0x5401380290aa2 0x15440618d08804f 0x1a3433c40c38052)) (q (w 0x3fa00ac015004e 0xa8a013c08b0582 0x540938023058a 0x8e41584710bee) (w 0x4c3ca819b0d05 0x214013810102de 0x5409380e70146 0x8c41584710bee))) (q (q (w 0x5bc10f8086804f 0x2144ac80130602 0x105438a80e70146 0x20ac0118027004a) (w 0x5409385f708e2 0x8c093895c8047 0x9d40f04015802a 0x9e0a78b888047)) (q (w 0x98a043c40915c9 0x5437386e10bca 0x3fe27885b28117 0x40620283d5080d) (w 0x361c0a18a850c91 0x50e09386ef1ab2 0x275a0a7cc7907f5 0xe4c23d838f0606)))))) (q (q (q (q (q (w 0x74e06887c48337 0x702103c3670485 0x2ea0c7c191031e 0x2f5402d419189d6) (w 0x6ce0d9805a8383 0x2ea131c53f00b5 0x97c02d42759162 0xa8e29680ba84bf)) (q (w 0x1962160c44b139d 0x2ea004c6e70012 0x21ec05d42c59912 0x12442ae83a28637) (w 0xcd65ea8770863f 0x16a038c071065d 0xdec242435987ba 0x7460e8805a86d7))) (q (q (w 0x2ea1b6c4110175 0x1354239436f95f6 0xd242ce844e86e7 0x362424284730646) (w 0xd265b1805a8647 0x1cca1bdcb1519fd 0x36c61f437f8f6a 0x5ec2d1827b0072)) (q (w 0x84c53f81f904f2 0x5ee016857a81b7 0x19b213cc2ff0e79 0x9ee32c859706be) (w 0x95a1c1cdbb0175 0x5c1ae81ab0136 0x5640e641ab8646 0xef400841cd82b6)))) (q (q (q (w 0x6ac4ee82da870b 0x45c35a86a91822 0xe8e0f28533076a 0x2742e5801706fd) (w 0x14cc24d81170746 0x5e00883b503ca 0x45e35f84ed0d75 0x1d04327845113b5)) (q (w 0x44296887b0dba 0xeb615d83c08747 0x2daa1e8c5430c95 0x29cc05d43d58cce) (w 0x1d3c1ad874a87bb 0x3a419043f98e8e 0xc861e582290142 0x7e04e801f0d5d))) (q (q (w 0x101e22e8e370e3d 0x174a215c3ed0909 0xf5221ac48f04ae 0xb41eac18509fe) (w 0x4340878091086f 0xa8e15180108877 0x2d6c4544473802a 0x147c36e447b834e)) (q (w 0x99e705826688fb 0x2a413344838122 0x27408380108963 0x132e08684b38122) (w 0xb411144d581be 0xb425b83848447 0x13864f382db0122 0xb6a036c06d0021))))) (q (q (q (q (w 0x354a111c9e70446 0x18aa258c71f0962 0x1d3c10c84150126 0x13e6048821889e7) (w 0x21ba27fc52d1c7d 0xc5c14445318452 0x5c401684d08513 0x10ea25ec4bd071e)) (q (w 0x264c703805b0016 0x1b642778397162a 0x19d436486dd0d9e 0x14fe0f286cd0da2) (w 0xb342a1c0df0875 0x32c44c942cd81be 0x1676048886e8abb 0xf522d1c43b00b5))) (q (q (w 0x2bc0ed45b9815e 0x150c2f041db830a 0xb3438d88d50a87 0x182e46a81ac8ba7) (w 0x99a252c4a50b45 0x16c00880a9030a 0x2c542ae898914f6 0x1d0439e8733072e)) (q (w 0x14fc2e981e50e1e 0x11dc36c426783ca 0x168e47f853f8d92 0xbd22e9c2f10b15) (w 0x149a17ac1530b6a 0x942b68109048e 0xbd420a841b09ca 0x112c100860102a6)))) (q (q (q (w 0x202c00880bb06ee 0xd942e58627056a 0x23fc35f85950b8a 0x23fc23b81e501be) (w 0xbc2d3402583ca 0xbd42f9810f0232 0x102420b85b5094e 0x95430b8bff0022)) (q (w 0x16842e282ff06be 0x1c7c3578def0426 0x9438d87130cf6 0x99c2d180df11fe) (w 0x11dc3a5402583ca 0x7940128711005f 0x2ea012c26711fe 0x23fc01281098b36))) (q (q (w 0x42012c1e504ce 0xb401b84b70356 0x1b2a0d5c05b0122 0x3252100c4090862) (w 0x8041af824784da 0x1b3c23e84f100b6 0x79436e85290db2 0x16044734267804a)) (q (w 0xd9602585b885eb 0x31e41bbc0af096d 0x9429488b10e82 0x10ec0d5441b84ce) (w 0xdd425482db13ce 0x1a243a781ab81be 0x1d540d5447d8eba 0x13960f2874b0d0a))))))) (q (q (q (q (q (q (w 0x103c293c4310021 0x168e1af85958812 0x91c0ee82050bf2 0x24b40508a44848f) (w 0xd941ea80110122 0x13c402d82470096 0x79423e84e509c2 0x91e20d8267004a)) (q (w 0xd7a1b2c41b0b1d 0x218c13687d30906 0x83223ec1e5005a 0x11f446081ed036a) (w 0x1820dac1850e7a 0xe34547808901a2 0x135c6aa810d1746 0x32340f68c810122))) (q (q (w 0x6d402583d51182 0x27ec02d81851942 0x1cf4399836509e2 0x9420d82470e82) (w 0x31e40a3408984ce 0x9435f86d90bae 0xd7c36741478112 0x102411181b58b82)) (q (w 0x79425480170862 0x22447f802506ea 0x8040da4147828e 0x1b6036835e836b) (w 0x1b2100c20503b9 0x1ccc35982ff04ee 0x7940a387410e7a 0x9604488ff004a)))) (q (q (q (w 0x92036c3b51c81 0x13bc1de40898e52 0x44085833f1bc6 0x2260448025002a) (w 0x199a0a3c0150709 0x6140258c950506 0x17dc0a384f100b6 0x4e43a5810b1056)) (q (w 0xf5c43c8a1c828f 0x42c2508de3028e 0x9400a81390022 0x11dc37040258112) (w 0xb41fd408983ca 0x12a40a78016828f 0x16041fd401786ea 0x168400b8612841b))) (q (q (w 0x79437381ab0d56 0x1b1437286e90cee 0x71c1de40178112 0x1b9400b80150022) (w 0x9437a86c10de2 0x446d686e68113 0x2241eb809d002a 0x1bc400b80150022)) (q (w 0x9437286f50d82 0x967188030802f 0x14541e94089802e 0x1b745b5886f0c7a) (w 0x2a423141ab830a 0xe5c2ae805b0356 0x1b2436e86cf10fa 0x10dc02d41ab8ade))))) (q (q (q (q (w 0x88e1a28aa70702 0x42123c3d500b5 0x88c3b681070856 0x1d3c1cb89e70122) (w 0x6aa111c5770e3e 0x14c402d426793ce 0x6ac1338091154e 0x85412985aa84cf)) (q (w 0x7ec01b8a5f18e2 0x41c38c83d500b6 0x279c01680070122 0x44133867b05b6) (w 0x9240d582230a5a 0x8564f38d308357 0x95c2e483b70ad1 0x17641c0844d0072))) (q (q (w 0x12cc04c876d068a 0x15dc34486c3042a 0x22b41cb881d0ade 0x101204ccd3110ce) (w 0x279c0488409137e 0x41c35e8345162a 0x26429789e70122 0x22b4433881f1a62)) (q (w 0x124465040998356 0x85653d8b148357 0x8540548c6f07a9 0x18f428a8ac48153) (w 0x2a40488b6b10de 0x384c2ae805b030a 0x1d0439987211a3a 0x2662b780990e1e)))) (q (q (q (w 0x129458a800b1c0d 0x19d4367839709de 0x16a005c2cd0da2 0x10ec2f040a98356) (w 0x42c00585131b06 0xa54054400b8132 0x1c3c36681091176 0x1042005c0990016)) (q (w 0x85645d81098966 0x1b7435485c108ee 0x2642778bc1002e 0x88e00b80890016) (w 0x1abc05d84cb1be5 0x42c11185131b06 0x5c044800b0132 0x9dc10a80ba8447))) (q (q (w 0x88c2cd87410d66 0x22400b80990016 0xb404881008017 0x1d2c18b82db0432) (w 0x22636c8e311abe 0x2f2a04cc79f10f9 0x54c44c81051606 0x1ae44ed8d4b0896)) (q (w 0x1e5c00883a3190a 0x2440168605020e 0x16c18c85cd1996 0x2c04c874f0356) (w 0x4210ac10b002e 0x124410a852d1012 0x113a10ac00b002e 0x276c01b82691462)))))) (q (q (q (q (q (w 0xf54008805b07da 0x2440168007096e 0x1a243a783190b9a 0x2c04480990eba) (w 0x1032044c10b002e 0x4418b82db005a 0x26410a80890a5a 0x1c82044c00b002e)) (q (w 0x2c00b80890f3e 0x6a40d585e08113 0x8565af80ba8133 0x9404c85430352) (w 0x22400581a9002e 0x26604c873c804b 0x264111c9fb0175 0x22400581a9002e))) (q (q (w 0x12c2064025804a 0x26653c82f48113 0xea448784f30d85 0x22402d82890726) (w 0x29e46a188ad0132 0x347406f881f0862 0x29e421884b50922 0x2c00b881f1a62)) (q (w 0x4240da4089804a 0x1b7435485c10db2 0x5c04480250016 0x9426a86be8133) (w 0x41a084c099002e 0x135436142538146 0x99e04c8017004a 0x178c59988250c65)))) (q (q (q (w 0x2f0420f89e70122 0x2ca443c825310e6 0x94044826d04ee 0x5c13381090132) (w 0x1ad4439835e84a7 0x37c2ab84cb04cf 0x264084880904a6 0x9400580170922)) (q (w 0x22410a40998112 0x134a084c0991176 0x1d2c0b289e70122 0x37c012800b002e) (w 0x2742cc41658212 0xb6c4f3802d0122 0x2ca2144c6c304a7 0x6443a4414f829e))) (q (q (w 0x10c4204814f06be 0x96419d801c829f 0x26241ae844d0742 0x1adc33986bd13b6) (w 0x9dc43c827d04fe 0x2cc4133401d81be 0xa240a78011003a 0x224012800b02ca)) (q (w 0x7608480991176 0x266008841105fd 0x124425987331012 0x4263a082770e7a) (w 0x1acc08488bb0445 0x2c0128089003a 0x16dc252400b802e 0x322437084ef14ca))))) (q (q (q (q (w 0x1b9a00ec00b0de2 0xb6c01684b709f2 0xbe42d489da804b 0xdc13486e90dce) (w 0x9400882db007a 0x16dc372867700b2 0x7400586f10d8a 0x9412986aa804b)) (q (w 0x2c37286c5003a 0x2c08584a08017 0x10c23d8192803b 0x1d2c02d84ef03f6) (w 0x42c24881ab067e 0xb43e540258272 0x15a402d83ef030a 0xcfc6ac83450a46))) (q (q (w 0x37c00a80110216 0x6143e540898aae 0x946f980888213 0x378c0058017003a) (w 0xba00ec00b0216 0x207c085833f0cf2 0x4e400e800b002a 0x234263401d8016)) (q (w 0x1ae4248892915e2 0x69c273866e804b 0x5c40c182d502de 0x18c012802f9132) (w 0x6ac2fb874b00b6 0x42c23881270922 0x740058139002e 0x2360c88d588113)))) (q (q (q (w 0x42c00a874b10f6 0x740d4800b0272 0x5c401240898112 0x30fc016879708de) (w 0x20ac1bf8879013a 0x42c23881270bee 0xf5c00e8139002e 0x2c00a80110112)) (q (w 0x42c046874a803b 0x22ec00a881f0272 0x760058089003a 0x54008852d08ed) (w 0x1bd43788c890dc2 0x512012c00b003a 0x1ae40b680a1010a 0x124423881ab00c6))) (q (q (w 0x128a031c82b0bee 0x30fc22d802d0f5a 0x103c03183d7013a 0x42c248882b0dce) (w 0x7437a85b7002e 0x9400580150022 0x961be8612802f 0x5c37784eb08e5)) (q (w 0x7464486f50de2 0xca430c400b8016 0x1b2c0ed805a802f 0xe5c36e8b150aba) (w 0x7636c86c90d9e 0x18d4031c0f508b9 0xf0436c80b50052 0x1b6436486cf003a)))))))) (q (q (q (q (q (q (w 0x1b742948476803b 0xbc401c810e8113 0x80c2c580630432 0x23c0ee82bf057a) (w 0x224014863500c7 0x1b4400e86a90b82 0x1b2436786dd0cea 0xf1c222401d8db2)) (q (w 0x22406884a48113 0x193c22f8a771162 0xf043b884ef0576 0x4a400540898ee2) (w 0x2242948477011b 0x22600e85510016 0x22447f805d0119 0x9b44314089803a))) (q (q (w 0x103c2588010811b 0x2341af40b58e3e 0x235438d8185016a 0x117c0748016811b) (w 0x5c4048863b050a 0x15446228a7f03fe 0x37bc17f80110426 0x188402d808d0d5e)) (q (w 0x22438d871f11aa 0x5e00e85510016 0x29da044cca100b5 0x1d3c38884ef0a52) (w 0x5e00e80170e96 0x5cc00ec6cb0909 0x2c36786d9072e 0x14b42ba40b5802e)))) (q (q (q (w 0x516207836a81eb 0x53e00b83f10015 0x193c0b2c45f0f4d 0x1b0c2e580d502db) (w 0x4440f801f028a 0x1244005814f0056 0x3fa05ac0b5002e 0x6ac02d81458086)) (q (w 0x64e3a587430d02 0x21e4259841108ed 0x1d2c0c988ad0d6a 0x2d600b80b50e9e) (w 0x37bc01584b30131 0x1c4438d814f0d5e 0x5c24880b50e3e 0x1f44bd40178016))) (q (q (w 0x13740c2886f1c16 0x10740bd864480fb 0xbec218831706ee 0x1b744b8805a8133) (w 0x1dc404c88b100fa 0x2d600b81a90016 0x13c44c9802d0f09 0x1b4433a86d901fe)) (q (w 0xa4c1c98c54829f 0x8427881fb1326 0x2d40d48351029e 0x2c00b807d00b6) (w 0x14a403e805b1922 0x2c00b81a9016a 0x2d650e801080fb 0x11b432780e90711))))) (q (q (q (q (w 0x2bcc1ec8011013a 0xd4436e86c30e9e 0x5ee71b8010829f 0xd0c1a8844b07b2) (w 0x2bcc1ec80b48327 0x64c36786b510f2 0x5c1a8807d029e 0x25d44bd407d8016)) (q (w 0x2c00b807d0796 0x4bc60085ba802f 0x1f471a86aa80fb 0x102420c80110c26) (w 0x1b146848b1505f2 0x13bc37385e50dea 0x1f600b86e10de2 0x5cc05ac2f90021))) (q (q (w 0x5c37385e50016 0x37fc1a1407d80fa 0x5ce008814f881e 0x1f437386f50132) (w 0x83204cc0170016 0xc5c20e864501a2 0x15fc53041938862 0x64c008840f013a)) (q (w 0x42c04c86ab0012 0xd4400b86e70dea 0x133204cc00b00fa 0xd4404c83e312ea) (w 0x5e005801700fa 0x1bca03ecd8f0e35 0xdb204cc49112ea 0x1743a541ab84ee)))) (q (q (q (w 0x4e400a887b0942 0x17600b810b067e 0x76e18983ab0715 0xd440ed845915e5) (w 0x11c4005805d03ff 0x17608580171056 0x2c3d3845f08e1 0x83600b810b08e2)) (q (w 0xd04579405d80ba 0x13bc08589570702 0xc2406d42238dc2 0x4bc1eb809d0bba) (w 0x117c37885e50446 0x19dc00584a90dc2 0x103c29684710d8a 0x1bd400a80110dce))) (q (q (w 0x7fc00b810b00ba 0x5c41584710016 0x1dc200bc20d0216 0x152a02ece37080e) (w 0xeb436e40db8a52 0x24840218bcc825f 0x7fe02d871f0ee2 0x7fa106c89d01fd)) (q (w 0x5c24b8ca101b6 0x37cc00b83670556 0x377c02a40db802e 0x15600b836701b6) (w 0x11e406dc2e50021 0xaac00b876d0016 0x15428f801706ce 0x1b620ffc01706ce)))))) (q (q (q (q (q (w 0x202413a41b5836a 0x125c65088e88447 0x9a650e86bc84a7 0x9f63b684eb0ee1) (w 0x9dc13484eb0191 0x20245af801104fa 0x125c0ff8253169e 0x1560058055002e)) (q (w 0x15437786c11449 0x5b202ac01706ce 0x1540058771025e 0x186a097c10b06e2) (w 0xaec629862b13b2 0x207c36186dd0c9e 0x7fc51f87a683ff 0x1dc423b871f0e9e))) (q (q (w 0xdc402a800b0e3e 0x4bc00b8d1f0216 0x94e06a821883ff 0x43422580d10ae5) (w 0x10244fc80911b12 0x94a134c431078a 0x2ec40f83c5130e 0x4bc0ff827d02da)) (q (w 0xdc436e8d1f0e9e 0x2c02a80170216 0x426084805a825f 0xf14233802d1a52) (w 0x1f6c12286c90216 0x1b2436786d9072e 0x5b60058055002e 0x11143e285150b39)))) (q (q (q (w 0x362421d844b01a2 0x904008852d081e 0xe5c2a341ff9942 0x1c6a122c04308ce) (w 0x37cc1228bff127e 0x1f2122c3c502ca 0xe6a03ec52d01ea 0x4403e8d19052a)) (q (w 0x2c0ff805b048a 0x5b40978055002e 0x3d6120831a80fb 0x1d0c340810b0419) (w 0x1f46e780f482db 0x1f602a80171be6 0x13d42aa80150635 0x12846ac833f0272))) (q (q (w 0x1f600b810b00fa 0x95207ac4890c91 0x57424f820f0122 0x2740d541ff8802) (w 0x14bc13b81fe8357 0x6ac2a641ff865a 0x2c0ff8011103e 0x37cc03e812f00aa)) (q (w 0x74c086407d802e 0x56416a86848357 0x2c23c82a282b3 0x9b441441d38352) (w 0x84275835f0a22 0x14b40d481d3081e 0x15403e84790022 0x1d2a0e9c12f0016))))) (q (q (q (w 0x8363a481ff8322 0x14b40d4801703a6 0x2c03e84790022 0xc8423841d3825e) (w 0x15408581d30bee 0x14bc19641d38016 0x5c1a94241903e 0x2c02a81d30482)) (q (w 0x103c0d54245825e 0x914129c09d0357 0x90403e82690022 0x2c02a812f03a6) (w 0x1f46e7820c80fb 0x4bc0e98241002e 0x7fa03ec00b00aa 0x12846ac81390aaa))) (q (w 0x4bc0e9824100fa 0x42c0058055002e 0x119c1e2801080fb 0x2c02a85e505f2) (w 0x5c37784f70dce 0x16408589570dc2 0x12f80fa 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,2454419179369517882660587839938585),(1,218255339896838),(2,788217355561451536),(4,8670789456647290773568),(5,127008224264223),(6,2231312664056356490545854004060174),(7,10671226991),(8,1753174),(10,1761313),(11,129208119935007),(12,508960090112647185),(14,7896044186410062135328),(15,581898014753630906328421752855),(16,14698340464),(17,4353724365610353369110),(18,5608355181796069474359),(19,118208171581585),(20,102265118482547),(21,124259512541298),(23,581901640682471968832641048623),(24,7651328026),(25,128654806835287),(26,3712052372728416219391132348710929),(31,355801964828868615),(34,23575750736071234615853062),(42,127006076198943),(43,1058472920119418994),(44,127005874454574),(45,1425454),(46,927794855726997536),(47,4464643547774251884569),(48,63173310847859545213141137),(49,1349348908758268500905572342088370254193614877),(50,54408192741708868270538785),(51,1035927976296177703),(52,102816619053134),(53,6899870500373311791134),(54,35667554839643913395298335),(56,450657931076115310909130989594),(62,127006075789343),(65,968376734893424754),(67,118207567044679),(68,127008761110574),(69,64987363538446760370765838),(70,38385637007806747458785603912659902496),(71,544971293066715168),(74,14698135664),(75,819738702582046743),(76,1058472920723660914),(84,1058472918306930734),(89,87418624286753),(90,117653113405472),(91,549499631370035223),(92,10671218735),(93,8188248174),(94,118210050777247),(95,15436537953),(96,927842140230508701),(97,837756400364838945),(99,7969808679346279465096),(100,14698537072),(101,69823362131476081516896302),(108,1302640),(109,117655462592619),(110,87421443252270),(122,70727916309024102689472544),(123,995415378846400626),(124,824246153520562329),(125,127008291610783),(126,4464544447139758333984),(127,279804674422274725315143262222),(128,968387732626915470),(130,8117346603139205382289),(131,1058472920454709362),(132,8634116660276856209454),(134,17594266632214),(135,17594266632206),(136,17594266599438),(137,37177826616394118884220950),(138,16375799922),(139,126456051916854),(140,508960090381361169),(141,118210050277488),(148,1794160),(150,4464575984431777832985),(151,8523323605843913736223),(152,981886983817388059),(153,716158662683533454),(154,932347938948333688),(155,86871620321313),(157,453131394372948965984422977568),(158,119309226369078),(159,10470162465),(160,8375736107266084790314),(161,128649974784033),(162,279804674938864631319263182879),(163,1040449725315358735),(167,71032472508575398627041312),(171,119861196841072),(172,35737282363427),(174,15704932475),(176,1277980),(177,8671010163818981802098),(178,14698127474),(179,128658296397920),(180,128657491681403),(181,5608355186743536115744),(182,62263849106695362365882399),(183,12081004712),(185,71032472540147876629323808),(186,495422350444249102),(188,8671005662968670707854),(189,963836847221080096),(190,727941992323222015751049527336),(191,1053955570690605120),(195,788217356501598353),(196,5903665253401217867913),(197,102815746965618),(198,7748465774756885626994),(199,495427298246606889),(200,67078129066091),(201,581901642010853766051817324575),(204,128658296397888),(205,512550097373931790394121134102),(208,1040432130981879922),(209,1751943688910815247),(210,126456052006959),(212,13893034107),(213,542254311566908401328563937302),(214,67078129066031),(216,1058462474557808840),(217,102815948431406),(218,4685749181841565791792740272914464),(221,15704973435),(222,128655343706176),(223,1053968770467315830),(224,783688461931970592),(226,1053962167827308577),(227,100612898152512),(228,1058472920454783090),(229,15168135282),(230,60476293931022),(231,1035946125620879474),(232,1058448727105191982),(236,34760712756848120325087279),(237,1040445326933696657),(238,35737886392352),(239,35738154827808),(240,531455546046595094),(241,35738154893344),(242,14630740083),(243,531455546046693414),(245,100065222270992),(249,87419362656303),(251,981870487116668955),(252,531454995955236886),(254,70729023284830049308819470),(256,508942495779127313),(259,128650578870327),(261,7986405406),(266,1053944575574327354),(267,4206118886174890213382),(268,436866758121570326),(269,549504033309335631),(270,100617462112370),(272,124257364779122),(273,8523413689377240277102),(275,102816619585650),(276,12282388594),(277,12550824050),(278,7933045821430000328857),(280,85769423691809),(281,118209781915760),(282,69823841746828046554751146),(283,71032915284523648158122098),(284,62266395036626552388706336),(285,62265509385731685428355104),(286,1040449725315407986),(287,842273745968218226),(288,986388382073413746),(289,67077927714871),(291,1040432129304018990),(293,10604118049),(294,294663884419202946561789394975),(295,4390617853758443618327),(296,52896629219937262216929302),(297,542254311566908401330107449375),(298,531455546046693398),(299,224852409663494),(300,1837523629186318408),(301,7600707143241640370208),(302,102814739865633),(303,71031291376486438624559135),(304,508942496047685664),(305,1058448728111824942),(307,4340886302232348787934856118452256),(308,571994494771501847447356047391),(312,11053922031468704976763639736124109587891098009634),(314,117655932395630),(316,4421867387539234902272207936217120),(317,450657931371290229989062213662),(318,15704457327),(320,8523413693229088161951),(323,101717040857255),(325,981871590655082529),(326,126457662619766),(332,8255234144),(333,770182610516664370),(334,86868935581729),(335,1035928531555762223),(336,3549773292486901275267282929860634),(341,100063746351214),(352,8154014876665941065753),(354,981886981267898432),(357,4462647625241213372246557157236769),(359,127008760987814),(360,968376736504078400),(361,453131393155261185790444830734),(362,508942495175229478),(363,1058472916629209118),(364,391830761847857166),(365,409860003831472142),(366,71032915266509249380204658),(367,123614694350583922761637902),(368,711635819052253214),(369,1058466323385409650),(371,544983387358937113),(372,737845512785097024938428432422),(373,128658296488054),(374,927844339320504431),(375,1035930181158527091),(376,14351814606019314769930),(377,118205755318287),(379,986406529719853206),(381,8671010166568365187224),(382,126458467835994),(383,302093943761077187263253110816),(384,14228750536),(386,17115838912022843758725403590038470662),(389,788217906391629969),(390,1058460275534569670),(391,124259244089458),(394,1040449725651321031),(398,4442367672172428807261992662589454),(399,4766938221730504733202942062174230),(401,19608445667501923806216076131916431392),(402,67077927714912),(403,7600409874877156548640),(405,113809185431598),(406,986406528108871734),(407,86869069914142),(408,4501298320399321505818),(409,1058466323519627465),(410,540467693170843680),(411,65289705903524282327285908),(412,432381302046842912),(414,1908873),(415,113260301500449),(417,129207382008015),(420,1058470170803527726),(421,15052993577442286829597),(422,123615874942204640172941326),(426,67078330368103),(427,70730646931632093517963423),(428,8670811923511693918240),(429,67078330392679),(431,302093037066712476841127903264),(432,8744815155061682692210),(433,67078129066087),(435,15704481907),(436,4198909435006787090463625127919647),(439,1053962167491870784),(440,10604183585),(441,20273059660441714669787307353869385759),(443,1040449725315604622),(444,549505682576826415),(445,510087515774605771733677572128),(446,544983388365709337),(447,981886979790856219),(449,1035930177064845370),(451,292766414593564689),(456,1053962173465280654),(458,544988886527975456),(460,436897547668365329),(463,819738699427610656),(467,508933149326360590),(471,995409330659524750),(473,160629894382547443879281153818676974141446),(477,968391028141899890),(478,63229301317719),(479,409845160357371918),(481,1058466322915647630),(482,120410953375858),(484,14430134386),(485,14698569842),(486,34155733464320174276665358),(487,62266542601553249636319264),(488,128653330341916),(491,12214255649),(492,1040453024387555530),(493,1035927977369919527),(494,126452025442368),(495,119854485848151),(496,1103511116020621519),(497,1058466318552809536),(500,2494983993135695768517623094181919),(501,7895891073919074623510),(505,69520835506141545387188306),(506,531473140380385302),(507,1053962167491887214),(508,15436038240),(509,1040449725315358862),(510,837755850273480814),(511,8670956121173276180594),(512,67078330368055),(517,119858982183022),(520,69820004526785198222139414),(521,391843407506751510),(522,119311441690777),(528,932346290217803935),(529,1053945128820097138),(532,35666890756857258307739673),(535,126452025442351),(536,127008090284239),(537,1035945575864393792),(538,4206335084794386399238),(540,5571272530368129138719),(542,64469789108232476598198605441363394594),(544,1058466321506164850),(545,120410952949902),(556,121510733349021),(557,8523328116583991533599),(558,508960090381475872),(560,71032730740468381821296654),(562,12550643826),(564,67078129016879),(565,927837190414401578),(568,10604478497),(570,463918595744325646),(572,1040451924875927735),(575,508960090381549645),(576,121502545150032),(578,53332220182560),(580,292766415130460189),(581,102264782405665),(582,1040455770481934478),(583,194621209395299),(584,129208120270962),(585,15705358563),(586,15436898419),(587,15705333875),(588,14832853192),(589,981902374430728293),(590,1067469673812541582),(591,1040449721489907826),(594,8523219964218478682138),(595,14832697501),(597,129206509478058),(598,100616052662414),(599,8486322012607902048303),(604,8634112174265387573287),(605,83567246057496),(606,4685796230213073323596508830326831),(607,117659958984814),(609,128658297176175),(616,4058765613814977445902),(617,1040449725315334258),(621,120410617757896),(622,129207314800791),(625,837753097937174585),(628,3357663241522982936605),(639,4501550548369753464879),(640,8486322024703603441686),(641,8043618185731868467257),(642,4464621029225151258671),(643,508950743660150798),(644,917534),(645,1035945568885145632),(646,806209208243904534),(647,103366643630194),(648,134704066871402),(651,15436013623),(652,134155586650226),(653,134154512908402),(654,124258908258418),(656,69822365953252905672663086),(658,126452025417838),(659,127008090218582),(667,3837386685927263756335),(670,123314861355260900778098742),(671,927843786007953466),(672,8633895968497119977495),(674,62266394860986717348495392),(677,128650780237934),(678,117661570089014),(679,1053968764561678383),(681,8633913982896099409950),(684,14610375311811408511034),(685,83015275634702),(686,4178478472296005184516548727267360),(688,15906595018),(691,842273747042017394),(693,113811735363694),(697,990912328974418034),(700,4538444013425616412704),(701,85214298890254),(702,409845160357371926),(705,1053944577856069660),(706,126458199490670),(707,1035945575932575886),(708,927828392845164574),(710,124259243876466),(711,119854687215726),(712,128656685875318),(713,2914833287466285522969),(714,1040445321497026649),(715,100066161795102),(717,119860592762970),(719,12617998506),(721,38385657139171345671491877038555856928),(722,3350823),(726,70730683775565250262589585),(727,127005942538286),(728,3252579),(729,2292184662246825320349705143836686),(733,972895730301067417),(734,120960977428594),(735,6862891418540984459346),(736,102266795671609),(737,549502384041549871),(738,517946946456313882),(739,544971292731129894),(741,391843406298734618),(743,508960089509019662),(744,824258249557745814),(745,2028377149487147582856308617043978),(746,1053962171786944566),(747,12214730809),(749,63229301055543),(750,396364600662482975),(751,4464621029226963206169),(754,113256207884352),(755,117661569572942),(756,100616052662426),(757,453119302236781511120410304526),(760,569507428549931369830744973334),(762,117657408823312),(763,10604445729),(765,986406526230118514),(766,126453501706273),(769,128657491148910),(771,15436537976),(773,7600608060752377004079),(774,113257885909039),(778,680108418677530662),(783,124807254859944),(784,531487985532100655),(785,981870487184056384),(788,932343539492151411),(791,134154848264306),(792,8043618164840812363809),(796,1053968768856645742),(798,127008761127078),(799,36574175471427284665638967),(801,945869731537051763),(803,126454307012641),(806,10200817688),(809,1053944578527313966),(813,126454441230369),(828,981886983952359457),(830,963872583094001753),(835,66196436950026726450782222),(837,995414828620832910),(839,116562259992721),(842,842274846687944858),(845,1058432781971808286),(846,1058466322848104590),(849,71032288036674493754171456),(850,711652310518538270),(856,126458199982199),(860,1058472920589369458),(864,7986896960),(869,117660227149882),(885,119852807954519),(896,8523364149784896331926),(900,842273746773524594),(906,7933018773990558343304),(910,945869733147590762),(912,119861129699418),(917,120409074057373),(919,1058473471284658290),(920,968391028410359922),(934,101167351980146),(944,986375740105891990),(949,986407080079966322),(951,16376414322),(953,118761685704818),(954,120410080764018),(956,9664077871),(958,508960089509019718),(959,15436726383),(961,986403777719517217),(964,15167873138),(965,972895730905194610),(966,119859250684011),(968,824246703410585742),(969,15436464239),(971,1058459725644046478),(972,4464580493531110973495),(975,1040449725315604594),(977,126451421356128),(978,126454038577241),(981,10201464921),(985,1058459725644292241),(993,126454038265912),(994,542264285204920222572702072854),(995,126458199482487),(996,15435948139),(1001,292751570045681678),(1002,6161744005855139651682),(1004,119859250684016),(1017,463901001410535466),(1019,120410617389210),(1020,15436791927),(1021,846779546565165170),(1022,124256962101362),(1023,981870488190722141),(1024,4464548950738848653329),(1026,391843406298734606),(1028,127008761372879),(1029,85769423659067),(1030,114363101986887),(1031,10738720910),(1034,15436046432),(1036,8375353294700285845542),(1039,14362787959),(1040,15436529783),(1041,932333094467453073),(1045,10604380193),(1047,13825605713),(1049,1058448728514576498),(1050,986407080079573106),(1051,968374535870169230),(1053,10201727009),(1054,4464643552723061112888),(1055,544997684231733304),(1060,102816283861146),(1061,968361891486441614),(1062,4464621029226963197977),(1063,113811198836895),(1064,87421577068602),(1066,1040455772025569327),(1067,4169401059852140388369),(1068,1040449725382910154),(1069,12282405017),(1070,67078128926767),(1072,55011954472535414842589214),(1075,113261912449102),(1076,8670811988390866919538),(1077,117659958960192),(1078,963870386419859479),(1081,117659958714422),(1083,120410684514446),(1084,12214599737),(1085,14362271840),(1086,117660227395642),(1087,117658348347422),(1088,63229301415995),(1089,113260301770782),(1090,103366643802285),(1092,120407261962393),(1093,102815075917977),(1096,100615985537169),(1099,360331405596942367),(1101,8560329705972183711912),(1102,927828391099752463),(1103,34156212980569307139530766),(1106,680108422301745210),(1107,932341340804694166),(1109,12214788160),(1110,12214788192),(1112,14362271859),(1114,126458199466099),(1115,100615985537177),(1116,968388282987126926),(1117,128657491705979),(1118,128653464559646),(1119,15436013683),(1122,8486340029205837258813),(1125,8671005645374336917646),(1130,113257684557902),(1131,4058499894839288782862),(1133,14430150809),(1135,102262836715616),(1136,8486340030308973068315),(1138,102816686727321),(1140,15704899695),(1142,128650310320175),(1145,124259512279154),(1148,837756400364838942),(1149,4353683833214512390166),(1150,15705260155),(1151,12214788211),(1153,103366643654770),(1154,113812741693455),(1155,102816753819802),(1159,299617459219596615550576746528),(1160,118761685508210),(1161,396364601467789343),(1162,1044962122311000233),(1163,571994192503022884788084400151),(1165,837755300651688018),(1167,12215058489),(1169,120410080534685),(1172,1058473471284396146),(1174,517963990832963606),(1178,846779546565034098),(1182,510086307918688286936800813088),(1184,990912329042026610),(1186,837769594504372278),(1187,819742001720664094),(1191,113254932553775),(1193,120410617757855),(1195,927828388952268815),(1199,120960977617083),(1200,1053960524197716082),(1206,7785332210516859183202),(1207,806210858115325990),(1210,129208119681138),(1211,1058470170803519662),(1212,87421577265242),(1213,1058466323049865370),(1215,927828392173494287),(1217,128656685785135),(1220,544988887064903712),(1221,972895730905194646),(1223,1040432130981847154),(1225,2474753587291223978450729214271520),(1228,118211594494102),(1229,1035946125889749142),(1230,124257364795506),(1231,508960090112655377),(1232,15168397426),(1233,100616455315570),(1240,986391134678106271),(1241,1035928531287408799),(1244,87421577461793),(1246,12214255646),(1249,851283145856974962),(1250,129207314784410),(1252,292766414593589277),(1253,553978492321464352),(1254,1058466322915647686),(1256,6715263390866586460175),(1257,63173938059685388611739663),(1260,977343248056573984),(1263,8634062633025789968498),(1265,65893172495472089247703110),(1268,1053945129088696474),(1270,481939042305957930),(1271,129207784399021),(1273,4464404830053214715921),(1274,12215115830),(1276,1040449725517127830),(1277,128657491091546),(1279,7600842271569211555862),(1281,129207784661197),(1282,129207784562893),(1283,788217356233130129),(1284,932332544308986001),(1289,12550774954),(1291,70730203781850436070662176),(1292,127008761110697),(1295,680106769611423799),(1301,436899197002973213),(1302,4169256924873861890073),(1303,304564381902401096526481186848),(1305,10470228001),(1307,963800558974787598),(1308,4464621029227030503494),(1309,927841588997636143),(1316,3793251339715486174726322009661454),(1318,10201276503),(1319,100615985537057),(1321,10469965857),(1322,968370137823649937),(1325,9664659489),(1330,100063746310208),(1334,981886983012835361),(1335,14362542169),(1337,15435948096),(1338,963800558974787610),(1339,64878904459323),(1341,981868288160776281),(1344,67078129041455),(1345,1058466322848489614),(1346,87971601817753),(1347,129207784300717),(1349,102265050841121),(1352,120409074098346),(1354,10671595673),(1356,1035941171509780551),(1358,11031603344631304355874),(1360,4243161000257375363101),(1369,436899197137412125),(1370,7449870383),(1374,698105774689484831),(1376,1058448729051619482),(1377,8670987648019868377263),(1383,118761685827735),(1385,752164363649351735),(1388,4058639516323945988113),(1389,120407194804366),(1391,130305953980587),(1393,113261912383542),(1396,1058449279075868826),(1399,15705358447),(1400,127008761258150),(1401,14765744330),(1405,128657491189824),(1406,120960977617053),(1408,102816619479190),(1410,436896997979717657),(1416,819740898450939932),(1417,932332544577454225),(1418,508960090113040416),(1419,87421711024152),(1421,1035947773546389627),(1423,8080642292014457733263),(1425,128655075237994),(1426,1062970472500002995),(1428,100065759207481),(1429,14564376781),(1430,1058448728716075162),(1431,117269494144196338226946082),(1433,436899197540114461),(1437,1062978719843836079),(1439,102816485294234),(1440,1040455773166624918),(1441,127008023109787),(1443,436884901942657053),(1445,120409073991837),(1446,65892286822053728135725086),(1447,128655075172406),(1449,7895751452434283102240),(1451,1035927981598785678),(1455,128655343607866),(1456,4353895519991332724758),(1458,1040428282691272873),(1459,819738700904136727),(1462,100615985512590),(1466,126457663119438),(1467,355810211233259542),(1468,119859250684024),(1469,1044962121573064870),(1470,98967590600768),(1472,102815008759950),(1473,15705006203),(1476,118208238706845),(1479,101716571013289),(1480,6862481561285260869664),(1481,711652308370792478),(1483,4243043903368260198426),(1487,100616455323807),(1492,7932924208287813410846),(1502,842260002139545633),(1505,644071377401937999),(1506,927841585306673206),(1507,7600878300365559554063),(1512,6309281904905026920462),(1513,4353827965996922167366),(1514,508942495779250208),(1515,436899747497443360),(1516,3793251339715486237786613404139551),(1518,968374535332282392),(1520,824246703410593945),(1522,119859250684000),(1523,100616052662429),(1525,515045623493308057539496787994),(1531,1053962171786838080),(1532,4464621029224748613657),(1538,129205234262191),(1540,120410080764061),(1541,3800470679781707800623),(1543,15436537920),(1544,8043618185727237677083),(1557,8486430115490425069607),(1559,128658296397871),(1560,508960090381090833),(1562,481917598943272974),(1563,927828391167139870),(1565,128655343706227),(1571,725166959234351120),(1573,98967590600800),(1575,1035927977906790439),(1581,4464621008333423632416),(1584,355810761995763743),(1594,963853889651212320),(1600,1058442131310518414),(1604,119859250683968),(1606,824254950418817166),(1607,6715326459404452364314),(1611,103916399558752),(1622,62266395036612806949855264),(1624,13825335343),(1627,927820692370874383),(1632,8670956116771672571968),(1642,8043744286519219970071),(1643,436884901741330463),(1646,66498483964537087903039633),(1648,8117382631936224346265),(1649,69519949783159397037760543),(1655,544971292731113504),(1658,927841584031473721),(1661,126454441369630),(1667,113259361976353),(1668,102262836715584),(1671,126456051982451),(1675,549504033107746863),(1676,1053955574985613390),(1677,1053944575439527979),(1678,119858982215770),(1679,128655343706232),(1680,1053944577990287390),(1681,128657491189880),(1682,1053944579600900150),(1686,837748703783444496),(1687,981886983952359454),(1688,102266796171322),(1689,117658214129692),(1695,981886983549706264),(1697,12214788208),(1699,981886985562972214),(1705,927825092632322126),(1707,837753100084912186),(1715,8670987648569691291822),(1716,128655343706224),(1717,1053968769125146726),(1722,126456320417850),(1725,7986897008),(1729,981897980947685454),(1730,968390482211307670),(1732,53332488683552),(1734,963857189662777374),(1735,549504033309073455),(1741,837753101829955608),(1744,981886983012835344),(1751,126457662529632),(1753,62266542407908912563437600),(1756,1035947773545898086),(1757,126456320352314),(1758,15435948128),(1762,14362214489),(1763,102262836756595),(1767,128655343706208),(1768,4169401060405050613791),(1772,118210050850999),(1774,896282853884354658),(1776,15436021871),(1777,119857371365409),(1781,4464621008332886638617),(1783,113261912113209),(1784,15436013632),(1785,15705161839),(1790,1035946124346056878),(1793,102815008759953),(1797,116010759012502),(1803,851247953900666912),(1805,529893348768790933456128565262),(1816,981886980864598043),(1818,549502383840256055),(1819,544988887400505376),(1828,508950743660183566),(1830,4464621025927757422624),(1834,8596727727235715833911)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2568065 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4bc00a84ff0021 0x1b1402c81bd0dea 0x4be00b807d0dde 0x112c07484711c6d) (w 0x133c1a08af30892 0x441e588f3090e 0x13dc0d7812f08f2 0x42c005805500b2)) (q (w 0x1bbc0de86f50d8a 0x4be03e86e7002e 0x4bc45581bd02fd 0x420bfc07d002e) (w 0x5fc13481d384a6 0x1b9c09786ab1156 0x1f400580550dea 0x1560de80ba8017))) (q (q (w 0x1f409788ab002e 0x4bc275829c825f 0x1f437786e70016 0x15aa005c0170216) (w 0x2c292407d9162 0x5fe45f8382825f 0x4ba0ffc1e50016 0xb4150412f83ca)) (q (w 0x2fc08b821305b6 0xbf406f879303ca 0x7fc0978de11b7a 0x371c05d412f8016) (w 0x18a106c8bf03ff 0x18d417786a90b82 0x22fc36480bb0052 0x1b6433a86d1041a)))) (q (q (q (w 0x4642f640638016 0x112c22b849d0096 0x359c1a884d915e6 0x4bc24a86d900c6) (w 0x2c45f8a770016 0x18c53b86ce80c7 0x1262031c00b117e 0x4457983c7045a)) (q (w 0x13b41af82ff0f4a 0x2fc08b82770192 0x280c6f08571117e 0x36f43bf8351092a) (w 0x18e005812f00c6 0x18c064caef0a95 0x832031c00b117e 0x342405d412f9bc2))) (q (q (w 0x2c45f8063041b 0x8b40058a72845b 0x35d405d406380c6 0xd5439c422d8016) (w 0x2c11680df0e82 0x117c2b98584848b 0x94e06a80d10c9e 0x14ac1e287f711c1)) (q (w 0x94c05d80d10f8e 0x2c0858245045a 0x3744364424580c6 0x10743c542538352) (w 0x1c5207bc0f7094e 0x5bc009808519ba 0x54c07b8ce1020a 0x408c86111b42))))) (q (q (q (q (w 0x18c12986a90b82 0x38c433a86d101a2 0x2de409886cd085a 0x10b45bc817b048a) (w 0x4e36782450d9a 0x3de00580bf06fd 0x2de407b808f1821 0x4e1228013052e)) (q (w 0x1564364803f0005 0xac24984c907fe 0x1fdc048863501a6 0x34421283c50bf6) (w 0x393436740038cea 0x440d486c90db2 0x91400986dd0006 0x1b3a01fc00b00c6))) (q (q (w 0x1aa436c84c10f32 0x1b540018011007e 0x4c031800b0dba 0x2fc40a4003848a) (w 0x914069c00b007f 0x41658889ca81ef 0x46604e8b610e3d 0x1d9c68f86c306a2)) (q (w 0x103c1f941318ade 0xd4404786bc82a7 0x15e435a415382a6 0xec4008813102a6) (w 0x117c3fb84470ae6 0x35414b80f7020a 0x91400980030aaa 0x18c005810b01a2)))) (q (q (q (w 0x18440e78a748007 0x1b6401f86a9109a 0x4e40a86d50dba 0x19d436880010c21) (w 0x22e418040018dba 0x1ecc02588db0d1e 0x8046d081c11176 0x1b340008a750097)) (q (w 0x1b6400986cf0d52 0x18c001803f0b82 0x2ea000c00b045a 0x2c30380139042) (w 0x14ac05f874681ab 0x35400580bb01ef 0x174206ac00b0026 0x174c12a4105843a))) (q (q (w 0xa4415b82b90406 0x19fc2b7808f03ba 0xe43ec85570e6a 0x140c0878b791b06) (w 0x3540058b1b1a8e 0x152201cc0030002 0x155c2b7804b14f6 0x20545bc84c10a06)) (q (w 0x43466a8b1b1b72 0x155c58d80390fb2 0xc005800101aa 0x2ec07b86068003) (w 0x12e1a784da8073 0x2502069c0d301a9 0x2c5422e84090896 0x12e025841481ef)))))) (q (q (q (q (q (w 0x4c63b880f70e9d 0xf1408680911335 0x7c086415386ea 0xdd40a98011003f) (w 0x406980030016 0xb8c53a415380c6 0x185a0bdc6c30e3e 0x24c41a89990096)) (q (w 0xcb4171810d0122 0x18c00f404b878a 0x2740a786b4803f 0x12c008801f021a) (w 0x34c001815302f6 0x29d200fc0630002 0x7c2498d250056 0xc00080d501a6))) (q (q (w 0x6c2000c0630016 0x2c6dd40038622 0x2fc6de401f8002 0x202c27688c48097) (w 0xd84253856c81a7 0xb40808b570622 0x1444086810f0122 0x1dfc0f182b501a6)) (q (w 0x37c57787c90f26 0x1c2080c11704ee 0x36f4080801105fe 0x18c6f085710216) (w 0x37c000800b022e 0x402582fd003e 0x53c6de401f8016 0x1dfc57782e30022)))) (q (q (q (w 0x7c00580011bc2 0x262c180400180c6 0xb434e401f882a 0x12e2e5880501a2) (w 0x46f88c8907b9 0x3dc00840718016 0x1b8437885e51312 0x1b9c03886f500c6)) (q (w 0x18bc2c340df8002 0xf8c34e835107c2 0x1a3c1d783428203 0xf8c1a883c30202) (w 0x2c000806301be 0x66402a406380e2 0x2c0008df100c6 0x2c00a85848003))) (q (q (w 0x156000810b0cf2 0x409c881501a9 0x2c09c8dbd0016 0x2fc1eb40638002) (w 0x1bd4373840f0bba 0x2c00a84330022 0xf0a038c00100c6 0x6f41f181010d1e)) (q (w 0x15403880d50186 0x4005810b1056 0x2c0318a7300c6 0x1a043a1800c8003) (w 0x18e0e6800c80ab 0x1c6139820303b9 0x30e6408c8d02dd 0x111206ac3cd0221))))) (q (q (q (q (w 0xee418a40df92ea 0xaaa080c403080a 0x7942004153928a 0x444482848482f7) (w 0xd9a0d8c45b0333 0x13bc3a541c1829e 0x105408041cd8e22 0x80e59586b88203)) (q (w 0x87603d80790a39 0xcda116cdc51259 0x25ec4e6813700ea 0x3a4189833303b6) (w 0x13741a8812708b2 0x3a629d821a80eb 0x86e3b884ef0e3d 0x1f520a1c1430e91))) (q (q (w 0x57c21a4245891e 0x784117821682bf 0x6c0bb803d03f2 0x7e64ec84048037) (w 0xc4420a8acf003d 0x2814187801f8602 0x43400d8110842f 0x94e28b828c845f)) (q (w 0x149a12ac84f0f25 0x1872139c13d0a66 0x82c2c4427f86fa 0x102421887a4850b) (w 0x184402f86dc8513 0xa261448a6e80bf 0x14a0dcc1b900b5 0x754027405383aa)))) (q (q (q (w 0x7a60f4805a809f 0x16a0f6c1ed00b5 0x61402d41ef83de 0xa4e0ea8792830b) (w 0x16a023c04700b5 0x60402d404d809a 0x826104805a8303 0x226a14ac1d511d1)) (q (w 0x7544bb429783aa 0xa8e5b2805a853b 0x16a15bcb8f00b5 0x229c02d42b99586) (w 0xafe210805a857b 0x16a166c1d513a5 0x221402d42db86ae 0xbbe0ea89fe85cb))) (q (q (w 0x26ca17ac1d51bf9 0x7546b342f983aa 0xc26560805a85fb 0x108a188c1d513d1) (w 0xc2c02d431383aa 0xc56602805a8617 0x16a18ccae900b5 0x2a1c02d431b965a)) (q (w 0xca659d805a8643 0x16a199ca5500b5 0x281c02d4337922a 0x1ae035805a8677) (w 0x16a1a2c86900b5 0x263c02d434f9066 0xd5e0ea846a86a7 0x16a11ac23500b5))))))) (q (q (q (q (q (q (w 0xa0402d4135826a 0xd7648b805a8503 0x16a1b0c48d00b5 0x2f402d43658e02) (w 0xdae290805a817b 0x16a16ec1d505b9 0x232c02d425184a2 0x3060ea80c086db)) (q (w 0x16a0d0c1a100b5 0x7542804187830e 0xbb6176805a86ff 0x16a1c0c84f00b5) (w 0x1402d42cb8596 0x7560ea8236800b 0x16a061c0c300b5 0x16b402d408d811a))) (q (q (w 0x16e150805a846f 0xbf2150c0150021 0x49c1c043839032 0x11d4016880e870b) (w 0x26821c4c2a1024e 0x5c4209438b8922 0xef4359439b8122 0x13b444086568747)) (q (w 0xebe3cc8010875b 0x250415d845f0c59 0x103c150865f011e 0xd8c697883d0812) (w 0x195c28b866d075a 0x196433486710cc6 0xeb612480010b2e 0x12541a8856109b1)))) (q (q (q (w 0x1bb45398880876f 0x7940bf43b98d8a 0x2ec276800e82ff 0x34c2e243c18a2e) (w 0x212c15e814d01a2 0xd7c00887a5014e 0x1341e0876305fe 0x5fc05d82931b7a)) (q (w 0x9dc0f283ad0a2e 0x1b541ad86d881a7 0x5fc12a8a7682ff 0x145c1dc80d3024e) (w 0x34e1d683b703ca 0x4ba0bfc14d0701 0x145c10640d381a6 0x3bc185412f8efe))) (q (q (w 0x8046cd8d2d02a2 0xa4545884d17aa 0x1b5436c836303ca 0x4bc13b85170d9e) (w 0x1dfc1d6851714ee 0x34c3bf81ff01a6 0xb8c0b940298a2e 0xccc6ab805e81a7)) (q (w 0x8042f683af0d9e 0x170436286cf0a2e 0x1b5436e84c10492 0x17e1d68385075a) (w 0x9242e08bd50d89 0x4bc3cc82a0825f 0x1b7436284c100be 0x17e36786d50db2))))) (q (q (q (q (w 0x4be1aa80d31911 0x32241a883e30b0d 0x29cc09780150176 0x145c37686f50dce) (w 0x2444008412f8052 0x9dc1af82ff0812 0x144431782bc82e7 0x1cf20ffc4c9015a)) (q (w 0x440a78db90c7e 0x145c05d855703fe 0xeb4097805f0052 0x1d1c14c80ba841b) (w 0x83628b820d04ab 0x15c46de8173001d 0x4bc0148517041a 0x3e1d68385075a))) (q (q (w 0x1f620b9c517085d 0xa40b98c5b01a6 0x4bc07e800f025e 0x20fc32340d3801e) (w 0x36e207ec3511246 0x3f613b80fd107e 0x1f6411883511245 0x145c207842f01fa)) (q (w 0xe0c5f240fd8542 0x1d2c03387a30176 0xa4c06980fd0e8e 0xeb428b8249001e) (w 0x7fc0bc400f825e 0x145c05d804d16f2 0x3c6f083ad0052 0x7ec51781ac81a7)))) (q (q (q (w 0x4cc25d40fd8ee2 0x296c52981490092 0x1d3c3b380d301fa 0x145c02f812f001e) (w 0xf8c56d400f875a 0x213405d86131912 0x145c37686e70de2 0xaec0b0405f8efe)) (q (w 0x3f622183ae81a7 0x20bc07783cb0d0d 0x3f40168047000a 0x1613b84c10402) (w 0xe5c01480f70a15 0x1dfc002800f0e2e 0xeb4007802900be 0x27c19d8da0800b))) (q (q (w 0x36e42ef8d3f0402 0x1dfc28b80bb000a 0xa4007805f04ee 0x9fc3914005875a) (w 0x145c002825480bf 0xeb406c800f0efe 0x17941c486e0800b 0x29b207ec6ed0dce)) (q (w 0xa3404f88890676 0x4be09381490976 0x27c08f833b1371 0x1d1c388830700be) (w 0x5415080fd025e 0x3c28b8005024e 0x3dc63a4005875a 0xf2c343802d15b6)))))) (q (q (q (q (q (w 0x1d3c38f839712f2 0x2ec2ab8b790ee2 0xeb4014800f0efe 0xe2400286dd0a2e) (w 0x1c7c3b88767072e 0x3c1d680050e9e 0x322407b8b52800b 0x1bc42f286e10176)) (q (w 0x17e3bf85170dce 0xeb406c8bd50009 0x3c014805f04ee 0x1bc4219850480bf) (w 0x5946dc40f78dda 0x18fc06c40fd8c8e 0x3dc1d6825301fa 0x1402f80150542))) (q (q (w 0x14da07bc029001e 0x1d1c3a587110f46 0x3c02f82a101ee 0x28bc0d2405f800a) (w 0x7ec3b386dd0492 0x302a07bc6f50ee2 0x11d4020803b02be 0x1d9c1cb80f70542)) (q (w 0x17c3a7871f0ee2 0xa4264800f000a 0x3e1dd801e800b 0x4fa014c0d100b5) (w 0x1224325403b950a 0x9621980248083 0x19b202dcbd50fb1 0x61a02fc66909da)))) (q (q (q (w 0x2a2c0a585ed01c2 0x4207bc6cf0d8a 0x3bc34e40fd957a 0x6d402681e5025f) (w 0x4ce00b86c50cae 0x19c4331840f04f5 0x52c026812e8297 0xd4457983d90022)) (q (w 0x5ce13d8662825f 0x10240b980ad06c9 0x103c19141738862 0x1bd437386e502f3) (w 0x2d9c0cd8b04836b 0x2f5c311817f0c26 0x1bd437386e5081e 0x1d020cdc04d0492))) (q (q (w 0x287c15e41ff84f2 0x9240bf891f01c2 0x7fe0ff873282ff 0x16fc55982ff0c9d) (w 0x442a881ff076a 0x19040fb8b96841b 0x52c0cd817f041a 0x4cc2a8812f0022)) (q (w 0x92400280170416 0x924099855102e6 0x4be00280170416 0x366c00882c10889) (w 0x3bc06e80fb10ee 0x7741028d2d008e 0x1b6432b853f03ca 0x5c36786c50b82))))) (q (q (q (q (w 0x1400b828481bb 0x2c5c31b41338aa2 0x1b9458a8a2b0832 0x1b9c37885e50dc2) (w 0x5345c441738dea 0x92453b80dc829b 0x1400b820b025e 0x354c27787aa82ff)) (q (w 0x20bc0a68485039a 0x582013c1cd004e 0x5fc2cd80271542 0x37409980fb02e6) (w 0x1400b820b025e 0x393437040278492 0x4ce37a86e70de2 0x5fc0e689890435))) (q (q (w 0x52c0728187105e 0x4bc12480dd0aa2 0x53600280170416 0x86c13b82ff0081) (w 0x4cc0a6817f039a 0x92406e85510022 0x1400b820b025e 0x11c01481868083)) (q (w 0x73410d825b0436 0x4cc0a5821302fe 0x4bc06e85510022 0x92400280170416) (w 0x86c17f85be8053 0xed4014817f039a 0x44099804103fe 0x82c09780dd0aa2)))) (q (q (q (w 0x9c1248005002e 0xa603a8342804f 0x84c569829b03dd 0x18434580c68083) (w 0x1860428ce10312 0x2fac1d584a70595 0x49c032806101a2 0x186042832b0542)) (q (w 0xad40308ad303d9 0xed419580910082 0xa4330892d0542 0x198c20780bb1106) (w 0x82c41585f708e2 0x19c44a380270542 0x5c47c86570492 0x2cc0e64029800a))) (q (q (w 0xa41c080f70bb6 0x6b2013c027024e 0xa6105866d11f2 0x1b743628c5b0db1) (w 0x6d2030c0270083 0x103c0998b15029e 0x1bc437386f50dd2 0x82c31086f080cb)) (q (w 0x1840028017004e 0x7740ec8e3480eb 0x18401382770aa2 0x6b43b8407580ea) (w 0x1400b820b00ea 0x1860308551004e 0x1b6454584f107f9 0x9c00280170416)))))))) (q (q (q (q (q (q (q (w 0x2cc55a407580c2 0x82c03a8a770167 0x1400b80270052 0x2043fe402780c2) (w 0xa040c0816f00ae 0xb5c0e484910642 0xa60138005002e 0xbf416240418082)) (q (w 0x4410581330922 0x5c16b80290392 0x215202bc005004e 0x244030c3f50606) (w 0x171c14881e280eb 0xc0457881710176 0x124410580991406 0x1040028027002e))) (q (q (w 0x2ea020c05704ee 0x15c13b804100b6 0x1400b80290416 0x5c05c82d68083) (w 0x1bd419a802880af 0x10f40d1817480b7 0x37bc1808af102e2 0x2de40ea80991406)) (q (w 0x1dc40fd805b0176 0x1b7437a86890eba 0x15c00b820b0082 0x1401380290922) (w 0x10fc08e40418492 0x124406f829d00f6 0x7541f185e50902 0xa4093801705ae)))) (q (q (q (w 0x1b9c2078027000a 0xa5a02dc0410542 0x124419e8929032e 0x1bd402d82c48133) (w 0xa402b80170416 0x5ba02dc027000a 0x31c14340dd832a 0x92403a80c7819a)) (q (w 0x1d472a892880eb 0x12440a4840f0c9a 0x92404c82a1024e 0x5c430a80c680eb) (w 0x10409380170416 0x1401380290132 0x27c06640df8492 0xb5c06f863d019b))) (q (q (w 0x2640208127002e 0x1401380290922 0x5945f240df8492 0x1d406f8a330176) (w 0x15c00b820b04ee 0x10400a82030052 0x15e02d8027000a 0x193406f826d0199)) (q (w 0x16c02b874f0292 0x49c00b82d70406 0xa404c8041002a 0x161248005004e) (w 0xaf200bc0010cad 0x14d4175402781de 0x90a014c0051876 0x1bba020c0051876))))) (q (q (q (q (w 0x30ec02bc6f10322 0x1d2202dc535000a 0x36403ac4eb05fe 0x2c45e827d1876) (w 0x37cc24b88090022 0x10402d8029000a 0x49c01d883a8017 0x22f201dc0470053)) (q (w 0xe6c32940478002 0x84c023804d0246 0xa840208df316be 0x2e002800b024e) (w 0x10637884eb0ddd 0x2c023c2950175 0x2e29a80051876 0x16e22f80850205))) (q (q (w 0xeba042c0050429 0x35ac24984c10056 0x347c36c86c50016 0x33600286d70f1a) (w 0x2c24f80910821 0x9a06fc0051a3e 0x36cc000865700f2 0x170406680df0d96)) (q (w 0x1b3c042815d0f1a 0x1b6400286d70492 0x2e42042c2491a62 0x1b1436c808503f6) (w 0x140b281c4810b 0x2c3678a8b0176 0xa8429d800516be 0x141754085810a)))) (q (q (q (w 0x61a066c0010416 0x78c15d858301ca 0x50c5ea82010bfe 0x155445d8d2104ee) (w 0x3340de8d1f1ad2 0x3360008085000a 0x4105800500ad 0x9dc2d1874880af)) (q (w 0x2ec6f9827d09d6 0x4105800500ae 0x42844057819a 0x64202bc057019b) (w 0x15c0a180010416 0x15e0008509000a 0x2142aa816501e9 0x140de82771176))) (q (q (w 0x347c2aa81430016 0x16042800500ae 0x1db2005c04d15b5 0x17c440405788d2) (w 0x17e00086690cae 0x1b9c07080d303c5 0xafc05f826d0d9e 0x17c4fa80ab057a)) (q (w 0x2fc331405f800a 0x40028655010b 0x37e45f82ea81a7 0x19a433881a906a9) (w 0x40028655065e 0x2fc1fc405f80be 0x1402f89f50352 0x3d600289f480bf)))))) (q (q (q (q (q (w 0x3de3a383550e9d 0x34c07a81a90071 0x9b42d7403995de 0x23e434d81038b46) (w 0x19b433886590cc6 0x17c00080050caa 0x3d40558246823b 0x47602f811d009a)) (q (w 0xc8c594800b0d65 0x23fc008887304ce 0x1adc35f86b50caa 0x125c04488090d56) (w 0xdd4002811d1876 0x2e02f84a90002 0x2a605489f505ad 0x198c3cf887f0205))) (q (q (w 0x19b469086710cb2 0x17c00580a90caa 0x3d4081c0050002 0x2a4081804d0212) (w 0x14000805f0016 0x9e05580268017 0x17dc195885b0185 0xec256405f9056)) (q (w 0xf5c093805f0153 0xe601c80050016 0xcac06182830b5d 0x49c054882b0bee) (w 0x17c11b882a80bf 0x194a054c00507ae 0x61402f80a90076 0x1400583d70072)))) (q (q (q (w 0x400289bc8017 0x196467d8d8e8073 0x149202fc0010cda 0x2c01c81a90526) (w 0x30e114829e8153 0x2c0d4805f0156 0x19b201cc0a90072 0x19540d4869b1b1e)) (q (w 0x19c432c80050016 0x258443f405f8002 0x19c43368d8f0a52 0x12f2054c6550352) (w 0x6a418b88590282 0x2a207ac1af09ee 0x1964002800b00be 0x25146c7405f8002))) (q (q (w 0x363a054c0050d56 0x1aac05481d51a8e 0x207a054c00b000a 0x1afc054827305ba) (w 0x2a601c800b000a 0x6a402f81f30015 0x14443b741038152 0xe4084c4c90922)) (q (w 0xddc058813a823b 0x1b046bd88b103f6 0x2a408e81030aee 0x2a602f80390016) (w 0x40e00289f500bd 0x2db4016804903f9 0xa54167817101de 0x17c24b8a190016))))) (q (q (q (q (w 0x47608180a90072 0x2a40d480470015 0xe4c07a40478206 0x1b9419184850022) (w 0xdd436286e90dde 0x3d62ca84a90016 0x3e42ff88010c49 0x114432480e11122)) (q (w 0x165402f800b17ae 0x1cec01c810301ea 0x2c234811d0152 0x2c02b81030352) (w 0x15e08181a90152 0x2c02b88ed0175 0x15e08181a90152 0x125c02b88091161))) (q (q (w 0x17d202bc0390152 0x1d845048d33070e 0x268c0c1818c81eb 0x3d4114874d0796) (w 0x2ae37a89610156 0xf9c14488b71235 0x7ec05587210952 0x14b400586f50ee2)) (q (w 0x2584023887d0022 0x17c054810300ae 0x267c2fa40f58072 0x2ccc69980e11626) (w 0x7ec055872101ea 0x1bd443e887b0ee2 0x2584008852d0016 0xe402f810300ae)))) (q (q (q (w 0x2a2a005c0a9008e 0x141eb848b116e 0x28cc05288228073 0x49c5f38127027e) (w 0x1402f800b07ae 0x2a0c0ed804e8017 0x11e1a88af30932 0x1bb202bc4f104e9)) (q (w 0x36346c7405f9102 0x23e434d80ba8153 0x2c00086711106 0x198c16b80be8157) (w 0x2ac00280010caa 0x1400086548157 0xc0c202801081eb 0x225c06a80910812))) (q (q (w 0x1b8432c82ef162a 0x40e2f2800b12ae 0x17a08ec55d0ce1 0x2c6f9805980b2) (w 0x17c08186f080bf 0x3d400580170dce 0x22405f40178156 0x2ac0008663092e)) (q (w 0x198c1cb811d01ea 0x5c000865d0cda 0x5e00580ab1876 0x16ec41a83031699) (w 0x102420c86a517ba 0x443388397162a 0x19ac1cb86711312 0x3d432e866d0cc6))))))) (q (q (q (q (q (q (w 0x400580ab002e 0x1aac0e38058802f 0x16600286c50de2 0x2c0028ae302a5) (w 0x102458a808c80bf 0x3ec20180d903ca 0x2fc05881851c16 0x17c13a80ab8016)) (q (w 0xdea07ac01700b2 0x2ac00580f50cfa 0x2ae00b805900be 0x15c43bf84ef0119) (w 0x17c02c800b0156 0x5a02cc01701b2 0xcea02fc00513ea 0x237c192408d814a))) (q (q (w 0x1660058059039a 0x106409181510c25 0x1bd458a802d196e 0x16465886e10116) (w 0x17c00b80b10016 0x3d60d680588157 0x7ec07a82f305a5 0x2c02c8cb10156)) (q (w 0x2ae02f80170162 0x2c0608b470c9d 0x5c02f80590dba 0x2ac29486c103f6) (w 0x2c1e740ab80b2 0x4400581328183 0x2fc02f40f58156 0x5440298ada81f7)))) (q (q (q (w 0x79400580ef0bd2 0x18342a88bd509c6 0x17c0058059002e 0x3d405580110a66) (w 0x3d606c80168157 0xd42fc40ab8156 0x1d2c0fd87111962 0x40e4e48640806b)) (q (w 0x2c408188910069 0x1435a800b0d9e 0x1d2c37381fb002e 0x237c02b80590156) (w 0xd602c80ab0e96 0x15e02f81a1002d 0x1dca02cc03501f6 0x1b843558b150812))) (q (q (w 0x264a02fc00b000a 0x2f1419686c31a8e 0x2ae0058cb1000a 0x264c41788910181) (w 0x7ec0058cb10e3e 0x17c05580b1093e 0x3ec01a801700b2 0x5f40c78bd48183)) (q (w 0x264c29e8d1b0b4a 0x41c06083970c1a 0x7ec05580b1093e 0xd400b800500be) (w 0x12a400580591962 0x2d402fc3e501f6 0x2c52055c00b0bca 0x1405ac6af10e6))))) (q (q (q (q (w 0x363a060c05f0016 0x58a08ec00b1a32 0x474017c00b005e 0x47600580350bce) (w 0x30408e83970039 0x16407d805f0156 0x311c0688330803b 0x2b640168123024a)) (q (w 0x262468d876d186a 0x347a091c39703f6 0x32c41c581231312 0x5c00880350016) (w 0x2ac060811d072e 0x7402c80fb00be 0xbc45d8122825f 0x32c401a801d025e))) (q (q (w 0x47400b80110016 0x3ec02f80ab0182 0x293458a401d80b2 0x30408e801d014a) (w 0x17c00880fb002e 0x7607a80590156 0x2c0e6881501ed 0xd402b4059803a)) (q (w 0x2244081405780b2 0x41c3a481af06ae 0x17e3a581fb0162 0x15c00e8dcf10b9) (w 0x1d2c01786e68157 0x21ec05580050d6a 0x1b9c02c805700be 0x7400286b50d9e)))) (q (q (q (w 0x5e0058017006a 0x195c4418a7705ad 0x5443f85530016 0x2c0008883002e) (w 0x3bc5f2400181a6 0x2fc17c830b01ee 0x5c1eb8001024e 0x76005877f000a)) (q (w 0x17f44178bc30f21 0x49c0058d071076 0x1400b83d70542 0x28ca00ec001003a) (w 0x49c046830b01c2 0x32c453b8038805f 0x5c15085330016 0x25d42688142806b))) (q (q (w 0xb45cf8171006a 0x32c45198be10f22 0x22440058039005e 0xf5c000801d024e) (w 0x18c200ec005002e 0x13bc07c852d01ca 0x341c09f883b14b6 0x5c1eb82a10016)) (q (w 0x33400e8001000a 0xb7a002c28f0003 0x105c219834b05e6 0x19dc58a877d08ba) (w 0x11c431b86e10dd2 0x196437a86e70d56 0xd041a880130de2 0x6e424a84df1696)))))) (q (q (q (q (q (w 0x9140f7400b8002 0x1bb41f185b10982 0x10942ac86f10dea 0x441081b90992) (w 0x303c0058013000a 0x5e67a83588017 0xbcc2e7401d8002 0xbe3be83070022)) (q (w 0xd6201ac2f3021d 0x4238802f10f2 0xd4405d8129003a 0x11c441084df0682) (w 0x2c0dc84951696 0x9dc1ac401d8002 0x74017c6bb0ece 0x2c0dc8b4b08e2))) (q (q (w 0xd443ba401d8002 0x400b80398002 0x10243b58010802f 0x28e458a8303060e) (w 0x19b412f872c80af 0x16600086bf0236 0x19c4098825f0021 0x402c80570d86)) (q (w 0x123c00b8815005e 0x2d2c2ac84710b62 0x2c0dc84c9084a 0x140008013003a) (w 0x22fc01f80ba8017 0x89c4e140178016 0x2c00b87fb068a 0xe2005c0010372)))) (q (q (q (w 0x41a88349092a 0x5c3bf800a802f 0x5e1a780008017 0x2c9200ecaef0c71) (w 0x1cac22f87f715be 0x407582c91812 0xfe10f8000805f 0x202bc2c30001)) (q (w 0x6e40004059836e 0x236115800080bf 0x2055c0f30001 0x3c400040c181d6) (w 0x34e1548000819b 0x2070c2a50001 0x3b400040e381c6 0x39e073800081cb))) (q (q (w 0x2075c2ad0001 0xabc00040ed8562 0x3c6164800081df 0x2079c2b30001) (w 0x89400040f58366 0x3e6163800081ef 0x207dc2a70001 0x239400041039116)) (q (w 0x4763848000820f 0x2091c95f0001 0x1442841298316 0x4c65c08000825f) (w 0x209dc2b90001 0x2c04000413f9696 0x50e48380008283 0xba20a6c59f0001))))) (q (q (q (q (w 0xb940004151800a 0x5c6110800082a7 0x20b9c4410001 0x325c000417d8b7a) (w 0x61e17a800082ff 0x20c4cdd90001 0x380c000418b8612 0x63e5de8000831b)) (q (w 0x20c8c9030001 0xc4c000419b8622 0x6be18a80008347 0x20d9c3190001) (w 0x1445241b78636 0x6f619480008373 0x20e2c9350001 0xd6400041c784c6))) (q (q (w 0x1a603480008393 0x20e6c72b0001 0x27bc00041d58c3e 0x76e34a800083b3) (w 0x20eec23f0001 0x2f6400041e39492 0x7be509800083db 0x2035c06b0001)) (q (w 0x2a4400041f38b1a 0x7f64ce800083ef 0x20ffcb830001 0x72c000420185a2) (w 0x81611a80008397 0x2106cb3f0001 0x26c40004135826a 0x85612e80008427)))) (q (q (q (w 0x210dc4650001 0x20c000421f8a1e 0x2f605e80008107 0x2110c36b0001) (w 0x159c00040cb8196 0x89e1b68000844b 0x20e8c1d10001 0xbb4000411b8236)) (q (w 0x642480008457 0x8ba00dc0050035 0x2c00e4005800a 0x8c641082ea845f) (w 0x2ec11ac08d02b9 0x124c577802b0d62 0x37a117c22f0016 0x8bc24988f30376))) (q (q (w 0x4643b3400b8016 0xfcc439840f0ce2 0x323a06fc8210022 0x59a08cc01103be) (w 0x158c0de4167817e 0x77e24a81bd8366 0x77c57788210b1d 0x23f411841df8016)) (q (w 0x86c238422f80be 0x8be005822e8437 0x2ea0efc1df0252 0x9dc0e4423182ba) (w 0x4d4009811714e6 0x45e410822f05d6 0x89a11bc08d01d5 0x8fe068810f005a))))))))) (q (q (q (q (q (q (q (q (w 0x8fc2cb81c90cb1 0x3840ae41c983be 0x45c0f281c9046e 0x63c11781df0016) (w 0x72430140e183be 0x3843bf88210016 0xc1c2ee806a822f 0x196c19f882b081e)) (q (w 0x45c1eb82a106e2 0x205400940e181c2 0x1982009c0e11b7a 0x125409d40e1877a) (w 0xefc01681c6822f 0x3ac238864102fe 0x4c0c580f701ce 0x2c399866300be))) (q (q (w 0x2ea075c013017e 0x3ac0b3816982d2 0x2e45f80130016 0x1c340b3c40f06e5) (w 0x2c0fe417f8cf6 0x2e00980eb0926 0x4e0b780f902a5 0x125400e80cd0379)) (q (w 0x134113401d8016 0x7416d804d822e 0x6fa075c00b017a 0x2f43fc81e5009a) (w 0x76005801d01d6 0xaf2026c0bd05b5 0x33400b8493043a 0x1612075c00b003a)))) (q (q (q (w 0x5c05e80eb0986 0x8d400e800b019a 0x2c00e80cd002e 0x2c072801681d7) (w 0x3ac0268017803a 0x2f42c2404d8016 0x2c00b804d0986 0x39470b821e809b)) (q (w 0x2bec2ea8d2304ee 0x5c075801d009a 0x85409740178016 0x49c01d8121003b) (w 0x95200bc00b002e 0x1fe401380bf0efe 0x9e00b800b017a 0xaf404880a507d5))) (q (q (w 0x2fc3998723025e 0xee05e837500d2 0x36bc0b4812f0315 0x1fe4013803b017e) (w 0x2e00b800b017a 0x5e0ce819703d1 0x432012c0250de9 0x8c2003c10f000e)) (q (w 0xee0db802791fe 0x2d3c13e80750081 0x2024008815d0076 0x1360db84970016) (w 0x25402681cd08e1 0x1bac0368872809b 0x1b647f801113c6 0x27ec02080750459))))) (q (q (q (q (w 0xec5a7827d0a82 0x125c404801102ba 0xc0c1c8403b836e 0x20ac035832b00da) (w 0x2c404804d0076 0xf4201dc1b7092e 0x15044fd80010afa 0x4440f814b0176)) (q (w 0x159428d817d0792 0x3bc0db815d0abe 0x23c020404d8436 0xee01d804c80d7) (w 0x6dc01d8df3004d 0x6dc6f98230804f 0x27b468e404d8076 0x207c591886713be))) (q (q (w 0x157c28c8487009a 0xec01380ef036e 0xaaa013c0f3034e 0x94201dc05f06ce) (w 0x22f42a0804104ee 0x60401d8b4f04fa 0x2024008803f02de 0x125c01380f50016)) (q (w 0x23fc2c8403b80be 0xec2c8404d86ce 0xee02f836711fe 0xcac036c0c5026d) (w 0xcdc1b0863d067a 0xfc03c816f0302 0x125c07a800b00e6 0xec2c8812700be)))) (q (q (q (w 0x9c02f88ff06ce 0x2201dc027011a 0x52c0aa80c51c36 0x18a44fc801111fe) (w 0xadc00b820900a2 0x2c07880130546 0x2040d981d1005a 0xec03c8073041a)) (q (w 0x1ac5a74013804e 0x4d407682b50176 0x4c1b388ff0076 0x7bc106816e807f) (w 0x4c01f804c80d7 0xfe01d806a8027 0x824039807900d9 0xfc15182b7002e))) (q (q (w 0x9c0058013024e 0x4e01d81290076 0xc8a00bc09111f5 0x1adc35986b510e6) (w 0x9e00888ff0b96 0x52a01dc8bd01c1 0x23fc00884a9004e 0x172c5a783a2804f)) (q (w 0x202400880ab0076 0x125c00980d10016 0x57447f859100be 0xfe02f801301a6) (w 0x4ac14580410779 0x2ac07381610076 0x4c01f82a100be 0x1ad400c80448077)))))) (q (q (q (q (q (w 0xd1c087867310e6 0x434267809d06ba 0x1c740a584eb000e 0x121c40f801106ea) (w 0x2d0c3c4807f0062 0x5740d380d10156 0xec02f801301a6 0x151445640078016)) (q (w 0x1fc20184090b22 0x34c0ae811b00ee 0xec003805f0026 0x15342e5814a8033) (w 0x34400c8011103e 0x17c00980d302ba 0x8ac05d4007800e 0x1c0c884708033))) (q (q (w 0x1e00980fb0076 0x67c0f88b7b0231 0x15c0b781810546 0x6bc15a80d103de) (w 0xc600380130016 0x71a01dc0ab0025 0xfe151820900a2 0xec09d81d50299)) (q (w 0x2c0038031007e 0xdd41b380268063 0xc401d84971012 0x134005801301a2) (w 0x39c23840278062 0x146a013c0270026 0x23411b807f0abe 0x1e0098027000e)))) (q (q (q (w 0x125c02f80f70409 0x2c00380138112 0x7142af8114804f 0x9c1a98185023a) (w 0x62003c00b000e 0x7fc2af8115057a 0x17c07a8221043e 0x1c05e881f0016)) (q (w 0x2f40f780ca8033 0x4a4003800b0032 0x6600380e50032 0x640d0800b0026) (w 0x10bc003c00b000e 0xec41e380de8017 0x205426c844506a2 0x2c24a85630aca))) (q (q (w 0x69400340139a1e 0x6402e88148033 0x48c225899b0022 0x20403c878312f6) (w 0x42009c01301de 0x4c2c74019995a 0x4e68780070526 0x322005cd0f0015)) (q (w 0x1aba009cd0f0026 0x316c003402787d2 0x313c630871e8063 0x2a740a840318062) (w 0x9bc0f3403b8386 0x3c402d403f8422 0x2cbc17881e08083 0x1c4c33d803f19de))))) (q (q (q (q (w 0xdc02189571bde 0x1164308658807f 0x3f4009404d8cda 0x4c00580d1006a) (w 0xb5401d8260806b 0x2f5413781fb00e2 0x13ec0bb86590cda 0xd432886650cd2)) (q (w 0x1b0a01ac4c9000e 0x2f1c00886b5029e 0x2c0f2810f05e6 0x34400380350caa) (w 0x343c003854f0026 0x56c0ac86768017 0xfc0eb8cee8027 0x10c29a86e10e3e))) (q (q (w 0x1c14a8206806b 0xfe05b81748077 0x1adc33980ff0d55 0x1954028c6bf000e) (w 0x6b400340578076 0x36a02fc53300b7 0x13dc02b8bc70862 0x1c01d813d0d7a)) (q (w 0x134003403b8016 0x1ae306800680af 0x1b6080857b1389 0x24c5ea81e50c4e) (w 0x1c608880070122 0x7ec344875d0019 0x32c403885d704ee 0x15c29a806b000e)))) (q (q (q (w 0x15c51b800b0076 0x24c036861280d7 0x90c0f281110122 0x1ac0038cb100ae) (w 0x15c51b800b0076 0xd60038057006a 0x105418683a9009d 0xec003800907f6)) (q (w 0xd40058431062e 0x13e0c982fa8013 0x13c40fd803f0221 0x14d402781e506d2) (w 0xbcc0d68368807f 0xec0038009007e 0xd402b85350016 0x1c02381b48013))) (q (q (w 0x1ba41ba85350952 0x4401a800b0076 0x170c1b440098012 0xec003804703ca) (w 0xd402b85350016 0x2ddc00340098012 0x1c5e38050806b 0x1afa01fc0090caa)) (q (w 0x4402381e500be 0x2409e803f0862 0x2600580070076 0x2e00883c70639) (w 0x3dc0f186e10dce 0x32c4008823305e6 0x3dc0f6403b800e 0x1c58a840f0dea))))))) (q (q (q (q (q (q (w 0x1c4c6588062807f 0x13e003894f0dc2 0x962017c02f027d 0x115422983a104ae) (w 0xdc01e805d1312 0x1c4c33d871f009e 0xbc0b08007007e 0x1b9c07b81e2807f)) (q (w 0xec003803f113a 0xd341a5403f8012 0x1a143aa805d072a 0x25fc3a587710e36) (w 0x584003803b007e 0x2a017c009005e 0x82005c0070086 0xbe004802f00b6))) (q (q (w 0x35ec46a800b0e9d 0x32c401785290a66 0x9b40c4400b800e 0x79430686c117aa) (w 0xbe0058009000e 0x344000c0f70001 0x1cf427484a50c96 0x1c017871b0de2)) (q (w 0x1c3a017c00b0012 0x5140b6871f02fe 0xee45881e50936 0x1d2c3b881670e79) (w 0x4c24d803b007f 0xbc00888b10266 0x2e003800b03ca 0x2c5444b8091010d)))) (q (q (q (w 0x2dda017c39716ee 0x5ba01dc0430bd6 0x3cc0a1818300b2 0xea027c26504d6) (w 0x3dc5d4403b83f6 0x2432c800717aa 0x41c5c940518cda 0x19643368bd504da)) (q (w 0x2e00380090016 0x240058187000d 0x1b9c06a86e280b7 0x17637886e112ae) (w 0x1bd43738e4d0dc5 0x1d3a02fc6f10dc2 0xd04724406382d6 0x154021839708c2))) (q (q (w 0x1c0fd84950086 0x17c0038cb116ea 0x2c00481e50042 0x1c65880bb00b6) (w 0x156005805b116a 0x61c32f8e4d0ce1 0x197400580070012 0x15433180550cda)) (q (w 0x1b9c017805c8017 0xec30540558dc2 0x2402a83671962 0x2ea01dc00b000e) (w 0x1c658803b1af6 0xb4a01dc00b06ce 0x32c417040558ab6 0x1c01d800b06ce))))) (q (q (q (q (w 0xee6c780068017 0x25b202ac1fb00a9 0x2d0402789f9090e 0x11c003405b8352) (w 0x19407f803e808f 0x44023849b0026 0x24408780d100b6 0x12a40d480070222)) (q (w 0x1b02009c00b0012 0x1c0098d7b00aa 0xddc03e40138012 0x2c0048013005a) (w 0x1c07b819a8027 0x6a424b8222807f 0x1494004800b0026 0x4e004800b0352))) (q (q (w 0x2bc07b8b43009d 0xa4c00482950016 0x2023c013000e 0x37145eb87ff01ce) (w 0x11c010873d0e96 0x1c00984f10012 0x5040ed82648003 0x7dc02c80ab09ba)) (q (w 0x4028401381ee 0x6a4003866d0152 0x2400580010cb2 0x261ef82a08003) (w 0x11c42fb80c10081 0x92a005c001024e 0xa842998007035a 0x600581e50002)))) (q (q (q (w 0x84a005c0530241 0x7ec06c404197a2 0xb405882d3008f 0x14404586f080a3) (w 0x1560588837005a 0x20402dc02d0081 0x17e3118c3080bb 0xea009c013007d)) (q (w 0x173c51d403b8352 0x1ec4a983410372 0x1c00580d9031a 0x48401682a10a66) (w 0x240008127023e 0x12404f883a8013 0x405682f68017 0x1ae0fd839e80cb))) (q (q (w 0x14e0c680530261 0x14c06c806b0265 0x6b2036c0070002 0x1b4008806503ca) (w 0x23fc000800701b2 0x2b458f844280cb 0x19447f858f0002 0x1940e0840080db)) (q (w 0x1bd403680110d56 0x1aac37a817b0dce 0x190c02e869c80db 0x2a04000800706ce) (w 0x400380d903f6 0x23fc036858f11fe 0x334205405d80ca 0x6d202ec00100ba)))))) (q (q (q (q (q (w 0x103c0998b150026 0x1b9c37a86e30952 0x1b0437486f1181e 0x4e02e80010402) (w 0x3dc020802d16d9 0x1c0238001000e 0x10602e80130002 0x4003805504e9)) (q (w 0x10602081e500ba 0x3dc34e81fb00b5 0x86003803f0042 0x10201fc051106d) (w 0xee02e80130076 0x2c424b80f7009d 0x11e45f88b11012 0x1cb405f84a902f1))) (q (q (w 0x1d543a587710e7a 0x84023803b007e 0x1c009804106ea 0x4072805d0002) (w 0x4e00080070172 0x400980e50011 0x8609385e88013 0x484010800b0011)) (q (w 0x49c00080e5023e 0x1c00980b30026 0x8c30b40018002 0x12401440099856) (w 0x2e00e81270242 0x1f0a009c49103e5 0x408d801317aa 0x7600385f7123e)))) (q (q (q (w 0x4003849100c1 0x8e2010c81f0022 0x17dc48f87c317aa 0x444368a6f0042) (w 0x1b8200ec007003a 0x184c32c86ab0b26 0x424881ca8043 0xa65ea80068047)) (q (w 0xa45c984390185 0xa60008069000e 0x25fc31382d90e59 0x303c014811b0cda) (w 0xa600080070bee 0x43c04880d103b9 0x4034800716ee 0x7401180288077))) (q (q (w 0x1c021803a803b 0x1a014c00100d2 0xd4193403b85de 0x416b80070076) (w 0x8601080068077 0x8201fcbd50235 0x5c19640218bee 0x57447e849f041e)) (q (w 0x1c4c1891f0176 0x28b438d40178002 0x21b401a86170d5e 0x17dc003801d002e) (w 0x2f1448740178042 0x1c12688ad0d86 0x46c49e80010236 0x442020c001000e))))) (q (q (q (q (w 0x44436853b178e 0x17dc00380170082 0xf1430140178042 0x260c01a80911b0a) (w 0x7400b8493061e 0x1062fb80070002 0x1c5c021c0930009 0x402086170d5e)) (q (w 0x208400b85f7000e 0x21b401a4041802e 0xd400486ae806b 0x5c020886d0d62) (w 0x2601085f7000e 0x182432a8a2d0cd9 0x1c2fb80210012 0x240dd85908013))) (q (q (w 0xa40044017803a 0x2f54336401d8bee 0x2411480071752 0x7432c85f70002) (w 0x2600b801d10fe 0x543708b150235 0x184c37386f50832 0x38c0d140178002)) (q (w 0x7600080071466 0x1bd4012831f0266 0x1b9c00b801116ce 0x1aac30980090002) (w 0x22445198132802f 0x80437183990bde 0x2437386f50832 0x5e00b86130dc2)))) (q (q (q (w 0x2f42010c0cd0105 0x1c09280f3005a 0xd60a4864c804b 0x5c0008015007d) (w 0x1dc201fc91f000e 0x1afc3138a9906fa 0x12bc01a800717aa 0x247c00b80070046)) (q (w 0x1f1201ac03f0022 0x1d2c04b83f7019a 0x207c00e8a6f17aa 0xd448f803f0022) (w 0x5c00480071962 0x6b404b837e803b 0xfe5ea8626806b 0x1c01180bf00c5))) (q (q (w 0x66a00bc01d002e 0x8a4004800701ca 0x5e00b8001003a 0x2400b8a4f1465) (w 0x14e40024009803a 0x184c35586ed0126 0xdd403482dd0cb2 0x1ac00480070002)) (q (w 0xdd403480070236 0x1bb200bc0010012 0xe3a00ec6ab0086 0x1b92001c38d0006) (w 0x1b9c43584290096 0x1c32c86130d56 0x241ba80690022 0xf6c17340418002)))))))) (q (q (q (q (q (q (w 0x10e35f86270ee2 0x422023c01117aa 0x247c02340498002 0xdd403480070082) (w 0x5c00480490002 0x1bb409686f4802f 0x247c5ea86130d56 0x24c0cc40418022)) (q (w 0x196430986ab0dce 0x102418b837500d2 0x1c08d8bd50862 0x241ba8069123e) (w 0x7430940478002 0x1a441080070cb2 0x2f54000800906ea 0xdd4034891f000e))) (q (q (w 0x46c02380010012 0x6c4373401d8002 0xdd403486590d56 0x345c2868032808f) (w 0x1b0a019c007052a 0x1c30786bf1bd6 0x4453780470066 0x207c48f801710da)) (q (w 0x241ba8069003a 0x10402140178002 0x740088007002e 0x4004837500d2) (w 0x401540178bee 0x904134874e803b 0x41ba8069103e 0x2402481fe8057)))) (q (q (q (w 0x27d4085820b0176 0x5c000837500d2 0x1c02482950012 0x33466040338012) (w 0x3340d140418002 0x1bc2021c001000e 0xdd4034891f17f2 0x1bb437a86130002)) (q (w 0x55a023c0090066 0x5c003802117aa 0x41ba8069123e 0x1dc2010c009008e) (w 0x247c5ea8763025a 0x440038033008e 0x241ba80690042 0x247c003803f0002))) (q (q (w 0x4004837500d2 0x46c3964021808e 0x1c01081ad006a 0x1a40198821123e) (w 0x27d4000800906ea 0x241ba8069002e 0x401c40218002 0x5c00580208067)) (q (w 0x1400340098012 0x2ddc6f7400b8002 0x1d2a00bc0070076 0x1b9c033889d113e) (w 0x1a010c2930cc6 0x8ec00340198032 0x37bc13b8ce2806b 0x8400c81fb19ae))))) (q (q (q (q (w 0x6c2e54019800e 0x6e04e8001000e 0x73a010c0010715 0xd201fc0090002) (w 0x11d200cc0110032 0x1abc35d8bc7178a 0x6402640358d6a 0x8401f8011006a)) (q (w 0x2c3a34019800e 0x401c80188043 0x2a00cc00102e6 0x40094035813a) (w 0xb5c04e80168027 0x4c00880490002 0x5c05a86b4802f 0xea00bc0130092))) (q (q (w 0x5c35f85d7013a 0xb5c02480130022 0x2440fc40138002 0x179428383030222) (w 0x85a00bc9570dc2 0x130400480171032 0xa4c00086ed02ee 0x2740024017800e)) (q (w 0x1bd437680170022 0x1c00086ab0dce 0xc200bc0131042 0x143b3403183f6) (w 0x316c0008821000e 0xc40034005800e 0x316c3f987668063 0xc400784ab034e)))) (q (q (q (w 0x2400080050122 0x1c00b81fb0026 0x313c00d88d6800b 0x1c0fd88210ece) (w 0xa4c002801118b6 0x1600380170026 0x1adc33981fb004d 0x18cc06b82188037)) (q (w 0x24000801f0e62 0x4342168d88803f 0x27443cb801f10e6 0x19cc00385b3005a) (w 0x1a00fc6b50d6e 0xb340014027801a 0xeec0078027005a 0x19cc0048001000e))) (q (q (w 0x3772001c0910d6e 0xb401b838f02be 0x26c2428393001a 0x7c001801110e6) (w 0x1aec3618a810036 0x19cc35b86b50d66 0x400b81fb000a 0x1c14980190992)) (q (w 0x1c02280131042 0x1d8c01a80108007 0x4336811b0d7e 0xe00980031042) (w 0xc01180290109 0xc0b284708007 0x131439740058002 0x3a408983030d46)))))) (q (q (q (q (q (w 0x92c5be80051bc6 0x1240ec8171067e 0x400a80070922 0x1b9c00182a1013a) (w 0xcfc2198bd2800b 0x117c57e869d0762 0x103c00a83e30182 0x11c41b882a10dce)) (q (w 0xe9a006c0030002 0x13ec000827103ea 0x1c0bb84c10a92 0x11fa007c53b081e) (w 0x2744898305084e 0xf401b853b0176 0x1c27d840f001e 0x1432d800d1bc6))) (q (q (w 0x132433b86e90dce 0x92c1b882a10a76 0x40b140058006 0x31c03780ce801b) (w 0x5c4625800d032a 0x124101809903b2 0x49c00480070922 0x17c40008003002a)) (q (w 0x274002813904ee 0xdc415083d70a76 0x19a2002c0070006 0x196416b86630c7e) (w 0x41b8824b000a 0x1600182a107ae 0x372006c0a10011 0x3408e8265020a)))) (q (q (q (w 0x4114822500b2 0xc23880050012 0x1668b80068007 0x1b82006c24f0fa5) (w 0x40038269005e 0x22ac37a86f103a6 0x934433400f8dce 0x7fc0028d430056)) (q (w 0x3e0038295001e 0xc003829517ed 0x219c0a3800c8027 0x207c6a1824d03f6) (w 0x3c0098a17000a 0xc00382950012 0x3624225817c800b 0x1ad4000832d10e6))) (q (q (w 0x28c269400d800a 0xeca007c0090002 0xb401e8037101a 0x4440f887301fe) (w 0x2f141d0839d001e 0x175435989930726 0x1ad436186bf001a 0x1433986b70d56)) (q (w 0x160018007052a 0xc00284930039 0x6ac0058766801b 0x274010809d1042) (w 0x14410800d0022 0xd5400181fe8017 0x30bc00586c30d76 0x2e0028003000e))))) (q (w 0xc0038c2f06dd 0x3600580051042 0x30bc00688fd1a2d 0x144108003000e) (w 0xa4002c0570016 0x17 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta4 : List (Nat × Nat) := [(0,115),(1,1925278),(2,12215107616),(3,46),(4,152),(5,10603462687),(8,1753174),(17,1925351),(18,53803065731103251281485872),(25,15772377295),(32,1058466322848145472),(33,15705268383),(41,113260369223727),(47,65892213062108375903633425),(52,12281856078),(70,1466482),(114,1302683),(129,10738720921),(141,14429339760),(174,15704932475),(198,10671562897),(214,67078129066031),(221,15704973435),(238,100615649935474),(245,100065222270992),(255,1917051),(261,7986405406),(269,10604134433),(286,1040449725315407986),(329,15435948079),(330,15704383535),(412,432381302046842912),(444,549505682576826415),(535,126452025442351),(604,8634112174265387573287),(607,117659958984814),(686,4178478472296005184516548727267360),(746,1053962171786944566),(956,9664077871),(1040,15436529783),(1067,4169401059852140388369),(1110,12214788192),(1207,806210858115325990),(1220,544988887064903712),(1225,2474753587291223978450729214271520),(1273,4464404830053214715921),(1330,100063746310208),(1354,10671595673),(1405,128657491189824),(1506,927841585306673206),(1514,508942495779250208),(1563,927828391167139870),(1681,128657491189880)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : fits4 (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).1 delta4 = true := by rfl
set_option maxRecDepth 65536 in
private def bank4 : Store4 := carry4 6 s2568065 delta4
set_option maxRecDepth 65536 in
private def prog5 : Prog := (q (q (q (q (w 0x19c43368c371325 0x4034837509fa 0x2c32c8663000e 0x86c00180050376) (w 0x8c0ff40038002 0x8c14a8a65000b 0x2f142ae400b800e 0x6b410588ad0d86)) (q (w 0x4003811b047a 0x12fc00280030216 0x8c14a80050016 0x49c0814005800e) (w 0xc00480050017 0xc0c68008800b 0x1d0442b8604801b 0x14c004400f8c9e))) (q (q (w 0x22009c003000e 0x10402f4015952a 0xc37386f10bde 0x2340728024802f) (w 0x660048001014e 0x2f52007c989001d 0x3e00783a503d6 0x4400783390d69)) (q (w 0x5400b80190066 0x1c149800d0ef2 0x3e0018013000a 0x1afc30089f30ee1) (w 0x4c0068017001e 0x360018015000e 0x1bb437a83790de1 0x25bc2ea400f95f6)))) (q (w 0x10bc0ae8d230972 0x20840068043001e 0x2c00280070006 0x772002c0030012) (w 0xc00280a501ca 0x90002 0x0 0x0)))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready5 : (runProg 6 (evenMask 217) (bank4,get4 bank4 0) prog5).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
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
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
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
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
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
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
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
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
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
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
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
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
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
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1964 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2282 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2286 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 60, 40] (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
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
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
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
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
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
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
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
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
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
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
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
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h67 h69 h73 h95 h126 h128 h184
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := posOk (f:=f) (i:=73) ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mpr h73)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u184 := posOk (f:=f) (i:=184) ((endpointIff z 55 (by decide)).mpr h184)
  have u1 := Z1
  have u65 := Z2
  have u81 := (R u73 (R u65 Z31 65) 73)
  have u97 := (R u73 (R u65 Z32 65) 73)
  have u9 := (R u73 Z406 73)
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
  have u206 := (R u184 Z3826 184)
  have u210 := (R u184 Z3828 184)
  have u211 := (R u184 Z3829 184)
  have u212 := (R u211 Z3830 211)
  have u185 := (R Z3839 u212 212)
  have u209 := (R u210 Z3861 210)
  have u188 := (R Z3862 u212 212)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3884 u212 212)
  have u2 := Z3893
  have u66 := Z3894
  have u140 := (R Z3434 u209 209)
  have u143 := (R Z3460 u205 205)
  have u151 := (R Z3536 u205 205)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3617 u212 212)
  have u167 := (R Z3680 u205 205)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3761 u212 212)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have good : Claims4 f s2568065 := ⟨⟨⟨⟨⟨(R u1 Z14 1),Z1199,(R Z2218 u111 111),(R Z3914 u120 120)⟩,⟨(R u73 (R u65 Z452 65) 73),Z1413,(R (R Z2458 u64 64) u176 176),(R Z3999 u112 112)⟩,⟨Z719,(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2869,Z4088⟩,⟨Z950,(R Z1982 u167 167),(R u63 Z3246 63),Z950⟩⟩,⟨⟨(R u1 Z211 1),Z1268,(R (R Z2274 u112 112) u124 124),Z3933⟩,⟨(R u73 Z541 73),(R Z1473 u157 157),(R u98 (R u82 Z2577 82) 98),Z4029⟩,⟨(R (R Z774 u95 95) u111 111),Z1799,(R Z2990 u62 62),Z4114⟩,⟨(R u82 Z1010 82),Z2028,Z3498,(R u82 Z1010 82)⟩⟩,⟨⟨Z319,(R u82 Z1328 82),(R (R Z2323 u111 111) u125 125),(R Z3952 u112 112)⟩,⟨Z610,Z1532,Z2652,Z4047⟩,⟨Z792,Z1852,Z3091,(R Z4131 u124 124)⟩,⟨Z1076,(R u73 Z2097 73),Z3690,Z1076⟩⟩,⟨⟨Z395,(R Z1388 u95 95),(R u126 Z2374 126),Z3971⟩,⟨(R u73 Z645 73),(R u63 Z1573 63),Z2753,(R Z4067 u96 96)⟩,⟨(R u18 (R Z900 u2 2) 18),(R u34 Z1916 34),(R u128 (R u126 Z3217 126) 128),Z4153⟩,⟨(R Z1154 u151 151),(R u98 Z2160 98),Z3869,(R Z1154 u151 151)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1214,Z2223,Z3919⟩,⟨(R u73 Z491 73),(R (R Z1443 u96 96) u124 124),Z2499,(R Z4013 u124 124)⟩,⟨Z723,Z1764,Z2919,Z4097⟩,⟨(R (R Z966 u67 67) u81 81),Z1997,Z3319,(R (R Z966 u67 67) u81 81)⟩⟩,⟨⟨(R (R Z296 u66 66) u69 69),(R u73 Z1277 73),Z2283,Z3937⟩,⟨Z548,Z1490,Z2594,Z4034⟩,⟨Z778,(R u34 Z1812 34),(R u63 Z3019 63),Z4118⟩,⟨Z1025,Z2041,Z3559,Z1025⟩⟩,⟨⟨Z335,Z1341,(R (R Z2328 u111 111) u125 125),Z3956⟩,⟨Z614,(R u126 Z1536 126),Z2700,Z4053⟩,⟨Z796,Z1877,(R (R Z3096 u64 64) u188 188),(R Z4136 u112 112)⟩,⟨(R u82 Z1107 82),(R u73 Z2106 73),Z3706,(R u82 Z1107 82)⟩⟩,⟨⟨Z403,(R (R Z1392 u95 95) u123 123),(R u63 Z2388 63),Z3975⟩,⟨(R u73 Z651 73),(R (R Z1631 u64 64) u160 160),(R Z2802 u120 120),(R Z4071 u96 96)⟩,⟨(R u82 Z910 82),(R u98 Z1938 98),(R u126 Z3222 126),(R Z4158 u120 120)⟩,⟨(R (R Z1177 u95 95) u119 119),Z2174,Z3900,(R (R Z1177 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z1239,Z2230,Z3924⟩,⟨Z512,Z1454,Z2525,Z4020⟩,⟨(R Z749 u143 143),Z1777,Z2947,(R Z4105 u112 112)⟩,⟨(R u18 Z981 18),(R (R Z2010 u111 111) u119 119),Z3327,(R u18 Z981 18)⟩⟩,⟨⟨Z308,(R u18 Z1297 18),(R Z2297 u173 173),Z3943⟩,⟨Z557,(R (R Z1497 u95 95) u125 125),(R Z2620 u179 179),Z4039⟩,⟨Z783,(R u98 Z1829 98),(R u63 Z3029 63),(R Z4122 u124 124)⟩,⟨Z1048,Z2064,Z3633,Z1048⟩⟩,⟨⟨(R (R Z348 u67 67) u69 69),Z1361,Z2333,Z3961⟩,⟨Z618,(R u63 Z1560 63),Z2732,Z4057⟩,⟨Z808,Z1892,(R u63 Z3137 63),Z4142⟩,⟨(R u82 Z1115 82),(R u34 Z2122 34),Z3773,(R u82 Z1115 82)⟩⟩,⟨⟨(R u73 (R u65 Z437 65) 73),Z1398,(R u63 Z2396 63),(R Z3979 u124 124)⟩,⟨Z660,(R u34 (R u1 Z1669 1) 34),(R u63 Z2815 63),(R (R Z4075 u96 96) u120 120)⟩,⟨Z917,(R u98 Z1948 98),(R u63 Z3238 63),(R (R Z4163 u120 120) u124 124)⟩,⟨Z1182,(R Z2191 u171 171),Z3904,Z1182⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z1262,Z2242,Z3929⟩,⟨Z529,(R Z1468 u157 157),Z2541,(R Z4025 u112 112)⟩,⟨Z755,(R (R Z1794 u67 67) u97 97),(R (R Z2960 u123 123) u125 125),Z4109⟩,⟨(R u82 Z1000 82),Z2020,Z3489,(R u82 Z1000 82)⟩⟩,⟨⟨Z315,(R u82 Z1316 82),Z2307,Z3947⟩,⟨(R Z590 u140 140),Z1502,(R Z2643 u119 119),Z4043⟩,⟨Z787,(R u98 Z1839 98),(R u63 Z3036 63),Z4127⟩,⟨Z1064,Z2091,Z3642,Z1064⟩⟩,⟨⟨Z382,(R Z1367 u155 155),Z2362,(R Z3966 u96 96)⟩,⟨Z628,(R u63 Z1568 63),(R (R Z2747 u119 119) u125 125),(R Z4061 u120 120)⟩,⟨(R u18 (R u1 Z833 1) 18),(R (R Z1904 u69 69) u97 97),(R Z3149 u62 62),Z4147⟩,⟨Z1136,(R u98 Z2151 98),Z3854,Z1136⟩⟩,⟨⟨(R u73 (R u65 Z446 65) 73),Z1403,(R u63 Z2402 63),Z3989⟩,⟨Z703,(R u98 Z1737 98),(R u63 Z2823 63),Z4081⟩,⟨Z938,Z1964,(R u63 Z3242 63),Z938⟩,⟨Z1190,Z2198,(R Z3909 u112 112),Z1190⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u9 9),Z1200,(R (R Z2219 u111 111) u123 123),Z3915⟩,⟨(R u73 Z455 73),Z1423,(R (R Z2459 u64 64) u176 176),Z4002⟩,⟨Z720,Z1746,Z2912,Z4091⟩,⟨Z952,(R Z1983 u167 167),(R (R (R u63 Z3247 63) u64 64) u191 191),Z952⟩⟩,⟨⟨Z287,(R u73 Z1271 73),(R (R Z2275 u112 112) u124 124),Z3934⟩,⟨(R u73 Z542 73),Z1478,(R u98 (R u82 Z2583 82) 98),(R Z4030 u120 120)⟩,⟨(R (R Z775 u95 95) u111 111),(R u34 Z1800 34),(R u126 Z2997 126),(R Z4115 u112 112)⟩,⟨(R u82 Z1011 82),Z2029,Z3500,(R u82 Z1011 82)⟩⟩,⟨⟨Z320,(R u82 Z1329 82),(R Z2324 u111 111),Z3953⟩,⟨Z611,(R u126 Z1533 126),Z2655,(R Z4048 u124 124)⟩,⟨Z793,Z1854,(R (R Z3092 u64 64) u188 188),(R Z4133 u112 112)⟩,⟨(R u18 Z1081 18),(R u73 Z2100 73),Z3691,(R u18 Z1081 18)⟩⟩,⟨⟨Z399,(R (R Z1389 u95 95) u123 123),(R u126 Z2375 126),(R Z3972 u112 112)⟩,⟨Z647,(R (R Z1628 u64 64) u160 160),Z2757,(R Z4068 u96 96)⟩,⟨(R u82 Z906 82),(R u98 Z1932 98),(R u128 (R u126 Z3218 126) 128),(R Z4154 u120 120)⟩,⟨(R Z1155 u151 151),Z2166,Z3895,(R Z1155 u151 151)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z1230 u96 96) u120 120),Z2224,Z3920⟩,⟨Z497,(R (R Z1445 u96 96) u124 124),Z2511,Z4017⟩,⟨Z724,Z1768,(R Z2933 u185 185),(R Z4099 u124 124)⟩,⟨(R (R Z967 u67 67) u81 81),(R (R Z2005 u111 111) u119 119),Z3321,(R (R Z967 u67 67) u81 81)⟩⟩,⟨⟨(R (R Z298 u66 66) u69 69),(R u73 Z1280 73),Z2285,(R Z3938 u124 124)⟩,⟨(R u73 Z550 73),(R Z1494 u95 95),(R Z2615 u179 179),(R Z4035 u96 96)⟩,⟨Z780,(R u98 Z1826 98),(R u63 Z3023 63),Z4119⟩,⟨Z1032,Z2044,Z3560,Z1032⟩⟩,⟨⟨Z336,Z1344,Z2329,(R Z3957 u120 120)⟩,⟨Z615,(R u126 Z1545 126),(R Z2721 u181 181),Z4054⟩,⟨Z797,Z1880,(R (R Z3097 u64 64) u188 188),(R (R Z4137 u112 112) u120 120)⟩,⟨(R u82 Z1108 82),(R u73 Z2109 73),Z3756,(R u82 Z1108 82)⟩⟩,⟨⟨Z404,(R (R Z1393 u95 95) u123 123),(R u63 Z2390 63),Z3976⟩,⟨Z654,(R u34 (R u1 Z1663 1) 34),(R u63 Z2808 63),(R Z4072 u96 96)⟩,⟨(R u82 Z912 82),(R u98 Z1942 98),(R u126 Z3223 126),Z4159⟩,⟨(R (R Z1179 u95 95) u119 119),Z2179,Z3901,(R (R Z1179 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨Z184,Z1248,Z2233,(R Z3925 u96 96)⟩,⟨Z518,Z1455,(R (R Z2537 u81 81) u97 97),Z4022⟩,⟨(R Z750 u143 143),Z1778,Z2948,Z4106⟩,⟨(R u82 Z997 82),Z2011,Z3328,(R u82 Z997 82)⟩⟩,⟨⟨Z309,(R u18 Z1299 18),(R Z2299 u173 173),Z3944⟩,⟨Z565,(R (R Z1499 u95 95) u125 125),Z2636,Z4040⟩,⟨Z784,(R u98 Z1836 98),(R u63 Z3030 63),(R Z4124 u112 112)⟩,⟨Z1051,Z2065,Z3635,Z1051⟩⟩,⟨⟨(R (R Z349 u67 67) u69 69),(R Z1363 u155 155),Z2342,Z3963⟩,⟨Z620,(R u63 Z1562 63),Z2733,Z4058⟩,⟨Z814,(R (R Z1900 u69 69) u97 97),(R u63 Z3138 63),Z4144⟩,⟨(R u82 Z1120 82),(R u34 Z2135 34),Z3774,(R u82 Z1120 82)⟩⟩,⟨⟨(R u73 (R u65 Z440 65) 73),Z1399,(R u63 Z2398 63),Z3983⟩,⟨(R u73 Z663 73),(R u34 (R Z1729 u2 2) 34),(R u63 Z2817 63),(R Z4076 u96 96)⟩,⟨Z922,Z1955,(R u63 Z3239 63),(R Z4165 u124 124)⟩,⟨Z1184,(R Z2193 u171 171),Z3906,Z1184⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),(R u73 Z1264 73),Z2253,Z3930⟩,⟨Z530,(R Z1469 u157 157),(R u34 (R u18 Z2551 18) 34),Z4026⟩,⟨Z761,(R (R Z1795 u67 67) u97 97),(R (R Z2961 u123 123) u125 125),(R Z4110 u120 120)⟩,⟨(R u82 Z1007 82),Z2021,Z3493,(R u82 Z1007 82)⟩⟩,⟨⟨Z316,(R u82 Z1319 82),Z2309,Z3949⟩,⟨Z603,Z1503,(R (R Z2645 u119 119) u123 123),Z4044⟩,⟨Z789,(R u98 Z1840 98),(R u63 Z3037 63),Z4128⟩,⟨(R (R Z1070 u69 69) u81 81),Z2093,Z3644,(R (R Z1070 u69 69) u81 81)⟩⟩,⟨⟨Z386,Z1369,(R u126 Z2363 126),Z3967⟩,⟨Z632,(R u63 Z1569 63),(R (R Z2748 u119 119) u125 125),Z4062⟩,⟨(R u18 (R u1 Z836 1) 18),Z1905,(R u128 (R u126 Z3214 126) 128),Z4148⟩,⟨Z1139,(R u98 Z2154 98),Z3857,Z1139⟩⟩,⟨⟨(R u73 (R u65 Z447 65) 73),Z1404,Z2446,Z3993⟩,⟨Z709,(R u98 Z1739 98),(R u63 Z2824 63),Z4083⟩,⟨Z940,Z1965,(R u63 Z3243 63),Z940⟩,⟨Z1191,Z2205,Z3911,Z1191⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z1202,(R (R Z2221 u111 111) u123 123),(R Z3916 u124 124)⟩,⟨(R u73 Z486 73),Z1428,(R (R Z2460 u64 64) u176 176),(R Z4009 u120 120)⟩,⟨Z721,Z1754,Z2917,Z4093⟩,⟨Z961,(R Z1984 u167 167),Z3317,Z961⟩⟩,⟨⟨Z288,(R u73 Z1273 73),Z2276,Z3935⟩,⟨Z544,Z1479,(R u98 (R u82 Z2586 82) 98),Z4031⟩,⟨(R (R Z776 u95 95) u111 111),(R u34 Z1801 34),(R u126 Z2998 126),Z4116⟩,⟨(R u82 Z1012 82),Z2031,Z3506,(R u82 Z1012 82)⟩⟩,⟨⟨Z323,(R u82 Z1331 82),(R (R Z2325 u111 111) u125 125),Z3954⟩,⟨Z612,Z1534,Z2683,(R Z4050 u96 96)⟩,⟨Z794,Z1866,(R (R Z3093 u64 64) u188 188),(R Z4134 u112 112)⟩,⟨(R u18 Z1087 18),Z2102,Z3697,(R u18 Z1087 18)⟩⟩,⟨⟨Z401,(R (R Z1390 u95 95) u123 123),(R Z2377 u112 112),Z3973⟩,⟨Z648,(R (R Z1629 u64 64) u160 160),(R u126 Z2787 126),(R Z4069 u96 96)⟩,⟨(R u82 Z907 82),(R u98 Z1936 98),(R u128 (R u126 Z3219 126) 128),Z4155⟩,⟨Z1156,Z2170,Z3896,Z1156⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z1234 u96 96) u120 120),Z2228,Z3922⟩,⟨Z498,(R (R Z1446 u96 96) u124 124),Z2512,Z4018⟩,⟨(R Z747 u143 143),Z1769,(R Z2938 u185 185),Z4103⟩,⟨Z970,(R (R Z2008 u111 111) u119 119),Z3324,Z970⟩⟩,⟨⟨Z300,(R Z1283 u81 81),Z2286,Z3940⟩,⟨(R u73 Z551 73),(R (R Z1495 u95 95) u125 125),(R Z2616 u179 179),Z4036⟩,⟨Z781,(R u98 Z1827 98),(R u63 Z3024 63),(R Z4120 u120 120)⟩,⟨Z1037,(R (R Z2058 u112 112) u120 120),Z3613,Z1037⟩⟩,⟨⟨Z346,Z1350,Z2330,Z3958⟩,⟨Z616,(R u126 Z1546 126),(R Z2722 u181 181),Z4055⟩,⟨Z804,Z1881,(R u63 Z3135 63),(R Z4138 u112 112)⟩,⟨(R u82 Z1109 82),Z2117,Z3765,(R u82 Z1109 82)⟩⟩,⟨⟨Z405,Z1394,(R u63 Z2392 63),(R Z3977 u120 120)⟩,⟨(R u73 Z656 73),(R u34 (R u1 Z1666 1) 34),(R u63 Z2811 63),(R Z4073 u96 96)⟩,⟨(R u82 Z914 82),(R u98 Z1943 98),(R u126 (R Z3228 u125 125) 126),(R Z4160 u124 124)⟩,⟨(R (R Z1180 u95 95) u119 119),Z2180,Z3902,(R (R Z1180 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨Z185,(R Z1259 u9 9),Z2235,Z3926⟩,⟨Z519,Z1456,(R (R Z2538 u81 81) u97 97),Z4023⟩,⟨Z751,Z1780,Z2958,Z4107⟩,⟨(R u82 Z998 82),Z2016,Z3385,(R u82 Z998 82)⟩⟩,⟨⟨Z310,(R u18 Z1303 18),(R Z2300 u173 173),Z3945⟩,⟨Z572,Z1500,(R (R Z2641 u119 119) u123 123),(R Z4041 u112 112)⟩,⟨Z785,(R u98 Z1837 98),(R u63 Z3031 63),Z4125⟩,⟨Z1053,Z2076,Z3639,Z1053⟩⟩,⟨⟨(R (R Z352 u67 67) u69 69),(R Z1364 u155 155),Z2344,Z3964⟩,⟨Z621,(R u63 Z1563 63),Z2736,Z4059⟩,⟨(R (R Z827 u96 96) u112 112),(R (R Z1901 u69 69) u97 97),(R u63 Z3139 63),(R Z4145 u120 120)⟩,⟨Z1129,(R u98 Z2145 98),Z3848,Z1129⟩⟩,⟨⟨(R u73 (R u65 Z441 65) 73),Z1400,(R u63 Z2399 63),Z3985⟩,⟨Z681,(R u98 Z1735 98),(R u63 Z2820 63),(R (R Z4077 u96 96) u124 124)⟩,⟨Z934,Z1958,(R u63 Z3240 63),Z934⟩,⟨Z1186,(R Z2195 u171 171),Z3907,Z1186⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),Z1265,Z2258,(R Z3931 u112 112)⟩,⟨Z531,(R Z1470 u157 157),(R u34 (R u18 Z2557 18) 34),Z4027⟩,⟨(R Z772 u111 111),(R (R Z1796 u67 67) u97 97),(R (R Z2964 u123 123) u125 125),Z4111⟩,⟨(R u82 Z1008 82),Z2025,Z3495,(R u82 Z1008 82)⟩⟩,⟨⟨Z317,(R u82 Z1323 82),Z2311,Z3950⟩,⟨Z604,Z1512,(R (R Z2646 u119 119) u123 123),Z4045⟩,⟨Z790,(R u98 Z1841 98),Z3042,(R Z4129 u120 120)⟩,⟨(R (R Z1072 u69 69) u81 81),(R u73 Z2094 73),Z3651,(R (R Z1072 u69 69) u81 81)⟩⟩,⟨⟨Z387,Z1370,Z2364,Z3969⟩,⟨Z633,(R u63 Z1571 63),(R (R Z2750 u119 119) u125 125),(R Z4063 u124 124)⟩,⟨(R u18 (R u1 Z838 1) 18),(R u34 Z1906 34),(R u128 (R u126 Z3215 126) 128),(R Z4149 u124 124)⟩,⟨(R Z1151 u151 151),(R u98 Z2157 98),Z3866,(R Z1151 u151 151)⟩⟩,⟨⟨(R u73 (R u65 Z449 65) 73),Z1407,Z2450,Z3995⟩,⟨Z715,(R u98 Z1740 98),(R u63 Z2826 63),(R Z4085 u112 112)⟩,⟨Z941,Z1968,(R u63 Z3244 63),Z941⟩,⟨Z1192,Z2211,Z3912,Z1192⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z1211,(R (R Z2222 u111 111) u123 123),Z3918⟩,⟨(R u73 Z489 73),(R (R Z1442 u96 96) u124 124),Z2488,Z4011⟩,⟨Z722,Z1763,Z2918,(R Z4095 u120 120)⟩,⟨(R (R Z964 u67 67) u81 81),Z1985,Z3318,(R (R Z964 u67 67) u81 81)⟩⟩,⟨⟨Z289,Z1274,Z2282,(R Z3936 u120 120)⟩,⟨Z545,Z1481,(R u98 (R u82 Z2587 82) 98),(R Z4032 u124 124)⟩,⟨Z777,(R u34 Z1810 34),(R Z3015 u124 124),Z4117⟩,⟨Z1023,Z2034,Z3517,Z1023⟩⟩,⟨⟨Z334,(R u82 Z1334 82),(R (R Z2326 u111 111) u125 125),Z3955⟩,⟨Z613,(R u126 Z1535 126),(R (R Z2699 u120 120) u124 124),Z4051⟩,⟨Z795,Z1872,(R (R Z3094 u64 64) u188 188),(R Z4135 u112 112)⟩,⟨(R u82 Z1103 82),(R u73 Z2103 73),Z3704,(R u82 Z1103 82)⟩⟩,⟨⟨Z402,(R Z1391 u123 123),(R u63 Z2385 63),Z3974⟩,⟨(R u73 Z650 73),(R (R Z1630 u64 64) u160 160),(R u126 Z2788 126),(R (R Z4070 u96 96) u112 112)⟩,⟨(R u82 Z909 82),(R u98 Z1937 98),(R u126 Z3220 126),(R Z4156 u124 124)⟩,⟨Z1167,Z2173,Z3897,Z1167⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1235,Z2229,Z3923⟩,⟨(R Z511 u66 66),Z1447,Z2513,(R Z4019 u96 96)⟩,⟨(R Z748 u143 143),Z1770,Z2946,Z4104⟩,⟨(R u18 Z972 18),(R (R Z2009 u111 111) u119 119),Z3325,(R u18 Z972 18)⟩⟩,⟨⟨Z302,(R u18 Z1290 18),Z2296,Z3941⟩,⟨(R u73 Z554 73),(R (R Z1496 u95 95) u125 125),(R Z2619 u179 179),Z4038⟩,⟨Z782,(R u98 Z1828 98),(R u63 Z3025 63),Z4121⟩,⟨Z1038,(R (R Z2063 u112 112) u120 120),Z3632,Z1038⟩⟩,⟨⟨(R (R Z347 u67 67) u69 69),Z1351,Z2331,(R Z3959 u124 124)⟩,⟨Z617,(R u63 Z1557 63),(R Z2726 u181 181),(R Z4056 u112 112)⟩,⟨Z805,Z1886,(R u63 Z3136 63),(R (R Z4139 u112 112) u124 124)⟩,⟨(R u82 Z1113 82),(R u34 Z2119 34),Z3769,(R u82 Z1113 82)⟩⟩,⟨⟨(R u73 (R u65 Z434 65) 73),Z1395,(R u63 Z2394 63),Z3978⟩,⟨(R u73 Z657 73),(R u34 (R u1 Z1668 1) 34),(R u63 Z2814 63),(R Z4074 u96 96)⟩,⟨(R u82 (R (R Z916 u66 66) u81 81) 82),(R u98 Z1944 98),(R u63 Z3237 63),(R Z4162 u120 120)⟩,⟨(R (R Z1181 u95 95) u119 119),Z2185,(R Z3903 u96 96),(R (R Z1181 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),(R Z1260 u9 9),Z2240,Z3928⟩,⟨Z522,Z1457,(R (R Z2539 u81 81) u97 97),Z4024⟩,⟨Z752,Z1789,(R (R Z2959 u123 123) u125 125),Z4108⟩,⟨(R u82 Z999 82),Z2019,Z3488,(R u82 Z999 82)⟩⟩,⟨⟨Z314,(R u18 Z1306 18),(R Z2302 u173 173),(R Z3946 u96 96)⟩,⟨(R Z588 u140 140),Z1501,(R (R Z2642 u119 119) u123 123),Z4042⟩,⟨Z786,(R u98 Z1838 98),(R u63 Z3035 63),Z4126⟩,⟨Z1058,(R Z2088 u9 9),Z3641,Z1058⟩⟩,⟨⟨Z353,(R Z1366 u155 155),(R u126 Z2361 126),Z3965⟩,⟨Z622,(R u63 Z1566 63),Z2745,Z4060⟩,⟨(R (R Z829 u96 96) u112 112),(R (R Z1903 u69 69) u97 97),(R u63 Z3140 63),(R Z4146 u120 120)⟩,⟨Z1135,(R u98 Z2148 98),Z3849,Z1135⟩⟩,⟨⟨(R u73 (R u65 Z443 65) 73),Z1401,(R u63 Z2401 63),(R Z3987 u96 96)⟩,⟨Z701,(R u98 Z1736 98),(R u63 Z2821 63),Z4079⟩,⟨Z935,Z1961,(R u63 Z3241 63),Z935⟩,⟨Z1187,(R Z2196 u171 171),Z3908,Z1187⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),(R u73 Z1267 73),(R (R Z2270 u112 112) u124 124),Z3932⟩,⟨(R u73 Z539 73),(R Z1471 u157 157),(R u34 (R u18 Z2561 18) 34),Z4028⟩,⟨(R (R Z773 u95 95) u111 111),(R (R Z1798 u67 67) u97 97),Z2965,(R Z4112 u124 124)⟩,⟨(R u82 Z1009 82),Z2026,Z3496,(R u82 Z1009 82)⟩⟩,⟨⟨Z318,(R u82 Z1325 82),Z2320,Z3951⟩,⟨Z607,Z1514,Z2647,(R Z4046 u120 120)⟩,⟨Z791,Z1850,Z3081,Z4130⟩,⟨(R (R Z1074 u69 69) u81 81),Z2096,Z3670,(R (R Z1074 u69 69) u81 81)⟩⟩,⟨⟨Z388,Z1375,(R u126 Z2365 126),Z3970⟩,⟨Z634,(R u63 Z1572 63),(R (R Z2752 u119 119) u125 125),(R Z4065 u96 96)⟩,⟨(R u18 (R u1 Z840 1) 18),(R u34 Z1910 34),(R u128 (R u126 Z3216 126) 128),(R Z4150 u124 124)⟩,⟨(R Z1153 u151 151),(R u98 Z2158 98),Z3868,(R Z1153 u151 151)⟩⟩,⟨⟨(R u73 (R u65 Z450 65) 73),Z1412,(R (R Z2456 u64 64) u176 176),Z3997⟩,⟨Z718,(R u98 Z1742 98),Z2865,Z4087⟩,⟨Z948,(R Z1979 u167 167),(R u63 Z3245 63),Z948⟩,⟨Z1197,(R (R Z2217 u111 111) u123 123),Z3913,Z1197⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  have checked4 : Good4 f bank4 := spliceBase (depth:=6) (n:=217) (p:=prog4) (a:=delta4) baseGood checked3 ready4
  exact refute (finish_target 6 217 checked4 prog5 ready5)
