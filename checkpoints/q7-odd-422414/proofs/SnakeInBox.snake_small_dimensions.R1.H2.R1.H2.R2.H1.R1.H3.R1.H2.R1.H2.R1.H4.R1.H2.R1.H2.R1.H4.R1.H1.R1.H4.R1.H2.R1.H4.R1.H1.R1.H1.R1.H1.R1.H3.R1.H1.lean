import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s2521952 : Store4 := (node (node (node (node (node (node (lf 141838208024582) (lf 123158187999296) (lf 141838208024582) (lf 141838208024582)) (lf 4094009387) (lf 62128917192777) (lf 136905641320661)) (node (lf 96216999387271) (lf 63225878470707) (lf 66526426882073) (lf 2048222)) (node (lf 963870386017198226) (lf 35738222026797) (lf 14967038159) (lf 3162451)) (node (lf 106113677861009) (lf 5973352521) (lf 1126029664987136170) (lf 100065759117336))) (node (node (node (lf 13355901063) (lf 119861129461846) (lf 13355901063) (lf 13355901063)) (lf 1360113478899417126) (lf 132505178546321) (lf 942183)) (node (lf 114909770817679) (lf 3825639475) (lf 121510733373595) (lf 3277077)) (node (lf 50031738724379) (lf 103916399599773) (lf 1013431976714698912) (lf 3342691)) (node (lf 1368103) (lf 129206509478091) (lf 130307900154029) (lf 119857237147676))) (node (node (node (lf 2885902347) (lf 133055940280416) (lf 2885902347) (lf 2885902347)) (lf 62125695688745) (lf 120410953375891) (lf 16712106216)) (node (lf 10134659219) (lf 12282380438) (lf 68725987057749) (lf 3408175)) (node (lf 1286173) (lf 35738221944865) (lf 127008828350631) (lf 3506545)) (node (lf 3825541159) (lf 7315529805) (lf 132507057856689) (lf 1917034))) (node (node (lf 112709673787531) (lf 132504104607919) (lf 16443416725) (lf 1711436585663037532)) (node (lf 99516339658901) (lf 1414163272303001642) (lf 139103322218701) (lf 3408193)) (node (lf 18143888220177) (lf 1630279) (lf 136905372803241) (lf 83572547584016)) (node (lf 10994520702001000833034) (lf 1504245711217672206) (lf 134706483716275) (lf 128655075131446)))) (node (node (node (node (lf 9799024774) (lf 133053792796736) (lf 9799024774) (lf 9799024774)) (lf 11879686315) (lf 114912858316945) (lf 134706483601589)) (node (lf 113811198697607) (lf 133602945179827) (lf 66526963769369) (lf 3260675)) (node (lf 48932092846101) (lf 68723570860077) (lf 1585320401323098192) (lf 3490139)) (node (lf 864779649611399312) (lf 14027399367) (lf 1126029114627145898) (lf 117657945423896))) (node (node (node (lf 84122371432583) (lf 131955757547606) (lf 84122371432583) (lf 84122371432583)) (lf 97318524510375) (lf 8855378520966094717072) (lf 843831)) (node (lf 114909770817673) (lf 12685058227) (lf 138003407855819) (lf 3178789)) (node (lf 102814874558611) (lf 139101174472885) (lf 194621209362531) (lf 3359083)) (node (lf 127005338443943) (lf 129206375243915) (lf 139104127393965) (lf 133051376877596))) (node (node (node (lf 11476770955) (lf 133056342933606) (lf 11476770955) (lf 11476770955)) (lf 62126769446957) (lf 981902380739747986) (lf 16980599027)) (node (lf 10403111059) (lf 35737953558581) (lf 68725987057693) (lf 3162419)) (node (lf 121506840682651) (lf 1441187618644951072) (lf 127558852591782) (lf 3211639)) (node (lf 7046832169) (lf 13758980237) (lf 132506990543024) (lf 2064508))) (node (node (lf 112710479126669) (lf 132503030833297) (lf 122609976631495) (lf 139105067245757)) (node (lf 810733705035423890) (lf 103916399648939) (lf 139103053652125) (lf 3547567)) (node (lf 53328528777233) (lf 127007486189767) (lf 1117020816129196200) (lf 100065222246416)) (node (lf 102815948431499) (lf 999913480378728646) (lf 138005018468531) (lf 138550679928886)))) (node (node (node (node (lf 9597689991) (lf 119860592590926) (lf 9597689991) (lf 9597689991)) (lf 12685025453) (lf 132506252353743) (lf 1135043461982863540)) (node (lf 927837190414786694) (lf 102816619585683) (lf 12765561280206010400794) (lf 3482023)) (node (lf 720660063086346376) (lf 68723839311901) (lf 12986944727638820388896) (lf 3408225)) (node (lf 1008911880453030032) (lf 14027399305) (lf 68726792478797) (lf 131951596797976))) (node (node (node (lf 110512261111943) (lf 123159932829786) (lf 110512261111943) (lf 110512261111943)) (lf 96768768688294) (lf 1728595) (lf 8121131113)) (node (lf 7674566190327676371080) (lf 16443154581) (lf 9224371956933029609626) (lf 3309861)) (node (lf 120409073885339) (lf 139100905971869) (lf 16242262243) (lf 3539307)) (node (lf 100617059360903) (lf 129207314768011) (lf 1135037413930401964) (lf 1490998))) (node (node (node (lf 13624270987) (lf 136355146301546) (lf 13624270987) (lf 13624270987)) (lf 91882494582086001678942224) (lf 5973385299) (lf 16846315755)) (node (lf 14161240211) (lf 66524279136281) (lf 123709890977949) (lf 3359035)) (node (lf 121506572181645) (lf 106115489988768) (lf 66528037642281) (lf 3219847)) (node (lf 11342766217) (lf 15906611405) (lf 7852679251) (lf 131953073193006))) (node (node (lf 918828892453732493) (lf 132504104607889) (lf 122060220809414) (lf 139104664395965)) (node (lf 118207768879251) (lf 846779546229620890) (lf 9298167940976811278492) (lf 3342661)) (node (lf 53330676293657) (lf 127008023109831) (lf 1630362445917470762) (lf 119856431841296)) (node (lf 129205167055019) (lf 999912930287337614) (lf 1126034063570387122) (lf 123157785346106)))) (node (node (node (node (lf 10134610055) (lf 131955220676686) (lf 10134610055) (lf 10134610055)) (lf 15906349229) (lf 123709085556881) (lf 991347)) (node (lf 82209907429036952849072136) (lf 837769598330101906) (lf 122610379350227) (lf 3211529)) (node (lf 87971199107208) (lf 106115557187741) (lf 123709890896033) (lf 3539297)) (node (lf 1417385) (lf 50033081294923) (lf 132507057873101) (lf 100066027552796))) (node (node (node (lf 900812294115631238) (lf 138553095848026) (lf 900812294115631238) (lf 900812294115631238)) (lf 1450033) (lf 118211795902611) (lf 8121032761)) (node (lf 7674638256168252833928) (lf 3825655847) (lf 53332555817037) (lf 3309863)) (node (lf 981870491076804746) (lf 9298023808194401632412) (lf 6913024071) (lf 3375473)) (node (lf 819750800968704134) (lf 1053962173263995018) (lf 1657386792527921200) (lf 1753174))) (node (node (node (lf 7453250302387237781643) (lf 136355683172466) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 106114751783081) (lf 14832804051) (lf 16846250171)) (node (lf 15944596496403) (lf 66524816023593) (lf 121510733389981) (lf 3522875)) (node (lf 8117414157133615939724) (lf 1679561) (lf 132506789404841) (lf 3473789)) (node (lf 15637749897) (lf 1695823) (lf 138005152948451) (lf 117659958689846))) (node (node (lf 43433863536651) (lf 8855301943827497320592) (lf 122060220711062) (lf 1139548160517701820)) (node (lf 118209782145171) (lf 9224218816401005428890) (lf 15101321431) (lf 3359055)) (node (lf 123705863938201) (lf 963883583378350214) (lf 138004481728715) (lf 136349106503696)) (node (lf 1053944579064430763) (lf 62128917192783) (lf 68727597867123) (lf 138550948364346))))) (node (node (node (node (node (lf 1138823) (lf 126456722931776) (lf 1138823) (lf 1138823)) (lf 3020251149) (lf 62128917192721) (lf 136905641320629)) (node (lf 113809185431687) (lf 11289920813158069854226) (lf 53332287332377) (lf 3162371)) (node (lf 963870386017198214) (lf 35738222026781) (lf 1008928926708973774) (lf 3359067)) (node (lf 123705863905425) (lf 7047094345) (lf 1062978719843958954) (lf 102264782405656))) (node (node (node (lf 13356032135) (lf 123159664394326) (lf 13356032135) (lf 13356032135)) (lf 1360113478899417102) (lf 132506252353681) (lf 942167)) (node (lf 97316510998665) (lf 7852171315) (lf 122610245066955) (lf 3244315)) (node (lf 50031738707987) (lf 139100906021037) (lf 123709957996704) (lf 3178857)) (node (lf 10847144912192706764806) (lf 113813212455051) (lf 139104396091597) (lf 123155772080156))) (node (node (node (lf 5033517067) (lf 136354475212896) (lf 5033517067) (lf 5033517067)) (lf 35737416622097) (lf 133605092909203) (lf 2040052)) (node (lf 10403094675) (lf 100617260679318) (lf 53332555767837) (lf 3506479)) (node (lf 85837127663781805736280084) (lf 1441187618913452080) (lf 127558852821190) (lf 3539313)) (node (lf 2751782921) (lf 14027432139) (lf 132506789224625) (lf 1966192))) (node (node (lf 95118293049483) (lf 132503030849681) (lf 1098999269653364884) (lf 1711436585663037500)) (node (lf 117108525703317) (lf 1414163272303001626) (lf 123709890863261) (lf 3473729)) (node (lf 35736342732825) (lf 56630687948871) (lf 132506789159081) (lf 85771570872336)) (node (lf 102816082665643) (lf 114912858300559) (lf 134706483585203) (lf 131953610063926)))) (node (node (node (node (lf 4764803079) (lf 136352327729216) (lf 4764803079) (lf 4764803079)) (lf 12684992683) (lf 123709085573321) (lf 139104933028053)) (node (lf 783705509597364358) (lf 102816485367955) (lf 1794139) (lf 3293443)) (node (lf 88520954929301) (lf 68723570860061) (lf 1585320401323098144) (lf 3539291)) (node (lf 1008894837687255184) (lf 15638012103) (lf 1941613) (lf 119856968712216))) (node (node (node (lf 110510650499207) (lf 133055269191766) (lf 110510650499207) (lf 110510650499207)) (lf 97318524510351) (lf 8855446076609906966672) (lf 712759)) (node (lf 114910844559497) (lf 12148170901) (lf 9224371956933029675210) (lf 3195173)) (node (lf 120407060603027) (lf 106115557073053) (lf 133606435250403) (lf 3391851)) (node (lf 100616656707719) (lf 129207314800843) (lf 1135039063399416012) (lf 136349911810076))) (node (node (node (lf 13624254603) (lf 136354877866086) (lf 13624254603) (lf 13624254603)) (lf 35737416572945) (lf 1089988771796639890) (lf 16980599019)) (node (lf 12013723795) (lf 35737953558569) (lf 123709890978005) (lf 3277107)) (node (lf 121508719730843) (lf 106115557105825) (lf 127008761233574) (lf 3252619)) (node (lf 3825541129) (lf 14832771277) (lf 132506722107568) (lf 105564793733166))) (node (node (lf 112711552868493) (lf 106114751733905) (lf 122609976631447) (lf 139105067180253)) (node (lf 954862087250813074) (lf 103916399648923) (lf 9298167940976811344076) (lf 3178821)) (node (lf 53330676293661) (lf 127008023060679) (lf 1117024664621220008) (lf 105562780467216)) (node (lf 129205167038635) (lf 936862535504150670) (lf 133605898215603) (lf 105565599039546)))) (node (node (node (node (lf 10134560903) (lf 123159127523406) (lf 10134560903) (lf 10134560903)) (lf 11879686285) (lf 123709085573265) (lf 1117027414004367540)) (node (lf 927837190347636870) (lf 133603213631667) (lf 1558296054712647706) (lf 3514795)) (node (lf 720660063086346376) (lf 95509714816837451367415836) (lf 123710025212113) (lf 3473761)) (node (lf 434217) (lf 15638012041) (lf 68726792233005) (lf 136349643374616))) (node (node (node (lf 92919001391241) (lf 126458467762266) (lf 92919001391241) (lf 92919001391241)) (lf 96768768688270) (lf 12470512451469814947858) (lf 8121131097)) (node (lf 7674638247921714299016) (lf 1098981675319574676) (lf 9224362949183415074970) (lf 3326245)) (node (lf 120409073868947) (lf 139100905906333) (lf 1892455) (lf 3244397)) (node (lf 127005875364007) (lf 1053962173398221003) (lf 1135039063399170220) (lf 1523770))) (node (node (node (lf 11476885643) (lf 138554169589866) (lf 11476885643) (lf 11476885643)) (lf 106114751783085) (lf 7852433491) (lf 16846315739)) (node (lf 14161436819) (lf 35737953542169) (lf 139103053766869) (lf 3391803)) (node (lf 6936696433977169445004) (lf 12953452704) (lf 13282196222757367775272) (lf 3375485)) (node (lf 15637749927) (lf 14832738445) (lf 7852679219) (lf 102266795671606))) (node (node (lf 1171471) (lf 7084346957107568115856) (lf 999917328870719638) (lf 1139548161054703836)) (node (lf 100615582834823) (lf 1126003273486450858) (lf 9298154428528259072156) (lf 3162439)) (node (lf 53330676293649) (lf 118211393151111) (lf 1630362445917274154) (lf 123154966773776)) (node (lf 129204361715851) (lf 1712209) (lf 1099011914909499570) (lf 128655343566906)))) (node (node (node (node (lf 11208351879) (lf 133054732320846) (lf 11208351879) (lf 11208351879)) (lf 15906218125) (lf 132505178579089) (lf 991335)) (node (lf 88520417992841) (lf 1089971177462849682) (lf 122610379350219) (lf 3293453)) (node (lf 87971199090824) (lf 139101174472891) (lf 123709958095056) (lf 3162467)) (node (lf 1482921) (lf 58829979639883) (lf 132507057873069) (lf 105563585773596))) (node (node (node (lf 900812294652502150) (lf 126458870415456) (lf 900812294652502150) (lf 900812294652502150)) (lf 35737416622125) (lf 133605361361107) (lf 8120901689)) (node (lf 5570207763) (lf 3691405351) (lf 68725987057755) (lf 3326247)) (node (lf 981886983818403986) (lf 9298010295745849426076) (lf 128108608643271) (lf 3408241)) (node (lf 1035923583082487942) (lf 1053962173398212746) (lf 1657386792527724592) (lf 1785946))) (node (node (node (lf 9887797121271134789642) (lf 138555109113976) (lf 9887797121271134789642) (lf 9887797121271134789642)) (lf 97318524493969) (lf 16443416787) (lf 16846119099)) (node (lf 10182981059645284720658) (lf 66524816023577) (lf 139103053766813) (lf 3277117)) (node (lf 8117414155484147122316) (lf 1745097) (lf 136904835915977) (lf 3506557)) (node (lf 1044931881915957384) (lf 1504246261309063238) (lf 138005152948435) (lf 119858981978166))) (node (node (lf 43433863536647) (lf 8855301943827497287824) (lf 999917328870719638) (lf 9335178535360133824700)) (node (lf 118209782145159) (lf 1126002723126591642) (lf 15101321423) (lf 3408207)) (node (lf 106113677893777) (lf 1035941177416278150) (lf 138004481728683) (lf 138548129792016)) (node (lf 1053937981860438154) (lf 53331750412305) (lf 68727597867061) (lf 113262583201856))))) (node (node (node (node (node (lf 1204359) (lf 128655746220096) (lf 1204359) (lf 1204359)) (lf 3288702989) (lf 123709085573325) (lf 139104664576213)) (node (lf 113811198713999) (lf 102816619602099) (lf 66526963769417) (lf 3195139)) (node (lf 963870385950048390) (lf 68723839311931) (lf 1843297) (lf 3391835)) (node (lf 123708011454617) (lf 7047159881) (lf 1126029664986939562) (lf 105563317338136))) (node (node (node (lf 7305658333200028598407) (lf 126458199326806) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1360113478899384334) (lf 8855446076609906966728) (lf 942135)) (node (lf 114909770817677) (lf 4094107701) (lf 122610245066907) (lf 3391773)) (node (lf 50031738707979) (lf 139100906021021) (lf 123709823778976) (lf 3309929)) (node (lf 100617059377319) (lf 129207314784459) (lf 139104396091565) (lf 128653330300956))) (node (node (node (lf 9597722763) (lf 138553498501216) (lf 9597722763) (lf 9597722763)) (lf 62126769446959) (lf 133605361344659) (lf 16712106216)) (node (lf 12013707411) (lf 12282282134) (lf 68725987057741) (lf 3522863)) (node (lf 85837127663781805736280076) (lf 1441187618913452064) (lf 127558852821158) (lf 3309941)) (node (lf 7046766631) (lf 14832738507) (lf 132506990739664) (lf 1982578))) (node (node (lf 112710479093899) (lf 106114751766673) (lf 1761367) (lf 1711436585662906428)) (node (lf 117110136316053) (lf 1414163272302936090) (lf 139103322218653) (lf 3506497)) (node (lf 53328528777241) (lf 12027736550504451858438) (lf 136904835670185) (lf 1179664)) (node (lf 96218878664843) (lf 122609573945487) (lf 138005018599635) (lf 133053121708086)))) (node (node (node (node (lf 2617368583) (lf 138551351017536) (lf 2617368583) (lf 2617368583)) (lf 11611234445) (lf 132505178595529) (lf 139104933028021)) (node (lf 927820697673220230) (lf 133603213615283) (lf 51133398278171) (lf 3326211)) (node (lf 84122774184073) (lf 68723839311925) (lf 1585320401323032608) (lf 3318163)) (node (lf 1008911880453062808) (lf 13490512009) (lf 68727060930667) (lf 123155503644696))) (node (node (node (lf 92919001325703) (lf 136353804124246) (lf 92919001325703) (lf 92919001325703)) (lf 97318524477583) (lf 8855446076609906933904) (lf 13798705061769037660214)) (node (lf 114910844690577) (lf 16443154611) (lf 8191345281055680184474) (lf 3227941)) (node (lf 102814874558603) (lf 139101174472877) (lf 15705358563) (lf 3457387)) (node (lf 127005875314855) (lf 120410416439435) (lf 1135039063399415980) (lf 138548935098396))) (node (node (node (lf 10403045515) (lf 138553901154406) (lf 10403045515) (lf 10403045515)) (lf 62126769446953) (lf 1089990970819895442) (lf 16980599003)) (node (lf 14161207443) (lf 35737953558553) (lf 123709890977997) (lf 3309875)) (node (lf 121506840682645) (lf 12953551024) (lf 1908841) (lf 3277175)) (node (lf 7046897705) (lf 15906513101) (lf 1085497268139327664) (lf 123156980039726))) (node (node (lf 112711552966797) (lf 132504104607913) (lf 118211661586583) (lf 139104664527069)) (node (lf 954862087519248530) (lf 138001394393267) (lf 8265136760400524181660) (lf 3260741)) (node (lf 35736342700049) (lf 118210990497927) (lf 1925227) (lf 113259361976336)) (node (lf 129204227498123) (lf 999913480378728590) (lf 1126034063570518226) (lf 113262180548666)))) (node (node (node (node (lf 11208302727) (lf 126457662455886) (lf 11208302727) (lf 11208302727)) (lf 15906250925) (lf 132505178595473) (lf 1135041812513849524)) (node (lf 1187857) (lf 133602945163411) (lf 1558296054712582170) (lf 3547567)) (node (lf 87971199107220) (lf 106115557187765) (lf 123710025212065) (lf 3490145)) (node (lf 434221) (lf 1044949476249747592) (lf 13429734148749316948012) (lf 138548666662936))) (node (node (node (lf 110511187435657) (lf 131956025983066) (lf 110511187435657) (lf 110511187435657)) (lf 96768768655502) (lf 120410953392339) (lf 8121131065)) (node (lf 7674638256168252850316) (lf 1499191) (lf 9224371956382669815962) (lf 3162407)) (node (lf 120409073868939) (lf 9298023808194401697964) (lf 7047274567) (lf 3309933)) (node (lf 127005338427527) (lf 981897982156300426) (lf 1974385) (lf 1572928))) (node (node (node (lf 13624369291) (lf 136355548954736) (lf 13624369291) (lf 13624369291)) (lf 97318524526737) (lf 7852466261) (lf 16846315707)) (node (lf 7748434236364146507923) (lf 66524816023605) (lf 121510733455517) (lf 3473723)) (node (lf 8117288054694580748428) (lf 106115489988768) (lf 136905372803303) (lf 3391869)) (node (lf 11879653513) (lf 15906480269) (lf 64329148424243) (lf 105565330604086))) (node (node (lf 43431850270727) (lf 8855301943827497320616) (lf 122060220809366) (lf 1139548161054703804)) (node (lf 118207768879239) (lf 1126003273486450842) (lf 9298167940976408625308) (lf 3342663)) (node (lf 88521223381137) (lf 127007486173319) (lf 1630361895557480490) (lf 128652524994576)) (node (lf 129205167022219) (lf 53331750412365) (lf 1126033512673722546) (lf 131953878499386)))) (node (node (node (node (lf 13355835527) (lf 136353267253326) (lf 13355835527) (lf 13355835527)) (lf 8707709976289488486540) (lf 132506252353737) (lf 991319)) (node (lf 114908697059465) (lf 1089973376486105234) (lf 121510733439179) (lf 3490065)) (node (lf 1269787) (lf 103916399665309) (lf 1013431976714698912) (lf 3195235)) (node (lf 1482925) (lf 12175256455500821782538) (lf 139104127639757) (lf 113260167282716))) (node (node (node (lf 1138699) (lf 128657893703776) (lf 1138699) (lf 1138699)) (lf 62125695688749) (lf 133604958691475) (lf 66528306077785)) (node (lf 3422773267) (lf 100617327796375) (lf 53332555816989) (lf 3326251)) (node (lf 981886983818403978) (lf 9298023808193998979228) (lf 128108608643239) (lf 3457393)) (node (lf 1035927981128999046) (lf 1679437) (lf 1657386792259289136) (lf 1835104))) (node (node (lf 86321394720907) (lf 132503030849705) (lf 16443482325) (lf 9298289549712696230074)) (node (lf 86321931657363) (lf 1531963) (lf 139103322218709) (lf 3350935)) (node (lf 8117414157133615890572) (lf 1745101) (lf 136904835915945) (lf 3539325)) (node (lf 1400875) (lf 1504246261309063182) (lf 138005152948403) (lf 123157516910646))) (node (node (lf 96216999387275) (lf 8855301943827363070096) (lf 66526963769431) (lf 1139544861982818492)) (node (lf 819738705199775878) (lf 1548349) (lf 14967070935) (lf 3490127)) (node (lf 123705863938193) (lf 1035945575462789254) (lf 129207851638955) (lf 85772107743256)) (node (lf 1053944578930204810) (lf 62127843434513) (lf 13724918087124272185396) (lf 117660629778496))))) (node (node (node (node (node (lf 1204363) (lf 131954281152576) (lf 1204363) (lf 1204363)) (lf 7315267629) (lf 132505178595533) (lf 139104664576181)) (node (lf 113811198697611) (lf 100617462112403) (lf 53332287234073) (lf 3227907)) (node (lf 1253401) (lf 68723570860085) (lf 53332555735073) (lf 3473755)) (node (lf 123708011454609) (lf 5973286921) (lf 9224435015574619766954) (lf 113259898847256))) (node (node (node (lf 9740205152083657170950) (lf 128657222615126) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 1360112928808026126) (lf 8265082710607389065360) (lf 843863)) (node (lf 97317584773257) (lf 3825639445) (lf 122610245001371) (lf 3522845)) (node (lf 10404224881745549475850) (lf 106115557138589) (lf 1859683) (lf 3342697)) (node (lf 96218610196615) (lf 120410282221707) (lf 132507057627309) (lf 131951865233436))) (node (node (node (lf 10403029131) (lf 128658296356966) (lf 10403029131) (lf 10403029131)) (lf 62125695688721) (lf 1089990970954121427) (lf 2040040)) (node (lf 14161191059) (lf 100617260679318) (lf 53332555702301) (lf 3211569)) (node (lf 88521223397525) (lf 1441187618913386528) (lf 1044962122311188646) (lf 3342709)) (node (lf 3825606697) (lf 15906480331) (lf 132506990739632) (lf 2031736))) (node (node (lf 95118293082253) (lf 132504104607917) (lf 5973401683) (lf 1711436585126035516)) (node (lf 117110136348821) (lf 1414162721943142426) (lf 139103053717661) (lf 3522881)) (node (lf 35736342732817) (lf 118211393167559) (lf 1080992019110232232) (lf 95667175669776)) (node (lf 129204361732267) (lf 122609439694991) (lf 138005018599603) (lf 136351656640566)))) (node (node (node (node (lf 4764852231) (lf 117661569302606) (lf 4764852231) (lf 4764852231)) (lf 15906218155) (lf 114912858284177) (lf 136905641074869)) (node (lf 927837190414786698) (lf 133602810945683) (lf 1558296054712647754) (lf 3350935)) (node (lf 88520954929289) (lf 68723839311917) (lf 1585320401054597152) (lf 3375457)) (node (lf 1008911880453062800) (lf 15638077641) (lf 62129722712141) (lf 128653061865496))) (node (node (node (lf 110511187370119) (lf 138552827412566) (lf 110511187370119) (lf 110511187370119)) (lf 792729753094504590) (lf 8855446076609772716176) (lf 2039929)) (node (lf 6493974569610265067656) (lf 16443220149) (lf 9224371956933029675162) (lf 3260709)) (node (lf 120407060603019) (lf 139101174472861) (lf 16242229475) (lf 3506539)) (node (lf 127004935774343) (lf 129206509461643) (lf 1080994218401956012) (lf 1425454))) (node (node (node (lf 11476787339) (lf 131957099724906) (lf 11476787339) (lf 11476787339)) (lf 62126769446929) (lf 1089990970954113170) (lf 16980598971)) (node (lf 12013756563) (lf 66524816023607) (lf 139103322218715) (lf 3326259)) (node (lf 121508719763613) (lf 12953551008) (lf 66528037642343) (lf 3187075)) (node (lf 11879653543) (lf 14027432077) (lf 1990771) (lf 128654538260526))) (node (node (lf 918828891648401546) (lf 132503030800529) (lf 122609976533143) (lf 139104664527037)) (node (lf 100615582834835) (lf 102816351084699) (lf 9298167940976811344028) (lf 3293509)) (node (lf 53328528744465) (lf 127007083520135) (lf 1630362445917470794) (lf 117657408552976)) (node (lf 102816082649227) (lf 999913480378695822) (lf 1126034063570518194) (lf 117660227125306)))) (node (node (node (node (lf 13355786375) (lf 128656685744206) (lf 13355786375) (lf 13355786375)) (lf 12684992653) (lf 132506252353741) (lf 1135043461982617780)) (node (lf 82209907429036952849072140) (lf 133603213598867) (lf 1558295504352788506) (lf 3383707)) (node (lf 84122707067016) (lf 106115557187757) (lf 123710025113761) (lf 3514795)) (node (lf 160532187676712) (lf 1663051) (lf 139104396091627) (lf 1277980))) (node (node (node (lf 110512261177481) (lf 136354072559706) (lf 110512261177481) (lf 110512261177481)) (lf 96218677297294) (lf 133605092925651) (lf 8121032793)) (node (lf 7674638256168252850312) (lf 3825655859) (lf 1810525) (lf 3211559)) (node (lf 837755303000948874) (lf 9298023808194401697948) (lf 7047274535) (lf 3285391)) (node (lf 127005875298439) (lf 1053955576194228362) (lf 1657386792527921232) (lf 1687630))) (node (node (node (lf 13624500363) (lf 138554572243056) (lf 13624500363) (lf 13624500363)) (lf 132503030849709) (lf 5973385237) (lf 16846250203)) (node (lf 1220629) (lf 35737953443865) (lf 139103053766861) (lf 3506491)) (node (lf 8117414157133615939732) (lf 178126521466952) (lf 132506789404873) (lf 3416479)) (node (lf 15637815465) (lf 8707854109071898132620) (lf 7718199347) (lf 113261912113206))) (node (node (lf 43433863553039) (lf 8855234388183685070992) (lf 118211594469526) (lf 1139548161054572732)) (node (lf 118209782161559) (lf 1126003273486385306) (lf 15101321435) (lf 3162443)) (node (lf 106113677893785) (lf 127008023044231) (lf 130307900137643) (lf 131951059927056)) (node (lf 837765199746654346) (lf 53331750412361) (lf 2007157) (lf 136351925076026)))) (node (node (node (node (lf 11208417415) (lf 138552290541646) (lf 11208417415) (lf 11208417415)) (lf 1433647) (lf 123709085524113) (lf 991287)) (node (lf 97317584773263) (lf 1482805) (lf 138003542139091) (lf 3522833)) (node (lf 50029725442067) (lf 139100906021045) (lf 123709958095008) (lf 3309923)) (node (lf 12081004712) (lf 120410416455883) (lf 139104127639725) (lf 117658213859356))) (node (node (node (lf 1812062219) (lf 131956428636256) (lf 1812062219) (lf 1812062219)) (lf 35737416622121) (lf 133605361377491) (lf 16712106216)) (node (lf 5570256915) (lf 12282380454) (lf 68725718605853) (lf 3359023)) (node (lf 981886983751221386) (lf 1581121) (lf 128108608413863) (lf 3482023)) (node (lf 1384489) (lf 5167996941) (lf 132507057856721) (lf 1884262))) (node (node (lf 95117487743115) (lf 106114751783057) (lf 14832803989) (lf 2072701)) (node (lf 117108257235091) (lf 33539064422427) (lf 123709890928797) (lf 3375425)) (node (lf 1318945) (lf 14228750536) (lf 136905372803273) (lf 3383707)) (node (lf 58827831894059) (lf 1504246261309030414) (lf 134706483716307) (lf 126456051843126))) (node (node (lf 113809185431691) (lf 1466419) (lf 53332287348761) (lf 2056415)) (node (lf 963853893275631750) (lf 35738222026805) (lf 14967070927) (lf 3539279)) (node (lf 123708011454621) (lf 1646665) (lf 1126029664987136202) (lf 1245208)) (node (lf 1417261) (lf 62128917192781) (lf 139104933028083) (lf 119859653066816))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1f3242ec43f08e1 0x1f2a3e6c773048e 0x1daa3e5c247049e 0x1d9e3e58767048a) (w 0xfb23b5c3f907b5 0x20b23e5c3f10712 0x3d4004485f8c4e 0x218e3af86de90c3)) (q (w 0x215441f84890f21 0x219e027808a90cb 0x150a373c6950dcd 0x110c00448698a56) (w 0x21b63af86be90d7 0x1b42437c0190011 0x21c638786d18ebe 0x21ce3e184030ec9))) (q (q (w 0x1afa43ac2950011 0xe3c2b546bf90c6 0x21de0e9856a90c7 0x1ce243cc01907dd) (w 0x103c1af487b8ebe 0xf5c1af440f8812 0x21fe1d1835e90fb 0x8da34ec7170d39)) (q (w 0x77417b488183e2 0x22160d882c49107 0x21b439c488781e6 0x222e12283489113) (w 0x2236201816f0a1d 0x223e30d861d1049 0x217e447885f1095 0x223e30e862b0fcd)))) (q (q (q (w 0x223c416861f0fb1 0x11413d821c8fb3 0x67c027808700fe 0x186c30f87de911f) (w 0x1f9c314884a9123 0x77c11148919122 0x22563d787b31127 0x1b2244bc2970011)) (q (w 0x65c14186a90e9e 0x226618283428d93 0x226e2fd83070cc5 0x90612085510b71) (w 0x6ea44ec38908f1 0xd7a44fc02306d6 0x22861c4837b080e 0x228e105820f0ce9))) (q (q (w 0x171a452c6d10dbd 0x13dc28f48a78aaa 0x22ae0d985449153 0x22b63aa87570e21) (w 0x104429148af8a1a 0x22ce34b87529163 0x22d63da832f0f91 0x1b9445bc7170e29)) (q (w 0xd1c45dc50d1173 0x22fe1368352917b 0x1bf2460c41d0a45 0x231636188c38e2e) (w 0x231e3aa87570dc1 0x4bc00448c9868e 0x4b400448cb8256 0x1d7c38148cd8252))))) (q (q (q (q (w 0x1b5a468c70f119f 0x1d5c36948d38d26 0x234e469870891ab 0x1aba46bc8cf0ea5) (w 0x36c0cb86a10e6e 0xd4c108833a81b7 0x102c1af46a1869e 0x148c27084dd11b3)) (q (w 0xdc41f448db8a3e 0x236626688d891bb 0x138627084dd06bd 0x8c246fc1df0f81) (w 0x22e41a348e18366 0x2396222800891c7 0x1c09d48e78762 0x10141af413b827a))) (q (q (w 0x16f434a8742827b 0x207430f87d691d3 0x1ff431587d491d7 0x1ec431587b891db) (w 0x23c634a86c491df 0xd42479c1e50465 0x18ac3f448f584a6 0x23e60d982c691ef)) (q (w 0x1d5226bc4d706bd 0x74c0cf47558eae 0x1ed445e87bc91f7 0x23f6129819e917b) (w 0x23fe3f7861d0fed 0x1ee4480c61d0f8d 0x241630f87c69207 0x1a3c35949078f62)))) (q (q (q (w 0x13411b468f832e 0x24262ff86428d67 0xbca47ec25911f9 0x242e18b834d0412) (w 0x190c323860311f5 0xbd402982f291f7 0x894436870e921b 0x11d2488c50d121f)) (q (w 0x7c42c249138882 0x187c40549158cb2 0x187c42149178faa 0x9841a649198fba) (w 0x24761d680089237 0x1be248fc5ff0bdd 0x14c00448b39166 0x248e29585809243))) (q (q (w 0x1a02492c64d0d01 0x1d7c37c492789f6 0x1c12495c70f1253 0xdc41f747058eae) (w 0x24be2ff863e925b 0x2092498c3df0f6d 0x67a499c8290aaa 0x191c157893583ae)) (q (w 0xd4249bc2110c86 0x24dc1a9493984ce 0x24c249bc185069e 0x1a4e36186930dfa) (w 0xfbc1f480510115 0x24ee15482be8dfb 0xf14266813b00b1 0x6cc49d88fc927b)))))) (q (q (q (q (q (w 0x25061d684aa927f 0x8da4a1c1b30a91 0xc0c3d649458366 0x1acc17b4947860a) (w 0x3b2359c67f03de 0x10e423a49498556 0x171c1c785689297 0x177414e494d8b92)) (q (w 0x96411a494f855a 0x18844154951834a 0xa1417949538c4e 0xa441604955862a) (w 0x1a4439e495781de 0x211425f883092b3 0x8642c247a38f46 0xf342d9495b8416))) (q (q (w 0xd6c1ae842e92bb 0x1d7e3af8728885f 0x257e18581df05c9 0xa6a4b0c2430691) (w 0x16e24b1c2f7019e 0x13c05749659112 0x21ec39449678092 0x25a61e685b08e53)) (q (w 0x172a4b5c5cb0b8e 0x16c41ac83cd0ad2 0x10d4239496d929a 0x25c6463834492df) (w 0x20c4b9c07f0011 0x25d6104819e8107 0xbd417d820b03f5 0x1aa43a7868292ef)))) (q (q (q (w 0xd1a341c1970002 0xdf24bcc2230d7e 0x1224288497b8712 0x25fe3aa873a92fb) (w 0x25ee1f8897b07d9 0x1b024c0c20903f9 0x1b4e36989838eae 0x260611b89810469)) (q (w 0xb3e16682cf0f25 0xd32452c8a505c9 0x66c13689858676 0x16343e149878332) (w 0x262e206835e9313 0x199a34ac6950db1 0x1b443a946d98b16 0x263e2648660931b))) (q (q (w 0x264602980550b11 0x109a4c9c3ab07e1 0x26562e385c9071e 0x265e02780510b11) (w 0x1b8a37cc87b0df1 0x117427646918d22 0x1a46348873c90f7 0x67a39ec5970ce5)) (q (w 0x134c26b499984d6 0x11ce078847289af 0x1b544cdc73f0e59 0x82c1088232933b) (w 0x26860e78232933f 0x19e433982af0c25 0x26960ef85729347 0x26762b9899d05c9))))) (q (q (q (q (w 0x112a4d3c7570e55 0x162c33c49a988b6 0x26b634a82e09357 0x88a4d7c5570b89) (w 0x260c39548899112 0x260e22e86788e57 0x1c06375874f0e01 0xe74375874f0ded)) (q (w 0x132c46c439d86ae 0x1bde208851a8dd7 0x1f463e882430eed 0x1f4246cc21f048a) (w 0x163433347d18ece 0xb46168880a9363 0x12d2405c36708f1 0x16ea4d9c653087e))) (q (q (w 0x259411249b58b1a 0x26de1b883f092cb 0xd7a4dcc36706bd 0xc2c3cd49bb899a) (w 0x26f61b383e88f37 0x15a24dfc19d04f9 0x15a62e285c903ae 0xd7a4e0c37308f5)) (q (w 0x132c4dd49c388b2 0x9ec0cc82789377 0x9ee2fb863e84f3 0x153432349c58a9a) (w 0x27260eb8646938f 0xfa209ec40b0279 0x23a436249cb8822 0x1a5c3a986668d8b)))) (q (q (q (w 0x23a6154834e8d2f 0x273633882af0c2d 0x273e23a84590a3d 0xb1a20ec41d06bd) (w 0xf2c28f49d18526 0xa4c17d49d38a46 0x275e18b82f693ab 0x27661a98211069d)) (q (w 0x142a01bc03706bd 0xd7427848e391c6 0x100c28744ef89de 0x276e02a83f089e3) (w 0x17b24eec7170e81 0xeac1f449df88ba 0x278e23f850a93c3 0x224f2c5650c7d))) (q (q (w 0x12ba4f3c0f901f6 0x17d24f4c4b5078a 0xb024f5c6550526 0xe242a449ed850e) (w 0x1541db49ef871e 0x10a24f8c4af0956 0xd6c28d851f02fa 0xf442d849f386ba)) (q (w 0x123c34b870293eb 0x1c0e23684628d2f 0x15ba4fbc26d0b8d 0x13ec4e549f98b1a) (w 0x27ee2aa85ca9397 0x10724fec177069d 0x8544fa441d882e 0x1c1a4ffc5cb0b8a))))))) (q (q (q (q (q (q (w 0x15d4247872d0e7e 0x7940cf472d8736 0x1944226473f8012 0xabc1794a018cae) (w 0x19543404a03855a 0x281e3248672940b 0x2e405a80110075 0x14041b8847a8077)) (q (w 0x282e25d84949413 0xfb24d0c9a1046d 0x142a506c055009a 0x1c52507c49311a2) (w 0x9342dc471593ba 0x284614985ee93bb 0x185a4eec55113b9 0x67a509c19f0b3e))) (q (q (w 0xfe42db4a158b36 0x286602e8058942f 0x286e32881f513a9 0x143a50ec5590a89) (w 0x9ac1a94a1f87ee 0x288e0e781ba9443 0x11da512c20f03ed 0x6ac1624a2786f6)) (q (w 0x28ae18c89fc9453 0x27f2378c6f106ad 0x6bc50e4a2d865e 0x199a50ec19f0b66) (w 0x5c41a28a2f918e 0xfcc2864a31860a 0x28d645686609467 0x28de2d9820f0b11)))) (q (q (q (w 0x11d251cc1f5112d 0xfa251dc4710042 0xb8a51ec3ed003a 0x1c542844a3f8616) (w 0x6141a74a418b6e 0x28ec1bd84709487 0xfa451e837c948b 0x291e1fc85ba947b)) (q (w 0x6ea524ca3903ed 0xafc1608a4b803e 0xb040cd8a4a949b 0x15743234a4b857e) (w 0x15740d68544949f 0x180c14485ee94a3 0x16dc4bf866094a7 0x1514011837894ab))) (q (q (w 0xdd42a54a578a86 0x150c43b854a94b3 0x296e2aa863e90ef 0x143252ec5ff140d) (w 0xe5c2c24a5f8e1e 0x8c23b4a6183ba 0x29960e9856694c7 0x17c2533c5f70cc9)) (q (w 0xd5a534c6030512 0xab430b46ef8dde 0x185a535c5ed0bea 0x106c2e44a4b9496) (w 0x29be10481f694db 0x29c61ee892b0a19 0x1c22380c70106ad 0x4d425a47098e2e))))) (q (q (q (q (w 0x29ce43882e68e2f 0x281a53ac0e308c5 0x15c1da44d389a6 0x67a53bc5810afe) (w 0x27dc2e38a7984ce 0x29ee2be83f093ef 0xf6a503c4e1140d 0x13ec37b4a7d86c6)) (q (w 0x29fe06580088def 0x1712540c37108e1 0xd841ef4a838aaa 0xb0400f82be950b) (w 0x25260628948950f 0x23724d9c4fd1365 0xcfc3e848dd8a02 0x248e32889228fa3))) (q (q (w 0x146a4e6c45d1399 0x13fc4a04a8989f2 0x270628089c09283 0x28a2405c4f91015) (w 0x13ec46d4a2981e6 0x27ce26f89f291b7 0x249ec4e31279 0x1a34000468b8d16)) (q (w 0x1a1634280008d1b 0x2343c6870001 0x1aa40cb40018d12 0x1aa635581968d13) (w 0x65a355c6ad032d 0x1ac40cb46ad8d5e 0xd5e3768356832f 0x18b2357c74d0c59)))) (q (q (q (w 0x1d5c352462d8e92 0x1a7e374869e8d4b 0x1c6a353c6e90d4d 0x1d3c37946b18e9e) (w 0x1ad63a786b48dd3 0x1a12376c7510e39 0x1d4435446858ea2 0x1a1e3a586868d53)) (q (w 0x2355c74b0d55 0x1cdc35640018e6e 0xd5e39b83568d5b 0x1a2a34dc70d0d35) (w 0x1c34377468b8e1a 0x1aee36e86ba8ddf 0x1b3a35ec6dd0d79 0x1b7434646cf8dba))) (q (q (w 0x1b761e9893c8d1b 0x146a379c4f908e9 0x6dc14c470d878a 0x1c761cd8a7c8e37) (w 0x28fa39bc7050df5 0x263433147498242 0x1d3600a81ba8e97 0xd123a7c211033d)) (q (w 0x1b841a347518606 0x24f61e885c88eaf 0x4e251fc05303f5 0x3444bb4a7d80a6) (w 0xb7c2b94a8b800e 0x2a3634885ba85bf 0x2a3e133826d033d 0x17d24efc45913bd)))))) (q (q (q (q (q (w 0xee2548c5ef08b6 0xfbc1f48a9380a2 0x172c10a85b0952b 0x8642d74a978b8a) (w 0x235c24a4a998cee 0xc2c25f81210cce 0x2a763008a5a9537 0x112254fca2f068d)) (q (w 0x34c2244aa1819a 0x2a3654683469547 0x17c2552c97f0cc5 0x2aa613f8aa78862) (w 0xafa555c1a10a91 0x2abe3208aad8a7a 0xb02558c55513fd 0x8e454f4ab384fe))) (q (q (w 0x15542e285cb0b16 0x2ad60db8008953f 0xafa55bc31b0cf1 0xf0c2554ab9839e) (w 0x194c27b8a89087e 0xddc23d4abb899a 0x8e417e8350957b 0x2b0646b8492957f)) (q (w 0x1a5a561c8c70cc9 0x1992562c58d0736 0xc2c0908ac19582 0xc1be83ee958f) (w 0x124a564c3b900a2 0x175633287490baa 0x232618888c90cc9 0x22565c20f0b65)))) (q (q (q (w 0x1bbc3924acd8036 0x165437787348e4b 0x2b1e25f8ac68e6b 0x9da567c327033d) (w 0x2b461a9834f0422 0x1992569c58d0b6d 0x175c2e88749131a 0x1a543a445d1897e)) (q (w 0x2a6654c867295ab 0x155452b4ad78c16 0x2b6e2fb864295b3 0x175625f81210ba9) (w 0x2b761a486910b79 0xd92219c7010865 0x22dc2844701801e 0x3c34686f495bf))) (q (q (w 0x139c274835e801f 0x2b8610886788d1b 0x29d6302843714e9 0x2b8e1378269033d) (w 0x1982572c1710689 0x10c42384ae78b1a 0x1dac574c48f06c2 0x11c4066844c95d7)) (q (w 0x1ccc2ca4aed88f2 0xdac2ab85428b2b 0x2bbe1b585428e67 0x2bc62e4838f0b8d) (w 0x1c061ee870107b5 0x17b2579c52b0afd 0x2bd63248605086e 0xb1257bc0f708f1))))) (q (q (q (q (w 0xf1c1db4af9835a 0x2bee144819e876f 0x67a57ec1cf033d 0x3ec55e4aff8662) (w 0x1c9e3478726957b 0x142a580c36b08e1 0x1982581c3451172 0x277c5354b058c62)) (q (w 0x2c2609789b2960f 0x12ca585c03303b5 0x45a586c1350762 0xe2c2a24b0f9292) (w 0xc6c17b4b118a96 0x17c433882f49627 0x2bcc1e28a76962b 0xddc23c4b178a56))) (q (q (w 0x2c6e09682f69633 0x3c40044b1d83ea 0x1c2244b1f81ea 0x34c5454b21876a) (w 0xc5c0f582f69517 0x2c9627c851e9647 0x2c9e1ad838915d9 0x2ca61ad836b15d9)) (q (w 0x2cae1ac8557152d 0x3b2596c293057d 0x2cbe08c811b0182 0x1432598c323033d) (w 0x13541af4b338992 0x9c41a94b3589b2 0x16241e88aca966f 0x9ec3324acb8afe)))) (q (q (q (w 0xfcc28687110eaa 0x11e254fc555153e 0x1c942a94b3986da 0x2cee37c85ba8e4b) (w 0xc2c28688ad0ccd 0x9c42e448ad8992 0x150c01181b8967b 0xdac23c4b3f8a8a)) (q (w 0x2d0e2af835e9683 0x2bba5a2c55b0a85 0x3ec58c4aef8ab6 0x2d262aa8646968f) (w 0x190a5a5c5990b89 0x256c33c4b4d8c2a 0x16741af4b4f8b3e 0x2d4e182834496a3))) (q (q (w 0x2d5623c853f0589 0xd1a5abc12b095d 0xc7c33b4b59860a 0x15342a14b5b8c1a) (w 0x116c29f847696bb 0x3dc3238643058a 0x19844e285b696bf 0x1c443aa871312b2)) (q (w 0xc7414282f4938b 0x2d8e157861496c3 0x191a5b2ca4f033d 0xcc08c4b678ac2) (w 0xf0c1e28a8896d3 0x2db6469849296d7 0x2dbe2b3819b0c29 0xcc45b8c333033d)))))))) (q (q (q (q (q (q (q (w 0x2dd632c868096e7 0x67a5bbc30511c5 0xb040d68b79850a 0x10745a54b7b858a) (w 0x2df630186429697 0x2cfa4b8c9710cc9 0x16345204b7f949e 0xc1454f4b8187f2)) (q (w 0x2e1610c86769707 0x2bae49488cf15d5 0xd7a567c32b159d 0xa4c17a4b878796) (w 0x2e2e1fc8ad29713 0x2e36301828d0be1 0x19d25c7c067015d 0x2a8c2f74b918b4a))) (q (q (w 0xc5c1a64aa38bda 0x2e561498a4c9727 0x1752358c6b10d11 0xdc42a145d58616) (w 0x2e66157819e972f 0x94612886a90d8d 0x1b1e1b9887908f1 0xd7a43cc60b0c85)) (q (w 0x15540dd4b9b88b6 0x182c1af4b9d8ac2 0x166c13485c8973f 0x2b5e56b835e9743) (w 0x12c25d1c7150b75 0xd9c5764ba5966a 0x13c1f64ba786b6 0x2eae1d785891753)))) (q (q (q (w 0x3525d6c18b06a5 0x17e433240df81be 0xcb4194819e975f 0x2ece1ad84ec9763) (w 0x936124824d0d1d 0x22150c2a10d91 0xd7a099c133026a 0x8e42dc4bb5887a)) (q (w 0x2ede320834d0a9a 0x17f25dcc17b069d 0xfa2377c6ef0e8a 0x3e423a47458716) (w 0x17b25dec4431777 0x2f0621b8bbf8c02 0x262a5e1c3c70b89 0x157c54b498b880e))) (q (q (w 0x26f25e2c35f081a 0x2a4c1f749bd881a 0x2a5a549c37111ba 0xa5c17d4bc39786) (w 0x270e1e289c2978f 0x16dc5e4c7150a1d 0x2f362aa8b969797 0x2d5e329844516ad)) (q (w 0x140423c80cd1501 0x168c4d14bcf86e2 0x16940cf49a386ba 0x2d161b48b4497a3) (w 0x16f25e9c35d0b5d 0x100c2788bd58e2a 0x2f6644b82f497af 0x11c2469c8d305c9))))) (q (q (q (q (w 0x1a025edc43f06ce 0x9fc15f4bdd8c9e 0x2f865d8834e97bf 0x19da5f1c60d0c85) (w 0x11741af4be58c1a 0x2fa610a867497cf 0x1a025f5c315033d 0x2e8c2784bed8ca2)) (q (w 0x4842494bef8806 0x21de295887697e3 0x2fce00f80cd0011 0x2dda1b9c37308f1) (w 0x18d43324b778976 0x2ec06d4bf5868a 0x8140848457054e 0x5140a18493038e))) (q (q (w 0x1a9c4678345068e 0xc0c38c870f0dce 0x42616d87e681b7 0x2d620a2c1f105f5) (w 0x1622102c4bb1176 0x28bc5ac44578a56 0x2fde34889b4945f 0x2fe624482db1605)) (q (w 0x2fee190831d033d 0x2ff618288a516b1 0x124628688d10921 0x2ffe27184df06bd) (w 0xb4c1a24c018a36 0x4c417b4c0385fe 0x2d762938b5c980b 0x8d2603c0810469)))) (q (q (q (w 0x8ca604c53d0b86 0x21c1f84c0b84ae 0x26840de8236981b 0x30461548676981f) (w 0x151239ec64b0e79 0xf0c1dc4c138352 0x16041e383b4982b 0x104c2904c178b12)) (q (w 0x306e193834e9833 0x57260ec29705e9 0x19e260fc1590186 0x6f2610c211042a) (w 0x14ac51b4c2383a6 0x180c2f74a3795e6 0x18f43304c25851a 0x309e0d482308c7b))) (q (q (w 0xbca614c31717d5 0x1722615c2f7019e 0x85c0374c2d8422 0x257a617c15502ae) (w 0xda41af4c318242 0x32402680089867 0x30de4c087ae986b 0x1e5a61cc1690f2d)) (q (w 0x26344d84c3b8616 0x1f124afc30b12be 0x194c2fa4c3d8bea 0x310611a87ae987f) (w 0x2dbe3238b6f0c85 0x310e04380890011 0x2fcc23c4c458f5e 0x196c38b4c4788e2)))))) (q (q (q (q (q (w 0x77447882228e2f 0x1b1636282249893 0x22264da81df1111 0xd1a625c3c3084d) (w 0x11645c348a5914a 0x1a025c3c4b50962 0xab414c4c4d8cae 0xfba627c5f50bda)) (q (w 0x10fc2fa4c15982a 0x17b415685f498a3 0xa642fa4c53887e 0x2d62629c43f18a6) (w 0xb125fbc24f17ee 0x83c2e34c558366 0x152c0e981b898af 0x59c1a341b98a86))) (q (q (w 0xf442d94c598606 0x1b4e36982e098b7 0x28962c48a250afd 0x152a395c72b0ae5) (w 0xe245c34c5d86e2 0xd7a62fc3f107da 0xdc40dc4c6186d6 0x314e3298c5298c7)) (q (w 0x6ec0cd829d0581 0x19243404c65858a 0x31a6325868098cf 0x14464da87150a21) (w 0x15342fb8aa50b71 0x882552c6470c86 0xdc423c4c6b91e2 0x1afe35f822098db)))) (q (q (q (w 0x2d8a637c2671725 0x8642d94b638ce2 0x319400d82c498e3 0x6c00e854a98e7) (w 0x31de1218b5898eb 0x1c5c22584590961 0xb840d08bde8e2f 0x2f7e47886950442)) (q (w 0xee263cc5550a89 0x16a433c45798af2 0x31f61e283b898f7 0xdf263fc53f0375) (w 0x3640a14c818716 0x157c2e240d9823e 0x16041e385889907 0x321e03b8764990b))) (q (q (w 0x18a43ea4c898f6e 0x9143da4c8b9006 0x323e1b183de991b 0x2f2a648c3fd0b79) (w 0x1efa5e5c7bd07f2 0x32563dc8c938c4e 0x1f7a64bc6270f71 0x209664b88250c56)) (q (w 0x32663dd84bb0f91 0x1efa64dc9590b71 0x166c2c04c9d8c52 0x328664e87b0993f) (w 0x1fea651c3f907b9 0x16dc2dc83f9048a 0x329e0b58796994b 0x31c417b4ca98f6a))))) (q (q (q (q (w 0x1daa638cc850b02 0x16041cb858b1676 0x8da59dc3f90b12 0x193c55b4cab83e6) (w 0x8c410581fc956f 0x32be39b83dc995b 0x8cc118804d1599 0xbc432a829a959b)) (q (w 0x30ac5664cb185ee 0x32d60f18cb385ee 0x78c0cf4cb7833e 0x1be637c83dc9973) (w 0x32ee0d880f3058d 0x32f617d820b05e9 0x29c61fd839b14e1 0x152a65fcb1106f1))) (q (q (w 0x11642244cc18a56 0x260e4c186129987 0x2602662c02f0225 0x1842663c23703ce) (w 0x100c40c46119306 0x12f43d6498387f6 0x12243be4cc98976 0x12243c5477d8f56)) (q (w 0x10742e54ccb906e 0x333e2cb85c6999b 0x334634787210a51 0xf721edc39b07b5) (w 0x110c23a4cd38736 0x335e0d882c699ab 0x305a66cc3fb0a1d 0x195460e4cdb8cb2)))) (q (q (q (w 0x1e842648838983b 0x274c27947a19992 0x19640fd4cdd8a3e 0x33862ff867499bf) (w 0x1c8a2c8c5910cc1 0x1d5436c47238d6a 0x338e1e885ae8db3 0x2a9a66dc1f119b5)) (q (w 0xd6c2794aa78bee 0x1e843d14ce586b2 0x1e8e672851e8f43 0x19d4671cce30ced) (w 0x13dc27c844899cf 0x33ae27c87bc99d3 0x3f2676c4c90f2d 0x301a677c4751476))) (q (q (w 0x1f400441a7834e 0x1512679c08119e3 0x33d632c86550a62 0x188c67bca5d0f89) (w 0xd7a67cc7b91206 0x8d267dc419083e 0x2dc267ec019003e 0x1f243cb86790c1a)) (q (w 0x2dc633f84bb097a 0x29fa67fc20f033d 0xb1415f8d0199fa 0x341612b819e9a07) (w 0x135c2764d0784ba 0x117434683cb09c2 0x160c328852e9a13 0x196465b4d0b8b0a))))))) (q (q (q (q (q (q (w 0x86410a8199033a 0xd6c5328646996f 0x12c2686c6430c2a 0x10b2687c3b1025e) (w 0x109a215c42b06b2 0x14c17a442d86ba 0x19fc15682af1406 0x83c10a82309a23)) (q (w 0x34561fc850c9a27 0x186c3e28ce10f8d 0x13c0fe4d178c42 0x17842974d19846a) (w 0x347601a81129a37 0xd32602c3251809 0x10745954d1f8636 0x169457e4d2186b6))) (q (q (w 0xd5257ec5c50b96 0x99c5784d23839e 0x22d4691819f0b4a 0x5a40b987970f6a) (w 0x1ee20b4c65f02be 0x188c3e248b58c3a 0x22d43e385ff1a47 0x1ba434448b58f72)) (q (w 0x72c0058365054a 0x2641ef8349068e 0x21b434e88c30dbe 0x1edc64482250d86) (w 0x2bf423283f31316 0xd6c1bf8557116a 0x72e29987650342 0xf7c1c3800b004d)))) (q (q (q (w 0x2e1fd80990a1e 0x1732013c4f908f1 0x345c3e382110abe 0x16944d787bf0c36) (w 0xe1e49787c486cb 0x173630d86210f8e 0x1ebc33a81cb0f69 0x8e412b821104ce)) (q (w 0x1efc2a48af102d2 0xe2421087650b9a 0x7fc0ce8365071e 0x342433c41698b4a) (w 0x175c36441cb8cea 0x71c15380bb056e 0x283c1a2814305c6 0x36c37386a70d2a))) (q (q (w 0x48428688bd0e32 0x1ed43de816b097a 0x12ac1e1835e8177 0x36e27e843f0c0a) (w 0x18843e388a70f7d 0x2ec3dd42a78c32 0x181406d841d0177 0xbf41f9867119f2)) (q (w 0x135c05d40db8396 0x1f1406d8673140e 0xcb43d98797054e 0xbf419183330422) (w 0x16940ff83f30396 0x36e0908b6c8177 0x2ec153c5a51859 0x1edc6448a708b9b))))) (q (q (q (q (w 0x161446e81670f82 0x240c3b287af0f6a 0x2b8c12b82670412 0x1e5c1e285c91506) (w 0x1efc1af87bd0f76 0x117427084d70d1a 0x19d433c8d17096e 0x16940ce80bb0b9a)) (q (w 0x5a420e87bc8177 0x2ee05d835b06ca 0x4da0b4c95b0f81 0x18843e2413780aa) (w 0x173631287b086cb 0x107428d46c98f8a 0x22d612187648dd3 0x1ec2349c6930449))) (q (q (w 0x2f8c0cf48bd8c52 0x17b43e249af96ce 0x29c65b3819e940f 0x1efa57ec62b0f61) (w 0x254c3df4b6d8c42 0x30b61cd87ba92a7 0xd7a67cc39b0929 0x15543df4d098842)) (q (w 0x1ee448186271a2f 0x1ebc0ee88e09a4b 0x4841858c3105ca 0x163445387c29a4f) (w 0x10c45404d298b16 0xe6c46787b717e2 0x34a43338a9b0ea6 0x1f143df86510f82)))) (q (q (q (w 0x18ac31286290f72 0x34a625f830b0cfe 0x1a546948d270f61 0x116c09e4d278eba) (w 0x34ae27c8a449a53 0x34b6098865b095d 0x1134576800506f5 0x68c0c982829a5f)) (q (w 0x2f434586b90d9a 0x88c17082e5001a 0x1b7c43686d10442 0xb9235cc1df0686) (w 0x21b43688223007e 0xd0c35c86df0d9b 0x77c36646b983be 0x34c60ef85708d9b))) (q (q (w 0x6a414c80071449 0x28e40cf8a25835a 0x19442f685f50c06 0x180c5b24d338a56) (w 0x2a8c27f8baa9a6b 0x2bcc295835d079a 0x28da551c651075e 0x241d78aa31212)) (q (w 0x34d42f78a5b01a6 0xdd41b8852b0ca2 0x241d08bb49547 0x2a8c10781ed15e6) (w 0x2a8e1b483750ca2 0xebc1af843d0011 0x19445518589190a 0x2a8e1b483750a56)))))) (q (q (q (q (q (w 0x67c5d5c55d0a89 0xe8457985a11a66 0x1804301835f190a 0x14ac3288aa30bda) (w 0x1512551c36906ea 0x28e40cf8559144a 0x2bcc2c48a37041e 0x1e5a512c52b0ca2)) (q (w 0x2a6c10d821902b6 0x2ed63e4858b0b66 0x2a8e1b88aa31205 0x241a69bc4fd08e9) (w 0xddc4814d39852a 0x34e602b8d390012 0x34ee1bc80050891 0x34ea435c37710d5))) (q (q (w 0x29da69dc35f074a 0x34ec1ac836f11ca 0x34e42fa8a9110d6 0x14ac328857700ae) (w 0xec400448e59546 0x239e4738b209a73 0x1c02a82f70531 0x1ed41228b3a9643)) (q (w 0x12bc27b834d0f7a 0x2c841da8009019e 0x73c0d681a90f5e 0x19bc33687c3033e) (w 0x29ac15685970b3e 0x2c4447385ed0bea 0xd841ad836b06de 0x32142c08aa30f6e)))) (q (q (q (w 0x19be295865111ca 0x140658d3706f1 0x66464f856a9643 0x241bb8a1d14ae) (w 0x17b430486051642 0x160455183b10876 0x3214337835f1522 0x2876295865111ca)) (q (w 0x1ecc65b8293167d 0x67c64f856b176a 0xd7c54889df0b02 0x2c862958651190a) (w 0x15642a281ad120d 0x118459081990b66 0x10dc57a85ed0c12 0xed4001805506f2))) (q (q (w 0x19bc1af8a1d0f76 0xe5c4728581190a 0x19be551852b0ca2 0x2bd42f686091449) (w 0x19441ae8a91086e 0xa2416048e58a56 0x28760cd856b167e 0x67c2f78af90531)) (q (w 0x29ac2368a1d0c2e 0x23941af85990b3a 0x1c0f981f506f2 0x2bcc1078aa30006) (w 0x14ac328866f0b12 0x23945a88a6a943b 0x2bcc295837710d6 0x287448186510cde))))) (q (q (q (q (w 0x322411c80b28cdf 0x240a472c2270442 0x2d92337c66f06d6 0x239c5798589041e) (w 0x14ac328835906de 0x19bc30186011546 0x2bcc2ae8cfe943b 0xd7c69d8a57190a)) (q (w 0x14ac328886b143a 0x19bc30186011546 0x15140118d3290d7 0x2bcc107819f0aba) (w 0x2876337852b0ca2 0x151401181a91491 0x19bc295819f0aba 0x2cfc0118874944b))) (q (q (w 0x2b5437f4a498a8a 0x1ef40ad876b0f2e 0x2454480cf018a 0x9fc3db836106f2) (w 0x8416282988ed7 0x292429f876b000a 0x82c0f581e70f66 0x2a0c3e18a250332)) (q (w 0xf141e383c90f76 0x28741cb83a50786 0x1804551835f190a 0x19442fa866f0c06) (w 0xa5457e476b8a56 0xdac1b787b90012 0x194443585f50ed6 0x19bc32187c90a56)))) (q (q (q (w 0x11a42ad837886df 0xc2f686810c7e 0x1944337890906de 0x191a3b5caa30a56) (w 0x28761af886b8ab6 0x7b4642876b0c02 0xdbc1448a51033e 0x14ac328866f1212)) (q (w 0x2dfc65b819e8ed7 0x32141af855b149e 0x180c14c8a390b02 0xc29586510c02) (w 0x19bc484836f000e 0x1dae33786430ed6 0x32141af836b11cd 0xdbc0018aa30b12))) (q (q (w 0x2a442fa866f1212 0x239e29586510ed6 0x180c47381ed16c9 0x24241b7876b0bde) (w 0xdbe29586510cde 0x19be2cc855706bd 0x19bc2b58359146d 0x2a44301876b8c0e)) (q (w 0x6e40cf82890bde 0x15c0f981ed15e6 0x152c0e986510006 0x239e1b788690a56) (w 0x7dc06981b50011 0x180c61285ed0bde 0x240da81f6944b 0x17b42f780d3051a))))))))) (q (q (q (q (q (q (q (q (w 0x28dc304876a946f 0x83c2bb819f144a 0x14ac2a581d30ca2 0x1dae473836f10d2) (w 0x2fcc51cc2c1120d 0x1824156860714d6 0x152c0ce8a25146e 0x1944473836f0a56)) (q (w 0x1416081b8944b 0x79c22d85e30892 0x21a40e98a25033e 0x14ac1b7854b17e6) (w 0x1c6c0044a3791ce 0x1c2a524c0d30e37 0x5424788e511e2 0x1ef40048b7118ea))) (q (q (w 0x28dc5448443188e 0xe841e183a50f76 0x185c2ad835f1386 0x10c452485ef1522) (w 0xe5c47381dd0342 0x834328876b15e6 0x197c0f581e70f5e 0x152c0e98a25033e)) (q (w 0xe861b788690a56 0x1c6c00282950371 0x110c481471b8a96 0x17bc1d087c90bfe) (w 0x239c0f3871b0bea 0x28940cf81eb0ca2 0x21a4295854b03a6 0x6dc483476b86de)))) (q (q (q (w 0x1f242ff876b0012 0x1c6c2f785f50742 0x28940cf81e703d6 0x152c0e9865111ce) (w 0xe861b788690a56 0x17bc3b5c289120d 0x24242cf819f0c0e 0xdbc434854b03a6)) (q (w 0x194429583a10b02 0x6cc65b829891cb 0x91c4b248e7833a 0xebc05987651912) (w 0x21a42a6871b132e 0x16241b7854b0342 0x14ac1d085810b16 0x241a38dc7af0ca2))) (q (q (w 0x239c38d89658526 0xe3c1c986170bde 0x152c0e9856b06b6 0x6743e1836f10d2) (w 0x32142d9821b042a 0x14ac1d0858111ca 0x1804321471b8ca2 0x21a42ad835f11cb)) (q (w 0x19441d08c8506de 0x2a4238dc71b0a56 0x327c337819f0ed6 0x152c0e9871b0aaa) (w 0xe842c0836f10d2 0x2a4238dc6510a56 0x327c337819f051e 0xdbc434854b03a6))))) (q (q (q (q (w 0x194429583a10b02 0x180443b466f8e36 0x156c1af476b86b6 0x167c3b58a6b10ef) (w 0x34c14785ed033e 0xdbc434854b03a6 0x19441d08c850b02 0xa3e337871b0a56)) (q (w 0x284c0ce86070b65 0x17bc548835f0ab6 0x1604642866f051e 0x21a42a581d30742) (w 0xa3e328852b06de 0x1f1a1b7c055027d 0x67419c43a18c8e 0x22bc3324337866e))) (q (q (w 0x11c464b43398992 0x19be3df85670716 0x1ef454d8c010f2d 0x16dc1f98b8b0736) (w 0x349c3d9471b8b1a 0x1f0432987bb0caa 0x2144cf476b8ca2 0x91412787af0eca)) (q (w 0x1dac3cb832b0f6a 0x19fc108871b0f6e 0x194c3dd86550f66 0x1d644ac86510f82) (w 0x2a94331866f0ab6 0x153417e87c30b1a 0x19443e0867f0332 0x1994459871c8cdf)))) (q (q (q (w 0x1edc52284bb0f72 0xfcc20e898b0f7a 0x2bc42aa85c90f7e 0x176c3dd87c10cde) (w 0xbf432986510c02 0x19fc10882190bee 0x2a52337c6690f92 0x19fc51e837d078a)) (q (w 0x1c76324891e8e37 0x1e323b5c2191299 0x210a240c47d0902 0x1e4e240879308fe) (w 0x210e41184890f11 0xa72434c25906a5 0x22be15685e301a6 0xe3c2b385c30465))) (q (q (w 0xd6c1ae84289167 0x20b248fc51b11cf 0xafa3c9c7931086 0x22bc1604a13855a) (w 0x28de1c980b2944b 0x2912524c0f90011 0x1e3a528c4710716 0xd323c7c83d08fe)) (q (w 0x67c54ac253065a 0x2b5602782309547 0xb1415f80cb0539 0x2cee0d2819e9643) (w 0x67c54a83390f91 0xce62fb82fd055e 0x1d943cb84031665 0x2cce0af818102ee)))))) (q (q (q (q (q (w 0x8d259fc0f70f71 0xf540374ad595aa 0xf7453087c096e3 0x32241fd88950446) (w 0x29863d787650f6e 0x1ec448386291a2d 0x2ed614787c496ff 0x186c30c8c9f8f7e)) (q (w 0x320445983ee996f 0xd641dc87ca9167 0x32062b0896a8f97 0x345e238838b0c8d) (w 0x1e4a670c64919c1 0x6a40cf4d278c8e 0x7bc53f4d338a5a 0x1c9269bc2f505ee))) (q (q (w 0xc641a74725838a 0x34f61c680389a77 0x34fe3b281730f79 0xaca454c4d11151) (w 0x199406b827f0bee 0x23543aa814305c6 0x143a06bc30b0d4a 0x11745b1414387f2)) (q (w 0x2bce3288af28d4b 0x2c8a42ec4fd10b9 0x193c5ad4b238cb2 0x26de28089b696b7) (w 0x306a5b1cd3f0f69 0x6045104d3f82ee 0x120624088429a83 0x2a02421c65318a1)))) (q (q (q (w 0x19645864a818a02 0x134e30284d2961b 0x2f1a58ec6591639 0x14044de4bc78caa) (w 0x309632a8c24937b 0x320a628c4ff1899 0x193c602440d881a 0x320e07d8cd6980b)) (q (w 0x2e9a363c5010d8d 0x192c5a74ba78a02 0x2f6e2808bda969f 0x31b2549c5011525) (w 0x6646404c6d8a02 0x2c5e3288b169903 0x317a58ac64f1629 0xc0484c5f89fe))) (q (q (w 0x14081408f811e 0x13fc4f040918202 0x40e3278b128203 0x17424f0c4e714e9) (w 0x5c45fc45d18616 0x22ce4d088b294eb 0x17ba589c20f0b5d 0x25c25fcca910c2e)) (q (w 0x14fc6114cd78622 0x22dc2854c238046 0xd326a2c4c91a87 0x35260cf8d478652) (w 0x352e40f83fb0ef5 0x1d8e3b183fb0f39 0x8c456a820f03f9 0x353e1cd8a9a9a9b))))) (q (q (q (q (w 0x6ea6a8c3c30769 0x11e26a9c29d000a 0x641624d5586f6 0x1c443aa89b09aaf) (w 0xa2414a873e9ab3 0x15c62c685708e7f 0x15aa6adc0531599 0x1d92588c5451622)) (q (w 0x357e3de8d5d830e 0x1a026b0c3f907fa 0x10a428d4d638ca6 0x35961ad835d08b2) (w 0x7da6b3c4ff0f75 0x35a62c0857f00ae 0x248c579805714dd 0x1c9e393855294df))) (q (q (w 0x22579c1cf1641 0xff44094d6b8362 0x21c0044d6d8ee6 0x35c614382be9adf) (w 0x35ce32082ad0581 0x16ca6bac2890a61 0x152a6bbc581190a 0xebc4bd4cbf997e)) (q (w 0x16345f74d798006 0x17c4328852c9af7 0x35fe1cd85749afb 0x1eea304c6090be5) (w 0x13dc3404d818262 0x361606481389b07 0x62a6c3c4f70961 0xbd26c4c4150822)))) (q (q (q (w 0x1c06482f119be 0x255451f82f499bf 0xd3251fc315033a 0x3dc1604d8b84da) (w 0x363e32a82f29b1b 0x67a6c8c5a50cf1 0x6b42964d939726 0x2fe61498b2d17f2)) (q (w 0x11c26cac20f05e5 0x94c5c94d97893a 0x366e22d86149b33 0xd326cec1a51851) (w 0x367e18a89550452 0x1b6a6d0c65b0d01 0x9641a646ad8d5a 0xbdc02a81388db7))) (q (q (w 0x11745b74da39856 0x159c1c787449b4b 0x369e14687c48e8b 0x17d26d4c1870f79) (w 0x13fc25a4dab81a2 0x36b601183ee896b 0x34526d7c43f1475 0x2de451f4d599ab2)) (q (w 0xc544cc4db1833e 0x26661a78353062e 0x16126d9c5f10f89 0x221c0044c5b98b6) (w 0x299e53386429b6b 0x25fe4d8897f1369 0xbec17b832116f1 0x9941358b789b6f))))))) (q (q (q (q (q (q (w 0x363e1498d8e9b73 0x7c1604dbb8f8a 0xb026dec293165a 0x7c0d58dbf96f2) (w 0x370e48a85309b83 0x30d26e2c64f0ce9 0x18446e24c358032 0x372646687969b8f)) (q (w 0x3712524cc831491 0x184a671c64f19c6 0x338c3278dc717a6 0x12862508da297a7) (w 0x191a671c01b1aad 0xa1430a4d57871e 0x1344cf4dcb8526 0x6c411b4dcd85f6))) (q (q (w 0x37366e682f29b9f 0x2cc26e8c21115a9 0x3241604dd3863e 0xbc26ebc2fb1bab) (w 0x22026ecc2911baa 0x3dc3bf4881932e 0x2f4c10a8dc69bb7 0x35dc10a85809b8f)) (q (w 0x377e12387649bbb 0xb026f0c4f70f75 0x6cc15f4de381f2 0x379e174834c9bcb) (w 0x32fa4ccc1811331 0x27245bc4de9835a 0x191a6f5c2f5069a 0x37be0cf8ded83a6)))) (q (q (q (w 0x1f1a6f8c317062a 0x1efc6f88df38c36 0xc5c18a819f035a 0x124c55386649be3) (w 0x37d630d87be954f 0x1ee26f8cdf1057d 0x37e627c8df78c46 0x37ee3e0839b0f6d)) (q (w 0x1efa6fec0fb0589 0x18643e38621149e 0xc5c18a819f0f8a 0x1a026f8cdf10526) (w 0x37c445e4dff89fa 0x380e28086809c03 0x1f02700ce010f7d 0x381e3e28e05851e))) (q (q (w 0x3804704ca4f120d 0x37c418b8315033e 0x193c18f82f49be3 0x14c02b89b29c03) (w 0x383632686769c17 0x30aa707c1a50589 0x14044084e1183c6 0x168c2134e1389fa)) (q (w 0x26ba70ac5c70b96 0x224a70bc34d04ce 0x26ba395c1df0e56 0x267270bce17065a) (w 0xe6c418499d83be 0x18a44194e199026 0x186430f87e49c37 0x4843cb47e58f8e))))) (q (q (q (q (w 0x387e194834e9c3b 0x388611188c507b9 0x1f1a711c8df0441 0x389e3e28e258c32) (w 0x38a627e843f08e9 0x2172715c38b10b9 0xeb45284e2d8712 0x17c429d80cb0012)) (q (w 0x11744ef8daf10ba 0x38a44d98e2b06be 0x13f432984af13d2 0x8441184daf887e) (w 0x38c612283469c5f 0x154a719c3d50b65 0x222a9c537038a 0xabc0ce8d1119be))) (q (q (w 0xab415f82c1003e 0x17f436787469a23 0xe22fec2a30506 0x211a04ec391013a) (w 0xf7c1ee83630736 0x23643b388068d9f 0x23662c68d308e8f 0x67c5bc8d9f057d)) (q (w 0x19fc1a68d9904b2 0x38de12f83509c6b 0xd4271cc2930be1 0x234c24a4e3b84ca) (w 0x38f60d98d1291a7 0x186c17f82d50d71 0x2d217fc6190c3e 0x56271fc21b042a)))) (q (q (q (w 0xb6c5724e41896e 0x95412d819e95cb 0x131426086f09c87 0x391e1d885889c8b) (w 0x882242c485143d 0x3cc1624a1f8da6 0x24725c1b71c93 0x393e2e78b209c9b)) (q (w 0x17e62fc85fb19a1 0x1c9a668c1b514b1 0x340d141cd839a 0x143a728c2210446) (w 0x100620085b7070a 0xe722dbc63d0a11 0x12ec26284c107f2 0x13060f78dcc873b))) (q (q (w 0x26c44da84010739 0x1b943aa8959116e 0x16341a386e10dc6 0x10060948008873b) (w 0x18f634486b51ca1 0x8ca344c24d0de9 0x12ec28646b583e6 0x373604382328deb)) (q (w 0x2602729cc75197d 0x18ec6a14e558112 0x19944b8875b1caf 0x18d43198b029cb3) (w 0x6a45d54b039cb2 0x165635585949757 0x1aae453820f12d5 0x39662cc83a50b09)))))) (q (q (q (q (q (w 0x396e27d84130a45 0x39762fa8a910891 0x2b0621885f71581 0x2a9a72fca9d0839) (w 0x309a553c7550e0a 0x100c4bf4d199a32 0x1bd620186f49cc3 0xd7a731ccfb0a45)) (q (w 0x27ec20d8421153a 0x399e154891a9ccb 0x169433c8af10d19 0xe4c1c885ca9cd3) (w 0x39b609e851a9cd7 0x3332737c4f7095d 0x17fc33b4ccd8abe 0xadc1714e718c92))) (q (q (w 0x1c643738695068a 0x28cc2e44e739a2a 0x15462a886829467 0xb82341c55d125d) (w 0x21b436882210576 0xadc15c8a1e8577 0xc1415d86df1132 0xaee32884568573)) (q (w 0x22c222bc58d0b71 0x12ec332489989f6 0x137c09e85229163 0x350e6a1872e943f) (w 0x1722069c0d30531 0x14ac65f4e758b2e 0x39e613185c89cef 0x39ee10482150b09)))) (q (q (q (w 0x1634366839d0ae5 0xd1c36f875f03be 0x2d0a1cec305048a 0x169e2e485cb0b4e) (w 0x169c366c41b1a11 0x34260ef82e09687 0x1bbc0ca82a30e6a 0x199c33283c108aa)) (q (w 0x1b841c086d10eaa 0xd1c1028b770dbe 0xa821e0c4bb060a 0xa8617282e1017a) (w 0x340222ac0670169 0x6cc62a82bf15aa 0x190c1568d0c96ef 0x126422c8aa09a03))) (q (q (w 0xa2430385f10582 0x2a8656a8d028933 0x340e56a81fd0461 0x22415c6191055) (w 0x10842e54e7d81de 0x18e42dc4e7f8aae 0x26961cd89a49d03 0x147a741c1a51641)) (q (w 0x14473d4e858306 0x15541308a4c9d0f 0x90c03b82229d13 0x2162745c80d103e) (w 0x45a746c61d0c46 0x2dc40ad4e8f802a 0x3a460d88aa096e3 0x142a58dc1ef1635))))) (q (q (q (q (w 0x82c19e4e939932 0x19fc19ec2f505f6 0x3a5e6de80089d2b 0x3a6610c820f05ed) (w 0x172a74dc24312f1 0x112c2594e9d8ac2 0xb2c12583488897 0xb2e35683128497)) (q (w 0x189c3118e4d1091 0x1ab604389a08627 0x19fc17b804902b5 0x246de83129343) (w 0x39364ab812d0627 0x37ba74fc2931a45 0xbd415f831d0642 0x2bf433f8e4d1d3e))) (q (q (w 0x18044a44e4d9202 0x1612750c643022e 0x178c32145a18b42 0x86410888a69d47) (w 0x2a9c12287569d4b 0x2a7c14987af0f86 0x14c3df87c5128a 0x1eec09c86270c46)) (q (w 0x47433f84ff0106 0xc4a3abc7970622 0x33b43ab8503026a 0x255c0af8465031e) (w 0x1d5e31187a88627 0x348c1498b7d1d29 0x9a45a143138626 0x2bf418987c88f53)))) (q (q (q (w 0x1682189c9011c9a 0xc4c3da45a183d6 0x393604482368627 0x1512189c3130f79) (w 0x1eda753ca5b0bc2 0x15543f14ea989fe 0xe4c01c4eab8fbe 0x1db41fc87769d5b)) (q (w 0x8244eb47779306 0xb124c1c67f1726 0x3cc49049d783a6 0x3a7c16082f505e6) (w 0x2bf44ab867f1be2 0x155475343138626 0x243633f890c9d4f 0xbd2757c55d0a91))) (q (q (w 0x3ac633f814f0292 0x190a759c45d1b95 0xfec4084eb58d4a 0x2046285850f0976) (w 0x172a75bc56506bd 0x3ae620a856104de 0x78c75dc2550465 0x28de6ab8a369d7b)) (q (w 0x1e0275fc07d0465 0x1e12084c2cf0212 0x8d2167c2cf05a2 0xa6a168c25b034a) (w 0x4a40a48b5b1ce2 0x16740374781864a 0x1c06e81fb02b6 0x39c433c829b041e)))))))) (q (q (q (q (q (q (q (w 0x32c08b406f8cfe 0x2424305829b1292 0x67c5f180330c86 0xcc08b4b5b97c6) (w 0x3b0e07681169d83 0x3b16543890d0011 0x2432763ce9f15f9 0x74c0048b319662)) (q (w 0xafc5438be30c8e 0xc4c57e89571d8e 0xd7c2d186789d8f 0x182c2af85a38d1a) (w 0x3b2633f86430c8e 0x3b2e2808ec70f71 0x365633f83231b29 0x344618f8d111b89))) (q (q (w 0x24026e2c0f31cf9 0x39f628087b91d96 0x258a037c06f05e9 0x258e33f819d041e) (w 0x19fc179890d03f5 0x684635871883f7 0x90c03b897898d7 0x19fc1918d909d97)) (q (w 0x15c2bb83b69d9b 0x39c433c89a90966 0x136c19281311c1a 0x291a1dbc67f180a) (w 0x24243e24577848a 0x1612523c6231353 0x271c2de4c058762 0xd1c37189591c1b)))) (q (q (q (w 0x3012767c24507f2 0xd6c7614c058cfe 0x2db43e24ec39c2a 0x3b1e76389009da3) (w 0x19fc17b81f517a5 0x12ec1cd849097a7 0x1fa43ed87e10923 0x20cc24888469da7)) (q (w 0x1edc7698629109a 0x159c2d383f30f7a 0xbcc2a5820903d6 0x116c30a85e30bbe) (w 0x5400b84770862 0x19fc08b83930072 0x190c3238199033a 0x51c28188610a06))) (q (q (w 0x4c4190812d0252 0x51e08e815f031e 0xd40538b430acd 0x30ac14d8ea10c02) (w 0x6640ce867f05e6 0xdea248c64302ea 0x2a2c0498477146e 0x8241068139000a)) (q (w 0x5d433f849100a6 0x91455240938c8e 0x1fec3ce88190622 0x1c5468a4491903e) (w 0x32342de48478aee 0xfe468a871312b2 0x1edc545c7c3109b 0x15340af80930aaa))))) (q (q (q (q (w 0x3b2049c7af0c8e 0xd6c01a81170186 0x30c23080ec9687 0x20642c684909d43) (w 0x2a2c248c81f102e 0x86408b80a90b92 0x1ebc0af80930422 0x190c75086470a9a)) (q (w 0x3452049c19d02ea 0x1f0c5eac3f917aa 0x159c2488a370472 0x18040dc87a90a9a) (w 0x6743d7829b0bc2 0x282a0dcc6430332 0x1eec3e088cf0736 0x143438787c90f6e))) (q (q (w 0x243410880b307e6 0x4e402f804d0372 0x3d4078810f08de 0x5d408e815f0126) (w 0x17842c4405f8c8e 0xbcc6158da30536 0x14ec23b40938cfe 0x2a405385c90ace)) (q (w 0x6640ce8b43022e 0x4e406880f102ea 0x256c10c80550b02 0x3a8433f81eb0126) (w 0x1ef2049c19d02ea 0x191c321809300be 0x51c0ba85030f42 0x13f43dc405f9cfa)))) (q (q (q (w 0x17e763805f0127 0x2ce42b84bb1069 0x22dc39c850d0b7a 0x1d1c11186c310da) (w 0x1dc20a3c7af0eee 0x1ffa14dc77b0976 0xa6c1218e8b0976 0x23c438782230a1a)) (q (w 0x11da248c6ff1252 0x178c2488b1f150a 0xfcc213835d0c2a 0x1edc0a3855f0b92) (w 0x140c3d781dd1912 0x155441f41478a9a 0x18a4710883b1ada 0x1dcc41e82431c32))) (q (q (w 0x51c40088130fba 0x77464486470c86 0x83c0f580930f5e 0xbdc17a820903d2) (w 0x39f40af867f0642 0x63c02f819d1d8e 0x12461228bd4828f 0x3a623bdc4611291)) (q (w 0x11bc0dc47dd8cfe 0x45c53b80f501e2 0x2a405280a10836 0x9a42aa85c91a36) (w 0x57c33f87b71516 0x1dec323854d0f5e 0x1e843de81750c86 0x1f7404981750a06)))))) (q (q (q (q (q (w 0x17c0a381751d2a 0x17e0ce8ec71cfa 0x29668a88b91115 0x15342488b7f0f85) (w 0x191c64c87af0f6e 0x34d4404414782be 0x1f5431486251006 0x17c73e8643028e)) (q (w 0x17e3de8ec70126 0x1f041fc824512fd 0x1f1454f828f0f86 0xc4431486250f7e) (w 0x51e3e487b10f2e 0x241a0dcc3111605 0x704165405f80be 0x88c11282a50402))) (q (q (w 0x1b9c4788961068e 0xfec121850d0e32 0x80416547dd8ed2 0x92c1a382230592) (w 0x1c6437388f112c2 0x1d941fd82430a1a 0x322432f82dd0fba 0xbda100c7b50f5e)) (q (w 0x1be192867f00de 0x67c2ce8eb70c8d 0x1bc3c08d9503f6 0x12dc33b86790c16) (w 0x50419287b70402 0x57c33f8be3031e 0x1ef4483805f1cfa 0x8064b18d9480df)))) (q (q (q (w 0x67c07880c31d81 0x2d6c48682f50272 0x92e5f184fd0cfe 0x124425b82010cf1) (w 0x19fc32389090a9a 0x172420d84ec8403 0x2e442d282690c16 0x1ed2164c67f1d9a)) (q (w 0x92c16487c30402 0x3b3c3da420189fa 0x67c32385610f86 0x1edc10082fd0646) (w 0x5d40af87b917c6 0x130c37842018f7a 0x804483424b898e 0x39f43d7805f00de))) (q (q (w 0x3a3c0dd405f9d8e 0xb140e98b5f01c6 0x1432037c64701ee 0x1bc6e54201896e) (w 0x1ee46c6818f0c86 0x140a164c05f1d8e 0x68448842cb876e 0x255c165818e876f)) (q (w 0x14fc76485668597 0xc942268477113e 0xa4c16281d300de 0x363407b8647031e) (w 0x39f416482cb09fa 0x1ee2164c05f12ae 0x113423b42cb9d8e 0xa40dd8b5f0a7e))))) (q (q (q (q (w 0xb140e9877b022e 0x3dc32382930c86 0x5d416584fd1b1a 0xb2602f89570592) (w 0x1f02113c1a1044d 0xa4c6c6441b996e 0x130e30c87c48923 0xb2c16487c70922)) (q (w 0x2ec4d7405f80be 0x19fc12282c98f86 0x92e347824a8597 0x1f02248c05f0f65) (w 0x2e0c14787c3073a 0x189c31187bf0f8a 0x291c27f87c91932 0x381c3df44c782be))) (q (q (w 0x25e4313862303be 0x57c3e48c89060a 0x2e0c3df4781916a 0x132476787c30c4e) (w 0x251c3cb87b70f92 0x1e060af878102ea 0x1e023eec3331b21 0x1ee424884c7148e)) (q (w 0x2c82248c7bd0f5e 0x124448144c7835a 0x2a1c5ce86468923 0x12443da4781857e) (w 0x39d45788c4a8923 0x1ffe33f85970b0a 0x200e11281a10589 0x1dec5ce8029022d)))) (q (q (q (w 0x215e29f837a9013 0x22d63cc861f0f55 0x215a488c6251351 0xa7423b8005113e) (w 0x363448481d3115e 0x3dc16286470c86 0x1f245f189110f62 0x14043db83fb040a)) (q (w 0x1ebc12184fd0f76 0x1a6400548578f66 0x1aa434e88c3116e 0xa9416c83010d86) (w 0x90c4b083471006 0xb6644a841a8017 0x3dc00586df10da 0x215c3e3861f0f62))) (q (q (w 0x41c3b28c890486 0x14043db87bd02be 0x124402f87b30f5e 0x51c73982c88017) (w 0xc0c70e867f0f62 0xb263dd8797097a 0x363416288090f85 0x3dc76786470c86)) (q (w 0x14043db84fd0592 0x1b5a164c7970606 0x363413f82e31cae 0xb9465b88de8d33) (w 0x1a641a286df0da2 0x12f416487c7120e 0x5d43cb8e1d0606 0x1ef43d987bb0016))))))) (q (q (q (q (q (q (w 0x13f402f87af02be 0x1152005c7b50922 0xa340fd405f84d2 0x11560f482f68593) (w 0x2932248c67f0646 0x19fc5b0469996f2 0x1aa603381588d3b 0x200e00180050271)) (q (w 0x20260cf8b791c01 0x115633f832108a9 0x172242bc2ad033d 0x46a44fcaf11896) (w 0x1409f48c38ef6 0x105402f49118006 0x1aa619986a880bf 0xdba4b1c0390235))) (q (q (w 0x55251bc3d7183e 0x46226ac4d501c6 0x21ac1c98a4d057a 0x191c321860b06be) (w 0x19fc2748c7a950b 0x74c5904a8b8666 0x67c58fc6471212 0x2d6e4848b209687)) (q (w 0x11da5afc1d10589 0x22bc0e9801518fe 0x363432182c50232 0x36325b0c0f70c8e) (w 0x3bc72e4c2b8512 0x2c263dc67f0582 0x14ac6f44c7f80ba 0x36466e586429a6b)))) (q (q (q (w 0x1bc3218dcb1b19 0x37a600a8b9c80df 0x562700c0f716d1 0x1a8c0934a37946e) (w 0x1e9205fc0bf0d0e 0x305a093c79d0736 0xa4c3e246878cfe 0x1ee43118ec50d47)) (q (w 0x20b23d2c9570f3b 0x14b2415ce8d1056 0x1e943d9482d956a 0xfe452a47a591de) (w 0x2dfc2fb87c30b1a 0x1edc32386430a9a 0x2e2c3e14ab58a02 0x241a60bc54d16fe))) (q (q (w 0x13f464c87c9156a 0x211c3468ca69c33 0x162c25b87c30ab6 0x2f8c0cf8b910c7e) (w 0x293c2ff8ce11ce2 0x189448387bf0f8a 0x19fc3e08e190c52 0x2e463d885010f6e)) (q (w 0x327e3148625193d 0x36325c8c7b11722 0x1bc32181150ef6 0xa4c160406f81ee) (w 0x186472bc7c51c33 0x1be0378e738f8e 0x67a73ec0f70f66 0x1dec0e88a851516))))) (q (q (q (q (w 0x4546c68119058a 0x2a1607b8be30c86 0x3dc3d98e7d1ce6 0x39f665b87c69ce7) (w 0x1ebc3d28e731721 0x166453647a58016 0x205c2c6881894db 0x23de47b882e9723)) (q (w 0x5ac25e8dd3028d 0x1efc5278bfb0f2e 0x1edc3dd89070c52 0x140427e87b30f62) (w 0x51e3d287af11de 0x2a92037c0f700dd 0x2a7c3e182450b1a 0x2fec3cb8ced02d6))) (q (q (w 0xa3c59687c1035a 0x189c31187bf0f8a 0xbf43dc87c91206 0x1d5e3ab879e82d7) (w 0x1be3d7806f02d5 0x188c3df86830f89 0x1ee4481819f0c4e 0x1a0e6fa87c682d7)) (q (w 0x5ac07b8a8516f6 0x2c037831f0646 0x1be3d981470f4a 0x5520a3c1d10e99) (w 0x220b5c335042e 0x82c6b4474d80ba 0x17ba3cfc67f0b02 0x34e33f85ed01a6)))) (q (q (q (w 0x1efc3d2cb490f85 0x189c3d782451206 0x180c52d4a858f72 0x35a6484890297f7) (w 0x240c6e9cd250c8d 0xe7428389b49ce7 0x1d7473987c31362 0x1f241828bdf0e86)) (q (w 0xa3c3e081df1ad2 0x2a1447787bf0f8a 0x1ebc3dc86270c46 0x1ca42de450780de) (w 0x149c2a683f90aea 0x296c069863f0f86 0xb2e2ff82cb17c6 0x90c3e18e650ec9))) (q (q (w 0x1f2415c8239048a 0x1f140ef839b0596 0x18a431287c10f7e 0xb743d88907193e) (w 0x13f43dd85010f6e 0x2ec700819e8573 0x91412187c30eca 0x2ec0cf42cb8cfe)) (q (w 0x3dc33f82c5035a 0x2a163e287bf1856 0xb9c2de81230aa1 0x1b0443688d50e72) (w 0x6b40cf822103fe 0x3634162827f0342 0x1ec61581df01ee 0x1f0c1fc8e2100f2)))))) (q (q (q (q (q (w 0x1efc16582ff150a 0x1f041cd81df0c36 0x1edc27e87bb196e 0x18643e28c2b0a02) (w 0x199203cc2b90f8e 0x266c3a985750bf2 0xb82165c6d50da2 0x8ec11f82cb1566)) (q (w 0x1992165c30503be 0x1ae431a8bdf0eba 0x1f2464c83050596 0x1f040ef839b00f2) (w 0x1f1c65b86190c36 0xae415a80f716c2 0x140427e87b70f76 0x1ebc03782dd0a0e))) (q (q (w 0xf1433c400b8016 0x1be33f879f0afe 0x160203ccb5f0231 0x2c3de42b98432) (w 0x19fc0378a768017 0xb2e301864080df 0x1902005c00b0f69 0x126c33c42e78bc2)) (q (w 0x141e33f857f0f3e 0x67a2a8c58d14a9 0x8642e34635969e 0x1be283806e8dab) (w 0x25d2283c4650a05 0x18843ef479f83ae 0x33e43e047df8c4a 0x1edc64787be950b)))) (q (q (q (w 0x2d7e1fd8764969f 0x2d863dc84fd0f75 0x20ee42086211075 0x20de41b861f0fb5) (w 0x1b24647c909120d 0x6741948ce69ad3 0x99c1648a8e9ccb 0x377e6ef87c28593)) (q (w 0x17ba739cbfb033d 0x3a2e33f82a9055e 0x1f02746c46b0229 0x3a3e4788895912a) (w 0x191a555c5551555 0x84469f8935926a 0x3a56005834f06a6 0x28e05580a307ad))) (q (q (w 0x1b2474a8b7d0675 0x2c1a783530422 0x77c4274e959ad2 0x3a544834e998fea) (w 0x1f0455a87c89d2b 0x241c47784fd0f42 0x35a40058e9502ee 0xd3418a82c8956b)) (q (w 0x32046c942c9862a 0x1fa430f885a9b27 0x2a3c6c989068fd3 0x35a4364800b0592) (w 0xc541a742c9956a 0x2c6f8834e9d2b 0x305c3e44ea1956a 0x1c4c4ac87b70f82))))) (q (q (q (q (w 0x13f432387a10a1a 0xc4c3bb89070f72 0x3a840af81770302 0x2c6b48ab50592) (w 0x35b403b88888593 0x1ef255ac8130ee6 0x387c0cf42c98592 0x77c36988929d43)) (q (w 0x24bc64487c111fe 0xafc59080f704fe 0x28840eb81cf058a 0x387c17e823917c2) (w 0x3632369c34f06a6 0x20ac587c0f7161e 0x74c0e88e1506b6 0x1b4c0c08e171642))) (q (q (w 0xca40cf8a2d0f5e 0xb24005834d065a 0x156408781da97c3 0x3b0a70ac1ad15f2) (w 0xb1414a81d303a2 0x2f8442f80f71b1a 0x385451681811c2e 0xd341968329033e)) (q (w 0xb2400587af0da6 0x181c24c867697c3 0x2224cc67f1056 0x13b402c845914c6) (w 0x19d41e880710766 0xb1414382ad0cee 0x13f407b8d8d0276 0x12640cf40718cfe)))) (q (q (q (w 0x1264038819e8933 0xd2c133826d03f2 0x23c5168e1717c2 0x1ebc16486d30302) (w 0x2d0c48140718016 0xb24005832d0652 0x1c640ef89ac83f3 0x31457a829c8933)) (q (w 0x7442968117161e 0x3634162819f035a 0xb2451681f901ee 0x7e60058329065a) (w 0x26b60cd819d04ed 0x339c13b85ff15e5 0x2c82516c9ad0cfe 0x19e467084b7076e))) (q (q (w 0x1ebc33f8a2d042a 0xd3448189ad0472 0x3224038877703f2 0x2c369815f0302) (w 0x19e21dbc7af0592 0x85445b82018402 0x73c11282770d86 0xedc07b82c50342)) (q (w 0x1ddc644815f0cfe 0x1ebc369818100e2 0xb240fc834d0472 0x60459b40718016) (w 0xb146f4811683f3 0xd744a48d2501ee 0x17242e38af1084e 0x3204154819f0432)))))))))) (q (q (q (q (q (w 0xd4c0bb834d0f02 0x1c400582c903f2 0x24ec29e8e8a876f 0x171a369c96b033e) (w 0x385436982191a4a 0x2c3a369c85f1056 0x392c213803906ba 0x8644a685c915e2)) (q (w 0x3634154833b0332 0x5dc03883b70da6 0xb240fc8353069a 0x30e43b243b78016) (w 0x28b615686428da7 0x30ac71347818f02 0x9b40cf87811206 0x2c16483b704ce))) (q (q (w 0xfe44da87c8876f 0x2f7c3a187b70f86 0x8e43e087b303be 0x6041a7835305fa) (w 0x1c400582c90f5e 0x22243e14781876e 0x377c531c7b30f92 0x1e043e08c890eee)) (q (w 0x1c63d78071076e 0x99c547828503f5 0x20aa0fdc31b1a3e 0x2fe40e982c501ee) (w 0x25ac18a8d93033e 0xede33f8b93069a 0xedc133826d1b61 0x2c164867f03f6)))) (q (q (q (w 0x12446f541fb80e2 0x19fc0798a7f026a 0xede4ab831b1d8a 0x3b141db82931b8d) (w 0x347c18d89570cfe 0x1f0a1dbc0f70a06 0x2adc25b87b71a2a 0x2de43618215116e)) (q (w 0xb140d081cf044a 0x26b464483b70582 0xd3c11c815f0302 0xb243d7831b1a3e) (w 0xede0fd80710016 0x1c2248cdf10699 0x1f223c0c00b1be2 0x22dc2868ab799da))) (q (q (w 0xb140d082250d86 0x1e041a78313167e 0x322436984910472 0x7ec1db89990eee) (w 0xb243d780711456 0x1f0a038c7bd0016 0x177c25941fb87f2 0x7dc39e89a300a6)) (q (w 0x15f410584d7084e 0x1ffc73a834d15e2 0x165c0378e170cfe 0xb265af850c80df) (w 0x19fc2cd889f12b5 0x109e36c85c8876f 0x1c42becc9f0f61 0x19d41e2887a8db3))))) (q (q (q (q (w 0x1ffe18b834e8f03 0xaa43a783b7033d 0x21ee295882a876f 0x227e3dc828f1a45) (w 0xedc6c68999949a 0x2c03886d903f2 0x293444f807083f3 0x84436c819f0552)) (q (w 0x3634154819e876f 0xede36c8211076e 0x2cca4d1c2a91331 0x1f243e183dd1256) (w 0x24ae0c087770f6e 0x268c0cf895b072e 0x60464481f90cfe 0x2ec43d783b706a6))) (q (q (w 0x1ef400580710db2 0x604644892a9347 0xcb41cb892b8f7a 0x3634154819f12b6) (w 0x7e41db83531346 0x1c436c87af0cfe 0x215c33a41f98016 0x1eca1dbc67f0b2e)) (q (w 0x1f2428687630e92 0x1b0c46a88b70f76 0x1ef464482250d82 0x99c1db46c38f42) (w 0x39ec3c08678876f 0x1b0c1db8277042a 0x3634162827f0342 0x1ebc33f850301ee)))) (w 0x6040af89fd00e2 0x7e41a68239069e 0x1dbc00b0db2 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,220453289410566),(5,1008928924963815577),(7,1472716112021020682),(19,123709488152726),(27,954875282531164297),(29,515043509127709532471063355532),(47,72845418363038630533013646),(55,2821372338866451800203622606167237450221863056),(56,8634085155421973495961),(60,824251651280019606),(65,113809252556943),(71,113261375783055),(72,117659959230615),(73,14967070806),(78,941344690694856838),(81,71334740848004539675189385),(82,279803768724178326555694850080),(89,9298239996914467348573),(93,139105000104109),(95,3062420740409147867142),(105,73753441132048326315131060),(107,8458230324886023307713366859161626),(108,703177750965524787600633831443),(109,11621863147636018077725),(111,64383048328715367900954771),(128,1058466322915647686),(129,1139516821147566234),(132,1116992773347090489),(147,8634004053787322966044),(153,120409073868934),(155,914332989407846546),(157,119859250954395),(158,123709286916303),(161,12987016787981637378080),(162,9224430485583491883162),(163,126455515504777),(180,1126010970202021994),(181,41875144472763757057525538908229812372),(203,222104838832168),(211,792729753027223687),(220,37783396411922745173213213),(229,9335178530960275210428),(230,36271648864101102483046444),(252,67708074074121547009032345),(253,131947905556559),(256,871586261439433328551722090528),(258,309514329630138468605683433504),(275,1360178899841269774),(288,13577348635934796931113),(293,29319882544340230889340957),(294,1842034374364004401),(296,33851841631294956146851856),(316,1080969475564880016),(317,16712007797),(327,16309379303),(333,9298140877039728304144),(336,6368958884011645846577117779017768),(339,1139543210836074669),(348,9224430507024706805930),(349,1094503917571096746),(356,12987156399570354298912),(357,136905507012789),(359,1116998270905163831),(360,824254950418817166),(364,11142671185716892270606),(367,109411771653769707727052827),(371,1121529913449144499),(383,36573953939340721308172335),(393,76170591781472191932211287),(411,1135012671898730652),(412,4969668254878025504528283556118557),(414,623997344747949569275357003930),(427,220457719136328),(434,1982567),(439,981896331680506002),(441,999917328668999815),(451,139104932921458),(462,309519165923789298674753200160),(464,1900664),(475,554664543258002138658160050329),(480,170161124192878028174679940175939580059680),(493,12322906976431257542726),(512,842259452384067718),(518,1121528814205788361),(519,116562259992721),(525,991338),(526,132506252378321),(531,126039408962314107372666940),(533,1080987069898670224),(534,8265100726655300206736),(535,1080987070167130256),(537,34457559077345613054541842),(549,5071201630390932446635635437158546),(554,8228090125123071459467),(555,13577366650333239771184),(569,8191322758108935299219),(576,1008923974476701785),(578,12987052816778052313120),(584,12953542832),(588,13023883234188380749871),(592,619036820284448719183235219611),(602,9224358440635784052890),(608,9224214307853374431371),(609,1982585),(611,8929264565456209346729),(617,1139544312226996437),(618,66196547657538609962229900),(619,139103053766856),(624,139103322218696),(631,1135030266232520860),(632,12987016787981636993041),(643,1008928926708908119),(648,2535581007247682056356713288040480),(680,37783212016547851070570576),(681,1621361843598065703),(692,9150670557827942711496),(696,13356005721448725102634),(699,111225344855148633803726895),(700,9261287961978067312778),(702,1925302),(712,14020088509751536353357),(714,33853944816841031007174696),(720,9224430495480707244205),(721,76473782548146221928120477),(723,9187564032779745624237),(731,7708187196958688130282974519984208),(742,1491059),(744,4612203982417885093917),(746,940939013525403965817992208413),(764,37783396502000237560561704),(766,36272091640008663909163026),(772,8966135550450710519986),(776,75567014414489848808702132),(790,14462787848422581518390),(794,9335110968169301704872),(798,6125540256393235927987932551790632),(823,75869282762882203075977389),(833,2031846),(834,216055242899462),(835,71032730835103358228185226),(836,1472739204919623729),(837,222652312666118),(838,139103053611165),(839,224853617901608),(840,3023169),(841,62262631504483561375055886),(842,3547451),(843,37782916774058281973399612),(844,8486344547653704319144),(845,3318029),(846,8228090130622240235674),(847,3547409),(848,9298028310144358809756),(849,102816619585650),(850,134706416558269),(851,3547421),(852,76472675437228434505547921),(853,623997044324487282614945054891),(854,932341341543014539),(855,14757935753601934344246),(856,195166803951656),(857,8228094636420488282251),(858,1058442681200525451),(860,18943669410322057190275958781503733807),(861,3350823),(862,3350827),(863,1445681871819456550),(866,34155991687194967395319822),(867,118211460325511),(868,1982646),(870,132505379938449),(871,827014676888993628745944915982),(872,3383611),(873,85771571437601),(874,1085495066230128813),(876,8265145761000695644313),(877,106115489980585),(878,68010231737543660301041803),(883,3547457),(884,1085491220154384596),(885,1013431426891784399),(886,3219811),(887,36272091640008665385730100),(888,224306009833544),(889,123709488251030),(890,106390084321065885076029457),(891,132506252443855),(892,1661872248267030542),(894,67103057766500568564629638),(896,827042477460455760500823244872),(897,73752592532275843088703636),(898,3416411),(900,3514715),(902,1013431975909368011),(906,3023201),(907,41543283761114278759935602358188392587),(909,41709275021118209269789085709320650886),(910,1139547611231699122),(913,2957607),(914,36271648864107700828045351),(915,36271648864101102147436584),(916,3023211),(917,32644945066125572801159182),(918,32342381650910976496230442),(921,1085494518957662409),(922,33853944816845430664527916),(923,2842959),(926,1139544862318485724),(927,73448995856160252103032966),(930,72544146395566073112510632),(931,8855301942176215605295),(932,11585118278274758623261),(933,1418702609883955260),(934,707145415577936006),(935,103915929870504),(936,11806208973589243494429),(938,3416445),(939,133055269535772),(943,3383659),(947,864786795631353905),(949,74962293182682366792278184),(955,1080977169931051089),(957,134702188167317),(958,9150287705671201398812),(967,8634085116382599127127),(969,1117015867252736089),(973,7084252354570109820987),(974,8228211730561361174674),(975,128105185681579),(976,1135030266030686301),(977,76170628670473784838586524),(978,16711999600),(980,1121528812594897041),(997,70730351783723065471516810),(998,8264925050529462878257),(1000,1080959577744744497),(1004,16644751542),(1006,9335178533709792256157),(1007,15436529779),(1010,16644980918),(1012,138555109589116),(1023,106115422855328),(1025,119857237680263),(1028,9334894775044209442970),(1029,1013428127551529110),(1032,871575681714698272472981307409),(1042,15436791990),(1045,16644980950),(1046,8634098644228005576842),(1051,136354073067610),(1053,133056343834720),(1057,1094498968963571890),(1059,279807093454708262015361998880),(1062,475403131077349805913727688736),(1067,134702188298408),(1070,133605361377478),(1071,16644882646),(1072,968358042658816138),(1073,1117024664621293736),(1074,9150666047626010296409),(1075,783720353071489158),(1076,106114617516192),(1077,16711999689),(1078,3383599),(1079,83022926962826),(1080,2892091),(1081,131951059804241),(1082,1094475326778589318),(1083,1121524415823773900),(1084,16980582613),(1085,1117021915708154070),(1086,71334740879533037279838348),(1087,954876934080757899),(1088,75566534713545298776735883),(1089,1126003273486254123),(1090,100617059221639),(1091,100617059246215),(1092,309519165923712734181814820878),(1093,11806425149669892284448),(1094,12987016787981636935697),(1095,4868362675143939162794154221756555),(1096,16644882614),(1097,11142315338119512449038),(1098,11142887365099632590862),(1099,1094477525801844870),(1100,132506252337312),(1101,14020088512500382261301),(1102,999917328803635350),(1103,15772475606),(1104,8892366588004559020166),(1105,1139548161054187691),(1106,19647258443765338347929626),(1107,1121528814205984944),(1108,123709756276893),(1109,1044962122311065775),(1110,37782916796570231252451357),(1111,134704335896755),(1112,14020088509750865256508),(1113,4726370957172189611122971573862534),(1114,136351656935452),(1115,3514721),(1116,2892097),(1117,1445708812874547232),(1118,1491047),(1119,132504104542368),(1120,1085491220154228896),(1121,9039710828422380069000),(1122,2744623),(1123,3121473),(1124,37783211921949165393018909),(1125,120407060603014),(1126,102814874558598),(1127,3383643),(1128,2892123),(1129,27808651491857247890653210),(1130,3416379),(1131,3121499),(1132,109412398870107956040917039),(1133,139103322103968),(1134,1040449725382910154),(1135,128646820257835),(1136,1040432131049119914),(1137,29319845722916825407553568),(1138,16712098005),(1139,1080981022584717456),(1140,106115020251296),(1141,136353267761230),(1142,117660630564928),(1143,1753270),(1144,3547439),(1145,792729753295634571),(1146,869298093920985248),(1147,138552827887740),(1148,1040432131183337622),(1149,136905506521255),(1150,106114953126063),(1151,136353804664890),(1152,2031703),(1153,2031830),(1154,2031671),(1155,2031798),(1156,16980582643),(1157,1126006022265520301),(1158,1004406083547447435),(1159,1589797059895279630),(1160,119859250946183),(1161,999919528229126291),(1162,1062978718233223343),(1163,136352328237120),(1164,136354475720800),(1165,132504104698031),(1166,986402131471908998),(1167,72543851211630997631778960),(1168,94018647244934),(1169,1094504467595583658),(1170,16980361435),(1171,16779059407),(1172,3383631),(1173,5111761499046524755627510059319343),(1174,8523395679382549422222),(1175,139104933011688),(1176,1504315530608689166),(1177,9187528005075795230806),(1178,136901278703788),(1179,136904298733721),(1180,1085473625686253728),(1181,103916131229862),(1182,1085489020191482032),(1183,8523265060698026549423),(1184,9224362949183415115915),(1185,1044962120432017583),(1186,1040432130981970062),(1187,1134992872366907451),(1188,116560246309013),(1189,999917329071653011),(1190,9150670557827942449320),(1191,1130538209128112274),(1192,869295345141883022),(1193,16242229462),(1194,9224241334399477915818),(1195,102816619372691),(1196,3481969),(1197,1126029113016426669),(1198,1135039063399211180),(1199,309519165923766777377276010522),(1200,11806208971939372072977),(1201,60452489807400288096747654),(1202,136355750830259),(1203,6494024117452704669832),(1204,1135037413930442924),(1205,9298244509318241452204),(1206,623996742093032377854448730280),(1207,8191340775257230852246),(1208,37783211921949166198521888),(1209,932325396946477190),(1210,98967926169768),(1211,75566497644411818020651146),(1212,19647258394225192691040270),(1213,69521425946094037854437510),(1214,106389936675052951844421657),(1215,37783101309053563100954672),(1216,8633913992245169733770),(1217,1004408832326475930),(1218,76169447916702588443394204),(1219,9298244486775166017692),(1220,131949784834155),(1221,132505379938511),(1222,3121467),(1223,14020088509751603503133),(1224,1126029114626760843),(1225,8670969634171181908110),(1226,72846488503903778604712080),(1227,1126029114626662539),(1228,8670933585581007290536),(1229,3481963),(1230,32644945066126123295170586),(1231,103915594293390),(1232,552187755378176438376726691979),(1234,109411771653779054783848495),(1235,3416427),(1236,16980582514),(1237,1139548159443697773),(1238,1080963428250927248),(1239,139104932995244),(1240,14020088508102268911676),(1241,1094495120404332698),(1242,13577366650333239574576),(1243,1040449725315760270),(1244,968390482010407111),(1245,123709890977992),(1246,1085485721589465289),(1247,8855301946026721869968),(1248,968389382498336903),(1249,121510196502728),(1250,106696890622551815101317200),(1251,2039913),(1252,16711557289),(1253,1085491219147604166),(1254,136355885326525),(1255,8302034750498369962134),(1256,1094477526070509718),(1257,123709957972128),(1258,9224466514380846350490),(1259,128105386942614),(1260,12953428128),(1261,8191286722711960797323),(1262,13577348635934797078569),(1263,1126033512673812693),(1264,9335146994218279608473),(1265,12986944727638752886809),(1266,136905573867689),(1267,118209782145162),(1268,9224371956382669840538),(1269,1094498968359362743),(1270,100617461874835),(1271,127007620407462),(1272,619040749994482874311962640588),(1273,8855450587356829696157),(1274,1135037413930541228),(1275,1085497268139204788),(1276,13356005721448725102666),(1277,1121528813870252208),(1278,106115489833113),(1279,9298244509318241820880),(1280,1130532713315066002),(1281,1126034609567867050),(1282,16309272763),(1283,1126034062429536370),(1284,1040449725517127830),(1285,12765709902292852490266),(1286,999913480378343563),(1287,29319845736440270149648410),(1288,9224471048769685119159),(1289,134702456807590),(1290,1085497818096238760),(1291,13577312604388730871887),(1292,61057026490673648194666635),(1293,8966176068551893532811),(1294,136904701542604),(1295,8302034753796502192285),(1296,106114214789265),(1297,1035925232752582790),(1298,1103497919666249878),(1299,69521167673662057521266822),(1300,100616656593031),(1301,106115422724249),(1302,16711590067),(1303,309517654212968340240143351840),(1304,309517654397557380915957006361),(1305,106394364519677170971017248),(1306,1589839395724034140),(1307,39216688545572550453213186462837874828),(1308,16644456598),(1309,122060220809351),(1310,69521425946094587946287304),(1311,619040748924423079455949734062),(1312,34156139369260889183813712),(1313,123708011675801),(1314,8486502191235264528584),(1315,16980582487),(1316,7932924208295196156042),(1317,623996742240588306150480822446),(1318,1035928531555958952),(1319,16711999657),(1320,8597218688323167076558),(1321,9224493566767821938869),(1322,37783212016548400826384464),(1323,8560329705974331457736),(1324,1040455772629418119),(1325,136905574195431),(1326,1139547611231781084),(1327,1855536378965262368),(1328,55501394730761894365145700973664804912),(1329,623994322211679260863409545230),(1330,1080992019110232231),(1331,1711504755987808316),(1332,9224493566766748197045),(1333,76171551124784806201295058),(1334,1085496716571312273),(1335,73450951463264431780536494),(1336,136905372369068),(1337,1589803107410591770),(1338,4464548965583463874585),(1339,75566571647587286204924108),(1340,1085473625149415592),(1341,71032767724081858169102478),(1342,981878737481195666),(1343,98416425255046),(1344,127008023134415),(1345,1121528814205984976),(1346,12766200791903456845850),(1347,12282380423),(1348,123709823836368),(1349,1139533315029967005),(1350,34156139261156903793066016),(1351,132504104632497),(1352,1126033512673747122),(1353,70730683825120790760251596),(1354,139101174358189),(1355,9298244509318241714380),(1356,76473782561672416254984396),(1357,4612172457219889520669),(1358,1121529914053157077),(1359,5050916748228279694518374927663136),(1360,100617126535334),(1361,1139516820677845160),(1362,9187041560790433234992),(1363,8458383848191200402402953375744026),(1364,1126034063569346611),(1365,1121528813870170151),(1366,1049465722005545138),(1367,9187577554025263325362),(1368,76171514199766513923891408),(1369,12282150963),(1370,37222562414920511100912505753277169711),(1371,138548934877277),(1372,100617260769449),(1373,1094498419207758029),(1374,8523395679382683443335),(1375,106113609998385),(1376,74054491540395679445123098),(1377,1445724207648047164),(1378,309519165923766794971811274812),(1379,4612208486017445355549),(1380,38884584380628900962655029809555005640),(1381,76171551088751611135893706),(1382,792729753094414482),(1383,106115557032093),(1384,8855306445777454497936),(1385,13577366650333239771216),(1386,96768768655499),(1387,626473226929687874697927688392),(1388,75264524642109967228846280),(1389,2039925),(1390,34155991687204313848217632),(1391,1932097572630626384),(1392,9335178530961013219501),(1393,132503232192657),(1394,11806461196059701379097),(1395,14020088509751939129436),(1396,104580274719358654180048967),(1397,8377184876669514799278993988771914),(1398,8929224050653896802502),(1399,1121523315976626377),(1400,132506990485680),(1402,1139544311555875029),(1403,999917328065290393),(1404,127005875314838),(1405,1094475326778867880),(1406,1491031),(1407,1139514621117661341),(1408,1040453574143393993),(1409,37783396411922745173442592),(1410,14020088512500382638172),(1411,76171551124784806201368786),(1412,8966104026352293486731),(1413,8560081976655523029137),(1414,8670960626972128403595),(1415,7933054815431893917832),(1416,9150666051479267508390),(1417,1080994218401956011),(1418,76473524203656097062863002),(1419,73450951463264434129682638),(1420,1040453574142902407),(1421,9224218816400803995787),(1422,1058449279075721355),(1423,9335173999871112151209),(1424,1089973376687440038),(1425,1058452027854921882),(1426,123709823836320),(1427,8929224050653896777929),(1428,8929264585249767743689),(1429,9298244509318174605513),(1430,133603213631654),(1431,7822230223157177032840),(1432,76472786180754268071723147),(1434,121510733349021),(1435,132504104468625),(1436,999917328266346631),(1437,824257699600760999),(1438,1085497266528592017),(1439,100615582834774),(1440,1040453574143320214),(1442,1121523315976560841),(1443,1040453574143172743),(1444,16712081639),(1445,8892389116998885998797),(1446,1135044011537105076),(1447,12323460982407812481038),(1448,1139541013624946888),(1449,11806479192865622130720),(1450,8597223191922794225814),(1451,8966117539901095518355),(1452,11806479192865622065184),(1453,9335173999871112151206),(1454,127006881423459),(1456,14966014038),(1457,123158188392481),(1458,136904701280428),(1459,16712081577),(1460,761196308224721041),(1461,123709488210123),(1462,1884275),(1463,76171514204273412018962632),(1464,4807475826508591366795195292188810),(1465,139100905865373),(1466,15772401851),(1467,127005875372207),(1468,842273747646120104),(1469,1040434330542112918),(1470,16712097973),(1471,16175145142),(1472,309519165923820841466545766479),(1473,5050916748228279694518374927654944),(1474,9335178535360200933549),(1475,75566055066686281376923802),(1476,9224466514930870706330),(1477,111225787599529900205940815),(1478,9224493566766748229813),(1479,53199119357155448965939336),(1480,8855491110951476633678),(1481,106115422879917),(1482,8966153550553756844200),(1483,1044962122311327951),(1484,134702859387048),(1485,134704336044232),(1486,9187564044322335940742),(1487,1139547611365736648),(1488,1085496716772614289),(1489,1589832798117167152),(1490,75566055066682432951656602),(1491,1089990971021189321),(1492,8191291231262544846987),(1493,1121523315976298665),(1494,8265010636517455102096),(1495,14020088512500852293692),(1496,139101174472872),(1497,8265136760399987286172),(1498,15772475506),(1499,111230362982079015997546604),(1500,106115489833105),(1501,999917328870596755),(1502,1094496769671618707),(1503,9224493566767822184658),(1504,9224493566767822201045),(1505,9298244509318241714379),(1506,76171514199766512648708300),(1507,1094477525197996179),(1508,1661881594719895584),(1509,67704015349025832409096224),(1510,9187564043226314367183),(1511,127008023109779),(1512,1139543212782157992),(1513,344406966300796460124107607426393701564555),(1514,34155991763780352463994912),(1515,34155991763778151360233489),(1516,75566829690313690879967366),(1517,1094495120404373705),(1518,16980361403),(1519,130872971751863002314694698),(1521,16980582581),(1522,9335178538107838890165),(1523,134705007132872),(1524,9335178535356912246957),(1525,869298644482097320),(1526,16309379294),(1527,34156139337730741036646417),(1528,12765561280206010277917),(1529,116009685147786),(1530,940931148534689183821508083744),(1531,309519165923712737481087778833),(1532,5111786265102230624644117984346281),(1533,1121529914053157045),(1534,37781330205425513064038426),(1535,123709890822301),(1536,1013431975909327005),(1537,11806208973589042167833),(1538,8707921671313585160331),(1539,792729752825897095),(1540,72846377854976078946623630),(1541,1085463729074946190),(1542,8191286724913870004363),(1543,8486322025257252274310),(1544,9335178535359059763379),(1545,1044962122311000233),(1546,579423041812259353445935464586),(1547,111229772407008091563630671),(1548,8302034753246746378385),(1549,106115020095645),(1550,1094478076094660755),(1551,8117414157133615882380),(1552,1139548159443607725),(1553,128106460790951),(1554,1121529913046163637),(1555,1040428282691272873),(1556,106115557187752),(1557,1094492919233421465),(1558,119853948723275),(1559,544755278406032920444406988938),(1560,94905289007702009469853725),(1561,1040448076048335047),(1562,10403111055),(1563,8633913987295756763182),(1565,85770296074299),(1566,1126024165750882418),(1567,1094498968963530930),(1568,96768164479022),(1569,113811198722191),(1570,113809252540462),(1571,999917328065159306),(1572,1950152650117210126),(1573,8265082710607321956496),(1574,15772401883),(1575,75566829861463123251609746),(1576,15772377295),(1577,73450582456316567458594962),(1578,127005875363990),(1579,1085495065357689003),(1580,11806208973588706598929),(1581,623997346519053195675186856106),(1582,1040455773166624934),(1583,9224358438986180673678),(1584,1040449725651321031),(1585,69823804979453883109982342),(1586,599232499111764944048062873734),(1587,16980533470),(1588,16980467934),(1589,1589862480904314922),(1590,127008023109782),(1591,132504104689837),(1592,623997346519053198422959276186),(1593,599232499111764944048062873743),(1594,127008760782983),(1595,96718677547955175890878481),(1596,1121528813870399654),(1597,601707171629732799402598613145),(1598,1053963823470960778),(1599,62870046285209169762017416),(1600,9298280541963685331113),(1601,968374537145409671),(1602,1126029114627170474),(1603,79170139185167),(1604,113259361722383),(1605,126456723587136),(1606,105560699969583),(1607,16980533430),(1608,13577312602188029493265),(1609,1884247),(1610,1884374),(1611,1753191),(1612,138553095626845),(1613,1914091971288039472),(1614,1884215),(1615,1925175),(1616,1884342),(1617,12322934001327489499150),(1618,911186135677808726171221499951),(1619,85768417058849),(1620,105563586043937),(1621,1058442130840731787),(1622,70729134154481968390389898),(1623,1562793056464879630),(1624,56826413423925238221193362),(1625,9224218816400871252138),(1626,9224218816400871252141),(1627,1925241),(1628,842272098110234792),(1629,824256600088977543),(1630,1126002723126616218),(1631,8523413693231168536710),(1632,1094503917571063974),(1633,995415378779332754),(1634,7416311777694326096007),(1635,6862977020473640075402),(1636,1134992874514653275),(1637,9150566928848098377817),(1638,9187564039926839845040),(1639,1139543212648366256),(1640,1040455772629491847),(1641,12322906976431257542670),(1642,1094496769671348371),(1643,37783211921949165929889821),(1644,12986944725439192760337),(1645,71032730812578761746538634),(1646,76170628670473785576784028),(1647,56826413405907541311021203),(1648,1139547611231781052),(1649,12282093703),(1650,1135028616763613340),(1651,76473782561672416254722220),(1652,1013432525933666450),(1653,14967038048),(1654,85770296369245),(1655,8191322758107861549202),(1656,788210208870621318),(1657,96217066512527),(1658,1130531065322496166),(1659,1139547610761887858),(1660,12765628834750780792858),(1661,123709286916241),(1662,96768768532615),(1663,130304208887976),(1664,76171514204273412018692263),(1665,8633913992795529773222),(1666,1085466478122492072),(1667,132503232192687),(1668,11585037196439035723823),(1669,1062978720112394410),(1670,76171514204273412018700455),(1671,75566534695549045161828491),(1672,76473265958233619731751086),(1673,130303873360038),(1674,12987016787981905813536),(1675,1121518367436062921),(1676,579425760714622238660811366566),(1677,134705611301043),(1678,7416311777694326096017),(1679,139101174456496),(1680,9298244509318174744777),(1681,1982551),(1683,1044958273214808153),(1684,1103505617925578959),(1685,8486515702034146640072),(1686,8191345281055680061597),(1687,4908912643605202254940227247915208),(1688,13355929156955920621615),(1689,8634098642579275219111),(1690,601709892007956818701038461062),(1691,75564800543955386132258950),(1692,1058466322579603590),(1693,106115422748829),(1694,896308694488260742),(1695,106115020071065),(1696,106114214731921),(1697,1634859997224173600),(1698,15827869418528436387869),(1699,139101174407344),(1700,1139516820409385128),(1701,9298086833846011830353),(1702,8744810635517526139046),(1703,37782916841612276182507549),(1704,981899631557959818),(1705,599232499111751435999570624679),(1706,69521425950597087591841926),(1707,16711819465),(1708,309519165923789313519502458912),(1709,792729752087707787),(1710,123708011454480),(1711,106113677393936),(1712,869283246352506959),(1713,16309272795),(1714,72543851211627149206864016),(1715,14966972506),(1716,2072758),(1717,824254950284607626),(1718,8265069165717538734161),(1719,932341339932188806),(1720,100617462005907),(1721,1121523862846480534),(1722,1053967119656853683),(1723,76171551088751611135492266),(1724,71032878404550149320851595),(1725,309519165923789311318398599185),(1726,9003105609138784846002),(1727,13355924648408021327914),(1728,102814874558554),(1729,16779059419),(1730,981870491076845706),(1731,9224385467731911721114),(1732,8892272009660383592600),(1733,132504104698025),(1734,118209782366361),(1735,1094478076094898346),(1736,9298280526017612669107),(1738,9335119977016817238189),(1739,8191349784655643107526),(1740,106115422871725),(1741,1135041812513841332),(1742,7121294495598079500455),(1743,75564985011400523086422183),(1744,14899962043),(1745,75565907420664551783612572),(1746,623997044472097268399620202696),(1747,102816485367922),(1748,106113677795424),(1749,9224466535820987424915),(1750,8191291231260195799175),(1751,1094502817254269082),(1753,1126034061355532402),(1754,824254949345083530),(1755,75564763632450092364177562),(1756,7121285486199533084817),(1757,846779546565165170),(1758,133603213631623),(1759,842273747176325270),(1760,842273747176317063),(1761,8929287105995609694383),(1762,100615582834826),(1764,102814740168732),(1765,9298262511619103187123),(1766,932341891634380939),(1767,824254950485901447),(1768,851276548451647627),(1769,16712081622),(1770,100617260589203),(1771,9224214310602354802835),(1772,846779546565165203),(1773,118209782145048),(1774,76171551088751611135533226),(1775,131951059410991),(1776,15101321306),(1777,118209782366355),(1778,127005875388591),(1779,869297544433631403),(1782,16711491751),(1783,136901278662823),(1784,12953559227),(1785,2031719),(1786,1884281),(1787,1753203),(1788,15101321331),(1789,128656685621323),(1790,118209782268039),(1791,16779010263),(1792,7932924203346387214481),(1793,16778977487),(1794,16309346410),(1795,15503081578),(1796,15503638697),(1797,1094495120404078731),(1798,1657461559653957680),(1799,100617059377302),(1800,9224218816400804126867),(1801,122609975640142),(1802,72846303851798961763655833),(1803,139104932995265),(1804,133603213631638),(1805,126458467663927),(1806,85768014356507),(1807,139101174407328),(1808,24181431311148993462222862),(1809,11142887295272188502054),(1810,2031731),(1811,2031858),(1812,133605361377430),(1813,1094502817254269129),(1814,1094495120404390089),(1815,851276548451680422),(1816,11806425149670160719904),(1817,1135039063398908045),(1818,8228117154969186394287),(1819,869298093920878737),(1820,9224471048768611377335),(1821,869298093786661009),(1822,1067480117562171565),(1823,8744693534779314937998),(1824,6936696433977169379421),(1825,98967926202513),(1826,1837537373954220104),(1827,9224430507026720047243),(1828,100616455266439),(1829,127005875183751),(1830,932341341542989959),(1831,837770148085809267),(1832,747804643539490373091471999016),(1833,8523413693231168536719),(1834,70729798237268071574225031),(1835,102816619348082),(1836,9224457533572286881962),(1837,123708950970513),(1838,75566829861467523177136274),(1839,9187573055923462873297),(1840,309519165923789313518227292177),(1841,1013431976177434769),(1842,76473782561672416254763189),(1843,1085473625216540847),(1844,76473782548133026177851549),(1845,132504641470601),(1846,1013431976714731727),(1847,9224385467731911786650),(1848,1139547611231649980),(1849,9187573055923462439080),(1851,73450914551752541345202310),(1852,1085497266528444561),(1853,1126029113016328365),(1854,2031851),(1855,1085494517279621265),(1856,13577348635934797013040),(1857,8929061901823508865193),(1858,1013431976714248337),(1859,9224430480085597937803),(1860,616566985941803192001534238888),(1861,1094498969231794357),(1862,8228216246803560079508),(1863,15975934312411535114254),(1864,100617126535303),(1865,12987642854850899410976),(1866,106115422920864),(1867,1094477526070345866),(1868,8855491099955487432747),(1869,19647258389718843613388814),(1870,1121528812326486185),(1871,102816619585623),(1872,1139516820140916896),(1873,136905506840755),(1874,1121528813870096557),(1875,9187573055923462496422),(1876,14967070798),(1877,9187527987483609186358),(1878,1049431081818857606),(1879,1121523314097201318),(1880,8228243255208392794269),(1881,9298262516566905512115),(1882,136905439813821),(1884,1121528812259319953),(1885,788225053955334286),(1886,842269349196734606),(1887,792729753094332555),(1890,8228094636421025251474),(1893,23878683284360327426474001),(1896,1982694)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2521952,get4 s2521952 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2521952 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1b641db84fd1331 0xa2469146c380e2 0x1b0c0cf87638f72 0x1b640fc834d04ce) (w 0x1b0e1db84fd0016 0xe5c24d86791255 0x1b0c13b82151cf6 0xd3c1a68181076e)) (q (w 0x1c433f87af03f2 0x368c73d41f98016 0x3634142819f03d6 0xbd21dbc67f0a06) (w 0x4ce33f8a870266 0x2de459184a71cf5 0x30a41a683b70266 0x1c433f81f91456))) (q (q (w 0x1a0a0fcc00b0db2 0x2be40e983b78c8e 0x7e428180f7058a 0x34d464a449b8db2) (w 0x5dc1a981cf1642 0x129e27e8a290336 0x1ee43e3847d17ad 0x15346ef87c30eca)) (q (w 0xb140878b1f03b6 0x2d3a087c15f0336 0x377c3dc8225118a 0x43c0d081ad1912) (w 0x66419d84fd0eee 0xd4c03787bd0336 0x126c253833b1a82 0x2c03886d90f5e)))) (q (q (q (w 0x1be0fc819b0332 0x2c8469a892f10bd 0xcec03781d7039e 0x1c424d84fd094e) (w 0x7e451481990336 0x217a037c00b0db2 0x3dc69a810f8c8e 0x75c0e782c51642)) (q (w 0x66c038806f069a 0x2c36c81f91452 0x312c1ad8b0e80df 0xba46bb85890b96) (w 0x7442978d1f069a 0x2be414981cf03a6 0x19fc07b8d8d058a 0x76e5158d410332))) (q (q (w 0xd4c70a8b6710bd 0x16223ec1db04da 0x4d40fa8c051c66 0x66418d847d0012) (w 0x255c0ed85031a72 0x4d45e9447d9452 0x2cfa24dc5030012 0xb14323849b0626)) (q (w 0x9b40eb81cf165a 0x76c23e834f069a 0x3504047806f12ae 0x7e40cd81991452) (w 0x1be00580710db2 0x1ecc3cb8e1d12bd 0x1c63e48d670f82 0x1f0a0edc7531361))))) (q (q (q (q (w 0x181c67341f980e2 0xd3a23ec67f033a 0x126e74a83530e9e 0xcea253cdf10675) (w 0xd4c1a681770626 0x1b6628089028d87 0x14043c0ca471205 0x1bc28087b900de)) (q (w 0x24ae56789fc918b 0x1bc2808dd30db1 0x348c1478c9292af 0x1ee427f8c9900e2) (w 0x1c63e1892b0a02 0x255c03883130935 0x2c03785010f72 0x27243614071918a))) (q (q (w 0x66c28087b90db2 0x231400580710332 0x2e3d787bd00de 0x2152037c1710efd) (w 0x1ee2038c7e30c3e 0x24bc59043138f02 0xb0224dc1ad0aba 0x36e417a890d1b0a)) (q (w 0x19fc1a6834f0316 0x1e0628083128d87 0x5963bf81650f2d 0xd3c1a682710315) (w 0xd346dc8132918b 0x1e1c244881c8267 0x19d430384c292af 0x1c4c4ac85bb0b16)))) (q (q (q (w 0x1dfc33f84890a1e 0x1f1a4ccc5050016 0x67c4cc89a397c6 0x8e46b0826504d6) (w 0xd3c1a687c30316 0x2666282800b118a 0x1c3c65b88cf1509 0x1eec25e81210a16)) (q (w 0x1f1c244831309fa 0x26646f887b30efe 0x87c00587b70f2e 0xca45d88b1f0a0a) (w 0x87c3db89991be2 0x141410f800b02ca 0x26660bd8e3a8627 0x26642d282671329))) (q (q (w 0x1fda4cac32f1516 0x52433c4a298912 0x19fc0cf82151306 0x2a16197834d069e) (w 0x265410a87770401 0x806197867f0a0a 0xfec3bc84890ec1 0x1de6285850d12ae)) (q (w 0x1c3c478892914c1 0x2a1410a82010e32 0xd3c0bd867f033e 0x806197834d0472) (w 0x1efc244854f17ad 0x11bc32385490f8e 0x26ac5f74995858a 0x26542818d2709b6)))))) (q (q (q (q (q (w 0x1f0c10081cf03ae 0x2c3bf867f151e 0x1d941a682390a0a 0x806197834f02f6) (w 0xefc02d869b032d 0xf7402182030386 0x8941118099012e 0x1c3c478869f1252)) (q (w 0x1f1c244850f0e32 0x80414f89ad1c2e 0x8e4644876507f6 0x5041a7834d02f6) (w 0x2c3bf8313065e 0x10e3db8505043e 0x10c02dc15f069d 0x1e043da8313065e))) (q (q (w 0x25e36c87b68087 0x26623286d90a05 0x65e3ca848910b5 0x33e40e1c41b0f8d) (w 0x80638788cf1c3a 0x142c101c7b30f6e 0x122c28287a10db2 0x80610087b2853f)) (q (w 0x1df454d839b0385 0x28a43c141c392ae 0xfcc59e88648627 0x1de42868d150b16) (w 0x14044ab82010386 0x87c00583130f26 0x87c00581970a0a 0x70e24585050f42)))) (q (q (q (w 0x384c4074201853e 0xc4e4808b60853f 0x14143c984fd1995 0x106e55b850a877f) (w 0x87c64382d90f8d 0x25e04b871911e2 0x12ec41785011a95 0x26404b850f0a16)) (q (w 0x1de204cc48b0a0a 0x65c28080970976 0x87c00580990f26 0x2b6c33040978a0a) (w 0x1f2425d8a610b16 0x8e404b867f043e 0x1c3c494871911e2 0x1f0a04cc7110eaa))) (q (q (w 0x68415f8ea71af6 0xa3c3e081df0442 0x188c31387c50f7e 0x1dfc3d9876508fe) (w 0x26428087b90f92 0x87c005871911e2 0x26611c80970a0a 0x143c28584bb1a95)) (q (w 0x99c42b8e8885b3 0x143234dc6430c8e 0x1a6c34fc7771932 0x122c749477d8916) (w 0x1e5437a87608f03 0x1e0423f869b0f22 0x2643be85010f72 0x141410f800b012e))))) (q (q (q (q (w 0xd8455540998472 0xf7c5a78277044a 0x29843db83fb042a 0x19fc6448b610eca) (w 0x359c4788239043e 0x1c6438789290626 0x1dc427e876e8f03 0x336214fc29f07f6)) (q (w 0x1dfc3b287b708fe 0x141410f800b16c2 0x57c0bd80990f02 0x2646b3834d069e) (w 0xd341a7815f02f6 0x1f0c6768d148133 0x20823b7c7c90f6e 0x14043c587a113c6))) (q (q (w 0x87c005876f09fe 0x29bc3df47718a0a 0x189c2c587c10f8a 0xfe42dd85110c46) (w 0x1edc3e18ced08fe 0x87c00587c90efe 0x2d846b382390a0a 0x14463b8871312b2)) (q (w 0x1dc63dc847f0efd 0x2c285876f0a02 0x1e066648505043e 0x1f243cb80d7033d) (w 0x1c4466487b31c3a 0x62c13285110f02 0xd340af8099118a 0x141410f800b069e)))) (q (q (q (w 0x191c04b83be8133 0x35e282821f0016 0x13fc14d84f10165 0x2ce287850b0eee) (w 0x1f0c530858b17dd 0x23c433f821f0eca 0x842a4810e89e3 0x24a4278850101fe)) (q (w 0x35c05987190e1e 0x75c16282bf0196 0x8e4135826d039e 0x2641a7834d02be) (w 0x266282821f0016 0x4c406bc69d033d 0x141414f84650a06 0x143c34d83be821f))) (q (q (w 0x2d82087c267021e 0x9dc4c181310a0e 0x87c005818b021e 0x4cc361410f8a0a) (w 0x2c087817b0267 0xd3c04c8505043e 0x12ec0cb410f869a 0xb643be81978ef2)) (q (w 0xa7e282821f0016 0xa7c283c17b0d85 0x87c005810f0916 0xd341a780990a0a) (w 0x1a740948ec4821f 0xd34133819f16f2 0x1e5423f882e853f 0x242c148879c8a23))))))) (q (q (q (q (q (q (w 0x19fc0c5829f04ee 0x43c280834d069e 0x141410f800b0132 0xd3c08784ff0a0e) (w 0x264282821f0016 0x65e0cb82d8821f 0x140c098898301ad 0x2c0c58b6108ca)) (q (w 0x2c09940d7843e 0x4ce10f834f02f6 0xa7e33f8c4912a9 0x4b40d08dfd0011) (w 0x242c4c182250522 0x140c14f8a8f04ee 0x32240c580d70916 0x87c005867f0266))) (q (q (w 0xd3411c834f11e2 0xb0454380fe81af 0x4ce34e82850252 0x9dc4858e9f0f71) (w 0x19fc0c5813314f2 0x141c282821f0016 0xd3406b84ff0a02 0x141410f800b069e)) (q (w 0x4ce27e890281af 0x26408780d70e31 0x88c6c0888281af 0xefc287871911e2) (w 0x141410f800b0cfe 0x1d944ca87c2821f 0x43c24585030efe 0x87c0058c890eee)))) (q (q (q (w 0x1404415410f8a0a 0x62c5968647021e 0x9ac13681cf03ae 0x35c1a7834d0472) (w 0x264282821f0016 0xabc321405b80b6 0x1dbc6768a328133 0x26c43e040d78f92)) (q (w 0x3a94491810f8f86 0x188c31387c50f7e 0x1d545b087c919da 0xcac17e80d70e22) (w 0x16c10582190422 0xfcc2e4876e81af 0x5a2111ccc90a1a 0xb9424a81df072e))) (q (q (w 0x1a5446787b31c3a 0x332411187190e1e 0xcac108821901ae 0xbf433f8099033e) (w 0xefc20d40d780b6 0x5a6282821f0016 0x5a466481c30a15 0xc4c664820282d3)) (q (w 0x5a602d832702d2 0x67c19582010625 0x35e02d80d702d2 0x296c29e8d7703f1) (w 0x14143d0867f0c82 0x1c0fb86d909fe 0xb045268a8701fe 0xc9c15482af1276))))) (q (q (q (q (w 0x141410f800b033a 0x5a606b850100b6 0x87c00587710a15 0x36242e441c38a0a) (w 0x36422985fc83f3 0x19942ea8bf10e92 0x1f243bf87b30f2e 0x1a9c34a88cf0eaa)) (q (w 0x70c38c870f0e22 0x67c19587a11ace 0x87c00582b50c5e 0x140402d82fd0a0a) (w 0x1b640b480d709fe 0x35e02d8c2901ae 0x2c06b8acf02c9 0x35e02d8505043e))) (q (q (w 0xd4a06cc26d1d39 0x70e135816982f6 0x143c05983f301b1 0x2d9c6ef84f08167) (w 0x2cc38c870f1252 0x35c0e1805b0632 0x1eec23f80928167 0x87c00580b30efe)) (q (w 0x22c43e440938a0a 0x1a7a059c7110eaa 0x17dc05986470ac2 0x70c049848b0c86) (w 0x24e02d80d705fa 0x165206cc7bb0266 0xf742fd839b0732 0x1edc3e3824707f6)))) (q (q (q (w 0x12ec33382070eca 0x2cc49487550f92 0x25c0cb870f0e22 0x2c0498c8901b2) (w 0x6fc17e8505043e 0x35c0e1805b0632 0x348c70287be8127 0x1f0c313840312fe)) (q (w 0x1d9464c8b671bbe 0x13fc28087b90f92 0xbf40e180930db2 0x2192049c0d700b6) (w 0x142c286895707f2 0x24c25340978a0a 0x35c0cc819b00b6 0x24e0b7877e80b7))) (q (q (w 0x5940e180d98eca 0x87c00580d700b6 0x187442a405b8a0a 0x24ec59040d79052) (w 0x10c02d87b482df 0x56422f80ea8087 0x5ec59b405b82a6 0x8064c487c0837f)) (q (w 0x62a101c32f1771 0xcec1a7834d04d6 0xd32103c1990336 0x161c10c8223842a) (w 0x84c0ad429f83da 0x204216cc32b069a 0x65c14d88391996 0xf1402c41978ef2)))))) (q (q (q (q (q (w 0xc4e19589988537 0x190a1ccc54108f5 0x14fc32343bf8bb6 0xefc15f84710837) (w 0x114c2ee864288a7 0x99c36a834c88a7 0x9ac0b4820688bf 0x262c07382b2840f)) (q (w 0xd342e18b970bb2 0xf1c2e440e7864e 0x10541388a9311ba 0x1a042f48a0889e3) (w 0x27042f486808a0f 0xb0416285070376 0x16561e584ea8b0f 0xd322fdc26d1901))) (q (q (w 0x2b4413b818b064e 0x10bc5a6469b833a 0x1a7600f86fd0d36 0x1a7e30c861b1091) (w 0x3192353c62110b1 0x1b0e1628c731b5a 0x1a62263c19b098d 0x1a9c425469998de)) (q (w 0xa1451f46a78d3e 0x159c1ad8b4c8dab 0x1b6652682850c8e 0x1dbe40a86211035) (w 0x2bb23b8c53f15d9 0x1de61b88a8108b6 0xd323becbe919cd 0x1e0615f8a4d039e)))) (q (q (q (w 0xa723c5c2ad0539 0x74c0dd8a4d000a 0x191c321860d1642 0x1e765a48c928f2b) (w 0x1b5a40dc4530d01 0x2b3c68487971a8a 0xa24547834d05fa 0x1f0410f8a4d04fe)) (q (w 0x212619f804317da 0xbf42fb80b31021 0xd3432087650f76 0x9b42b082071ac6) (w 0x10c282881b1092 0x1f243d98107067e 0x2db2059c79d0f72 0x2cc3cec7c51692))) (q (q (w 0xf841b084708167 0x14a438f868b00f6 0x15d409281230862 0x233c3af8cf9091e) (w 0xe6c285870f1252 0x1a0432987bb1932 0x1ee419f80430a66 0x1f046fa81df0b9e)) (q (w 0x1ecc19f804317da 0x1edc05989010f8e 0x1ee05987c70986 0x8e46ef81690f2d) (w 0x1f0c2c689b5115a 0x16f429a83de8167 0x1f0c3db8ddf1912 0xd7c1d4829e82d3))))) (q (q (q (q (w 0x11d468b80fb14fe 0x18044578d1b033e 0x81c3218a4d0c06 0x1efc31387b902d2) (w 0x5a610f828f0ca2 0x2b3c1a682391c19 0x195c3dd85d50f2e 0x18843df8681098e)) (q (w 0x2cc3e081690f8a 0x41c19f80430a0a 0x1f0c1fc87c90f66 0x8f435841698f6e) (w 0x26d444d82410a52 0x32dc3e0858d11b2 0x5a43e3861b0c32 0x233c3af89590eaa))) (q (q (w 0x1c4c38886951252 0xfe428787190e1e 0x1ecc3e4807b0f86 0x70c567407b8f6e) (w 0x81c567423d869e 0x41c282829f869e 0x57c0b280930eca 0x291203dc10700f6)) (q (w 0x157c2aa8a4d115e 0x31343e043a98ac2 0x32245ea8a631932 0x1edc3e183f91bbe) (w 0x25643aa81688d17 0x1c4434a8929119e 0x345438c870f0e26 0x191c32183a90f86)))) (q (q (q (w 0x11fc3dc84890f8e 0x87c19f804300f6 0x5ec11e41698f6e 0x1c7e21f87c48d63) (w 0x1ac434548118c42 0x1f240b484c90f2e 0x191c32183a90a9a 0x11fc3dc84890f8e)) (q (w 0x87c19f804300f6 0x5a6358876480f7 0x1ec1d4c1650126 0x17ec424407b820e) (w 0x1f2419f804317da 0x1ecc5a487bf06ca 0x1e5c20181688bf7 0x1a544ac8c310166))) (q (q (w 0x326428587190e26 0xa3c32987c10f76 0x2f5a059c7c30f92 0x1f0c6ef8765138e) (w 0x1f0462887ba82d3 0x233c3aa89b10baa 0x1c6438787110d2a 0x1e5c264830b0a16)) (q (w 0x2cc3e281690d62 0x1ecc19f80430d02 0x17ec3e1807b0f92 0x377c5f787648167) (w 0x126428541698f86 0x1e5c13f84c90616 0x5a410386b1149a 0x41c282821f0b1a)))))))) (q (q (q (q (q (q (q (w 0x17ec3e187b30f92 0x2fb41b244998166 0x2cc3df84990f82 0x253a059c33f0086) (w 0x158452688af1776 0x190c32386811692 0x2374204869c8933 0x10d425482bf06be)) (q (w 0x1de4540894f08f2 0x293c2ad845306e2 0x190c3238681179e 0x358c3dd44098932) (w 0x188445b87c50dea 0x1d9420185bd0e82 0x191c2a687c91bbe 0x10243df84990f86))) (q (q (w 0xea4059847f0f72 0xcfc021810700f6 0x345a229c21f0a0a 0x81c5268567115e) (w 0x1ee424c840908a6 0x2cc23f86470c86 0x10c282821f0752 0x2ce03d8107067e)) (q (w 0x2a3c37e828901cd 0x2b3c2c3834d01f6 0x25aa073c3710d02 0x66413682078ab2) (w 0x30c43cb80e70813 0x142c48187190d2a 0x358c3e087bb1932 0x1f243d9821f17da)))) (q (q (q (w 0x1ec05987c70912 0x1f1c261833f0086 0x13c448140e78166 0xcfc0218bed1ac6) (w 0x1f1c03d80e70986 0x2cc3e38df50166 0x24c0df876481cf 0x39e08380e702ca)) (q (w 0x26c433083090bf1 0x25643aa88d90482 0x1c3c38987110ebe 0x2a02120c58d0a16) (w 0x90464c8903087e 0x1f1c3e4828f0f82 0x1f146fa85330f86 0x9063e384891c4a))) (q (q (w 0x594049829f0ec9 0x2cc073824102be 0x1ecc083850500f6 0x22346358b2080f7) (w 0x87c6ef87650d36 0x24e3e181070a0a 0x283c28585d714e5 0x80c3cb8e1d097a)) (q (w 0xea449287bb0126 0x31a43e081df1c2e 0x319c26387c50f66 0xcfc021810700f6) (w 0x182c3b88b208127 0x190c3dc89250c1a 0x319c049847f0c8e 0x24e03d833f0086))))) (q (q (q (q (w 0xd92059ce1d05c5 0x1ec04987bf1212 0xcfc0218c668127 0x1f1c261807b01cf) (w 0x324490407b8126 0x37c417a82f30582 0x24e32a82931b7a 0x2eda101cb491c49)) (q (w 0x19844d885f705fa 0x1c4c38889590eaa 0x1ac43cb84c90a16 0x16340b48e250b1a) (w 0x1f243e282030f86 0x1ec5ba87c10126 0x18520b4c33f0086 0x196c69686d5086a))) (q (q (w 0x263c25b8c990f2e 0x9062fb87c90cc2 0x1edc340865b0ef1 0x9043ac89591716) (w 0x15342aa87c30b1a 0x1ee43e386470c86 0x1f040b4847f0912 0xcfc021821f16ea)) (q (w 0x5a603d80930f92 0x57c120cd3b02c9 0x2db403d810702d2 0x41e03d80930f8a) (w 0x2f720b4ca050f89 0x1ec083833f0086 0x41e10a827680f7 0x27b214fc32b069d)))) (q (q (q (w 0x17a423a445381de 0xd3224cc0f71b1a 0xcea278c9ad055e 0x75c1a9458784ca) (w 0x2c822f4c1771256 0x3dc23a45fb9a1a 0x1a6e01181ba8d17 0xb1421b81d1161d)) (q (w 0x2c820e8c0f708ea 0x190a34eca4d1aa6 0x1a2e526868b115e 0x1d0c358c4031369) (w 0x9ac5ef87c30eca 0xbf45678239151e 0x77c69f89fd06a6 0x1f2403d877f02ee))) (q (q (w 0x9ae3d9828f0f82 0x2d243e18ddf1cc1 0x161a3a0c4c90eca 0x6041a7835316fa) (w 0xc2c14787c10e82 0x161e3e487b30f2e 0x1edc07b85071b19 0x3874469839b1206)) (q (w 0x1f0434086530f76 0x13241858587051e 0x1f040ef826b0f2e 0x1dfc19f8043051e) (w 0x9ae3d987c900f6 0x141e07b8b550c8d 0x1f1471287c51bee 0x1dfc19f804304d6)))))) (q (q (q (q (q (w 0x17a4323426b80f6 0x1efc03d877f1be6 0x744345458784d6 0x161c6f987bf192e) (w 0x1dfc19f8043043e 0xd9413587bf00f6 0x1dfa0e8c26b0f7e 0x1e54353426b80f6)) (q (w 0x1ee46338d228b0f 0x10c0e8826b0a0e 0x319c261426b867e 0x10c13585e98f8e) (w 0x742135c1d1067e 0x744135858701ce 0x75c2a240e7843e 0x141c3df41d1835a))) (q (q (w 0x1ee430c86210f8e 0x1f1419f80431a46 0x39c03d877f0126 0x24e2f381d080f7) (w 0x39e3c8847f1051 0x1fba135c78f104d 0x38fa2c3c78308fe 0x16ae2d685ab079a)) (q (w 0x1e608c80790071 0x1eda345c32b1271 0x4404e474189f6 0x27610d8e328023) (w 0x1d1a3b8c6551c71 0x13dc3de4747843e 0x115609684548ef3 0x28423c7c4ff1325)))) (q (q (q (w 0x19545c647918caa 0x1fbe32c88808f2b 0x168240dc6531bfd 0x32c66f45a18cb2) (w 0x212e1ad8ccc9093 0x287a42ac65918e1 0x128417b485789f6 0x21660cd8bf88943)) (q (w 0x126a42dc19b163d 0x195442c449b8336 0x21961998e6890b3 0x10b2440c3fb07b9) (w 0x26b41a6442d86b6 0x1ec3de48838652 0x226e69187b8911b 0x24d23d6c1210f59))) (q (q (w 0x2102462c211062a 0x240603d88230c46 0x22221b1c3631065 0x4844af483387fa) (w 0x248614880089113 0x1eba491c1b31621 0x39ac01c492b96ee 0x24e649f834e926b)) (q (w 0x35e24afc6d30f79 0xcac47a4983810e 0xd4456a8cac91eb 0x25b249cc9390366) (w 0x98448d89870ed6 0x25b40e98d028ed7 0x246c3b5832b12d6 0x2fb450287af04c2))))) (q (q (q (q (w 0xb141428b3a8ed7 0x26266cc896d8582 0x2fc24c7c88d0f5d 0x1b4446782e31552) (w 0x265621b8a449327 0xd324ccc19b1d05 0x1ef24d5c32b04a6 0x7445bb49c182fe)) (q (w 0x91c41941d19246 0x248c65b85309067 0x10fc32984aa93c7 0x1eec25f888893db) (w 0x22263d987c10f2e 0x28143d786810ca6 0x1f243e184c317da 0x179c12c8b109413))) (q (q (w 0x179e0d982bf16ee 0x1a0c2618a090d02 0x273e4e78cfa9413 0x22263e488890f85) (w 0x1ebc03d89c11411 0x2846567834e941f 0x287e3f88ab51079 0x6b415f80930d01)) (q (w 0xd7a049c35315a2 0x24c3414a299602 0x282450784c3047a 0x130e12c8b768127) (w 0x179c049868313c6 0x1f1c34180930d02 0x179e1b889ca8127 0x1eda4e5cd2106bd)))) (q (q (q (w 0x234c1cb839b0bce 0x77c1858e1d097e 0x1e5c3e487c10f76 0x2fb43d7898f0f66) (w 0x1ebc03d89c10bcf 0x28446b185e693c7 0x28142048d6313c6 0x240c7138bed0d06)) (q (w 0x1dac35345e78126 0x2ddc04985e7043e 0x24e04985e704c2 0x1d922f3cab91499) (w 0x5863bf879702c2 0x33e23b5c2d1033d 0x48425e8d1511a2 0x278e70e87ba91a3))) (q (q (w 0x38ea504c31b069d 0x17a40494a0f865a 0x17a61488de28127 0x378a519c1a515a9) (w 0x1f435a4a3f852a 0x244e07c89128d6b 0x882530c06f0f69 0x5c43c14a6f991a)) (q (w 0x8544ae47838fd6 0x21c1198d0b07da 0x2e924aec1f3075e 0x12ec4d84a73825e) (w 0x2a2e1fc83da950b 0x193c17b83231011 0x2ad60d28b2c9557 0x363c18f8323033e))))))) (q (q (q (q (q (q (w 0x7a4404431f83de 0x162c33d48099556 0x2aae1498e5c8cf7 0x222a35fc6bf068d) (w 0x2f242de4ab98dce 0x1fc1d783ec95e7 0x1c6431c8ab89603 0x2ae6122850f15e6)) (q (w 0x18ec2de86911115 0x55a58fc2450c6e 0xd434686a915fe 0x5d408846a98066) (w 0x3743544aff81ba 0x2c8e0f98e468d53 0x18e61a486390b79 0x54a599c4370be1))) (q (q (w 0x136c2574b3782ea 0x2cfe3258588967b 0x2c25a1c4011951 0x19544ea4b4d806a) (w 0xa542228c3e93ab 0x1cde39b83da888b 0x35525a7c46102b5 0x44a5afc44d06b6)) (q (w 0x15c5d44b8d831e 0x2d7e5af8474974b 0x2ea625d83051605 0x8c2519c25d1465) (w 0x2ee612e8bb7834a 0x3042591c6571645 0xdc1ca4bbb855a 0x262c1f440378ac6)))) (q (q (q (w 0x154026897a87d3 0x33e0678daa8ac7 0x1d860b981710ec1 0x2f263e08cf90f6d) (w 0x2d0e654812d1685 0x2cf220ac4151601 0x277c2754b3d8c9a 0x2f5e6ad800897a7)) (q (w 0x2ace36b8ab305c5 0x4025efcbf70f81 0x2962080c3ab170e 0x6c472a4a59836e) (w 0xbee0f782fa970f 0xfba5f0c6051665 0x23cc0cf4be980a2 0xa2430448f391fa))) (q (q (w 0x4f421b86f28c13 0xa5422185f497df 0x1c09a871697e3 0x2fe61d384aa8e2f) (w 0x10a2602c2330f5d 0xe2c1bd4c119aae 0x30c64a387b29853 0x2261cc1b30f5d)) (q (w 0x2fe44f84bcf979e 0x30fe12285b897f3 0x1ed238bc3ad0e2d 0x93c3b24c4997ee) (w 0x314611c83509897 0x2fda632cda50c85 0x1dc4194c6b87fa 0x31c6127897e9067))))) (q (q (q (q (w 0x217224ec49d0a35 0x73c6404c7398c2 0x2a7421b8d2a991b 0x23a64748298995b) (w 0x332622c845d0be5 0x190a665cbff0a3d 0x7bc6074ccd88ba 0x33661dc83f0981f)) (q (w 0x31c266fc38908e1 0x2fdc3e94c718622 0x47417147698ed2 0xb3e16787d499cf) (w 0x214c40f8cf91071 0x18fc2ed847099db 0x346e33f838f0712 0x17223d6c7ad1071))) (q (q (w 0x2dfc4ff4d219a9a 0x349e32486511a4b 0x6423c4d2d8a32 0x16346a74d35803a) (w 0x1edc3e087970f86 0x34ee3288d398f76 0x352e3248d458f92 0x1eca6a6cd390f91)) (q (w 0x34b632a8d2d1a96 0x1b9c3a98bf50f69 0xc2c38588cf0126 0x1e5c3e38e1d19f2) (w 0x19fc3dd87b70f82 0x352e0af8bf58ca2 0x19fc55883bf1489 0x353e28c86510c92)))) (q (q (q (w 0x33946a78d4b0f91 0x34b625b8d2d0c92 0x35126a5c67f0125 0x19543d986491a5a) (w 0x339465689069a5b 0x19fc3248d2d19ba 0x1eb439b8cec9a8b 0x34ec429881f1072)) (q (w 0xfcc32884b71a8a 0x116423883610a46 0x19fc3248d2d19ba 0x19545fa87b28e6f) (w 0x108c65681610f92 0x1cdc07b8d4d0c92 0x337422c84750f66 0x12dc6728d2d0a46))) (q (q (w 0x195432886490cfe 0x2ffc2af89068e6f 0x1944324851913fe 0x107429147ad8e6e) (w 0x1cdc26f867f0f5a 0x1d9463587b48f5b 0x207e3db87c10f86 0x20e60af817f02fa)) (q (w 0x1eb63d687370ca2 0x11c42f285431121 0x19fc1c783891a36 0x19fc3d6852317fe) (w 0x1ecc32487c90e6e 0x186c40a47ad8caa 0x155c3414853903a 0x14644ff8bff0abe)))))) (q (q (q (q (q (w 0x2fd626f841d0a46 0x192432887371072 0x5b43bf48398cfe 0x3dc40f87b518d7) (w 0x227468d87650126 0x194433f8bff19f6 0x1eb441c852309be 0x1924328873717ea)) (q (w 0x1ecc32487c90cfe 0xc1453a47378caa 0x1b9c5ac8c8a8f5b 0x207e1cd848f0e16) (w 0x20143ba83fb0409 0x16523bac81f107a 0x2ba41ed481f885a 0xe6c33f8929119e))) (q (q (w 0x126633f84989073 0x8e43ba8e1b0fb5 0x116427583d10b92 0x241c5588a510862) (w 0x27fc24c87758f6e 0x57c328867f096e 0x1f6e39b81910c92 0x294241ec42d09d5)) (q (w 0x27fc33f8ab1077e 0x2dfa1dfc6510c92 0x19fc3ed83bf0126 0x192439b881f13fe) (w 0x12dc3ba43bf8ca2 0x2d8c40f89ff0cfe 0x1f1c3d6877e8eeb 0x12643d6c7bd0f6a)))) (q (q (q (w 0x1ef41e087b48fb7 0x95c11c87af0f76 0x29440cf84590b4e 0x18bc558856116fa) (w 0x12dc5b187750fb6 0x27fc2da867f0b9e 0x19443248737103e 0x36606c87bc8783)) (q (w 0x27d42e48c1b151d 0x13bc1df83c10d16 0x19443248737103e 0x241a1dfc6490f92) (w 0x349c1e584eb11ca 0x1ea21e0c7370c92 0x2df4528819f08b2 0x12dc3d68ab10ac2))) (q (q (w 0x19244ff84990cfe 0xf041df87370ca2 0x3dc52d87ac8933 0x116422e8475148a) (w 0x12641e5842109d6 0x192433f84b70782 0x6fc3e483bf0e6e 0x192439b84ef077e)) (q (w 0xf0641c8a5e877f 0x12663f0861f10a1 0xf020edc83903b5 0xfe40ed468b83f6) (w 0x1f043da83050f86 0x12dc3de87b70f76 0x1f2439b83bf0ca2 0x352c41b41db8c92))))) (q (q (q (q (w 0xf0441a858d138a 0x12dc34543c18a1a 0x20d41fc83c08d17 0x1ef43e084b70d16) (w 0x26c21e0c6510f6e 0x1d4c2dd868b957e 0xfe441c858d0e72 0x1f043dd815f0f86)) (q (w 0x12dc1e087b70f7a 0xefc0ed87c90ca2 0x19543d986490e6e 0xefe4678cf883b7) (w 0xf061cd8e1d11a5 0xfe44d88adf0eb5 0x1f043da83050f86 0x1dd604984988e6f))) (q (q (w 0x233c1cd82df19f1 0x1a2c4da42df8ebe 0xf444ef84f28d17 0xf02279cb170a56) (w 0x13e434043c183be 0x1d9241ac1db0fb7 0x1ed40ef83051d96 0xd6c27548398f82)) (q (w 0x5b43b9485186b2 0x1eda3b0c7610f1a 0x34923b9cb631072 0x30ac3d64839903e) (w 0x15646908257033e 0xb7425b81b31562 0x2df40cf47ad93fe 0x15a40eb8257113b)))) (q (q (q (w 0x277c27583d10b92 0x27fc42887ad0a5a 0x20e43b987af103e 0x241a3b9c83503b6) (w 0x2a7448347ad9562 0x1eb63d683cb09d6 0x20e63de8ba90f8d 0x2a7441c4a5f9562)) (q (w 0x20d452f83cb09d6 0x9bc134889c94bf 0xf2c1e885c90ad2 0x297c29689df09d6) (w 0x1dcc41a885103b6 0x21d244ec7b50f76 0x8d456a82c70102 0x98c3d680f70366))) (q (q (w 0x2c34047ad906a 0x1ef453087ad10eb 0x20d444e877303b6 0x172413188748f5b) (w 0x277c27583cb07a2 0x1ef43d68a610a5a 0x20d444e877303b6 0x14ac1e88bd28ee7)) (q (w 0x109c38847ad962e 0xfec102850d0472 0xc143de87b70eca 0x13aa213c4b7103e) (w 0x98c536881f999a 0x17242b08a14913b 0xf2c40f45cb8b96 0x20e45be8ae30b96))))))))) (q (q (q (q (q (q (q (q (w 0x109e41a8773084e 0x2984341889d10e9 0x76c3b987ad0f7a 0x1ed441a842716c6) (w 0x1dce1e5893c884f 0x20f2213c4270f75 0xd443b98d2102f6 0x13bc2048acf0366)) (q (w 0x241c03d87af04c2 0x20e634182dd0f7a 0x165241ec527160d 0x2a3a2cacab1153a) (w 0x13ac3b9889d96fa 0x20e42ca852d13be 0x20e6213883503b6 0x24f61e583d10ad1))) (q (q (w 0x76c41c87ad0d05 0x1dcc40f4839906a 0x20d42138839113a 0x207e60d819e884f) (w 0x28a2213c4270f91 0x138c1828ac50862 0x1f0c3da87c109be 0x109c25b87b71a72)) (q (w 0x20e63dd868309f2 0xfe4319863714a9 0x1f043e187c70b1a 0x1edc3de87370c6f) (w 0x1cde2138839096e 0xbf44ac8c511369 0xfcc24786970e0e 0x5fc51485230862)))) (q (q (q (w 0x2a6c45a84df09c6 0x1c42c688eb0736 0x13e404987751122 0x1a5e39b8427096e) (w 0x1c4452087551609 0x5dc3bb819712ae 0x1ebc49c815f02f6 0x207442988eb00f6)) (q (w 0x1dd64098b911032 0x1d6c45b86370a11 0x18c43198b808c6f 0x1ef41fc86370cc2) (w 0xb743ba87c30b1a 0x1a5c27787c10f8e 0x1eec39b8427096e 0x18de18287b48c67))) (q (q (w 0x18ce3e38cb70c65 0x137c27188770c7d 0x76c2798d388d2f 0x177c2a144f3884e) (w 0x2ffc514855b06d6 0x1a5e26f84e30d2e 0x13ce31984f909e6 0x2e2c0e483850e4d)) (q (w 0x1c3c39c89b50a12 0x20042c682df07f2 0xc243fd8807100a 0x2d720e4c305060e) (w 0xf6c2b78b8b06c2 0x1d64494875f12b2 0x26c42c683f90ea6 0x1f043e182df8736))))) (q (q (q (q (w 0x1eb40e487bd0f6e 0x76c25b853309e6 0x726319862f084e 0x1f0a183c4f91a2d) (w 0xc1c21887c1158a 0x12dc69c8bff0f6e 0x190a184c633084e 0x339470e8d2b1582)) (q (w 0xe5c56544f3896e 0xc1c21885df091e 0x17dc3328753119e 0x13cc5ff84b70c86) (w 0x72421381db0612 0x1efa183c6370c66 0x1d7c1ed856f0a72 0x16341fc87531252))) (q (q (w 0x1f041cd87c31362 0x363453043098f7a 0x15f43e187bd1a2a 0xf1445b8acb0bc2) (w 0x117433284eb0eb6 0xc1c3db83090bee 0x12dc0ed84270392 0x33e20e4c6330c86)) (q (w 0x722183c9b111ae 0x76c34041c98c6e 0x18fc29d85ec8613 0x14e66fd848e8a13) (w 0x1c443aa82010cc1 0x5ec3de87770a1a 0x17dc508856f82be 0x20d427787ad0c86)))) (q (q (q (w 0x109c0ed84b7149e 0x148a393c6330392 0x1cde0bf8bff1aae 0x18cc3938c3b09e5) (w 0x18cc0e484f90e6e 0x1cde4e4835289e7 0x190c2fb856f1422 0x1d6e73d83508adf)) (q (w 0xafc3c089ab11f5 0x1d6a0a7c14f0afa 0x53c39b819f159e 0xf142b7857f0bc2) (w 0x33341af860307a2 0x13cc27788510c86 0x109c0ed84b70e4e 0x1f243dd86330392))) (q (q (w 0x7260498906829f 0x67a213c58d1349 0x5dc69f88f510d2 0x15be1cd89f889e7) (w 0x1eba319c7c30f82 0x107c291472798aa 0x107c0c185228eb7 0x126446889188eeb)) (q (w 0x1ef23fdc071116a 0x3dc55948059952 0x33e453a87090efe 0x1f1c3e089070606) (w 0x1edc70e87970f6a 0x201e27c84b70f7a 0x38f44518e2f0ce9 0x248c0cf82c70bc2)))))) (q (q (q (q (q (w 0x30ac07b8e0f0366 0x39fa163c4f90016 0x12246a1481984c6 0x2c0ef877f0aea) (w 0x1ccc4a185270f5e 0x1a341cd836b0aae 0x12dc3e387c1120e 0x155e27c87bd09f2)) (q (w 0x300c31c86890e01 0x1dfc373892912b2 0xb1c38c870f0e26 0x241c1cd83f91a2a) (w 0x1ed43e387c10f86 0xdfc2ab853308ca 0x1edc3de84b70d1a 0x76c403868309f2))) (q (q (w 0x44a2abc309029e 0x241a2bac0dd01e2 0x13e40058819058e 0x33ac530868d0d06) (w 0x76c2ab8b63100a 0x1eec18484f9029e 0xb1c1478682858f 0xf4457a84ec858f)) (q (w 0x2eca2abcb170a56 0x7ec3db463986b2 0x1a2607d8b3883f7 0x11da399c5570d05) (w 0x1a4465248078a12 0x29843de48199116 0x53c48482c6906b 0x1cb20e4c1c9058f)))) (q (q (q (w 0x61c3ad472d83be 0x57c71b80d88eb7 0x3482429c0971073 0x2ec40cf8d130396) (w 0x277c29684c30366 0x9846a3877309da 0x76c4c784f90c72 0x130e27c814f05ba)) (q (w 0x1dfc3e3897d0f79 0x1ec4184877916e 0x1ebc43b86d70166 0x35040e9815f1542) (w 0x2ec413f8ccf117e 0x72c5f0827105fa 0x15a427683f3085a 0x130c2ab893d0b2e))) (q (q (w 0x18e40a781db096e 0x233c5e441cb89f2 0x20e43de80970e1e 0x1252138c4f91c3a) (w 0x1c3c4678993024e 0x19c43de8165012e 0x38740ed827105fa 0x2a8a093c4b709f2)) (q (w 0x9c607b8c2b1c1e 0x49e13881270f75 0x1ebc138c0430f79 0x13e419f81270987) (w 0xb1c48381cb0e66 0x49e0e4814f09f2 0x9846a38865033d 0x9c20e5c32f1b16))))) (q (q (q (q (w 0x72c3d784f9067e 0xb1c09381db120e 0x1c020e5c14f0392 0x4940918ca3001e) (w 0x2f2430d839b07b6 0xdfc1fc87c70f82 0x24a446787c30d1a 0x1edc3de88530e1e)) (q (w 0x13e44fe84b708ca 0x72c1638127065e 0xcfc261814f0392 0x72427c8907058e) (w 0x4960bd8e36801f 0x130c341852b03a1 0xb1c483833f001e 0x1eec0e484f90396))) (q (q (w 0x124a007c14f1212 0x1a5470e80b31552 0x2ce38788cf0e32 0x49e0ed87db09dd) (w 0x43e3708755021d 0x1ed43bf81630f2d 0x58e00787b2829f 0x272a0e4c3fd18e1)) (q (w 0x81a0e5c4df09c6 0x2c6c5ec41d18332 0xfc03a80be840f 0x233c1ee848f19f2) (w 0xfec286870f1252 0xfe3e087650736 0x25da03ac1b5180d 0x3ec4e840bf912e)))) (q (q (q (w 0x14c2004271836e 0x67a163cd8f1712 0xb1c18e832110b2 0x49c0ed890704e2) (w 0x72c2ca837f82c6 0x124e34181cb824e 0x13e42758d070ee5 0x277c0b18681184a)) (q (w 0x124c0ed81cb0a5a 0x13be0e58ca08987 0x2e522b4c7a9033d 0x130c0b184ef16ce) (w 0x1ef20e5c1cb0926 0x124e06c803f807e 0x15bc33089dd0bf1 0x233c4ac899b0ea6))) (q (q (w 0x2b14247830f0e0e 0x28a2261c58d0736 0x13be27c84df09c6 0x1ce43a985b71715) (w 0x1634397875f116e 0x20f42b7459587f2 0x10c427787f10b2a 0x1fac3fa87f70986)) (q (w 0x12dc3f687f30ff2 0x100410344c38a66 0x281426142079636 0x76c00781270396) (w 0x13be23589d08803 0x67c2cac771035a 0xb1c18e8321139a 0x130c200890704e2))))))) (q (q (q (q (q (q (w 0x76c00781270396 0x130e1fc884e8803 0x26d22dbc4f90d2d 0x22dc39c8d150682) (w 0xd061fc872f0ebe 0x26d402083bf0e71 0x1c8435e824d03c2 0xd044fc85730a52)) (q (w 0x16341fc830f061a 0x1fd43f8839b05be 0x1fb43f987f90fd6 0x8da020c21f0a66) (w 0x152400c855d1972 0x7861bb81b508ee 0x784103832116c9 0x177c32141e18f2a))) (q (q (w 0x3aba0f0c1e1049b 0x78402043bf8352 0x78625b85cf0b6e 0x17e61bb81b50a95) (w 0x81c1908bab033d 0x1040f08c250bf2 0x72c00785cf096e 0x76c09384010b6e)) (q (w 0xfe41a0897e8083 0x1fc43d7856f048a 0x1fcc3fc87eb0fea 0x14ec32341e18fda) (w 0x130a30dc40108e2 0xf861f083df0736 0x1f22261c201108d 0x2d8c01f46338c66)))) (q (q (q (w 0x12dc0a4803f8162 0x93430d41498282 0x1784403461b8802 0x307417a80fd0bd6) (w 0xfa31cc2c7119a 0x13ac75883cb07a6 0x64321845d0bc2 0xddc0a084770026)) (q (w 0x3c29381e10f6e 0x2c31c824d096e 0x10429381e10c36 0x76c09384010b6e) (w 0xfe25b800f0396 0xfc190831d16c9 0x49c2db852703c2 0x100425b800f0396))) (q (q (w 0x2c575403f8082 0x26d442387390f06 0xe6c12283f90b1a 0x1fac3fa87f10f5e) (w 0x7863f687f30ff2 0xbdc44b81e916c9 0x78461288cd05ea 0xbd2126c4b70b6e)) (q (w 0x34d400981491d46 0xf2c1268a3b1632 0x16dc0f087b707a6 0x30945b24013896e) (w 0x16dc0f080130642 0x11540cf4013896e 0x186e46680be849b 0x11dc2f1814912ed))))) (q (q (q (q (w 0x1edc321801f002a 0x7841bb8c750a96 0x293c126861b096e 0x30941e983cb0026) (w 0x13ac25b85b703c2 0x16dc020803f13be 0x49c00781db0802 0x124a009c7bb0396)) (q (w 0xd3c0a084b702f6 0x1ecc51583190f6e 0x4c1bf87bb0b6e 0x3284009c127001e) (w 0xfe2358e18802b 0x1ecc00a89eb140a 0x3e009852d001e 0x3862009c4591489))) (q (q (w 0x1dc200ac1f513ce 0x3a020c45908ba 0x286c00441418afa 0x1a240b182c70296) (w 0x13e45ff8141177a 0x49e007812703b6 0x2960b882cd0149 0xf441e280151a15)) (q (w 0x58c02084eb002b 0x76c00781270f5a 0x2b5444b400f8282 0x1e5c0b38764824f) (w 0x52630f87b08283 0x1f020a5c06f0f79 0x323c0074167985a 0x2e2453e8d8e8397)))) (q (q (q (w 0x7865f88791139a 0xdfe5c480531b1d 0x6cc18f89e713a1 0x2cc43388594863f) (w 0x4e21e9c293121a 0xf4c05f8e1901f2 0xf44138831f1a22 0x2fe02084f909da)) (q (w 0xc2405f852d03c1 0x72c0b1800f03b6 0x7866de82c6817f 0x58c05f82c7864a) (w 0x2fe0e5800f03b6 0x13b2184c16316ea 0x72c0208557002a 0xc2416384f9001e))) (q (q (w 0x3c0ed80bf02c6 0x3e00789090396 0x3c52280131a5d 0x1065948bfe802b) (w 0x2fe171898d175d 0xaf40048019046d 0x646e741638522 0x76e6e886b28397)) (q (w 0x172451e83c71591 0x26ec00a42c78822 0x1cc03b8c048613 0xc7e13385a680ef) (w 0x118c2f980c501d1 0x28f40018c7c878f 0xf043d943d38e36 0xf063db87bb0f82)))))) (q (q (q (q (q (w 0x1a6452682a90d39 0x124e4dd851a8803 0x29da00dc01b0379 0x209a0dec4170b7e) (w 0x146a276c39b0d9e 0x289432145579d6a 0x140469a8bce8b2b 0x16fe18886648b6f)) (q (w 0x55230dc1e30439 0x1344020463980ba 0x120c24386f08083 0xe6c0ef8e208ce3) (w 0x19646468cf48d13 0x22e428746978aaa 0x1af611c892a8d33 0x1b3e11c82471255))) (q (q (w 0x1af61a38e310d79 0x32fa378ca130c85 0x72c0b180511b86 0x2c841048215128a) (w 0x6cc62a8b77057e 0x1c0603f83ee82c7 0x10ca38dc0f91295 0xdca219c45108ce)) (q (w 0x2e6a1b9c50101f6 0x114632386430abe 0x119e1fa84b90a19 0x186a25ccd8d0315) (w 0x36da30dc32100ce 0x284c52d47218262 0xc00380fe8e67 0x7060e082208ee3)))) (q (q (q (w 0x8860d685591615 0x1e0e541821513f5 0x229a34cc69912c1 0x2c7c55c47ad8b36) (w 0x7060e0863c8fb7 0x191c1c58a650589 0x24a31ec00b08f2 0x1fc63f47ed8c8e)) (q (w 0x1fce0038d5a8fe3 0xd1c2bb82fd0cf5 0x1c6438986e712b2 0x19ee1fc82450a1e) (w 0x142a3fbc3111c61 0x12842c247f98912 0x201e03e8ebc8943 0x375a418ce4d1add))) (q (q (w 0xfc241cc67f0522 0x3a1c11b483d982a 0x7bc15e8b790462 0x2c5419e48538cb2) (w 0x51219ec6550f2a 0x6cc2a541458cb2 0x2196208878290b3 0xfba021c0431001)) (q (w 0x14bc0de48778a32 0x19fc45385c70b92 0x2e20dec4fb09ee 0x1f1a44ec211042e) (w 0x1dec08a48a3935e 0x235e11287ae917f 0x246612b8c571815 0x27c249cc60b0c7d))))) (q (q (q (q (w 0x424167493d8c9a 0xb3e69784468213 0x111e323856117a1 0x29c41538ce11da1) (w 0x6744d742a7888e 0x16944d742a7854e 0xa9e5a482a6888f 0xa9e15388791315)) (q (w 0x2e74011800319b1 0x15fc1e18a768047 0x315407b81629297 0x255e0d28aa082c7) (w 0x150a4bbc24515b9 0x3aea4beca570712 0x23f411a498d83ce 0xa7e0bf829e9327))) (q (q (w 0x3a5a4e5c67f1979 0x29ba4e6c2931baa 0x274442787cf0342 0x78c5048d851afe) (w 0xbcc28a84e503ba 0xc8c5988d950cf2 0x272c3a084f70cfe 0x266c38588f10526)) (q (w 0x1c2e29387c90e0e 0x365433c84b71791 0x19fc38587c90646 0xa4c4e5811d09f6) (w 0x1c2c0678e5c8e17 0x19fc14989cb1bc2 0x226a385c4f909ee 0x197c38587cf89f2)))) (q (q (q (w 0xf72385c199033a 0xaa42f843dd89da 0xae2276c67f055e 0x23215cc67f03ce) (w 0x213e4a881a515aa 0x27624cdc3151c69 0x2e224ecc503030a 0x14f411849dd8caa)) (q (w 0xeac25a49f18b86 0x20401480b68757 0x12d64608cca816f 0x19e2504c4bb0a15) (w 0x3740aa4a118c9e 0x1eec46887c09427 0x1edc3d987bd0f86 0x18ac3f048d18f2e))) (q (q (w 0x94c6594a15904e 0x2a514c1e3062e 0x12942244a3b830a 0xbd42fa8a9101a2) (w 0xa3632a828d1d16 0x6e119801b0461 0xfb41f7839f1865 0x100c28642f5881e)) (q (w 0x12963ba84e0873f 0x146c33b860b0279 0x290625e8494947b 0x1ac252bc1b51c99) (w 0x20c411b424f849e 0x20c60bc84b48d63 0x297e17981f10a59 0x2902536c4f918cd)))))))) (q (q (q (q (q (q (w 0x4dc25741218242 0xc2454441378956 0x1f413e44ab89f2 0x7bc520cad5046e) (w 0x2fcc29689ea94fb 0x7bc0f88b2d0366 0x2aa612b87ae9547 0x23161a788c506a5)) (q (w 0x2ac6326864b0771 0x16222bbc6910aed 0x16ea559c3af03e6 0x15dc71846f98df2) (w 0x2ae60ba8d1c8aef 0x26e08b809b0229 0x143255fc12902a5 0x9c0054ac19746))) (q (q (w 0x75c248402788f2 0x290c4c744918c8e 0x366c36c8a8101fe 0x22c047804d0206) (w 0xc5c63782091b72 0x12440cf8b931b32 0xa1414882930c86 0x75c56a44918032)) (q (w 0x1d9236cc2bd0c8e 0x1e5c3e087b70392 0x16c3d087b50f92 0x34dc48a81910cb6) (w 0x84410a87c302c6 0x645bb8b4914fa 0x21c022804d00a2 0xd6c6c841c980fa)))) (q (q (q (w 0x8c248ac6470ace 0x72448a8a7d9a0a 0xa1414882930db2 0x72624881ef057a) (w 0x29f61428bb914f9 0x190c759891f1b95 0x29f4142819f03b6 0x72436c82bd03de)) (q (w 0x226a0e4c07d010e 0x1b66490829301f6 0x25643e18c910ec9 0x20d46dc8352923f) (w 0x22c2490c15f01b2 0x208a458c347118e 0x2e2c3e448238c46 0x231e3e087b70f86))) (q (q (w 0x8ba564c2451369 0x2952565c8fd1bce 0x1f243cb84bf0402 0x147a56fc7bb0f86) (w 0x4f2574cbff02fa 0xa4c3ce4aeb90f2 0x29f60f78a7c8f3b 0x372a582c12d1b6d)) (q (w 0x20fa583ceb3169e 0xa4c76840e781ce 0x1b640f789451617 0x20245d58ed0962b) (w 0x14c458a804d0392 0x14ba58ac2930db2 0x214c3f7846f077e 0x1b6415e829316ea))))) (q (q (q (q (w 0x1b6400180ff162a 0x116c22643bf8522 0xefe1df87ae8fdf 0x1b6415e86b317b9) (w 0x75c48a48538f5e 0x191c0e48945045e 0x1b640f7879d057a 0x7be3d788530393)) (q (w 0xbac4048a4f12a5 0xefc07b829303de 0x7be3d781c90db2 0x53c1dfc0f71135) (w 0xa4c404812d10a7 0x2c560af834f0db2 0x182c32381d9165d 0x2c5e0af814f0c86))) (q (q (w 0x56417b83d51625 0x2c74272812d1422 0xa143278b15162e 0x57c1a7879d0db2) (w 0x17460885249627 0x4b45ff815900ca 0x53c4618642962b 0x57c2b281d9162a)) (q (w 0x156c58a88529187 0x2c4c32388c3122a 0xd3c3ce86d90526 0xefc490485382be) (w 0x3b421dfc29310a6 0x16a40cf8853949e 0x3b42461c2850526 0x182c461835f0ab6)))) (q (q (q (w 0x284414986470c86 0x12860fa84a08c17 0x1edc3e18bd50f79 0x214c0cf821d0472) (w 0x15341df82f7008e 0x190c33684b70c8e 0x193c142879d0c16 0x20221dfc2930db2)) (q (w 0xefc17788c390a6 0x190a177c6d90526 0xa4c42943bf960e 0x32fc237854a90a7) (w 0x1ef40fd8ade960f 0x190c6d08b138bee 0x191c0018b070a9a 0x18c1df4b158a62))) (q (q (w 0x67c48a8b15025a 0xaf4142829310a6 0xefe177879d0db2 0x1f0c3de81fb14a9) (w 0x153432185f70f92 0x2f2c3e148538f42 0x16142c5885294ab 0x2c7417b8055026a)) (q (w 0x191c1df865903ea 0xbbe3ce86d905de 0xefe07f8c111511 0x1e7449b834d1b72) (w 0x190c6e5835d1d66 0xa4436c800305de 0x2c346d1858490a7 0x162c100865903ea)))))) (q (q (q (q (q (w 0x1f241888245154a 0x7bc3e187b50f2e 0x190c7598d9b0f3a 0x214c14982850db2) (w 0x27cc09689a090a7 0x372c759885308c2 0xbbc3ce86d90c86 0x1a02305c60b10a7)) (q (w 0x1594250819f0e16 0x138432186470cda 0x214c327860b09ca 0x1e7436c828505de) (w 0x2c27e80fe85df 0x182e00186810943 0x2c4a385c7ef0c85 0x1a02429c6470a9a))) (q (q (w 0x214a4d0c2ef05da 0x87c30586431186 0xbbc17582ed0522 0x1e7414986d903de) (w 0xd1c48f86e290a7 0xec3a387b70086 0xc5c1088217031a 0x21542978a4f033e)) (q (w 0xd6c1ae842510a6 0x2c49088c31b96 0x190c323854d1342 0xbbc17582e905fa) (w 0x1b643ce81ef043e 0x1ef20c6c293050a 0x32643e187b7109a 0x21d4490484d8f7a)))) (q (q (q (w 0xc94323854d109a 0xbb4305818d0632 0x1e740f7821f05de 0x147a0c6c2910db2) (w 0xbbc75a815f0f9e 0x2b0a305c293031a 0x1f243dd8e31097e 0x17dc3e187b50f2e)) (q (w 0x13e44a948538c86 0x36dc4f9855d10eb 0xbf4305864710a6 0x190c6cd8e6f1b96) (w 0xba475a818d050a 0xbb4149879d03de 0xefa0f7c2ef05d6 0x7bc49b88c5030e))) (q (q (w 0xc3218dcb06ba 0x1b643ce82ef1d6a 0x7be0c682930522 0x202452788750d01) (w 0xbac176818d03de 0x63636c829305de 0x22c20f7cc990f79 0x1ed43e487bb048a)) (q (w 0x18e2177c7c30f7a 0x57c4028b63025a 0x1ddc6b6883e877f 0x1f240f784c28c17) (w 0x1f0c3db87bd0f6a 0x57c0578b628987 0x26dc1d7853090a7 0x24043d7487598ba))))) (q (q (q (q (w 0x245443a80ff126e 0x191c6f8834d03ae 0x6343ce80030526 0xaf436c84911596) (w 0x2f7243ac291050a 0x25d4582818b1476 0xc6c1a78d1f0c9e 0x2e9a461cd1f1392)) (q (w 0x28f407f84e1099e 0x36e446184fb126e 0x21d4327831b1a3e 0xa4414984911596) (w 0x1b6400182bd050a 0x223c43b4491831a 0x19b427085650716 0x191c09e85570a36))) (q (q (w 0x13ec321887911b6 0x2c28080fe8aaf 0x1a0400186b30acb 0xa143ce84910aae) (w 0xaf436c818d0526 0x2f72359c64f0522 0xbac40486ad0aca 0x155c00186b305d2)) (q (w 0x1b643ce818d0922 0xbae1498291050a 0xd943df8c5d1135 0x2dd41498531057a) (w 0x1d042b24491831a 0xf6417581c90922 0xa4436c8003031a 0x209c1228456831b)))) (q (w 0x21520e4c82f1052 0xbae33f81f51322 0xa4c22bc5011135 0xb145a481ba8923) (w 0x155e0c6800316ce 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,220453289410566),(5,123160269013145),(7,1094496220117393614),(8,114910240563337),(9,69521425977623634031263944),(10,69521425977625283432923336),(13,8486322025807343861928),(17,338961285193288524616416903986833167540366),(19,968382783214002326),(27,596751179678757247349001887889),(29,515043509127709532471063355532),(31,8966122040751407194295),(32,73148535495879095664435357),(33,8265145753304180457519),(45,465519862336850895076083253388),(47,72845418363038630533013646),(55,83569393803297),(56,136355549462640),(58,1040428282691068039),(59,792726998207307791),(60,60453043209722499517513862),(61,106115153797167),(65,113809252556943),(71,113261375783055),(72,117659959230615),(73,136354341593271),(75,871584749913088801011032358944),(76,16711655605),(77,689133216293068943),(78,138554573168781),(81,71334740848004539675189385),(82,279803768724178326555627741209),(89,7160309633862123166515157277311035),(91,62870636662092568835793031),(93,139105000104109),(95,309521584070553912365539541018),(103,1126033512673271955),(105,73753441132048326315131060),(107,136355549724784),(108,123155504037921),(109,11621863147636018077725),(111,64383048328715367900954771),(115,8855446079355061403737),(128,619041052225933267771888025754),(129,1139516821147566234),(131,8855504605810728960144),(132,1116998272919207993),(135,11843890687883350868028),(144,12765583798203610259485),(146,869298093920854161),(147,73449143430113391803678854),(153,16644825307),(155,619037123143232545580559597714),(157,119859250954395),(158,123709286916303),(160,85771571175457),(161,12987016787981637378080),(162,1058448728716075162),(163,126455515504777),(164,1491065),(165,123155503390753),(167,105563586494497),(176,85772108693537),(177,599232802081089613953951441049),(178,85772108308513),(179,128657490829387),(180,14899699826),(181,41875144472763757057525538908229812372),(183,1089975026156232870),(198,1121499123834839191),(203,7140032177226632345236223594078240),(211,792729753027223687),(220,37783396411922745173213213),(222,616567288468599684212614488240),(223,132504104444049),(224,6125540257300004097690147737665578),(225,106114214764689),(228,7464550728467797764602884818214959),(229,824254950485975175),(230,36271648864101102483046444),(232,9298244509318174343337),(237,8228090126223656927371),(240,9224466514930870706333),(247,138553499271261),(252,72846488427326089379152024),(253,131955220553809),(256,131957099831405),(257,16175128691),(258,309514329630138468605683433504),(259,75566829690313692289409158),(272,72846303851798961763590289),(273,130305081442477),(275,1360178899841269774),(286,106113610784913),(288,7121285473553336770593),(293,29319882544340230889340957),(294,8228090128972100378763),(295,111225787599529899735916561),(296,33851841631294956146851856),(309,8634085150470546735193),(312,8966158069546815512711),(316,1080969475564880016),(317,16712007797),(326,8966135555948537143477),(327,16309379303),(333,66800715464475091397607563),(335,123708011552925),(336,6368958884011645846577117779017768),(339,139104932995279),(348,8670987650767506497709),(349,1094503917571096746),(355,40047740026388273502070911799865704624),(356,12987156399570354298912),(357,136905507012789),(359,599232500440088164236923617480),(360,824254950418817166),(364,8117436682278578372756),(367,4685546137609459657245335354990652),(371,1121529913449144499),(373,76171182131347190804078731),(375,5111761499046967472956934208217120),(378,69823657423518442399604878),(381,9224214307853374275723),(383,36573953939340721308172335),(387,309519165923766794971609792538),(388,69521536662594974585045192),(393,106114483200145),(399,9187564032779745763501),(411,1135012671898730652),(412,4969668254878025504528283556118557),(414,5050921696969258661389631197773978),(416,7362824205291480153206371719323709),(427,220457719136328),(433,8486484108109022879815),(434,1982567),(439,981896331680506002),(441,118211393020039),(447,9224466514930870706315),(451,139104932921458),(460,69823841904471627846181014),(462,309519165923789298674753200160),(463,12987016787981905428497),(464,1900664),(468,106113073422369),(469,9224430503177825673370),(475,1900774),(479,67707963330605608711839777),(480,579421832443623279609919275055),(483,4949509650462526613257892293476504),(489,41709275021118511611942471505983168712),(493,12322906976431257542726),(494,827014676889547573699134742542),(496,827016490425324027076103684110),(500,8892330559207405863110),(512,599235825281127407009559593128),(516,9298244509318174482601),(518,1121528814205788361),(519,116562259992721),(522,8892389111500119351435),(525,136904701436071),(526,132506252378321),(531,896306371543924372040243961903),(533,1080987069898670224),(534,1008923428546789520),(535,1080987070167130256),(537,4206258514807447158802),(546,1094498968963309715),(547,139104932995309),(549,5071201630390932446635635437158546),(552,136905372623052),(553,100617461899411),(554,1004405532851937419),(555,16242172111),(559,132506721984685),(563,12986944727088460570656),(569,8191322758108935299219),(574,76473524289237686538436789),(576,1008923974476701785),(578,12987052816778052313120),(584,1004416528907952307),(585,1013431976647590088),(588,136355146809450),(589,9335174024610325127337),(590,8302034752697259393227),(592,67708074132660094283956358),(594,9335065933273814474897),(595,9298028311793626349724),(597,8486515702034012422344),(602,1085491220153893021),(604,67707778822627528040218768),(608,9224214307853374431371),(609,5111761502069503500065468852854816),(611,1089998115900416169),(617,1139544312226996437),(618,66196547657538609962229900),(619,139103053766856),(624,139103322218696),(630,1094497319091937461),(631,73450471757835527735664806),(632,9039985566143269421200),(633,106114617417881),(643,9187519002281499877529),(644,75567051303474946020884679),(648,9298122867041077305433),(668,12766200854575686836306),(680,37783212016547851070570576),(681,1621361843598065703),(683,75264524443927941775474827),(689,69521425946094034700296326),(690,67708074078616898755510406),(692,9187564032777866510481),(695,109412398870107956041179215),(696,13356005721448725102634),(698,7932820613957418115208),(699,279807093454649707523289243680),(700,9261287961978067312778),(702,1925302),(707,7896044216647773003834),(712,14020088509751536353357),(714,1121512318175731862),(720,1058458625931436205),(721,76473782548146221928120477),(723,9187564032779745624237),(725,76171182140358783877128334),(731,1040449725315276938),(735,14020088509750529499165),(741,9187564045424129376432),(742,1491059),(744,4612203982417885093917),(746,940939013525403965817992208413),(755,1035928531555983534),(756,118210050842771),(764,1040455773166362759),(765,623997044361407791257596911796),(766,36272091640008663909163026),(772,8966135550450710536373),(773,1080987069696835665),(776,75567014414489848808702132),(781,71333523232276441975726225),(790,14462787848422581518390),(793,109417084915129649931706447),(794,9335110968169301704872),(795,105561505374267),(796,66496823744058005491163275),(798,5050914272049622655655553451368598),(823,75869282762882203075977389),(824,1837521980254421017),(829,344407298648310674709989966279444238032928),(833,2031846),(834,216055242899462),(835,71032730835103358228185226),(836,264946674421302480245042307086),(837,7708226831593123118503808989888592),(838,139103053611165),(839,224853617901608),(840,3023169),(841,62262631504483561375055886),(842,3547451),(843,76171588022775454071480489),(844,240186966941167111731060932625),(845,1035937327380496551),(846,73148498426729119549341864),(847,16242229369),(848,9298028310144358809756),(849,102816619585650),(850,134706416558269),(851,16644980966),(852,626446022704158281875865084041),(853,623997044324487282614945054891),(855,14757935753601934344246),(856,932341341542989970),(858,1058442681200550027),(860,18943669410322057190275958781503733807),(861,3350823),(862,96722588789153246367678496),(863,19647258394225192691089440),(865,40213812376410794262656290877009477778),(866,34155991687194967395319822),(867,118211460325511),(868,1982646),(870,132505379938449),(871,1040432126820229137),(872,3383611),(873,85771571437601),(874,75566497671438364191400110),(877,106115489980585),(878,68010231737543660301041803),(883,3547457),(884,1085491220154384596),(885,1013431426891784399),(886,3219811),(887,36272091640008665385730100),(888,136901480063142),(889,123709488251030),(890,106390084321065885076029457),(891,132506252443855),(892,34156139261164601313984526),(894,67103057766500568564629638),(896,8191291231262276198539),(897,73752592532275843088703636),(898,3416411),(900,3514715),(901,1121529362753675410),(902,1013431975909368011),(906,3023201),(907,619043167846117597221704130699),(909,999917329071923347),(910,1139547611231699122),(911,120410953375858),(912,75565944242092355244851357),(913,2957607),(914,36271648864107700828045351),(915,127005875159086),(916,3023211),(917,32644945066125572801159182),(918,264948790484262719457119920175),(921,9187564043223428407462),(922,33853944816845430664527916),(923,136902151053472),(926,1139544862318485724),(927,73448995856160252103032966),(928,15101321294),(930,72544146395566073112510632),(931,1080969473349263407),(932,11585118278274758623261),(933,1418702609883955260),(934,707145415577936006),(935,103915929870504),(936,11806208973589243494429),(938,3416445),(939,133055269535772),(941,1013431975439507601),(943,3383659),(944,1008889889078911009),(945,117660026577075),(947,864786795631353905),(948,30908242657111673064529238687224348704),(949,6752319075129433923726),(951,133056343687246),(952,117657945956491),(953,132505983885488),(954,1013431975439179921),(955,1080977169931051089),(956,14967070816),(957,134702188167317),(958,76473782561672416254722225),(960,8486371572000851640494),(961,1121528813870252205),(965,1103514962096447634),(967,1058466322848465038),(968,1099011914909311159),(969,1117015867252736089),(970,1121529911972421813),(973,7084252354570109820987),(975,128105185681579),(976,1135030266030686301),(977,76170628670473784838586524),(978,16711999600),(980,1121528812594897041),(982,9187564045425672847533),(997,70730351783723065471516810),(998,8264925050529462878257),(999,16242188511),(1000,1080959577744744497),(1004,16644751542),(1005,36574175444396339576037408),(1006,9335178533709792256157),(1007,15436529779),(1010,16644980918),(1012,138555109589116),(1014,127558248571063),(1015,1103514964244193426),(1016,62871780292669494613074056),(1017,96768768565387),(1019,96718677764131256539545629),(1020,12987052816778924392473),(1021,41210936227060913407693608500800741408),(1023,106115422855328),(1025,119857237680263),(1026,123158188490785),(1027,842269349196734603),(1029,1013428127551529110),(1032,120410953375847),(1036,34231515393912578560979619022712987680),(1037,16309248215),(1039,869289297358094493),(1041,123159664549984),(1042,15436791990),(1045,16644980950),(1046,8634098644228005576842),(1048,1085491220153868441),(1049,37783101309046414865981457),(1050,123158188458017),(1051,136354073067610),(1052,1004405533523132563),(1053,133056343834720),(1054,70730351783723065270190218),(1057,1094498968963571890),(1059,279807093454708262015361998880),(1060,6936818040514165268627),(1061,1121528813467541680),(1062,5111761499046967536049113386049568),(1063,510089633608674139846841860230),(1064,1135030266232520905),(1065,67706930240855147390500897),(1066,76171182131347188388020378),(1067,1013431426086076573),(1068,1040455772025577647),(1069,1139547607406141609),(1070,133605361377478),(1071,16644882646),(1072,968358042658816138),(1073,1117024664621293736),(1074,9187564043226247192749),(1075,783720353071489158),(1076,106114617516192),(1077,16711999689),(1078,3383599),(1079,83022926962826),(1080,2892091),(1081,131951059804241),(1084,16980582613),(1085,1117021915708154070),(1086,71334740879533037279838348),(1087,954876934080757899),(1088,12322861933837510909966),(1089,9335133471322622247056),(1090,100617059221639),(1091,100617059246215),(1092,76171182126839190646915119),(1093,11806425149669892284448),(1094,123158255820847),(1096,16644882614),(1097,11142315338119512449038),(1098,11142887365099632590862),(1099,1094477525801844870),(1100,132506252337312),(1101,1982678),(1102,7674696810111240904840),(1103,15772475606),(1104,8892366588004559020166),(1105,139104395559032),(1106,19647258443765338347929626),(1107,1121528814205984944),(1108,123709756276893),(1109,1044962122311065775),(1110,37782916796570231252451357),(1111,134704335896755),(1112,309520072249192106574746091552),(1113,4726370957172189611122971573862534),(1114,136351656935452),(1115,3514721),(1116,2892097),(1117,1445708812874547232),(1118,1491047),(1119,9039710828422380069014),(1120,1085491220154228896),(1122,136902151200928),(1123,111230473644551600941629537),(1124,37783211921949165393018909),(1125,120407060603014),(1126,102814874558598),(1127,3383643),(1128,594281949282553230761127018528),(1129,27808651491857247890653210),(1130,3416379),(1131,1360182748199043086),(1132,109412398870107956040917039),(1134,1040449725382910154),(1135,128646820257835),(1136,1040432131049119914),(1137,29319845722916825407553568),(1138,16712098005),(1139,1080981022584717456),(1140,7121280982050149761170),(1141,136353267761230),(1142,117660630564928),(1143,1753270),(1144,3547439),(1145,7121253956603356496011),(1146,869290946961080477),(1147,138552827887740),(1148,1040432131183337622),(1149,136905506521255),(1150,106114953126063),(1151,136353804664890),(1153,2031830),(1154,2031671),(1155,2031798),(1156,16980582643),(1157,1126006022265520301),(1158,1004406083547447435),(1159,1589797059895279630),(1160,119859250946183),(1161,999919528229396627),(1162,623997044287575755326783643816),(1163,136352328237120),(1164,1085495065290580110),(1165,132504104698031),(1166,986402131471908998),(1169,74962256293718160435437736),(1170,16980361435),(1171,16779059407),(1172,3383631),(1173,127005875372078),(1174,8523395679382549422222),(1175,139104933011688),(1176,1504315530608689166),(1177,9187528005075795230806),(1178,8892123369431062618246),(1179,136904298733721),(1180,139104932921557),(1181,103916131229862),(1182,626468390230195155961357385932),(1183,8523265060698026549423),(1184,9224362949183415115915),(1185,1044962120432017583),(1186,1040432130981970062),(1187,1134992872366907451),(1188,116560246309013),(1189,75566571647587286204948686),(1190,9150670557827942449320),(1191,1130538209128112274),(1192,869295345141883022),(1193,16242229462),(1194,9224241334399477915818),(1195,100617126535337),(1196,3481969),(1197,1126029113016426669),(1198,623994324020014200917109104779),(1199,123155772473377),(1200,11806208971939372072977),(1201,60452489807400288096747654),(1202,136355750830259),(1203,6494024117452704669832),(1204,1135037413930442924),(1205,9298244509318241452204),(1206,842273747377684630),(1207,8191340775257230852246),(1208,37783211921949166198521888),(1209,932325396946477190),(1210,98967926169768),(1211,34155991687204313848209440),(1212,19647258394225192691040270),(1213,69521425946094037854437510),(1214,8560329705974331482318),(1215,37783101309053563100954672),(1216,8633913992245169733770),(1217,71032878404550149321121931),(1218,76169447916702588443394204),(1219,9298244486775166017692),(1220,869297544702058646),(1221,132505379938511),(1222,1058442131310518414),(1223,123158255820974),(1224,1126029114626760843),(1225,869293695874416782),(1226,73450730043779957829255368),(1227,1126029114626662539),(1228,1089973376687399081),(1229,8228117154419162128559),(1230,32644945066126123295170586),(1231,103915594293390),(1233,16980025464),(1234,109411771653779054783848495),(1235,3416427),(1236,16980582514),(1237,106114617548957),(1238,1080963428250927248),(1239,139104932995244),(1240,14020088508102268911676),(1241,1094495120404332698),(1242,13577366650333239574576),(1243,1040449725315760270),(1244,968390482010407111),(1245,123709890977992),(1246,1085485721589465289),(1247,8855301946026721869968),(1248,106113677893728),(1249,121510196502728),(1250,106696890622551815101317200),(1251,2039913),(1252,16711557289),(1253,1004405533187612826),(1254,1094477526070419594),(1255,68010268676080447706546321),(1256,1094477526070509718),(1257,123709957972128),(1258,1094477526070542490),(1259,128105386942614),(1260,67405658187815296762749081),(1261,8191286722711960797323),(1262,1094478076094898330),(1263,1126033512673812693),(1264,9335146994218279608473),(1265,119857236893723),(1266,136905573867689),(1267,118209782145162),(1268,9224371956382669840538),(1269,1094498968359362743),(1270,8966117539901095993546),(1271,127007620407462),(1272,72846377854976078946623658),(1273,8855450587356829696157),(1274,1135037413930541228),(1275,1085497268139204788),(1276,13356005721448725102666),(1277,1121528813870252208),(1278,106115489833113),(1279,9298244509318241820880),(1280,1130532713315066002),(1281,1126034609567867050),(1282,16309272763),(1283,1126034062429536370),(1284,12987070831177367224352),(1285,12765709902292852490266),(1286,999913480378343563),(1287,1139516820207960209),(1288,1139540462862303419),(1289,66496823744058005826723980),(1290,128657223237738),(1291,13577312604388730871887),(1292,61057026490673648194666635),(1293,8966176068551893532811),(1294,136904701542604),(1295,38884462646547523806025379523173154863),(1296,106114214789265),(1297,1035925232752582790),(1298,1103497919666249878),(1299,69521167673662057521266822),(1300,1126006022265495725),(1301,106115422724249),(1302,16711590067),(1303,309517654212968340240143351840),(1304,309517654397557380915957006361),(1305,1085468127255666827),(1306,1589839395724034140),(1307,39216688545572550453213186462837874828),(1308,16644456598),(1309,1004408831453962393),(1311,133605092679827),(1312,594269253753459172555980325003),(1313,123708011675801),(1314,8486502191235264528584),(1315,16980582487),(1316,7932924208295196156042),(1317,623996742240588306150480822446),(1318,1035928531555958952),(1319,16711999657),(1320,8597218688323167076558),(1321,9224493566767821938869),(1322,72543813804668712628379680),(1323,1040445325121503367),(1324,1040455772629557383),(1325,136905574195431),(1326,1139547611231781084),(1327,75566350250608711869808815),(1328,105563317608481),(1329,623994322211679260863409545230),(1330,1080992019110232231),(1331,1711504755987808316),(1332,9224493566766748197045),(1333,76171551124784806201295058),(1334,139104530211031),(1335,11142698173774585741350),(1336,136905372369068),(1337,75566055066682432951656587),(1338,4464548965583463874585),(1339,75566571647587286204924108),(1340,1085473625149415592),(1341,71032767724081858169102478),(1342,72844680538322124993249419),(1343,98416425255046),(1344,127008023134415),(1345,1121528814205984976),(1346,114852565058373787260248124),(1347,12282380423),(1348,123709823836368),(1349,100949475383920686996774982),(1350,34156139261156903793066016),(1351,132504104632497),(1352,1126033512673747122),(1353,70730683825120790760251596),(1354,139101174358189),(1355,9298244509318241714380),(1356,76473782561672416254984396),(1357,4612172457219889520669),(1358,1121529914053157077),(1359,5050916748228279694518374927663136),(1360,100617126535334),(1361,8965959893570219761815),(1362,9187041560790433234992),(1363,8458383848191200402402953375744026),(1364,132503030833198),(1365,619043470225141949867704639634),(1366,1049465722005545138),(1367,9187577554025263325362),(1368,1139548708125892746),(1369,9224430507025914781835),(1370,1094477526070583465),(1371,138548934877277),(1372,7416298266895443984529),(1373,1094498419207758029),(1374,8523395679382683443335),(1375,56826413324833400558870668),(1376,34156139337732942207516704),(1378,309519165923766794971811274812),(1379,4612208486017445355549),(1380,111225787599529898595065903),(1382,792729753094414482),(1383,106115557032093),(1384,8855306445777454497936),(1385,13577366650333239771216),(1386,96768768655499),(1387,626473226929687874697927688392),(1388,75264524642109967228846280),(1389,2039925),(1390,34155991687204313848217632),(1391,623994323983066633284170350672),(1392,9335178530961013219501),(1393,132503232192657),(1394,11806461196059701379097),(1395,14020088509751939129436),(1396,1013431975372103825),(1397,1139547610023600335),(1398,8929224050653896802502),(1399,1121523315976626377),(1400,132506990485680),(1401,34155991763778153507848224),(1402,1139544311555875029),(1403,999917328065290393),(1404,127005875314838),(1405,1094475326778867880),(1406,1491031),(1407,5792966772361025167496),(1408,8670969628123867521163),(1409,37783396411922745173442592),(1411,69823805015482129299202182),(1412,8966104026352293486731),(1413,126456388051123),(1415,7933054815431893917832),(1416,9150666051479267508390),(1424,1089973376687440038),(1425,1058470171944280203),(1426,123709823836320),(1427,8929224050653896777929),(1428,8929264585249767743689),(1429,9298244509318174605513),(1430,133603213631654),(1433,9224471048768947134642),(1434,121510733349021),(1435,56825306493165181198278796),(1437,824257699600760999),(1438,9335052420824926757018),(1439,1139539913509257386),(1440,1040453574143320214),(1441,7084391982655930638369),(1442,1121523315976560841),(1443,1040453574143172743),(1444,16712081639),(1445,8892389116998885998797),(1446,62871558931738411075223692),(1448,1139541013624946888),(1449,11806479192865622130720),(1450,8597223191922794225814),(1451,8966117539901095518355),(1452,11806479192865622065184),(1453,9335173999871112151206),(1455,4908912643605202254936924618899590),(1456,14966014038),(1457,123158188392481),(1458,136904701280428),(1459,16712081577),(1460,761196308224721041),(1461,123709488210123),(1462,1884275),(1463,76171514204273412018962632),(1464,4807475826508591366795195292188810),(1465,139100905865373),(1466,15772401851),(1467,127005875372207),(1469,1040434330542112918),(1470,16712097973),(1471,16175145142),(1473,5050916748228279694518374927654944),(1474,9335178535360200933549),(1475,70729798237272470224715911),(1478,554655171795265149568866713736),(1479,53199119357155448965939336),(1481,106115422879917),(1482,8966153550553756844200),(1483,1044962122311327951),(1484,134702859387048),(1486,9187564044322335940742),(1487,1139547611365736648),(1488,1085496716772614289),(1490,999913480378474635),(1491,1089990971021189321),(1494,8265010636517455102096),(1498,15772475506),(1499,824255500577489065),(1501,1139548159443640499),(1502,1094496769671618707),(1503,9224493566767822184658),(1504,9224493566767822201045),(1505,9298244509318241714379),(1506,76171514199766512648708300),(1507,1094477525197996179),(1508,12766200854575686836250),(1510,9187564043226314367183),(1511,1040449725315235974),(1514,34155991763780352463994912),(1515,792729752087707782),(1517,1094495120404373705),(1518,16980361403),(1519,579393721486745410181135597585),(1521,16980582581),(1522,9335178538107838890165),(1523,134705007132872),(1524,8191291231262612177035),(1525,869298644482097320),(1526,16309379294),(1527,8966131047950527881366),(1528,9224466535823470682259),(1529,116009685147786),(1531,309519165923712737481087778833),(1532,619040749994482874311962640523),(1533,1121529914053157045),(1534,37781330205425513064038426),(1535,123709890822301),(1536,1013431975909327005),(1538,96768432914478),(1540,72846377854976078946623630),(1541,1085463729074946190),(1542,8191286724913870004363),(1543,69520134529876093897367686),(1544,9187559527530716823696),(1545,1044962122311000233),(1547,111229772407008091563630671),(1548,8302034753246746378385),(1551,8117414157133615882380),(1552,1139548159443607725),(1553,128106460790951),(1555,1040428282691272873),(1556,1049465170840576134),(1557,1094492919233421465),(1559,544755278406032920444406988938),(1560,1135009371148263485),(1561,1040448076048335047),(1562,10403111055),(1563,8633913987295756763182),(1564,127005875298350),(1566,1126024165750882418),(1567,13577312604388730609711),(1568,96768164479022),(1569,113811198722191),(1570,113809252540462),(1571,999917328065159306),(1572,475406758186895072525885374481),(1573,79172421034033),(1574,15772401883),(1575,75566829861463123251609746),(1577,73450582456316567458594962),(1578,127005875363990),(1580,11806208973588706598929),(1581,623997346519053195675186856106),(1582,1040455773166624934),(1583,9224358438986180673678),(1584,1040449725651321031),(1585,69823804979453883109982342),(1586,76171514204273412019036360),(1587,16980533470),(1588,16980467934),(1589,83567246057489),(1590,127008023109782),(1591,132504104689837),(1593,8966158071747718054092),(1594,127008760782983),(1595,96718677547955175890878481),(1596,1121528813870399654),(1597,601707171629732799402598613145),(1599,62870046285209169762017416),(1600,9298280541963685331113),(1601,968374537145409671),(1602,1126029114627170474),(1603,79170139185167),(1604,113259361722383),(1608,13577312602188029493265),(1609,1884247),(1610,1884374),(1611,1753191),(1612,138553095626845),(1613,1914091971288039472),(1614,1884215),(1615,1925175),(1616,1884342),(1619,85768417058849),(1620,105563586043937),(1621,1058442130840731787),(1623,1562793056464879630),(1624,56826413423925238221193362),(1626,9224218816400871252141),(1627,1925241),(1629,824256600088977543),(1631,8523413693231168536710),(1632,1094503917571063974),(1633,995415378779332754),(1634,7416311777694326096007),(1635,6862977020473640075402),(1636,1094498969097773234),(1637,1013431975372128413),(1638,16711917781),(1640,1040455772629491847),(1641,12322906976431257542670),(1642,1094496769671348371),(1643,37783211921949165929889821),(1645,71032730812578761746538634),(1647,999917328870809801),(1648,1139547611231781052),(1649,12282093703),(1650,1135028616763613340),(1651,1414215499172503602),(1652,1013432525933666450),(1653,14967038048),(1655,8191322758107861549202),(1656,788210208870621318),(1657,96217066512527),(1658,1130531065322496166),(1659,1139547610761887858),(1661,123709286916241),(1662,96768768532615),(1663,130304208887976),(1664,76171514204273412018692263),(1665,8633913992795529773222),(1666,1085466478122492072),(1667,132503232192687),(1668,11585037196439035723823),(1669,1062978720112394410),(1670,76171514204273412018700455),(1671,75566534695549045161828491),(1673,130303873360038),(1674,12987016787981905813536),(1675,1121518367436062921),(1676,579425760714622238660811366566),(1679,139101174456496),(1681,1982551),(1684,1103505617925578959),(1685,8486515702034146640072),(1688,13355929156955920621615),(1689,8634098642579275219111),(1690,122060220260487),(1694,896308694488260742),(1699,139101174407344),(1700,1139516820409385128),(1704,981899631557959818),(1707,16711819465),(1708,309519165923789313519502458912),(1710,123708011454480),(1711,106113677393936),(1714,72543851211627149206864016),(1715,14966972506),(1716,2072758),(1717,824254950284607626),(1718,8265069165717538734161),(1720,100617462005907),(1721,1121523862846480534),(1722,1053967119656853683),(1723,76171551088751611135492266),(1726,9003105609138784846002),(1727,13355924648408021327914),(1729,16779059419),(1730,981870491076845706),(1731,9224385467731911721114),(1734,118209782366361),(1738,9335119977016817238189),(1739,8191349784655643107526),(1740,106115422871725),(1741,1135041812513841332),(1742,7121294495598079500455),(1743,75564985011400523086422183),(1744,14899962043),(1747,102816485367922),(1748,106113677795424),(1751,1094502817254269082),(1753,1126034061355532402),(1754,824254949345083530),(1756,7121285486199533084817),(1757,846779546565165170),(1758,133603213631623),(1759,842273747176325270),(1760,842273747176317063),(1762,100615582834826),(1764,102814740168732),(1766,932341891634380939),(1772,846779546565165203),(1773,118209782145048),(1774,76171551088751611135533226),(1775,131951059410991),(1777,118209782366355),(1778,127005875388591),(1782,16711491751),(1783,136901278662823),(1784,12953559227),(1786,1884281),(1787,1753203),(1788,15101321331),(1792,7932924203346387214481),(1793,16778977487),(1794,16309346410),(1795,15503081578),(1796,15503638697),(1797,1094495120404078731),(1798,1657461559653957680),(1799,100617059377302),(1800,9224218816400804126867),(1803,139104932995265),(1804,133603213631638),(1806,85768014356507),(1807,139101174407328),(1809,11142887295272188502054),(1810,2031731),(1812,133605361377430),(1813,1094502817254269129),(1814,1094495120404390089),(1816,11806425149670160719904),(1818,8228117154969186394287),(1819,869298093920878737),(1822,1067480117562171565),(1824,6936696433977169379421),(1825,98967926202513),(1826,1837537373954220104),(1828,100616455266439),(1829,127005875183751),(1830,932341341542989959),(1831,837770148085809267),(1832,747804643539490373091471999016),(1833,8523413693231168536719),(1834,70729798237268071574225031),(1835,102816619348082),(1836,9224457533572286881962),(1837,123708950970513),(1838,75566829861467523177136274),(1839,9187573055923462873297),(1841,1013431976177434769),(1842,76473782561672416254763189),(1843,1085473625216540847),(1846,1013431976714731727),(1847,9224385467731911786650),(1848,1139547611231649980),(1849,9187573055923462439080),(1851,73450914551752541345202310),(1852,1085497266528444561),(1853,1126029113016328365),(1854,2031851),(1856,13577348635934797013040),(1858,1013431976714248337),(1862,8228216246803560079508),(1863,15975934312411535114254),(1864,100617126535303),(1868,8855491099955487432747),(1869,19647258389718843613388814),(1870,1121528812326486185),(1872,1139516820140916896),(1874,1121528813870096557),(1876,14967070798),(1877,9187527987483609186358),(1878,1049431081818857606),(1884,1121528812259319953),(1886,842269349196734606),(1887,792729753094332555),(1890,8228094636421025251474),(1893,23878683284360327426474001),(1896,1982694)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2521952 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x155c53e81b31615 0x76c0d98d0c8aaf 0x634142829312da 0x1ace0c682c48d5b) (w 0x1b663598b7b1a01 0x10a3cec18d0526 0x1fda3fec7fd09f2 0x24cc41781c90d22)) (q (w 0x726691854d0eae 0x72427c84fd1099 0x1ebc2a68d230ffa 0x53c45f86428393) (w 0x191c0c681c902be 0x1f3c0c541c98526 0x23145c98a3b1b72 0x14cc29e82eb0392))) (q (q (w 0xc14981bb0c8e 0x1e7422a81990922 0x63416285570d5a 0x67c5b386d88393) (w 0x11560c682850526 0x1eba248cd99131d 0x2eda2abc88d1c6a 0x263c142819f04b2)) (q (w 0xa16248855705d2 0x22174c99b1675 0xc5436a81f51092 0xba433f819f12aa) (w 0x6b46f887808923 0xba41608a870922 0xa1415f867f1216 0xab46f2869e850b)))) (q (q (q (w 0xba633f86750c0e 0x19fc40d8e03001d 0xba430889030923 0xba633f86750cf2) (w 0x155e0cf825912ad 0xba4194c32d0652 0xb1407d882a85d3 0x2b02308c2bf0512)) (q (w 0x32ac04386758eee 0x57c2c586110012 0x35c46a3825f0472 0x246c1568e651c3e) (w 0x2eec25b82e90652 0x246c3e1867f057e 0x19b45b846118652 0x62c06480c10566))) (q (q (w 0x2414384530582 0x167423e869e8d23 0x67c48d86110366 0x11f617483290db6) (w 0x140c025815b0971 0x2c8c59f89911566 0x19dc30382b10a5e 0x42c0c544b98cfe)) (q (w 0x12e433682b3029a 0x2acc33a410b8582 0xa245dd852f096e 0x19fc23e85af0216) (w 0x1a440d9823902be 0x18440d8891b0452 0x67c70f8d4704be 0xba4194858b0db6))))) (q (q (q (q (w 0x2a54194891b0f86 0x97c369410b8f8e 0x37920a6c15f06a6 0x1a0c159c7c50512) (w 0x1ebc2ab87c70c32 0x94c4cf834c85d3 0x94c5bb86828653 0x532174c7af05d2)) (q (w 0xba20a6c15f11ea 0x17240fd42e9843e 0x2cc5b0447d87e6 0x143419c83650c4e) (w 0x66433f87bf08fa 0x86417e89ab04a6 0x2a543e487b30992 0x191a059c9ab0f2e))) (q (q (w 0x252415e81171d5a 0x3434296860118f6 0x62c2e4895b0c86 0x140404283e507ce) (w 0x8c40d980b309fe 0x82c10c899f029a 0x2a544d583531d22 0x674142867f069a)) (q (w 0x1ef417482530332 0xa2429889228167 0x6cc6f286f11956 0xa2432186a6829b) (w 0xce61608c55055a 0x1efc1748b7d06c9 0xd741e8844a88fb 0x14c428185850b66)))) (q (q (q (w 0x248c115808700a2 0x1bc40a6804d0216 0x19fc44380f70012 0xce40cd87bd0166) (w 0x6cc5bb82611ae2 0x8ae23e8de50512 0x112e23e87631bc9 0x134428804502b5)) (q (w 0x24085856b029a 0x11bc07d89430de2 0x8ac0c5844b09fa 0x35c4130825f0556) (w 0x6cc5bb8de5127e 0x66c3de833908fa 0xabc32182e8808b 0x155a022c045069e))) (q (q (w 0x263c022c0450166 0x42e0e78b5a8167 0x1d54333828f0401 0x296c25f8d230dc2) (w 0x1efc2df83110bee 0x1b843aa87c70f6a 0x53625f861d0c4e 0x119447786bd0f49)) (q (w 0x1efc30e87c70622 0x5360a687b50c4e 0x348c32a832103c1 0x23e42608d8483c3) (w 0x5340f087968457 0xaae54e87a883c3 0x1ec2174ce5f0f05 0x1eaa0f0c62b03c2)))))) (q (q (q (q (q (w 0xc7415787a714b6 0x6b435f819f048a 0xce60ee82fd0342 0x112e6918dbd1b91) (w 0x2a8c3d783390f7d 0x27744ea8b2d0582 0x78457e82930896 0x53430e86271a46)) (q (w 0xb2c0cf41e18f6a 0x331a19cc1ad0a7a 0x6cc65f800318ea 0x7860f087b28897) (w 0x61c23ec25f06a5 0x2ddc75586468973 0x13245bb87e68993 0x8e4124823b0f5e))) (q (q (w 0x14c4a285628493 0x2dbc5d388b28993 0x7c0d9822d0fda 0x114340452f8126) (w 0x189c4074557924e 0x17742ab881508ea 0x22bc0cf8a951a02 0x190c62a81a5055a)) (q (w 0x158e04982c50582 0x15ae0cf81a51a05 0x324c15e8a490f71 0x82c4cf8231010e) (w 0x2ddc5f68b7d0ad6 0x17ea2cec093069a 0x16743218669055e 0x155c0498b77069a)))) (q (q (q (w 0x167645987ec8aaf 0x1fb4297891d0e89 0x17ec307859d1bc6 0x6cc3218229045a) (w 0x964049801f057a 0x16743788b208b3b 0x183447e459d8126 0x1676049859d0c86)) (q (w 0x1674321860311f9 0x24c2b187b70aae 0x158e29f87ec8aaf 0x16761f883c307dd) (w 0x17645a2835f0ac6 0x190c34080930c02 0x190c04945638126 0x116c540889a8b5f))) (q (q (w 0x156c29f859d06be 0x158e2b185af0fda 0x177615e80930bce 0xcea2b1c5630125) (w 0x66433485fb9382 0xd342b18a4d0c86 0x1ec04985dd06a6 0x158e34082bd0f5e)) (q (w 0xd3a2d7c4f10b5d 0x1ec6d480930132 0x158e3d785630b5e 0x19a41a981990bf5) (w 0x1e045118a4d0c86 0xaf400f87af00f6 0x23746948a808b5f 0x1ef449b86430ee2))))) (q (q (q (q (w 0x22e00f808b00a2 0x1e0432182af0b5d 0xaf43d7807b0116 0xd3404f834e8b5f) (w 0x17ee03d8d5e8bbb 0x1a042d780990bb9 0xd4a308c0930ac6 0x18446af8a210e9e)) (q (w 0x158c2d780950bba 0x1ebc03d80930d02 0x5bc1088afa8ac7 0xafc510834f06a6) (w 0x19242ff877c8b5f 0x24c4a786428bbb 0xafc34086118196 0x34243e045638ac6))) (q (q (w 0x19a671186c111aa 0x19b60c38ddf0f66 0x19b41a981cf0e9d 0x19b613f81a105fa) (w 0x1656049859508e9 0x1e5c334830b0f91 0xd3c11c817f0f66 0x377c3344675869a)) (q (w 0x19d4154866c8cd3 0x9fc16281a10f5e 0xd3a336c5630582 0x226a33ac17f065e) (w 0x19a417e834d0bba 0xb0413f81a10f5e 0x19b42b182c50b2a 0x283c75046698126)))) (q (q (q (w 0x1a7e0c386919442 0x19b434f86690f65 0x2fb42ca889a8cd3 0x1ec3de85630cd2) (w 0x155e2ab87b70f5e 0xd322b1c5fb0f5d 0xd3a2cac32d04ca 0x184416245fb9276)) (q (w 0x1b0a308c681057e 0xab46b98a5b0b86 0xa1e15e82870512 0xa1c2f3cb490bcd) (w 0xabc52d8a4c850f 0xa1e143834d0552 0x2fb432984070045 0x2e7420085c919c6))) (q (q (w 0x67c22f8ea50432 0xa1c53c8681069a 0x8e2ab86110126 0x8c143cb670125) (w 0x1cac3e040238aae 0x8e01187b68803 0x246a308ca951a91 0x1972334c0930132)) (q (w 0x32408b466d8cde 0x1a942568461159a 0x19b43298d9b0c2a 0x24d41f18d0b0c86) (w 0x21404485c903f2 0x117c105899f0432 0x1a04334819f1356 0x2ddc48d86110126))))))) (q (q (q (q (q (q (w 0x1edc143826106a6 0x2ca011c5570046 0x1a02011c0230e82 0x7e63278089850a) (w 0x272448a42878046 0xafa1f1c34d0f02 0xbb418a819f1bda 0xbb61428093062e)) (q (w 0x27c056892d01fd 0x9de13b88490302 0xbc429f89db0011 0x824323808b1bb2) (w 0xb040db827704ca 0x27241f188c5057e 0x11ec411408b869a 0x191c162870b0a7e))) (q (q (w 0xf8c045818d0522 0x195432d884105da 0x1ebc03d88130112 0x8c14282870126) (w 0x196c297876e8113 0x367c5be860f0452 0x6cc0cf8315069a 0x115415f81a50c86)) (q (w 0x24c0448d991312 0x2260118285050e 0x1c2c07f8d1716dd 0x183c114865b1bb2) (w 0xd346cf8b7d0c1a 0x6c40d9819f062a 0x63415f81a50c86 0x22e49b8d991312)))) (q (q (q (w 0x2243a080230126 0x2243a08092831b 0x9de29f8a648453 0x153428d83f315bd) (w 0x13c430a864708ba 0x23140bf81870bee 0x2dd46d08bdd0c86 0x2243a08229031a)) (q (w 0x1acc15f40898046 0xa4c48588fa831b 0x8a40c680890caa 0x246c2f340898046) (w 0x2d9c0cf8315069a 0x8c70b8c6f08aa 0xa12044c0930112 0x8e01180890e82))) (q (q (w 0x10dc4c58be907d1 0x11ea044c3711502 0x8a61b8844301f2 0x52e3da814b05dd) (w 0x12c20d5c1ab0319 0x14b2142cd870942 0xa1e421843f0732 0x2a148c7010df9)) (q (w 0x2012176c4f71bca 0x5043da42ef967a 0xc561ae8b4a85e3 0x27b218bc4fd1225) (w 0x19541bf439989fa 0xeae32b83aa86ff 0x88222fc6571a1d 0x25045fc422184de))))) (q (q (q (q (w 0x128627f871688f7 0x1a5a103c655040d 0x196c39044f18c9e 0x155e27d85648a5f) (w 0x4022b2c8c50b5d 0xd6c00941018cae 0x16be27c85228027 0xa42264c04d0991)) (q (w 0x13e44e742918006 0xde1ad80368c23 0x222334c33f1031 0x14f42c140898a02) (w 0x302c0288d0b0b8e 0x95c0f382310b36 0x195e32b8e588b07 0x402250c65b0941))) (q (q (w 0xc264410189fe 0xde21080368993 0xc22210c0f70c79 0x964427430989f2) (w 0x92629982488c7b 0xb1a16fc4bb05bd 0xaac4b442c789f6 0x200a32dc8a713f6)) (q (w 0x4d417d466d899e 0xbee0c7811a826b 0x31741b88003188d 0x177c540466f98c6) (w 0x1a7e0bf851e8d2f 0x387a356c0b30125 0x1eba359c8831b52 0x13e448146c38ad6)))) (q (q (q (w 0x24e04986ad0dab 0x2082200c4010f65 0xd8e1ee83df06c6 0xf76129899f06a1) (w 0x39021efccaf0929 0x125624b848f023a 0x42e0cd810b0125 0x9da24dc49b0125)) (q (w 0x249457642778716 0x2f8c4848b2104ee 0x24c43c84f90c8e 0x24c6a38b5a84ef) (w 0x165464387ae8717 0x2662356c023152a 0x24c54a819f1212 0x6346338b208db3))) (q (q (w 0x2f8c04946db8126 0x1c5e04c819e8dfb 0x24c1a783530422 0x2612390c0930e6e) (w 0x159c5be819903ae 0xf64473838f16de 0x1cae04986470046 0x2944672849f0d01)) (q (w 0x1ee427c8a890956 0x1cac649864707b2 0x24c390818702fe 0x31343dd449f8046) (w 0x198c3328201097e 0x1d543cb87c90616 0x17dc2a68c910e76 0x13e432186470d9e)))))) (q (q (q (q (q (w 0x1c840bf80930046 0x2a92395c7c3093e 0xc2c367889f0402 0x5fc04987970f92) (w 0x1cac3e1849f0e42 0x1b3e3298d82893f 0x260224fc49f0f65 0x72e0e5854b0af6)) (q (w 0x1c84282849f1abd 0x15ee6ae8720893f 0x1f0a395c6470125 0x89443687391922) (w 0x1cac2a6857b0342 0x6340d987af1912 0x1c840c38093093e 0xd32112c02307b2))) (q (q (w 0x8922bdcb9317d6 0x6340d6857b0472 0x22a112c093093e 0x127c04983e31c6a) (w 0x37b42bd408b844a 0x127c0c6808b0696 0xe2a045c0930e42 0x351c68f832d1bde)) (q (w 0x896049808b069a 0x2f8c0cf8a950d39 0xe2e04989090216 0x40c511866d0cf1) (w 0x67c4ba8a95042a 0x193c32181cf0c1a 0x8941c5818d0636 0x40e049808b0cea)))) (q (q (q (w 0x41c33c851517b9 0x193c0e781b3030e 0x24c0c688c50636 0x348a112c1030116) (w 0x41c3dc831b99c2 0x42c04981870696 0x41e112808b04ee 0x42c083869115a1)) (q (w 0x67a083c08b044a 0x41c0c3ca950dfa 0x41e04582250216 0x347c196849b033d) (w 0x40c083834d1a8e 0x242441d408b8116 0x126c04587af00f6 0x351c1a6832d033e))) (q (q (w 0x347c36c80931a3e 0x42c0c341039a8e 0x1ec35941078206 0x1b120c3c1070f5e) (w 0x6846b686ad138e 0x2cc0cf86db0b2a 0x1ebc03d883f030e 0x8c1ec810b020e)) (q (w 0x40c11c808b0126 0x263a081c08b03f2 0x840e541078116 0x6343408a7f19c6) (w 0x24c0d98de518aa 0x61e37888fc8217 0x24c162810719fa 0xafc16280cb0012))))) (q (q (q (q (w 0x26ac32988d08397 0xabc0af856b1a1a 0x1a041a683530af6 0x8c1ec8103045a) (w 0x42c0e58643034a 0x24c083808b008a 0x8962c688ac83f3 0xca40cf427787f2)) (q (w 0x72c0d2809316fa 0x254a0fcc1f9020e 0x340400483299bc6 0x114085810303f2) (w 0x72c0d880930116 0x340419441f9820e 0x72c0fc8bed0206 0x24c04580450216))) (q (q (w 0x72c0d88009020e 0x22c3de4045820e 0xd7c26c8bac820f 0x345c23d88fd01ee) (w 0x194c21f8bc108ea 0x114045809316fa 0x14d41ed410b8a5a 0x25645f688c70f82)) (q (w 0x1c3c38983651252 0xf6464c87bb0a1a 0x1ee20e5c1030046 0xd943138bed0216) (w 0x72c3df807b0f5e 0xf6408387770f7e 0x41e04580b30046 0x24c46280950ac5)))) (q (q (q (w 0x97c2bd410b820e 0x24c0c6810b034a 0xabc479410b820e 0x1f432181a50397) (w 0x24c12f834d008a 0x79419d41f9820e 0x5ec0fc893b045e 0x97c03e834d06a6)) (q (w 0x42c08380450206 0x24c6af856483f3 0x70c4c24095812a 0x6ec511819b0332) (w 0x7e43d7807b012a 0xc08181070216 0x73c0e54107808a 0xc3218a23045a))) (q (q (w 0x17ec39b819e8217 0xd3c1a982110216 0x114049810702be 0x2cc5f68b20808b) (w 0xf6411c89ad143e 0x20fc049818d0046 0x1ebc03d8845012a 0x2fb2083c08b0206)) (q (w 0x287c1a6816f0166 0x211404a81070f9a 0xf643d7807b107e 0x634081808b0046) (w 0x61c5bb407b8126 0x1ee022809300f6 0x11403d81b3131d 0x367448d40458116)))))))) (q (q (q (q (q (q (q (w 0x1ee049818d008a 0x179c049408b931e 0x2c3c64a4095808a 0x284008842d0316) (w 0x26ac4cf82190b92 0x246c01183d90332 0x1ebc1308b7706a6 0xcea059c045111a)) (q (w 0x1ebc48d8e170132 0x114049808b111a 0x18f40cf408b8166 0x338c04581bf064e) (w 0x1ebc48d802307b2 0x22e0598045111a 0x2cc04589510e2d 0x11444687af1236))) (q (q (w 0x239420e408b8126 0x67c10c80998b92 0x246c0458e67053a 0x24c022826100f6) (w 0x34ac20b845080f7 0x1ec16080ff0956 0x2ddc31e808d000e 0xf6413084b91096)) (q (w 0x22c49b80450046 0x252011c09319c6 0x67c516804504c2 0x114049826704da) (w 0x1140118c0a80f7 0x8e03d834d0416 0x11470b8c6f08a9 0x145c2e440958126)))) (q (q (q (w 0x190c4a786808167 0x8c4c3869d052a 0x25419d82190166 0xd3470b82a902fe) (w 0x22c390807b0126 0x25419d8ea5008a 0x5fc0228e170552 0x1ec1a6808b0e42)) (q (w 0x158438b408b8126 0x1ec1a680450e56 0x8c526407b8126 0x22c5a4807b0332) (w 0x262011c093008a 0x1d92022c2190422 0x1b4436f87c918ee 0x55408e87b305c6))) (q (q (w 0x1d84526827f0322 0x1ebc01180430016 0x3ac366835f0ee6 0x253c30086810016) (w 0x8442e4821705fa 0xa5402283370432 0x664526819d0d3a 0xeca022c0231d4a)) (q (w 0x114321407b8786 0x2e5476840458abe 0x11602281991d4a 0x11410c82110b8d) (w 0xc8c484869c808b 0x3a940cc819d008a 0x22e4c585c8808b 0x17d2049c6cd0119))))) (q (q (q (q (w 0x18040494095857a 0x11da049c1b10c86 0x11ac5124095812a 0x291204ac67f012a) (w 0x190c04a86810bb6 0x24c2c1852d192a 0x190c30088a10116 0x8c40d88af11d4a)) (q (w 0x1142e4820b1816 0x22045c2110432 0xa4c32a88390982 0x8c40d8808b140a) (w 0x11602282110416 0xf02045c6010a11 0x14043d087b3128e 0x8c23287fd09f2))) (q (q (w 0x39e43b2409389fa 0xfcc1fd858b0f5e 0xc2c1ef8a9b0782 0x1e5c3d98e1d0736) (w 0x1eec3de87c10f92 0x1f1a04ac7a10f6e 0x297204cc7bd0ff2 0x1c3c04c80b3888e)) (q (w 0xb7409088d1119e 0x12f43db87c10736 0x40e3dd87bd0f2e 0x345404c80b30f85) (w 0x153449740b38f7a 0x8644d787c3142e 0x256452e8e710b16 0x7744ea41078e26)))) (q (q (q (w 0x42e2b9811d120e 0x38145e488d10736 0x29542a787bf051e 0x1ef43cb84bd0f6e) (w 0x1f1c3af88cf0f76 0x8c3d841878f86 0xbf4572861f0f6a 0x42c3d9418b8cf2)) (q (w 0x1f040818bc90736 0x62c2c581870b2e 0x1d7c08387c70912 0x1c6438786e7119e) (w 0x1e5c25e87b70166 0x1ed2059c7bb0f7a 0x1f1c48380230372 0x2b6c2df4103897a))) (q (q (w 0xf1a083c7110eaa 0x42e29684370c02 0x1d940cf8ba10f52 0xfcc1fd8a9f16ce) (w 0x41c68a850d0f86 0x8c3da831116fa 0x1f2408184bd0f6e 0x59433f84910166)) (q (w 0x13e43de87970a02 0x61e3bf84fd0f76 0x17dc3e18b7f0c7d 0xb3408389711a2a) (w 0xc7a083c7b10622 0x27ec0cf85cb0216 0x1f0c1f98b67151e 0x1ed45be8d150a1a)))))) (q (q (q (q (q (w 0x1edc25e8187020e 0x124405987c90206 0x1e5c28081650cfe 0x13f43dd84f90f7a) (w 0x17dc2c841078efe 0x305c08f863f0866 0x15f43e08bc90a72 0x1c4446789590eaa)) (q (w 0x121c083870f0e26 0x40c25e87b70b9e 0x19fc24880b30f92 0x1ef43cb850102ca) (w 0x1dfc27e87bb09f2 0x27dc3da4107830e 0x19842df858b0402 0x10c43d9879504f6))) (q (q (w 0xe6c60b85390242 0x1f0446789590eaa 0x15f438787130e22 0x40c0c381071412) (w 0x59425e80b30f92 0x1dfc3dd87bd0f2e 0x13f4280867f0f6e 0x1612059c49109f2)) (q (w 0x160c12b85c91aa2 0x336a081c59b03ce 0x16cc53b410785d6 0x265c6ee82328217) (w 0x17243cf85c4823f 0x48664285991296 0x56c0c3c00b0165 0x1a1c4cb89910466)))) (q (q (q (w 0x27410a8219041e 0x13e457a84910b66 0x29dc21b85ed08c2 0x19fc1ae850109fa) (w 0x1ecc16d8a308317 0x1ef43e481ef0f8e 0x10c00581b98efe 0x8c27c84fd043e)) (q (w 0x1ebc12e8956837f 0x2f0457a8293037e 0x166c0cf8a910b16 0xd7433f8a770316) (w 0x53a0c5c4fd0a02 0x22420dfc15f02ae 0x19fc5e0828f0316 0x19fc5e086828317))) (q (q (w 0x2b546828b108397 0x3dc0d9800915f2 0x17e433f8bc117e2 0x7e60e584f90016) (w 0x83e4c0809b0119 0x5d40548a9711a1 0x45c08a803902be 0x11dc10781a90a7e)) (q (w 0x7e462780070196 0xd6c280800b0bf2 0x118427c8a9106ba 0x62c33f84370bda) (w 0x2a60e58af509fa 0x23ac24c8a8b00e1 0x20dc04b870f1252 0x22d4033815a812f))))) (q (q (q (q (w 0x1fa44b88cd705fa 0x2b8c0e8819f122e 0x4260f7810914c2 0x4240c88c2f0165) (w 0x11dc1b081ef012e 0x313c00380cf0196 0x2a441ae84910a02 0x11842fb84f91782)) (q (w 0x62c33f84370bda 0x29840e58af509fa 0x11c0ae41098152 0x315209dc13f0276) (w 0x14042fc81b3160e 0x5ae0b5815683a3 0x1ecc1828b030f8d 0x1ebc3e484f90086))) (q (q (w 0x2bd45e081d114c2 0x19fc08480a90396 0x2bd427c84fd03de 0x5940e180d88153) (w 0x25e0118409012e 0x25c0cf82d90165 0x2f04248850103de 0x62c2f6846109f2)) (q (w 0x33c57a81cb09fa 0x313c065847706c2 0x10dc54880a90046 0xf8441b40978cfe) (w 0x19943a989290f6e 0x4403985c90f92 0x44c1ee82fd0432 0x66401181811c6e)))) (q (q (q (w 0x187c3fd87d28023 0x33fc2e3883711d6 0x1f1c4c982330a7e 0x8c008895f011a) (w 0x66400588fd06c2 0x4260bb88f48023 0x2c08487a10021 0x67c0fe8c268023)) (q (w 0x25c00588fd0022 0x1400380cb08ee 0x14040548023189e 0x2f0457a84f909fa) (w 0x17b423085f71522 0x72c0c5867f086e 0x2592008c4f90f7a 0x19fc54880111782))) (q (q (w 0x57c1208a608023 0x2a612680b2812f 0x6a460981d7024d 0x178c1b584768213) (w 0x124433f8a9906be 0x293c0548896824f 0xe45c640a992ca 0x1dec01c82fa82ef)) (q (w 0x2c6cc824d100e 0xa5c2f68009033e 0x13e40548a4f15de 0x25240bb418b8cfe) (w 0x225c514824d100e 0x2bbc0cf818b08d6 0x2c008867f149e 0x32d20bbc4f90152))))))) (q (q (q (q (q (q (w 0x29ac1918a11042a 0x28a44a4818f1d1a 0x124433f824d100e 0x67c27c800b0022) (w 0x4240bb80a9112e 0x2a627c80a90016 0x241c5bf8e71118d 0x233c24741098a9a)) (q (w 0x39c439c843103de 0xe6c483810908ee 0x2cc1478e050642 0x67c3de87b70f76) (w 0x150c2a581af003e 0x2a42fc83770016 0x13e427e85010526 0x1c743e440a98922))) (q (q (w 0x1c1c4ac8c17120e 0x1ef4702839b092e 0x2842084c7b70f76 0x4220bbc3231b2a) (w 0x13e421889cb023a 0x11a42a1850109fa 0x67c160867f0bea 0x11a42a1854b03a6)) (q (w 0x19fc05485f508d6 0x1f2410287b48153 0x1542084c7bb0f66 0x1f240f787c303f6) (w 0x1c742a685f71c0a 0x11a42a185550bde 0x13f427c867f0bea 0x62e27c87bd0a02)))) (q (q (q (w 0x17d40c5846b1471 0x162c0dc418b8cfe 0x13e43d780430016 0x61a0d7c4fd0046) (w 0x9a442641b989f2 0x14c0af8191043a 0x14040d7815b02ba 0x2c2a6849109fa)) (q (w 0x18c01184f90f5e 0x29d43bf41af8372 0xbf43de81ef0f8e 0x3ac0218643035e) (w 0x67c0db80090022 0x2c45787af035a 0xa64011854b0366 0x62c23485430886))) (q (q (w 0x6be27e84f90152 0x6bc0e1cb850ce5 0xa642a581ad033e 0x19fc2218469115e) (w 0x6be0c580a90922 0x167c58882bd024d 0x49e0cc85a50b52 0x82c10888e10371)) (q (w 0x17fc09386790666 0xb12093c4910cfe 0x11da0e5c54b08de 0x7460e582bd0836) (w 0x49c0cf81ad0395 0x62c00881d10c2e 0x49e33f81af0bda 0x17b409385ff120d))))) (q (q (q (q (w 0x2ca0e5c67f035e 0x55405941d182b6 0x1ac04d83d70142 0x12446898981011a) (w 0x1ae27e85010776 0x130a04dc4fd1111 0x55416c81f982be 0x1ac3d7809b00da)) (q (w 0x124427c84fd0a02 0x106c2a28555051e 0x2bbc0cf835f08ee 0x32c0e58a6b149e) (w 0x1400380cf018a 0x62c0d78127189e 0x1ae008867f0152 0x1ef40af835314c1))) (q (q (w 0x1a404e8a768137 0x67c0f3801a813b 0xf541e4857e8153 0x6ac0cf41278cfe) (w 0x1a1c0048a4b03d6 0x62e17582930f22 0xcd4093899103a1 0x8c248810b03ee)) (q (w 0x62c27c800b01d6 0x1ac2be867f17e2 0x42e27e85010022 0x7b4106813f03a1) (w 0x3ac248810b0416 0x2fc40c584f90016 0x44035857d0cfe 0x742085c50109fa)))) (q (q (q (w 0x16044c8804b0432 0x42c6bb86870b12 0x13f4280800b01d6 0x2fc427c80110922) (w 0x4fa085c57d0cfe 0xae419a41279322 0x64404e815a8317 0x13e407580b302d6)) (q (w 0x2fc409380110922 0x13f4083818b0cfe 0x15f4011810b0a02 0x79c08f8686813b) (w 0x27407b8e0f033e 0x140433f857d0216 0x166c538409d89fa 0x27433f812114ee))) (q (q (w 0x17d2083c4fd0a02 0x89a085c443052e 0x322438c802511e2 0xdc04b8197011e) (w 0xc41b6846b0f7a 0x24083835f14d6 0x1a1c0fb81dd0216 0x29dc2cd819f0022)) (q (w 0x13f4280867f0242 0x2743d784f90016 0x34c5b38616804b 0x48453b859b033e) (w 0x4433f8501013a 0xc627e802503ea 0x8c01bc33503a1 0x12440fa80490062)))))) (q (q (q (q (q (w 0x2c00380eb1322 0x166c008802509f2 0x140433f812114ee 0xda018c09d09fa) (w 0x264424880231436 0x13e4005800701d6 0x48453b859b0022 0x12c04e84fd0a02)) (q (w 0x9433f80310b12 0x2d9c0358890804b 0x48453b859b033e 0x19fc04e84fd0a02) (w 0xc2012c0250063 0x67c012825d12ae 0x19fc0908a770b36 0x9604e84fd0a02))) (q (q (w 0x25aa018c1cf0589 0x29ac235803113ae 0xde0cc867f16ce 0x3dc3d7809b0985) (w 0x140459682c50ad6 0x66401184f909fa 0x23e0088025006e 0x25e0af813b037d)) (q (w 0x13f428083350986 0x13e43d7800b0922 0xfc4f5409b8046 0x69400580eb0136) (w 0x66433f8bf109f2 0xde0088025006e 0x23a01fc4ef13d5 0x11ac535864703ae)))) (q (q (q (w 0xb1401b80110cfe 0x7e40b54037806e 0x26e1ca887c811f 0x13e40c8816b0125) (w 0x1eba049c0230922 0x13f4280809d8986 0x13409f40d389f2 0x2d8c3bb8108820f)) (q (w 0x272085c2550f7a 0x41c0c882370f52 0x56c0ae813f00a6 0x30ba04bc023012e) (w 0x18c0368191027e 0x52c3d7406380ce 0x114108820b0462 0x1404031809705fa))) (q (q (w 0x13f4012849109f2 0x2fc4075803f0046 0x17b42fb8037033e 0x19fc008846b14d6) (w 0x8da01fc2c501ee 0x2ca022c98103ca 0xfe16280f7007e 0x19fc15e846b0be9)) (q (w 0xe4c2f18a26812f 0x185c5878d8d0c8e 0x25c03580110a02 0xfc27c800b0362) (w 0x29c39f8ebe813b 0x2408a8117031e 0x2c0d8809d0bde 0x4427c80ed0166))))) (q (q (q (q (w 0xdc33f8bf10046 0x1a0a04ec03f012e 0x3b603580a78c86 0x191c2f18c2908ed) (w 0x6c407686171b1a 0x4427c85010016 0x3b601f809700d6 0x5740b58107133d)) (q (w 0x56c0f2813e822f 0x18c12a899f0466 0x6c408b819119e2 0x23a08bc02300c6) (w 0x6ec48880930f52 0x14040cf81170f5e 0x94035849109fa 0xfc01b802309f2))) (q (q (w 0x4407680eb013a 0x130a047c67f17e2 0x56c1088219129a 0x45c3d781bb1222) (w 0x29840cf802300c6 0x3b4075808f0f7a 0x124427c8501013a 0x13f4012806b0022)) (q (w 0xdc011867f17e2 0xfc04b8e19007e 0x8c4105834c8023 0x232012c00b04a6) (w 0x328201bc005000e 0x362008c01100d6 0x1ac341403f8016 0x2c07b8e0e80c7)))) (q (q (q (w 0x564402406b89f2 0x2424008408f82be 0x6440ae401180c6 0xd044fc406381d6) (w 0x126425d839b05be 0x1c441b87e911d6 0x17843214071922e 0x25e4b280110127)) (q (w 0x289a038c0710f79 0xed46c2844306b2 0x256c40180550012 0x7ac29582f30642) (w 0x272c27e85010cfe 0x276008819f012e 0x110c118854108ed 0xbcc0048d850422))) (q (q (w 0x19fc0dc81e30982 0x13f4401809d0a5a 0x440cf80971396 0xbcc0f180d281db) (w 0x19fc5a480ed0642 0x12440cf809702ee 0x242c008809d0a5a 0x34e0cf80970cfe)) (q (w 0x2d8c00580811d79 0x57c3ff8b4314c2 0x34c48340ed9396 0x67c04b84f901da) (w 0x61a069c4f90f7a 0x34c13888cd0456 0x13f44e584f90cfe 0x274296819f012e))))))))) (q (q (q (q (q (q (q (q (w 0x14f432340978022 0x2cc48384f9004a 0x442968023033e 0x1de0ee8076804b) (w 0x24a43af88811afe 0xe6c1fd850d0e1e 0x1eec70281ef0eca 0xcac092809d8f6e)) (q (w 0x13f4280852d004a 0x67c129852709f2 0x14ac05440258022 0x2a401287bc8153) (w 0x440cf84f904a6 0x35fc3db40258046 0xe0421940d383be 0x1cb428684670246))) (q (q (w 0x1f240f78bc91412 0x1cbc38488b70f6e 0x1ecc3e087bd01a6 0x34e29387bb0b9e) (w 0x34c29580231941 0x13f428080250f5e 0x9604b801109f2 0x57c18988f5007d)) (q (w 0xfc04b86a0807f 0x67c012815f09f2 0xcb41118678804b 0x67c248867f004a) (w 0x39c410c8a5c804b 0x14f42e388d0807f 0x82c10c88050462 0x2342069c52d0666)))) (q (q (q (w 0x10ac1ca810d02b6 0x24566807d011e 0x15040da847701e2 0x18141af82330a7a) (w 0x33fc10d8d130bbe 0x19e433b85a50b52 0x94280867f01a6 0x25c27e84f90016)) (q (w 0x1244008819f0a5a 0x67c248867f1842 0x8e412b810a81a7 0x27604e87bc81db) (w 0x19c60f8bd702b1 0xaac483410b82ea 0x27403a810b11a2 0x45e076852d0a4e))) (q (q (w 0x2d8c40280750215 0x3b42968491022e 0x25c012800b01a6 0x13f427c8011033e) (w 0x191c038410b8a02 0x864118853d0b8e 0x34c076810b0416 0x149c27e85010a5a)) (q (w 0x9404b8011033e 0x3282038c4f90016 0x4403880d38a56 0x42e076819e80e3) (w 0x2a408bc09d0a59 0x42e06c85270216 0x45e06c8527022d 0xa6403184611665))))) (q (q (q (q (w 0x9e404a8c1f02ba 0x14ac08b82130422 0x42c3d78c891942 0x124427e85010cfe) (w 0x64404b8011033e 0x18e27c802500e2 0x1ed43bf82cd1461 0x1ec43e481ef0f66)) (q (w 0x13e42c5810b8f7a 0x13f40388025012e 0x240508c1e822f 0x27c46048ad50416) (w 0x171c2e480670a7a 0x9542968075012a 0x1f24100810a812b 0x13e408b80950143))) (q (q (w 0x1c401280970922 0x18c0cf82550152 0x25628084fd0022 0x8d429e89190141) (w 0x9427c809500e6 0x2a4296809700e2 0x13f4031819f04aa 0xaac65040958022)) (q (w 0x1dfc48380a50f86 0x1edc3d881ef0f6a 0x18c04a87af0f7a 0x1c40cf84fd0a02) (w 0x241a031c4f9004a 0x67c2488063007e 0x2ddc71e8ae080c7 0x1f6c3d740718cfe)))) (q (q (q (w 0x1f7403881fb0f86 0x1ed405987c70d06 0x1ef401f88350cfe 0x1c628084f90922) (w 0x1434388875514cd 0x1ecc3da87c9060a 0x2e843b240958f8e 0x2541f981fb07f6)) (q (w 0x1ed43bf830514ea 0x1ef43e481ef0f66 0x20d4280852d0f6e 0x25627e807109f2) (w 0x29d43e18b830f8d 0x1dfc702830505be 0x1f240f787b30f6a 0x20d43db87bb0f7a))) (q (q (w 0x140403880950143 0x272038c4f909fa 0x8341058081011e 0x3b456a82310012) (w 0x178414a81070ce6 0x38f40d988f9008a 0x13f4280867f0a56 0x13e400585270922)) (q (w 0xa546c6409581ee 0x25c012806300e2 0x1ad204ec011033e 0x312c3e140a584aa) (w 0x424076c7b50153 0x40c5b187770213 0x1c400580950a5a 0x13e404b802500c6)))))) (q (q (q (q (q (w 0x140427e8011033e 0x35ac11841038cfe 0x1ef40818255014a 0x25429681e7052a) (w 0x9403884f90016 0x25c0088063033e 0x29408187bc8217 0x42c641809d0012)) (q (w 0x25429684f90016 0x25c012806300e2 0xb0204ac011033e 0x3dc04a81c30bc2) (w 0x25c012806300e2 0x44248867f033e 0x18e12d81a6804b 0x2d42038c0f115fd))) (q (q (w 0x17fc52e88e513ca 0x25e0698010812b 0x25601284910129 0x255c15f81d705cd) (w 0x14ac341409d834a 0x25c04e80a58022 0x29204bc011004a 0x1a0a04ec02516ce)) (q (w 0x296008852b012a 0x1f0c2a6854f0741 0x13f428087bf109a 0x20d404e80a509f2) (w 0x14ac04b800b0f5e 0x14b204bc01109f2 0x94008809715f2 0x1e1c16d881c813b)))) (q (q (q (w 0xbf43e185770cd2 0x130c33986770b16 0x1ebc2f087bd0086 0x15640eb8ad5057e) (w 0x279c52785490a9a 0x6b441a809d08de 0x13f4280867f00d6 0x14b4012849109f2)) (q (w 0x92021c011012e 0x4404b852d1c12 0x63c08c40438086 0x25e011890680d7) (w 0x276021802516ce 0xd342798199094d 0x13e4012800b04b2 0x34cc68c40a58086))) (q (q (w 0x2242069c1990a5a 0x347c069852b012a 0x13e40058259014a 0x10c0118011004a) (w 0x25619780b2804b 0x2540118e71120d 0x9601280430922 0x1d4c286815f0d15)) (q (w 0x1cbc3af88b70e72 0x1f0c3e481ef0ade 0x1eec3de8e0503f6 0x13f4280852d0f6e) (w 0x9404e80430a4e 0x15f2008c4f90022 0x4402180258046 0x445be89068023))))) (q (q (q (q (w 0x25607880d48087 0x1a0a04ec13b02ad 0x11ac16040a18142 0x29600880430512) (w 0x181c51f8ec50141 0x29427685f114d2 0x10c01182891856 0x140427e84f90022)) (q (w 0x28cc68240118cfe 0x3ec15e8a7f15aa 0x2861828a2e8087 0x3bc53f81f30d61) (w 0x29662a8de50366 0x2ce2bf8cff0b11 0x29ca069c40b1995 0x2f9c28d40d5875a))) (q (q (w 0x104418a8a5b10d6 0x36d2081c55509f6 0xec4584410b88a6 0x47e12e8e9c822f) (w 0x3912090c1f31481 0x48e285850f07ee 0x4963bf82db0f8d 0xd9c4c58be91379)) (q (w 0x377c64486c4824f 0x1f0c1f98cfb027a 0x52e10387c48277 0x148c0adc41f15d1) (w 0x2564740834282ef 0x61e3ae87590dce 0x2e3a0c5c0dd157d 0x16ba040c0810052)))) (q (q (q (w 0x36340c4415b82b6 0x30044e98ae307a6 0x1f143298b7d0a36 0x8c3df867f0c42) (w 0x146c66483648323 0x1efc33f819106be 0x1b4468441918a5a 0xd1c3d7827f0dbe)) (q (w 0x172411c8d070322 0x2df444c815f0f82 0x1f2432a87b3060a 0x1ed45b687c50c92) (w 0x32520c8cca10046 0x17044ff81979512 0x2a2466685a6834b 0x69464082c7033e))) (q (q (w 0x1f143248b7d0322 0x64633f849316da 0x10345e2866b0a35 0x69633f835906b6) (w 0x341c116873311dd 0x1b7c43688930f5e 0x69e039823916b2 0x33d4278822d04e5)) (q (w 0x155419f81a70f66 0x348a0d3c9af0f92 0x69c3da8a8f0596 0xfb43dc815f013e) (w 0x27d45e18a890a42 0x15545418783135e 0x1f040d2819113f6 0x27d428d409f8cfe))))))) (q (q (q (q (q (q (w 0x19fc5418783135e 0x27fa0d2cc950323 0x6920d3c5c50cd6 0x65c0d3855f0956) (w 0x197204fc09f0322 0x77c74d4191801e 0x20c3d7876516c6 0x65e3da80731886)) (q (w 0x2fbc4058bff0a39 0x57c0a0816d1bb6 0x77c121819712f2 0x310c04187af0eca) (w 0x65e19f801100e6 0x5b45ff8ddb1015 0x1c720d2c7650282 0x199429987c90a5a))) (q (q (w 0xbfc15181a30f8e 0x1b2c35b82830326 0x9fc05e80010d0a 0x1b443aa82e105ca) (w 0x1afc36f86e1001a 0x77c121834712f2 0x802000c7c10b9e 0x182466486f30086)) (q (w 0x14b44e182390142 0xd9c11987c906be 0x2e9453683a306e2 0x43d783ed07de) (w 0xad40088765034a 0xf43e08a3f032e 0x2fa446e4001896e 0xdc45408459027a)))) (q (q (q (w 0xf446858000807b 0x13845ff835f1862 0x8c3da829106ce 0x4f401e8a050f66) (w 0x1440418c4310ce 0x445de83730012 0xfbc1e289b88003 0x10e09e801107da)) (q (w 0x15f43418ccd0001 0x30c40cb4083851e 0x281451f87b50f66 0x64e3e080110046) (w 0x18a43df803d0b6d 0x138404181930f62 0x26ec007801117fe 0x10e66680428327))) (q (q (w 0xfbc20589c31501 0x10c3418371136e 0x43d840438022 0x2f6c54987bf0c52) (w 0x64c1ac835b0816 0xeda000c0430106 0x13342658e2b18e6 0x6000800f1376)) (q (w 0x10c408e82930679 0x2a6c56283070f66 0x1e5c1cd858d0622 0x13845ff87bb0f92) (w 0x8c3da84b71376 0x502021ce0510d6 0x534041c15f1cb6 0x2ffc3dd87c90f2e))))) (q (q (q (q (w 0x1edc43589bb09c2 0x240c01187b50086 0x43dc8c9511de 0x10e5a480018f86) (w 0x1f020a0c0f716a9 0x17544d887b316ea 0x1b8436888cf0eaa 0x5040a786bd0dbe)) (q (w 0x1f0c323889b09f2 0x12dc02187c51692 0x1ed418889bb0f76 0x1f245ff87970046) (w 0xa24683404389c2 0x2f3a0c9cb771bca 0x440078b47007a 0x10c71287c51206))) (q (q (w 0x1a5c5e6403d9376 0x23bc483863f001e 0xf44dd800116fe 0xc2201ec03d0d92) (w 0xf476840439132 0x69628a8bed032f 0xc7c11c88c90f69 0x15840cf84b70ee6)) (q (w 0x190c32385f70c06 0x13845ff87970f92 0x14b44ef835f02be 0x69404f8197007a) (w 0x10c64a409f8a32 0xf4341803d013e 0x159a01ec1970002 0x58c021c38f0b86)))) (q (q (q (w 0x6740c486c90c8e 0x27e05682790332 0x58e1678d2b12a5 0xd640b181b31641) (w 0x9e40ce835d080a 0xdc3f78cee82c7 0x152c11b801d06f2 0x308c576889a803b)) (q (w 0x58c3238043003a 0x8240cc809f02f2 0xd7430983590a62 0x2b413c8405033a) (w 0x19f428f864d1422 0x192c33f851b0c92 0x7610882150cf2 0x1ecc3e086890f75))) (q (q (w 0x94c3d78c890f6e 0x284411c8405003a 0x2b41f9864b0c9a 0x19e433f851b0a3e) (w 0x218a00ec211042a 0x10e0cc838f173e 0x85433c86490d91 0x2c9c4a9409f8422)) (q (w 0x24e4353416386be 0x8c13c88ab02c6 0x19f400e8043013e 0x192432585310c9a) (w 0x19fc28d851f015a 0x7610882150cf2 0xd840d08c890d25 0x1ebc35385430a8a)))))) (q (q (q (q (q (w 0x170c12b84111272 0x14c411c801d0dd2 0x2b41f986490c96 0x19e433f851b0a3e) (w 0xc6a00ec211042a 0x1f12021c211042a 0x10c3dc409f99c2 0x13841b58ed08087)) (q (w 0x338402184f915da 0x133c26e8211042a 0xc0c3cb401d803a 0x58e01188ee8087) (w 0x1f3a0d2c05107ad 0x1a040d3c6d51212 0x2f3a0d7c64f0357 0x1b1c46e83ef00a2))) (q (q (w 0x6ee4d9800e8373 0x27ea0dfc01119a9 0x11d20e1c8a7079a 0x26ea0e5c011086e) (w 0x76475641d18eea 0x79e01187b483b3 0x254a0fbc0231069 0x226a0fcc53114b2)) (q (w 0x82e27f81fd940a 0x7e2106cc6b0ec9 0x2aac4a941f993a2 0x140fc81b7105a) (w 0x7f433f820b0006 0x7e400f818c83f3 0x29646de853083f3 0x115a0fcc1f910be)))) (q (q (q (w 0x7e40db83751982 0x36f44a941f983fa 0x11841af41f983f2 0x32520fecd570c86) (w 0xafa105ce49036e 0x348c52c81b70126 0xdcc64a83730f72 0x83e30089528127)) (q (w 0x7de0fb83730415 0x2bca105c003170d 0x33470c4217848a 0x86e14989eb1cba) (w 0x32606680c90755 0x88e0018087181d 0x148a013c69b004d 0x13e4178815f0c22))) (q (q (w 0x8c0a780f7100a 0x1845d28058844f 0x18603f8a0d0746 0x1f0a115c19b137d) (w 0x22e45a9422d9892 0xfcc544860a845f 0x9062ce835e8467 0x187c126cb490f8d)) (q (w 0xd6c4ca4259993a 0x337c52242618022 0x9061b8824084cf 0x441af808b08e1) (w 0x56e0be815a8117 0xe7a134c4f70015 0x26ea123c247121e 0x9b627b851f1182))))) (q (q (q (q (w 0x5c416d84890d31 0x7c432c8a0284e3 0x9ce33f8be483e3 0x9ee3c1855512f9) (w 0xa0e1f880571079 0xdf44bd80570f95 0xa4e2aa86aa851f 0x148a064c0c90011)) (q (w 0x1ca45694185830a 0x10dc13342978ae2 0x13e437b851b0dd2 0x49e1ad812684cf) (w 0x117422c8d7d1991 0xa761b881b88533 0x147a151ce2d1375 0xc1453342ab89ca))) (q (q (w 0xb1e0d9818c8573 0x198c4ac86310b71 0x61e1a381870dc6 0x3042151c2a3001d) (w 0x33043e242cd8796 0x1be037878c859f 0x1f4a16cc8430f89 0x1ee43158a1503be)) (q (w 0xb7e5a4830885b7 0x11d2173c6550f89 0x133c73742eb915e 0xbfe63387c485f7) (w 0x26ea183c5dd0f89 0x1f12184c00f1c56 0x6fc3e2430b978e 0x240c1138906837f)))) (q (q (q (w 0xc564728cfa8627 0x57c00083130a4a 0xc6e3c18e728627 0x69c18fcce50079) (w 0x57c291852509ee 0xc4c17888050846 0x3a12189c80505e2 0x23b2191c8c1007a)) (q (w 0x5343e4432783ce 0x5363cb87b90f76 0x69c27b80110626 0xcb608f87ae8653) (w 0xea2197c01111dd 0x2c41a85050016 0x390c5b143378a0a 0x32546f28b770512))) (q (q (w 0x14140088163065e 0xa24721432f866e 0x140a19bcde516ee 0x1f8a19dc00b010a) (w 0x285447b82db052e 0xa5e3d787b90c56 0x254a16dc60f0c85 0xd6c27c853115b2)) (q (w 0xcf647284fb11ce 0x67c2cd88e50379 0x239c5b382db067a 0x18043e741bd89f6) (w 0x239c0de85c30c7e 0x13e447741bd89f6 0x313c29e8044867b 0xcfe27b867f020e)))))))) (q (q (q (q (q (q (w 0x17840da8c75046d 0x33a419f82f3040e 0x39ec1948c1f02b2 0x9f44ba86150422) (w 0x69c33f82790456 0x75c2b385170a26 0xe3c21483cf0786 0x27645cc420789f6)) (q (w 0x13ec32182071486 0x6f420e84f909ee 0x2162103c64703ae 0xde46f286150bc2) (w 0x190c72582790456 0xe3c2b382070046 0x13ec20e864703ae 0x81e0de84f9034e))) (q (q (w 0x152a115c5e11559 0x33a411585f5057a 0x392c1bc807901de 0x145c27c84fb0cfe) (w 0x3a3c37f4079871e 0x32243a3894b06c6 0x2cb415f87af0bc2 0x1e42b38a6512ae)) (q (w 0x13e427b867f0c2a 0xd4c0de83f3034e 0x1d043218517040e 0x191c1c78429079a) (w 0x2a1c4b1407989f6 0x81e0cd82ad0562 0xe3c103841d00f1 0x6f428b86470c86)))) (q (q (q (w 0x1e63e78315067a 0x8740ac81ed027d 0xd44194413f983e 0x168473d895b027e) (w 0x19fc1e683c3079e 0x4fe28b851309ee 0x1d943d9816d0459 0x5b63bf87b50f92)) (q (w 0x13e45a4820f0839 0x3ac04e41bd8c86 0xca43008295066a 0x66439b82bf165a) (w 0x29944a988250336 0x13e40d384f70ace 0x191c03c85170a26 0x7b60de8d570c86))) (q (q (w 0x149c29e8045052d 0x17d44e58037027e 0x31c67d81fd0582 0x3ac06080c50186) (w 0x1e41f981a709f6 0x13e40cf81bd0a9a 0x7b42ae86030cfe 0x11632186010c8e)) (q (w 0x244465f81a10275 0x86c225816b0f5e 0x13ec14f88ef0456 0x153428b8513034e) (w 0x13dc27c819f037a 0x7b42ae86030cfe 0x11432186010c8e 0xca43ff86a0808b))))) (q (q (q (q (w 0x69c301819f008a 0x7b42ae86430a2e 0x11627c889b0c8e 0x240a03cc2010f91) (w 0x217a022c4f9008a 0x1f450c40c590f6 0x3ae32987c4818f 0x1f1209dc2890f89)) (q (w 0x17cc3e2413f8c06 0x7b632887c4837b 0x1f120fec52b0f89 0x173c2984207912e) (w 0x8762f087c4841f 0x1f12115c5eb0f89 0x17643e2422d8bca 0xa262ef87c484f3))) (q (q (w 0x1f1214bc5cf0899 0x10dc3e2429f8c92 0xac621d87c4855b 0x113a15ec43d0f89) (w 0x110c3e243158b9e 0xcfe2e7865c867b 0x1f121a0c6010f89 0x26cc3e24295852a)) (q (w 0xd2e50d87c48687 0x2bb21a6cabb0f89 0x2a743e2434f8b9e 0xd964f087c486c7) (w 0x2ca21b6c4d30f89 0x21743e243758b9e 0xde62e78b2686ef 0x2e9a1c5cb7d0f89)))) (q (q (q (w 0x2d5c3e243938b9e 0xe7e62987c4872b 0x1a921d5c5cf16dd 0x36f43e243b18b9e) (w 0xed659687c48767 0x1f121dbcbed0f89 0x382c3e243bb989e 0xf0e40d87c48783)) (q (w 0x1f121e2cdaf0f89 0x38a43e243c79c5a 0xf4673887c48793 0x1f121e9ca530f89) (w 0xaec3e243d5954e 0xf662e789528577 0x5ba1eec5cf0d4d 0x173c263416f8b9e))) (q (q (w 0xf862e7899887bf 0x1f121f1c8e50f89 0x2fbc3e243f7888a 0x105e2e78b5e881b) (w 0x1f1220dc5cf0941 0x173c3f240cf819e 0x3e00787c4883b 0x1f121ccc3990f89)) (q (w 0x31cc3e2437f86fe 0x10a62e78c648847 0x1f12215c9d50f89 0x27343e2428d851a) (w 0xb2e16587c4885b 0x1f12219c9dd0f89 0x196c3e2443797f6 0xce619c87c48877)))))) (q (q (q (q (w 0x1c2a21ec6cf0f89 0xba43e2443f8b9e 0x22604487c485d3 0x1fba143c2870f89) (w 0x8a43e244438b9e 0x11165df87c48453 0x1f12000c0010f89 0x6ec3e2403f807e)) (q (w 0x4600887c48377 0x1f120cbc5cf032d 0x28fc3e24117822e 0x113655a87c4888f) (w 0x1f12045c08b0f89 0x173c3c541cb8396 0x98613087c4889f 0x10210dc21b0f89))) (q (q (w 0x64c3e240418b9e 0x114673b87c48327 0x1f12133c2670f89 0xa8c3e242998532) (w 0xc2618487c48547 0x1f1218dc31b0f89 0xca43e243138626 0xcde19b87c48653)) (q (w 0x235a197c32f0f89 0x74474244558ece 0x1086283842083a3 0x190c6c680f705d5) (w 0x359414b42eb8cfe 0x36e06d874888af 0xcd2037c17100dd 0xe6c37c41718422)))) (q (q (w 0x102c2d743358b1a 0x102e0bf869f17fe 0x118637087550cc5 0x1f62233c4d1001d) (w 0x3732234c891053a 0x8c2e6446b83ca 0x12462ad83868913 0x1ec42448c9d120a)) (w 0x139c274835f0046 0x249c4e5106a 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,131956496638066),(5,123160269013145),(7,995415378846400626),(8,14967038066),(9,8486502194534135013582),(10,69521425977625283432923336),(13,8486322025807343861928),(14,1139547610023338157),(17,1581239),(18,1925313),(19,69521167511511578000433302),(24,100617193595030),(27,113259563843727),(29,515043509127709532471063355532),(30,15101305032),(31,1139547609687761010),(32,69823768117498631878320243),(33,85766269542459),(34,15101321425),(45,465519862336850895076083253388),(47,72845418363038630533013646),(48,8191291231262745960587),(49,96218610016391),(53,67706930150789202828198024),(55,1008889885924794401),(56,7932807100959110078600),(58,1040428282691068039),(59,792676968012324879),(60,138554573144173),(61,1053962173599563979),(64,435807790716356108556700885127),(65,1013423726081351713),(68,8892371093253319123058),(69,619045283798325299551797837938),(71,67707963330606158870315041),(72,117659959230615),(73,136903090692231),(74,64987511238522682488291475),(75,2031809),(76,12987624843750588809241),(77,4787223137138765071650748412035208),(78,544759510679549847462585991314),(79,1139547610761625714),(80,37782916774043986778521632),(81,71334740848004539675189385),(82,71032915230467257751773318),(83,1999078),(84,131951059542065),(89,9224430507025579278504),(91,62870636662092568835793031),(93,139105000104109),(95,309521584070553912365539541018),(98,136355214287062),(99,61057211016662830317445259),(100,8670956116771471442054),(103,1126024162059640946),(105,8302034747199432425629),(106,75566055066685181730726027),(107,136355549724784),(108,123155504037921),(109,37782326473739374294351901),(111,64383048328715367900954771),(115,8855446079355061403737),(117,16846119026),(118,131954281414705),(128,8670956116774760267930),(129,9187564045425673248975),(131,981886983751221391),(132,5111761497232619485836955431338016),(133,824258249356419210),(135,11843890687883350868028),(139,8670956121169920614514),(143,1121528812326477993),(144,594282250333222840224126910603),(145,123323420671523352985853984),(146,136349642924089),(147,8892330560856673296523),(153,16644825307),(154,9224358427989453955211),(155,619037123143232545580559597714),(157,100617462112370),(158,123709286916303),(159,136905640812658),(160,8597223191922794225817),(161,12987016787981637378080),(162,1058448728716075162),(163,126455515504777),(164,1491065),(165,6936818041062914310258),(166,9298140915529011134496),(167,105563586494497),(173,1013431976378736785),(176,85772108693537),(177,1753281),(178,85772108308513),(179,128657490829387),(180,14899699826),(181,5111711971772808855189187672096916),(182,623994322433396013707347976272),(183,851282596436689011),(184,9298023808194401697969),(187,1013431972687749265),(194,1013431975909269657),(195,309521583996838996413585424416),(197,56826413324833400894414988),(198,136901748514982),(200,623997648529084118404787978426),(201,1085494516071653490),(203,123709890822259),(210,71334740861516985543000203),(211,16980386015),(213,16980590817),(215,16980385979),(220,8523395679382549422278),(221,8154429267762761384050),(222,1099002567986659442),(223,118207567519858),(224,6125540257300004097690147737665578),(225,1121528813870227632),(228,76171514118675878886400139),(229,118211795402866),(230,36271648864101102483046444),(232,1013431976647139473),(236,128102769434758),(237,8228090126223656927371),(240,7084112724291507142688),(243,1499200),(246,16846250098),(247,138553499271261),(248,1103511113872875695),(251,1008920128266493985),(252,963884132261617799),(253,131955220553809),(254,129208120270962),(256,131957099831405),(257,16175128691),(258,309514329630138468605683433504),(259,842271545871089778),(261,8634008573885799587975),(262,83572547919905),(263,15705333875),(267,279805884528870633537433624608),(269,75566202636138019198263410),(270,134705409581170),(272,8892371075658583056529),(273,8486434621845811880075),(274,309519165923789306921090285597),(275,118209782186017),(276,69823657405501293500457074),(277,124808731189362),(278,138003944726642),(279,13023964301730452537376),(281,8855428065509931876433),(286,106113610784913),(288,69823657405504043890573454),(291,279803768724034196522601160718),(292,8522936229746849488941),(293,29319882544340230889340957),(294,16175128696),(295,111225787599529899735916561),(296,33851841631294956146851856),(300,1974327),(304,1035946126091075698),(307,8892366595152122929266),(308,122610244763801),(309,8634085150470546735193),(310,132506252435616),(312,36573585072016539659739153),(313,9335174020214560358581),(315,309519165923789306371334471709),(316,138005152817266),(317,75264524642109967228846253),(321,70730351783723065270427790),(322,5071147160726345065525502102618246),(323,579423041849188856644397875314),(324,134705409843314),(326,8338932741693915963506),(327,38884584380628900962650521809666031750),(328,8191291231262276436107),(329,76171514199766513923522731),(330,100617327632498),(331,981901281160478835),(332,1035949424625729650),(333,66800715464475091397607563),(334,1040453574143377615),(335,16980598898),(336,6368958884011645846577117779017768),(337,8302030246898474532978),(339,139104932995279),(341,1139534415682338973),(342,118211795902578),(344,120410819158130),(345,1040432131384664178),(348,14020646961052125765691),(349,1058472919582457970),(350,117112149532786),(355,1121523313359118511),(356,12987156399570354298912),(357,136904768397426),(358,9187559534127987933328),(359,1058472919313989746),(360,824254950418817166),(364,1017933926738837618),(365,16711852213),(367,75264524615085620752662728),(371,16845856882),(372,9187564043226246914162),(373,9261387039519393898649),(374,8523400185179522089113),(375,626465367915641610839782539297),(376,105563586428961),(378,69823657423518442399604878),(381,9335178524913632428186),(383,16980361330),(387,76473745650166568704155762),(388,8597196169775274377330),(389,842266599142613106),(393,105563586183201),(394,981902380672106611),(395,120410953146515),(397,9187564043225106022514),(399,1135030815988334748),(401,8892344075500691595409),(403,14362869824),(404,1013432524591038578),(406,1121528812326428718),(407,122603197702177),(410,309519165923762285324668370958),(411,1040432130981765234),(412,75264155689190452209442930),(413,67708074128178485023350927),(414,118211661160562),(415,9298289545313575714931),(416,136905641074802),(417,986406529451376754),(421,8670811988389457387634),(422,1013430327111688306),(423,8191336271657536372851),(427,220457719136328),(433,1121528813870293106),(434,9335020892325443477618),(438,1139540462795399282),(439,981896331680506002),(441,118211393020039),(442,8523395681032286576755),(443,120410953269362),(444,8191336271657335070835),(447,846779546564911218),(451,139104932921458),(453,16711590002),(457,981902930159935603),(458,8191345281052122964082),(460,990912328974811250),(462,309519165923789298674753200160),(463,68312389450507019835555954),(464,1900664),(468,106113073422369),(469,76171514195260713998024819),(472,134705007009907),(473,102816619225202),(474,102816619479154),(475,15772401778),(477,75566202600093828680663154),(479,67707963330605608711839777),(480,986406527370879090),(481,14698602610),(482,1049459124130234482),(483,986406529921523826),(484,120410952876146),(488,1139547609687883890),(489,9224493557419087405170),(490,8458383828544200429253820173221914),(492,15436791923),(493,12322906976431257542726),(494,16644882547),(495,1040433780786274419),(496,837770147750289523),(497,16711852146),(500,8892330559207405863110),(507,1017933924591100018),(512,70729023122680671581364238),(516,9298244509318174482601),(517,8302034750497967579293),(518,8302003222002040750194),(519,116562259992721),(522,8892389111500119351435),(523,4665503920111717103122904545017971),(525,8080637788417044865139),(526,16644489331),(528,616566683378437516999183941785),(529,8523382168583935721586),(531,896306371543924372040243961903),(532,76171514195260714602004595),(533,842273747041992818),(534,842273746035228786),(535,1080987070167130256),(537,846779546565034098),(539,1121528813870030962),(541,623997044324487282061497999474),(542,15101288562),(543,1121516168143847539),(545,1103501769634365555),(546,9224493557421100908658),(547,118209782112370),(549,571996610354788220889556443309),(550,842273747377660018),(551,1103484175300837491),(552,71032915262005098922950770),(553,100617461899411),(554,91280983714334314741415950),(555,4868335444997506042271882347151475),(559,8670969634721742692491),(560,1445724207648178236),(563,8302030246898272804978),(564,1117014767338905782),(565,932341891634405515),(569,8191322758108935299219),(573,75566497802060897743159435),(574,106114617442449),(576,1008923974476701785),(578,12987052816778052313120),(580,1581171),(584,1139547610426187890),(585,1139532212296941601),(586,856711332602670283501880361034),(590,8302034752697259393227),(594,9335065933273814474897),(602,1085491220153893021),(608,9224214307853374431371),(612,67103279127421206809239691),(618,66196547657538609962229900),(619,139103053766856),(624,139103322218696),(633,106114617417881),(643,9187519002281499877529),(648,9298122867041077305433),(663,8080516178031825715357),(681,1621361843598065703),(683,8228180197664971964550),(692,9187564032777866510481),(698,7932820613957418115208),(699,279807093454649707523289243680),(700,9261287961978067312778),(702,1925302),(707,7896044216647773003834),(718,999912930488664206),(721,76473782548146221928120477),(723,9187564032779745624237),(725,76171182140358783877128334),(727,123709488234656),(731,1040449725315276938),(742,1491059),(744,4612203982417885093917),(756,118210050842771),(766,36272091640008663909163026),(773,1080987069696835665),(781,71333523232276441975726225),(790,14462787848422581518390),(793,109417084915129649931706447),(794,9335110968169301704872),(795,105561505374267),(796,66496823744058005491163275),(811,1085496717511073962),(823,69823805010983480225874094),(824,1837521980254421017),(829,344407298648310674709989966279444238032928),(833,2031846),(836,264946674421302480245042307086),(838,139103053611165),(839,224853617901608),(842,3547451),(849,102816619585650),(852,626446022704158281875865084041),(855,14757935753601934344246),(860,18943669410322057190275958781503733807),(861,3350823),(862,96722588789153246367678496),(863,19647258394225192691089440),(865,70729023460508926341382190),(866,34155991687194967395319822),(870,132505379938449),(872,3383611),(873,85771571437601),(874,16644841695),(878,68010231737543660301041803),(883,3547457),(885,1013431426891784399),(886,3219811),(887,36272091640008665385730100),(888,136901480063142),(889,123709488251030),(890,106390084321065885076029457),(891,132506252443855),(896,8191291231262276198539),(897,73752592532275843088703636),(898,3416411),(902,1013431975909368011),(906,3023201),(909,999917329071923347),(911,120410953375858),(913,2957607),(914,36271648864107700828045351),(915,127005875159086),(921,9187564043223428407462),(922,33853944816845430664527916),(926,1139544862318485724),(928,15101321294),(931,1080969473349263407),(933,1418702609883955260),(934,707145415577936006),(936,11806208973589243494429),(938,3416445),(941,1013431975439507601),(943,3383659),(948,30908242657111673064529238687224348704),(949,6752319075129433923726),(952,117657945956491),(954,1013431975439179921),(956,14967070816),(961,1121528813870252205),(967,1058466322848465038),(969,1117015867252736089),(973,7084252354570109820987),(977,76170628670473784838586524),(980,1121528812594897041),(982,9187564045425672847533),(997,70730351783723065471516810),(1000,1080959577744744497),(1004,16644751542),(1005,36574175444396339576037408),(1007,15436529779),(1016,62871780292669494613074056),(1017,96768768565387),(1019,96718677764131256539545629),(1026,123158188490785),(1029,1013428127551529110),(1032,120410953375847),(1039,869289297358094493),(1042,15436791990),(1048,1085491220153868441),(1049,37783101309046414865981457),(1050,123158188458017),(1054,70730351783723065270190218),(1059,279807093454708262015361998880),(1065,67706930240855147390500897),(1066,76171182131347188388020378),(1067,1013431426086076573),(1069,1139547607406141609),(1072,968358042658816138),(1074,9187564043226247192749),(1076,106114617516192),(1077,16711999689),(1078,3383599),(1079,83022926962826),(1080,2892091),(1081,131951059804241),(1087,954876934080757899),(1088,12322861933837510909966),(1090,100617059221639),(1091,100617059246215),(1093,11806425149669892284448),(1097,11142315338119512449038),(1098,11142887365099632590862),(1102,7674696810111240904840),(1103,15772475606),(1105,139104395559032),(1106,19647258443765338347929626),(1108,123709756276893),(1112,309520072249192106574746091552),(1115,3514721),(1117,1445708812874547232),(1118,1491047),(1120,1085491220154228896),(1125,120407060603014),(1126,102814874558598),(1127,3383643),(1128,594281949282553230761127018528),(1129,27808651491857247890653210),(1132,109412398870107956040917039),(1134,1040449725382910154),(1135,128646820257835),(1137,29319845722916825407553568),(1140,7121280982050149761170),(1142,117660630564928),(1143,1753270),(1144,3547439),(1146,869290946961080477),(1147,138552827887740),(1151,136353804664890),(1153,2031830),(1154,2031671),(1155,2031798),(1158,1004406083547447435),(1160,119859250946183),(1164,1085495065290580110),(1169,74962256293718160435437736),(1171,16779059407),(1172,3383631),(1173,127005875372078),(1176,1504315530608689166),(1181,103916131229862),(1182,626468390230195155961357385932),(1186,1040432130981970062),(1196,3481969),(1197,1126029113016426669),(1198,623994324020014200917109104779),(1199,123155772473377),(1200,11806208971939372072977),(1203,6494024117452704669832),(1205,9298244509318241452204),(1207,8191340775257230852246),(1208,37783211921949166198521888),(1209,932325396946477190),(1210,98967926169768),(1211,34155991687204313848209440),(1212,19647258394225192691040270),(1215,37783101309053563100954672),(1216,8633913992245169733770),(1217,71032878404550149321121931),(1221,132505379938511),(1222,1058442131310518414),(1230,32644945066126123295170586),(1231,103915594293390),(1233,16980025464),(1234,109411771653779054783848495),(1235,3416427),(1236,16980582514),(1239,139104932995244),(1240,14020088508102268911676),(1242,13577366650333239574576),(1243,1040449725315760270),(1244,968390482010407111),(1245,123709890977992),(1250,106696890622551815101317200),(1251,2039913),(1253,1004405533187612826),(1265,119857236893723),(1267,118209782145162),(1268,9224371956382669840538),(1271,127007620407462),(1273,8855450587356829696157),(1277,1121528813870252208),(1278,106115489833113),(1280,1130532713315066002),(1283,1126034062429536370),(1284,12987070831177367224352),(1285,12765709902292852490266),(1289,66496823744058005826723980),(1290,128657223237738),(1294,136904701542604),(1296,106114214789265),(1301,106115422724249),(1304,309517654397557380915957006361),(1305,1085468127255666827),(1306,1589839395724034140),(1307,39216688545572550453213186462837874828),(1315,16980582487),(1319,16711999657),(1323,1040445325121503367),(1325,136905574195431),(1327,75566350250608711869808815),(1328,105563317608481),(1329,623994322211679260863409545230),(1335,11142698173774585741350),(1337,75566055066682432951656587),(1341,71032767724081858169102478),(1344,127008023134415),(1345,1121528814205984976),(1346,114852565058373787260248124),(1347,12282380423),(1348,123709823836368),(1350,34156139261156903793066016),(1357,4612172457219889520669),(1360,100617126535334),(1364,132503030833198),(1367,9187577554025263325362),(1368,1139548708125892746),(1371,138548934877277),(1372,7416298266895443984529),(1374,8523395679382683443335),(1378,309519165923766794971811274812),(1379,4612208486017445355549),(1380,111225787599529898595065903),(1382,792729753094414482),(1383,106115557032093),(1386,96768768655499),(1387,626473226929687874697927688392),(1390,34155991687204313848217632),(1395,14020088509751939129436),(1397,1139547610023600335),(1399,1121523315976626377),(1403,999917328065290393),(1406,1491031),(1408,8670969628123867521163),(1409,37783396411922745173442592),(1426,123709823836320),(1429,9298244509318174605513),(1434,121510733349021),(1435,56825306493165181198278796),(1440,1040453574143320214),(1442,1121523315976560841),(1443,1040453574143172743),(1444,16712081639),(1446,62871558931738411075223692),(1449,11806479192865622130720),(1452,11806479192865622065184),(1457,123158188392481),(1458,136904701280428),(1459,16712081577),(1460,761196308224721041),(1461,123709488210123),(1462,1884275),(1465,139100905865373),(1466,15772401851),(1467,127005875372207),(1473,5050916748228279694518374927654944),(1483,1044962122311327951),(1490,999913480378474635),(1498,15772475506),(1505,9298244509318241714379),(1506,76171514199766512648708300),(1510,9187564043226314367183),(1514,34155991763780352463994912),(1518,16980361403),(1519,579393721486745410181135597585),(1521,16980582581),(1529,116009685147786),(1531,309519165923712737481087778833),(1534,37781330205425513064038426),(1535,123709890822301),(1538,96768432914478),(1542,8191286724913870004363),(1548,8302034753246746378385),(1560,1135009371148263485),(1561,1040448076048335047),(1562,10403111055),(1563,8633913987295756763182),(1564,127005875298350),(1566,1126024165750882418),(1567,13577312604388730609711),(1568,96768164479022),(1569,113811198722191),(1570,113809252540462),(1574,15772401883),(1578,127005875363990),(1580,11806208973588706598929),(1581,623997346519053195675186856106),(1582,1040455773166624934),(1583,9224358438986180673678),(1584,1040449725651321031),(1585,69823804979453883109982342),(1588,16980467934),(1590,127008023109782),(1595,96718677547955175890878481),(1596,1121528813870399654),(1599,62870046285209169762017416),(1604,113259361722383),(1609,1884247),(1610,1884374),(1611,1753191),(1612,138553095626845),(1613,1914091971288039472),(1614,1884215),(1615,1925175),(1616,1884342),(1619,85768417058849),(1620,105563586043937),(1624,56826413423925238221193362),(1627,1925241),(1629,824256600088977543),(1631,8523413693231168536710),(1633,995415378779332754),(1634,7416311777694326096007),(1635,6862977020473640075402),(1637,1013431975372128413),(1640,1040455772629491847),(1641,12322906976431257542670),(1649,12282093703),(1651,1414215499172503602),(1653,14967038048),(1655,8191322758107861549202),(1656,788210208870621318),(1657,96217066512527),(1659,1139547610761887858),(1661,123709286916241),(1662,96768768532615),(1665,8633913992795529773222),(1667,132503232192687),(1668,11585037196439035723823),(1673,130303873360038),(1674,12987016787981905813536),(1688,13355929156955920621615),(1690,122060220260487),(1694,896308694488260742),(1707,16711819465),(1708,309519165923789313519502458912),(1715,14966972506),(1716,2072758),(1720,100617462005907),(1722,1053967119656853683),(1730,981870491076845706),(1734,118209782366361),(1739,8191349784655643107526),(1747,102816485367922),(1753,1126034061355532402),(1757,846779546565165170),(1759,842273747176325270),(1760,842273747176317063),(1762,100615582834826),(1773,118209782145048),(1775,131951059410991),(1778,127005875388591),(1786,1884281),(1787,1753203),(1788,15101321331),(1792,7932924203346387214481),(1793,16778977487),(1795,15503081578),(1796,15503638697),(1798,1657461559653957680),(1800,9224218816400804126867),(1803,139104932995265),(1810,2031731),(1816,11806425149670160719904),(1822,1067480117562171565),(1825,98967926202513),(1829,127005875183751),(1830,932341341542989959),(1831,837770148085809267),(1832,747804643539490373091471999016),(1833,8523413693231168536719),(1834,70729798237268071574225031),(1835,102816619348082),(1837,123708950970513),(1841,1013431976177434769),(1846,1013431976714731727),(1854,2031851),(1858,1013431976714248337),(1868,8855491099955487432747),(1876,14967070798),(1884,1121528812259319953),(1886,842269349196734606),(1893,23878683284360327426474001)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2521952 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x58420f85af1bed 0x107e249815f032e 0x107c0b2c1650f79 0x1224178441f8926) (w 0x107c0d384a48927 0x1224402441f8926 0xbec1774493883e 0x91464d86e285df)) (q (w 0x32c1e442fb9c62 0x1f7a065c39f05b2 0x1d3405a439f8cde 0x7cc10740b7816e) (w 0x44224cc009197e 0x1e6c406402d805a 0x12dc68a449b9862 0xc6618c8350893f))) (q (q (w 0x616178818502c1 0x422250c97316c5 0xab41f488731352 0x11b4408862102d2) (w 0x1d940b9800900a2 0x1f1c3df80230f6a 0x33462185571bea 0x1f22252cc950032)) (q (w 0x25e418284a79352 0x5a470387b303be 0x5cc1218df71206 0x1cc01187b50eca) (w 0x68412344ab8f5e 0x40414289ef096e 0x1f0c217834f1402 0x141461a80731692)))) (q (q (q (w 0x9c43e3837102e6 0x23741f987651bb6 0x1ebc3da800900a2 0x129400c85570956) (w 0x40601180cd1886 0x6843e1854d0d89 0x91e62e8bcd172e 0x1f1c1238101041d)) (q (w 0x23741f98ddb04e2 0x155c255800900a2 0x1ed412184a50032 0x310c3d787650046) (w 0x422080c073019a 0x1c7c0b4808905fe 0x12ac46e83f30202 0x8c3da8173094a))) (q (q (w 0x155c00480510eca 0x22606680191886 0x4060b4841b0629 0x33407f80931205) (w 0x116c321890282e7 0x33427f82478892 0x91e066824684e3 0x15c62f8df701d5)) (q (w 0x25146e282470992 0x9c464a80cd1886 0x334453d820a850b 0xa1407f81f90042) (w 0x32540668c43128a 0x103c04440ff84e2 0x1ef4138829107e2 0xac46e283ad01fe))))) (q (q (q (q (w 0x7e66fb8173048e 0x90c62f811d1149 0x77c1d687650112 0x329c70380ff0f5e) (w 0x3543cb83030f7a 0x3ac64a81f906d2 0x8c3da82471bee 0x5cc6e281010f66)) (q (w 0xbd206ac0cd04e2 0x91c15880d500fe 0x5cc6e28271192a 0xd0473640d59bee) (w 0x3545a486430002 0x9c464a8df71206 0xf4093800081ab 0x2409e85011512))) (q (q (w 0x188406a80cd06e6 0x140409e829d0f7e 0x140428d40ff81aa 0x5ce32181248203) (w 0x2b743e3854d0c7d 0x83407681730c32 0x1f0c08083f30826 0xab422d84590dee)) (q (w 0x3dc01187b501fe 0x190c3e340ff81aa 0xab422d81018c32 0x21fc1f4417381aa) (w 0x1c02093c501024e 0x1a0a0fcc501081e 0x1f6c3e342479352 0x25141c787af070e)))) (q (q (q (w 0x21cc0b68247053a 0xa5c3e0842b03f2 0x15c028805506be 0x1ed41d183ad075e) (w 0x3fc41a87bd0a02 0x49c3e180f70046 0x3341b9800902e6 0xfc202bc0d508da)) (q (w 0x15c07f87bd0112 0x22606a846d0a02 0x3fe03f840f07d5 0x240b980570112) (w 0x33406a837308da 0x12c02a815480af 0x3560ba86388113 0x49e20981830a49))) (q (q (w 0x13fc1f884a90d01 0x33408280190042 0x30c43f5416d80ae 0x13ec21741738936) (w 0x20920fcc3eb07e2 0x9c61dc8247859e 0x11241ae801903f2 0x5b418a801f0006)) (q (w 0x15c06681050042 0x1524296828c83f3 0x395412e85c312ea 0xfac0058cfd1c9a) (w 0x7c00183b907e2 0x1bdc12380190042 0x8400f809103f2 0xc546618057020a)))))) (q (q (q (q (q (w 0x3340b6844906ba 0xc13883f083f3 0xc5400c8021003e 0x4140b6844906ba) (w 0x1f6200cc057019a 0x2c67e8e430716 0xc540fc81270032 0x414048816d1986)) (q (w 0x15f200cc057019a 0x334437401f80ae 0x2fcc62e87de8043 0x1c7c10780570123) (w 0xe7a093c019003e 0x140402b8127181a 0x6438f820f08da 0xeb40484127803e))) (q (q (w 0x15c38f820f024e 0x3282048c01f0032 0x27bc120412780ae 0x11b40dc8bf30b6e) (w 0x18fc482416d8a02 0xe3c5cb828903f3 0x90615685010482 0xbe20fcc53d03f1)) (q (w 0x1f2453189b105fa 0x241467b87551932 0x16f41e683cb0e76 0x15244f7854d06be) (w 0x8b4115828903f2 0x13c3d78c631bbe 0x904039804d1886 0x103c3e1816d0006)))) (q (q (q (w 0x24406682ad1316 0x7c3e080570f62 0x11b40dc83f30f7a 0x173400c8501024e) (w 0x224402401f80ae 0x2d341af404d82be 0x1fc07f83a30096 0x12741f5404b881e)) (q (w 0x2262808435027a 0x2461f5870d0771 0x116c1dc89b7014d 0x224048813d080a) (w 0x11b4066886f0a02 0x380a044c01f0032 0x116c0538c5d0af2 0xfbc1f8859d027a))) (q (q (w 0x2fcc04480210f1e 0x7c00c846d0a02 0x4f420e82ac8043 0x140400f805708d2) (w 0x11b414840898032 0x24600c85010042 0x4f421a843f0559 0x7c00c80890122)) (q (w 0x190c20e4089819a 0xfbc09e82ad08b6 0x7c0108089010e 0x15c00c850108da) (w 0x14441ce87848033 0x39c23f826b0b0e 0x26d438a86f4803f 0x14b40de40218806))))) (q (q (q (q (w 0x7541a9405783da 0x19414d81588113 0xc4fe80fc80cb 0x8c70440918046) (w 0x2b3c01187b1193a 0x377c44a40918122 0x2182053c7af1912 0x3840a940cd8122)) (q (w 0x1ee4008868081fb 0x3fe312862b05ce 0x1ec2093c2550c35 0x63207fc02301fe) (w 0x15c6d9416d9b82 0x2a0400c8c6c80af 0x6ae14f81aa8373 0x1260298049166d))) (q (q (w 0x6f63128011064d 0x6f60de81e70fa9 0x17220fcccfb1511 0x84413a422d8d9a) (w 0x13e40ad403b8076 0x91e00885028483 0x83212ec3b31199 0x56e41a814f02b6)) (q (w 0x1dfa06fc43901bd 0x116423a40998132 0x8343da426b89d6 0x9c60088c94841b) (w 0x1ef4084c8730211 0x9c6527827084eb 0x1f62142c25b0f5d 0x169a148c01104e2)))) (q (q (q (w 0x21c4504429b84ae 0x38c474c801f0542 0x71c1248b770f5e 0xad45a98b590472) (w 0xc1416e85050046 0x441828b83021e 0x6f419784bb0c5e 0x197c3e3801f8046)) (q (w 0x43e00887b90c3a 0x43c47f8a5b0fe9 0x4433285f70d7a 0x14140f3806f0976) (w 0x1c443aa87190dce 0x43c18281e0821f 0x79c03780110f72 0x10ca087c5050046))) (q (q (w 0x6f617e837f085a 0x14f419c896b01ad 0x8e408e83b51396 0x6f41a383d50d7a) (w 0x1b9c08786a30436 0x4433f87190e22 0x1bc25d865f0916 0xd5a06bc50503ce)) (q (w 0x120435787890906 0x7c0f0410f8a0a 0x14cc15a865f021e 0xc6c07383ff0702) (w 0x142c3c9827107e6 0x1bc06b850d0022 0x12ec282802303ce 0x4cc5238ab6803f))))))) (q (q (q (q (q (q (w 0xb2427e87b90ef2 0x3aa43bc84f712be 0x2ddc11c8c5880df 0x2c27e88ef03ce) (w 0x1b9c3d98c9509ee 0x13f403787190eca 0x2d24054406f8f2e 0x58c3da40a998b2)) (q (w 0x1b9c31387bf0152 0xfec23f850f0e32 0x1e5c3de87b30efe 0x13f43dc84ff0f6e) (w 0x2a627b806f12be 0x240a06bc47f0a1d 0x2a63b284fd0152 0x632073c18108f9))) (q (q (w 0x35c4727410f83a6 0x6062078b008267 0xaec0fe805510a9 0x71c150405583ea) (w 0x1b9c34a8347068a 0x71e0788474837b 0x74e25d88bb16a5 0x5e4069c0d30a45)) (q (w 0xa7e27d8c188493 0x10aa158c33d0129 0x44146425d84ba 0x24600380908023) (w 0x86a114c5010451 0x13dc0e8421b85ce 0xa36280829c83a3 0x23a214ec4f90815)))) (q (q (q (w 0x13ec73642c98046 0x10627c8040859f 0xbba143c4fd050d 0x3ac34042ef8c9a) (w 0x37da17cc4ff05eb 0x225218ac2f90372 0x1ebc3da87650486 0xc545b682f88637)) (q (w 0x37dc0dc87be85f3 0xf8413e43158c42 0x396c178427d8046 0xce60af8805064f) (w 0x285447b87690fc5 0xd5e3dc862b11da 0x1ed43e487f70f2d 0x1344375818486d3))) (q (q (w 0x126409d418589fe 0x2ddc17680ef12ea 0x6cc5278e4b18aa 0x9a613484fd128a) (w 0xdce075871f095d 0x16a1bfc1b30e65 0xe06033817d113a 0x51c19481790231)) (q (w 0x2a1c1628887089e 0x8c725864301e6 0x1b520a3c6d5000a 0x80420043878de2) (w 0xec02d438f82ce 0x5f41c080670056 0xe3a002c19d000a 0x143e887c91912))))) (q (q (q (q (w 0x69c5da82e90e82 0x51c48884fb008a 0x188c13880230652 0x13dc36a84f90f72) (w 0x338c0018cc70f5e 0xc1c3819e8007 0x188c1388c95036e 0x1ed436a84f90f72)) (q (w 0x6dc1da40038046 0x86a002cdf90006 0x312015c52d07b2 0xca412e81eb02da) (w 0x8c01583d90436 0x1400184f909ee 0x221407d8df68007 0x117a001c003076e))) (q (q (w 0x7f41dd400589fa 0x29840af80b68057 0x14145b18cf31952 0x12dc33c81ee8077) (w 0x18642a683a080b7 0x13f412387c317aa 0x13e43de85010f6e 0x9343df40b78472)) (q (w 0x140412386210c32 0x2dc062c4fd09f2 0x1f0c4e38bd4816f 0x18643df87c71692) (w 0x1edc27e82470c42 0x51e27c87bd0a02 0x5b6108821500b5 0xcc40cf81cf02dd)))) (q (q (q (w 0x15245b6416f864a 0xc40e781d708de 0x13f42808247033e 0x9cc712403189f2) (w 0x1e5c0b6816f0062 0x91c3de87bb097a 0x7bc25b867f0a02 0x173427c84fd016e)) (q (w 0x13e428084fd048e 0x91c30c89a28063 0x2de28084fd09f2 0x3894323810f10b5) (w 0x13e427e8501048e 0x91c05b819f0b9a 0x2de28084fd09f2 0x50c15283850399))) (q (q (w 0x1b7c38783470692 0x16c1998796821f 0x16ec68a858b097a 0x1b8c3728959116e) (w 0x2b5a0a1c7bd0f76 0x167c2d4820f15de 0xbf40a3805b096e 0x1efc3e38143068e)) (q (w 0x1f0c0fd86210c32 0x91c33f80b70176 0x1ef428087b709fa 0x12243da405b89f2) (w 0x1404123805b016f 0x91a02dc4f909fa 0x2ddc3df40b7816e 0x1ebc31085cd0287)))))) (q (q (q (q (q (w 0x2dc12387c3048a 0x13f427c803100b6 0x1864451405b8a02 0x16c123867f0176) (w 0x16e28084fd09f2 0x9143d786210285 0x8c3da80c50f86 0x13f40188501048e)) (q (w 0x140412385cd09f2 0x243205bc4f909fa 0x6dc00482fd0392 0x1b9c2f4818d068e) (w 0x143410287190f66 0x18643e380b70f76 0x1ef402d8c990f92 0x173431087bf03ce))) (q (q (w 0x13e427e8501048e 0xfcc4fd81fa80b7 0x1f1c31087bf00b6 0x91c3de80310c32) (w 0xc628084f909fa 0x19fc104821105ed 0x9541298b6280b7 0x18c040819e816f)) (q (w 0x20145b180091c86 0x1b4a040c00b02be 0x57c1a8825f09e6 0x31601481188177) (w 0x91c085c10b0b99 0x2ec5b18e4309fa 0xc427c85010016 0x6cc5b6414399d6)))) (q (q (q (w 0x1f411b86250f62 0x13f412381430092 0x2d8c4028e4301c2 0x1404675800b0176) (w 0x2a024c03109f2 0x13f428082470216 0x3c408a410b89f2 0x51e0af814381ba)) (q (w 0x2014040c10b0102 0xc4675800b0176 0x38c1af410b89f2 0x54c04783cb006a) (w 0x1f43f9803b10a6 0x124085800700ba 0x57c05d880516c6 0x13e40058ceb0062))) (q (q (w 0xec1d881008077 0x13e428084fd048e 0x2ee4348ace8093 0x55401980e1033d) (w 0x1f40af87f310a6 0x4064028b6300ba 0x1ec43e38281017d 0x190c3d9811d0976)) (q (w 0xc7406a87c91b1a 0x38415482af0662 0x1f44cf81011c86 0x91c3dd880516c6) (w 0x33ac01884fd0a02 0xec17e84f90016 0x11f44af40498092 0xc40af80490176))))) (q (q (q (q (w 0x20401d84f90016 0x14041238489100a 0xee01884f909fa 0x33ac01d83a91069) (w 0xb32018c4f90062 0x1ef201dcd5705be 0xf2024c2410752 0x1f6018851f0eb6)) (q (w 0x1260af804902ca 0x2ffc26883790b5d 0xa740af803108ce 0x147c02480d902c2) (w 0x57c018804901b2 0x20604880088093 0x15d422b80cd08ed 0x2ffc23383890722))) (q (q (w 0x1344291829d1062 0xc7a048c0310a3e 0x244018851f083e 0x3892048c15f0092) (w 0x148c04881850076 0xee0af80310a3e 0xa6470182e70591 0x103409e81b901e2)) (q (w 0xc4291851f0546 0x1f40af80490076 0x9941a9403b82be 0x28840cf407d82be) (w 0xe2a03ec07d02be 0x8c3d889050c4a 0x20203ec07d0123 0xb40cf408181e2)))) (q (q (q (w 0x204024402d81ea 0x20601d807d12be 0xb448882130631 0x4440ea83548177) (w 0x15d469e8472817f 0x20400480d1017e 0x55c0ae80470176 0x257c024815f0062)) (q (w 0x11e048803b00fa 0x257c0238089159d 0x4440af803b00fa 0x11c195802d0102) (w 0x1f44af804902be 0x257a023c0910076 0x20408a40899196 0x57c195802d0103))) (q (q (w 0xec03e895f0092 0x25bc1af40bb8122 0x1b4089802f002e 0x57404480f5005a) (w 0xc402380bb02ae 0x1f44af804902be 0x3312017c0910076 0x2cd4040804781ea)) (q (w 0x1f44af804902be 0x202017c02f0076 0x2442036c04902be 0xbc10981531456) (w 0x57c048802d0656 0x1b401d807d12be 0xb419583510092 0x57c4af809100da)))))))) (q (q (q (q (q (q (q (w 0xb601d807d0092 0x46423c801703b1 0x57c32380cd0062 0x257c024802d01ba) (w 0x5e04b803b00fa 0x832016c3fd0d11 0x34d4058402f8482 0xee0af80310052)) (q (w 0xc401d852316c5 0x20d201dc01702be 0xc401d80498a46 0x12201dc01702be) (w 0x12600b815f0062 0x14945ff8151008d 0x11c0628b62808f 0x57c01d804901ea))) (q (q (w 0x148c402403b802e 0x5c0af80310076 0xbe017814e8077 0x332c1784047906a) (w 0x5c0af803116c6 0x53a01dc03b0722 0xec01488350482 0x5c0174029802e)) (q (w 0xee07a8118805f 0xbe014815f005e 0x5c41a80290075 0x12b2014c02f02be) (w 0xbe01884410256 0x18643e382eb0b99 0xbc004812f0962 0x20d401480310732)))) (q (q (q (w 0x2d02017c017100a 0x18943df87b101ee 0xbe409781bb0c42 0xa40188009166a) (w 0xbc00b8805106a 0x37455c8b348077 0x20d4017803b01e2 0xbe00b8b63100a)) (q (w 0x110409582ef0f91 0xee00b88050062 0x464024c0f70b99 0xdcc071835f006a) (w 0x136c026812f074e 0xc401d87c90012 0x201441a802902be 0xee017801716c6))) (q (q (w 0x3540ac80e102e1 0xe246cb806d80ba 0xd7c01a80b1015e 0x17402883a709aa) (w 0x201441a815f0062 0x1f632f801716c6 0x20659a80350ae9 0x2040ab82a902d5)) (q (w 0x2406e8441012a 0x20d4014815f00fa 0x197c00b8b63100a 0x2014017803b1196) (w 0x147a017c029002e 0xbc01884d102be 0x53c0e882f08077 0xbe017803b002e))))) (q (q (q (q (w 0x147c007837917fd 0x1f6018803b81a6 0x90418982270b99 0x57c01d4081802e) (w 0x20401882f1005e 0x7bc247403b802e 0xf6c1cd86fb0e0a 0xf3c50982968103)) (q (w 0x22044c35d0796 0x9ac38d80e301aa 0x57c018808906be 0x3dc5b188050052) (w 0x1092048c017106a 0x34414b835d0406 0x2043e08bb50122 0xbc3dd83f30cbe))) (q (q (w 0xa41bd83610f6e 0x246218803b0712 0x110c1ae873d0849 0x3443544095852e) (w 0x2545da40978aea 0x1c145b98494812b 0x1f041ed839b0df6 0x25c004805d012a)) (q (w 0x2da404887c90d1a 0x20141f9815f0862 0x1edc01787bb16c6 0xe24014837b06c2) (w 0x5c01d883501ee 0x20d401880f708ea 0xaa048c0170076 0x3c4236862503da)))) (q (q (q (w 0xa41bd80910f62 0xec00b88350712 0x22406882968057 0x2ed45a4842506ba) (w 0x5243e3802b08ea 0x201441a815f0062 0x2441c4802906f6 0xae01d8017005e)) (q (w 0x2261cd8a0b0f79 0x22424689b10f85 0x1bec12c87050eaa 0xac3e083db0102) (w 0x1ecc1f987c9060a 0xec3db802f0f76 0xae04887b106c2 0x187c31289a90f8d))) (q (q (w 0xac0488d688103 0x1f040f78ac48057 0xab42384089976a 0xc457b40918062) (w 0x25e3128090812b 0x20d404a87b10d9a 0x1f0a057c01716c6 0x2043e483050112)) (q (w 0xbc3dd834f193a 0x20d404a87b10f6e 0x11c421887b3015e 0xac01880170076) (w 0xac04a87b1012e 0x1ed400b803b106a 0x5c3da402b802e 0x1ec407b81ca8113)))))) (q (q (q (q (q (w 0x6e43df86290c42 0x15a04ac017106a 0x25e15680578682 0x5c5b18095081d) (w 0x11c2015c03b0056 0xc440583670032 0x16ba04ac03d0077 0x1eba057c02b02be)) (q (w 0xcf423a40bb810a 0x31667987ae817f 0x67c02f85670c8d 0x1fc3f88033006a) (w 0x2d8c402883502be 0x2407880be80bf 0xc4007838b00be 0x57c2d788350052))) (q (q (w 0xb6c5e240bf802e 0x24580805f00c2 0xe4c34684290286 0x2d8c40280290062) (w 0x5c0af85af106a 0x12420b405f817e 0x17c00a80350aea 0x20140148031017e)) (q (w 0x57c2d7883516c6 0x28c1af4015802e 0x5741b7821501c6 0xd40b8806d033e) (w 0x1743f880b50066 0x20d40af80090942 0x6fa024cb63100a 0x3dc45e405f81e2)))) (q (q (q (w 0x2c4083806c8147 0xdec1c6806d8172 0x12402e80a308f2 0x26a41c5805f0012) (w 0xa4018801516da 0x1efc5b18805005e 0x57c01585af106a 0x1b200ac683002e)) (q (w 0xf4292404980ba 0x51c402831306ea 0xbc00b815f0062 0x173202fc0150056) (w 0x1b601886470282 0x6e400786190f8e 0x141a051c015005e 0x390c3d740bf8062))) (q (q (w 0x38940368014819b 0x246381809080db 0x16ac4ce82630f5d 0x2441af83d70b16) (w 0x67c1cd82af022a 0xd410887c116e6 0x2c405a82bb0066 0x474083805305fa)) (q (w 0x57c0aa804d013a 0xbc3dd87b30056 0x17400a81b90f6e 0x2014014805f0012) (w 0x28c00b80af16c6 0x204024404d80da 0x57c07b810d0f62 0x17c004802f0056))))) (q (q (q (q (w 0x1340518b630052 0x12600b80af100a 0x5c410c81a50169 0xd7c5b48b73033e) (w 0x57c024847906d6 0x17400a80310056 0x2d8c014805f0012 0x13407180e10146)) (q (w 0x5600b80af100a 0x67c1af8215146d 0x2c405a8033006a 0x38c00a808f020e) (w 0x174051804d01c2 0x2bc4028b630012 0xbc014801702be 0x5c023805f0056))) (q (q (w 0xf1c0288c7e802b 0x71c59a8009006a 0x4c438f83730686 0x20d4014815f0062) (w 0x5400b8b63100a 0x17400781588057 0x57c018812d0302 0x374158402f802a)) (q (w 0xa400482070252 0x5c4028835002a 0x11e15d8c9c806b 0x2c436680551939) (w 0x67c019804700a2 0xbc1928321063a 0x174015883502be 0xd2c3d881f516c6)))) (q (q (q (w 0x5c4028035025a 0x105462d402f802a 0x54c0078321075e 0xbc0718365077e) (w 0x20d40af803103ea 0x54096802b05ce 0x2d8c402803500ba 0xdac3df402f802e)) (q (w 0x75c1af86290136 0x1ec40af80b907ae 0xcc1df80e304ba 0x23c190831d033e) (w 0xa402c84a1001e 0x174096802b000e 0x20d400a8805006a 0x2002023c01716c6))) (q (q (w 0x1bec1228755150a 0x11c1f98cd3066a 0x1f043dd87c30b5a 0x1cc06387af005e) (w 0x1f2419082fd0f6e 0x1284007808f064a 0xac003802900b2 0x2d8c01a805d025a)) (q (w 0x11e00b8805002a 0x11c366826f0171 0xc74071819f0066 0x3c04783bf0642) (w 0xa40af80590942 0x4b4003802b106a 0x201401a805d002a 0x54a023c01716c6))))))) (q (q (q (q (q (q (w 0x1f22024c0e1063a 0xbf419281ef12fe 0x38c207800f011e 0x9bc1f987c30236) (w 0xcc4b380b10472 0xac0f4804f033e 0x174024802f0f82 0x201401a812d16c6)) (q (w 0x57c00a8017106a 0x103c071811a809b 0x13e01980b100f6 0x3c07189b90095) (w 0xc840ac815300ca 0x11c028804f033e 0x1740178049009a 0x57c0158035025a))) (q (q (w 0x2d8c4028835002a 0xa5c23a402b802e 0x38c658852f01ee 0x2409681e902a6) (w 0x66403383210316 0xa40af8031033a 0x2d8c4028835002a 0x1732017c02b002e)) (q (w 0x67c0158b631c02 0x20d4402812d0092 0xbc0af8015002e 0x67c01980708057) (w 0xac00481290092 0x20d400a802902be 0xbc00b8b63100a 0x67c14580de8057)))) (q (q (q (w 0x37455c803306be 0x242ba812901e2 0xbc015805d00d2 0x57c41a880516c6) (w 0x5600a8029002e 0xc40ad8249064d 0x22400a801702be 0xbc43ba81968053)) (q (w 0x56c291851f0546 0x57c01880170112 0x1f200bc029002a 0xc429180171152) (w 0x108a00ac01502be 0x1ee200bc08b06b6 0x262014c6230062 0xc4481402b896e))) (q (q (w 0xce1808346805f 0x1f6201ac22f1411 0xc464a40478062 0x12e1c5802e8093) (w 0x136017838b033d 0x2aba027c9a9005d 0x67c09f83d30276 0x2d2401740558cfe)) (q (w 0x81c10882f280b3 0x78c33f81db0462 0x128c2228a1c80bf 0x293c0fe80b3074a) (w 0x112c3d740658cfe 0x1d7c31984270a4e 0xb7418286bd0dbe 0x1ed43dc88ef03c2))))) (q (q (q (q (w 0xba43e187c90f6e 0x140c0d3804b033e 0xc45da8e070f76 0x12e017802904e2) (w 0x49a034c54d042d 0x1ebc3cb87b31c7a 0x2b2418883050eca 0x1b9c4ac86bd049e)) (q (w 0x1f0c06b87190e26 0x13c3e4805903f6 0x13dc3de8a4f009a 0xbc01887b91c0e) (w 0xc402587b511de 0x12e0188c950052 0x1ef4017801f094d 0x13ec01888ef176a))) (q (q (w 0x325402580291ace 0x15457e401f8062 0xbc13880310f72 0x1e0c00085248097) (w 0x57c41a80450096 0x7e0178029003e 0x122025c3630f51 0xc40b1401f803e)) (q (w 0x7e3bf801f009b 0x267a027c3df1245 0x7a02ac95b07ce 0xa4159405989e6) (w 0x1c6014843680db 0x1e0c2aa83e51231 0xa41388071033e 0xfc248868c80e3)))) (q (q (q (w 0x1b4477403f8052 0x1b600f800b0062 0x2ddc0848211060d 0x23bc0148bb5066e) (w 0xc4038806d033e 0x1ef4123801f0016 0x3254014802f04e2 0xcbc3de40718062)) (q (w 0xc40b1802900e2 0x1ee305835680e3 0xed203ec2630459 0x1c402380290366) (w 0x452023c01f0016 0x295c0a54089831e 0x22604280888117 0x11c047c0290715))) (q (q (w 0x30c044899e8123 0x13041798d850272 0x14f4320821d1396 0x67c0f18a5700be) (w 0xa412382710cfe 0x11c00f800b0122 0x33c185405f80e2 0x1aa044c0290cfe)) (q (w 0x78c04481050072 0x2c0148271033e 0xe60188071003e 0x2d1401c833b1d79) (w 0x67c0f18a5700be 0xb1c01882470122 0x9c400f80710016 0x91a01cc029008e)))))) (q (q (q (q (q (w 0x2c19081e30116 0xe4047819f003e 0xa4023827100e2 0x4e46df82228073) (w 0x5146d980d10032 0x446d3852d03e2 0xa433f819b033a 0x36ec02a852c8033)) (q (w 0xa4018867f0436 0x384409c404783c6 0x88c00d805b0422 0x19fc0cf81e3008e) (w 0xa422640198032 0x91c00c89070037 0x1c400f800b0052 0x6412340558072))) (q (q (w 0x1c400f800b0052 0xe4014805504e2 0x369c18e8a5e8033 0x46014867f0022) (w 0xc40cf80471049 0x1c401c80190022 0xa4123801f0016 0x4400d82908023)) (q (w 0x7c005802900e2 0x9545504011809a 0x1f200cc1b3033e 0x2c01485a506da) (w 0x241a00dc011003e 0x7c037800b0032 0x10ea00cc06d0022 0x2c12a80290036)))) (q (q (q (w 0xa44d4401b803e 0x1f8413b87e28073 0x18ac3eb87d30f32 0x2ddc00d80390f92) (w 0x67c12a801900ca 0x1ee427f800b00da 0xc4c00f806f0062 0x340a00cc0110052)) (q (w 0x6a412d806308a2 0x2c01480310332 0xe600884ff003e 0x1bc01c80190f79) (w 0x2caa00cc011003e 0x12dc59a850d07e6 0x232c02884b28073 0x2cd414a80090456))) (q (q (w 0x21ac225826905da 0xa4018867f1c96 0x4427f801f0016 0x12dc51a8038808f) (w 0xa2404680510966 0x296c56681b50bee 0xa4c01b858b1a26 0x155412b89190b8e)) (q (w 0x2c018867f04f6 0x443e484ff003e 0x1ec01f8029065e 0xfc032832f0062) (w 0x67c00c8029008e 0xbc00884ff00da 0x12dc4e2850c806f 0x267c06e8cf08073))))) (q (q (q (q (w 0xfe401c815902aa 0x1f5c3f188cb0b1a 0x2c018862b142a 0x13fc033801f02ea) (w 0x95403a801b0022 0xc43dc832f006e 0x1f2400f800b00ca 0x640148047007e)) (q (w 0x44017806d033e 0x293c01740198f7a 0x395a00cc0490032 0x4d465d800901de) (w 0x2c014867f0d46 0xc44778011003e 0x3fc05440198032 0x7c005805901ce))) (q (q (w 0x2872005c0190022 0xbc29284df09c6 0xa41948179008a 0xc464a800b003e) (w 0x4617f800b809a 0x2404382831289 0xdc4114800b0416 0x6e0058c688033)) (q (w 0x7e1fc810f0b79 0x3f2014c00b076d 0x14c02e87711276 0x26044a28c551c86) (w 0xbe04281b3046a 0xc61fa84c50a19 0xb4c34786710245 0x1ce400f40318062)))) (q (q (q (w 0xde02787ae803f 0x7e36f8033003d 0x2d4a019c00b1899 0x4cc00440398062) (w 0x11ec004403f8366 0x11600580eb072a 0xbd2023c1930f5d 0xa1c16140498016)) (q (w 0x132c2668422809b 0x279c14a804c809f 0x13c23d8045026e 0x2c075871f157a) (w 0x92414f820c809b 0xd12027c00b02be 0x2c418405188c2 0x15610587ae80a7))) (q (q (w 0x4dc32b801309e9 0x3ac00383c1022e 0x1a02003c00b0e3e 0xa6c0cf40138016) (w 0x1661f9838b023e 0xb8a02dc98d0ed5 0x9fc2fb811d0e96 0x3ac61e8a07095e)) (q (w 0xf14323405d8016 0x27a434a8ce680bf 0x144211875d056e 0x19142fb83410cc6) (w 0x1c7c07583770a76 0x36a028c00b060a 0x18e56384bf0ba6 0x3ac38f834d002d))))))))) (q (q (q (q (q (q (q (q (w 0x11e421a8c60802f 0x1cd2032c00b08ea 0x1f22033c6ef032a 0x1eec3b287c30dea) (w 0x18ac0dc87b880d7 0x8e4010406d993a 0x8c03687b08043 0x1c6312804880df)) (q (w 0xbf43b2802106a1 0x23443e48d59047a 0x1edc3e187bb1932 0x9403780710f82) (w 0x1ec412c87bd0102 0xa340fd40218046 0x1be3e1822507e6 0xbd464c89c500d5))) (q (q (w 0x2c43987c90f86 0x23bc037879702f6 0x8c3d987c90402 0x18940108081193a) (w 0x1ef448280250f82 0x9600585228043 0xfba035c00b0a35 0x2c28f406f8016)) (q (w 0x1d600584b080e3 0x27ca03dc00b07d9 0x2c0b4407d8016 0x226005834e810b) (w 0xdd2045c00b17b9 0x2c460408d8016 0x2460058b46811f 0x33ba04cc00b0729)))) (q (q (q (w 0x2c3d1409b8016 0x28e00587ca813b 0x2dd2054c00b1d09 0x2c4ae40af8016) (w 0x2ce005847a8163 0x2e9205ac00b1305 0x2c3ba40b98016 0x31e005893c8187)) (q (w 0x1c6a067c00b1079 0x2c73140d18016 0x356005817681a7 0xa3a030c00b00c1) (w 0x2c19140d78016 0x36e00584b481b3 0x29ca06ec00b0841 0x2c1b940df8016))) (q (q (w 0x2e00582aa81c3 0x2ffa010c2590041 0xf2047cb25011e 0x36c038826d013a) (w 0x38e0f987ae813b 0x1eba073c1b10f5d 0x7943d74087810e 0x3d668387ae81e3)) (q (w 0x1eba07ecad50f5d 0xb443d740ff928a 0x41647a87ae8203 0x1eba058c0b10f5d) (w 0x28cc3d740b5816a 0x4266f287ae820f 0x1eba052c0a50f5d 0x87c013410b8242))))) (q (q (q (q (w 0x43610f8454804f 0x1eba06ec21f01b9 0x9f43d7410f88d6 0x44e10f831a8223) (w 0x1eba08ac37f0f5d 0xc3d740b7816e 0x16602c87ae8007 0x1eba02dc05b0f5d)) (q (w 0xfc3d7411787c2 0x6600c87ae807f 0x1eba017c02f0f5d 0x87c053411990d2) (w 0x47e00a87b8814f 0x1ec401081218c56 0x6e447740218046 0x6aa091cc9d0046))) (q (q (w 0x10f2093c0210c4a 0x41440f41298c4a 0x3543b288330232 0x1eec0b38a9b0f2e) (w 0x8043e187c10252 0x59c54d41058f92 0x4c31280eb0f76 0x804082817f0f2e)) (q (w 0x48c3d987b70f92 0x4160108127193e 0x155417482cb033d 0x327470b84090c4a) (w 0x24140108c9f020a 0x18e2e880628043 0x8601180210f61 0x2c03884930625)))) (q (q (q (w 0x843da400b82be 0x4660be80d4820b 0x13e0af8857009d 0x48e36887530571) (w 0x9d2093c4e100d5 0x4ae05d81298042 0x33da096c04f0671 0x1b942c588b7093e)) (q (w 0x211a098ce310aee 0xf4404f84b70b16 0x1f0c3db813105fa 0x32a04fc7b50f7a) (w 0x1edc6ac81ef00a2 0xc14703820100da 0x2043128c9f0f92 0x1ecc64e8105120a))) (q (q (w 0x1f0c15a862b0f72 0x1f0a028c1210f7a 0x1f243e0876517ee 0x20408280a900db) (w 0x3c03583f3193e 0x1ecc64e80170372 0x1894028862b0f72 0x327c03640cb920a)) (q (w 0x1ac1f98081020a 0x327400b81b9001e 0x14431587b90f66 0x26a036c9050c4a) (w 0xab423186f30182 0x32c0368cfb0682 0x5c0dc800f00d6 0x24143158c9d0f72)))))) (q (q (q (q (q (w 0x4840288625056a 0x14655485a6802f 0x1ec200bc259002d 0x5c73e820f006e) (w 0x64481406d8d06 0x1b45da87b105f2 0x1ec200cc0170d06 0x2db4014406d802e)) (q (w 0x26e08786c28103 0x26c060c0cd0251 0xe2c00884470012 0x2db4040809305f2) (w 0x32e64a806d0032 0x3361078c5d1bed 0x32c0368c390036 0x3fc071803e8243))) (q (q (w 0x4a4064872681c7 0x24c07180bb010e 0x48400c80cb00da 0x2ac056811a8033) (w 0x25d4088840f01ca 0x310407880b90ee2 0x45c39380ff186e 0x2ae61c820f18ba)) (q (w 0x1b461c80190199 0x4ec06040198196 0x30e40248c410212 0x64065806d0022) (w 0x6400880490256 0x2ec229805a8033 0x7dc5b188350012 0x1ec400a8021016a)))) (q (q (q (w 0x47a02dc0170032 0x35c06740ad8c46 0x67c05b810f180a 0x40405682f90716) (w 0x16c3418b630176 0x1ec40fb80150042 0x20d202dc0170032 0x2012052c1f7014a)) (q (w 0x540af8b63005e 0x8400b87b1014a 0xeaa00cc01900b6 0x241ec839301a2) (w 0x6c05882f90006 0xa403683dd0032 0x2ac400e809a8007 0x2dac1be401d924e))) (q (q (w 0x1bc03d801d06b2 0x645f18aeb033e 0x1bca00ec00300aa 0xcfa017c0f90882) (w 0x45c001801d05f2 0x49a00ec019124e 0x19341ec839315d6 0x16e1ee8019124e)) (q (w 0xcfc622802f07b1 0xf74493801d00b6 0x76001806d0032 0x4f41af80b90db9) (w 0xf8c01d8009059e 0x740018055088e 0xbe00c868300da 0xee06780a306f9))))) (q (q (q (q (w 0x22017c02f1929 0x21c02a805b888e 0x74001802f192a 0x6e444f400380da) (w 0xda017c003003b 0x2ec62040a3841e 0xc140c3823901da 0x28c0d587c90402)) (q (w 0x843e387b30f86 0x1b40f38c390032 0xfa051c02f0006 0xbc02a80ab010e) (w 0x2d9201fc00300da 0x3fc61b80f10716 0xa5408440559872 0x28c01f8055188a))) (q (q (w 0xe036802f0006 0xc00c80210259 0x67c554809a8007 0xea00cc003020e) (w 0xaf402b402f80b6 0x144196819e8077 0xe2c14a803b1316 0xe2c00c802f188a)) (q (w 0x24c009802901d6 0x1b40018b6d0d06 0x83c55487ac8033 0x45408b8c79033e) (w 0x6461c80031c4a 0x1b400c804700da 0x6e448140038006 0x5448140198d06)))) (q (q (q (w 0x7600e8080805f 0x41401dc04f0105 0x1bc0308c32807f 0x1c8c2a9404f881e) (w 0xe0c00685370346 0x2a344bc86bf038a 0x1f24100830505f6 0x9140ef83150022)) (q (w 0x1ecc3da87c30f82 0x6431780170042 0xb02006c003003a 0x20d4004829501de) (w 0x1b400c8093001a 0xf8c027401d8042 0x345b1801d00fe 0x3200ec0210032))) (q (q (w 0x5464a404f815a 0x34027801d00a3 0x8400687b50076 0x76039807a801b) (w 0xee00682a70031 0x25e2027c3e31789 0x101c11c8bc3003a 0x25e200ec5550386)) (q (w 0x1d9403d824300e6 0x262c00480610746 0x325404b8447009e 0xc140918d0904fe) (w 0xec3e482f903de 0x2043e081df16da 0x34001806d0126 0x843da87b30032))))))) (q (q (q (q (q (q (w 0xee00680191692 0x104464a80951511 0x72027c03b001a 0x16c43e481df060a) (w 0x40c54189af0f82 0x1ecc3da804f10ca 0x64010803b0822 0x15a2001c00d0006)) (q (w 0x1efc31083e30716 0x845a48b631d72 0xfc0018019001a 0x7ba001c0210006) (w 0x1b9445b8d150066 0xc1431087bf0d7a 0x1edc3e187bd0f92 0x1b400d80030f66))) (q (q (w 0x37d2006c029020a 0x393a00cc7c7006e 0x1efc61c801b8de2 0x83c03680190c42) (w 0xb5c7284019801a 0x19c439286bb12ee 0x91400b8483090e 0x19ec3068e4e803b)) (q (w 0x135c56b83bd003a 0x6841fc87db0c9a 0x151c00e8068806f 0xf6c4d283610b1e) (w 0x29bc0d080370f76 0x21b4494875f0efe 0x1efc00f80dd10d6 0x1f1c3e486211bee)))) (q (q (q (w 0x77c3ed8245073a 0x1ef43e083f90032 0x1ecc08287b70f86 0x34010820f00da) (w 0x1c9c29640198006 0x1c7c059805d13ce 0x310200ec0eb060a 0x31400e8c951872)) (q (w 0x12dc0f782390132 0x356454687970eca 0x804182822517ee 0x1f041fc80110f92) (w 0x1ed43db87c30f7a 0xc00680210f66 0x1f1a00ec01900da 0xe743ed87c9013e))) (q (q (w 0x1f0c3de87c107f2 0x743d987b50f6e 0xc010800d0032 0x665b68048801b) (w 0x761f1800f03f1 0x7e061803d0151 0xde3b68bf7102d 0x4143d98bdf0ec9)) (q (w 0x744d482330f92 0x340148003001e 0x1a0c64b801916da 0x61a00cc7bf0f86) (w 0x1f2411c83050402 0x30e4008800901fa 0x32dc39380f901f6 0x1f0c3d987b50c32))))) (q (q (q (q (w 0x5c3e389030f62 0x1ae200ec0190042 0x90409287970606 0xb43b2401f803e) (w 0x381c3dd801f1912 0x186465b804d048a 0x1f0c3d987b50f6e 0x5c3e389030f62)) (q (w 0x64299800d0006 0x6c00ec01d0042 0x6e00c806d1872 0x33ec156834108c5) (w 0xbac1c58a8901d2 0x464001800f088e 0x4c0108119029a 0x6c0d5801d0092))) (q (q (w 0x1eea00fc00d00da 0x1af436f875f0c66 0x14a43d98305006e 0x18b411986ed0f92) (w 0xc00b8465001e 0xa40f3862f0a66 0x6c0d5801d0092 0x7c006806d0032)) (q (w 0x394c13c8642801f 0x6c014800f00aa 0xc0368c390026 0x18d2007c01d0032) (w 0x125c3e4839717c6 0x1eec3cb803d00c6 0x1b4446782e30bae 0x6e4f18e310dbe)))) (q (q (q (w 0x13840cf859f0cf1 0xbf40b98be30c96 0xcc04687b30036 0x188c3dc8021149e) (w 0x2a3200dc1050232 0x10d4063817300f2 0x2a241f98cfb0832 0x46400180211376)) (q (w 0x7e0078245001a 0x10c12288df1149 0x21ac00f87b313c6 0x6408c81050036) (w 0x7431187b9001e 0x104002401b801a 0x7e1668070800b 0x1400440338b5e))) (q (q (w 0x188c3dc8091062e 0x3832002c019001a 0xd8449840378e72 0x322431187b90112) (w 0x143e0403b8006 0x21b4494803b1126 0x10403e8233006e 0x32243d980330312)) (q (w 0x1ee405f801b0e8e 0x6400180210c46 0x34007806d003a 0x26d41f9806a800b) (w 0x25643e080010f92 0x4141228e310dc6 0x2ed401089a902e6 0x6400e800f000a)))))) (q (q (q (q (q (w 0x60068119001a 0x1d1c01b886d014d 0x2ed400080030042 0x3c00c801d000a) (w 0x1ac43589ba8037 0x7400c801b07e6 0xb43e0400d801a 0x1ecc3db87bb0eca)) (q (w 0x91400080031912 0x145da800d020a 0x63e18019001e 0x39c1624005805e) (w 0x144000400d81e6 0x2a422e80d2801f 0x6606a814f0c86 0x845b1801f0049))) (q (q (w 0x4002815f0006 0x67c0858d748037 0x2dc14280ef0012 0x1c9c084800d197e) (w 0x540018c391256 0x8441a801b001e 0x3600b80010f62 0x2ed400ec0ad0001)) (q (w 0x18dc684401f801e 0x149c69887310d2a 0x1ecc3e089a90f92 0xafc65f827f0042) (w 0x392c0068003002a 0x1f2400f87c10b1a 0x1f0c007801d1352 0x1400b87b1106a)))) (q (q (q (w 0x2b9a00ac0010042 0x156c25b86450bee 0x2409780df00ea 0x1eec1cb80eb07ee) (w 0x236421385730a4e 0x29bc36089a70eaa 0x77c2c680150342 0x1ecc725801f0f82)) (q (w 0x1f2400680030f6e 0x3c402801d1352 0x5c3d888350f86 0x640008021000a) (w 0x140af80210036 0x1c7c02240018002 0x240c58184b703de 0x1ecc3e387c9060a))) (q (q (w 0x4401087bd0f6a 0x163e38619196e 0x2440008903011e 0x5c3d886831206) (w 0x340be8004801b 0x1ec434189030122 0x38940234005802e 0x1a0c00b87b10002)) (q (w 0x1f241ac85a2801b 0xbf418280eb00ca 0x77c3448ecb0f76 0x3dc30c8e070396) (w 0x1ef41fd861d0f72 0x1ec43e3800100a6 0x1edc34187b3002e 0x3412180031912))))) (q (q (q (q (w 0x8400287650f6a 0x1b7c4368112801f 0x3c0928961196e 0x143b2800d1912) (w 0xc01087b50f8e 0x3e0c180d8800b 0x142a008c3c913c5 0xd1431d82d50496)) (q (w 0x8fc45b86df090a 0x229436b86d10476 0x3c3de801105ca 0x3dc0ef8ecb0eca) (w 0x430c89031c0e 0x1edc00b87b10f8e 0x1ed43cb83030006 0xaa007c0210f66))) (q (q (w 0x4744f180e1009a 0x22dc70381df05ca 0x18644818cb70da2 0x4943a886df0dca) (w 0xc0c0068683001e 0x1ec43e380050f2e 0x843da87b3002e 0x9c1624005805e)) (q (w 0x1dc440400d96ce 0xb4c12881bd1252 0x7fc38c870f05ae 0xc1428681d3040a) (w 0x1643dd80f50d86 0x59c1c587c91932 0xa44d482610786 0x1ed43d985b50c42)))) (q (q (q (w 0x1efc00187b70042 0x400982eb0efe 0x3e00280170f62 0x1244d4819104cd) (w 0x400980030052 0x1400787bd0c42 0x376c006400f8f7e 0x3ec1e4400d8efe)) (q (w 0x44d480070012 0x5c3d88447000a 0x8fc01c40078006 0x2ff445b86df0476) (w 0xb8408e86d70da2 0xb640ef827f00be 0x1edc003852d0f82 0x5c3d8800f001a))) (q (q (w 0x18844d487c9060a 0x400187bf0f7a 0x843da87b3000a 0x120c1fa8066800f) (w 0x74c5188971090e 0x1bba004c305006a 0x22c424384830b26 0xc1411d88e30142)) (q (w 0x8e42c5822c8023 0x31dc5ac86670eca 0x1c6438886e70eaa 0xb5c16980110062) (w 0xc142da856d0012 0x25c424185fc8013 0xa82009c305006a 0x4c16b82d30022)))))))) (q (q (q (q (w 0x77c68488d3017a 0x48c00487c102ce 0xc1400387bb1932 0x18844d482610f92) (w 0x1ed43d9862f0f7a 0x1efc00187b70042 0x5c3d8800f001a 0x191a003c001000a)) (q (w 0x1c5b682670612 0x325400280010006 0xc5a480008007 0x1e0568003800a) (w 0x845b1800b0139 0x67a004c15f0002 0x324c21b804b0442 0x1c18980db106a))) (q (q (w 0x57c08f87b10012 0x5c01080050006 0xe04580018002 0x2002c0850001) (w 0x14bc0004007815e 0x2e0c680008013 0x12000c1af0001 0x3894002400d96da)) (q (w 0x462e68004801f 0x3c0088c390015 0xc44546400d801a 0x6b4005400f848a) (w 0x684644810c8023 0x8c006800b0232 0x4e4e38c3e8017 0x2444581dd0381)))) (q (q (w 0xc3c3cb86e711e2 0x3c3a181ef061a 0x163456488470aee 0x1f1c00880030f92) (w 0xad43de81fb0fb6 0x91400387c10f6e 0x1f0c2e680230f6a 0xda2001c533001a)) (q (w 0x1d0c37388f10016 0x43e4858d0026 0x8c3da80070f82 0xc2e6800d0f86) (w 0x38945a48b6d1c4a 0x2db46fb81b916da 0x5015a 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z777 := (m.sepC 15 (by decide))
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
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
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
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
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
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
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
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2308 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2319 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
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
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2602 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2603 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2915 := (m.upC 56 0 [57, 58, 40] (by decide))
  have Z2916 := (m.upC 56 0 [57, 58, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2928 := (m.upC 56 0 [58, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2944 := (m.upC 56 1 [57, 60, 40] (by decide))
  have Z2945 := (m.upC 56 1 [57, 60, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2957 := (m.upC 56 1 [60, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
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
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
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
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h15 h59 h79 h92 h95 h108 h119 h123 h128
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u59 Z3233 59) 63)
  have u61 := (R u63 (R u59 Z3237 59) 63)
  have u55 := (R u63 (R u59 Z3241 59) 63)
  have u47 := (R u63 (R u59 Z3242 59) 63)
  have u31 := (R u63 (R u59 Z3243 59) 63)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3961 u15 15) u79 79)
  have u81 := (R (R Z3962 u15 15) u79 79)
  have u33 := (R (R Z3967 u15 15) u79 79)
  have u97 := (R (R Z3968 u15 15) u79 79)
  have u50 := (R (R Z3973 u15 15) u79 79)
  have u114 := (R (R Z3974 u15 15) u79 79)
  have good : Claims4 f s2521952 := ⟨⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z4070,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,(R u18 Z1081 18),Z2028,Z2994⟩,⟨Z332,Z1248,Z2233,(R (R u127 (R (R (R Z3263 u95 95) u119 119) u123 123) 127) u128 128)⟩,⟨(R Z561 u79 79),Z1502,(R u127 Z2425 127),Z3697⟩,⟨Z820,(R u34 Z1810 34),(R Z2748 u119 119),Z3923⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4114,(R u65 Z129 65),(R u65 Z129 65)⟩,(R (R Z1151 u31 31) u55 55),Z2056,(R u63 (R u59 Z3029 59) 63)⟩,⟨Z388,(R u18 Z1290 18),Z2311,Z3417⟩,⟨Z628,Z1534,(R Z2485 u128 128),Z3774⟩,⟨Z917,Z1881,Z2789,Z3951⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4138,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1189,Z2103,(R (R (R Z3119 u92 92) u123 123) u128 128)⟩,⟨(R u65 Z434 65),(R (R (R Z1390 u92 92) u95 95) u123 123),Z2341,Z3538⟩,⟨Z671,Z1620,Z2636,Z3831⟩,⟨(R u18 Z972 18),(R u34 Z1917 34),Z2898,(R (R Z3976 u15 15) u79 79)⟩⟩,⟨⟨Z277,Z1217,(R u98 Z2163 98),(R (R Z3198 u61 61) u64 64)⟩,⟨Z497,(R (R Z1469 u31 31) u61 61),Z2369,Z3615⟩,⟨Z788,Z1746,Z2691,Z3895⟩,⟨(R Z1044 u17 17),(R (R Z1984 u47 47) u55 55),Z2947,Z4045⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z4076,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,(R u82 Z1103 82),Z2041,Z3001⟩,⟨Z345,Z1265,Z2242,Z3323⟩,⟨Z581,Z1509,(R (R Z2456 u47 47) u64 64),Z3739⟩,⟨(R Z824 u79 79),(R u98 Z1826 98),(R Z2752 u119 119),Z3929⟩⟩,⟨⟨⟨Z172,Z4120,Z172,Z172⟩,Z1156,Z2060,(R u63 (R u59 Z3036 59) 63)⟩,⟨Z397,(R u82 Z1319 82),Z2319,Z3488⟩,⟨Z650,Z1539,(R (R (R Z2512 u17 17) u33 33) u50 50),Z3801⟩,⟨Z950,Z1888,Z2799,Z3958⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4155,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1197,(R Z2112 u97 97),(R u127 Z3151 127)⟩,⟨(R u65 Z443 65),Z1395,Z2345,Z3553⟩,⟨Z701,(R (R Z1631 u31 31) u64 64),(R (R Z2645 u119 119) u123 123),Z3852⟩,⟨(R u18 Z983 18),(R u98 Z1938 98),(R (R Z2909 u119 119) u128 128),(R (R Z3980 u15 15) u79 79)⟩⟩,⟨⟨Z288,Z1224,Z2207,Z3210⟩,⟨(R Z506 u66 66),Z1478,Z2375,Z3620⟩,⟨Z792,Z1778,(R Z2697 u114 114),Z3901⟩,⟨Z1057,(R Z2005 u119 119),Z2957,Z4049⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z4104,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u82 Z1113 82),Z2045,(R Z3013 u114 114)⟩,⟨(R Z351 u79 79),Z1273,(R Z2298 u47 47),Z3335⟩,⟨(R Z612 u92 92),Z1516,(R Z2461 u64 64),Z3759⟩,⟨(R Z828 u79 79),(R u98 Z1838 98),Z2761,Z3936⟩⟩,⟨⟨⟨Z177,Z4124,Z177,Z177⟩,(R (R Z1177 u95 95) u119 119),Z2064,(R u59 Z3073 59)⟩,⟨Z401,(R u82 Z1334 82),Z2326,Z3495⟩,⟨Z654,Z1545,(R (R (R Z2539 u81 81) u97 97) u114 114),Z3809⟩,⟨Z960,Z1898,(R Z2804 u114 114),(R (R Z3964 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4160,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1205,(R u34 Z2119 34),(R u127 Z3161 127)⟩,⟨(R u65 Z450 65),Z1404,Z2359,Z3589⟩,⟨Z715,(R (R Z1656 u95 95) u128 128),Z2665,Z3868⟩,⟨(R u82 Z999 82),(R u98 Z1948 98),(R u59 Z2915 59),Z4030⟩⟩,⟨⟨(R Z299 u66 66),Z1228,(R (R Z2217 u108 108) u123 123),Z3222⟩,⟨Z542,(R Z1494 u95 95),Z2379,Z3641⟩,⟨Z796,Z1789,(R (R Z2722 u55 55) u61 61),Z3908⟩,⟨Z1064,(R Z2010 u119 119),(R Z2961 u123 123),Z4056⟩⟩⟩,⟨⟨⟨⟨(R u65 Z125 65),Z4110,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u82 Z1120 82),Z2052,(R u63 (R u59 Z3019 59) 63)⟩,⟨Z378,(R Z1282 u81 81),Z2303,Z3352⟩,⟨(R (R Z616 u92 92) u108 108),Z1529,Z2476,Z3764⟩,⟨(R u82 Z906 82),Z1854,Z2782,Z3944⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4132,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1182,Z2094,(R u59 Z3080 59)⟩,⟨Z405,(R u59 Z1350 59),Z2331,Z3505⟩,⟨(R Z666 u79 79),Z1550,(R u59 Z2608 59),Z3826⟩,⟨(R Z964 u81 81),(R Z1903 u97 97),(R (R Z2881 u55 55) u64 64),(R (R Z3970 u15 15) u79 79)⟩⟩,⟨⟨⟨Z244,Z4165,Z244,Z244⟩,Z1213,(R u98 Z2148 98),(R u127 Z3165 127)⟩,⟨Z460,Z1412,Z2364,Z3596⟩,⟨Z721,(R u98 Z1735 98),Z2680,Z3877⟩,⟨(R u82 Z1012 82),Z1958,Z2943,Z4039⟩⟩,⟨⟨Z316,Z1232,(R (R Z2221 u108 108) u123 123),(R Z3227 u128 128)⟩,⟨Z554,Z1498,(R u127 Z2414 127),Z3680⟩,⟨Z816,(R Z1794 u97 97),Z2743,Z3916⟩,⟨(R Z1071 u81 81),Z2019,Z2966,Z4064⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4073,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u18 Z1082 18),Z2031,Z2995⟩,⟨Z333,(R Z1259 u17 17),Z2236,Z3317⟩,⟨(R Z563 u79 79),Z1503,(R Z2430 u79 79),Z3733⟩,⟨Z821,(R u34 Z1811 34),(R Z2749 u119 119),Z3924⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4115,(R u65 Z130 65),(R u65 Z130 65)⟩,(R (R Z1153 u31 31) u55 55),Z2057,(R u63 (R u59 Z3030 59) 63)⟩,⟨Z391,(R u18 Z1297 18),Z2313,Z3445⟩,⟨Z637,Z1535,(R (R Z2486 u108 108) u128 128),Z3793⟩,⟨(R Z941 u17 17),Z1882,Z2793,Z3952⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4139,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1190,Z2106,(R (R (R (R Z3120 u92 92) u108 108) u123 123) u128 128)⟩,⟨(R u65 Z437 65),(R (R Z1391 u92 92) u123 123),Z2342,Z3542⟩,⟨Z694,(R (R Z1628 u31 31) u64 64),(R (R Z2641 u119 119) u123 123),Z3832⟩,⟨(R u18 Z973 18),(R u98 Z1932 98),Z2904,(R (R Z3977 u15 15) u79 79)⟩⟩,⟨⟨Z281,Z1218,(R Z2166 u108 108),(R (R Z3199 u61 61) u64 64)⟩,⟨Z498,(R (R Z1470 u31 31) u61 61),Z2370,Z3617⟩,⟨Z789,Z1763,Z2692,Z3896⟩,⟨Z1051,Z1988,Z2948,Z4046⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z4077,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u82 Z1107 82),Z2042,Z3003⟩,⟨(R Z347 u79 79),Z1267,Z2276,Z3325⟩,⟨Z592,Z1510,(R (R Z2458 u47 47) u64 64),Z3741⟩,⟨(R Z825 u79 79),(R u98 Z1828 98),Z2753,Z3930⟩⟩,⟨⟨⟨Z174,Z4121,Z174,Z174⟩,Z1158,Z2061,(R u63 (R u59 Z3037 59) 63)⟩,⟨Z398,(R u82 Z1322 82),Z2323,Z3489⟩,⟨Z651,Z1540,Z2525,Z3803⟩,⟨Z951,Z1892,(R Z2800 u114 114),Z3959⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4156,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1199,(R Z2114 u97 97),(R u127 Z3152 127)⟩,⟨(R u65 Z446 65),Z1399,Z2356,Z3559⟩,⟨Z707,Z1646,(R (R Z2646 u119 119) u123 123),Z3854⟩,⟨(R u18 Z984 18),(R u98 Z1942 98),(R (R Z2910 u119 119) u128 128),Z4019⟩⟩,⟨⟨Z289,Z1225,Z2209,Z3211⟩,⟨(R Z509 u66 66),Z1479,Z2376,Z3632⟩,⟨Z793,Z1780,(R Z2699 u114 114),Z3903⟩,⟨Z1058,(R Z2007 u119 119),Z2958,Z4050⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z4105,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u82 Z1114 82),Z2046,(R Z3015 u114 114)⟩,⟨(R Z352 u79 79),Z1274,(R (R Z2299 u47 47) u61 61),Z3337⟩,⟨(R Z613 u108 108),Z1525,Z2463,Z3761⟩,⟨(R u18 Z891 18),(R u98 Z1841 98),Z2773,Z3938⟩⟩,⟨⟨⟨Z184,Z4127,Z184,Z184⟩,(R (R Z1179 u95 95) u119 119),(R Z2088 u33 33),(R u59 Z3074 59)⟩,⟨Z402,(R Z1337 u92 92),Z2327,Z3496⟩,⟨Z663,Z1546,Z2594,Z3813⟩,⟨Z961,(R Z1899 u97 97),(R Z2805 u114 114),(R (R Z3965 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4161,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1210,(R u34 Z2125 34),(R u127 Z3162 127)⟩,⟨(R u65 Z452 65),Z1406,Z2361,Z3591⟩,⟨Z718,(R (R (R Z1657 u92 92) u95 95) u128 128),(R Z2671 u50 50),Z3873⟩,⟨(R u82 Z1000 82),(R u98 Z1949 98),(R u59 Z2916 59),Z4034⟩⟩,⟨⟨Z300,Z1229,(R Z2218 u108 108),(R Z3224 u128 128)⟩,⟨Z546,(R Z1495 u95 95),Z2380,Z3642⟩,⟨Z797,Z1790,(R (R Z2724 u55 55) u61 61),Z3909⟩,⟨Z1065,Z2011,(R Z2962 u123 123),Z4060⟩⟩⟩,⟨⟨⟨⟨(R u65 Z126 65),Z4111,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u82 Z1121 82),Z2053,(R u63 (R u59 Z3023 59) 63)⟩,⟨Z384,(R Z1285 u81 81),Z2304,Z3378⟩,⟨(R (R Z617 u92 92) u108 108),Z1530,(R (R Z2482 u108 108) u128 128),Z3765⟩,⟨(R u82 Z907 82),Z1866,Z2783,Z3946⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4135,(R Z191 u66 66),(R Z191 u66 66)⟩,Z1184,Z2096,(R u59 Z3081 59)⟩,⟨(R u1 Z415 1),(R u59 Z1356 59),Z2332,Z3506⟩,⟨(R Z667 u79 79),Z1551,Z2623,Z3827⟩,⟨(R Z966 u81 81),(R Z1904 u97 97),(R (R Z2883 u55 55) u64 64),(R (R Z3971 u15 15) u79 79)⟩⟩,⟨⟨⟨(R Z272 u2 2),Z4167,(R Z272 u2 2),(R Z272 u2 2)⟩,Z1214,(R u98 Z2151 98),(R u127 Z3166 127)⟩,⟨(R Z483 u2 2),Z1413,Z2365,Z3602⟩,⟨Z722,(R u98 Z1736 98),Z2681,Z3878⟩,⟨(R Z1021 u92 92),(R (R Z1979 u47 47) u55 55),Z2944,Z4040⟩⟩,⟨⟨Z319,Z1233,(R Z2222 u123 123),Z3228⟩,⟨Z558,(R Z1499 u95 95),(R u127 Z2416 127),Z3682⟩,⟨Z817,(R Z1795 u97 97),Z2744,Z3917⟩,⟨(R Z1072 u81 81),Z2020,Z2978,Z4067⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4074,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u18 Z1088 18),Z2039,Z2997⟩,⟨Z336,Z1262,Z2240,Z3319⟩,⟨(R Z564 u79 79),Z1504,Z2435,Z3735⟩,⟨Z822,(R u34 Z1813 34),(R Z2750 u119 119),Z3925⟩⟩,⟨⟨⟨Z139,Z4118,Z139,Z139⟩,(R (R Z1154 u31 31) u55 55),Z2058,(R u63 (R u59 Z3031 59) 63)⟩,⟨Z394,(R u18 Z1299 18),Z2315,Z3452⟩,⟨Z638,Z1536,(R (R Z2487 u108 108) u128 128),Z3799⟩,⟨Z948,Z1886,Z2794,Z3956⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4140,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1191,Z2109,(R (R (R Z3121 u92 92) u108 108) u123 123)⟩,⟨(R u65 Z440 65),(R (R (R Z1392 u92 92) u95 95) u123 123),Z2343,Z3543⟩,⟨Z695,(R (R Z1629 u31 31) u64 64),(R (R Z2642 u119 119) u123 123),Z3848⟩,⟨(R u18 Z974 18),(R u98 Z1936 98),(R (R Z2906 u119 119) u128 128),(R (R Z3978 u15 15) u79 79)⟩⟩,⟨⟨Z282,Z1222,Z2170,(R (R Z3200 u61 61) u64 64)⟩,⟨Z501,(R (R Z1471 u31 31) u61 61),Z2371,Z3618⟩,⟨Z790,(R Z1770 u33 33),Z2693,(R (R Z3897 u15 15) u79 79)⟩,⟨Z1052,Z1993,Z2955,Z4047⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4078,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u82 Z1108 82),Z2043,Z3004⟩,⟨(R Z348 u79 79),Z1268,Z2283,Z3327⟩,⟨Z593,Z1513,(R (R Z2459 u47 47) u64 64),Z3756⟩,⟨(R Z826 u79 79),(R u98 Z1829 98),Z2755,Z3931⟩⟩,⟨⟨⟨Z175,Z4122,Z175,Z175⟩,Z1161,Z2062,(R u59 Z3042 59)⟩,⟨Z399,(R u82 Z1323 82),Z2324,Z3491⟩,⟨Z652,Z1541,(R (R (R Z2537 u81 81) u97 97) u114 114),Z3806⟩,⟨Z952,Z1893,(R Z2801 u114 114),Z3960⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4157,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1200,(R Z2115 u97 97),(R u127 Z3153 127)⟩,⟨(R u65 Z447 65),Z1400,Z2357,Z3560⟩,⟨Z710,(R (R (R Z1654 u92 92) u95 95) u128 128),Z2647,Z3855⟩,⟨(R u18 Z985 18),(R u98 Z1943 98),(R Z2911 u128 128),Z4025⟩⟩,⟨⟨Z293,Z1226,Z2211,Z3220⟩,⟨(R Z510 u66 66),Z1480,Z2377,Z3637⟩,⟨Z794,Z1781,Z2700,Z3906⟩,⟨Z1059,(R Z2008 u119 119),(R Z2959 u123 123),Z4053⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z4108,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u82 Z1115 82),Z2047,(R Z3016 u114 114)⟩,⟨Z353,Z1277,(R (R Z2300 u47 47) u61 61),Z3339⟩,⟨(R (R Z614 u92 92) u108 108),Z1527,Z2465,Z3762⟩,⟨(R u18 Z894 18),(R Z1850 u108 108),(R Z2776 u50 50),Z3939⟩⟩,⟨⟨⟨Z185,Z4129,Z185,Z185⟩,(R (R Z1180 u95 95) u119 119),Z2091,(R u59 Z3075 59)⟩,⟨Z403,Z1341,Z2328,Z3498⟩,⟨Z664,Z1548,(R u59 Z2602 59),Z3816⟩,⟨Z962,(R Z1900 u97 97),Z2859,(R (R Z3966 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4163,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1211,(R u34 Z2131 34),(R u127 Z3163 127)⟩,⟨Z455,Z1407,Z2362,Z3594⟩,⟨Z719,(R (R Z1658 u92 92) u128 128),Z2678,Z3874⟩,⟨(R u82 Z1008 82),(R u98 Z1950 98),Z2922,Z4035⟩⟩,⟨⟨Z307,Z1230,(R (R Z2219 u108 108) u123 123),(R Z3225 u128 128)⟩,⟨Z547,(R Z1496 u95 95),Z2381,Z3651⟩,⟨Z814,Z1791,(R (R Z2726 u55 55) u61 61),Z3913⟩,⟨Z1069,Z2013,(R Z2964 u123 123),Z4061⟩⟩⟩,⟨⟨⟨⟨(R u65 Z127 65),Z4112,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1126,Z2054,(R u63 (R u59 Z3024 59) 63)⟩,⟨Z386,(R Z1286 u81 81),Z2307,Z3397⟩,⟨Z618,Z1532,(R Z2483 u108 108),Z3767⟩,⟨(R u82 Z910 82),(R Z1874 u33 33),Z2787,Z3949⟩⟩,⟨⟨⟨Z194,Z4136,Z194,Z194⟩,Z1186,Z2100,Z3085⟩,⟨(R u1 Z423 1),Z1381,Z2333,Z3525⟩,⟨(R Z668 u79 79),Z1552,Z2624,Z3829⟩,⟨(R Z967 u81 81),Z1905,(R (R Z2884 u55 55) u64 64),(R (R Z3972 u15 15) u79 79)⟩⟩,⟨⟨Z275,Z1215,(R u98 Z2160 98),Z3175⟩,⟨Z486,Z1447,Z2367,Z3613⟩,⟨Z723,(R u98 Z1739 98),Z2682,Z3879⟩,⟨Z1023,(R (R Z1982 u47 47) u55 55),Z2945,Z4041⟩⟩,⟨⟨Z329,Z1234,Z2229,(R Z3229 u128 128)⟩,⟨(R Z559 u79 79),Z1500,(R u127 Z2420 127),Z3686⟩,⟨Z818,(R Z1796 u97 97),Z2745,Z3918⟩,⟨(R Z1074 u81 81),Z2021,(R Z2989 u50 50),Z4068⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z4075,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u18 Z1089 18),Z2040,Z2998⟩,⟨Z342,Z1264,Z2241,Z3321⟩,⟨Z565,Z1507,Z2450,Z3738⟩,⟨Z823,(R u34 Z1814 34),Z2751,Z3928⟩⟩,⟨⟨⟨(R Z165 u2 2),Z4119,(R Z165 u2 2),(R Z165 u2 2)⟩,(R (R Z1155 u31 31) u55 55),Z2059,(R u63 (R u59 Z3035 59) 63)⟩,⟨Z396,(R u18 Z1302 18),Z2317,Z3458⟩,⟨(R Z639 u15 15),Z1538,Z2488,Z3800⟩,⟨Z949,Z1887,Z2795,Z3957⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4153,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1192,(R Z2111 u97 97),(R (R (R (R Z3122 u92 92) u108 108) u123 123) u128 128)⟩,⟨(R u65 Z441 65),(R (R Z1393 u95 95) u123 123),Z2344,Z3546⟩,⟨Z698,(R (R Z1630 u31 31) u64 64),(R Z2644 u123 123),Z3849⟩,⟨(R u18 Z981 18),(R u98 Z1937 98),(R (R Z2907 u119 119) u128 128),(R (R Z3979 u15 15) u79 79)⟩⟩,⟨⟨Z287,Z1223,(R u59 Z2173 59),(R (R Z3201 u61 61) u64 64)⟩,⟨Z504,(R (R Z1473 u31 31) u61 61),Z2374,Z3619⟩,⟨Z791,Z1777,(R Z2696 u114 114),Z3900⟩,⟨Z1053,Z1999,Z2956,Z4048⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4103,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u82 Z1109 82),Z2044,Z3007⟩,⟨(R Z350 u79 79),Z1271,(R (R Z2297 u47 47) u61 61),Z3328⟩,⟨Z596,Z1515,(R (R Z2460 u47 47) u64 64),Z3758⟩,⟨(R Z827 u79 79),(R u98 Z1837 98),Z2756,Z3935⟩⟩,⟨⟨⟨Z176,Z4123,Z176,Z176⟩,(R Z1176 u95 95),Z2063,Z3071⟩,⟨Z400,(R u82 Z1332 82),Z2325,Z3493⟩,⟨Z653,Z1542,(R (R (R Z2538 u81 81) u97 97) u114 114),Z3808⟩,⟨Z953,Z1894,(R Z2802 u114 114),(R (R Z3963 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4158,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1202,(R Z2116 u97 97),(R u127 Z3154 127)⟩,⟨(R u65 Z449 65),Z1401,Z2358,Z3561⟩,⟨Z713,(R (R (R Z1655 u92 92) u95 95) u128 128),Z2652,Z3866⟩,⟨(R u82 Z997 82),(R u98 Z1944 98),Z2912,Z4029⟩⟩,⟨⟨(R Z296 u66 66),Z1227,Z2214,Z3221⟩,⟨Z541,Z1490,Z2378,Z3639⟩,⟨Z795,Z1782,(R (R Z2721 u55 55) u61 61),Z3907⟩,⟨Z1063,(R Z2009 u119 119),(R Z2960 u123 123),Z4054⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z4109,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u82 Z1119 82),Z2051,(R Z3017 u114 114)⟩,⟨Z377,Z1280,(R (R Z2302 u47 47) u61 61),Z3341⟩,⟨(R (R Z615 u92 92) u108 108),Z1528,Z2470,Z3763⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z1852,Z2781,(R (R Z3940 u15 15) u79 79)⟩⟩,⟨⟨⟨Z186,Z4131,Z186,Z186⟩,(R (R Z1181 u95 95) u119 119),Z2093,(R u59 Z3079 59)⟩,⟨Z404,(R u59 Z1345 59),Z2329,Z3500⟩,⟨(R Z665 u79 79),Z1549,(R u59 Z2603 59),Z3823⟩,⟨Z963,(R Z1901 u97 97),(R (R Z2880 u55 55) u64 64),(R (R Z3969 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4164,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1212,(R u34 Z2132 34),(R u127 Z3164 127)⟩,⟨Z459,Z1411,Z2363,Z3595⟩,⟨Z720,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2679,Z3875⟩,⟨(R u82 Z1009 82),Z1955,(R u59 Z2928 59),Z4038⟩⟩,⟨⟨Z310,Z1231,(R (R Z2220 u108 108) u123 123),(R Z3226 u128 128)⟩,⟨Z548,(R Z1497 u95 95),(R u127 Z2411 127),Z3661⟩,⟨Z815,Z1792,Z2736,Z3914⟩,⟨(R Z1070 u81 81),Z2016,Z2965,Z4063⟩⟩⟩,⟨⟨⟨⟨(R u65 Z128 65),Z4113,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1129,Z2055,(R u63 (R u59 Z3025 59) 63)⟩,⟨Z387,Z1288,Z2308,Z3399⟩,⟨Z625,Z1533,(R (R Z2484 u108 108) u128 128),Z3773⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z1880,Z2788,Z3950⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4137,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1187,Z2102,(R (R (R Z3118 u108 108) u123 123) u128 128)⟩,⟨(R u1 Z424 1),(R (R (R Z1389 u92 92) u95 95) u123 123),Z2339,Z3536⟩,⟨(R Z670 u79 79),Z1606,Z2630,Z3830⟩,⟨Z970,(R u34 Z1912 34),Z2897,(R (R Z3975 u15 15) u79 79)⟩⟩,⟨⟨Z276,Z1216,(R u98 Z2161 98),Z3177⟩,⟨Z489,Z1455,Z2368,Z3614⟩,⟨Z777,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2690,Z3881⟩,⟨Z1038,(R (R Z1983 u47 47) u55 55),Z2946,Z4044⟩⟩,⟨⟨Z330,Z1235,Z2230,(R u127 Z3255 127)⟩,⟨(R Z560 u79 79),Z1501,(R u127 Z2422 127),Z3688⟩,⟨Z819,Z1799,(R Z2747 u119 119),(R (R Z3919 u15 15) u79 79)⟩,⟨Z1076,Z2025,Z2992,Z4069⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
