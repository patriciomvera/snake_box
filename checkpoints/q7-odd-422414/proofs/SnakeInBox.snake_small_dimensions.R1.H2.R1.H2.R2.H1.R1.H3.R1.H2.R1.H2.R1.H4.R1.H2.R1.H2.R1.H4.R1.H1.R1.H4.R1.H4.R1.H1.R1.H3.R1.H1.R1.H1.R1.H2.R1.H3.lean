import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1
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
private def s1305683 : Store4 := (node (node (node (node (node (lf 155655) (lf 1450033) (lf 8265136760400524181660) (lf 113259361976336)) (node (lf 43433863667727) (lf 1728707) (lf 130307900334283) (lf 1597603)) (node (lf 120407194837147) (lf 14832771277) (lf 958553) (lf 138552290541646)) (node (lf 15100813469) (lf 14564368533) (lf 3547567) (lf 15100813469))) (node (node (lf 4765048839) (lf 1378130076700524562) (lf 1585320401323098192) (lf 548888)) (node (lf 1187857) (lf 1630279) (lf 139104127639725) (lf 102266258800686)) (node (lf 1286173) (lf 8781650092566125297806) (lf 1958111) (lf 138553095848026)) (node (lf 1324080283297005574) (lf 1777753) (lf 3473755) (lf 1324080283297005574))) (node (node (lf 1812062219) (lf 103916399648939) (lf 8634112179769926238370) (lf 102265050841116)) (node (lf 12013756563) (lf 14564270279) (lf 16040911023) (lf 113262180548666)) (node (lf 1288047087694594070) (lf 132505178595473) (lf 3522833) (lf 1982694)) (node (lf 129204227498123) (lf 8191345281055680184474) (lf 3457387) (lf 129204227498123))) (node (node (lf 95117487743115) (lf 139100906021021) (lf 1071984270166769830) (lf 13087522846)) (node (lf 10330573015638421454868) (lf 129207314784459) (lf 134706483716275) (lf 15033983072)) (node (lf 18144022470681) (lf 133605361377491) (lf 3211559) (lf 18144022470681)) (node (lf 12685025453) (lf 123709890977997) (lf 3187075) (lf 12685025453)))) (node (node (node (lf 1335431) (lf 62125695672337) (lf 15101321435) (lf 15369109520)) (node (lf 87420906365063) (lf 696397) (lf 1071986469458690250) (lf 1753251)) (node (lf 120409073885339) (lf 14832738445) (lf 2072701) (lf 1876182)) (node (lf 352291) (lf 9003002018649834406036) (lf 3211591) (lf 352291))) (node (node (lf 11208351879) (lf 133603213598867) (lf 1585320401054597152) (lf 14630469656)) (node (lf 6493974569610265067656) (lf 127008023060679) (lf 139104127393965) (lf 14362722350)) (node (lf 121506840682651) (lf 53331750412365) (lf 3195139) (lf 128657893703776)) (node (lf 15503515783) (lf 119311374647496) (lf 3375457) (lf 15503515783))) (node (node (lf 9597722763) (lf 103366643826842) (lf 1876195) (lf 119857237147676)) (node (lf 14228299922) (lf 15638077641) (lf 62129722695729) (lf 15369453626)) (node (lf 88521357615255) (lf 132506252353737) (lf 3522845) (lf 138554169589866)) (node (lf 8633859947400709554314) (lf 999919527894007962) (lf 3309933) (lf 8633859947400709554314))) (node (node (lf 95118293082253) (lf 139100905906333) (lf 7584161833) (lf 123155906297886)) (node (lf 32437673631771) (lf 129206509461643) (lf 134156727894194) (lf 15705071722)) (node (lf 53328528793625) (lf 8043744303020015894674) (lf 3359023) (lf 53328528793625)) (node (lf 15906349229) (lf 121510733455517) (lf 3416479) (lf 15906349229)))) (node (node (node (lf 1597579) (lf 11879702673) (lf 14967070935) (lf 16241524752)) (node (lf 113810124955787) (lf 1745091) (lf 1071985919098699946) (lf 1876131)) (node (lf 120407194820747) (lf 1504246261309063182) (lf 1711436585662906428) (lf 1982678)) (node (lf 1400995) (lf 122609976631495) (lf 3457359) (lf 1400995))) (node (node (lf 7305658333200028598407) (lf 1466519) (lf 123709622460577) (lf 1884184)) (node (lf 1543675923) (lf 118211393151111) (lf 16175194347) (lf 15369355310)) (node (lf 8117288054694580748428) (lf 53331750412305) (lf 3326211) (lf 1884261)) (node (lf 32438747504683) (lf 1558296054712647754) (lf 3490145) (lf 32438747504683))) (node (node (lf 13624270987) (lf 33539064504349) (lf 128108608643239) (lf 128653330300956)) (node (lf 10671546515) (lf 15638012041) (lf 1657386792259289136) (lf 16241868858)) (node (lf 122606352326799) (lf 8265082710607389065360) (lf 3473695) (lf 122606352326799)) (node (lf 4094009387) (lf 68725987057755) (lf 3441009) (lf 4094009387))) (node (node (lf 1171471) (lf 1450145) (lf 131957033566408) (lf 128653464518686)) (node (lf 32437673615371) (lf 8634004080183119200394) (lf 2007157) (lf 14362984526)) (node (lf 53328528777233) (lf 5704933397) (lf 3522863) (lf 53328528777233)) (node (lf 1360113478899417126) (lf 139103322218709) (lf 3383707) (lf 1360113478899417126)))) (node (node (node (lf 1105927) (lf 132503030833297) (lf 14967038111) (lf 286744)) (node (lf 7600842263877932630150) (lf 1745101) (lf 110016824881924623227781164) (lf 16107462768)) (node (lf 8043618172539944263826) (lf 122609573945487) (lf 139104597410012) (lf 15436824666)) (node (lf 1417379) (lf 999917878962176150) (lf 3277139) (lf 1417379))) (node (node (lf 13422952585) (lf 1414163272303001642) (lf 1013431976446263456) (lf 16912449560)) (node (lf 10403094675) (lf 8486430125394151096454) (lf 16040943847) (lf 16241770542)) (node (lf 8117414157133615890572) (lf 132505178595533) (lf 3547567) (lf 1982693)) (node (lf 102816082665643) (lf 122610379350171) (lf 3309923) (lf 102816082665643))) (node (node (lf 7453250302387237781643) (lf 12685107373) (lf 131407143297191) (lf 10603487262)) (node (lf 118208171532423) (lf 58829979639883) (lf 1085498367919390896) (lf 1753155)) (node (lf 999887088878043278) (lf 120410953392339) (lf 3195173) (lf 999887088878043278)) (node (lf 11879686315) (lf 68725718605853) (lf 3539313) (lf 11879686315))) (node (node (lf 25840603750411) (lf 680003) (lf 1630362445917274154) (lf 11677319203)) (node (lf 50031738707979) (lf 7315496973) (lf 138554908754148) (lf 15436726350)) (node (lf 10805829777) (lf 16443416787) (lf 3473723) (lf 10805829777)) (node (lf 1071953480082866342) (lf 139103322218653) (lf 10939924496) (lf 1071953480082866342))))) (node (node (node (node (lf 9518817198302440800262) (lf 62125695688749) (lf 9298167940976811344028) (lf 14362476560)) (node (lf 87420906365067) (lf 1859779) (lf 130307900137643) (lf 13825064995)) (node (lf 102814874558611) (lf 15906513101) (lf 860249) (lf 14631485530)) (node (lf 15100813457) (lf 16443482325) (lf 3178821) (lf 15100813457))) (node (node (lf 9597689991) (lf 12550824083) (lf 12986944727638820388896) (lf 1597464)) (node (lf 82209907356971112272592904) (lf 1468213065706651654) (lf 139104396091597) (lf 11677491246)) (node (lf 85837127537679366701088780) (lf 8781650092566125265038) (lf 1949918) (lf 15033213024)) (node (lf 11745419399) (lf 6510288921) (lf 3490139) (lf 11745419399))) (node (node (lf 5033287691) (lf 102816351084699) (lf 8929278099347788546210) (lf 13087506460)) (node (lf 14161240211) (lf 15638012103) (lf 16040714415) (lf 14362820666)) (node (lf 1288047087694594062) (lf 132506252353741) (lf 3424537) (lf 16913318012)) (node (lf 102816082649227) (lf 999920078253867162) (lf 3506539) (lf 102816082649227))) (node (node (lf 95118293049483) (lf 12684992669) (lf 1071983720075411622) (lf 113260301500446)) (node (lf 10330573015638421454856) (lf 120410282221707) (lf 134706483585203) (lf 1876163)) (node (lf 18144022470673) (lf 120410953375891) (lf 3309863) (lf 18144022470673)) (node (lf 11879686285) (lf 139103322218715) (lf 3219847) (lf 11879686285)))) (node (node (node (lf 1597575) (lf 62125695639569) (lf 15101321431) (lf 15436218384)) (node (lf 113809185431687) (lf 11953940565911115726914) (lf 1071986469458690218) (lf 14630469667)) (node (lf 102815008776339) (lf 8707854109071898132620) (lf 68727329235005) (lf 1884374)) (node (lf 417827) (lf 119311441748167) (lf 3342663) (lf 417827))) (node (node (lf 13355835527) (lf 1089973376418857106) (lf 12986944727638820388896) (lf 15033171992)) (node (lf 7674638247921714299016) (lf 118210990497927) (lf 9298240007368016167116) (lf 119858445107246)) (node (lf 121508719730843) (lf 53331750412361) (lf 3227907) (lf 131956428636256)) (node (lf 1035923583015338118) (lf 123159866671304) (lf 3408225) (lf 1035923583015338118))) (node (node (lf 10403029131) (lf 103366643761306) (lf 1908965) (lf 123155772080156)) (node (lf 1237015) (lf 14027399305) (lf 1657386792527921232) (lf 15436562490)) (node (lf 88521357615247) (lf 123709085524113) (lf 3359007) (lf 16242311280)) (node (lf 8633913990596238000266) (lf 1810525) (lf 3285391) (lf 8633913990596238000266))) (node (node (lf 112710479126669) (lf 1135011022429847708) (lf 132506789404873) (lf 10604027934)) (node (lf 50029859676187) (lf 129207314768011) (lf 134156727763122) (lf 16107724912)) (node (lf 53328528793617) (lf 8929206032956583854226) (lf 3408175) (lf 53328528793617)) (node (lf 15906218125) (lf 139103053766861) (lf 3473789) (lf 15906218125)))) (node (node (node (lf 1335443) (lf 16174686383) (lf 14967070927) (lf 138548129792016)) (node (lf 113810124955783) (lf 1679561) (lf 1941613) (lf 1884195)) (node (lf 120409073901723) (lf 1504246261309030414) (lf 1711436585126035516) (lf 16913186940)) (node (lf 1466531) (lf 118211661586583) (lf 3490127) (lf 1466531))) (node (node (lf 1122313) (lf 1368215) (lf 1013431976714764496) (lf 15704342552)) (node (lf 5570256915) (lf 127007486173319) (lf 16175194343) (lf 15436464174)) (node (lf 8117414157133615939732) (lf 62127843434513) (lf 3350935) (lf 1884389)) (node (lf 58827831894059) (lf 1558296054712647706) (lf 3514795) (lf 58827831894059))) (node (node (lf 11476885643) (lf 68723570860085) (lf 131407143526599) (lf 131951865233436)) (node (lf 118208171532435) (lf 8560262142083443769480) (lf 132507057660081) (lf 138550948364346)) (node (lf 122606218076311) (lf 8855378520966094717072) (lf 3490079) (lf 122606218076311)) (node (lf 7315234859) (lf 53332555816989) (lf 3457393) (lf 7315234859))) (node (node (lf 25840603766799) (lf 12617908384) (lf 58830516477995) (lf 131951999451166)) (node (lf 50029859659787) (lf 8634058123378647646346) (lf 8389566549) (lf 119860592590926)) (node (lf 53328528744465) (lf 7852433429) (lf 3162419) (lf 53328528744465)) (node (lf 1360113478899417102) (lf 123709890928797) (lf 9663873040) (lf 1360113478899417102)))) (node (node (node (lf 1543626759) (lf 16174686353) (lf 14966972575) (lf 1335320)) (node (lf 7600842271574581174410) (lf 1876173) (lf 139104396091627) (lf 1982499)) (node (lf 8043618172539944263818) (lf 131405532717255) (lf 139104597409980) (lf 128657491050586)) (node (lf 1876141) (lf 972895731106496662) (lf 3342675) (lf 1876141))) (node (node (lf 1138699) (lf 1414163272303001626) (lf 1859683) (lf 86871887822876)) (node (lf 10403111059) (lf 1646665) (lf 16040943823) (lf 138550143057966)) (node (lf 1302559) (lf 114912858316945) (lf 3178765) (lf 16913309820)) (node (lf 129204361732267) (lf 121510733439179) (lf 3342691) (lf 129204361732267))) (node (node (lf 1155085) (lf 12685107357) (lf 1071984270166999238) (lf 10940039198)) (node (lf 14429708439) (lf 58829174300683) (lf 1085498367650955440) (lf 1753283)) (node (lf 999887088878010510) (lf 133605092925651) (lf 3309861) (lf 999887088878010510)) (node (lf 12684992683) (lf 68725987057749) (lf 3252619) (lf 12684992683))) (node (node (lf 43432789794827) (lf 811075) (lf 1630361895557480490) (lf 11678277678)) (node (lf 87421711769747) (lf 14027432139) (lf 134706416615636) (lf 128656685744206)) (node (lf 15100813471) (lf 14295916693) (lf 3506491) (lf 15100813471)) (node (lf 1071953480082866318) (lf 139103053717661) (lf 95667175669776) (lf 1071953480082866318))))) (node (node (node (node (lf 1138823) (lf 62125695688745) (lf 9298167940976811278492) (lf 119856431841296)) (node (lf 96216999387275) (lf 630857) (lf 131407411962059) (lf 13825761358)) (node (lf 102814874558603) (lf 14027432077) (lf 7852597337) (lf 15034138720)) (node (lf 1008894837821505680) (lf 14832803989) (lf 3195205) (lf 1008894837821505680))) (node (node (lf 13355786375) (lf 16308986035) (lf 1585320401323098144) (lf 13825064984)) (node (lf 82209907429036952849072140) (lf 118211393167559) (lf 139104396091565) (lf 13087653934)) (node (lf 85837127663781805736280084) (lf 8781650092016033906830) (lf 3162371) (lf 15369764960)) (node (lf 15503581351) (lf 123709622509781) (lf 3539291) (lf 15503581351))) (node (node (lf 2885902347) (lf 846779546229620890) (lf 827491) (lf 113260167282716)) (node (lf 14161436819) (lf 13490512009) (lf 8855513644349823500462) (lf 119859250413626)) (node (lf 1288047087694561294) (lf 123709085556881) (lf 3522841) (lf 131957099724906)) (node (lf 129205167055019) (lf 999920078253801626) (lf 3539307) (lf 129205167055019))) (node (node (lf 112710479093899) (lf 16980091053) (lf 1908841) (lf 14362591262)) (node (lf 10330573015638421438472) (lf 129206375243915) (lf 133605898215603) (lf 1884227)) (node (lf 53328528793629) (lf 133605092909203) (lf 3326247) (lf 53328528793629)) (node (lf 15906250925) (lf 123709890977949) (lf 3375485) (lf 15906250925)))) (node (node (node (lf 1204363) (lf 11879702701) (lf 15101321423) (lf 128652524994576)) (node (lf 96217938927759) (lf 1646787) (lf 1071986469458493610) (lf 14631067738)) (node (lf 120407194820755) (lf 1695823) (lf 1711436585663037532) (lf 15705227370)) (node (lf 811043) (lf 119311441748119) (lf 3359055) (lf 811043))) (node (node (lf 11208417415) (lf 4094074931) (lf 123710025212065) (lf 827416)) (node (lf 7674638256168252850316) (lf 127007083520135) (lf 8855504637150434525356) (lf 123156980039726)) (node (lf 121508719763613) (lf 44535523123217) (lf 3260675) (lf 16242180192)) (node (lf 3288670247) (lf 1794139) (lf 3440993) (lf 3288670247))) (node (node (lf 10403045515) (lf 102816283967642) (lf 1941733) (lf 15369207836)) (node (lf 17044108140563) (lf 15638143177) (lf 1657386792527921200) (lf 128655343566906)) (node (lf 122606352326811) (lf 132506252353681) (lf 3408159) (lf 138554572243056)) (node (lf 8633913991695749628042) (lf 53332555817045) (lf 3375473) (lf 8633913991695749628042))) (node (node (lf 112711552966797) (lf 1548465) (lf 131957033582820) (lf 15369224222)) (node (lf 50031738724379) (lf 8634058124478226456770) (lf 1099011914909499570) (lf 1982531)) (node (lf 18143888220177) (lf 1744981) (lf 3457327) (lf 18143888220177)) (node (lf 8707709976289488486540) (lf 121510733389981) (lf 3506557) (lf 8707709976289488486540)))) (node (node (node (lf 1597587) (lf 11879686289) (lf 14967070879) (lf 10469212184)) (node (lf 6420178585566483398790) (lf 1745097) (lf 68727060930667) (lf 1884323)) (node (lf 6862900449933387776138) (lf 122609573945547) (lf 139104664527069) (lf 123159932829786)) (node (lf 1859747) (lf 122609976533143) (lf 3539279) (lf 1859747))) (node (node (lf 40133852274697) (lf 11946737814) (lf 1013431976714764448) (lf 16107044888)) (node (lf 5570453523) (lf 127008023044231) (lf 16175194319) (lf 128654538260526)) (node (lf 8117414157133615939724) (lf 62128917192721) (lf 3482023) (lf 15705350250)) (node (lf 58827831861259) (lf 1558296054712582170) (lf 3539297) (lf 58827831861259))) (node (node (lf 13624369291) (lf 68723570860077) (lf 131407143526567) (lf 16241623068)) (node (lf 14429642899) (lf 1663051) (lf 1085498367919587536) (lf 13825065027)) (node (lf 720663361889681550) (lf 1728595) (lf 3522847) (lf 720663361889681550)) (node (lf 4094042157) (lf 51133398294557) (lf 3482023) (lf 4094042157))) (node (node (lf 43432789811215) (lf 581699) (lf 1630362445917470794) (lf 16241639454)) (node (lf 50031738740763) (lf 7315529805) (lf 8389566517) (lf 123159127523406)) (node (lf 10805829789) (lf 14564368595) (lf 3359035) (lf 10805829789)) (node (lf 1360113478899384334) (lf 139103322218701) (lf 85771570872336) (lf 1360113478899384334)))) (node (node (node (lf 2617368583) (lf 1080961229026328720) (lf 8265145767599913156766) (lf 11677319192)) (node (lf 7600842271574581174406) (lf 1876181) (lf 132507057873069) (lf 1982627)) (node (lf 8043618171440365453450) (lf 8781650092566125297862) (lf 139104597278908) (lf 131956025983066)) (node (lf 15302230178) (lf 999917878962077846) (lf 3359067) (lf 15302230178))) (node (node (lf 1006739467) (lf 1414163272302936090) (lf 1594329250314862626) (lf 10940022812)) (node (lf 12013723795) (lf 5973352521) (lf 16040943791) (lf 12482797626)) (node (lf 17044242358287) (lf 123709085573321) (lf 3244301) (lf 15705358442)) (node (lf 102815948431499) (lf 121510733439131) (lf 3359083) (lf 102815948431499))) (node (node (lf 9887797121270329483274) (lf 16980091067) (lf 1071984270166999206) (lf 95668115193886)) (node (lf 14429642887) (lf 120410416455883) (lf 1085497268139327664) (lf 14630469699)) (node (lf 999886538786652302) (lf 133605361361107) (lf 3326245) (lf 999886538786652302)) (node (lf 11611234445) (lf 68725987057741) (lf 3424633) (lf 11611234445))) (node (node (lf 25840603750407) (lf 1630403) (lf 131407546245347) (lf 12482723875)) (node (lf 87421711769739) (lf 14832738507) (lf 138554908639444) (lf 131955220676686)) (node (lf 10805813393) (lf 14832836821) (lf 3522875) (lf 10805813393)) (node (lf 1071953480082833550) (lf 139103053652125) (lf 102264245534736) (lf 1071953480082833550))))) (node (node (node (node (lf 1204359) (lf 62125695688721) (lf 9298154428528259072156) (lf 123154966773776)) (node (lf 113809185431691) (lf 696393) (lf 131407411962027) (lf 1753123)) (node (lf 120407060603019) (lf 15906611405) (lf 206715971502168) (lf 1753189)) (node (lf 319523) (lf 16443416725) (lf 3293509) (lf 319523))) (node (node (lf 10134610055) (lf 16308920467) (lf 1585320401323032608) (lf 1753112)) (node (lf 114909770817679) (lf 127007486189767) (lf 132507057627309) (lf 113261375242286)) (node (lf 85837127663781805736280076) (lf 1712209) (lf 3187075) (lf 15436873824)) (node (lf 127005338427527) (lf 123709622509769) (lf 3318163) (lf 127005338427527))) (node (node (lf 5033385995) (lf 103366643826858) (lf 893029) (lf 14362574876)) (node (lf 1220629) (lf 14564335817) (lf 1974385) (lf 123157785346106)) (node (lf 1288046537603203086) (lf 132505178579089) (lf 3490077) (lf 16242262122)) (node (lf 6862972516324592599178) (lf 990912328639266970) (lf 3178861) (lf 6862972516324592599178))) (node (node (lf 112711552835723) (lf 16980091037) (lf 7584161865) (lf 119857371365406)) (node (lf 1269787) (lf 120410416439435) (lf 134156727894226) (lf 1884355)) (node (lf 18144022437905) (lf 133605361344659) (lf 3326251) (lf 18144022437905)) (node (lf 12684992653) (lf 139103053766869) (lf 3391869) (lf 12684992653)))) (node (node (node (lf 1335435) (lf 132503030849709) (lf 15101321375) (lf 131951059927056)) (node (lf 113810124972175) (lf 1679555) (lf 1062978719843958954) (lf 15033720928)) (node (lf 102815008776331) (lf 1504246261309063238) (lf 1711436585663037500) (lf 16107880560)) (node (lf 1368227) (lf 119311441649815) (lf 3408207) (lf 1368227))) (node (node (lf 13356032135) (lf 1466535) (lf 123709890961569) (lf 1875992)) (node (lf 7674638256168252833928) (lf 127008023109831) (lf 9298240007367613317292) (lf 11677769774)) (node (lf 6936696433977169445004) (lf 62128917192783) (lf 3293443) (lf 138553498501216)) (node (lf 1400875) (lf 51133398212635) (lf 3473761) (lf 1400875))) (node (node (lf 11476787339) (lf 1548349) (lf 2007269) (lf 15436316700)) (node (lf 17044108140551) (lf 14564270217) (lf 1657386792527724592) (lf 131953878499386)) (node (lf 122606352326807) (lf 8855446076609906966728) (lf 3440927) (lf 16913416316)) (node (lf 1417261) (lf 53332555817037) (lf 3408241) (lf 1417261))) (node (node (lf 918820095555379338) (lf 1548449) (lf 128108541542600) (lf 15436333086)) (node (lf 32437673615379) (lf 8043708269824413548682) (lf 133605831098546) (lf 1982659)) (node (lf 53328528777241) (lf 7852433491) (lf 3506479) (lf 53328528777241)) (node (lf 1433647) (lf 139103053766813) (lf 3539325) (lf 1433647)))) (node (node (node (lf 873787397950750854) (lf 16174686381) (lf 14967038159) (lf 10603446296)) (node (lf 7600770206283894702214) (lf 1876169) (lf 110016824868412175078228012) (lf 15704809578)) (node (lf 8043492070650799079562) (lf 131405666967751) (lf 139104664395965) (lf 15369715802)) (node (lf 10773348927599370633250) (lf 999917878962176198) (lf 3162451) (lf 10773348927599370633250))) (node (node (lf 13422895238) (lf 1531963) (lf 1013431976714698912) (lf 1982488)) (node (lf 10134659219) (lf 7896134315035445444742) (lf 16175194287) (lf 131953073193006)) (node (lf 8117414155484147122316) (lf 123709085573325) (lf 3514795) (lf 16108003440)) (node (lf 90067113590792198824411146) (lf 1558295504352788506) (lf 3162467) (lf 90067113590792198824411146))) (node (node (lf 13624500363) (lf 68723570860061) (lf 127008828350631) (lf 138548935098396)) (node (lf 10671546503) (lf 50033081294923) (lf 1085498367919587504) (lf 13826023502)) (node (lf 999887088878043286) (lf 1522262859110170642) (lf 3178789) (lf 999887088878043286)) (node (lf 7315234829) (lf 51133398229021) (lf 3506545) (lf 7315234829))) (node (node (lf 43433863553039) (lf 614467) (lf 1630362445917470762) (lf 138549069316126)) (node (lf 50031738707987) (lf 5436448781) (lf 139104664576213) (lf 15369617486)) (node (lf 123705863954589) (lf 14832804051) (lf 3391803) (lf 123705863954589)) (node (lf 1360112928808026126) (lf 123709890863261) (lf 86871082516496) (lf 1360112928808026126)))) (node (node (node (lf 4764852231) (lf 1466419) (lf 1843297) (lf 12482723864)) (node (lf 7600842271574514024582) (lf 1026937276964864194) (lf 139104127639757) (lf 16912769148)) (node (lf 8043618172539877081226) (lf 8191291231262545068174) (lf 139104060407996) (lf 16242131034)) (node (lf 1368103) (lf 999917328870719638) (lf 3391835) (lf 1368103))) (node (node (lf 2885787659) (lf 1414162721943142426) (lf 133606435250403) (lf 95667980976156)) (node (lf 14161207443) (lf 14027399367) (lf 16040911055) (lf 13087752250)) (node (lf 10551681742394114621454) (lf 114912858284177) (lf 3457297) (lf 16108011632)) (node (lf 129205167038635) (lf 999920078253867210) (lf 3391851) (lf 129205167038635))) (node (node (lf 9887797121271134789642) (lf 139100906021037) (lf 1044962122311188646) (lf 102265185058846)) (node (lf 963857191810515078) (lf 129206509478091) (lf 134706483716307) (lf 14631329882)) (node (lf 1318945) (lf 133604958691475) (lf 3162407) (lf 1318945)) (node (lf 15906218155) (lf 68725987057693) (lf 3449251) (lf 15906218155))) (node (node (lf 43432789794823) (lf 1663171) (lf 131407546245291) (lf 12483584058)) (node (lf 102815008792731) (lf 15906480331) (lf 958569) (lf 16242032718)) (node (lf 123705863938193) (lf 16443449557) (lf 3350935) (lf 123705863938193)) (node (lf 1071952929991475342) (lf 9298167940976811344076) (lf 13087408144) (lf 1071952929991475342))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1ab23a8c361072d 0x125a3a9c607040e 0xcbc1874497888e 0x1d5e163829e8eab) (w 0x18c23acc5f10a95 0xe8c31a475b8746 0x1d6c393475d8e56 0x17762ef85dc8eb7)) (q (w 0x116a3afc2c70755 0x17c42b44761887e 0x1d8e3ac85a88ad3 0x17c42ba4765828a) (w 0x1cfc19a860a8aeb 0x1da61b083be8ecf 0x15523b5c5f10b99 0x3d40a185558a72))) (q (q (w 0x15a62b485cc8edb 0x194a3b7c225048d 0x15423b8c71d07a6 0x10a23b9c56d0baa) (w 0x50a3bac33502e6 0x1341e2477781ea 0x1de60d981f2878b 0x5a3bdc65d0cbe)) (q (w 0x15ca114c1930452 0x65c11085570bc2 0x15ce06d815c8443 0x94e27a82530a1d) (w 0x1df610284690999 0x1dfe15f82c70739 0xafc15c8339053d 0x148c22c839c8673)))) (q (q (q (w 0x1e0e3b981428f03 0x1e160ed81df0a35 0x1e1e207817b02b5 0x16aa3c4c49b09a9) (w 0x5a3c5c5e70bd2 0x16c236dc6db0d12 0x17542c8478d8b66 0x164e2d985928b23)) (q (w 0x1d8c213478f8ade 0x1e4e2f8859c8f23 0x14dc2bd47958b52 0x1e662f485768f2f) (w 0x1e5c2d1479b8a9a 0x1b7c34680168f2f 0x1e763c985e48d1b 0x1a3e34786e1002d))) (q (q (w 0x19fe35f867f002d 0xfd41f8833d053d 0xc723cfc4350872 0xfc414f47a1855e) (w 0x79413943f187ea 0x15b23d1c2650a3e 0x3408c456d8a6a 0xcdc14f41198236)) (q (w 0x1a4634880168237 0x1e9613f8281077d 0x1e9e226844f0a31 0x15c22a5c76b0a95) (w 0x83413945718a72 0x8d23d5c2650f53 0xfac14f47ad834a 0x179e2f485e687d7))))) (q (q (q (q (w 0x67229bc5370aa5 0xa2a2a9c7090d12 0x113c28d46898b06 0x1a7c0ce47af889a) (w 0x14cc2ae469f8e76 0x1e0411a4533832e 0x1cee20585228abb 0x1ec61248053048d)) (q (w 0x1ece0c781930469 0x1ed613e8281073d 0x122a3dbc4c30a45 0x103429147b9887e) (w 0x1ef608681568f77 0x1efe10981a503f9 0x16a43e0c5f10b19 0x167a3e2c3130f87))) (q (q (w 0x16442a847c78bd2 0x9ca3e5c3130f93 0x1f3e13287cd842e 0xc8c18e80510129) (w 0x6942608460812b 0x1f46112865e8647 0x1f4e13e828308c5 0x1f5633d86a5002d)) (q (w 0x1ece3da87b3002d 0x5a3ebc5910625 0x139a342c6d70d0a 0x6aa3ecc449089e) (w 0xb2423741ab831e 0x193a3edc4d909ae 0x1f76365866f01d2 0x1f7e16382cd09b5)))) (q (q (q (w 0x1c5229ac5350ba5 0x1f86325872f07b2 0x1f8e0ed81e90919 0x8f22dec5f10b79) (w 0x13323f2c2570366 0xac401847e78ad2 0x1fae2f085248fd3 0x149629385250005)) (q (w 0x15aa293c5e70b9d 0x15de2bb856b8bd2 0x179229cc5390af9 0x24c0ad457d8aea) (w 0x136416483508b9f 0x14424847ed89ae 0x1dac2c647ef809e 0x1dae24d85188b1b))) (q (q (w 0x13ea1f3c3e707d5 0x17542e043eb86fe 0x7ea2bcc5790fe3 0x11e23f9c1db03c2) (w 0x15e411e47f58366 0x17a42df457988f2 0x134e26984ac8fef 0x7ca3fcc4930a3d)) (q (w 0x15ac2df47fb8ad2 0x16fe12e824a8ad7 0x165a3fec3830a3d 0x2ba2cbc5830bc2) (w 0x125428947ff859e 0xa941d2829e9003 0xe72401c39f0732 0xf22152c3a7054a)))))) (q (q (q (q (q (w 0x1254267480586c2 0x1f9e3f381f4900f 0xe7a3d0c4bf0f41 0xa7a404c02d005e) (w 0xbc18f480b86fa 0x11bc26a431f8052 0xdfc167829e901b 0xe941d3829e901f)) (q (w 0x204e158839e9023 0xe7240ac21f0469 0xcf408d48179022 0xcf60d582348237) (w 0x206606881570182 0x186e311861b002d 0xa2c00187eb0b05 0x130425e84408b07))) (q (q (w 0x206e28b84fc8fd7 0x20761cc83770869 0x55a1a4c349053d 0x20c0ac481f81b6) (w 0x208e11282349043 0x209621c83010869 0x55a40cc0071031 0x436086882781a2)) (q (w 0x10d2414c2250499 0x1462415c437058e 0x3b4323482d86fe 0x1124220482f8e06) (w 0x100c14c84048883 0x101619a84288807 0x175a418c40f02ad 0x6fc0ce48338b66)))) (q (q (q (w 0x20c241ac225049a 0xe0c273483182f6 0xc0418480aa906f 0x1ee625c87b89073) (w 0x109241dc21103f5 0x20fe0a0883d8ec6 0x21061df80e70796 0x210e1b08411100a)) (q (w 0x21161e482fd0785 0x1532423c22509dd 0xd1421b45e98bd2 0x15417848498306) (w 0x13ea178c3c3077e 0xe3c1c4484b89c6 0x1f0c21043898726 0x11d2426c32f0622))) (q (q (w 0xb1401b484f892a 0x3d40a04025804a 0x167e2f4859e858b 0x17a607a83b5058a) (w 0xed21a1c3430691 0x16821a4c2d901d6 0x17062e088518baa 0x10a2429c4a7053d)) (q (w 0x215e0a188558ec6 0x50242cc0750662 0x58c30a485b81d2 0x8c01b485d8be6) (w 0xe7a011c0af015a 0xed242fc417055e 0x1e54212486187a2 0x20cc2d848638766))))) (q (q (q (q (w 0x219611284e89067 0x13ba433c4a109f9 0xb0c1b4845d045e 0x10fc29082b7052a) (w 0x67424e847090d3 0x174c42883b690d7 0xcbc35084cb01ea 0x102c32e86ad106a)) (q (w 0x19ec1aa83690832 0x174e35586a50d62 0x174c27388670339 0x21ac14a846b0d6e) (w 0x1ac433d845b08ca 0x174e249843f0a42 0x218407a88350d41 0x14342f285f10b3a))) (q (q (w 0x13c427b86bb07a2 0x197427386ad053e 0x10641c8840b0552 0x1a9c35585d310d2) (w 0xbac17280550926 0x124424582d505d2 0x148435286b10cf6 0xc3a2cec00d087e)) (q (w 0x5122e9c4290f86 0x5022f8c3110f92 0x5a430e483590aa 0x16740e0819c90a3) (w 0x10922cec6b10cf6 0x167435948558746 0x8a40ef81c68b3b 0x218629084ef0922)))) (q (q (q (w 0x1674430843f0d65 0x5a430c67b0d4a 0x13bc33d8867844e 0x167443086a50902) (w 0x986130863e8903 0x16761e883d30d76 0x1064430c8510cb9 0x21b61d1861c90d3)) (q (w 0x1172437c49d0339 0x10fc435845b005e 0x19ec29084810d66 0x12ec29144818d62) (w 0x21c63b1814090d7 0x8ea439c0dd0731 0x20cc210487584ae 0x91c35048778996))) (q (q (w 0x148a43cc24f04ae 0x120635984b90902 0x21ee43982b9072d 0x21f6358867b0339) (w 0x148a43fc6b109f9 0xc0c21948818962 0xd4a441c29f060e 0x12e429143538306)) (q (w 0x1432443c6b3110b 0x16cc2f6888989fe 0xcbc43b84210b62 0x3141b487a10d4e) (w 0xeb4352887f09d2 0x16c635d83d1087e 0x140426585270a19 0x21b42d845038a06))))))) (q (q (q (q (q (q (w 0xa7c17f849f0606 0x120424986a50d62 0xada293c6b70d66 0x1174017801705d2) (w 0x77c238849108b6 0xbc15b45b18972 0x67243fc45b08ba 0x149c1af835b0b62)) (q (w 0x1a94359843f0902 0x21fa1afc67b0d62 0x11c422d452788e2 0x222e23284ca8b63) (w 0x12041af83910d51 0x1acc21f84b90b62 0xd84354435f8d62 0x12041af86ab111b))) (q (q (w 0xd6c1c5888286bf 0x120435286b10722 0x221c20685268903 0x12e42d886a50902) (w 0x1ab435886b3087e 0x1ac433d886f06be 0x1206172848e86bf 0x8fa05ac0b50765)) (q (w 0x5ec21c452781ea 0xc040bd843490df 0xf841df486f90de 0x5fc2fd488385c2) (w 0x223e1938333086e 0xed2448c0750cb9 0xeac1cb489381ea 0x161e2c3828a912b)))) (q (q (q (w 0x109a44bc4fd09cd 0x226603a83110f86 0x3d407582610d41 0x226e133851e84c3) (w 0x165c145489d8c7e 0x227e3e284288b2f 0xefa2d1c5b30b45 0x12c440648a186fa)) (q (w 0x10cc14c83529147 0x15c17748a5886a 0x1aea453c48b0912 0x22a61e583d10a32) (w 0xe6a455c2170339 0x1082456c2a10196 0xacc43348af8796 0x9040ed81c690cf))) (q (q (w 0x22c628f88968483 0xe6443980bd002d 0x19ec17786a90822 0x19ec2d888670d4a) (w 0x219e02b86a50d62 0xbbc29184110d51 0x22ce14c80570d4a 0x136245ac2af072d)) (q (w 0x22cc29183151156 0x19ec14c837f10ce 0x139c27787b90d62 0x12e41af843f0912) (w 0x90445843158d66 0x19ec3dc84ef00ae 0x1a9418a829f05fa 0xd7c21f84890d62))))) (q (q (q (q (w 0x56a120c6b30972 0xc562908157009a 0xc4a33dc0750285 0x97428f48678542) (w 0x1d43e581429157 0x11060ca84408f97 0xda2115c1930455 0x113c27d43698502)) (q (w 0x110e0ca844289f7 0xdaa15bc27d056d 0x6440e3436b8502 0x72e0c881ca838f) (w 0xbba0e4c1910391 0x9f415c42ef84fe 0x13e622784f88573 0x73227ec44f09f9))) (q (q (w 0x9fc17941cd8322 0x12b622684ac85e7 0x11b2176c27f05d9 0x112c238446d8896) (w 0x12be22684ae88e3 0x11ba255c44d0955 0x1044402446f8896 0x1e8620b87a0900b)) (q (w 0xfaa407c44f101d 0x6543f543eb889e 0x212e227884a8fd7 0x21ba40dc3831035) (w 0x9d4151486f881e 0x126622384988547 0x6da1abc27906ad 0x61c0d041898312)))) (q (q (q (w 0x6360c6843c8343 0xa920dbc4171025 0x113426942a58816 0xce613e8338887b) (w 0x882269c40d0f3d 0x1ed440142218316 0x26004819c8f3f 0xa297c52f0005)) (q (w 0x14a400145318a62 0x14ae29580028a53 0x65a001c52d0005 0x15640cb452d8aae) (w 0x65e2ad81968aaf 0x150a145c5850515 0x175429f45438bbe 0x151e2d985468a7f))) (q (q (w 0x15122a0c5810a81 0x16042a445458b02 0x15662f085b68a93 0x14a22adc5e10abd) (w 0x178c2ab45298bc6 0xa2e2f1828a8aaf 0xa295c5db0a55 0x169c29740038b96)) (q (w 0x157e2d385868a5f 0x159a2b2c57f0ac9 0x15fc29845678afe 0x63e0c780168a63) (w 0x5a0cac195002d 0x64c00b41918322 0x6660cc80168327 0x5a2bfc65b002d)))))) (q (q (q (q (q (w 0x1a7400b45818d2a 0x161e34c80168b0b 0x5a2d3c63d002d 0x17e400b45b38d2e) (w 0x3e007819c802f 0x672009c0130339 0x9ec0c6419d8d02 0x1b8c348418d888a)) (q (w 0x1106141844084f7 0x1faa221c4490885 0xde442545b78892 0x1756227881a8b97) (w 0x6720cac2830329 0xc0c21e419d8dc6 0x15fe330857e887b 0x16122c0c6e70b01))) (q (q (w 0x1bac2c345858dde 0x169e32185a68b0f 0x5a2d9c6e90b65 0x102c3cf40178bfe) (w 0x177e0b588588bb7 0xcf22f0c44d0011 0x178e00380bf018a 0xda22fcc1a908c5)) (q (w 0x17fe0628193056a 0x13f428f81db0025 0xbf41b480c509d2 0x103420482ef0532) (w 0x122402b88870816 0x1acc21f87b90972 0x18f6358835f0482 0x21d2321c7c70b1d)))) (q (q (q (w 0x314274465b81da 0x3c00481928d03 0x1a0634083688d23 0x136234ac86f0cb9) (w 0x14c08b4697860e 0x76c0e446998492 0x34061824d0492 0x1b9e1bb88368d3b)) (q (w 0x1bae274837909dd 0x148a377c7c90285 0x1fae353879f897e 0x1adc401c4b30a45) (w 0xe5c22985229027 0xddc373881b8d52 0xe94354483786fa 0x200c45243a59036))) (q (q (w 0xe9414f481b8d66 0xe9635986a50d62 0x139c41b837f1035 0x1ac414f86b3074a) (w 0x22d4354481b8d4a 0xe94273837f1036 0x1acc35286b1053e 0x148c2598352874b)) (q (w 0xdd421a84330d66 0x1ac414f8837074a 0x12b21a9c6b30d4a 0x1e7c1a943a583d2) (w 0x1e741da43538d66 0x95c1ec80ed0a26 0x206e13182728f3b 0xd4c41bc40b0d51))))) (q (q (q (q (w 0x212e1ec834886a7 0x164419980750621 0xd240c185a10bf6 0xfdc31f886f0cba) (w 0x216616c88250796 0x163c1ec87c70691 0x1d40c083110c7e 0xd142fd886f0cba)) (q (w 0xb6442c8433064e 0x12fc25986a70d6e 0x18f435a88250a46 0x21e242cc3530d66) (w 0x11e428981af044a 0x21d605f836890df 0x213a42cc83710b1 0x39c40f48798876))) (q (q (w 0xa641d4481f876a 0x32242cc85906a6 0x2de0ab8131016e 0x4c60c685310b75) (w 0x213c03f807b019a 0x15543f881430282 0xd240b085a50b42 0x1ee16c83d901d6)) (q (w 0x11e407381af1051 0x163c2aa87f70286 0x1d40b383110b2a 0xd140bf843680ff) (w 0x1db42ca417f87ee 0x59c03f83110d42 0x223c0bf85fb00ea 0x187403d863f07ee)))) (q (q (q (w 0x1adc24a86790d46 0x72203dc6b505b2 0x93412c807f809e 0x21e20bfc1590492) (w 0xda42d084ef0fe2 0x5fc073810b076a 0x1a841ec83ad044a 0xa6435a84950f3a)) (q (w 0x5fe31e86b706a6 0x1e4c3f885e510dd 0x5ec0bf881f0b42 0x12541ec879d0d42) (w 0x197435a82d90d6e 0x5fe31e835300f6 0xd541888643076d 0x3640ad839f00e2))) (q (q (w 0x3f407d87d5056a 0xc1442c80b701ce 0xfdc4478177086e 0x1ec32e817f0c7e) (w 0x1adc1a982990d66 0x1fac31e86b505b2 0x1e84353407b8d66 0x1ea05bc2d505b2)) (q (w 0x14c42cd407b906e 0x1ec40186b282ef 0x5fe1aa84ea80f7 0x102c42c4643843e) (w 0x1bbc188407b80f6 0x9843b6c0750ddf 0x20940af8695103f 0x1c08e46958bf6)))))))) (q (q (q (q (q (q (q (w 0x55c18a809910b3 0x197429180db02b6 0x99c31f816d103e 0x1a9c2fd83ad04ba) (w 0xb6434a84310c3a 0xc0c19b851f0d4e 0x18f435a8327068a 0x1ec35d86a907ea)) (q (w 0xccc377433786a6 0x1a9c409843180ea 0x17ec31f80eb0f3e 0x5ec42481810cba) (w 0xfd421b815f016e 0x1acc31e86b5066e 0x1aa41a9807b0d76 0x59c218407b906e))) (q (q (w 0xcde3fb8474816f 0x102417d888d077d 0xd4c03d86ab07c2 0x1a9c05b88128c7b) (w 0xefc07382d505ba 0x18741d48361108a 0x21240bd85fb0cba 0x10cc21b82990d66)) (q (w 0x1f5216ec40907c2 0xb7435543a9856a 0x1ee31e835300f6 0x9ca16ec2b5073d) (w 0xc3a1a9c201049e 0x12d429143e18542 0xcde19b858e8c7b 0x12ba2c7c59f0765)))) (q (q (q (w 0x63a34ac49103be 0x2240ad48138052 0x21cc05d87d4903f 0xf0c02a88378732) (w 0x9641394849877e 0x1254265486f842e 0x3ac1ec83b290f3 0x4d405c80c8910f)) (q (w 0x2236015839e8173 0x22a428e835f0749 0x1ac414f84f70796 0x7c0bb43a58d4a) (w 0xc440da80b306ae 0xc3c35083b1076a 0x10ec11282d908f6 0x90427384eb0d6a))) (q (q (w 0x1e4c2de86a906b6 0xe9421085a90f82 0x1a9414f836d09ee 0x1ae433c86a30d62) (w 0x20d20bbc6b7065e 0x98419785d3115a 0x124c28c851f09be 0x16c42de843b08ea)) (q (w 0x174c21482a10b52 0x148420c865d10a2 0xb6435b832f0d62 0x36c43085d2836b) (w 0xcbc1cb83990542 0xe742ff8234874b 0xc5606d83150f02 0x39c13080650269))))) (q (q (q (q (w 0x1e4c06e83b70faa 0x10a415085a9073a 0xc5432e88510ba6 0xe941aa83650a46) (w 0xf2c1e9863f036a 0xa6435b832f0d4a 0x19635582d90d66 0x166c151828706ad)) (q (w 0x10405985310b16 0x1d541d883b5003e 0x16a43e08793036b 0xb640328421109a) (w 0xcbc35c86790d46 0x19635581770d6e 0x12242d882e50751 0x90421f84b906ca))) (q (q (w 0x1aa403286b506be 0x5dc35c86b10d66 0x1972032c6a70d56 0xd5413083970832) (w 0x9861d883b50542 0xc561e583d31139 0x167413481c70915 0x22a428f863f09be)) (q (w 0x226a0e3c3cb07a6 0xf4c31f83cb0946 0x13dc133851c874b 0xf4c31f83a5053e) (w 0xe9635886a50796 0x78626c81e110f9 0x1f043c98261061d 0x782130c4210b52)))) (q (q (q (w 0x7862598261064e 0xc0426c821710f9 0xb6425181e10a3e 0x78428d42618966) (w 0xede2cb83568753 0x1084059832b0652 0x168c3c683b1076a 0xea424984750b86)) (q (w 0x13dc1ad84e70876 0xe94130829f06da 0x1ac435282d90d66 0x98635c86a30d5e) (w 0x71c26f82e50911 0xc043b541c79152 0x12c421f84df101a 0x20340f0851e8753))) (q (q (w 0x122416a82fb05fa 0xd6c14f81c70752 0x1ad41af82410962 0x1ae435886a504c2) (w 0x78616c83b0838f 0x1a9c03281c70d51 0xa8a032c6bb0d56 0xc443aa81c7803e)) (q (w 0x86c26c4261865e 0x146624d84b10753 0x162a032c0650d59 0xa7a2cbc01f0a62) (w 0xec21fdc3fb07fa 0x12e41aa848905aa 0x1922cec241087e 0x14c2032c6ad10da)))))) (q (q (q (q (q (w 0x11400f858b0166 0x1d541d883b50b47 0xb6423c884d04c2 0xd7c43b86b508ce) (w 0xcbc33c86a30926 0x5dc14c83aa8ba7 0x5de35d86ad0742 0x16e4130818d066d)) (q (w 0x986145855f0b12 0x20b20bbc1770d4d 0x129443e433786fa 0x20b619b83aa8ed7) (w 0x1940bb86bb0ed6 0x125428640658d56 0xe5c05f836a82ef 0x11ac22d476b873a))) (q (q (w 0xeca41ac2a90966 0x86c139485186aa 0xf4418a86ba90c3 0x223e14988a6862b) (w 0x148a44dc43f1069 0xb2426b486990d2 0x226c1af489d89b2 0x1f5415a85f8914b)) (q (w 0x229c12082e506ca 0x1a9421f889b0912 0x71c18742e58966 0x12e43b041c78622) (w 0x1d542d181c68bf3 0x11e442683b1076a 0x11942fc86b505b2 0x174c43b82bb0552)))) (q (q (q (w 0xcbc33c86a30926 0x223c2ce45a38d66 0xeb435284b9087e 0xb640da884c8b3b) (w 0x16f42d1859d0d6a 0x16a435987c10f26 0x1a8c19784210d52 0x21b435c830d0cf2)) (q (w 0x167610d84da836b 0xa7c28684a30d75 0x1ac4352836d06de 0x10fc44b436f8926) (w 0xb9645282e48b47 0x10400f80b30261 0xc441da83b108ea 0x1f043c985bd061e))) (q (q (w 0x4c616c84210b52 0x16f423a843b112d 0xdbc14f85e50946 0x2cc1aa83b706da) (w 0x1ac435283b50762 0x124c35c86a30d5e 0x157c279850c86df 0x6340af85b900ca)) (q (w 0x16ac2f28475084a 0x16843e387930fe2 0x107c35186af06de 0x1ae435982e50d6a) (w 0x10921b7c493075a 0x11d42e1878d10d2 0xca41b788350876 0x1a8c24981310656))))) (q (q (q (q (w 0xb64259886d0cf2 0x1aa435982e50d6a 0xeb435c81b50d6e 0xa1c0e34131861a) (w 0x14a42cc858906ae 0x10400f80b30006 0xc3c18883b50762 0x10842d487c10f26)) (q (w 0x17ec25983a8803f 0x4c400f83270662 0x1acc17286b505b2 0x21b40da86b70d52) (w 0xeb418686790d46 0x10fc244401f8d72 0x139a059c4b90083 0x20d41d2413186b6))) (q (q (w 0x1ad416c84750876 0xf4435d8493114a 0x4c627b8130836b 0xe94259846b0b39) (w 0x1aec19383310bf6 0x1ae400f86b307a2 0xa1c4348428850f 0x21b40da85c30f1a)) (q (w 0x1aa435984b3003e 0x9a443e41b58d72 0x18fc1e581b50a3e 0x7c1e886bb07a6) (w 0x17e42e6888a836b 0x9840e386b50f82 0x162419786b30d72 0xa1e35186af0516)))) (q (q (q (w 0xb6435a84a110f9 0x1acc15d82a9050e 0x57c03242878926 0x132c2eb878d0852) (w 0x1ad416c826108ce 0x1abc249828706be 0xeb420f830d0d46 0x1aec1e683cf0d72)) (q (w 0x1aa4436801f07a2 0xc540da86b7065e 0x5f4139401f803e 0x6d6208852280cb) (w 0xb72130c4b10f11 0xb041d5428781ba 0x13ac1cf837f0517 0xa1c3ea80c101aa))) (q (q (w 0xefc1e18055106e 0x107c35986b906c2 0x1aac35484110796 0xd8442442dd803e) (w 0x104440142e58822 0x902194c6b3062b 0xcae35885a3052a 0x1ad424a88890995)) (q (w 0x16ac29a85e70656 0x1adc19784210b5e 0x1acc16e85090652 0x1aac35486b906c2) (w 0xb341cb4329803e 0x90612082a90bf2 0xa6416a83e11129 0xc3417883bf0526))))))) (q (q (q (q (q (q (w 0x15c414432b8822 0x216c42180e70d42 0x19743ea81690282 0x32c06d80d50c3a) (w 0xfbc154863f073e 0x1f04120832b07ce 0x10842da85a90aaa 0x1aec18a86b7065e)) (q (w 0x1ae41b082870652 0x1a9435484110d66 0x7c355841f0d62 0x117200fc86d05ba) (w 0x208a120c4630586 0x89427542dd8352 0x10417e88a6862b 0xad41ce42fd887e))) (q (q (w 0xcae3c881408653 0x98616382cd04c1 0x10da1afc1050495 0x341b443438686) (w 0x124c26e436f85de 0xede062869c874b 0xf3612c81bf0495 0xf3e14a82a90ed5)) (q (w 0xd841cb82a90d65 0x36c448831087c3 0xb641d885a10b22 0x1aac35985f90d6a) (w 0x17ec1cb835506c2 0xb241a582bf0efe 0x10d421c83cb064e 0x1ae403d83a70816)))) (q (q (q (w 0xec600f86ad0d52 0xd542a687c7110d 0xafc07583970cf6 0x102c17284330d56) (w 0x101a235c07b074e 0x19742fd846b07c2 0x6040bd81830c7e 0xa541d383b102be)) (q (w 0x102c35c807b0526 0x7c35686bb0d52 0x1ae417286a887c3 0x11ae1d386a885cb) (w 0x1ab435c807b05ca 0x1f2418842e5803e 0x1d416c85f08947 0x17e42fd865d0d6a))) (q (q (w 0xb241a580cb01b6 0xaa4219839d064e 0x1ec35486b30816 0x57c00f86ad0d72) (w 0x11ac17286ab0762 0x1ae400f86ad00f6 0x3ac2c7814085cb 0xd5406580db0cba)) (q (w 0x1acc1548397073a 0x57c35c807b0d52 0xec4217842d0796 0xf8c35583f90c7e) (w 0xf8400f86ad05ca 0xfb41f4829e803f 0x109c3c5851280f7 0x8d2172c3df04ae))))) (q (q (q (q (w 0x35c0d483b18456 0xfa606e832887c3 0xfb61be83010ead 0x10be25087e30a3d) (w 0x10ce1ce823308bd 0x11ae250825f0a3d 0x8d2279c46508b5 0x9a428f45898446)) (q (w 0x125443b458f8942 0x131429145a3865e 0x175e0f181388ba7 0x21e22f8c2250491) (w 0x129428d45fb865e 0x18fe34084e68c3b 0x14b233cc13d0765 0xabc22d45598ab2))) (q (q (w 0x128428d4681897e 0x1a8600f87ea8d3b 0xc82351c833099d 0x12ec1748491009e) (w 0x1a9614a84008643 0x1182356c0e70285 0x1a8435946af88ca 0xd9406a83988d43)) (q (w 0x98419b829e8d63 0x105c35442618936 0x7e350801f0d4e 0x217a19bc37506d5) (w 0x16c2350c0c30176 0x148a353c45b059a 0xa6425646a9882e 0x101441984d08d6b)))) (q (q (q (w 0x8a412446b7866a 0x3ee07d88268d73 0xed235dc7970479 0x1a8c20247558f26) (w 0x3b41d946a3866a 0xb405f818e8eaf 0x1d863e28420817f 0xe723b5c7c10625)) (q (w 0x12423c4c7c110ce 0x8440fe4797887e 0x1f2612b85128f8b 0x1f5607780f10a61) (w 0x218a17ac2f50931 0x10ec279449987a6 0xdfc1ba84e689e7 0x21d2414c29f0fd7))) (q (q (w 0xbfc177483586ea 0xc4241bc4910916 0x85440d48438f86 0x2bc16880229037) (w 0x10421f8694815f 0x1416282850c8083 0x1a5612580c1048d 0x50a424c0ed0fc9)) (q (w 0x205411f484d81d6 0x1f942be8800902b 0xf9c1e1457d84ae 0xfb402683c090d3) (w 0xc76173831d064a 0xc961cb80bf0739 0x1fea107c20f0fb5 0xf0a1e0c8070366)))))) (q (q (q (q (q (w 0xe721f6c29f06fa 0x2f40c947fb866e 0x21d6060823490db 0xae23dec0d30f79) (w 0xe7c1cc88798582 0x223e1b084ee9117 0x7fa1f6c84507d9 0xe720ffc191031e)) (q (w 0xdd615881b706ea 0x55a2b5c56b08f1 0xabc23140d381a6 0x229608881589123) (w 0xec2454c0db02b5 0x20cc21548ad8356 0xc1c200442b900e 0x17f2419c51d0a36))) (q (q (w 0x1a0439948b1840e 0xe72459c4490896 0x2282161c2cd0586 0x14f402e48a1890a) (w 0x7ac02c48b78a56 0xac43c48b983be 0xec243cc39f0732 0x118a45dc8ad0052)) (q (w 0xfb245ec0290056 0x1ed41cf83990552 0x22fe154839c87db 0xcf2460c3ab0731) (w 0x34436d48c38446 0xd7443448c581ae 0x12a428f48c7853e 0x232e0f6800e9193)))) (q (q (q (w 0x14a629485610341 0xbfe24582ff0921 0x233603b80810bed 0x233433180730c01) (w 0x233e19984d0919b 0x234619788430851 0x1b0433180e90c89 0x19cc074865291a7)) (q (w 0xf7c21248d58d9e 0x12c424e848a91af 0x236e197831091b3 0x1ce400780090b09) (w 0x237e106800891bb 0x72a470c20d0d21 0x19fa471c1f903b6 0x2396364800f0012))) (q (q (w 0x240c8818f03f1 0x204a473c19d001e 0x204e0fd81f9009a 0x173a472c01311c9) (w 0x4c47345cf8836 0xef41bb836a91cf 0x24007857e91d3 0x163418848eb8cda)) (q (w 0x163619982d9100e 0x23ae336801311d5 0x23b628d838309f5 0x1bac27e48ef8a3e) (w 0x12dc0fc48f189d2 0x23d612082b691e7 0x97c25088ed08d5 0x1ff63fe84fa88d7))))) (q (q (q (q (w 0x72418384b70959 0x1e163c2851d0a36 0x77c25684b70391 0x1e1414c83830a3e) (w 0x83e25b820e91db 0x1bf23fec7fd09f1 0x195a47bc331066a 0x21e247cc3d107a6)) (q (w 0xd8408e48fb850e 0x23fe0ec827291fb 0x7ea480c4590a45 0xe8c30a49038986) (w 0x241e1d18628920b 0x148a484c2c308dd 0x16ec0c6490b8982 0xb6418745338a66))) (q (q (w 0x243616c8310861f 0xfdc21b83050271 0x106408580d2860b 0x202401787fa81a7) (w 0x243e0d182349013 0x1eca01cc2cf0071 0x36c20c80830112 0xac3fd88fa8113)) (q (w 0x43c08987b30126 0x2446015815c8ff7 0x21b6436809902b9 0x36620c80d91221) (w 0xa4c14c836b1181 0x19241ef87209183 0xdf428e491191f2 0x564027824a9227)))) (q (q (q (w 0x12cc2204915821e 0xc1c25649178962 0x5fe278817e895b 0x101e1498295080d) (w 0x20aa3f0c9110fc1 0x12b428e4407880e 0xe8421a44ad8a36 0x5cc351482b8796)) (q (w 0xd2c14f49118746 0xb40fe434b868a 0x1002016c521004e 0xfec18083f107ce) (w 0xa641a849198706 0x77c0f281f886a3 0xcbc213491b8a42 0x247e1808400923b))) (q (q (w 0x246628d89190a3d 0x136426e84b308dd 0x248e02a81149243 0x11c2492c2d90769) (w 0x6cc23b4927859a 0x24ae1e886669253 0x24b616682c10bf1 0x15fc1b484130641)) (q (w 0xd9c27e863e8643 0xc0c24f88970642 0x19b414c82df0166 0x77c47542df887e) (w 0x12e4190c0b30922 0x4dc31d492f887e 0x12bc3ce81eb03d2 0x15fa498c6770926))))))))) (q (q (q (q (q (q (q (q (w 0x1bac49782e9044e 0xacc15382df053e 0x10fc3368661055e 0xace20883ec854f) (w 0x89c2bf82b50cc9 0x1c1b442df80ae 0xd942bf43ed856e 0xb841f6492f856a)) (q (w 0xd9c2bf42e1853e 0xb8414982ad114e 0xb7c27786eb125e 0x19b4330848300ae) (w 0xb7e153843f0972 0xdbc1b382eb0afd 0xd9e25088ea85c3 0xaa415682e1112e))) (q (q (w 0x122c153866d052a 0x10fc25c82df05fe 0x2f415982b6855b 0x11c205ec0070182) (w 0xad42f0887f11b2 0xbac1ae80bd0afe 0xa7c375848b054e 0x12e416f82ff055a)) (q (w 0x2f621f86610cda 0x23ac46c89310fa1 0xa7c37586e70916 0x198433684b905fe) (w 0x4c42738387087e 0x1402a82b706b6 0xa7c05e866705de 0xb5416f82ff055a)))) (q (q (q (w 0x10fc25c866d0cc2 0x10fc25c8321054e 0xa9e0e088ea817b 0x89c156c1a90afd) (w 0xf2c28f42b788c6 0x13bc1b2866485bf 0x10fc25c82a7056e 0x118c15382ad017a)) (q (w 0xa9e05e843f0972 0x10fc15383670915 0x81c3f342ad8972 0xba405585f7119a) (w 0x17e423282b70fde 0x124405e8463033e 0x10fc153848b0926 0x13a40d2865d0972))) (q (q (w 0xa5416482d109fa 0x2f42fc846308e2 0x12bc0f581e50ce6 0xa9c24582ad05fe) (w 0x23aa05ec4b9087e 0x10fc15380bd11b2 0xa9e25a84da817b 0x148a156c2c908e1)) (q (w 0xe8c31342b7896e 0x21d441342c98e0a 0x31411542e181a2 0x1b6a17fc4e305d3) (w 0x13c0fc43218f66 0xd9e25e852286bb 0x7f21b7c26311d5 0x85c475435d86ba))))) (q (q (q (q (w 0x19bc05e8674870f 0x43c085832087db 0x215a241c0db0ae6 0xcbc2144491865e) (w 0x110e1418442895f 0x10f22dbc2830b6d 0xa0405f443d83ca 0x17861c68834817f)) (q (w 0x1d422fcc0c311d1 0x36c462465d8822 0x15ce20c85728ea3 0x1ef23e8c4171169) (w 0x4c34847bd8832 0xdd620b83748d23 0x243a3f3c4bf1121 0xa042ff47ef81ba))) (q (q (w 0xbc63d282f08bff 0xf8241ac7d9112d 0x9c47d43e1800e 0xc76008831c90eb) (w 0x26e04d80050139 0x1224245805705dd 0x21fe2048882813b 0x102348c19d0d21)) (q (w 0x66c10740418972 0x120e20c8482841f 0xc7217ec4b905f9 0x1b24472431d8826) (w 0x9e013888c9107 0x45600280070229 0x21660ae800510b1 0x184a446c78d0849)))) (q (q (q (w 0x1912448c7010662 0x72a44bc5f50662 0x72e0fc835d03be 0xa6c453c44d0139) (w 0x1c141728712916b 0x113426b48c58c8e 0x69423748d98896 0x7a40fc84d7113a)) (q (w 0x1f6a237c4b703b6 0x11da472c4b7034a 0x14c40948e9892a 0x117412084709027) (w 0x19a40c185f691f7 0x1eda487c32f0666 0xccc37a47b7881a 0x4c0ff492f8c0e))) (q (q (w 0x8340ce88df001e 0x3c009858083ff 0x237e399820d11be 0x1a8a47ac8f508c5) (w 0x10643da4931892a 0x1b6e00586db0ea2 0x161a3a8c2d908f5 0xde41cc45878026)) (q (w 0x24d605d81169267 0x4fc251c2d90945 0xb461688036827f 0x247e26c84f7123d) (w 0x91c1db81bd022d 0x89447849378492 0x17062e0847a9273 0x24de112893709d5)))))) (q (q (q (q (q (w 0x200a49dc4a50a3d 0x1ff430e493d8816 0x77c123493f894a 0x237600988dc9283) (w 0x1bc0f649438e72 0x4c0ca406f8956 0x25162248009001e 0x45a4a3c013031d)) (q (w 0x252634a824b00aa 0x21ca4a5c36109cd 0x40c122487386c2 0x17e428e424584b6) (w 0xb04405494d8b96 0x202e1cc839f0f6a 0x9640df876f08d5 0x254602581ec929f))) (q (q (w 0x13ea4a9c333100d 0x1ad625688ef0d6a 0x11042db82b508c1 0x1ad40f288ee8b6f) (w 0x255e10385f692ab 0x5fe1d9817f0a21 0x1eea4acc0bd0ce1 0x11fc0e447bb897e)) (q (w 0x201223fc1df0982 0x186a02bc05300ae 0x24317800f0026 0x242d9461b8c5e) (w 0x18be39a8013001e 0x201600980090321 0x1bca4adc94511e1 0x1a124aec411082e)))) (q (q (q (w 0x1bdc009800f0012 0xb64421842292bf 0x3a4324442380ee 0x25860a187771087) (w 0x15ae0d9856b0ef1 0x8ec0d980e90ca1 0x25842a687990472 0x15e60d9857892c7)) (q (w 0x17f436083d30845 0x1b3432086c70d8a 0x1bd416c87148847 0x210e07a884292cb) (w 0x91a4b3c2d90bd1 0x2364473496984ba 0x1a3c1e9868c92d7 0x3c00980090b4e))) (q (q (w 0x4c004868e92db 0x5bc2f9468f801e 0x3d431d496f82e2 0x5a4303497181da) (w 0x1dcc3bb497382ce 0x3c00b497583e6 0x1a3e392868e802f 0x3c00980090b01)) (q (w 0x1e3c18849778e66 0x1cc4ba478f83e6 0x1b04198842292f3 0x19042fe8171083e) (w 0x6cc0b5897882e3 0x25ee259845c8847 0xf0a1a0c341054d 0x10441b088451016))))) (q (q (q (q (w 0xafc163865c92fb 0x24740408764858f 0x26060bc827292ff 0x13f24c1c1bf0edd) (w 0x1ac1ff498586fe 0x1bd2035c133025e 0x1244654133882e 0x125449448cb809e)) (q (w 0x26261088272930f 0x262e123822f03f1 0xa0c14082911069 0x9640de876e931b) (w 0x264610a8272931f 0x246a35dc6bb0769 0x67c47d4993834a 0x12e43dc81af03e2))) (q (q (w 0x1cc0a14995887e 0x25e24ccc0f5132f 0xf6c2af499b8366 0x13d4299499d87ba) (w 0x7cc00e81a089eb 0x1414210499f83e2 0x26764ce850c8a0b 0x14b6296855b133d)) (q (w 0x23d2264c4c908ed 0xf7c32348f5917a 0x268e04081429343 0x2fa410c0fd1041) (w 0x140428840bf85ce 0x2696078852485cf 0xda24d3c0e90c8d 0x20ea1b4c4ef0dd6)))) (q (q (q (w 0x1f1c0bf483b835e 0x98c2a9417f8bce 0x26ae3f9826a9353 0x2c400d82bd0b05) (w 0x144417b803d06e6 0x50c0a08425084e 0x1e342f28127024a 0x15ec2ba85470a6e)) (q (w 0x95c07483df0476 0x147c44e83fa8037 0x78c097403d894a 0x4962cf83488163) (w 0x1d5a15ec7c710a1 0x16c0f642f787a6 0xdce1c0813880b7 0x15e22a3c2650aa5))) (q (q (w 0x124c494458385b2 0x2be05784dc90a3 0x180a1a0c21b0681 0x3bc4d249ad82fa) (w 0x26be16c8892934b 0x26c60ec81e50919 0xb1211cc1b30471 0x239447949b38196)) (q (w 0x26de1e5851c936b 0x67c0aa80e71029 0x6cc3bc81f100e2 0x13320aac5710a72) (w 0x2043bb481589fe 0x1fd616c87f49373 0x6cc3bc85770479 0xf4441e89988aef))))))) (q (q (q (q (q (q (w 0xfc0eb88b69377 0x144c06680cf05f2 0x179c42d8127047a 0x16ac2aa85490a72) (w 0xfe07482570b6a 0x49e4d489910aa5 0x75e2a985471321 0xd7a17cc7650851)) (q (w 0x63c11a41c38386 0x6740098009001e 0x1dcc0fb435f8d22 0x77c1254773828a) (w 0x1d324dec1e9116f 0xcbc30749bf866a 0x21c247bc8f70c02 0x3ac41f487181ce))) (q (q (w 0x4b40948248907f 0xf4419886f29383 0x20124e1c4250852 0x146a402c19d001e) (w 0x3c08b49c5889a 0x97c4a049c78026 0x20fe1e9883e9283 0x272612387b10391)) (q (w 0xee628f83b90491 0x24ea45bc25f116d 0x22dc47749cb84be 0x1ebc1248691044a) (w 0x273620087a6916f 0x18124e7c29b053a 0x19da4e8c61307a2 0x13408b492b9256)))) (q (q (q (w 0x3ac38e49d38156 0x155435649d58ca6 0xf4c09246ad8496 0x1c743a280810286) (w 0x2756329867313aa 0xd1e26c83470801 0x4961e981251099 0x271e40289c70499)) (q (w 0x12944e58383068d 0x86610c85210c3a 0x17c21a3c3cb084d 0x155442649d781ce) (w 0x91c4a0880493b3 0x1400381169283 0x271e34889c693b7 0x5a4eec88d0add))) (q (q (w 0x195200bc0090026 0x1c08f49df87be 0xff446449e1800a 0xb6432848c984d2) (w 0x148447a49e38c8a 0x20de290883691eb 0x110408581a90331 0x23c412487b11392)) (q (w 0x2726112898d1046 0x279637d84950df9 0x3c00480130b4d 0x3c00485868b4f) (w 0x1d241e8871a8b0f 0x27a607c852e93cf 0x27a23ebc2a10fad 0x6cc29349e981ee))))) (q (q (q (q (w 0xd261e983488a4f 0x17060d985c11125 0x20124f5c4010a3d 0x249433849ed83b2) (w 0x27c6132893e93df 0x92412682591009 0x27ce0748142849b 0x27642d249f582ca)) (q (w 0x8fa4ecc34902ca 0x3ac21849f78a72 0x4c1b449f985b2 0x266430649fb8d22) (w 0x18024fec6cd0ce2 0x27d24ffc6631332 0x1bec33886510102 0x5944b049f58d9a))) (q (q (w 0x1bcc33386490102 0x9944a24a018d8a 0xf4c3c8884c9407 0x1ebc4a083b8940b) (w 0x255e4ab86728773 0x15c42aa81f50286 0x28263488368940f 0x27ee20a841913f5)) (q (w 0x1d12505c84d1401 0x19da506c6cf0366 0x27ea507c6d30eee 0x1a444ad49fb928a) (w 0x284e20885529423 0x1dc1e04a15938e 0x285e37a8607125e 0x197a1a3c3470a3d)))) (q (q (q (w 0x19ca50cc6c10102 0x286e32f86770782 0x1c62458c8b10d9d 0x81c3004a1d8822) (w 0x282c3204a1f8dfa 0x2012510c9611417 0x25142908837116a 0x17f407485f4906f)) (q (w 0x1b0a45ac8d5040e 0x27f438d49a7934e 0x105c20d866493fb 0x26ee0b589ba9447) (w 0x28963d789cb0d21 0x18a430f89b90c2d 0x1fd44af4a278c4a 0x126c252862f1106))) (q (q (w 0x75a514c51f0926 0x12942a94a2b82fa 0xf2c387851f145b 0x1b0a3bac4250eea) (w 0x15543bb814313ae 0x180c03987750b6a 0x99c38887031456 0x28223bac41f0592)) (q (w 0x1a324ebc013128a 0x2826009800f0012 0x105c20987750c4d 0x186a3bac4170cca) (w 0x5ac0b485f3042a 0x57c13986651457 0x1dd620b82670eea 0x28be323883f0e05)))))) (q (q (q (q (q (w 0xa241b8805d0245 0xc29e859906ae 0x1cc001c0790a56 0x16d42aa8549109a) (w 0xf4c0e7842510c6 0x154c06680cf01d6 0x191c38186870db2 0x107c1648a2f0c4e)) (q (w 0x19942098775082e 0x59430a405d882e 0x5bc31d412382d2 0x1740b2c1230c2e) (w 0x1cdc2c3405d8eea 0xcbc07488568513 0x18d4312861f0102 0x269c4d143718c2a))) (q (q (w 0x1c4229ec6f10a57 0x16661dc8587844a 0xcbc28f84a50e1d 0x16a421284290796) (w 0x16644d381430eb2 0x151c37885530102 0x166620f841d0592 0x10ec28384c903e1)) (q (w 0x67c2b885bd0bba 0xd5427781af09e2 0x208c2da85a90b5a 0x218c112876f126e) (w 0xf4c37f80cb084a 0x191437d895d107e 0x132620881ef0dfa 0x1324040849113a9)))) (q (q (q (w 0x8640c244918822 0xe8c312421990de 0xcbc50289068993 0x24143ae84c90102) (w 0x253c07382190922 0x10444e788b7138e 0xa10cc41f0b32 0x15542a4884d1332)) (q (w 0x33c21288630b6a 0x73c41f83d3019a 0x1914469895f12ba 0xe36086830daa) (w 0x155450082d913e9 0xcbc46884290b6a 0xcbc3b8449193aa 0x1d642d484250852))) (q (q (w 0xdc400180811442 0xc31245498822 0xf2c49d896c8007 0x28843ac85a9084a) (w 0x273c2a480030102 0x17ca2a4c41f0822 0x1d741d186330a32 0x281448e83270662)) (q (w 0x16a448383d30692 0x28842a687590f8e 0x152448284c90102 0x1664208841f0432) (w 0x16cc092868c8433 0x3c0048081106e 0x9944af85a70026 0x166420889cf0432))))) (q (q (q (q (w 0x2042484125883e 0x253c07389ee8433 0x14664758265116e 0x197c07683ed13dd) (w 0x10942d487930a32 0x1994208866707a6 0x18ec30b86630746 0x133a092c165024a)) (q (w 0x14d43878603040e 0x146647b84290b5e 0x14642a4c17d024d 0xb24133851f0926) (w 0xfbc28f8a2d083e 0x1466133841f083a 0x37437f82dd0df1 0x5f447b42dd8d0a))) (q (q (w 0x1a4451285998f46 0x10a41e5851f1282 0x50c3ac85a9084a 0x39c3d782dd0102) (w 0x99c45b8103020a 0x8c42e5839a85bb 0xa8428f851d1282 0xcbc48e83130796)) (q (w 0x4a443745b38f5e 0x2014123468d9396 0x1d7434687378d22 0x1d642c885a90b66) (w 0x132404081430aa2 0x22dc07382dd0742 0xb76133841f0f5e 0x109421483cb0b31)))) (q (q (q (w 0x16ce0be89908b33 0x16a42cc82170079 0x16cc46681430eb2 0x257c360895d01ea) (w 0x99c29086f70dae 0x17f44dc86048d1b 0x11a40c385288eeb 0x61e10384d103ea)) (q (w 0x14a636789b90e39 0x11c13b8775030e 0x50c18880cd019e 0x1f0429a8a27028a) (w 0x16a42d785710aaa 0x16cc2cc88f70b6a 0x2822023c08104ce 0x15544dc82778e2e))) (q (q (w 0xa2419784290b6a 0x1a3420880471106 0x85c3f640478a32 0x148446485b3094a) (w 0xf2c514459984ce 0x1d643fb85a9084a 0x220c13b87770a9a 0x1a3404080470b32)) (q (w 0x14642088267083e 0x1a361d18a26808f 0xf2c21783a30c65 0xc4448e82d505b2) (w 0x16cc2cc88f70eba 0x13241338521083e 0x1fb61d1861a885f 0x1d642c885a9085e)))))))) (q (q (q (q (q (q (q (w 0x241c040868d0aa2 0x104416e80470992 0xd1a023c1250a32 0x107c2cc81e511ee) (w 0xe8c2f942dd84ce 0x109421384c90662 0x57c5158272868f 0x11e0928267008e)) (q (w 0x19bc28d89590ff9 0x1a8c468849305b2 0x23342fb89570ce6 0x16cc2cc83a30cce) (w 0x99c33288eb0822 0x198c20f8617024a 0x854475442f808e 0x57c0b982730bee))) (q (q (w 0x11c30b842f0a33 0x11e02e812504ce 0x283426886af0e15 0x1dbc15082d51362) (w 0x146c3fe83130622 0x16cc2cc81e511ee 0x16a43e08521083e 0x67c13385af0a6a)) (q (w 0x8040f981af03ea 0x1762a985b50ae2 0x99c092c5b30c05 0x9cc02e80770aa6) (w 0x106c20c826702ea 0x12844ca870a885f 0x1c3c3868711040e 0x26c44c046a38c06)))) (q (q (q (w 0x1064290870d0d46 0xc4416c82d504ca 0x16d42b885a90f82 0x24fc48f851e8d47) (w 0x1484252861d042e 0x1a8c381461d84ca 0x1054217861d0832 0x8544c046a3883e)) (q (w 0x1a8c30e88f68d5f 0x10bc20d8415083e 0x154a217c2650d5e 0x1dc30146a38832) (w 0x99421786af106f 0x9ca217c4190d46 0x1abc20d817505ba 0x23dc21442dd84ca))) (q (q (w 0xb7420f82c90c3a 0x106420a82650d5e 0x106421785530836 0xb7620d84190de2) (w 0x10be348880512d1 0x20dc02e461d8f5e 0x189c0b9860280bb 0x23dc45787a290af)) (q (w 0x182400b48af843a 0x166430d8173002f 0x7bc164805d115e 0x57c1338273083e) (w 0x57c20d8419024e 0x16cc300405d85ba 0x174312895f02e6 0x17616e841b04ce))))) (q (q (q (q (w 0x25bc30a81730be9 0x186c0b785a6824f 0x182613286ae8b33 0x1744e781270b32) (w 0x11c16e8415083e 0x23344868670808f 0xc3447585b307da 0x1e5c0ef80b280bb)) (q (w 0xa8c01a80a28167 0x17f429d858b00be 0x16cc16b85250a62 0x33406780f3039e) (w 0x19f435e83110626 0x2040a281431106 0x1554090805d1372 0x16a43e085b50a82))) (q (q (w 0x23ac2d985f681e7 0x1dd42d9888285bb 0x3cc19882dd1372 0x3ce1d685b50aaa) (w 0x27441e885b30d3d 0xeb421484250662 0x3cc2aa8a268cfb 0xc3433e80f38b6a)) (q (w 0x266430146bd875a 0x22be4ff84171446 0x22de36184170d81 0x23264af84170aa5) (w 0x1c0448fc4170e25 0x1d642d4842507a2 0x22dc46485b3115e 0xeb407946bd8d7a)))) (q (q (q (w 0x22be1d1863881e7 0xd1a3f6c5b30fd9 0x22bc1e887ed01e6 0x1af416484170992) (w 0xfb44fa40f3883e 0x15544b889b9124a 0x1af62d487930b6a 0x24ee32f8a191415)) (q (w 0x24ec35e80030cc5 0x15541d6841f083a 0xfa001c4250b6a 0x1a1c36c86471332) (w 0x288c45b86270e26 0x107c3f0830d082e 0xc2da8555075a 0xeb420f87e1084a))) (q (q (w 0x1af42aa893a8007 0x1a3220ec3ad0b6a 0x95c28985ef0aaa 0x187a35ec905075a) (w 0xea43ae493f8746 0x109c48e8493064e 0x148420e86bd068e 0x24fc16484170992)) (q (w 0x107c3f088af083e 0x3cc1d4c003075a 0xd402f80a281e7 0x162c29d82a3050a) (w 0xcc43ea85250626 0x17e07780f1019e 0x16cc0a181450eea 0x1b7413b8081039e)))))) (q (q (q (q (q (w 0x484333868b0c52 0x1f042da85410aaa 0x17c30140a38b52 0x73c2d98143028a) (w 0x1a1c36c85530102 0x28c20886650c4e 0x16d42a085550242 0x1bc202fc5a90f82)) (q (w 0x16cc30240a392ba 0x4942a9412184ee 0x1b12090c1210822 0x10a402f86c30822) (w 0x3cc05181210662 0x104c20b870280bf 0x17e079805f024b 0x107c1648411120d))) (q (q (w 0x10442958664839f 0x1c4a142c0a31402 0x107c3f084111342 0x155409282848a4b) (w 0xa1629284250b6a 0xf7c380452b839e 0x17c142453b8c8a 0x185a02fc0f3039e)) (q (w 0x57c1398a2b0a32 0x224202fc05f01e7 0xa16214842507a2 0xcc430284110c05) (w 0x1a0c01f45198146 0x15544dc86450e02 0xf4445745418b6a 0x146421446bd868e)))) (q (q (q (w 0x1f5610d82888a33 0x1f52090c0a10241 0x48429247d5842a 0x4860e784250a32) (w 0x1c0228cc6bd0509 0x109447c83d10cfa 0x1a5416889d28cfb 0x26f40ef81eb13b6)) (q (w 0x167446c84d9138e 0x109c3ae87d5064e 0x1fb426488f9123a 0x4841d685190cfa) (w 0x48602f841f0a42 0x109438183d10e25 0x48420984170592 0x265c3324121883e))) (q (q (w 0x284c13b42d18c06 0x4240a186668b3b 0x104438f467d81ce 0x1a5612482250e22) (w 0x4842da85550cfa 0x1ce41af467d80be 0x25140a289390196 0x219c231435f91d6)) (q (w 0x148426c87db064e 0xc4416c873c8d7b 0x1bfc35e88f711f6 0x8bc11281d90886) (w 0x92412589bd079a 0xf360cd87c10a42 0x17dc331833100b9 0xd7c1e680e70286))))) (q (q (q (q (w 0x16a43e085550cfa 0x233402f81210b6a 0x39c0a1867480bb 0x16740ec876f0496) (w 0x12344f7467d84e6 0x1dbc4a481430dfe 0xf340f281d901ce 0x19f41d6835f11f2)) (q (w 0x233402e818504e6 0x1e4c2aa841f0a42 0x17c09085b50b52 0x257c040835e80bb) (w 0x16d42aa85b305ba 0x174050805f0242 0x50c04080a280bb 0x199c208866485bb))) (q (q (w 0x155434a80e705ba 0xb7602f81210b6a 0x39c12482250ca9 0x13f21afc143109a) (w 0x1bfc18a835706da 0x334298859b06aa 0x1b54264883f110e 0x191438086250d06)) (q (w 0xd7c040807900fa 0x6bc21d875080f3 0xfb43b789390ce2 0xb7403c86630cea) (w 0x16f43c9855500ba 0x17c09085b50b52 0x1e62c3824880bb 0x1c3203ec14301ce)))) (q (q (q (w 0xd04389870f02ee 0x208c22084f108a2 0x1f844c18939126e 0x5040658711083e) (w 0x180c2d9807901ce 0x288c464807d00e6 0x1741868413082e 0x16d42d585550bce)) (q (w 0x3cc02f81ef0242 0x9dc131852a80bb 0x17c4d4800280bf 0x20f44dc40038592) (w 0x257c1d1859d07a2 0xdbc34f861b1106 0xea4295405f84c6 0x105c001405f80be))) (q (q (w 0xe20f805f0826 0x17e4a289391285 0xe02e800304b2 0xdbc13181690c35) (w 0xe02e800302ca 0x195c38080811099 0x1e6197875c80bb 0x107c21284270992)) (q (w 0x5ac0b9861680fb 0x17dc0b485f281e7 0x1054381412181e6 0x85c2a941738832) (w 0x5d44d4817784e6 0x1c3216ec0030832 0x7944ca870f0856 0x15c413988f70402))))))) (q (q (q (q (q (q (w 0x27ec2da82630b66 0x1c24388870b00fa 0x5d40b9871307a2 0x106420f82c90836) (w 0x28420b9c00305ba 0xc9c46242dd8e12 0x114426b84db0926 0x1c2c36188f1046a)) (q (w 0x1c0c32d8646861b 0x1b0c389830d043e 0x14e42908273029e 0xb2438884250b6a) (w 0x106420f81730fc2 0xc360018415042e 0x1c0c32388490e19 0x1ee41a0c6c30e26))) (q (q (w 0x7a40ed87db06af 0x16d429c8521061a 0xb7410b819b084a 0xb240b987e10e22) (w 0xc20a8419083e 0x8940a68248861b 0xb74186825910de 0xb7600184190e22)) (q (w 0xc3637980770c09 0x1814186820703e9 0x8bc47d435f8e3a 0xd041b6c43f11e2) (w 0x106438885210e16 0x1f8403e85b50a72 0xc20d841502e6 0x27220b9c41f05ba)))) (q (q (q (w 0x9644c1824d02a6 0x89449c895b0892 0x10640f7871102e6 0x5bc32241538006) (w 0x284446e41738c4a 0x154c357885685bb 0xd5c38843a98832 0xc9c21085b50a72)) (q (w 0x76c3f084d90fb6 0x236416e826303d2 0x107c16484150a42 0x1c3a16ec3a90832) (w 0x15ec3c68421065e 0x1f8438587b90682 0x5cc3888357883e 0x154c13181e903b6))) (q (q (w 0xb241d4826d05ba 0x106c20c8415083e 0x92a16ec1530006 0x1abc0ec812701fe) (w 0x17e0af827300be 0x166430d816f0c99 0xb7402f825b04b2 0x144a001c1530006)) (q (w 0x68202fc70113ca 0xe1406440ff835a 0xb1209ac12f026a 0x25fa0a9c3d1107a) (w 0x11c00142dd8196 0x85410b88f68007 0x1961318064808f 0x1bca1c2c26304ed))))) (q (q (q (q (w 0xbe20a9c6c102a6 0x24c21d4c8cd11ee 0x27444f3871d040e 0x24e21e6c50907a2) (w 0x260a20ac523122e 0xc31e441b84b2 0x1ebc4f887368857 0xdfc1cc44db84ba)) (q (w 0x1c2c4a5836109fa 0x220422088f10462 0x1d8c03e452b9006 0xefc07383cb0282) (w 0x166622c839e8b0f 0x234a2c3c5870791 0x166e0a281410102 0x167614a837f10f5))) (q (q (w 0x81c4d489ad04e5 0x12541e088c50402 0x204442832f0e1a 0x1b0c378870b0e1e) (w 0xefa2d9c41f0e26 0x13ac24284fd0706 0x12141df467d91e2 0xaac1d5807b0fd6)) (q (w 0xe7c1cc888b022a 0x221433e823112fa 0xd843ec8523131a 0x13f41bf865c8cfb) (w 0xd8447884eb08a6 0x114c3f583aa8d07 0x8c41cf83990552 0x19f426286830d2b)))) (q (q (q (w 0x107c29185b306c2 0x13f2295c1ef0a56 0xe0c178459d8b3a 0x14aa2d9c4fd0532) (w 0xf02295c1690006 0x1cc19a867d840e 0xc3cf870a8d5f 0x197418d83be8d7b)) (q (w 0x20d41b087eb0dce 0xd84291879f0882 0xc740ca86a68dab 0x217c15787d101aa) (w 0x21ac36a431d850e 0x14ae001852b0d7a 0x247438688810e1d 0x1d643e385a9124a))) (q (q (w 0x3d41e889b90a9a 0x1c0c38986c30de2 0x24ec1628a008d7b 0x17a236ac5b50aaa) (w 0x9dc34f888307a2 0x1f8436a807c8bd3 0x7b413881388dab 0x1b5239bc26300c6)) (q (w 0x39c19546d5883e 0xf2c1388047025e 0x98c031873703da 0xcf40ca80cb0daa) (w 0x81c294473783de 0x15540fa85298eea 0x1be421485b50ae2 0x280239cc8cd11ee)))))) (q (q (q (q (w 0x15543c98a210cf2 0x1b5403e85b50b52 0x1aa33cc41f0fc2 0xe741d0873902fa) (w 0x37411a819f005e 0x11f4131873713c2 0x107c478895b090e 0x1ae06484b10006)) (q (w 0x241a39bc7330d21 0x1d642d484290a32 0x5f446688f70286 0x1d8e09b813901ce) (w 0x1d8c1ff83070901 0x98c20f80630382 0x7ac177848e8903 0x1e22177c1dd00da))) (q (q (w 0x23dc37c85a90756 0x5f403e8293119a 0x1d8c09783cb07fe 0x98c240811f05de) (w 0x1ac27282310e6e 0xd941ad80c90cf2 0x2214258841f06aa 0x14ac00186bd0a46)) (q (w 0x227c37c406b82d2 0x280208fc8cd11ee 0x16d42aa893b0a82 0x1f8433c807d04f2) (w 0x28410a80ab00d2 0xeac14c834f023e 0xa8415580250742 0x222c43c839f0732)))) (q (q (q (w 0x139c27589450462 0x22144c6806b0b3a 0x14ac35e841f0962 0x1a6001852302d2) (w 0x257c31782d90bd1 0x270c302406b84ee 0x16a421482851122 0x22e407381430eb2)) (q (w 0xa4c26e819305da 0xe2c1d5875f0062 0xc620f83a10072 0x274439089071385) (w 0x4da01cc3470a32 0xae4031829307fe 0x1b40f6411f8326 0xaac0e6829f094e))) (q (q (w 0x50c073811f000a 0xe7401c85b50aaa 0x5f4466809b0062 0x107c0f7826304e6) (w 0x2882018c2170336 0x2ac2da80710aaa 0x47e1d082cf084a 0x1f843ac85a910a9)) (w 0x12f883e 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14966071343),(4,15302230151),(7,15302230155),(9,15302230163),(11,11543904272),(13,20771215915279992755492794126762762269),(15,1425454),(17,7674746351356409421964),(18,1630345),(19,999917328870269063),(22,1004399485672153223),(24,2102857730416725011435773678310801152416089316136292029015459095212855893634693588482721392623647),(28,106394770266998495117058080),(30,5132046388762307026720897019256989),(31,480499473145944359174848778923432426545168),(32,76171292834334579537576138),(35,927838841628008529),(43,1094495120404078731),(45,8707709976289488486413),(46,5801393130689613225708247631265823),(47,940910601039015841510602686524),(50,96768634364049),(52,41875611074652622359122241676525166617),(53,41875428490876228158448547198469922838),(55,343044507442768502263795587876567878074506),(60,8855446015029403066447),(61,8412710713539151020189),(62,12987588805058301231136),(63,1053937981860438159),(68,968361340858146959),(74,4827763193918320733557128191672454),(77,927837191354318991),(78,71939794188743398680805580),(81,122609371660366),(87,72846488431829688939323532),(88,56826044448500371395133588),(89,8966189605742276329645),(90,12765561280203929632787),(91,34155069322960336895287313),(92,66498742345056558871912588),(94,1094503917570736158),(95,8080624277619236724887),(105,968376734960574611),(108,968383331963191431),(121,86867928424465),(125,999887088878067859),(127,161631497936902),(134,999919524538212499),(138,837756402579759239),(140,981886983952629915),(141,8412728724089973891266),(143,10948595788306740287909236130922947293031976010604611885072415),(144,86871083065377),(145,85768416796703),(146,14966972506),(147,85771571437601),(151,86749725698233280082739225),(152,1139544311555875029),(153,1008928926506680398),(154,6936696433977169428620),(159,2170443156859309796560849382588430),(169,36225641522068786905825204900550926358),(170,1072104436920664117441204715567),(178,86871888371745),(184,38884340952089902338810253204984905775),(185,927827291655487521),(187,132505513984160),(191,1032515441575152628765896966170),(195,500945824756572674360224058264561807081478),(196,10994520702001000833034),(198,2900067),(199,873790146729820294),(200,873792345753075846),(202,124804368777350),(203,14905419600110310195234),(204,873793445264703622),(206,1597612),(208,161630893957126),(213,126455515504774),(218,15973703895),(219,968389382498336903),(225,846779546028187787),(227,12323893258702270578760),(228,1053937981860438154),(229,71939831077705953421156518),(230,1053944579064422538),(231,122602056794201),(235,139102583521425),(240,12765628834750780817487),(255,1071982067519447182),(263,1085497268004839597),(268,21925134043912227204832056376882984567534688403487),(272,3689583029963033214994),(276,8965991420966902775942),(277,133053390676114),(284,11585037196439035723823),(288,1071983720075436198),(290,842270998262947987),(294,125356876382362),(297,1711436585125765173),(304,76473450479740094625972418),(315,14631141466),(317,125903880405126),(323,1040453574143393927),(324,16107536496),(325,123159866671303),(337,179225227747334),(338,1013428127551529110),(339,1085495067505451184),(342,16108036305),(345,69823878784448976383066262),(347,16175055023),(348,1035941177416278150),(350,1878117049264988186),(353,1049460773398061206),(354,10551947470165694996502),(355,1094495120404390089),(356,15034138713),(360,86446092020557442795700250),(366,373892047597671681192955740191),(367,139104060145757),(368,999890387480076435),(370,37782916796570231252451357),(371,1711436584052269116),(372,133055068455091),(376,70730351792736862400528588),(377,1053962173263995018),(378,13429788193594314203180),(379,12765583798204147130397),(380,29319698112917294823948302),(382,601710194387062244390360170690),(383,134704335896755),(386,68010268631032906560807060),(390,8043708236831480209423),(391,12322906976431257542726),(394,134156727763131),(398,4868367634158979540720166916210895),(399,8191291231262544814215),(400,999881590447358086),(401,127558852591791),(402,67103352950434546278785162),(404,8523395679932774531207),(405,29319845686869884500394006),(411,1089990971155439762),(412,72846267160992591470190726),(414,1035925782508257414),(416,777502515631912663149721124911),(417,596756016009306079611418329248),(419,12987435648586110173216),(420,104576031436796394391986205),(421,8412728724089973784721),(424,8265100726655300206736),(425,10737918001),(427,23021360655213631324491500802343372636629234212911),(430,1071953480082833547),(431,747788327321254800621033611302),(435,15772401839),(436,8966135553199758000274),(437,1089990970819895442),(438,9298253519816434213095),(439,103914453311518),(440,39881018510486674731412670649995616280),(441,66498926925102680015872140),(442,968391031765778567),(450,119859452289114),(451,132503030710302),(452,73752592532275843088703636),(466,1085495067505197165),(468,39881018441158405753972531368120541206),(472,1089973375546343570),(475,1053958323832209555),(476,9335056924423077978290),(480,309519165923712734181814820878),(482,8191345281055142830219),(486,39881586497180113748048260695958347808),(487,73148535482366097423524041),(496,1089998115900219527),(499,9335079443522806939842),(500,1040453574210543751),(501,16443654361),(502,15771877406),(504,9335079445721964413122),(509,9335079443521531822237),(513,1135030266232520860),(514,12987016787981636993041),(515,76170628670473784838586524),(522,1135040712935194811),(525,133606434889901),(526,480512933486175994477323145448552061591584),(529,264948488215770193770485899281),(533,132505043476527),(535,139103523266732),(536,34155069322960886986653713),(537,70126220951346122019496134),(542,130307833077937),(544,15705358563),(545,16242262243),(565,1139543762403811501),(566,16108036326),(567,1085471425857708205),(568,16108036296),(575,1076490618572988554),(577,968376734893326470),(584,21925134043912227204832056376882984567534688403470),(587,13429788191944845393964),(588,29319808829438021958082586),(593,10588913033502559690766),(597,1135039063399416012),(598,9335151511563211866284),(599,12987016787981637378080),(612,113256207949902),(617,76472970819351584162988192),(621,139104463233211),(633,1071983718195601507),(634,37783248851484801260388386),(636,16913441010),(637,16443654356),(638,16913440980),(641,4612194984565083414608),(642,940940819941187561208723243088),(658,1135029712113639517),(659,94904624852840169098043423),(660,47524769167413696349268834398075355167),(661,5111768925174865165966746159669273),(662,6125535304028468298201679662481442),(663,14942159955973048975366),(664,15089733908562725388294),(665,3689794699695275442210),(666,3481969),(667,3514655),(668,3547451),(669,9298086840441269624910),(670,708166387603483213567233359903),(671,3481873),(673,3449113),(674,3547417),(675,16980295869),(676,14362583185),(677,3023135),(681,1753260),(682,3547423),(683,14499591230488700059682),(684,13097638680886774136866),(685,3186983),(686,8523395679932774760598),(687,14942313105852063088706),(690,3350823),(691,3350827),(692,3023151),(693,32644945066125572801159182),(694,3481903),(696,3547439),(697,118208171557006),(698,3383611),(699,32340979549718945017839630),(700,32644945066126123295170586),(702,309519165923766777377276010522),(703,711649014735487006),(704,126453636219014),(705,267427390608980069483643527194),(706,133050705985670),(707,39881343110760700271442995357210107926),(708,102815478497427),(710,309519165923762284772831928334),(711,1139539913106366621),(712,3481935),(713,3514703),(715,98832305488410670100766730),(716,72241841117653475872006294),(717,5801279234161443803717103689916438),(718,623995834992785245821373890754),(719,2842911),(721,309519165923820841466545766479),(723,125355869569052),(728,72544330867513709645332678),(729,76171366594282128980721870),(731,70730720759141332610760839),(734,3383659),(735,139100771664026),(736,264948790484262715057731133471),(741,16443400371),(743,932333094467453063),(745,8855491124152126521518),(746,16443482301),(747,66497856851808571939332244),(749,68917073721256414755258518),(750,3449209),(751,3579064710499651502097),(752,119861331779735),(753,126457998590099),(755,3416445),(760,133603280773274),(764,133055739748507),(765,111225787599529900205940815),(767,69823509818040105039192202),(772,139099832049809),(781,1409048),(782,139100838912172),(791,15704883306),(798,16175055055),(799,9003105606939157643476),(801,134156726722611),(813,11585118278274758623261),(814,1094495120471548102),(829,10551893412126692425745),(830,309519165923712734181747466254),(831,837749804301860922),(832,1044962122311327951),(833,76171292829828780081733810),(834,927821796849270862),(836,14315123807345938333762),(838,5801308950768048777619665748090912),(839,15033794656),(840,15302287532),(842,601711100933821478124727713971),(843,8892402621749313249456),(844,539798683541831705747122258066),(846,1139544861915447469),(847,16912842876),(848,1040449725315375251),(849,14966685855),(850,8265136760399987286172),(851,72544330867513709645471942),(852,15973671119),(854,130873156791321913907732494),(855,309519165923789295375412879377),(856,1094496769738989715),(858,9335142504363957125292),(859,34155991763778151360233489),(860,73449401725068866288173190),(861,27808651491857247890653210),(862,41875185101963402927975502433975795743),(874,2810220602312744138837188062570169690421977110),(877,107213055213706),(883,133605831188693),(885,133605831123122),(887,24181431311140196295327758),(923,15436505260),(924,21925089442421830143585769678668980409331362299935),(925,15973753047),(936,13355924648408021327914),(937,8264925050529462878257),(938,1860037229746405402),(939,12765561280206010277917),(940,3383583),(941,15436873817),(942,131956428636249),(943,123159866671313),(944,29319845722925073020010510),(945,188590712232921113955843266741523972001960190969905183),(946,1589788262728384526),(947,1080990364070584401),(948,8966117539901095993546),(949,1860030631871299598),(950,24181431311140196295327761),(951,133603280773290),(952,8855419025868775497821),(953,14206428078128464511811598),(955,10551947470165694996494),(956,11142315338119512449038),(957,747772005199160331514836926478),(958,1657386792527454249),(959,999917328803635350),(960,8523395679932774670486),(961,1364608281359892494),(962,76473561178222231981219978),(963,123705729663118),(965,3121505),(966,3514721),(967,24181431311148993462222862),(968,1292586425543950368),(969,3383643),(970,2892123),(971,8966189605742276329642),(972,3416379),(973,2580767),(974,4612172457219889520669),(975,15503966415),(976,1040449725382910154),(977,139102986281120),(978,122060556427459),(979,16980418780),(980,103365838479520),(981,139099966382240),(982,127005539819670),(983,16980418748),(984,103366643826827),(985,8191322725120096682118),(986,122060220686486),(987,15101190319),(989,15503990991),(990,986406526632845459),(991,1085498367583576206),(992,3383631),(993,2892111),(994,1071952929722867854),(995,3416411),(996,14020088505352482938909),(997,24181431293125797785845777),(998,132503769030816),(999,139104395567264),(1000,1040450275608510671),(1001,130857387450534),(1003,1914139248408780814),(1004,16309330130),(1005,8892402629997127041200),(1006,1035930179481075739),(1007,1085498366644265136),(1008,1135030266030686301),(1009,1071985917487980717),(1010,94905289007684416478355482),(1011,1040455773166624934),(1012,64987400504012844940984455),(1013,133605831155925),(1015,118209446797447),(1016,3481963),(1017,1071960626908471438),(1018,109411771653779054783848495),(1019,3416427),(1020,139102986403949),(1021,4908892834447809554164738505719951),(1022,134706416681148),(1023,65591900464948588764602508),(1024,14020088508102268911676),(1025,16175128798),(1026,15302230187),(1027,13577366650333239574576),(1028,599230082440861446846909923463),(1029,68916963067816319242567830),(1030,72846562344936464721772744),(1031,1103501219409182857),(1032,8412728726839155589314),(1033,71938244396500787288752267),(1034,1657388991886753840),(1035,564568668182809483055478620310),(1036,8486502168691920330899),(1037,95118494507153),(1038,68010268680587349425651862),(1039,8191075032088662122631),(1040,8191075032089131884683),(1041,133603213492374),(1042,1013431976446238880),(1043,999887088878043283),(1044,73450656274819160408129730),(1045,1013431972687224921),(1046,1139540463130976456),(1047,981902376980406299),(1048,123705729695894),(1049,76473561110659443088392348),(1050,1135040711928479954),(1051,963849490396471311),(1052,8154384215269987958920),(1053,1071952928313557035),(1055,29319808829410534100279318),(1056,36890519250730488161581304996241334294),(1057,981870484633411611),(1058,999919527894032538),(1059,133605831098555),(1060,94905289007702009469853725),(1061,104576695564619044209549341),(1062,10551947455322220896270),(1063,13356005721448725102666),(1064,13356510121307851415599),(1065,72846525415409622799892653),(1067,117657408643105),(1068,549711270762782792877912211591),(1069,10551803340134145040406),(1070,702640708921843736),(1071,1040449725517127830),(1072,132503768924305),(1073,29319845736440270149648410),(1074,134156727894203),(1076,626466576841461225469494444186),(1077,15772401871),(1078,36890255539784608810526375036708798598),(1079,132503701921952),(1080,1589855882760675350),(1081,8966117539351138852999),(1082,8191322758109472088199),(1083,34156139369260889183813712),(1084,69521425950599287017750671),(1085,569519521424225367597751271618),(1086,11678351406),(1087,1058469622188753101),(1088,16175161566),(1089,12483657786),(1090,15772475614),(1091,12765709898993713274909),(1092,1711436585126142044),(1093,69521425950599287017750662),(1094,1932097572630626336),(1095,1094498968963571890),(1096,9298086833846011830353),(1097,12765561280205473407007),(1098,67708037221178443036164294),(1099,7600761199081552486428),(1100,240188175867049786649616834577),(1101,8966203116541158547657),(1102,1085498367919333552),(1104,591806371546135859858295660754),(1105,72846488553456570256195784),(1106,8191340745017036750987),(1107,71939757268233653497479372),(1108,999917325514956942),(1109,139104060407995),(1110,73148498426724169733521542),(1111,138546787393625),(1112,8855274904080005603375),(1113,15369691343),(1114,4868238866329340970683740094455835),(1115,122608029384762),(1116,8744666513181148037259),(1117,73148498426724169733521551),(1118,1071983720074961031),(1119,8523395679932774949014),(1120,599230687051358743942025887890),(1121,8486344542704291176582),(1123,5132051337499928370875327552438426),(1124,14966685774),(1125,8707890126871854178443),(1126,927828394320977935),(1127,13577312602188029493265),(1128,34155733468823776722681870),(1129,7600896314770914394139),(1130,8855274911783164182555),(1131,12987070831177165439005),(1132,132507124932784),(1133,12322934001327489499150),(1135,15436488879),(1136,8412589094357435801746),(1137,589330187833995492820373520522),(1138,8892393618396201476263),(1139,1071982067452338348),(1140,13356005721448725102634),(1141,11544018974),(1142,76473376688251951876759690),(1143,139104463192252),(1144,138554774405298),(1145,1085464278964977830),(1146,69823805015486530030190735),(1147,1080977169931051089),(1149,1080994767956623526),(1150,601703846640862854327546560650),(1151,103365704245408),(1152,127008492806311),(1153,932341891634380942),(1154,85768417255452),(1155,119853277724761),(1156,1049465171914449046),(1157,15503966383),(1158,12322906976431257542670),(1159,5940563222603443593246),(1160,4169450602747650056209),(1161,1139544860707692732),(1162,8191201148272062488715),(1163,16175194339),(1164,76473265980763713637466300),(1165,1067475718978773158),(1166,12987016787981905813536),(1167,138553432072316),(1168,1085497266528649392),(1169,7490215850328657715346),(1170,12765628834750780792858),(1171,16108036313),(1172,13355929156955920621615),(1173,9298140884736309698590),(1174,1094503917571219657),(1175,8265069165717538734161),(1177,9039904513996642492566),(1178,8043492070650799120522),(1180,138554774405307),(1181,47524322924691855586526018585160441888),(1182,132506655138007),(1183,102261091672122),(1185,1982636),(1186,1859756),(1187,8412589090508473712774),(1189,1099011914909573335),(1190,9335142488417951441051),(1191,139103993028781),(1192,71333560125763489681858699),(1193,111225787599529898527817745),(1194,9335142504363957125297),(1195,8855148803289835233310),(1197,138554774012076),(1199,13825835086),(1200,86446239585456102966550542),(1201,38884340828257813667862648739894386702),(1202,8265123242997524987979),(1203,264946977058585753522872246294),(1204,139100771729578),(1205,1085498363892588716),(1206,8412724223786397958237),(1208,711654509138894875),(1209,1008885483583037465),(1210,225322920576877649162462814222),(1211,1884332),(1212,225322920576877649162462814225),(1213,1085495069049110694),(1214,8966144560948835467414),(1215,279803768724178316658479456278),(1217,1094503914685292717),(1218,16913440985),(1219,109412398870107956040917039),(1220,103365838373009),(1221,8781496958631842013354),(1222,16913424579),(1223,133603213549707),(1224,103365704155281),(1225,1067480120246526125),(1227,10551749296938616569873),(1228,86441553675605619815735313),(1229,264946673646399610962649014289),(1230,8215316761691995404733564278341698),(1231,11143157505202449629224),(1234,117570471193471488694116358),(1235,963872585307906075),(1237,76171108137183319652794510),(1239,104576031414278396255363103),(1241,10552217703737335218207),(1242,8892393618396201476266),(1243,139104597016669),(1244,86441553765684210439553055),(1245,309514329630174494103362068497),(1247,9298239945236414078993),(1248,995398333932773533),(1250,139104597352636),(1254,76473007708337231801974940),(1255,1139536614840287388),(1256,9298140877039728304144),(1259,1094500068408082604),(1260,32342344752912628957028366),(1261,981871590655615111),(1262,1364644019581943840),(1263,1089956880120029277),(1264,981886983952621703),(1265,8634004053787322966044),(1266,8855491110951476633678),(1268,122407096840672632358789126),(1269,626468994766882928522834706588),(1270,15302271147),(1272,139104463233197),(1273,10551803340134145040398),(1275,1950091077600231450),(1276,279806791001833856837592784913),(1277,1094500068743282847),(1278,5801348568476083368658189708288032),(1279,5801279225698446264863704062746656),(1280,5801308950768048777652101878333487),(1281,16980402365),(1283,8782877617357913024862267493269518),(1286,8855491099955487432747),(1287,708177871660773671217211375630),(1288,138554774421676),(1290,8412719703144340373660),(1291,37222562414920511100912505753277169711),(1292,7600896314764337471503),(1293,41875550106091177529371455989481717774),(1294,126458804232282),(1295,8855364976073895190575)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1305683,get4 s1305683 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1305683 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x24ec50080f510c5 0x107c3f0812f0d1a 0xe8c431419382d2 0x20e2142c3d101ea) (w 0x5141d48071042a 0x16d401b85550d1a 0xf2c1ff807d0526 0x3740cc80630ec6)) (q (w 0x115413182350196 0x263420f88f112b6 0x220a155c0c90966 0x5a413b869f050a) (w 0xbb65078720850b 0x2c613182710161 0x7cc177c313143d 0x7b422f81af0542))) (q (q (w 0xffc149830708e2 0x2334131841f0ec6 0x1f042da857111ee 0x117a1a7c0390b52) (w 0xa7c2ff82c38586 0x1b60cd806d00c6 0xd3c0a180e70161 0x1f42da8555119a)) (q (w 0x2c613187630796 0x2c410a817d0045 0x1d8c1ff83010526 0x8c4142826300da) (w 0x32415584e5045e 0x2634291841f0966 0xd540c9835b06ca 0x14ac00181690d7a)))) (q (q (q (w 0x324484803080db 0x23c411782310e6e 0x64c03684c50882 0x148c1aa836506b6) (w 0x5a435e8069131a 0xc60f780030a56 0x114c27e837f072d 0x107c34a88f109d6)) (q (w 0x14ac0b486bd0a46 0x21ea036c0310006 0x110441a82950fd6 0x1a44c6803100da) (w 0xc0b4852b0d7a 0x23343b280388063 0x1c04264815280d3 0x23dc17781f480db))) (q (q (w 0x19409740b1919a 0x1ac10a8081028a 0x1960b4806900da 0x287a034c37f09d9) (w 0x15c42aa81f50a52 0x1ae46680390b6a 0x10944e883cd137d 0x149c306406d8852)) (q (w 0x51403986050bfa 0x1b42da85550a72 0x252097c1690746 0x1d9c2144095855a) (w 0x64e353839c82a7 0xc4155c0030f3d 0xd3e22088f085df 0x4da1bfc30107fd))))) (q (q (q (q (w 0x206a031c26300c6 0xbbc1a7438b82fa 0xc4001886b0462 0xfc1c5864685df) (w 0xf444dd84250c06 0x1b6436185530592 0x107c38187130d0e 0x10ac01843cd82d2)) (q (w 0x1c7410386048903 0x8fc09e80f503e6 0x1b209ec5710a72 0x6cc09e44a78746) (w 0x15544fe813d8d96 0x87c09784a70b6a 0x1104295816911e2 0xa141aa87d8825f))) (q (q (w 0xb3c1ce42858d22 0xe72012c037004a 0xc5c19f833b1052 0x18405543178f6a) (w 0x21e3d98025010e 0xe743f482cf0755 0x21c15883750116 0xa140cd8215062e)) (q (w 0xd3c113822f0a46 0x12043cf8441025e 0x107c43582ef079a 0xc6018852b0006) (w 0x1cc30280f50bf9 0x256a043c1450282 0x12ba045c2250836 0x16a4378870f0592)))) (q (q (q (w 0x5040ca875901ba 0x263c12480e70176 0x1054478894504b2 0x4be112841f0196) (w 0x24e4142c4550881 0x1e7c22042cf9046 0x148c167812f11e2 0x652097c2250116)) (q (w 0xc2177c0d501ba 0xc60b48003025e 0xb8e42282e31081 0xc5e0b483a30751) (w 0x18417583c50155 0xf2c19387a50332 0x38c03e84290066 0x153c3ac85430b52))) (q (q (w 0x250c10a838b0b36 0xe2c36a42eb82d2 0xc5c1d1894305d6 0x22040b485230976) (w 0xc38880d501ba 0x1d3a175c0cb0062 0xc401431793be 0xcfe197874a8677)) (q (w 0xdd603e84290a76 0xf162cd87590b52 0x1c4415780950d01 0x136204ac4bf03de) (w 0x85c193838910a6 0x3844a18429018e 0x18a1c4c4f90196 0x225c3d28199020e)))))) (q (q (q (q (q (w 0x10a4063889107be 0xf2c1d180e11286 0x1d642a185a9068e 0x35406e81450a9e) (w 0xc3888065119a 0xc417580cb02d2 0x514039861080cb 0xc31e806481c3)) (q (w 0x10941e5838880cb 0x153c3ac85430b52 0x5a44a1838b0b36 0x118c22583a30196) (w 0x25ec25987d30482 0x18f438887410886 0xc4175800300ca 0x16a40a940658466))) (q (q (w 0x25407081078eb2 0x1c4406e83a30752 0x25622180cb02d2 0xf14070c38b1285) (w 0x1d02120c1690746 0x25438882410fce 0xbac221823300ca 0x19606580310006)) (q (w 0x25636089ff0de5 0xc4120c33b0e81 0x1f04189809485d7 0xe42da85a90aaa) (w 0x1d021c4c8cd11ee 0xc400183c5910a 0x14c42c582a2879b 0x120604088d08547)))) (q (q (q (w 0xec411a80c50565 0x9d40c386108567 0x7dc0588a0d008a 0x250c0cd82b3033e) (w 0x1f0429a814301ce 0x16a42d785710aaa 0x10a406680cf0b6a 0xe8c46688f70752)) (q (w 0x19417583cd0e22 0xaca022c1690062 0x2c61d882350182 0x1d3c32a83df007d) (w 0x5a437686d10d36 0xfc1d18374807f 0x5a405089430716 0xe7a01fc2eb0062))) (q (q (w 0xa841d88235018a 0x1140358389033e 0x1940018711007e 0xfe17581690062) (w 0x11615788b30325 0x110c001803f097e 0x19417583cd0e22 0xc43a0403f8062)) (q (w 0x6cc3a4403f807e 0x2fc3d040658da6 0x16c415687d1079e 0xabc45986810d4e) (w 0x6a4190406b91f6 0xbc45640a18762 0xbe205fc5e30762 0x1c3c3788081065e))))) (q (q (q (q (w 0x9244388374830f 0x8c44a182590716 0xbac0b480cb0752 0x117a0c9c031007e) (w 0xad41948275924e 0x88c11781bd0642 0x39c0dec2490496 0x16d42aa82b38286)) (q (w 0xc46688f70852 0xbe612c87110886 0x155437f80810565 0xbe41c583750b6a) (w 0x64c388894304b2 0xfc00188850886 0x1e7c17581690062 0xc601887410006))) (q (q (w 0xc201fc33f0dfd 0xb7c43140318746 0x3c07a8265094a 0x113c36585810e32) (w 0x13bc274888f06aa 0x1c2c06e80d50462 0xc29189170966 0x13743bf89188327)) (q (w 0xcf2159c4a5042e 0xaca16fc6910012 0x24243da82df04ca 0x1002159c5230966) (w 0x1e9c4a5851b04ce 0xacc227829b089a 0x7bc0c9870b0262 0x148c48b84b3083e)))) (q (q (q (w 0xef44ed41938006 0x129445582eb8252 0x14c0c881c910de 0x25a412482810bc6) (w 0x64c112825d108e 0x7bc29184b3122e 0x251a0c9c0031102 0xbe6007819d0012)) (q (w 0x5a401881930481 0xb6424041938746 0x203c16380aa867f 0x18402a8051118e) (w 0xb8c1cb84eb042a 0x114c17789450b0e 0x223c1b082830892 0xb8e065879f0a46))) (q (q (w 0x147c36088510df5 0x10a41e58771065e 0x1d643fb85a9084a 0x25141c5859b0a9a) (w 0x1bca1bac3a90876 0x5040408a1901ea 0x11942194389828a 0x13c41c683930a0e)) (q (w 0x22141ba851d09de 0x10941e5854f0bba 0x32c1c487590b52 0x99c132896c86eb) (w 0xf2c3d38375077b 0xe243ac85a9084a 0x8c40c383a905c6 0xc3cf841f0196))))))) (q (q (q (q (q (q (w 0x7dc07f81f285c7 0x16d429785710ac6 0xcbc240842905b6 0x33406781b30102) (w 0x61c361870d0de2 0x5a434386d90e1e 0x114c09883aa819b 0x3fe1cc839f0582)) (q (w 0x18c2da80e7140d 0x23dc0c288cd0852 0xf4c32242db883e 0x47c03884910de6) (w 0x7ac16d838b0156 0x9943d1851f04e2 0x27f448680948157 0x15c42aa87c106be))) (q (q (w 0x16d42d488f7119a 0xf2c20084250716 0x113c149800f0156 0x9427483ab0ebe) (w 0x6a422a818f0f02 0x1e7c4428235033e 0xd6c06483610f6a 0xc29180ff06ca)) (q (w 0x99c10c4025883e 0xb0a04ac4ad12be 0x146c183829f0552 0x2540cd82650a3a) (w 0x9411784e505fe 0x1ed407f835b06c2 0x22143cf82e3019a 0x148c0c98169083e)))) (q (q (q (w 0x21a012c0310006 0x20fc38c4087820e 0x12142c340958c9e 0x147a055c361111e) (w 0x147a08fca0308fa 0xb4c14f849f077a 0x1bac140838d0726 0xc9c3d3811f09de)) (q (w 0x109421480330796 0x1d642a185a901c6 0x61c05583890a9e 0x5a420f81ef098a) (w 0x1602019c46d0196 0xe2c04a40ab801e 0x37444780870156 0x13a42f1844f0e16))) (q (q (w 0xcc435844109de 0x5a40f780cb0462 0xc400185230326 0x99434e4033804a) (w 0xe64145839e812b 0xa4c179831e8157 0xac419283ab0ebe 0xf9c2c740e3800a)) (q (w 0x25f416f82c1022a 0x1f644458399073e 0x27aa08ac7b506c2 0xb7c13284a10716) (w 0xc941d58293052e 0x67c002802f0e72 0x1ed420f8235067a 0xc29184c5022a))))) (q (q (q (q (w 0xbfc04a411583de 0xcc1ad81150e6e 0xc29181ef098a 0x64c012870b0062) (w 0x1284416411582d2 0xe641cf82df0582 0x131438581150fb2 0x148c0c9841f03de)) (q (w 0xcc01280310006 0x8d4071833c822b 0x4f42da41eb8f6a 0x41c043842513fa) (w 0x12b428e838b0796 0x2732043c16904ce 0x20cc13286910536 0x7ac10f82ff010e))) (q (q (w 0x1c2c09880ab06c2 0xcc08a886b0882 0x64c20f81ef004a 0x961d180310006) (w 0x26da019c32f0dfd 0x1bfc4a1897f04ca 0x32c1ac84fb0e96 0x41e1c78274810f)) (q (w 0x1bdc342805510d1 0xe5c154874b0902 0x161c16a827f020e 0x148c25c8443010e) (w 0x21e0b480cb030e 0x1d642d480330851 0x8cc04383890e96 0xc0c380dd01aa)))) (q (q (q (w 0x940c9803102d2 0xce001879f0196 0x9dc144833f0c5d 0xc291408792be) (w 0x7dc2398928820f 0x16f424087470da2 0x1d2c37f80710ae2 0x109445c85b50b52)) (q (w 0xf2c2fc83bb0926 0x3c132851d0a36 0x67c3c083ab052e 0xd641d880a109f6) (w 0xc442841f06c6 0x116414e80b0822b 0x107c08a839f0156 0x3d436841158006))) (q (q (w 0x14741e5871f10c6 0xba411a878107d6 0x244a09ec26506aa 0x4f41cc80ab07d6) (w 0x41c08a808704ca 0x64c0b4841f019a 0xc0188885004a 0xce001879f0066)) (q (w 0x20448384a30d19 0xde417840878992 0x147428f84fb0952 0xce1d18032819b) (w 0x9601980250e81 0x13ea019c88d0af5 0x2aa083c3eb1266 0x1b5c0d4818f076e)))))) (q (q (q (q (q (w 0x32c04088230de2 0x16d42aa81410286 0x23b445583cb084a 0x107c0f7888508fe) (w 0x14c07380030a46 0x9743b782250492 0x131420d8804822b 0x4f612e876f0f5e)) (q (w 0x7bc09e83a30229 0x456001852302d2 0x22ac13982eb0321 0x76414085e30283) (w 0x11040e4884703be 0x14c08a886b097e 0x148c112876f0492 0x9740c9800303de))) (q (q (w 0x147208ac031004a 0x1c440c3c1071016 0x91c2df8231129a 0x1ad447784a903be) (w 0x63e442825d0f5e 0x11ac21742198006 0xc0f78523098a 0x64c10c825d0f5e)) (q (w 0x9608a8031004a 0x94001879f0e81 0xcec3374025822a 0x80c2ac4031804a) (w 0x201c129877d031a 0xfb43388495130e 0x16ac2de85350bce 0xcbc21485a90b5e)))) (q (q (q (w 0x19ac32c80310ce6 0x94331865f0cee 0x4561c588ea8063 0x59407985f7004a) (w 0xc61d180250062 0x95427a41938856 0x261c3be88010a1a 0x16ac2de85350bce)) (q (w 0x125421285a90b5e 0x12fc1b0831c8433 0x864495866504eb 0x196433680bd0ce2) (w 0x19bc33986770cd6 0x17da05ec3a30cea 0x2f40b280f3022a 0x197c00180310326))) (q (q (w 0x23343bd4031804a 0x107205ec1ef12ae 0x7b208ac66707a6 0x15c030843b10a2) (w 0x8c406a857f111e 0x4541b080ff050e 0x2f41c582150c76 0x16a433285710b7a)) (q (w 0x197c20f84290b6a 0xcbc44286710746 0x12cc33984bf0cc6 0x23ac13280030a46) (w 0x17da018c031004a 0xc40b280f30716 0x9433a802511d6 0x1992018c0250cde))))) (q (q (q (q (w 0x148c49c82cf05de 0x23ac4428675131e 0x15e01280310006 0x260c030c4411271) (w 0x96402b8675017b 0x15e018802511d6 0x223c1b082ef01fd 0x19943c989250cce)) (q (w 0xf2c0af84250b52 0x76407388ab04e6 0x263c3b7824908fe 0x19c412e841f044a) (w 0x1e7c3318523129e 0x30c0a040f38cea 0x211c12481d903be 0x974112898f0ede))) (q (q (w 0xe8c079866e822b 0x94018805711d6 0x1cc2bb40258006 0x2354329860f04ae) (w 0xc63a686cf0e8a 0xb4202bc1e50439 0x1e643f240f3934e 0x1abc2f941418a9a)) (q (w 0x187c31c86350c66 0xc40186308327 0xe2c0c941ed804a 0x186c30b8003110a) (w 0x94318802503da 0x179417384248327 0x1f942bd85750f1a 0x18c210cc25707be)))) (q (q (q (w 0x18cc31b88f1087e 0x6c074821f0432 0x18e40c981230c2a 0x186431086170c3e) (w 0x1da200dc0250c5a 0x1e3c31482d507de 0x18cc31281b31336 0x18c43138885097e)) (q (w 0xcd431b852300e6 0xe2c2f9816b040e 0x187c0f686350c36 0x6c01280030c2e) (w 0x15443eb865c8037 0xcbc1d08143010e 0x18cc31283710102 0x18c431388850f3e))) (q (q (w 0x185407481230006 0x18d430f86170036 0x9431b802503da 0x21e10386b68037) (w 0x64e42d82c50c91 0xc00d812f0c6d 0x22c220412f804a 0xe2c30d41ed9272)) (q (w 0x4bc0b581230be6 0x1e0c0f94123804a 0x86632685a6825f 0x39c145c207025d) (w 0x245c12481af0c6a 0x148c112876f022a 0x18dc039862304ba 0x6c30d800302d6)))))))) (q (q (q (q (q (q (q (w 0x208a158c0250246 0x11541e5862505ba 0x110431a88ab0f3e 0x1dbc08a891703be) (w 0x18dc311825d0a46 0xac42f9838b02ca 0xc091861b129e 0x9430b801b004a)) (q (w 0xd0416480328037 0x17d2012c41f0fc2 0xc342fe86130cb6 0x1254488403380ee) (w 0xac603b867c8247 0x1b3436782070245 0x48e369861f0bfa 0x207a161c0831149))) (q (q (w 0x22445442c581ae 0x65411888f085a3 0xc0ba80fb0642 0x98c4ad41958036) (w 0x5641188049026a 0x5d407d80fd02ae 0x16d40aa870c8093 0x9cc10080470842)) (q (w 0x221400483d104c6 0x1c4c36187090e06 0x55c08085cf0e16 0x5d4024819501ae) (w 0x107c164801b0006 0x98c2eb8272808f 0xa4c14b83ff0012 0x9c1ad83ab0192)))) (q (q (q (w 0x3ec20f8047073a 0x56c01581570202 0x1240ca817501ae 0xd3a023c0030036) (w 0x12600188810676 0x180c38782b10e19 0x23dc38986c30de2 0x40600188850556)) (q (w 0x8c402481558e16 0x1942024c01b01b6 0x656366874905ca 0xe7c055845700d1) (w 0x89c3d9870a80d3 0x7bc19d81ab046a 0xcf2158c0490006 0xd94358823500d2))) (q (q (w 0xac40aa87b3044e 0x124001841f03de 0xac619d870a82ab 0x192432887f50c89) (w 0x1c843fa870085a7 0x16f416987c90e92 0xb6e2d585e70b52 0x252c1b0863d0b39)) (q (w 0xe7216ec8810882 0x13740cd83390ebe 0xb6c1ad84930e6e 0x2424093888b0072) (w 0x27da171c41f0fc2 0x109c0ca85b50366 0x1f6c19380e70926 0x12d4153857311b2))))) (q (q (q (q (w 0x9c409382e30122 0x87c484801b1102 0x1f8402481ef067a 0x44158833b05ba) (w 0x11c20f800302aa 0x25f20cac33b0d96 0x4461b081110fb2 0xa9e11a845511e1)) (q (w 0x9dc31788490c99 0x2542171c00f0d3e 0x66c465857300a6 0xb6c29c849305c6) (w 0x4443f080390b6a 0x221408081230556 0x49c00d8003083e 0x124138826f008e))) (q (q (w 0x2442155c19502aa 0x18542fa8653040e 0x70424784930f92 0xeac3a18297001e) (w 0xc4415082d5073a 0x1f042f380330626 0x16d42d485ab0a72 0x222c01c835b09ca)) (q (w 0x49c43588f70df2 0x1f84365870b043e 0x95c327400f883e 0x1b42da85390476) (w 0x15cc073875b0e86 0x44400785d30122 0x8d410f86cb0e16 0x5540ca82ab0356)))) (q (q (q (w 0xc20f81ef0092 0x3e02381270036 0x249c019c4e508bd 0x4041f482b5050e) (w 0xc0d482350676 0x12600d800f01ae 0x5c43af83a505b5 0xe741cf83a106b6)) (q (w 0x1f8408e803901b2 0x18f438582dd1212 0x14093841f1102 0x1faa005c00b000e) (w 0xd8443980ab1142 0x193c17b871880db 0xe7c3c983550123 0x47401c80d90b52))) (q (q (w 0x107c435852300da 0x35c0038005024e 0x6dc2d940d98d96 0x174a088c3611296) (w 0x44408e815d0126 0x2c38580d90882 0x1400380d70092 0xc0f78271001e)) (q (w 0x402002c0470036 0x1a843d9400b8676 0xa1a007c04d0132 0x134007800711fa) (w 0x2c06d815702b6 0x11c00d800303de 0x13408e400b800a 0x1ecc1b080268093)))))) (q (q (q (q (q (w 0x55c0ad804d023a 0x2c40c870b01b6 0xc0f78047000a 0x66450840058036) (w 0x2084005c27b131a 0x11e0bc82c501f6 0xb14161810d0015 0x12e41b640d982f2)) (q (w 0x941ab81728203 0xa64255841f0592 0x56c275808f09fa 0x34411388270186) (w 0xb140f781cd0016 0x1402380d902f2 0xcec08080030036 0x2b41658036804b))) (q (q (w 0x256c10a80378152 0x56c0ac82310096 0x5e416280250106 0x96001801b000a) (w 0xd94358806905c1 0x9406d82d1044e 0x140bc8003083e 0xb4438540258036)) (q (w 0x140bc80251032 0x1600d800303de 0x1de40cf87350161 0x1dc2da857103ea) (w 0x184437f8347040e 0x12e4091874b062e 0x36c00185230f3e 0x57c0ba833b0e22)))) (q (q (q (w 0x1952012c01b000a 0x1d3c28886d104ae 0x16ac04385e709fe 0x1f84212874b0c22) (w 0x16a401c4047883e 0xd543ab82af0f26 0x24fc4838399073a 0x1f8402383a1120a)) (q (w 0xcec38880db004a 0x6c0ba8003083e 0x143a0800502be 0x11e13187cc804b) (w 0x36c0ab800f02b5 0x7bc1f087110097 0x94002801b0006 0x206445d815a804b))) (q (q (w 0x943a0406981b6 0x20842c24025800a 0x1612047c2c501f6 0x79c01b80831032) (w 0x86c19d808f04d6 0xb1400281ef10c2 0xc00d802502f2 0x23e0bc808e8107)) (q (w 0x1d82054c0050e21 0xa841d086ff007e 0x30c350839f0732 0x1ef403887e100d2) (w 0x36c168815702b6 0x5e4041808f0152 0x107c0f78005004a 0x1e5a002c01b0006))))) (q (q (q (q (w 0x12e405940258972 0x20e00886da807f 0x1f6a047c41905a1 0x58c4fc40a991b2) (w 0x2c645a8956815b 0xf2022c4170089 0x1064034403d8336 0x1ae20b806a80d3)) (q (w 0xf2041c0150105 0xa541a8403d84d2 0x1420a82408167 0x1fec0ad40d18006) (w 0xb3a080c0d302ae 0x148c4c182490292 0x1c44112895b04de 0x436001801b000a))) (q (q (w 0x256c12c88ff0edd 0x140868711044a 0x44c4048482821b 0x1312088c0db0296) (w 0x88c0de87b30126 0x148c124807f009e 0x13e2b980db0496 0x250a03fc1ef0886)) (q (w 0x230411a824300de 0x44c087810b0222 0x5d406d841f00fe 0xf14137827102f2) (w 0x344002801b0006 0x140018101021a 0x1be00d810d01b6 0x9240d4810b0015)))) (q (q (q (w 0x256c12c898f017a 0x36c03782251046 0x1600d8005021a 0x1262037c1df1009) (w 0x121c142407f81da 0x44c085823506d2 0x8943b782490292 0x20dc378409384ba)) (q (w 0x1c3c1038778817b 0x1b0c05e86030e1a 0x4062da857101a3 0x1c2c3cf88f70852) (w 0x24c0bc815f021b 0x1438880030a46 0x43e20f801b0592 0x43a088c8030e15))) (q (q (w 0x2214385410f8562 0x43e001810f0247 0x9cc48a81d90391 0x4340a4c25d0ede) (w 0x6c0028711021e 0x1082086c1ef0006 0x1c2c3cf88f70202 0x9cc10e87a30796)) (q (w 0xb24086812704ce 0x1c440878149083e 0x7bc001801b000a 0x43c0eb80030222) (w 0x4060018123000a 0xc1c02785f91015 0x41c47784430a3a 0x13e12e87af01b6))))))) (q (q (q (q (q (q (w 0x1ecc0d480e30989 0x14c47681130216 0x894411876f0492 0x36c12e8523009e) (w 0x217c436404f8106 0x8ac00680c1018a 0x7d403b86fe818b 0x16d423285710d02)) (q (w 0x18441038405010e 0x31411a819f0e96 0x20c06d874107c2 0x13c221817902be) (w 0xc00d80050202 0x1f2043c1ef083e 0x241c1e982f70f2a 0xf84062855c81c7))) (q (q (w 0xe841ce8399017e 0x5e404180db010e 0x6c0028101009e 0x21e0f7841f0006) (w 0x7ac271826f1065 0x131409880ab06c2 0x6c0ba80db0882 0x21c29181ef083e)) (q (w 0x2fe00281010006 0xa4c16984010ff1 0x1e041af83ab05ee 0x20cc2e58235033e) (w 0x15c43c985bd04de 0x5c421485b50b52 0xd541b0835b11ee 0x36c05f80ff0f3e)))) (q (q (q (w 0x13c0bc817502be 0x148c0f7841f0036 0x140808003010e 0xcd43cf860a817f) (w 0x1e4c2d48427068e 0xd8448382f707a6 0x24fc3ae839906aa 0x21c05f83a1120a)) (q (w 0xc20f81ef009e 0x57c08080db000a 0x21e00d817902ea 0x9743d7894f05bd) (w 0xc1e28086817f 0xd84036888a818b 0x21e442c888a80db 0x16a43c980908217))) (q (q (w 0x24647b86cb0852 0x24448280e3127d 0x314036810b06aa 0x21ac4428523017e) (w 0xc20f81ef010e 0x57c08080db000a 0x1b600d817902ea 0x21e12e87af05bd)) (q (w 0x24612e87af0565 0x41c13789c505bd 0x113c41940c593e2 0x2ac1b0826f0566) (w 0x107c22080c50262 0x36c036888102ea 0xc00281010036 0xc036880303de))))) (q (q (q (q (w 0x794044821c80db 0x97447780d304e6 0x2ac14e8012818b 0x28400780c30c12) (w 0x134062806907c2 0x28606d815702b6 0x36c0a48885017d 0x146c02b8272817f)) (q (w 0x8d408e84e304ce 0x1ecc013802906c2 0x55c0ad804d0112 0x3fc40c402981b6) (w 0x148c05f802906ca 0x1a2044c0db0142 0x4ac20040699006 0x11343d3894b0a36))) (q (q (w 0xacc098844f0536 0x1f3c048894500d2 0x1a606d81570112 0x6c002810100da) (w 0x1b60f7841f0006 0x1c12044c4950e51 0x1c12050c06d02f6 0x81c4a940bf80da)) (q (w 0x200c3dd870f0de2 0x14d4062c8850e1a 0x38e38587130aa2 0x51429180cb059d) (w 0x221403980e301e6 0x60c38586650c06 0x57c38880bf0302 0xf8c31f40e38142)))) (q (q (q (w 0x1ebc03785be8203 0x1c9a083c25d11de 0x8d2085c729110a 0x5405d8115050a) (w 0x77c45583e3022e 0x1dbc12480530392 0x248a00ac25d044a 0x13bc1e183bf044e)) (q (w 0x15bc29b80f28177 0x5440187bb01a2 0x22140c081830a46 0x1c2c38286650e22) (w 0x1b40f780a101c6 0x1e7c50b40a182be 0x2834103860c81c7 0x15343cc823d0366))) (q (q (w 0xf6432040f3849e 0x13404c410d8d8a 0x43e11182448133 0x45e31981670c19) (w 0x4761f983730869 0x199c30281670c51 0x5260b385f48257 0x185a0a5c0f50aed)) (q (w 0x58432b415590ba 0x8544a141598cee 0x9644a1415d84e6 0x5220aec15d02c7) (w 0x20c20a4c15502c2 0x147204cc7870132 0x256a0b8c43507d6 0x5ce112876f03b2)))))) (q (q (q (q (q (w 0x1df412984450a65 0x1c2a0cac495130e 0xccc1e041ab8f76 0x6ac37880bd0383) (w 0x221438986c30e1a 0x85438786030e16 0x80403687050aa6 0x1c44050827302e6)) (q (w 0x256a0b9c0a102ee 0x3420bbc22504b2 0x1c2c3cf80c50ad2 0xf642be40c58c06) (w 0x6ae3238703105e 0x5840e6c0e9025d 0x1bc406c86650102 0x6cc0d5879f018a))) (q (q (w 0x1c2c313870d0c8e 0x15f2062c7130d86 0x50429e41e581da 0x1e7c332816101d2) (w 0x1c3432381ab01b2 0x1c4c361870b0c4e 0x1c3c06282070c06 0x1b4382855304c6)) (q (w 0x316388817302ee 0x36621c87ff0045 0x1c32062c1230189 0x3120a0c31105b2) (w 0x76430e40c58222 0x44612e876f04e6 0x15bc38185930281 0x34430183e30666)))) (q (q (q (w 0x8543d186f1017a 0x1c142a9870f0f3e 0x44403682730e16 0x151c0508711018a) (w 0x3b438c40bd818a 0x48c05e40d18c9e 0xa7408087a6817b 0xf8c1a14101889e)) (q (w 0x1a4400986eb06d2 0x245c347819d0202 0x31429180bd0f9e 0x28638880a100da) (w 0x2f60d284c111f5 0x9ca062c54b100d 0x251405e412382c6 0x28400f4141841a))) (q (q (w 0x84c25b896a82c7 0x242c385417390fa 0x1ea20bbc0a1003e 0xd7447141ab84c6) (w 0x5040d284c104e6 0x88e44080608283 0x5e40bd87530e55 0x1cfc103860a8457)) (q (w 0x7b60f687408483 0x252a09fc0eb027d 0xf64287871909e2 0x1c9a121c2570f92) (w 0x604318860b1222 0x87c447424582fa 0x14e442482390e32 0x8e612b82430bde))))) (q (q (q (q (w 0x1c644f480b5047d 0x1a4c278850b1296 0x20ac28340b58dca 0x16e429780b50a1a) (w 0x24a423c818d0086 0x17443c985bd0bba 0x14b43be84690b9a 0x14e43bc81f1003a)) (q (w 0x1cc437286930ae2 0x95424a82530366 0x17142ec8194803b 0x763498255003a) (w 0x16f411e83af08f1 0x1c642ec85cd0a72 0x13c427f894b099a 0x125400e88010a1e))) (q (q (w 0x15942dd401d8366 0x24a43be818d133e 0x17ac2b885bd0a6a 0x1c9c00e85ef0bca) (w 0x125400f806d0366 0x1d0c365873d11be 0x11040bb820104e2 0x1a3a00ec74103da)) (q (w 0x1e2c46b404384c6 0x26740cb40b58486 0x132c12984ff08ce 0x16bc2d585350bce) (w 0x1d9c0a982090416 0x193c122817d0c16 0x1a4c393875b016a 0x54e0af87310dca)))) (q (q (q (w 0x1be403881af1205 0x14e433d8143047a 0x8e42f786b30aaa 0x1f7430582570486) (w 0x5ec0c1864f0cde 0x1b2c0af81530302 0x5bc05a4153892a 0x2d631887270eb6)) (q (w 0x6d41b084c30b65 0x1edc37c41959296 0x1c6406883d9124a 0x1acc3c980b5032a) (w 0x193c12182390bca 0x54c139897704c6 0x1d0c365873d092a 0x7b42208177003a))) (q (q (w 0x16a00ec73f0e82 0x14fc26780a50926 0xccc0d785510a6a 0x182c120812f0286) (w 0x60c1f687dd119a 0x25dc37c872702f6 0x2d60af827104de 0x1e4c11d86430ead)) (q (w 0xc2401141538aea 0x10dc3058811042a 0x1ccc19383330872 0x20441ad887a8047) (w 0x79c06c83450696 0x1344100824104e6 0x8e37c87330046 0xe9c20382c70871))))))))) (q (q (q (q (q (q (q (q (w 0x1d5c1aa859c832b 0x14442f2879302a6 0x2634068871907b2 0x21ea0cbc64f04ae) (w 0x7c61b0887f1022 0x13fc0a985cd0045 0x1c640cb83d909e2 0x95c0ca81f101a2)) (q (w 0x1c9c399864f12ee 0x263443580b50d96 0xd9c00f806d02ee 0x1cfc0f6801d0e82) (w 0x6ac4bb40238e86 0xac1828816816b 0x3ec3c380990192 0x153204cc18101b6))) (q (q (w 0x1c640a18397057a 0xf2c1f280e7057e 0x10e421a8135053e 0x47439986b1104a) (w 0xfdc05c830481a3 0x19bc0b380d11022 0x78c03b811d0132 0x98c1c582730c16)) (q (w 0x1ccc31886f912ee 0xd9c00f898d10d6 0x25f204cc18102ee 0x26439340b981ce) (w 0xd9c00f806d0046 0x11200ec01d0e82 0x512011c4bf00d6 0x19d41038333018a)))) (q (q (q (w 0x233430886ff0e8e 0x1554073867a808b 0xccc40385d9037a 0x1d1c4a18675040e) (w 0x11406586110dfe 0x1b4396817b0306 0x9bc221802302be 0x74442801f0e9e)) (q (w 0x110c05e874b02ee 0x702022c01d110a 0x1bfc3a386d1040e 0x8c3a788cd0c22) (w 0x60c442806b8886 0x7c036872d02f6 0x242c022801d02ee 0x2a022c74b003a))) (q (q (w 0x3544788945131e 0x148c11282cf01ba 0xb543b4400b910a 0x15f42bc83cb0fc2) (w 0x1ca412b80e9092a 0x26632586c70cd2 0x17dc33183331435 0x316466867112ae)) (q (w 0x87c38d83d902fd 0x95c07489630fca 0x3464b0854d0f32 0x344328849505a5) (w 0x3464b0854d0fee 0x18ec33383d903c9 0x14320bfc65f0ce2 0x15442f38535102a))))) (q (q (q (q (w 0x1254039884d0a9a 0x22c42fe810d0d8a 0x265a086c6410d9a 0x60c2bd860f0a6e) (w 0x2354339872b0fca 0x65e36786530e8a 0x184c1038073025d 0x6f633b80e90306)) (q (w 0x1cac36380e30e51 0x22140bd81790456 0x5fc13a80c481c7 0x2e433d41c18cda) (w 0x176434185550462 0x1b041998807021a 0x1b3436485230f3e 0x57c2fe88b1110a))) (q (q (w 0x2e6442801f0382 0x8c42738453073d 0x7961b086830b66 0x148c3cf88cd01a2) (w 0x60c0e080b9110a 0x38c442815f0132 0x114005801f00da 0x38c0cb8177003a)) (q (w 0x7c036888502be 0x5dc00e80450016 0x1cbc0bd81bc8173 0x1d34369865700ca) (w 0x57c00f806d0172 0x74022800b110a 0x11600e890b02ee 0x2e631b81610ca9)))) (q (q (q (w 0x3c43a83370651 0x55c0ad808f0226 0x1762007c0db01a6 0x1d1c19988070d5a) (w 0x19d446686110dfe 0x804136821d03b2 0x1d3c33a81490246 0x8c007801f0e96)) (q (w 0x7402288850886 0x3e022815d02ee 0xb840618901073d 0x36c0ab804b011e) (w 0x1ac3a5408f87c2 0x3a4040857680d7 0x18bc4af888304ae 0x34e10082150432))) (q (q (w 0x1ed41a588111039 0x4fc38f40e3868a 0x1d1c32a86ff0172 0x27c028804d0792) (w 0x117c01b839300e2 0x38c065823301ba 0x66c06c8327055a 0x34c139826b03ce)) (q (w 0x23c2218023003e 0x23c03586750e9e 0x5dc022801d0e5a 0x2214007801f00da) (w 0x5fc339400f803a 0x1cbc04c872a80a3 0x1c47e802680d7 0x2614276408f809a)))))) (q (q (q (q (q (w 0x1ac4113839f08ae 0x23c190836505c2 0x36c0ab815b009a 0xc4068810c809b) (w 0x2582018c051119a 0x22c4058827301e6 0x524018808f8402 0x1c82018c8cd00a2)) (q (w 0x19dc3808613015a 0xc43a687490cae 0x22140f281b48063 0x1b140b0813e8133) (w 0x1904366861f0d82 0x1644189805e8163 0x17e2a685510bce 0x2c402f8843028d))) (q (q (w 0x10d41cb83cb0542 0x441a5881106b6 0x37401b8071013e 0xc9c1a280e30196) (w 0x9ac0f3819b01b2 0x1440698273049e 0xde00f806d00d6 0x153412787990479)) (q (w 0x8540ac805d04e6 0x19dc31c872101d2 0x1b4c32b80650d3e 0x1e7c04c8031006e) (w 0x2214005801f009a 0x11400e8177001e 0x1cb2007c01d1216 0xde00f803180da)))) (q (q (q (w 0xa1c2c240458302 0x414396811d06d6 0x76408781350212 0x1b4139821d03c6) (w 0x38412d8045003e 0x3c00e81770016 0x266c13a87148017 0x1cb44428729142e)) (q (w 0x1c9439586070ea6 0x5d4363872f0cd2 0x5dc0af818102fa 0x7c036800f003a) (w 0x3f419040458016 0xf8406d80fb02ae 0x6cc4ba871e809b 0xb6437f40518e8e))) (q (q (w 0x4ac08b84950ad6 0x14646686d100a2 0x14602882070c21 0x1b44308867d0e8d) (w 0x1441f28437064e 0x7c466806d0e5a 0x8c33a874b0e9e 0x5dc007804d0886)) (q (w 0x221400e800b008a 0x13600780e1003a 0xad449380330469 0xc8401383290352) (w 0x3ec0ab80fd02b6 0x314339402781b6 0x1b1c50b87288067 0x1c840b3897480a3))))) (q (q (q (q (w 0x1b4c03286390c26 0x1b042c686c480bb 0xa7a02fc6cd0bfa 0x3241828811117e) (w 0x139c47883650462 0x1c6a032c4fd131a 0x15341e087c70766 0x10e40a383cb064e)) (q (w 0xd542f080e70272 0x35427581350192 0x1ae08e80cb0462 0x1ac1cf84e5054d) (w 0x47427e806508a6 0x9b410e81e30336 0x26401388cd110a 0x18ba032c5230f3e))) (q (q (w 0x93c13183850296 0x1ac032827280d7 0x264466805100be 0x9c036879f0066) (w 0x7c00e888502ee 0x125407a858280a3 0x9cc3068605049e 0x8044588a1f040e)) (q (w 0x1e7c019809900a2 0x744428177004e 0x81c02e4051803e 0x26446680510c26) (w 0x5dc013879f0066 0x14600f801d110a 0x59c13982011335 0x18d4307871d04c6)))) (q (q (q (w 0x14436787450512 0x7c3cf80990066 0x5dc00e8027110a 0x15e41a9856a8067) (w 0x125404080f505b2 0x1a7c317895f04ee 0x1e7c04c88830512 0x9c019838b11d6)) (q (w 0x7c022804d110a 0x3c00e81770016 0x12a005c01d1216 0x11c347400f87c2) (w 0x9e2aa89b2803b 0xce00588030e81 0x11600f806d0e4d 0x19042fe80731099))) (q (q (w 0x1e6c4cc404b8d8a 0x1f7430587190fca 0x1d0c39e86cb0c9e 0x5ec0af866f009b) (w 0x1b9c41a40518306 0x14402ec3610176 0x2204220804502f6 0x2c111801f02ee)) (q (w 0x60439340518066 0x14600f806d00a2 0x56c40c82dd0091 0x12606d808302ae) (w 0x13633781490099 0xd3449081e904d5 0x65402688610436 0x12402e801f008a))))))) (q (q (q (q (q (q (w 0x88c440844100a2 0xce0bb80330016 0x144019804712ed 0x40d040338016) (w 0x62c2ab82210ac2 0x111422389288003 0x75411681ad0002 0x1de4293823d03ee)) (q (w 0x1fdc2b680498366 0x3d42a685510f32 0x2c4018032809b 0x61a005c00b056e) (w 0x1bc4b48231129a 0x41c35a88ef0952 0x24a019c25d0f5e 0x44408a817b009e))) (q (q (w 0x11040e488470502 0x4f4124805310d6 0x1d0429182250ede 0x24a028c00b04ba) (w 0x64408a80d70122 0x14c0e482810bc6 0x444220824909de 0x220429182250ede)) (q (w 0x2c12e805109b6 0x1761f180cc80a3 0x1d043b781b90c39 0x146005825d00a2) (w 0x20ca02fc3e30175 0x2ac1b081eb09c6 0x4c406d817b02ea 0x87c29340658882)))) (q (q (q (w 0x66c15283f080d7 0x12b428e82810462 0x17a037c4e709d2 0x19c185405f86c2) (w 0xfc43d9831b0952 0x6dc1cf85db0236 0x138c34887b5054a 0x19e2278231044e)) (q (w 0x182c120899b0e31 0x17c33786cb0e7a 0x19439381810306 0x2840368441098a) (w 0x1d042918051003e 0x1c9a032c15f0016 0x1a44274407382f6 0x25428d8945089a))) (q (q (w 0xf8c08f805e8123 0x2940d7805a8127 0xccc4bc84a10a7e 0x90438c89770aa2) (w 0x258439f86f90c16 0x2334049866f0d96 0x1cc39381810306 0x1b4032886b04e2)) (q (w 0x148c028801f0142 0x9bc0af800b0e82 0x19640c802880b7 0x46c1d383f1086d) (w 0x19c277828109a6 0x19e0988523089e 0x1bc039c26512ed 0x1104262872700ce))))) (q (q (q (q (w 0x148c00f80a100da 0x19e005805b0e82 0x55431d816d0bed 0x6741a5406f8292) (w 0x147c21b858f00ae 0x584475409587f2 0x1bc10a861b0432 0x164177880a8133)) (q (w 0x1d5c16a8355091e 0x193c30587190862 0xfd43e3873f0df2 0x78c0ec854d0796) (w 0x15c10e81430a3e 0x19bc421809b119a 0x15c10a897680af 0x24c08c80990d96))) (q (q (w 0x113c27b8727012a 0x148c03682730122 0x16c032806710d6 0x14400f80a10e82) (w 0x15e00580730016 0xd541b0807f0e31 0x36c0ba80ab0c9e 0xd84055405982be)) (q (w 0xd2442d87190196 0x32c4be871880b7 0x19ec0a2877701ce 0x193c0be860b00ea) (w 0x1e4c02c866f00b6 0x10a42da85a90aaa 0x1ccc39e86f9065e 0x148c26184410262)))) (q (q (q (w 0x15c1b3815f0e82 0x144365800b0e16 0x25da02cc73f0e4e 0x15c02c805b8f56) (w 0x1be202cc75b0016 0x193c3058719015a 0x17c261873d0cde 0x110402887410a46)) (q (w 0x2c02b870b06ce 0x1640c1818102f6 0x1cfc005805700b6 0x12e025865e80af) (w 0x15b439e80490e31 0x15342a887990fee 0x1b2c33789611086 0x148c02f84b5119a))) (q (q (w 0x5ec0c081830e82 0x284440844102be 0x14400f80570016 0x1f3c4bb4045808a) (w 0xadc02b800b008a 0x63c005404580ae 0x137c1cf4051808a 0x1b8408a845305de)) (q (w 0x58c027801f00da 0x92402981c90f0a 0x148c02882250ede 0x2c022888504ba) (w 0x1dc4b2878e809f 0x3fc303892f06c2 0x1cac06d81790456 0x26e2028c4bf0dea)))))) (q (q (q (q (q (w 0x202bc081009a 0x3a411e823f04a2 0x1d4c101817d0c96 0x1e642b681f3040a) (w 0x5143b9854d0aa2 0x1c541b080ff0196 0x144334808100ae 0xdc29184bf0dea)) (q (w 0x42c36387230366 0x7c03680a10e56 0x2c022815f009e 0x9cc08889548003) (w 0x994347403784ba 0x3fa027c20104e6 0x51438a80cb06c2 0x12fc37a808100ae))) (q (q (w 0x1661c5868e80a3 0x1444b981610c96 0x13c3bc856f0a6e 0x12fc31586f50102) (w 0x1a433480310a46 0x1b4050810b0d8e 0x22140008037003e 0x58a000c00b008a)) (q (w 0x221429180150066 0x6040bd800b008a 0x17436240158002 0x220c36080ad04ca) (w 0x1b3432f86410bfa 0x287c09740318d9e 0x732019c8cd11a6 0x1d2c3088655040e)))) (q (q (q (w 0x7c46681b30cea 0x8c018804f8e8e 0x57c02288850886 0x5ec00581830302) (w 0x5400f80a10002 0x39c16a80b680a3 0xd841f183c3077e 0x17f436080ad0d8a)) (q (w 0x1b3432f86410c3e 0xf8c1df405b8d9e 0xb5416c866706c2 0x198c48789570f1e) (w 0x5ec0c188cd0ce6 0x210c145860480bb 0x154177839e80cb 0x17c1e183bf08a6))) (q (q (w 0x1c7202ac36107c6 0x174019805700ca 0x23340c0815f0366 0x171a019c17b0306) (w 0x125c23481a10ab6 0x233c26781f50042 0x15b43e581b105ae 0x25e4010c0b70a6a)) (q (w 0x3d42a882070666 0x1bec33886330c1a 0xcc38d89fd0e8a 0x1eec466805b00aa) (w 0x7c05080510a46 0x5ec0c08183002a 0x114442850902be 0x250a00ac0010016))))) (q (q (q (q (w 0x7c050800f0c12 0xc2007c0450016 0x9cc0b8821507f2 0x5c2018c88304ca) (w 0x2642019c3f904ce 0x1bc027405184ca 0xc4019894300a2 0x42218023001e)) (q (w 0x5401b801f0142 0x3e0058045110a 0xa41b2859905c1 0xc0c408402381b6) (w 0x99c21a84370a3e 0x144441402987f2 0x1b2435f802900b6 0x1e3a014c7bb110a))) (q (q (w 0x255c333833305b2 0x233433986630bee 0x23c421812e8063 0xc646681b30062) (w 0xccc4bc80210aa1 0x1c6c4fe808f1086 0x1bec33886330c1a 0x15403780310e8a)) (q (w 0x8c46680290a12 0xdc00f80a10a46 0x1143dd8885002a 0x86005800f0002) (w 0x10dc139843d0a3d 0x2582018c3f904ce 0xce0408161009a 0x86430d88eb04ee)))) (q (q (q (w 0x84028862f12be 0x8c014803100aa 0x28400785230f76 0x400a8037003e) (w 0x242c0058045110a 0x60228803008a 0x83a007c35b09d5 0x30c2774015893a)) (q (w 0x249433140218182 0x1b9c1ff40238ce2 0x3e27b800e8053 0xc6113836509dd) (w 0xde225844d09a9 0x1d2438089250e41 0x1360e584d8808b 0x1c404087c5003d))) (q (q (w 0x15607a83b2809f 0xffa02dc0b306fd 0x108c300405d8166 0x1bd433186fb0de6) (w 0x18ac4b9866880bf 0x20ec00f40658242 0x1ddc4dc847900e2 0x10c42aa87f10c0e)) (q (w 0x224c07a85a50b42 0x1ca44b28669092a 0x1aea033c72b0e2a 0x1aea034c2d912e2) (w 0x19ca039c0ed04ae 0x1a203bc71d135e 0x102c00040698366 0x23e22488a680ff)))))))) (q (q (q (q (w 0x246149829507fd 0x2492049c4190001 0xc1c01440958b3e 0x19ea014c2fd087e) (w 0x1a5a04cc3310f22 0x5f402e409b8602 0x694139809b009a 0x100c259836f00bb)) (q (w 0x19a4002801f0426 0x24c03f866f046e 0x7c03887be8127 0x16942aa89b90eee) (w 0x3d437a8729124a 0x29c023409f8966 0x7f41ff8a110166 0x69446c809b009a))) (q (q (w 0x27c002801f0426 0x12cc20182370796 0x14e43f88048813f 0x2042d285a10ae2) (w 0x11c00281728093 0x100c04f815f003a 0x20342908000813f 0xa6c050c301060e)) (q (w 0x27c22086e707fe 0x17c00f409f8122 0x17e100821b0426 0x24e03f809f0125) (w 0x27e18083071145 0x1400f801502e5 0x24c0148727002b 0x84c02e409380fe)))) (q (q (w 0x12cc2018005003e 0x1c542018237070a 0x1b9c05083fe80bb 0x1c5c048805d0882) (w 0x174014801480bb 0x5603f80930e2a 0x19cc24a832f0a05 0x179c444405d8ce2)) (w 0xe426485ab10ee 0x5040af817d11ee 0x1bf437c8005003e 0x49c6f513ca)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,222),(1,14966071343),(2,16912228399),(4,15302230151),(5,2064606),(7,1139544310817661106),(9,15302230163),(10,5111768931825248716213225789079611),(11,11543904272),(13,10603995183),(14,1085490666237304928),(15,1425454),(16,133605830647955),(17,856725236946700783730016108570),(18,1094503917571096746),(19,15975560461407943393311),(20,5111768930012228948697653322563778),(22,1004399485672153223),(24,133605831139475),(25,36224627205983801581533791670705037337),(27,132507124932816),(28,106394770266998495117058080),(30,76473450493232199058694301),(31,1094503917571096749),(32,76171292834334579537576138),(33,123157987172448),(34,856730678146176996341057290266),(35,132502762291357),(36,859162729387391840334863654938),(37,5801308944722386652897029327806496),(38,596759038655833440422230089894),(39,8781397856343784939535),(40,139099832058001),(42,12765561280206010277919),(43,32342123337929554871451679),(44,123155839590496),(45,76170591772482038329360528),(46,4868357708571968457412020250730526),(47,4888640138126327736814152119337019),(48,1135040712465498299),(49,8117346601489736564875),(50,123155906691105),(51,21925178667183687161164867336810351889867168243744),(52,3205006987011381251101328037863471),(53,94907281256061970101428255),(54,794671),(55,86871888756769),(57,37782326473734976247775261),(59,7018307999974621793804271076630587),(60,8855446015029403066447),(61,8412710713539151020189),(62,12987588805058301231136),(63,1843415),(65,1597599),(67,9335088432027343880342),(68,8634085101539662078048),(69,138554774479035),(71,8781708650906891436236),(72,1135030266232520905),(73,343044507442818028933417513381351475871822),(74,10588913034053053702170),(76,29319845682366284873023505),(77,1085498366912733360),(78,71939794188743398680805580),(79,72846451637449324718825672),(81,122609371660366),(84,1085498367919571120),(86,34156102417216046910119953),(87,72846488431829688939323532),(90,126455582556317),(94,131956899332271),(95,15034138671),(128,9335147001915733975254),(136,139104529899680),(146,14966972506),(147,85771571437601),(152,1139544311555875029),(153,1008928926506680398),(158,626471110977457649970509734062),(160,8855491124699466162336),(169,8377239354492949303023205873852442),(178,86871888371745),(185,16174645294),(196,10994520702001000833034),(198,2900067),(200,873792345753075846),(201,86446239585456102966550550),(204,873793445264703622),(213,96218878574749),(218,15973703895),(225,846779546028187787),(227,12323893258702270578760),(231,122602056794201),(235,139102583521425),(240,12765628834750780817487),(255,1071982067519447182),(268,11544002588),(276,8965991420966902775942),(294,125356876382362),(304,76473450479740094625972418),(315,14631141466),(324,16107536496),(337,21763284487978060213207046),(347,16175055023),(348,1035941177416278150),(356,15034138713),(374,708177872841491411418101317646),(375,124808999395466),(378,13429788193594314203180),(380,15302230183),(382,601710194387062244390360170690),(391,12322906976431257542726),(394,134156727763131),(401,127558852591791),(405,29319845686869884500394006),(420,104576031436796394391986205),(423,1135040712465498290),(430,1071953480082833547),(451,132503030710302),(453,11611119761),(476,9335056924423077978290),(502,15771877406),(504,9335079445721964413122),(509,9335079443521531822237),(513,1135030266232520860),(515,76170628670473784838586524),(525,133606434889901),(536,34155069322960886986653713),(544,15705358563),(545,16242262243),(565,1139543762403811501),(567,1085471425857708205),(568,16108036296),(612,113256207949902),(633,1071983718195601507),(638,16913440980),(642,940940819941187561208723243088),(658,1135029712113639517),(666,3481969),(668,3547451),(674,3547417),(675,16980295869),(676,14362583185),(681,1753260),(682,3547423),(687,14942313105852063088706),(691,3350827),(704,126453636219014),(708,102815478497427),(715,98832305488410670100766730),(721,309519165923820841466545766479),(731,70730720759141332610760839),(734,3383659),(736,264948790484262715057731133471),(746,16443482301),(750,3449209),(751,3579064710499651502097),(755,3416445),(760,133603280773274),(765,111225787599529900205940815),(781,1409048),(791,15704883306),(829,10551893412126692425745),(831,837749804301860922),(836,14315123807345938333762),(839,15033794656),(840,15302287532),(844,539798683541831705747122258066),(847,16912842876),(849,14966685855),(850,8265136760399987286172),(852,15973671119),(860,73449401725068866288173190),(883,133605831188693),(885,133605831123122),(887,24181431311140196295327758),(925,15973753047),(936,13355924648408021327914),(937,8264925050529462878257),(938,1860037229746405402),(940,3383583),(942,131956428636249),(949,1860030631871299598),(950,24181431311140196295327761),(951,133603280773290),(955,10551947470165694996494),(966,3514721),(969,3383643),(972,3416379),(974,4612172457219889520669),(979,16980418780),(981,139099966382240),(982,127005539819670),(983,16980418748),(984,103366643826827),(986,122060220686486),(992,3383631),(993,2892111),(995,3416411),(996,14020088505352482938909),(999,139104395567264),(1004,16309330130),(1007,1085498366644265136),(1008,1135030266030686301),(1009,1071985917487980717),(1015,118209446797447),(1016,3481963),(1017,1071960626908471438),(1018,109411771653779054783848495),(1019,3416427),(1022,134706416681148),(1024,14020088508102268911676),(1025,16175128798),(1026,15302230187),(1030,72846562344936464721772744),(1033,71938244396500787288752267),(1041,133603213492374),(1049,76473561110659443088392348),(1050,1135040711928479954),(1057,981870484633411611),(1059,133605831098555),(1061,104576695564619044209549341),(1062,10551947455322220896270),(1063,13356005721448725102666),(1067,117657408643105),(1072,132503768924305),(1073,29319845736440270149648410),(1074,134156727894203),(1079,132503701921952),(1086,11678351406),(1088,16175161566),(1089,12483657786),(1090,15772475614),(1091,12765709898993713274909),(1097,12765561280205473407007),(1098,67708037221178443036164294),(1100,240188175867049786649616834577),(1101,8966203116541158547657),(1102,1085498367919333552),(1105,72846488553456570256195784),(1111,138546787393625),(1115,122608029384762),(1118,1071983720074961031),(1121,8486344542704291176582),(1124,14966685774),(1126,927828394320977935),(1132,132507124932784),(1133,12322934001327489499150),(1136,8412589094357435801746),(1138,8892393618396201476263),(1139,1071982067452338348),(1140,13356005721448725102634),(1141,11544018974),(1143,139104463192252),(1144,138554774405298),(1145,1085464278964977830),(1146,69823805015486530030190735),(1149,1080994767956623526),(1160,4169450602747650056209),(1164,76473265980763713637466300),(1165,1067475718978773158),(1166,12987016787981905813536),(1167,138553432072316),(1168,1085497266528649392),(1170,12765628834750780792858),(1174,1094503917571219657),(1178,8043492070650799120522),(1182,132506655138007),(1183,102261091672122),(1185,1982636),(1186,1859756),(1200,86446239585456102966550542),(1202,8265123242997524987979),(1203,264946977058585753522872246294),(1204,139100771729578),(1208,711654509138894875),(1211,1884332),(1212,225322920576877649162462814225),(1217,1094503914685292717),(1220,103365838373009),(1221,8781496958631842013354),(1222,16913424579),(1225,1067480120246526125),(1229,264946673646399610962649014289),(1234,117570471193471488694116358),(1235,963872585307906075),(1237,76171108137183319652794510),(1242,8892393618396201476266),(1248,995398333932773533),(1255,1139536614840287388),(1259,1094500068408082604),(1260,32342344752912628957028366),(1261,981871590655615111),(1262,1364644019581943840),(1264,981886983952621703),(1265,8634004053787322966044),(1270,15302271147),(1272,139104463233197),(1273,10551803340134145040398),(1277,1094500068743282847),(1281,16980402365),(1288,138554774421676),(1290,8412719703144340373660),(1294,126458804232282)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1305683 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x16a40a0815f00f9 0x1cfc0028793003e 0x28611b872b00ee 0x168400f87f10fe9) (w 0x1c9c0af88930282 0xb6411b80670cd2 0x224c02e842080cf 0x17942f687930f1a)) (q (w 0x13fc28085a280bb 0x19c197805d0a1a 0x24c16c80a1092a 0x264306405d846e) (w 0x1cf40a0815f02fa 0x19c400280f5003e 0x148420c805d0e52 0x1fc20180930002))) (q (q (w 0x17600a82370796 0xa842d480750ed5 0x5f4191891d0c0a 0x504333847102be) (w 0x1438c8419003e 0x24438a832f0002 0x1bcc38e807f0806 0x5411b83cb00ba)) (q (w 0x5f404c860a80bb 0x6c00f80b502be 0x19bc07a80678e4e 0x1be400084190127) (w 0xf2c03f84030052 0x1fc01440a180ba 0x17602e80a10e32 0x11d42fd82a109e5)))) (q (q (q (w 0x1f042de8535061e 0x125419785e50bd6 0x13a2050c2d91002 0x169421d853900d6) (w 0x3d416c89250b82 0x24740b4863880d7 0x1c0402287930b52 0x1140148742808b)) (q (w 0x1064397867701ea 0x1c843a680010816 0x561e5801500ba 0x19c2022c0890e55) (w 0x1dc3a2405d83c2 0x2594449866880ef 0x15402e40898e52 0x16d4013839a80bb))) (q (q (w 0x3d4431842506aa 0xfec15484c9004f 0x1bd437b86630df2 0x29620c840b0796) (w 0x69411a84e508c5 0x32c00f82a90736 0xfec4b380570e4e 0xf2c39287290cd2)) (q (w 0x1f641c8845a814f 0x2ae29084490896 0x2040e789dd03ed 0x118400f819f0366) (w 0x2272058c5210646 0x1002059c49b0962 0xbf421f83070262 0xbf4250868e816f))))) (q (q (q (q (w 0xa4c35240b9802a 0xcac03c80268177 0x3d420f80cb072a 0x1bd40358668804f) (w 0x1ae03687290e2a 0x9dc31789d90d1d 0x85c1c388cd0432 0x12cc04d821b00be)) (q (w 0x19202fc4f70802 0x1f403cc15f1312 0x27410b89448183 0x132059c49b0166) (w 0x280c348891b1232 0x1b9c0078441034a 0x1484109809b0802 0x3e20580bb139e))) (q (q (w 0x175402f89191019 0x7c03580bb0a2a 0x148411b83cb001e 0x102c00a89cf0832) (w 0x1360368714801f 0x228c04e8a031231 0x3c05b809f0936 0x2ec00a89cf0a42)) (q (w 0x13c4b0400f8816 0x181c027c555034a 0x22405685a50e4e 0x1bd4325872b0cd2) (w 0x69415c405f8e52 0xe6c0ff81fd005e 0x64c4b080cb00e2 0x1e4c1d983550046)))) (q (q (q (w 0x1f42da85a90aaa 0x273c290807900be 0x1ae205841912e2 0x19a4315816100bd) (w 0x278c1da405f8c96 0x1f42d4879302a6 0x93c28b805f02ca 0x25c405d852100d6)) (q (w 0x17e1e5840b0832 0x16d438c804f0c09 0x59403e88430bbe 0x1bcc38a8667039e) (w 0x106429083cb00be 0xcc315404f8816 0x1c5437a864b0cd2 0x13c00f80030e52))) (q (q (w 0x7f2019c40b0832 0x1c01787ef11c2 0x1c41aa839b0572 0x15543c989610766) (w 0x19bc01385b50b52 0x1c9c0b2807d0df2 0x2ec4e785210796 0x102c0078033016e)) (q (w 0x420c8971002a 0x7c0018726805f 0x3c01980b7005e 0x1c6400a80010816) (w 0x540078033016e 0x239a007c0010816 0xbe10988d9007a 0x1bd4053815f0039)))))) (q (q (q (q (q (w 0x7c20c840b0006 0x40078521005e 0x2cc1fd401d802a 0x132019c3fd011e) (w 0xbc00f8033003a 0x42058521002a 0x165c0e3401d801e 0xc3c07c80f711b6)) (q (w 0x1964338802305b2 0x8e197805d04f2 0x24941cd82a90e79 0xaec01180f5004e) (w 0x1dc1aa87d907f6 0x16a43e0879300ba 0x1e405280a70182 0x102c20c85210796))) (q (q (w 0x400e800f04ce 0x3d40244023802a 0x1ca437a86690112 0xf2c011801f0006) (w 0x8e000840b0832 0x19a013c17d1311 0x1bd433480f50172 0xf621f80bc805f)) (q (w 0xf2c01e80930df1 0x7c001802e8093 0x10641e580230092 0x4205801d001e) (w 0x3bc06782a28047 0x19ec0a2831301e2 0x15543e0860500ea 0x7c2da85a9004e)))) (q (q (q (w 0xcbc21081690576 0x73c31483fb00da 0x1bcc38a871d0cce 0x8c36e868b0e2e) (w 0x10640078267003a 0x541e580010816 0x761d383f0801f 0x8e258808f04c1)) (q (w 0x1c9c02b8323003d 0xbe33486f50e52 0x1361be80bb0755 0x192027c00f00fe) (w 0x420c802f00b2 0x13c1fd82cd0582 0x54007807f0e4a 0x1fc05b8726805f))) (q (q (w 0x1c9a02cc015005e 0x1c9402c83fb125a 0x54007802f00fe 0x107c026800e805f) (w 0xc00f404d805e 0x429087df0426 0x99c3d783fb005e 0x166007804d002a)) (q (w 0x16a416c80f50ea9 0xc8c39e86f90cde 0xc20c801f0182 0xb3416080590002) (w 0x13413387af07f6 0x107c00a800f0796 0x12400f4059805e 0x8c00084190006))))) (q (q (q (q (w 0x107c02c804d07fa 0x8e0078015005e 0x199c0b480b10e31 0xb0431480010832) (w 0x1c6c02783fb059a 0x7438a86f30796 0x8c00a800f0e2e 0x12605b8718805f)) (q (w 0x1241fd892d0e31 0x8c38b801d005e 0x54a007c00f002a 0x8c43da401581da) (w 0xa3c14884010816 0x30410989b4803b 0x1b411f801f035e 0x16943c985390b52))) (q (q (w 0x148424486e9124a 0x145c1fc88950dc2 0x3d400e898d0a2a 0x139c041821f0cc2) (w 0x9fc36f86d709de 0xa0413e86e30522 0xf2c0078283051a 0x7627e8864801f)) (q (w 0x100c011c40b0015 0x92c0dc8690805f 0x126094812d1382 0xb64026c3311131) (w 0x1b3432f85fd0d8e 0x16c01b80490d82 0x1260af84b30796 0x50a027c1c30d71)))) (q (q (q (w 0x3744114059812a 0x40c0c8405b8352 0x14e3b785f100a6 0x28441c580490355) (w 0x26c1ff86e70882 0x12dc205841911b2 0x12600782b70426 0x24f402ec0050d8d)) (q (w 0x3c0178049003e 0x17c2024c00f0d96 0x2ac50880470252 0x17e030825b1006) (w 0x1b12024c02f0092 0xbc007804900be 0x179428285fa8093 0x170c2de878d0b9a))) (q (q (w 0x118a02fc32f092a 0x18626082b5034e 0x8a40818191048d 0x1cba027c1c3009e) (w 0x16c0294045808a 0x19fc01d818880cf 0x1842dd83650ace 0x6340e886e7106a)) (q (w 0x17c42784790876 0x1b1c16c84950142 0x1b0436686d30d9e 0xee26081ef0796) (w 0xad40d3847108c1 0x130401d825b009e 0x1400f403b80fe 0x96c029406b8d8e))))))) (q (q (q (q (q (q (w 0x1fc048803b00d6 0x16c017800f0092 0x1fc048803b00d6 0xee024802f001e) (w 0x69c03084710b6d 0x1aaa027c25b009e 0x24438a804f000a 0x3c01d86c500fe)) (q (w 0x132017c049005e 0x74365403b82d6 0xbc22086e7001e 0x1cec01486ca803b) (w 0xa6007801d097a 0xa400f802300b9 0xe0c18a4023801e 0x22c011402986ee))) (q (q (w 0x1a644b4401d803a 0xd94271802384ba 0x12612f8982805f 0x7402489cf1429) (w 0x9a024c4190816 0x1e4c1a4864104ce 0x24fc0b484250b52 0xec00f85fd0c3e)) (q (w 0x1064363865f0006 0xf2c16c80010816 0x2dc36540278d82 0x9c36680010816) (w 0x136007801d0d8a 0x134019803d0d95 0x102c3638003003e 0x9c36680010a42)))) (q (q (q (w 0xe00e800f0d8a 0x110422b83ab0735 0xbc06a80310b12 0x89441980bb0046) (w 0x442013c25d0052 0x102c20c80271382 0xc112801d0002 0x2204442813c804f)) (q (w 0x8944b481c50a46 0x14c06e80868053 0x714014804900ce 0x9744b480270836) (w 0xe00e8003044a 0xa0c14088470d7d 0x642001c00f0006 0x3e11a87ef01aa))) (q (q (w 0x1c4200ec3d900e5 0x6ec0fc402780fe 0x23ec2218943041a 0x131c3a084c1034a) (w 0x9c396806d003e 0xf4407a80588053 0x6e43a787470da2 0x250c0b489f10376)) (q (w 0x1c7c33a80710c6e 0x106447981fd0dfe 0x40d284170822 0x84c25b87410e22) (w 0x1b400f80290e96 0x204a014c0270e5a 0x266c334402f801a 0x272019c6070e52))))) (q (q (q (q (w 0x1bc2024c48905f6 0x7f2026c40d0816 0x2a027c52103fe 0x5843828665081e) (w 0x75c323862702de 0x1c12005c15f0a92 0x2029c00b10ae 0x59c332805b881e)) (q (w 0x2c301862700a6 0xee16c803a8017 0x8f424981af0919 0x9ca029c2570f92) (w 0x227403d405d93da 0x19e29088e680c3 0x8340dc82591315 0x1f0c214406b8a42))) (q (q (w 0x1de1c080c880e7 0x89400f80050e59 0x23ec3a0400580d6 0x1484117846b0886) (w 0x16002822513e2 0x1600282251285 0x113c0cd88651285 0x9b4123407b8892)) (q (w 0x19e0358067100a 0x1ae347806d10f9 0x1c1404086a90de9 0x11dc2e285550286) (w 0x11439688f10876 0x57c0d780e70a42 0x53400d87290cd2 0x91c0df824d00ba)))) (q (q (q (w 0x1ec033806b04b2 0xe6c3824045800a 0x8441188c308ae 0x24d44ed83ab0186) (w 0x13dc4e080bb0046 0xee428d88ef0a3e 0x1740a681df0f62 0x1ac12c8247049a)) (q (w 0x86002807b00ce 0x114441182ef0e09 0x135c054872d11e2 0x148400d8021008a) (w 0x5340ec81df0f62 0x1ac12c824700ba 0x1403d824d00ce 0x1403d8067003e))) (q (q (w 0x6d43548002800b 0x51433240038a42 0x1eac00dc0cb029e 0x117427085530f5a) (w 0x13c283807108ca 0x16b40d285550bba 0x1484212870b0b6a 0x1eac4fd402189e2)) (q (w 0xb24010815f00f2 0x147c1e587fd0006 0x239a010c7af0a36 0x151a011c52104da) (w 0x99c01189cf0822 0x186a010c02104ca 0x84414480171222 0x148447382010426)))))) (q (q (q (q (q (w 0x8e0108493089a 0x1bac28a80c900c5 0x34017874109d2 0x61425084410022) (w 0x8340ef81fb02a2 0x1c2a006c7ab0a42 0x5440068097082e 0x148410681df03f6)) (q (w 0xc43a0400d8f56 0x2142c084410e16 0x8bc0d181fb001a 0x246c4c984a103be) (w 0x14840108023041a 0x2344d58988801b 0x57c290812702ca 0x2f40af80b48023))) (q (q (w 0x440d58173128a 0x2322010c01f02be 0x5c47580f50132 0x1f640d28740802f) (w 0x1c41aa88e703fa 0x5c3bb80550422 0x16d42aa852111d6 0xe8c21285a90f26)) (q (w 0x1a7c1e886a30c36 0x7c00680211106 0x1449f4017800a 0x12344c986ca8047) (w 0xed436682d50376 0xbe29080eb0692 0x6ec0fc81a50d95 0xe2c2fe803b0d9a)))) (q (q (q (w 0x106432f802f0c82 0x83429086c3116e 0x8bc0dd834e805f 0x148402781fb034a) (w 0xba018c20d0336 0x8c21285a90f26 0x3401086d307a2 0x8e002801f002e)) (q (w 0x76c0fc81a50e15 0x8342908273005f 0xc4388403b8832 0x3420c803b02a2) (w 0x69401887408077 0x1160cd800d009e 0xc9c18883a300e5 0x136433182d90c2e))) (q (q (w 0xfb44c984170ce2 0x834290866f0cca 0x264c286874280ab 0xc9c28084d90926) (w 0x179c2d48427084a 0x1543bb854d0eb2 0x23a202ac20d0a42 0x22bc3198063835e)) (q (w 0xfc0fc843b0eba 0xe8c31881a5017a 0x16a4449842505aa 0x15343ac87c70fee) (w 0xa410685210eee 0xec022807100aa 0x17c0314067801a 0x19c40fc843b0cc6))))) (q (q (q (q (w 0xfb40d280bd082e 0x19dc33786730cca 0x34290805500ce 0x114038803b041a) (w 0x16a448f803880ab 0x1f84176838b0eb2 0x34002805507a2 0x11403883ad0076)) (q (w 0x3401080170046 0x1c2a00bc005003e 0x1841e34021943a 0x11ec47482d50e1e) (w 0x10ec07389a709ca 0x6c47a8143046a 0x104433287130e1a 0x5444c685210826))) (q (q (w 0xdec1c0839a8037 0x66409b82b50192 0x50c118822701ce 0x199c001800f12c2) (w 0x26340cd801b0e06 0x76c0d7835d1326 0x6940fc81bb03ba 0x1b12007c1510a42)) (q (w 0x15542de800f0036 0x57c21285b50b52 0x76c0dd827300e2 0xc40fc81cf035e) (w 0xa40108993034a 0x3e106819b0a42 0x460af81ab0021 0x3e002800d001d)))) (q (q (q (w 0x27841cd8077026d 0x392003c0070e06 0x16d406380350a8a 0x269421481370d12) (w 0xf6c2ef833101ce 0x1b64313860307ba 0x1b0c38987070d0e 0x139400384110cca)) (q (w 0xb445e802b046a 0x49405180970032 0x54401485250716 0x76c0ee8273039e) (w 0x694027835d03f2 0x44106819b0a42 0x77c47240078796 0x82008c04f03f6))) (q (q (w 0x3400b800f000e 0x1c9a003c1ef000a 0x14840ed81f9034a 0x1c12006c007041a) (w 0x15343fb87510266 0x1044382400f8eee 0x1ca40078715002f 0x5440d781bb0cd2)) (q (w 0x13c0fc843b00e2 0x57c39381a5017a 0x66c290800d04e6 0x1400386c7041a) (w 0x66c2908010801b 0x1c00b400f841a 0x1ca416c86ee8023 0x76c0dd86f500f2)))))))) (q (q (q (q (q (q (w 0x13640fc83270632 0x8340cd852111ca 0x4ec006800f00e2 0x1400386c701ea) (w 0x1c9c20c89930cd2 0x1c00887150e0a 0x6bc16a801c800f 0x36290848b0912)) (q (w 0x5cc4a280bd12ed 0x7a003c00703de 0x3e20c8007017e 0x147a008c06d0cd1) (w 0x224c3f082650942 0x15c394803f05aa 0x1c5439680030e4e 0x15343e387050822))) (q (q (w 0x1b1c325816113e6 0xe37a80810c56 0x10c416a803f0e59 0x181c38a803301ea) (w 0x1d4c0328727002e 0x1b1c37a80030716 0x105c3824003803e 0x1b4395806b0006)) (q (w 0x1c00f800f0022 0x10c3254003800a 0x57c032816110c2 0xc00f800f0022) (w 0x248200bc0070c56 0x1a3c10b849d0092 0x15c394889b087e 0x1c9c39686f50e2a)))) (q (q (q (w 0x5c38284170822 0x3c00885210d8e 0xc0028007003e 0xe003801f00da) (w 0x266c3864005809a 0x2003c6650c06 0x11240804005800a 0x1e0058006801f)) (q (w 0x2001c0030001 0x147a008c0030812 0x102c332401784de 0x4001817b0033) (w 0x102c0c086468037 0x1b0a00ec15f109a 0x1c2c21f8053108e 0xd5416a870d0e22))) (q (q (w 0x3ac4258887076a 0x179c389864707b2 0x742a687990f8e 0x14381860300ea) (w 0x6c0c181810022 0xc000840b0a42 0xf5c1ea855e8043 0x11d40e982f48047)) (q (w 0x1db419680228053 0x8e07582d900b2 0x84001842d002d 0x444eb40178002) (w 0xc21687a70816 0x8400b84a10002 0xc000840b0e22 0x6340148750802f))))) (q (q (q (q (w 0x1db42dc85c90fee 0x3ac16c80230a9a 0x1c1c323870d003a 0x1436c87030c06) (w 0x60c0c0815f0022 0x102c01085090036 0x131c00b80030002 0x191c056870c803b)) (q (w 0x60c381870f0c06 0x5c00e81810816 0x44001801b0002 0x102c3014017800a) (w 0x1400b80750002 0x5e00181830036 0x154c10687f304e5 0x4205852100e2))) (q (q (w 0x6200dc0170006 0x1400d801f0102 0x660018001081e 0x2434880df0469) (w 0x102c01b801305f2 0xc1a680010a42 0x2ba004c00300b6 0x218400481e703d2)) (q (w 0x5c001834d0436 0x248429084068013 0x7a43e7804709b2 0x9ca009c21704e6) (w 0x6e00b821708de 0xb5416c87e30e19 0x12c4b08664803b 0x1c0a010c5950aaa)))) (q (q (q (w 0x1bc0108311003a 0x7c290840b081e 0x4c193801b0002 0x11c437821704e6) (w 0x640088003000a 0x102c2a98009002e 0x154a004c0030002 0x4e00180010816)) (q (w 0x9a00cc40b0e21 0x66c12c805d0ede 0x4e00980170006 0x9200cc0190005) (w 0x10c40d7870b05aa 0x81c07a800712f2 0x180c38786c30016 0x103c20580078e06))) (q (q (w 0x4400980090006 0x102c3328019000a 0x154a005c003081e 0x5c001840b0356) (w 0x2401e81408037 0x7638580170026 0xc005801f0816 0x2e001840b0e22)) (q (w 0x262400d802f04d5 0xc20585210422 0x5c00580130a12 0xc20585488037) (w 0xa6427e400b8016 0x179416a80150082 0x3424985130f3a 0xf64034870d087e)))))) (q (q (w 0x1c0c361864704ae 0x103c20580050e16 0x4428480090006 0x2c009801b003e) (w 0x2e001840b0e22 0x5c008805113ad 0x1c001840b001e 0x2400887130cca)) (w 0xc207840b0026 0x1600c80050016 0x1400f801d0031 0x80030816))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1.H3 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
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
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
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
  have Z1799 := (m.sepC 35 (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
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
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1990 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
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
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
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
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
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
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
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
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  intro h55 h59 h60 h91 h92 h96 h123 h125 h128
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u27 := (R u91 Z1341 91)
  have u28 := (R u92 Z1394 92)
  have u90 := (R u96 (R u92 (R u91 Z1421 91) 92) 96)
  have u84 := (R u96 (R u92 (R u91 Z1425 91) 92) 96)
  have u76 := (R u96 (R u92 (R u91 Z1426 91) 92) 96)
  have u124 := (R u96 (R u92 (R u91 Z1427 91) 92) 96)
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u59 Z3233 59) 63)
  have u61 := (R u63 (R u59 Z3237 59) 63)
  have u47 := (R u63 (R u59 Z3242 59) 63)
  have u31 := (R u63 (R u59 Z3243 59) 63)
  have u2 := Z3893
  have u66 := Z3894
  have u95 := (R u127 (R u96 (R u91 Z1586 91) 96) 127)
  have u57 := (R u63 (R u60 (R u59 Z3019 59) 60) 63)
  have u51 := (R u63 (R u60 (R u59 Z3023 59) 60) 63)
  have u43 := (R u63 (R u60 (R u59 Z3024 59) 60) 63)
  have good : Claims4 f s1305683 := ⟨⟨⟨⟨⟨(R u1 Z9 1),Z1182,Z2377,Z3906⟩,⟨Z320,(R u98 (R u65 Z1694 65) 98),Z2732,Z3992⟩,⟨Z648,(R u98 Z1942 98),(R u60 (R u59 Z3074 59) 60),Z4113⟩,⟨(R u96 Z819 96),(R u98 Z2158 98),Z3620,(R u96 Z819 96)⟩⟩,⟨⟨(R u1 Z104 1),(R (R Z1259 u27 27) u57 57),(R (R Z2456 u47 47) u64 64),(R Z3926 u76 76)⟩,⟨Z353,Z1746,Z2788,Z4018⟩,⟨Z671,Z2008,(R u127 Z3260 127),Z4132⟩,⟨(R (R Z941 u27 27) u51 51),Z2223,Z3738,(R (R Z941 u27 27) u51 51)⟩⟩,⟨⟨(R u1 Z205 1),Z1478,Z2537,Z3945⟩,⟨(R u65 Z449 65),(R u98 Z1827 98),(R u127 Z2850 127),Z4053⟩,⟨(R (R Z747 u31 31) u47 47),Z2047,Z3399,(R (R Z4155 u51 51) u57 57)⟩,⟨Z1059,Z2324,Z3806,Z1059⟩⟩,⟨⟨Z276,Z1536,(R Z2645 u123 123),Z3968⟩,⟨(R Z588 u28 28),Z1886,Z2947,Z4086⟩,⟨Z778,Z2102,Z3500,Z778⟩,⟨(R u82 Z1113 82),Z2357,Z3866,(R u82 Z1113 82)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1198,(R u127 Z2411 127),Z3911⟩,⟨Z331,(R u34 Z1723 34),(R Z2747 u125 125),(R Z3996 u43 43)⟩,⟨Z654,(R u98 Z1949 98),Z3177,(R Z4117 u43 43)⟩,⟨(R u18 (R u1 Z836 1) 18),Z2166,Z3644,(R u18 (R u1 Z836 1) 18)⟩⟩,⟨⟨(R u65 Z126 65),Z1280,(R (R Z2460 u47 47) u64 64),(R Z3930 u76 76)⟩,⟨Z400,Z1780,Z2799,(R Z4023 u43 43)⟩,⟨Z701,Z2013,Z3319,Z4136⟩,⟨(R u91 Z963 91),(R (R Z2273 u76 76) u124 124),Z3758,(R u91 Z963 91)⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z1496 u95 95) u125 125),(R u98 (R u82 Z2577 82) 98),Z3951⟩,⟨(R (R (R Z509 u66 66) u76 76) u90 90),(R u98 Z1837 98),Z2872,Z4058⟩,⟨Z751,Z2054,Z3458,Z4161⟩,⟨Z1072,(R Z2328 u125 125),Z3816,Z1072⟩⟩,⟨⟨Z287,Z1546,(R u60 Z2665 60),Z3972⟩,⟨Z621,Z1894,(R (R Z2960 u123 123) u125 125),Z4094⟩,⟨Z784,Z2112,Z3536,Z784⟩,⟨(R u82 Z1120 82),Z2362,Z3875,(R u82 Z1120 82)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u96 Z1216 96),(R u127 Z2420 127),(R Z3915 u57 57)⟩,⟨Z341,(R u98 Z1732 98),(R Z2752 u125 125),Z4004⟩,⟨Z659,(R (R Z1982 u47 47) u55 55),(R (R Z3200 u61 61) u64 64),(R (R Z4121 u43 43) u57 57)⟩,⟨(R u82 (R u65 Z862 65) 82),Z2207,Z3684,(R u82 (R u65 Z862 65) 82)⟩⟩,⟨⟨Z139,(R u92 (R u91 Z1370 91) 92),Z2479,(R (R Z3934 u51 51) u76 76)⟩,⟨(R u1 Z408 1),Z1790,(R u127 Z2834 127),Z4027⟩,⟨Z719,Z2020,Z3327,(R Z4141 u51 51)⟩,⟨Z1025,(R (R Z2297 u47 47) u61 61),Z3762,Z1025⟩⟩,⟨⟨(R u65 Z233 65),Z1506,Z2624,Z3956⟩,⟨(R u91 Z550 91),(R u98 Z1841 98),(R (R Z2884 u55 55) u64 64),(R Z4062 u57 57)⟩,⟨Z759,Z2059,Z3464,Z759⟩,⟨(R u18 Z1081 18),Z2332,Z3828,(R u18 Z1081 18)⟩⟩,⟨⟨Z300,(R u96 (R u92 Z1649 92) 96),(R (R Z2699 u84 84) u124 124),Z3976⟩,⟨Z632,Z1901,Z2965,(R Z4103 u43 43)⟩,⟨Z792,(R u34 Z2126 34),Z3543,Z792⟩,⟨(R (R Z1151 u31 31) u55 55),Z2367,Z3881,(R (R Z1151 u31 31) u55 55)⟩⟩⟩,⟨⟨⟨Z88,Z1224,(R u127 Z2427 127),(R Z3920 u76 76)⟩,⟨Z349,(R u98 Z1739 98),Z2779,Z4010⟩,⟨Z667,Z1993,(R (R Z3224 u125 125) u128 128),(R Z4127 u51 51)⟩,⟨(R u82 Z902 82),(R Z2219 u123 123),Z3703,(R u82 Z902 82)⟩⟩,⟨⟨(R (R (R Z193 u66 66) u76 76) u84 84),(R (R Z1469 u31 31) u61 61),(R Z2486 u128 128),(R Z3939 u76 76)⟩,⟨(R u65 Z437 65),Z1795,(R u127 Z2843 127),(R Z4031 u57 57)⟩,⟨Z723,Z2040,Z3339,(R Z4148 u57 57)⟩,⟨Z1051,Z2306,Z3773,Z1051⟩⟩,⟨⟨Z244,(R u96 Z1528 96),Z2639,Z3961⟩,⟨Z556,Z1866,(R Z2909 u128 128),(R Z4081 u43 43)⟩,⟨(R Z774 u95 95),Z2091,Z3489,(R Z774 u95 95)⟩,⟨(R u82 Z1103 82),Z2339,Z3832,(R u82 Z1103 82)⟩⟩,⟨⟨Z314,(R u34 (R u1 Z1668 1) 34),(R (R Z2724 u55 55) u61 61),Z3981⟩,⟨Z638,(R u34 Z1924 34),(R (R Z3013 u90 90) u124 124),(R Z4108 u51 51)⟩,⟨(R u96 Z811 96),(R u98 Z2151 98),Z3594,(R u96 Z811 96)⟩,⟨(R Z1177 u95 95),Z2371,Z3899,(R Z1177 u95 95)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1186,Z2378,(R Z3907 u43 43)⟩,⟨Z328,(R u98 (R u65 Z1695 65) 98),Z2736,Z3993⟩,⟨Z650,(R u98 Z1943 98),(R u60 (R u59 Z3079 59) 60),(R Z4114 u43 43)⟩,⟨(R u96 Z823 96),(R u98 Z2160 98),Z3632,(R u96 Z823 96)⟩⟩,⟨⟨(R u65 Z115 65),(R u91 Z1273 91),(R Z2457 u47 47),(R Z3927 u76 76)⟩,⟨Z375,(R (R Z1770 u43 43) u51 51),Z2793,Z4020⟩,⟨Z693,Z2009,(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128),Z4133⟩,⟨(R u91 Z960 91),(R u60 Z2242 60),Z3739,(R u91 Z960 91)⟩⟩,⟨⟨(R u1 Z207 1),Z1490,Z2539,Z3948⟩,⟨(R u65 Z450 65),(R u98 Z1828 98),(R u127 Z2852 127),(R Z4054 u43 43)⟩,⟨(R (R Z748 u31 31) u47 47),Z2051,Z3434,(R Z4157 u51 51)⟩,⟨Z1063,(R Z2325 u125 125),Z3808,Z1063⟩⟩,⟨⟨Z281,(R u96 Z1540 96),(R Z2646 u123 123),Z3969⟩,⟨(R Z590 u28 28),Z1887,Z2948,Z4090⟩,⟨Z779,Z2103,Z3505,Z779⟩,⟨(R u82 Z1114 82),Z2358,Z3868,(R u82 Z1114 82)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1201,(R u127 Z2414 127),(R Z3912 u51 51)⟩,⟨Z333,(R u34 (R Z1729 u2 2) 34),(R Z2748 u125 125),Z3997⟩,⟨Z656,Z1955,Z3196,(R (R Z4118 u43 43) u51 51)⟩,⟨(R u18 (R u1 Z838 1) 18),Z2198,Z3651,(R u18 (R u1 Z838 1) 18)⟩⟩,⟨⟨(R u65 Z127 65),(R Z1286 u90 90),(R Z2461 u64 64),(R Z3931 u76 76)⟩,⟨Z402,Z1781,Z2800,Z4024⟩,⟨Z707,Z2016,Z3321,Z4137⟩,⟨(R Z966 u84 84),(R (R Z2275 u76 76) u124 124),Z3759,(R Z966 u84 84)⟩⟩,⟨⟨(R u65 Z225 65),(R (R Z1497 u95 95) u125 125),(R u98 (R u82 Z2583 82) 98),Z3952⟩,⟨Z512,(R u98 Z1838 98),(R (R Z2880 u55 55) u64 64),(R Z4059 u51 51)⟩,⟨Z752,Z2055,Z3460,(R Z4162 u57 57)⟩,⟨Z1074,Z2329,Z3823,Z1074⟩⟩,⟨⟨Z288,(R Z1551 u90 90),Z2679,Z3973⟩,⟨Z622,Z1898,(R (R Z2961 u123 123) u125 125),Z4096⟩,⟨Z786,Z2115,Z3538,Z786⟩,⟨(R u82 Z1121 82),Z2363,Z3877,(R u82 Z1121 82)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u96 Z1217 96),(R u127 Z2422 127),Z3917⟩,⟨Z344,(R u98 Z1735 98),Z2753,(R Z4005 u51 51)⟩,⟨Z660,(R (R Z1983 u47 47) u55 55),(R (R Z3201 u61 61) u64 64),(R Z4123 u43 43)⟩,⟨(R u82 (R u65 Z864 65) 82),Z2211,Z3686,(R u82 (R u65 Z864 65) 82)⟩⟩,⟨⟨Z141,(R u92 (R u91 Z1375 91) 92),(R Z2482 u128 128),(R Z3935 u76 76)⟩,⟨(R u1 Z424 1),Z1791,(R u127 Z2837 127),(R Z4028 u51 51)⟩,⟨Z720,Z2021,Z3328,(R Z4142 u51 51)⟩,⟨Z1038,(R (R Z2299 u47 47) u61 61),Z3763,Z1038⟩⟩,⟨⟨(R u65 Z237 65),Z1507,Z2632,Z3957⟩,⟨Z551,Z1850,Z2901,Z4064⟩,⟨Z763,Z2060,Z3465,Z763⟩,⟨(R u18 Z1083 18),Z2333,Z3829,(R u18 Z1083 18)⟩⟩,⟨⟨Z308,(R (R u96 (R Z1656 u95 95) 96) u128 128),Z2719,Z3977⟩,⟨Z633,Z1903,(R u60 Z2977 60),Z4104⟩,⟨Z795,(R u34 Z2137 34),Z3553,Z795⟩,⟨(R (R Z1153 u31 31) u55 55),Z2368,(R Z3895 u76 76),(R (R Z1153 u31 31) u55 55)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u96 Z1228 96),(R u127 Z2428 127),(R Z3921 u76 76)⟩,⟨Z350,(R u98 Z1740 98),Z2781,(R Z4011 u57 57)⟩,⟨Z668,Z1996,(R (R Z3225 u125 125) u128 128),Z4128⟩,⟨(R u82 Z912 82),(R Z2220 u123 123),Z3706,(R u82 Z912 82)⟩⟩,⟨⟨Z194,(R (R Z1470 u31 31) u61 61),Z2488,Z3940⟩,⟨(R u65 Z443 65),Z1799,(R u127 Z2846 127),Z4033⟩,⟨Z724,Z2041,Z3372,Z4152⟩,⟨Z1053,Z2307,Z3774,Z1053⟩⟩,⟨⟨Z247,(R u96 Z1529 96),(R Z2641 u123 123),Z3962⟩,⟨(R u91 Z557 91),Z1868,(R Z2910 u128 128),(R Z4082 u43 43)⟩,⟨(R Z775 u95 95),Z2093,Z3495,(R Z775 u95 95)⟩,⟨(R u82 Z1107 82),Z2341,Z3854,(R u82 Z1107 82)⟩⟩,⟨⟨Z315,(R u34 (R u1 Z1669 1) 34),(R (R Z2726 u55 55) u61 61),Z3982⟩,⟨Z645,(R u98 Z1932 98),(R (R Z3015 u90 90) u124 124),Z4109⟩,⟨(R u96 Z813 96),(R u98 Z2152 98),Z3595,(R u96 Z813 96)⟩,⟨(R Z1179 u95 95),Z2374,Z3900,(R Z1179 u95 95)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1189,Z2379,Z3908⟩,⟨Z329,(R u34 Z1719 34),Z2738,Z3994⟩,⟨Z652,(R u98 Z1944 98),(R u60 Z3085 60),(R Z4115 u43 43)⟩,⟨(R Z825 u76 76),(R u98 Z2161 98),Z3633,(R Z825 u76 76)⟩⟩,⟨⟨(R u65 Z118 65),(R u91 Z1274 91),(R (R Z2458 u47 47) u64 64),(R Z3928 u76 76)⟩,⟨Z377,Z1777,Z2794,Z4021⟩,⟨Z694,Z2010,Z3317,Z4134⟩,⟨(R u91 Z961 91),Z2250,Z3741,(R u91 Z961 91)⟩⟩,⟨⟨(R u1 Z211 1),(R Z1494 u95 95),(R u34 (R u18 Z2551 18) 34),Z3949⟩,⟨(R u65 Z452 65),(R u98 Z1829 98),Z2855,Z4055⟩,⟨(R (R Z749 u31 31) u47 47),Z2052,Z3439,Z4158⟩,⟨Z1064,(R Z2326 u125 125),Z3809,Z1064⟩⟩,⟨⟨Z282,(R u96 Z1541 96),Z2647,(R Z3970 u43 43)⟩,⟨(R Z591 u28 28),Z1888,Z2958,(R Z4091 u51 51)⟩,⟨Z781,Z2106,Z3506,Z781⟩,⟨(R u82 Z1115 82),Z2359,Z3873,(R u82 Z1115 82)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u96 Z1210 96),(R u127 Z2416 127),Z3913⟩,⟨Z334,(R u98 Z1730 98),(R Z2750 u125 125),Z3998⟩,⟨Z657,Z1958,(R (R Z3198 u61 61) u64 64),(R Z4119 u43 43)⟩,⟨(R u18 (R u1 Z840 1) 18),Z2200,Z3680,(R u18 (R u1 Z840 1) 18)⟩⟩,⟨⟨(R u65 Z128 65),(R u18 Z1293 18),Z2465,(R Z3932 u76 76)⟩,⟨Z403,Z1782,Z2802,Z4025⟩,⟨Z713,Z2018,Z3323,(R Z4138 u57 57)⟩,⟨(R u18 Z971 18),Z2276,Z3760,(R u18 Z971 18)⟩⟩,⟨⟨(R u65 Z231 65),(R (R Z1499 u95 95) u125 125),(R u98 (R u82 Z2586 82) 98),Z3954⟩,⟨Z513,(R u98 Z1839 98),(R (R Z2881 u55 55) u64 64),Z4060⟩,⟨Z754,Z2057,Z3462,Z4164⟩,⟨Z1075,Z2330,Z3826,Z1075⟩⟩,⟨⟨Z293,(R u96 (R u92 Z1643 92) 96),(R (R Z2695 u84 84) u124 124),Z3974⟩,⟨Z628,Z1899,(R Z2962 u123 123),(R Z4097 u57 57)⟩,⟨Z788,Z2117,Z3540,Z788⟩,⟨Z1126,Z2364,Z3878,Z1126⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u96 Z1222 96),(R u127 Z2424 127),(R Z3918 u76 76)⟩,⟨Z347,(R u98 Z1736 98),Z2755,(R Z4006 u51 51)⟩,⟨Z665,Z1986,Z3220,Z4124⟩,⟨(R u82 (R u65 Z866 65) 82),Z2214,Z3688,(R u82 (R u65 Z866 65) 82)⟩⟩,⟨⟨Z159,(R (R (R u91 Z1393 91) u95 95) u123 123),(R Z2484 u128 128),(R Z3936 u76 76)⟩,⟨(R u1 Z426 1),Z1792,(R u127 Z2840 127),Z4029⟩,⟨Z721,Z2031,Z3335,Z4144⟩,⟨Z1043,(R (R Z2300 u47 47) u61 61),Z3764,Z1043⟩⟩,⟨⟨(R u65 Z238 65),Z1509,Z2633,(R Z3958 u57 57)⟩,⟨(R u91 Z554 91),Z1852,(R Z2906 u128 128),Z4079⟩,⟨(R Z771 u95 95),Z2064,Z3467,(R Z771 u95 95)⟩,⟨(R u18 Z1087 18),Z2336,Z3830,(R u18 Z1087 18)⟩⟩,⟨⟨Z309,(R u34 (R u1 Z1663 1) 34),(R (R Z2721 u55 55) u61 61),(R Z3978 u57 57)⟩,⟨Z634,(R u34 Z1917 34),(R u60 Z2978 60),Z4105⟩,⟨(R u96 Z806 96),(R u98 Z2145 98),Z3589,(R u96 Z806 96)⟩,⟨(R (R Z1154 u31 31) u55 55),Z2369,Z3896,(R (R Z1154 u31 31) u55 55)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z1231 u84 84),Z2430,(R Z3922 u76 76)⟩,⟨Z351,(R u98 Z1742 98),Z2783,(R Z4012 u57 57)⟩,⟨Z669,Z2005,(R (R Z3226 u125 125) u128 128),Z4129⟩,⟨(R (R (R u82 (R Z916 u66 66) 82) u84 84) u90 90),(R Z2221 u123 123),Z3733,(R (R (R u82 (R Z916 u66 66) 82) u84 84) u90 90)⟩⟩,⟨⟨(R u1 Z195 1),(R (R Z1471 u31 31) u61 61),(R (R Z2512 u51 51) u57 57),Z3942⟩,⟨(R u65 Z446 65),(R u34 Z1810 34),(R u127 Z2847 127),Z4051⟩,⟨Z735,Z2042,Z3375,(R Z4153 u51 51)⟩,⟨Z1057,Z2309,Z3801,Z1057⟩⟩,⟨⟨(R Z270 u2 2),(R u96 Z1530 96),(R Z2642 u123 123),Z3963⟩,⟨(R u91 Z558 91),Z1880,(R Z2911 u128 128),Z4083⟩,⟨(R Z776 u95 95),Z2096,Z3496,(R Z776 u95 95)⟩,⟨(R u82 Z1108 82),Z2343,Z3860,(R u82 Z1108 82)⟩⟩,⟨⟨Z317,(R u98 (R u65 Z1689 65) 98),Z2727,Z3985⟩,⟨Z646,(R u98 Z1936 98),(R (R Z3017 u90 90) u124 124),Z4110⟩,⟨(R u96 Z817 96),(R u98 Z2154 98),Z3596,(R u96 Z817 96)⟩,⟨(R Z1180 u95 95),Z2375,Z3902,(R Z1180 u95 95)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1192,Z2380,Z3909⟩,⟨Z330,(R u34 Z1720 34),Z2739,(R Z3995 u43 43)⟩,⟨Z653,(R u98 Z1948 98),(R (R u60 (R Z3097 u28 28) 60) u64 64),(R Z4116 u43 43)⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z2163 98),Z3639,(R u18 (R u1 Z833 1) 18)⟩⟩,⟨⟨(R u65 Z125 65),(R u91 Z1277 91),(R (R Z2459 u47 47) u64 64),(R (R Z3929 u43 43) u76 76)⟩,⟨Z388,Z1778,Z2795,Z4022⟩,⟨Z695,Z2011,Z3318,(R Z4135 u51 51)⟩,⟨Z962,Z2254,Z3756,Z962⟩⟩,⟨⟨(R u1 Z212 1),(R (R Z1495 u95 95) u125 125),(R u34 (R u18 Z2560 18) 34),(R Z3950 u43 43)⟩,⟨Z459,(R u98 Z1836 98),Z2859,Z4056⟩,⟨(R (R Z750 u31 31) u47 47),Z2053,Z3456,(R Z4159 u57 57)⟩,⟨Z1070,(R Z2327 u125 125),Z3810,Z1070⟩⟩,⟨⟨Z283,(R u96 Z1542 96),(R u60 Z2664 60),Z3971⟩,⟨Z618,Z1893,(R (R Z2959 u123 123) u125 125),(R Z4092 u51 51)⟩,⟨Z782,Z2109,Z3525,Z782⟩,⟨(R u82 Z1119 82),Z2361,Z3874,(R u82 Z1119 82)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1212,(R u127 Z2418 127),Z3914⟩,⟨Z335,(R u98 Z1731 98),(R Z2751 u125 125),Z4000⟩,⟨Z658,(R (R Z1979 u47 47) u55 55),(R (R Z3199 u61 61) u64 64),(R Z4120 u43 43)⟩,⟨(R u82 (R u65 Z859 65) 82),Z2205,Z3682,(R u82 (R u65 Z859 65) 82)⟩⟩,⟨⟨(R u65 Z130 65),(R u92 (R u91 Z1369 91) 92),Z2474,(R Z3933 u76 76)⟩,⟨Z405,Z1789,Z2805,Z4026⟩,⟨Z718,Z2019,Z3325,Z4140⟩,⟨Z1023,Z2285,Z3761,Z1023⟩⟩,⟨⟨(R u65 Z232 65),Z1500,(R u98 (R u82 Z2587 82) 98),(R Z3955 u51 51)⟩,⟨Z517,(R u98 Z1840 98),(R (R Z2883 u55 55) u64 64),Z4061⟩,⟨Z757,Z2058,Z3463,(R Z4166 u57 57)⟩,⟨Z1076,Z2331,Z3827,Z1076⟩⟩,⟨⟨(R Z295 u66 66),(R u96 (R u92 Z1644 92) 96),(R (R Z2697 u84 84) u124 124),(R Z3975 u51 51)⟩,⟨Z630,Z1900,(R (R Z2964 u123 123) u125 125),(R Z4098 u57 57)⟩,⟨Z790,(R u34 Z2125 34),Z3542,Z790⟩,⟨Z1129,Z2365,Z3879,Z1129⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),(R u96 Z1223 96),(R u127 Z2425 127),(R Z3919 u76 76)⟩,⟨Z348,(R u98 Z1737 98),Z2778,Z4008⟩,⟨Z666,Z1990,Z3222,Z4126⟩,⟨(R u18 (R Z900 u2 2) 18),(R Z2217 u123 123),Z3697,(R u18 (R Z900 u2 2) 18)⟩⟩,⟨⟨(R (R (R Z191 u66 66) u76 76) u84 84),Z1447,(R Z2485 u128 128),(R (R Z3937 u57 57) u76 76)⟩,⟨(R u65 Z434 65),Z1794,(R u127 Z2841 127),Z4030⟩,⟨Z722,Z2039,Z3337,Z4146⟩,⟨Z1044,(R (R Z2302 u47 47) u61 61),Z3765,Z1044⟩⟩,⟨⟨(R u65 Z239 65),Z1510,Z2636,Z3960⟩,⟨(R u91 Z555 91),Z1854,(R Z2907 u128 128),Z4080⟩,⟨(R Z773 u95 95),(R (R Z2088 u43 43) u57 57),Z3488,(R Z773 u95 95)⟩,⟨(R u18 Z1095 18),Z2338,Z3831,(R u18 Z1095 18)⟩⟩,⟨⟨Z310,(R u34 (R u1 Z1666 1) 34),(R (R Z2722 u55 55) u61 61),Z3980⟩,⟨Z637,(R u34 Z1918 34),Z2997,Z4107⟩,⟨Z807,(R u98 Z2148 98),Z3591,Z807⟩,⟨(R (R Z1155 u31 31) u55 55),Z2370,Z3897,(R (R Z1155 u31 31) u55 55)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1235,Z2435,(R Z3924 u76 76)⟩,⟨Z352,(R u98 (R Z1745 u66 66) 98),Z2787,Z4016⟩,⟨Z670,Z2006,(R (R Z3227 u125 125) u128 128),(R Z4130 u57 57)⟩,⟨Z917,(R Z2222 u123 123),Z3735,Z917⟩⟩,⟨⟨(R u1 Z200 1),(R (R Z1473 u31 31) u61 61),Z2525,Z3943⟩,⟨(R u65 Z447 65),(R u98 Z1826 98),(R u127 Z2849 127),Z4052⟩,⟨(R Z746 u47 47),Z2044,Z3395,(R Z4154 u51 51)⟩,⟨Z1058,(R Z2323 u125 125),Z3803,Z1058⟩⟩,⟨⟨(R Z272 u2 2),Z1535,(R Z2644 u123 123),Z3965⟩,⟨(R Z560 u76 76),Z1881,Z2946,Z4084⟩,⟨Z777,Z2100,Z3498,Z777⟩,⟨(R u82 Z1109 82),Z2345,Z3861,(R u82 Z1109 82)⟩⟩,⟨⟨Z318,(R u98 (R u65 Z1692 65) 98),Z2730,Z3986⟩,⟨Z647,(R u98 Z1937 98),(R u60 (R u59 Z3073 59) 60),(R Z4111 u57 57)⟩,⟨Z818,(R u98 Z2157 98),Z3613,Z818⟩,⟨(R Z1181 u95 95),Z2376,Z3905,(R Z1181 u95 95)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
