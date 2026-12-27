import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1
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
private def s2573744 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 1687630) (lf 90119) (lf 90119)) (lf 1368103) (lf 14027432139) (lf 1695919)) (node (lf 43433863667727) (lf 97318524477583) (lf 7852433491) (lf 136905573990584)) (node (lf 47830836387863) (lf 864792845361676440) (lf 1558296054712582170) (lf 3522875)) (node (lf 120409073868947) (lf 178126521466952) (lf 7047274595) (lf 3219847))) (node (node (node (lf 11208351879) (lf 136351925076026) (lf 11208351879) (lf 11208351879)) (lf 12416524455) (lf 936862535504150670) (lf 7718330451)) (node (lf 7600842271574581174406) (lf 97318524493969) (lf 5973401623) (lf 1139544861982818492)) (node (lf 48932092846103) (lf 846779546229620890) (lf 68725718605901) (lf 3342663)) (node (lf 121506572181645) (lf 1035945575865450695) (lf 13282196222757367775272) (lf 123154966773776))) (node (node (node (lf 1812062219) (lf 123159664394326) (lf 1812062219) (lf 1812062219)) (lf 102815948431499) (lf 123709085573321) (lf 136905641320661)) (node (lf 936845489248256140) (lf 102266662445202) (lf 53332287348761) (lf 3375385)) (node (lf 972878684850667656) (lf 106115557187765) (lf 123709890928797) (lf 3391835)) (node (lf 87421510402190) (lf 15638077641) (lf 15906726115) (lf 136349643374616))) (node (node (node (lf 86321394720907) (lf 136355146301546) (lf 86321394720907) (lf 86321394720907)) (lf 11611234445) (lf 8855446076609772716176) (lf 843863)) (node (lf 12013723795) (lf 12685058197) (lf 136904298930389) (lf 3309863)) (node (lf 50031738707979) (lf 7084401006900703232156) (lf 1585320401323032608) (lf 3391851)) (node (lf 35736342732825) (lf 129207314784459) (lf 139104127639725) (lf 113260301500446)))) (node (node (node (node (lf 1204359) (lf 1884262) (lf 1204359) (lf 1204359)) (lf 96218610196615) (lf 14832771277) (lf 1657386792527921232)) (node (lf 87420906365063) (lf 62125695688749) (lf 7852433429) (lf 1711436585663037532)) (node (lf 87421443301523) (lf 33539064422427) (lf 120410684874907) (lf 3408193)) (node (lf 8043618171440365453450) (lf 14228750536) (lf 6913024039) (lf 3473789))) (node (node (node (lf 13356032135) (lf 123158187999296) (lf 13356032135) (lf 13356032135)) (lf 15637815465) (lf 62127843434569) (lf 134706483716275)) (node (lf 79724190736521) (lf 132504104607917) (lf 119311441748167) (lf 3227907)) (node (lf 101715094462613) (lf 35738222026797) (lf 68725987057741) (lf 3342667)) (node (lf 990878240020267148) (lf 5436416071) (lf 136905372803273) (lf 85772107743256))) (node (node (node (lf 10403029131) (lf 128657491050586) (lf 10403029131) (lf 10403029131)) (lf 129205167022219) (lf 132506252353741) (lf 139104933028053)) (node (lf 5570207763) (lf 7852171315) (lf 53332287234073) (lf 3408159)) (node (lf 17044376608779) (lf 103916399665309) (lf 139103053717661) (lf 3318163)) (node (lf 87421510402190) (lf 15638012041) (lf 15772442827) (lf 102265050841116))) (node (node (lf 112711552966797) (lf 15906250925) (lf 12470512451469814947858) (lf 8121131097)) (node (lf 14161436819) (lf 66524816023605) (lf 123709622395033) (lf 3359023)) (node (lf 102815008792731) (lf 1581121) (lf 123709823844560) (lf 3309933)) (node (lf 53330676293661) (lf 120410416439435) (lf 1080994218401956012) (lf 126454441230366)))) (node (node (node (node (lf 2617368583) (lf 2031736) (lf 2617368583) (lf 2617368583)) (lf 1384489) (lf 14832738445) (lf 16175177905)) (node (lf 113810124972175) (lf 62126769446959) (lf 14832836821) (lf 139104664527069)) (node (lf 118207768879239) (lf 1414162721943142426) (lf 120410617757850) (lf 3547567)) (node (lf 85837127663781805736280076) (lf 47834057990151) (lf 15504007367) (lf 83572547584016))) (node (node (node (lf 92918464454791) (lf 138551351017536) (lf 92918464454791) (lf 92918464454791)) (lf 1400875) (lf 62128917192781) (lf 134156727894194)) (node (lf 114908697059465) (lf 132503030800529) (lf 118761685926086) (lf 3350935)) (node (lf 119309428007063) (lf 68723570860077) (lf 139103322218715) (lf 3490127)) (node (lf 990895282651824268) (lf 7047094345) (lf 1117020816129196200) (lf 105563317338136))) (node (node (node (lf 11476787339) (lf 126458870415456) (lf 11476787339) (lf 11476787339)) (lf 3288703019) (lf 123709085524113) (lf 1117027414004367540)) (node (lf 3422773267) (lf 93091568025198314593337364) (lf 136903762043093) (lf 3178789)) (node (lf 32437539397643) (lf 139100906021021) (lf 9298167940976811344028) (lf 3490145)) (node (lf 53328528793629) (lf 58829979639883) (lf 1941613) (lf 123155772080156))) (node (node (lf 43431850270727) (lf 8707709976289488486540) (lf 133605361377491) (lf 8120901689)) (node (lf 99516339626131) (lf 11511308765289616048152) (lf 8265118743802991411352) (lf 3522863)) (node (lf 102814874558603) (lf 1441187618913386528) (lf 123709823844560) (lf 3482023)) (node (lf 53330676293649) (lf 981897982156300426) (lf 1974503) (lf 138549069316126)))) (node (node (node (node (lf 9597689991) (lf 119859250413626) (lf 9597689991) (lf 9597689991)) (lf 3825606697) (lf 1504246261309063182) (lf 7852679267)) (node (lf 113810124955783) (lf 62126769446953) (lf 14832803989) (lf 139104597410012)) (node (lf 963857191877664914) (lf 102816351084699) (lf 68725987057755) (lf 3293509)) (node (lf 103914386186381) (lf 118210990497927) (lf 62129454243913) (lf 1179664))) (node (node (node (lf 110512261177481) (lf 128656685744206) (lf 110512261177481) (lf 110512261177481)) (lf 58827831861259) (lf 62128917192721) (lf 68727597867123)) (node (lf 114910844559497) (lf 1466419) (lf 118211594469526) (lf 3383707)) (node (lf 828746454143238280) (lf 35738221912093) (lf 139103053766861) (lf 3277139)) (node (lf 1288047087694594062) (lf 14564270279) (lf 1630362445917470794) (lf 123155503644696))) (node (node (node (lf 13624500363) (lf 138553498501216) (lf 13624500363) (lf 13624500363)) (lf 7315365933) (lf 8265082710607389065360) (lf 991335)) (node (lf 10403094675) (lf 16443154611) (lf 123709622509721) (lf 3309861)) (node (lf 32437673615371) (lf 139101174472877) (lf 1843297) (lf 3211625)) (node (lf 35736342749201) (lf 12175328513094859710474) (lf 68727060930605) (lf 136349911810076))) (node (node (lf 25840603750411) (lf 1360113478899417102) (lf 981902380739747986) (lf 136905641107641)) (node (lf 954862087519248530) (lf 106115288604825) (lf 51133398212635) (lf 3211577)) (node (lf 120407194820755) (lf 12953551032) (lf 15705358563) (lf 3342709)) (node (lf 1417385) (lf 5436448843) (lf 1925327) (lf 123156980039726))))) (node (node (node (node (node (lf 155655) (lf 1753174) (lf 155655) (lf 155655)) (lf 56628003282983) (lf 14832738507) (lf 1080992568866095278)) (node (lf 87420906365067) (lf 792729753094504590) (lf 6241853525) (lf 1121530463204868280)) (node (lf 47830836371475) (lf 1116998273120764072) (lf 1558295504352788506) (lf 3277117)) (node (lf 120409073868939) (lf 1679561) (lf 7047274567) (lf 3375485))) (node (node (node (lf 13355835527) (lf 138550948364346) (lf 13355835527) (lf 13355835527)) (lf 15637749927) (lf 1712209) (lf 7718330419)) (node (lf 1187857) (lf 106114751783057) (lf 5839151175) (lf 3162371)) (node (lf 31337759285257) (lf 102816283967642) (lf 51133398229021) (lf 3375433)) (node (lf 121508719730837) (lf 1035941177416278150) (lf 136905372803303) (lf 128652524994576))) (node (node (node (lf 2885902347) (lf 131955757547606) (lf 2885902347) (lf 2885902347)) (lf 129205167038635) (lf 114912858284177) (lf 136905641320629)) (node (lf 936845489248256136) (lf 133052988022930) (lf 66526426882073) (lf 3244315)) (node (lf 972878684850651272) (lf 106115557187757) (lf 139103322218701) (lf 3473755)) (node (lf 10671571094) (lf 14027399305) (lf 15906726091) (lf 138548666662936))) (node (node (node (lf 112709673787531) (lf 138554169589866) (lf 112709673787531) (lf 112709673787531)) (lf 15906218155) (lf 1728595) (lf 1684412238985478230)) (node (lf 14161207443) (lf 16443220149) (lf 123709622493337) (lf 3326247)) (node (lf 85231410240267290920763402) (lf 9298023808194401697964) (lf 1585320401054597152) (lf 3457387)) (node (lf 53328528777241) (lf 120410282221707) (lf 130307900154029) (lf 117658348077086)))) (node (node (node (node (lf 1204363) (lf 1917034) (lf 1204363) (lf 1204363)) (lf 127004935774343) (lf 15906513101) (lf 1657386792527921200)) (node (lf 96216999387271) (lf 35737416622121) (lf 14564368595) (lf 1711436585663037500)) (node (lf 118207768879251) (lf 1414163272303001642) (lf 120960977617098) (lf 3473729)) (node (lf 8043618172539877081226) (lf 1630279) (lf 6912794663) (lf 3506557))) (node (node (node (lf 7305658333200028598407) (lf 126456722931776) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 12416524425) (lf 62128917192783) (lf 134706483585203)) (node (lf 97316511015053) (lf 132503030833297) (lf 119311441748119) (lf 3285391)) (node (lf 119307280507029) (lf 35738222026781) (lf 68725987057693) (lf 3359055)) (node (lf 990895282651873428) (lf 5973286983) (lf 136905372803241) (lf 86871619387416))) (node (node (node (lf 11476770955) (lf 131956025983066) (lf 11476770955) (lf 11476770955)) (lf 837765199746654346) (lf 123709085556881) (lf 139104933028021)) (node (lf 1812127763) (lf 4094107701) (lf 66526963769369) (lf 3473695)) (node (lf 32437673631771) (lf 139100906021045) (lf 139103053652125) (lf 3375457)) (node (lf 18144022470681) (lf 8560262142083443769480) (lf 15772442795) (lf 105563585773596))) (node (node (lf 918828891648401546) (lf 12684992653) (lf 120410953392339) (lf 8121131065)) (node (lf 29139004497941) (lf 35737953443865) (lf 136904298930329) (lf 3408175)) (node (lf 120407194837147) (lf 35738221944865) (lf 15101296856) (lf 3375473)) (node (lf 35736342700049) (lf 129206509461643) (lf 1135037413930401964) (lf 128653464518686)))) (node (node (node (node (lf 4764852231) (lf 2064508) (lf 4764852231) (lf 4764852231)) (lf 3288670247) (lf 15906480269) (lf 16175145137)) (node (lf 96217938911371) (lf 62125695688721) (lf 16443449557) (lf 139104664527037)) (node (lf 118208171532435) (lf 103916399648939) (lf 1810525) (lf 3178821)) (node (lf 86322065875085) (lf 12027736550504451858438) (lf 1044962122311188646) (lf 85771570872336))) (node (node (node (lf 92919001325703) (lf 119860592590926) (lf 92919001325703) (lf 92919001325703)) (lf 58827026571307) (lf 62127843418129) (lf 134156727763122)) (node (lf 114910844559503) (lf 132504104607889) (lf 118761685926038) (lf 3482023)) (node (lf 101715094446217) (lf 68723570860061) (lf 123709890977949) (lf 3539279)) (node (lf 1302559) (lf 7047159881) (lf 1117024664621220008) (lf 113259898847256))) (node (node (node (lf 13624270987) (lf 128657893703776) (lf 13624270987) (lf 13624270987)) (lf 4094009387) (lf 132505178546321) (lf 1135041812513849524)) (node (lf 5570256915) (lf 12416622771) (lf 119311441764505) (lf 3195173)) (node (lf 50031738724379) (lf 106115557138589) (lf 9298167940976811278492) (lf 3514795)) (node (lf 18144022437905) (lf 50033081278475) (lf 68727060930667) (lf 126454307012636))) (node (node (lf 25840603766799) (lf 1433647) (lf 120410953375891) (lf 66528306077785)) (node (lf 99516339658901) (lf 106115288703129) (lf 9150562459341049888920) (lf 3162419)) (node (lf 120407060603019) (lf 1441187618644951072) (lf 1859683) (lf 3506545)) (node (lf 434217) (lf 1053955576194228362) (lf 1974479) (lf 1425454)))) (node (node (node (node (lf 10134560903) (lf 123157785346106) (lf 10134560903) (lf 10134560903)) (lf 7046832169) (lf 1504246261309030414) (lf 7852679251)) (node (lf 7600770206283894702214) (lf 62126769446929) (lf 1761367) (lf 139104597409980)) (node (lf 963853893275631750) (lf 103366643826858) (lf 53332555816989) (lf 3342661)) (node (lf 121506572230797) (lf 127008023109831) (lf 62129454243881) (lf 105562780467216))) (node (node (node (lf 110512261243017) (lf 131955220676686) (lf 110512261243017) (lf 110512261243017)) (lf 10994520702001000833034) (lf 101553310987325458780586000) (lf 68727597867061)) (node (lf 792713258540826760) (lf 1378164161628233746) (lf 1777753) (lf 3195149)) (node (lf 972861642219094152) (lf 68723839311917) (lf 121510733389981) (lf 3342675)) (node (lf 1288047087694561294) (lf 15638012103) (lf 1630362445917470762) (lf 126454038577176))) (node (node (node (lf 7453250302387237781643) (lf 128658296356966) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 7315234829) (lf 8855378520966094717072) (lf 991319)) (node (lf 12013707411) (lf 12685090997) (lf 136903762043081) (lf 3326245)) (node (lf 50029859659787) (lf 139101174472861) (lf 1585320401323098192) (lf 3309929)) (node (lf 53328528793617) (lf 12175328519691929477130) (lf 13429734148749316948012) (lf 138548935098396))) (node (node (lf 43432789794827) (lf 1360113478899384334) (lf 1089990970819895442) (lf 136904835801273)) (node (lf 1237015) (lf 136902151184553) (lf 1558296054712647754) (lf 3359035)) (node (lf 102815008776331) (lf 12953551024) (lf 16242229475) (lf 3252619)) (node (lf 1482921) (lf 6241755211) (lf 1925295) (lf 131953073193006))))) (node (node (node (node (node (lf 141838208024582) (lf 1785946) (lf 141838208024582) (lf 141838208024582)) (lf 56628003266567) (lf 15906480331) (lf 1974385)) (node (lf 96216999387275) (lf 1450033) (lf 7852466261) (lf 136904768684216)) (node (lf 47830836371463) (lf 1116994424494424216) (lf 121510733439179) (lf 3350935)) (node (lf 6862900449933387776138) (lf 1745097) (lf 7047274535) (lf 3391869))) (node (node (node (lf 11208417415) (lf 113262583201856) (lf 11208417415) (lf 11208417415)) (lf 12416589993) (lf 53331750412365) (lf 7718199347)) (node (lf 82209907429036952849072140) (lf 132504104607919) (lf 5839151127) (lf 3187075)) (node (lf 84628054252200188107210772) (lf 1548349) (lf 68725718605853) (lf 3162443)) (node (lf 121508719730829) (lf 1035945575462789254) (lf 136904835915977) (lf 131951059927056))) (node (node (node (lf 5033385995) (lf 136353804124246) (lf 5033385995) (lf 5033385995)) (lf 102816082649227) (lf 132506252353743) (lf 139104664576213)) (node (lf 936845489248239752) (lf 3825639475) (lf 53332287332377) (lf 3375389)) (node (lf 1269787) (lf 106115557187741) (lf 123709890863261) (lf 3490139)) (node (lf 10671571086) (lf 15638143177) (lf 15906726059) (lf 86871887822876))) (node (node (node (lf 95118293082253) (lf 136355548954736) (lf 95118293082253) (lf 95118293082253)) (lf 12685025453) (lf 63228026216531) (lf 2039929)) (node (lf 12013756563) (lf 1515577) (lf 136903762026649) (lf 3244331)) (node (lf 87421711769747) (lf 9298010295745849426076) (lf 12986944727638820388896) (lf 3506539)) (node (lf 35736342732817) (lf 129206375243915) (lf 139104396091597) (lf 119857371365406)))) (node (node (node (node (lf 9799024774) (lf 1966192) (lf 9799024774) (lf 9799024774)) (lf 95668787273862) (lf 14027432077) (lf 1657386792527724592)) (node (lf 113809185431687) (lf 62125695688745) (lf 14832804051) (lf 1711436585662906428)) (node (lf 87421443301511) (lf 1414163272303001626) (lf 120960977617050) (lf 3506497)) (node (lf 1286173) (lf 56630151028807) (lf 15638257891) (lf 3539325))) (node (node (node (lf 40133852274697) (lf 128655746220096) (lf 40133852274697) (lf 40133852274697)) (lf 15637881001) (lf 53331750412305) (lf 133605898215603)) (node (lf 114908697059469) (lf 106114751733905) (lf 119311441649815) (lf 3293443)) (node (lf 101715094462601) (lf 68723839311931) (lf 123709890978005) (lf 3408207)) (node (lf 990895282651873420) (lf 7047028807) (lf 136904835670185) (lf 1245208))) (node (node (node (lf 13624254603) (lf 136354072559706) (lf 13624254603) (lf 13624254603)) (lf 1053937981860438154) (lf 132505178579089) (lf 136905641074869)) (node (lf 3422740499) (lf 7852204085) (lf 103972048106303450790821912) (lf 3490079)) (node (lf 50029859676187) (lf 103916399599773) (lf 9298167940976811344076) (lf 3408225)) (node (lf 18144022470673) (lf 1663051) (lf 15772246187) (lf 113260167282716))) (node (node (lf 918828892453707914) (lf 15906349229) (lf 133605092925651) (lf 8121032793)) (node (lf 46731190542357) (lf 66524816023593) (lf 136903761928345) (lf 3457327)) (node (lf 102814874558611) (lf 1441187618913452080) (lf 15101296848) (lf 3408241)) (node (lf 53328528744465) (lf 129207314768011) (lf 1135039063399170220) (lf 131951999451166)))) (node (node (node (node (lf 2617434119) (lf 105565599039546) (lf 2617434119) (lf 2617434119)) (lf 3825541159) (lf 1695823) (lf 1085497268139327664)) (node (lf 113810124955787) (lf 62126769446957) (lf 14564368533) (lf 139104664395965)) (node (lf 118208171532423) (lf 103916399648923) (lf 53332555817045) (lf 3195205)) (node (lf 103914386186389) (lf 118211393167559) (lf 1908841) (lf 86871082516496))) (node (node (node (lf 92919001391241) (lf 123159127523406) (lf 92919001391241) (lf 92919001391241)) (lf 58827831894059) (lf 62128917192777) (lf 133605831098546)) (node (lf 97316510998665) (lf 8855301943827497320616) (lf 972895731106496662) (lf 3514795)) (node (lf 119309428007061) (lf 35738221977629) (lf 139103053766869) (lf 3342673)) (node (lf 17044242358287) (lf 99135754527527676485877768) (lf 1925227) (lf 117657945423896))) (node (node (node (lf 11476885643) (lf 131956428636256) (lf 11476885643) (lf 11476885643)) (lf 4094042157) (lf 132506252353681) (lf 1135043461982617780)) (node (lf 5570453523) (lf 12685058227) (lf 123709622509769) (lf 3227941)) (node (lf 32437673615379) (lf 139101174472885) (lf 9298154428528259072156) (lf 3539297)) (node (lf 35736342749209) (lf 58829979607051) (lf 68726792478797) (lf 128653330300956))) (node (node (lf 43432789811215) (lf 26941189349391) (lf 133605092909203) (lf 66527500640313)) (node (lf 117108525703317) (lf 136902151184565) (lf 9150593986187708924056) (lf 3309875)) (node (lf 120409073885339) (lf 106115557171377) (lf 194621209362531) (lf 3539313)) (node (lf 434221) (lf 1053962173263995018) (lf 1974447) (lf 105564793733166)))) (node (node (node (node (lf 13355786375) (lf 128655343566906) (lf 13355786375) (lf 13355786375)) (lf 7046897705) (lf 1504245711217672206) (lf 7852679219)) (node (lf 7600842263877932630150) (lf 106114751783085) (lf 5973401683) (lf 139104597278908)) (node (lf 963857191810515078) (lf 103366643826842) (lf 68725718605909) (lf 3211591)) (node (lf 121508719730843) (lf 118211393151111) (lf 66528037642313) (lf 113259361976336))) (node (node (node (lf 900812294115631238) (lf 136353267253326) (lf 900812294115631238) (lf 900812294115631238)) (lf 10994736881380184383498) (lf 123709085573325) (lf 13724918087124272185396)) (node (lf 936828446616682632) (lf 133603213615283) (lf 53332287348821) (lf 3522833)) (node (lf 972878684850667668) (lf 68723839311901) (lf 139103053766813) (lf 3211609)) (node (lf 1288046537603203086) (lf 13490512009) (lf 1630362445917274154) (lf 128653061865496))) (node (node (node (lf 1155085) (lf 131956831289446) (lf 1155085) (lf 1155085)) (lf 11879686315) (lf 8855446076609906966672) (lf 942183)) (node (lf 14161191059) (lf 12416622741) (lf 119311441666201) (lf 3162407)) (node (lf 50031738740763) (lf 139100905971869) (lf 12986944727638820388896) (lf 3342697)) (node (lf 53330676293663) (lf 120410416455883) (lf 139104396091627) (lf 1294366))) (node (node (lf 25840603750407) (lf 1360112928808026126) (lf 5973385299) (lf 136905574121688)) (node (lf 17044108140563) (lf 136902151184537) (lf 12765561280206010400794) (lf 3391803)) (node (lf 120407194820747) (lf 12953518256) (lf 16242262243) (lf 3342711)) (node (lf 1482925) (lf 7315529805) (lf 1892559) (lf 1523770))))) (node (node (node (node (node (lf 1138823) (lf 1835104) (lf 1138823) (lf 1138823)) (lf 1324114368224616454) (lf 13758980237) (lf 62129722499121)) (node (lf 113809185431691) (lf 35737416622125) (lf 7852499029) (lf 2072701)) (node (lf 10256777027746147745798) (lf 1531963) (lf 121510733439131) (lf 3375425)) (node (lf 8043492070650799079562) (lf 1745101) (lf 6913024071) (lf 3416479))) (node (node (node (lf 13355901063) (lf 119859653066816) (lf 13355901063) (lf 13355901063)) (lf 11879653513) (lf 53331750412361) (lf 134706483716307)) (node (lf 82209907429036952849072136) (lf 106114751766673) (lf 5839052823) (lf 3195139)) (node (lf 84122774184073) (lf 35738222026805) (lf 68725987057749) (lf 3244363)) (node (lf 846763051944411276) (lf 1646665) (lf 136904835915945) (lf 138548129792016))) (node (node (node (lf 9597722763) (lf 123159932829786) (lf 9597722763) (lf 9597722763)) (lf 129205167055019) (lf 123709085573265) (lf 139104664576181)) (node (lf 1543675923) (lf 4094074931) (lf 66526963769417) (lf 3359007)) (node (lf 17044376608787) (lf 139101174472891) (lf 139103322218653) (lf 3539291)) (node (lf 10671538318) (lf 14564270217) (lf 130307900334251) (lf 1277980))) (node (node (node (lf 112710479126669) (lf 138554572243056) (lf 112710479126669) (lf 112710479126669)) (lf 11879686285) (lf 63228026183699) (lf 8121131113)) (node (lf 14161240211) (lf 35737953542169) (lf 136904298930377) (lf 3309867)) (node (lf 87421711769739) (lf 9298023808193998979228) (lf 123709890961617) (lf 3244397)) (node (lf 53328528777233) (lf 129207314800843) (lf 139104127393965) (lf 123155906297886)))) (node (node (node (node (lf 1105927) (lf 1982578) (lf 1105927) (lf 1105927)) (lf 126455515512999) (lf 15906611405) (lf 1657386792259289136)) (node (lf 96217938927759) (lf 35737416622097) (lf 16443416787) (lf 1711436585126035516)) (node (lf 118208171548823) (lf 1414163272302936090) (lf 120960977551514) (lf 3522881)) (node (lf 85837127663781805736280084) (lf 56630687948871) (lf 128108608643271) (lf 3383707))) (node (node (node (lf 84122371432583) (lf 131954281152576) (lf 84122371432583) (lf 84122371432583)) (lf 15637749897) (lf 62127843434513) (lf 134156727894226)) (node (lf 97316511015049) (lf 132504104607913) (lf 118211661586583) (lf 3326211)) (node (lf 119307280507017) (lf 68723570860085) (lf 123709890977997) (lf 3457359)) (node (lf 8117414155484147122316) (lf 5973352521) (lf 1080992019110232232) (lf 102264782405656))) (node (node (node (lf 10403045515) (lf 138553095848026) (lf 10403045515) (lf 10403045515)) (lf 1417261) (lf 132506252353737) (lf 1135043461982863540)) (node (lf 5570224147) (lf 7852236853) (lf 123709622509781) (lf 3522847)) (node (lf 32437539397651) (lf 139100906021037) (lf 8265136760400524181660) (lf 3473761)) (node (lf 35736342749213) (lf 58829979623499) (lf 1062978719843958954) (lf 119857237147676))) (node (node (lf 1171471) (lf 15906218125) (lf 133605361361107) (lf 8121032761)) (node (lf 86321931657363) (lf 66524816023577) (lf 9150593986187843240136) (lf 3506479)) (node (lf 120407060603027) (lf 1441187618913452064) (lf 15101264080) (lf 3457393)) (node (lf 53330676293657) (lf 1053962173398221003) (lf 1974507) (lf 136350046027806)))) (node (node (node (node (lf 4764917767) (lf 113262180548666) (lf 4764917767) (lf 4764917767)) (lf 7046766631) (lf 1504246261309063238) (lf 1990771)) (node (lf 96217938911367) (lf 62125695672337) (lf 16443482325) (lf 139104127525053)) (node (lf 711652314142883974) (lf 103916399583387) (lf 53332555817037) (lf 3227973)) (node (lf 121506572230805) (lf 127008023060679) (lf 66528037642343) (lf 95667175669776))) (node (node (node (lf 110511187435657) (lf 126457662455886) (lf 110511187435657) (lf 110511187435657)) (lf 58827026554891) (lf 62127843385361) (lf 2007157)) (node (lf 114910844559501) (lf 8855234388183685070992) (lf 118761685827734) (lf 3547567)) (node (lf 119309428007049) (lf 68723839311925) (lf 121510733455517) (lf 3162451)) (node (lf 1288047087694594070) (lf 14027399367) (lf 59930564976683) (lf 119856968712216))) (node (node (node (lf 13624369291) (lf 136354475212896) (lf 13624369291) (lf 13624369291)) (lf 7315267629) (lf 8855446076609906966728) (lf 991347)) (node (lf 10134659219) (lf 12148170901) (lf 136904298930391) (lf 3260709)) (node (lf 50029859659795) (lf 106115557073053) (lf 9298167940976408625308) (lf 3342691)) (node (lf 53328528793625) (lf 12175256455500821782538) (lf 68726792478765) (lf 131951865233436))) (node (node (lf 43433863553039) (lf 1360113478899417126) (lf 133605361344659) (lf 136905641238745)) (node (lf 954862087250813074) (lf 136901614280857) (lf 1794139) (lf 3473717)) (node (lf 102815008776339) (lf 106115490054320) (lf 133606435250403) (lf 3309941)) (node (lf 160532187676712) (lf 1679437) (lf 1925351) (lf 113261375242286)))) (node (node (node (node (lf 10134610055) (lf 131953878499386) (lf 10134610055) (lf 10134610055)) (lf 11879653543) (lf 14027448519) (lf 64329148424243)) (node (lf 7600842271574581174410) (lf 106114751783081) (lf 5973401671) (lf 139104060407996)) (node (lf 1253401) (lf 103366643761306) (lf 51133398294557) (lf 3293511)) (node (lf 103914386137229) (lf 127008023044231) (lf 66528037642281) (lf 119856431841296))) (node (node (node (lf 900812294652502150) (lf 138552290541646) (lf 900812294652502150) (lf 900812294652502150)) (lf 102816082665643) (lf 114912858316945) (lf 139104933028083)) (node (lf 7674638247921714299016) (lf 133603213598867) (lf 66526963769431) (lf 3211543)) (node (lf 7969822186296669536392) (lf 95509714816837451367415836) (lf 139103322218709) (lf 3359067)) (node (lf 87421577519247) (lf 14564335817) (lf 1630361895557480490) (lf 131951596797976))) (node (node (node (lf 9887797121271134789642) (lf 131957099724906) (lf 9887797121271134789642) (lf 9887797121271134789642)) (lf 12684992683) (lf 8855446076609906933904) (lf 942167)) (node (lf 10403111059) (lf 16443187381) (lf 136903762043033) (lf 3211559)) (node (lf 50031738707987) (lf 139100905906333) (lf 1585320401323098144) (lf 3359083)) (node (lf 18143888220177) (lf 113813212455051) (lf 139104127639757) (lf 105563719991326))) (node (node (lf 43432789794823) (lf 11879702699) (lf 6241820755) (lf 136905574121656)) (node (lf 17044108140551) (lf 136901614182553) (lf 1558296054712647706) (lf 3506491)) (node (lf 120409073901723) (lf 106115490054320) (lf 1892455) (lf 3187075)) (node (lf 12081004712) (lf 7315628109) (lf 1892527) (lf 1572928))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1fe2434c4710961 0x1fd23fcc7a10526 0x1e6a3fac2930536 0x1e5e3fa87970522) (w 0x20f43fac42b082d 0xe22432c86510ae 0x1cc13c486b877e 0x1b1e3c786c690db)) (q (w 0x132c3dd486f8e0e 0x1e3c38347bb8b2e 0x21ce437837090e3 0x1c32387c6b70e1d) (w 0x1b3636683730d6a 0xe2243ac1450639 0x1e3c374487789ba 0x21ee0ee856290f3))) (q (q (w 0x1d2a43ec01f0019 0x22060dd887f8d8e 0x1ba237dc78f0df5 0x14443e46e990e2) (w 0x220e200886a90e3 0xe22442c78f0ed5 0x1b3a221c43f0886 0x21e43b546cf8d6e)) (q (w 0x22261488372910f 0x222e37687710d95 0x223621c81ed0ac5 0x6e2447c111096d) (w 0x224e0ee889182ba 0x200c44ac65b1021 0x226632c8808912f 0x8d413c489b9022)))) (q (q (q (w 0x7740ec87a0913b 0x158c33a860e913f 0x1c1c3a5876b06e6 0x228615f800c8ceb) (w 0xaec368877f0de5 0xcb41b646f383ee 0x18ec197868a9147 0xedc1df84b6914b)) (q (w 0x21d61928874914f 0x1a6a454c2d30581 0x1c1a455c25f04c6 0xdbc18588ad8df6) (w 0x7da457c1dd065a 0x220a355c6ab0dae 0x14342b5856d0916 0x137c34246d78a1e))) (q (q (w 0xdc443781ba9163 0x22d617981fe9167 0x15ba45bc4eb0285 0x1e1c3a648b989d2) (w 0x43c0e348bb8f0a 0x22fe08781c2917b 0x23060e1810f1005 0x4ea461c0930019)) (q (w 0x1fca462c4d9021e 0x137409d48c39186 0x1d4c3a848c7821e 0x1584465c70d1193) (w 0x1cbe3b8872e919b 0x1cc2467c44f0add 0x7fa398c6ef0ea6 0x21fc2b048d186aa))))) (q (q (q (q (w 0x1e143c3870891a7 0x235e0b8800c91ab 0x1e3c39f48d982da 0x1bfa46ec74b11b7) (w 0x1e1c37e46b58d6a 0x1d12470c6c911bf 0x236c3c146b58d6a 0x2396466837091c7)) (q (w 0x239e0b281670019 0xde41be826506c9 0x23a6220838886cb 0x15bc475c5430a7e) (w 0x14bc47448ed8ad6 0x15ac441856c91d3 0x150c21e856c91df 0x23b427484e30712))) (q (q (w 0x150c29f838891e3 0x23d6134837a91e7 0x22d247bc3590d3e 0x134c43b48f985f2) (w 0x23ee29886d690ef 0x9ec376c6b30dd9 0x25400648fd8e16 0x240621e838891ff)) (q (w 0x15ac2b684e909c6 0x24160be800c9207 0xae4186490782f2 0x1bc635b86f09213) (w 0xd64485c29d06f5 0x243e2758896921b 0x2042488c5390711 0x244e4038803097e)))) (q (q (q (w 0x1a023c2c7870f09 0x1e04369491589be 0x7fa37cc1f70df2 0x245e1a18341053e) (w 0x5ec48cc0950389 0x200447888129237 0x247e1a188f8923b 0x1ff2490c29d03fd)) (q (w 0x246c006491f923e 0x136448749239002 0x7dc35886da921f 0x1b6e04981c48d63) (w 0x5dc492c1090385 0x24a631f8680924f 0x7da490c29f1241 0x15418d46d38da6))) (q (q (w 0x5dc006492b863a 0x232c1b8492d82f6 0xbc637c82f0925f 0x1caa37cc63f0c61) (w 0x24ce3a589318f1e 0x22da49ac7870e81 0x18fc33e48b785fa 0x24e639786ca926f)) (q (w 0xaa41bd493b8836 0x3e249fc359127b 0x35c17084990346 0x250e1f4850a9283) (w 0x2516196832b0fb5 0x3e24a3c6cd0375 0x252606c8499032e 0x6ea4a5c2d701f1)))))) (q (q (q (q (q (w 0x1dba4a6c27b1116 0x1494423494f8d66 0x17b24a8c7d110b2 0x1e3c3af49538816) (w 0xccc11a830e8f1f 0x7e40fe830492ab 0x2566147837292af 0xb0a4adc8fd06e5)) (q (w 0x257618d831f01ca 0x16ec30588850ebd 0x7e40fe830292bf 0x144420183f292c3) (w 0x23541b749638a1a 0x259e3c7878292cb 0x3247fc09911fd 0x25ae08a89698226))) (q (q (w 0xc72482c1151209 0x24b24b6c2d305b6 0x25be0e381c5022a 0x9324b8c25d03fd) (w 0x25ce18e832304be 0x14368877f0d45 0x8cc11b897583ee 0x24b4044879e92ef)) (q (w 0x8d413e497982fe 0x25f6057813892f7 0xdc24bfc49501f1 0x124c0c2790dd2) (w 0x46a351c6a50d46 0x16f2352c0070016 0x1e143b6475f8ebe 0x1d7e35c875e9307)))) (q (q (q (w 0x1bf637e87870dd5 0xdbc456c8ad061d 0x261e0bf850c930b 0x1c024c4c0df0019) (w 0x1bec3c146b78d6e 0x262e04c81c68e03 0x183c395c8850e55 0x1dbc359870a910b)) (q (w 0x1dbe04b800c8d67 0x263602a80510389 0x142c29ac5351221 0x263e07181c29223) (w 0x14324c8c507063d 0x1dc43b149938302 0x265e11a85bc932b 0x323b0c7870ec1))) (q (q (w 0x266e08689998212 0x267619285d10d3d 0xc8a443c88704f1 0x125c34f499f82fe) (w 0x1c4c3bf87369343 0x1c4c3bf87248e6f 0x23a21ebc38107ae 0x1c4e2b5856f0a5a)) (q (w 0x312392c4450ad1 0xd1c34e48e9878e 0x2696142860c9347 0x1fee3fd828f0f49) (w 0x1fea4d3c2730522 0x174c34747fb8f2e 0x13541ca84b69353 0x26b623885109357))))) (q (q (q (q (w 0xe224d7c5d30c19 0x14bc1c449b1872a 0x26d619987ca9367 0xa601280290971) (w 0xe224dbc4910711 0x13541c449b98926 0xe7425c49bb899e 0x26fe2738388937b)) (q (w 0x270618f82d50585 0x17dc2bd49c38646 0xe224e3c5cf138b 0xb7c32949c9891a) (w 0x26ca4e5c67d0d0a 0x18dc33e49cd8a5a 0xc024e8c595139f 0x8b42d749d385a6))) (q (q (w 0x1a124eac67d0d02 0x9b42f449d78452 0x276e34c89d98d3a 0x23d2480c4411201) (w 0x272247ac95304da 0x15ac4a9c441087a 0x15bc20f84b093bb 0xdf416d837a883f)) (q (w 0x7ec0fe82b713bf 0x1ae43c1868e93c3 0xab401f80bc8d73 0xde24f1c0830182) (w 0x279645482c105aa 0x17fc4f3c5fb0af1 0x1a54171865493d3 0x27ae4f486308d2b)))) (q (q (q (w 0xdec1bc82250609 0x27be227838893db 0x15aa4f8c0830389 0x13cc4f9c56f0812) (w 0x71a4fac383070e 0xe224fbc1c501be 0xd0c18f49f988a2 0xdf4132837893f7)) (q (w 0x15b41df856a93fb 0xe601c838893ff 0x154a500c92f0abd 0x158a2a8c551070e) (w 0x1d4c3b945538872 0x281623884b29407 0x281e29c83e10a1d 0x18ba447c877111d))) (q (q (w 0x11bc2868a09892e 0x16b426d867c9417 0x19f41168680941b 0x12e41dc84b2941f) (w 0x284e03987989423 0x100c2864a158fe6 0x1e1c3644a178a22 0x2866225856c8f0f)) (q (w 0xfca50dc4d70965 0xfce286850b00ae 0xdba50ec26d03fd 0x18ac3284a1f867a) (w 0x103c2f54a2185b2 0x288e0bf831c8bd7 0x1ae627d86b90e7d 0x10ac20c89330ab5))))))) (q (q (q (q (q (q (w 0x28962e985b88e7f 0x289e00e83bd007d 0x157a514c15d036d 0x1e1c3a04a2b8942) (w 0x5742808a290e83 0x13a427183888f0f 0x26fe27089be945b 0x14024f7c44913dd)) (q (w 0x1d0a517c3d1029a 0x13ec3b1c7630ee2 0xc6a3b8c3d10b7e 0x158a518c2d905c6) (w 0x52c0db4a3390fe 0x1e440e687a8946b 0x30400c803e946f 0x1464280403f818a))) (q (q (w 0x28ee0ee87fe9473 0x13fc51ec8dd0abd 0x1d465018750947f 0x167e2cf82990c15) (w 0x105a501c16b0389 0x290e2b18a419266 0x1822522ca33036d 0x109c2b14a478856)) (q (w 0x292e1ad83789493 0xde2526c74d0abd 0x1c6c1c04a4f868a 0x294646a868e8e37) (w 0x6da529c2491141 0x1c3c50f487f90fe 0x9c2594a558eaa 0xccc1864a578962)))) (q (q (q (w 0x295c1d184b094b3 0x2976215860c94b7 0x15a252fc4d713a9 0x23742b04a6189ae) (w 0x1c5e38b838094c7 0x299630489830d11 0xb02533c74b0ab5 0x168c33e4a698626)) (q (w 0x29b631f869894d7 0x16ba537c15d0621 0xbc05e4a718452 0xf84297850a94e7) (w 0x88e11185ae94eb 0x140253bc6370d19 0x1c641c04a7982ba 0x29ee1f0850a8e33))) (q (q (w 0x18bc31a82d90ca9 0x1dde3bb863c94fb 0x158253fc4d714b5 0x1d4540c4191266) (w 0x1cde39b83809507 0x1d12542c4e50d01 0x60c28847458ea6 0x92c0fe82c08ea7)) (q (w 0x295652a855e950f 0x1a62544c0e50385 0xaac0ff4a8b8a7e 0x12442b742ab8562) (w 0x8b41bb42b18ada 0x2a364798698845b 0xb02547c38f0fe9 0x3840064a918632))))) (q (q (q (q (w 0x2a561cd84b09527 0x2a5e0e1804f038d 0x6e254cc0750371 0xfc249dc0751276) (w 0x36c4a54a9b80ae 0x1fee1b487fa81b7 0x15aa34ac4970d29 0x1ab4002494b8a82)) (q (w 0x1abe35780048d5b 0x12353c6a70009 0x1b440fb40058d52 0x1b4636a81f68d53) (w 0xb420fbc6d903ed 0x1c541c042d18dee 0xed639183b48703 0x1af2331c77d0cc5))) (q (q (w 0x1dfc36e46bd8e22 0x1aee3c086ba8dab 0x1b4a353c7810d4d 0x1e041c046d38f02) (w 0x163bd80048703 0x1c5a368c77b0da1 0x1d2438f46d98ef6 0x1ab63a486ac8dbb)) (q (w 0x1b8a37bc7490e31 0x1c1435746e38e0a 0x1c162478a208d5f 0x1cb2388c4030ad1) (w 0x54c52c4715926a 0x1c66195836e8e2f 0x25ca38fc0550499 0x13fa391c00b01ce)))) (q (q (q (w 0xdc23a4c68d10ea 0xc242de477b8e1e 0x1df6359860c8613 0x143a3bfc2af03fd) (w 0xaa43bf478187c6 0x28262468a0890eb 0x2886318848f0c69 0x107452cc9390371)) (q (w 0x2a7e0a281c4953b 0x1ac24ecc9d91515 0x238c2804a8b8676 0xccc29281530d1e) (w 0x2a8e3208a6a9543 0x59c0e280470351 0x2a9e1ab837a954b 0x2aa619686b306e1))) (q (q (w 0x1832555c525145d 0x38c23c4aad929e 0x2ac60748478955f 0x3da559c5730c69) (w 0x6a40d680d705c2 0x151450c4ab58386 0x2ae6028824c956f 0x1a2a3bec77d06e1)) (q (w 0x118c3194abb9306 0x106255fc2b9157b 0x1d42178a5994b2 0xae42318ab29583) (w 0x2b0e1a3869e9567 0x298423884010a15 0xe7c25c4ac58a5e 0x2b262708aa2958f)))))) (q (q (q (q (q (w 0x2b2e142832506f5 0x1ae2566c8e309fd 0x7fa567c5d307a2 0x2b4e17a8ad185f6) (w 0x1a3256ac74109fd 0xccc0a98acd959a 0x2b66397841c95af 0x1a3438b861f09fd)) (q (w 0x2b6e47c83788c3f 0x17444d24add91ee 0x2b7e1a8869c934b 0x32570c0fb096d) (w 0x2b960448ae38106 0x1da23adc6f70eb5 0x71a3b4c5db0dee 0x149456b4ae78112))) (q (q (w 0x2ba61a981fe95af 0xada575c2ad04ca 0x2bb61be837904ca 0x2bbe154834306f5) (w 0x1a32578c5d30c11 0x189430d87170e02 0xb6c0ff461b8a4a 0x2bce32489da8c4b)) (q (w 0xf3457ac1450a1d 0x2be623184b295ef 0x187e29281530c3d 0x2bee1b986b30c1d) (w 0x45a57ec9d10c1d 0x149427f4aff81be 0xa141bd4b01829a 0x6b406c80f69607)))) (q (q (q (w 0x8c25c4b058362 0x2c260f48a00960f 0x109439bc73708d1 0xf4427d4b0b884e) (w 0xe4a587c463161b 0x23242ad4b118026 0x2c5608784b29627 0x2c5e2a4854b0711)) (q (w 0x12c258cc5d30d11 0x1fd427d838b08c6 0x12c4071847a9637 0x1d9c2ed4b1d896e) (w 0x1d9e159837a8bb7 0x105a58fc10f096d 0x18ba588c4191622 0x18c2590c64508da))) (q (q (w 0x38c0064b238c8e 0x2c9e15681fe964b 0x2ca61cf81110971 0x1d72595c4070179) (w 0xe5c258475d8d62 0x2cbe45d855e965b 0x232c2af4b318d1a 0x87c1064b3386de)) (q (w 0x5ce0b989ac843f 0xc7a59ac2d90581 0xcac5844b37868e 0x2ce61cf84b69613) (w 0xc7a59dc8d3036d 0x2cfe1248b3d82e2 0x2d06088810b0019 0x1c8a5a1c9ef0ad9))))) (q (q (q (q (w 0x25040a1472381d2 0xc7a4a0c3790282 0x15aa5a2c3430486 0x2c725a3cb43099e) (w 0x2c725a4c385076e 0x143a5a5c385072e 0x35c07c4b4d879a 0x7fa06bc1410286)) (q (w 0x4540064b4f869e 0x2b5656a81b696a3 0x1de25a9c34b169d 0x14dc1c447798d62) (w 0x45459c45378a76 0x158445d868e96ab 0x1a625abc52b0666 0x13441c44b598bca))) (q (q (w 0x13941c44b5b89b6 0xbf41be4b5d89da 0x2d8624b89ca96bf 0x21ae248840910d5) (w 0xdba5b1c2fd0d09 0x5bc2864b65865a 0x2d9e196837082df 0x164c01282210419)) (q (w 0x2dae3428b69896e 0xd3c34f4b6d872e 0xd2c34e4b6f8bc2 0xc5c2e74b718c96) (w 0xf8450385df0d3e 0xf044e54317938a 0x1abc39449c5870a 0x1a244e886088e53)))) (q (q (q (w 0x1d343c2874f129e 0x17841af869e9397 0x281e554860e93a3 0x1a32554c32d1401) (w 0x11dc31a496592ca 0x2dd629a8a6c96e7 0x2c6e49888db1635 0x142a5bbc5f10af1)) (q (w 0x29b25bcc40f080a 0x3ec25c4b7b8a72 0x2ba61ab8ae896fb 0x2dfe2388b7916b5) (w 0x2bc25c0c4090711 0xaf43194b838856 0x2dfc5bd4b858c86 0x1ca41ed4b7b96b6))) (q (q (w 0x1a6c1a8854e87b7 0x29b2394c63f14da 0x11bc29a83890bca 0x18bc558863096ff) (w 0x2e1e1a183769563 0x187a5c4c007022d 0x2440e2461f8666 0x193632686809717)) (q (w 0xe225c6c48f0711 0x178434d46498c92 0x2bce5798388971f 0x1a0a5c8c3c10cf9) (w 0x1d443064b9385ca 0x2e5e29b850e972b 0x234247fc10911fd 0xe142a748d186b2)))))))) (q (q (q (q (q (q (q (w 0xa5414c86b09733 0x2e6e16286f28533 0xddc2ca82850c15 0x1bdc3bb4b9d8cfe) (w 0x2e7e20189b68eef 0x2e861bd82a711f1 0x1dda31ec7790c79 0x18ba167c2cf090a)) (q (w 0x2e8e23687798c82 0xb3e34782cf0d11 0x2e9623b81810a21 0x22a25d3c4750965) (w 0xe1c2774ba981c2 0xafc1914bab8706 0x2ebe20189c8975b 0x1a0245ac2a71169))) (q (q (w 0xae431846498c92 0x2ece3a885629763 0x11dc0b74bb58c12 0x11de245847a82df) (w 0x2ede2d382ff0d09 0x17a25dcc4750581 0x1d443074bbb870e 0x2efe21c8553177b)) (q (w 0x3258fc877163d 0x228418e4bc187d2 0x2f1635a830e9787 0x2f1e23883950961) (w 0xe225e4cad306f1 0x192c33f4bcb892e 0xaa41578ad303fe 0x15b427388f2979b)))) (q (q (q (w 0x191c34e4bcf8ade 0x10f621e89be97a3 0x1a6a5e9c2fb0d09 0xd040ff4bd584d2) (w 0x2f66249865297af 0x2e5621c8b950aa5 0xab45edc2a703fd 0x2f7e0a984fe97bb)) (q (w 0x1f725f0c0251649 0x7225f1c1cf038a 0x18bc4074be5822a 0x2fa6238880e97cf) (w 0x146c40983510f8d 0x14645544beb8a32 0x29562958a549553 0x1f1a5f6c633101d))) (q (q (w 0x174c4054bef867a 0x2fce177881097e3 0x2d9a5fac10f0f59 0x2fd2466c519119a) (w 0x156440889130996 0x2fd619e88129227 0x26ba5fbc2490645 0xf444024bf98d66)) (q (w 0xdbc166868c97f7 0xa2c3544bfd866e 0x26c425b4bff850e 0x55c0ad86ac9363) (w 0x158446e84fc9803 0x15142a0838889fb 0x2c2628d8b089807 0x3016143828b03ed))))) (q (q (q (q (w 0x1f1a603c17f0a21 0x2fd62a2854317ea 0x860108281043d 0x87e249848b0c5d) (w 0xa060f8828f1199 0x203a604c48b08f1 0x12444d94c0b843e 0x30360b481c49367)) (q (w 0x13ea557c48b155d 0xc6a607c55f11ba 0x24cc20c4c11857a 0xc7c07088709827) (w 0x21c60e181c5063a 0xab460ac2f906f9 0xde445a837a982f 0x30661798378916b))) (q (q (w 0xa9c5534c1b86a6 0x307e15f831c983b 0x6aa610cab71459 0xd4c1bc4c2382da) (w 0x3041138a26984b 0x3c46114a27817a 0x8bc1e4803e9847 0x9a434f4c27818a)) (q (w 0x14ac3e34c2984ca 0x344508b729857 0xaf4321863096e7 0x19ce3398688985b) (w 0x30be0e38023096d 0xc6a5ebc34317ad 0x1aa618c31f01ca 0x30ce0d481ab04d6)))) (q (q (q (w 0x200261ac5f71015 0x5340dc4c378bfa 0x30ee027800c9873 0x26a261ec1e70f89) (w 0x30fe19989550e02 0x2361ce808d0841 0x19f2620c33d0f89 0x2f8425b4b6196c2)) (q (w 0x8d44434be18962 0x7c61d4887935e 0x310e45683709877 0x1444287848d1701) (w 0x18d459a862e9703 0x31161dc83a2966b 0x18d2623c4b90966 0xb6431a4c4988e2))) (q (q (w 0x25d2625c4710c5e 0xb0431a4c4d84a6 0x7da627c4711896 0x2fe45b34297852e) (w 0x44c0e14bf98536 0x25a64b487b498a3 0x712629c5af0cfd 0xe5c1c44c5582fa)) (q (w 0x814101897498af 0x26bc3a88564840b 0x1a6c207854e8acb 0x18c418a89758d3a) (w 0x316e11a880a98b3 0x182a62ec52b187d 0x1a042ca86371576 0x17f44044abb8d0a)))))) (q (q (q (q (q (w 0x1ba6374827698bf 0x12da630c2a9170d 0x3112631c3c50776 0x311625c84b30046) (w 0xf84287840f0b9d 0x1714382869a98cb 0x143a382c31f063a 0x2402633c16b0a7a)) (q (w 0x15ac2b78c698a82 0x31b606c81c298d7 0x15b2637cb9f0ad9 0xee41d24c71887a) (w 0xb5453485ce98e7 0x177c34c869b0806 0x141418985ce94d3 0x264263ac6990d36))) (q (q (w 0xc5428749918d2e 0x170c2e289910d3a 0x2ac433f88a918ea 0x29a41c48b5b078a) (w 0x18fc318862f01d2 0xd3c34d45c3843e 0x22a416981ff0bc2 0x3a42e18681141e)) (q (w 0x170e31f86310c5e 0x21724c8c42f1275 0x1e52534c8430cc2 0x1e7263ac0770102) (w 0x31d663a87e100e6 0x1f9a63bc06f0186 0x216442387d11602 0x24d43b5860f0856)))) (q (q (q (w 0xa4413c86eb10f2 0x69a63cc8010ffe 0x26b407b8c7900ce 0x106a63dc4d709be) (w 0x10440624c7d871e 0x118c63d8ab10a1e 0x7ec2ca863101d2 0x16bc117822918ee)) (q (w 0x18bc10f83c50712 0x10e4215879c98f7 0xe840154c7f8c1e 0x46627584d70232) (w 0x1e841d0c42f0c1d 0x31fc08c8c81906a 0x1e5c13c88790ed6 0x18c40748c7b013e))) (q (q (w 0x1fcc63b82230b2a 0xf142d7822f0452 0x13c208cc80d0c5e 0x2abc086850f0a5e) (w 0x31de1e28389022a 0x70a63dc4d7100d 0x464317821f18ee 0xc4c1bb85cd0bf2)) (q (w 0x91c124831914a6 0x8a433d85c30462 0xf142d781fb0582 0x466318862f01d2) (w 0x201c2e6c42b1769 0xd9a5dac801101a 0x104c63bc1a906fa 0x304c2b14c83881e))))) (q (q (q (q (w 0x32164038c138856 0x173c201840718ed 0x2ac426f80f71906 0x19ec2e18c65063e) (w 0x7ec160822903f2 0xe2431880e90b5e 0x31de317821f078a 0x17442e783cd1909)) (q (w 0x1bc400880d176a 0x29a42e688009907 0x173c2b685d1100e 0x12ec55883e10a0e) (w 0xe2408c8c770bf2 0x16541e2862f043e 0xf940d8818694d3 0x17442e78403080e))) (q (q (w 0x71a1f2c5f9176a 0x12ac07b83e51906 0x29a426b84df08e2 0xc542fc85950976) (w 0x3a40fd82c118ee 0xe2408c85af0c62 0xf96317821f078a 0x201c409851909fd)) (q (w 0x5143b588db100a 0x2ed663f8c8094d3 0x2ed43d281f110a9 0x2243ff87fb14d2) (w 0x61c03380c494d3 0x13c0068a69013e 0x1ffc44f87dc94d3 0x29a406181c7176b)))) (q (q (q (w 0x170c55884d70956 0x18bc074821f08c6 0x76c3cd4a698c62 0x1fa2640c8290fbe) (w 0x320444f87e30cc2 0x173c2b68413018a 0xf84238850702fe 0x8bc2ca83e514d2)) (q (w 0x31dc18a83770bf2 0x18c407481fb0582 0x17ec33d85af0452 0x87c1e283890232) (w 0x14bc28741198c5e 0x90c2e743e587c2 0x13c417f81ff0bc6 0xe24169838307c2))) (q (q (w 0x200a2f1c0e91152 0x29a6404867b8cc2 0x71a63bc62f08e2 0x75c3f281c312f2) (w 0x70a4bcc7b7111a 0x75c3f88c8382d2 0x146428d87c30fb6 0x10ac2ad856312f2)) (q (w 0xb4c5a28ad092f3 0xa440f7837295a3 0x13fc0a28ad10ffe 0x1d543a5870f11b6) (w 0x1eb4409851912f2 0x201440687f3100e 0x2d1645482e51002 0x137c25585f90bf6))))))) (q (q (q (q (q (q (w 0x19fc63b8ab109ae 0x3a423185c30232 0x87c25d86310c5e 0x31de295855e8233) (w 0x2e042e781fb1521 0x19fc1f0840b0b5e 0xefc07485e308ae 0x15418c8a868bc7)) (q (w 0x220c205850f0b9e 0x11c42f18567137e 0x87c318862f01d2 0x17dc08c85fb0bf2) (w 0x137c25d8b448acf 0x31e440645e389ae 0xac1bb806f0112 0x19fc2ca82230452))) (q (q (w 0x3dc0d780310bc6 0xc4c18c824303fe 0x118c2e18c2d14a6 0x137c2fd863101d2) (w 0x117c31784a90956 0x173c118840d0812 0x135c22b840b0802 0x17e410f85671562)) (q (w 0xc62fb8119077e 0xb0445481fb18a5 0x6bc01887f2835f 0x17dc08c83bf0bf6) (w 0x17bc318862f01d2 0x31444f8c808063 0x20a43cb8c7e8233 0x1fec4a341af905e)))) (q (q (q (w 0x6ec365894f035e 0x31d43ee81af8232 0x31d40d743198fe6 0x45c02782fd017e) (w 0x1fcc07d82e5001a 0x61c07b81b08acf 0x15342b38007111e 0x2d422b3c2d30fba)) (q (w 0xc7c2b7856702f6 0xc622b3c8a904da 0xc0405f8a61021e 0xd341a180530aaa) (w 0x159c2e7827107e2 0x17ec2ca82e50b86 0xeec1c283830bf2 0x3ec23883c10792))) (q (q (w 0x17bc2fb89d518c6 0xb4c0ff88a90486 0x18bc0748a0f0d02 0xc66018867d0c62) (w 0x9942e78a9b063d 0xfc22b3c24304d2 0xc6413785cf009a 0xe0c2fc84710ace)) (q (w 0x90c2f785f713aa 0x1a0416981ff1152 0x18c431780e9141e 0x142418f43198062) (w 0x90c137826b0b9e 0x10ac3cb88848acf 0x1fa43f087e7151e 0x31d40d787e30fda))))) (q (q (q (q (w 0x6be07d801f017e 0x4ea2f1c42b0831 0x43409d41af835e 0x9943f980db035e) (w 0x15a40068301069a 0x14141f68ad1063e 0x165417283cd0a12 0x22a416981ff0486)) (q (w 0xa4441240db81d2 0x6be304860b0856 0x1fc43ef8a1f0f89 0x1dd438786cf0372) (w 0x1f120d7c80d035e 0x6bc08c87df03d2 0x1fcc172837b100e 0x1bc05f8c748233))) (q (q (w 0x5d42b487f30232 0xc7c0a2850702fe 0x173c2e8826d04d2 0xc64558856701b6) (w 0x27541c283c90782 0x17bc2fd85f90bee 0xb4c2ca81ff0486 0x1a04507867d1152)) (q (w 0x18bc07485c30062 0x2043ef40318c62 0x1ab437340db904a 0x25c0e341198476) (w 0x5e449241af821a 0xc660bd831e8477 0x159e283848d08f5 0x1a7c34d84970ca1)))) (q (q (q (w 0x1f8e11f81fe8dcf 0xc6a3b7c0930edd 0xd3c4ae489f85b6 0x2a1e246847894a7) (w 0x17a24d0c9a10ca1 0x1a6c126840f0bea 0x932455c8ab0d3a 0x1a7c13185e90bea)) (q (w 0x22ae4558387092e 0x227a547c5fb1015 0x1804400489f85a6 0x89411082829523) (w 0x193e4d0864e8443 0x268621684391075 0x1f6e28c851b0fb5 0x1eda54dc92d1035))) (q (q (w 0x1062568c84d0996 0x1bdc14b4b459262 0x1ac43ab8574852f 0x314e1e884169703) (w 0x314263cc3d10831 0x10340d84c7f82ca 0x311a640c5450ada 0x5dc6284c8588ea)) (q (w 0x45404b81c898a3 0xe2c56c8742990f 0x1dbc4b74ad989f6 0x5fc18f476f98a2) (w 0x322617a81fe92df 0x1f6c3e7852b109d 0x714028831e8fb7 0x17bc5bb4c8b82f6)))))) (q (q (q (q (q (w 0x15ac4f9855496ef 0x323e2f7880c991b 0x3246258859114b5 0x1a6a649c22512e1) (w 0xe3c4044c958c7e 0x173c2f785ec992f 0x3196029805118ca 0x1e6264cc5f71011)) (q (w 0x25fc09c4c9b80ee 0xce08680330282 0x17a24bfc34106f1 0x104403545e9881e) (w 0x2af264ec1a70356 0x263c4b14abd8c6e 0xe142aa498f8016 0x1f6c4a84c9f8706))) (q (q (w 0x328664f89fe92a3 0x203a651c2fb06f9 0x17a434e4ca5857e 0x295c08b45e98d36) (w 0x22c1414ca78966 0x27e2045c2a10412 0x14d42a742098896 0x125c58b840911e6)) (q (w 0x1a041e282228543 0xe0c22f42238cfe 0x10ac2b0444b88ba 0x117e314857a88bb) (w 0xdda4fcc0370275 0xa8434f4ca9868e 0x15c0c242a18d36 0x18542f885b0830b)))) (q (q (q (w 0x32ae11286148b63 0x15a2656c2fb1951 0xf442804caf93de 0x114e22983889963) (w 0xe8a659c1750a19 0x32d623d8b1d0012 0x16ca65bcb5b1811 0x7cc15d4cb9878a)) (q (w 0x1ab437086f5040e 0xc2c187801101a2 0x21e437d827704f2 0x7ce11a836d0e0e) (w 0x1bec13c8041061d 0x7cc38382bb90f2 0xaea0f9c23506da 0x8d42dd42bb846a))) (q (q (w 0x1bd607482c08dc3 0xe2265dc5770b85 0x242c0ff4cbd8b4a 0x32fe17d82f515d2) (w 0x12fe25f84c30f71 0x12fc3e084c110ad 0x210426587b4897f 0x15ac1e08bca8987)) (q (w 0x116a3dac56f13e6 0x21123e0c385070e 0x296a25fc4bf0986 0x233a261c4b10776) (w 0xde2420c383145a 0xeec342484585fa 0xbf452748578962 0x203421588009797))))) (q (q (q (q (w 0x330e29986d69983 0xada662c9bb0add 0x2002663c9ef0412 0xacc3cc4cc98102) (w 0xcac0f488e49997 0x333626a89b291cb 0x333e1c1838709e1 0x159a557c4ab155d)) (q (w 0xd24611456781ce 0x33460868ae69847 0x215a5a4c3bf1691 0x7ec019485789b6) (w 0x5e60bc898e8067 0x31924c7c00713c5 0x1c05049e3809e 0x24019409f813e))) (q (q (w 0x286199861a8067 0x2e1a18bc539062d 0x1954318461b92ae 0x7c58346559442) (w 0x2c1e19e89649443 0xd4c07881651939 0xb8c33f40f18016 0x31962ff87f2970f)) (q (w 0x201a64ec5fb0fe5 0x157a669c7990872 0x10b43d34cd59192 0xf445504cd7907e) (w 0x336e1d184b699b3 0x1d3466ec7851351 0x33862e985ba99bf 0x712671c4630c69)))) (q (q (q (w 0x1d742d04ce582ce 0x1e8421788348ebb 0x33a604781c699cf 0x1a32675c3d10b7d) (w 0x33be5808ced91c6 0x26ea3b1c7630b7d 0x123c3294cf18a8a 0x194e3558702891f)) (q (w 0x1c0e17d829f06ed 0x61a679c5ff0af1 0x33d6618831f00ae 0x18ba547c5d3151d) (w 0x11c452b4cf788e2 0x5240a386ae99f3 0x52666f845c828f 0x1e2c464845d1521))) (q (q (w 0x3fc3574cdf9352 0x33f60ba850e99f7 0x33763a6852b19b9 0xdf41a18341164d) (w 0xfb43a94cff86f2 0x29de53b86809a03 0x260e4d48983135d 0x12cc25c83b9136d)) (q (w 0x1b9c5dd86509a07 0x1a12373c2df0bd2 0x26ba5ddc3c1077e 0x2af43464d058ed6) (w 0x2f643424abd89fe 0x2f6617d85a70cfe 0xdf42b582271281 0x322417d867e9a0f))))))))) (q (q (q (q (q (q (q (q (w 0x1644d64c898cfe 0xc04340405580aa 0x126c08a89689a13 0x23f647e836c92d3) (w 0x1f3a685c7230c65 0x184c5e64d0d8296 0x19fa309c8d106ee 0xf444234bcd8c7e)) (q (w 0x5746864d0f906a 0x34461578ca29a1b 0xf443c346138c26 0x344e1a3831a8f0f) (w 0x184a68ac3470d35 0x272452b461395a6 0x345e2fa87f29393 0x1ff2309c93f0c25))) (q (q (w 0x78c3c8493f98b6 0x1240354c5b83ce 0x1f12035c1b10356 0x1f2268cc15302ba) (w 0x4044014d1b829a 0x347e3ee8d1d8f5a 0x34864058c791001 0x348e0e981d70f41)) (q (w 0x349613c888b1121 0x349e13c87310831 0x1432694c0731a49 0x34ae2388a171a06) (w 0x34b61dd83c510d1 0x34be1db83bf10d1 0x38400683e90985 0x33e443486330b1e)))) (q (q (q (w 0xe245cf84971412 0x285c69589ad1a5a 0x2202698c4710a1a 0x12ca440c45d0102) (w 0xaf459149899312 0x34ce00f81c29647 0x168269ac29106e1 0x2f4a10bc585042e)) (q (w 0x2044a645a18b4e 0xa3c039894697a7 0x1a043da86849a6f 0xf269cc4eb0f6b) (w 0x20ba058c3c30162 0x228a3cbc9a70f2e 0x89415a48a394a2 0x2f411382b4934f))) (q (q (w 0xa8c1bd42b58182 0xcf42928cee94a3 0x34ee07084b299df 0x34f64f485cb0499) (w 0x140269fc2a706f5 0x1b1c3604d41978a 0x350e28981ac8d83 0x1aa2694c2351a51)) (q (w 0xcdc5454d458bb2 0x14a4293871a9517 0x2ec631b8bb09a8f 0x32524c4c71491) (w 0x18ec5c04d498476 0x8743ae46398c72 0x18241d985628c77 0x19cc2ad4b81886a))))) (q (q (q (q (w 0x2e2e0b48b8a8ce7 0x14a4293842b07ad 0x26a44d78b810a32 0x1c343c2894f1192) (w 0x174c1b887090e16 0x2e060b6800c87af 0x15826a5c061034d 0x1c841c94d4d8a32)) (q (w 0x334400647218d5e 0x35460b389f09a9f 0x25943c5867119a9 0x19a459949658d1a) (w 0x16fa335c9650cd6 0x1bec3c7830f15ee 0x2bde275868092cb 0x15ba2edc6d10bb5))) (q (q (w 0x30866108b33888e 0x33562b585410411 0x2adc5168d538ade 0x355e14d83a09aab) (w 0x356634785b70a01 0x2b3623186371599 0x2af63c289351579 0x6f26adc74b08b9)) (q (w 0x1a026aec30f11c2 0x35326afc64305ea 0x8242b74d4d8872 0x25e04b811a9ac3) (w 0x358e0ae85191675 0x15aa6b2c267034d 0x1d045174d67945a 0x35ae28d8bde9ad3)))) (q (q (q (w 0x35b65a184e10ad5 0x15ac2b684e30411 0x35c631f869c9adf 0xde26b9c6a50311) (w 0xa1413c4d7585ea 0x35e64df88ce9aef 0x24046bdc9bf0add 0x26fa6bec5410a8a)) (q (w 0x35fe2b6856f0a8a 0x1ab603e80790d59 0x15b26c0c6450d39 0x23cc2b54d8388aa) (w 0x361e17e8af69b0b 0x36262fb857d0b25 0xb026c5c88b04f1 0x57455e4d8d86aa))) (q (q (w 0x363e0ae89090a32 0x13326c8c3d114f1 0x16f2266c3810e7a 0x8d42e982bb07ae) (w 0xa441b887070f1e 0x113422942bb865a 0x113611a830a87af 0x1ddc0fa82c90ed2)) (q (w 0x1a3c34683fd090a 0x1c241d786fb0f0a 0xdc44668aa90e0e 0x2e6a0fac519065a) (w 0x346187830b01a2 0xebe16f82db0d35 0x24a45e683c514e1 0x35c41e28b1688a7)))))) (q (q (q (q (q (w 0x183a39ec929179a 0x22423b4c94f0856 0xf444cb4a718102 0x2e6e4df856a932f) (w 0xc3a6c9c45111e5 0x1bf611a889d0dfa 0xc7c3aa83250ef5 0x91459e477b8ac6)) (q (w 0x3656450880e967b 0xc74191825f06cd 0x6ec445827c86cf 0x365e14787989117) (w 0x28fc2af84a510fd 0x12742508ad49b33 0x194c19f4ad59b32 0x194e28c868c867f))) (q (q (w 0x203a6ccc0731165 0x18b40184d9b8cbe 0xf444054d9d8c56 0x36626d0c4fb1b3f) (w 0x10ac3d24d99851e 0x203a4d0c9a10f3a 0x1f46004da3857a 0x369e33088089b4b)) (q (w 0x19fc24883c509e1 0x33243ee4da98d02 0x2fce5f987ac9993 0x4046d5c0810375) (w 0x36b631f8ab08203 0x36be31f8a0f03fd 0x41e08386a70d7d 0xbb4174833903ed)))) (q (q (q (w 0xbb6148888906e2 0xce618d892b0499 0x1afe14780771301 0x2972495caad0d95) (w 0x1d4422e4a5d8522 0x1d445234db194ba 0xa4406d4a4788ba 0x10ac5de845c81b7)) (q (w 0x1e9c28c879e9b67 0x1f5c19e88669b6b 0x1f5c0a6884a9b6f 0x117446588889b73) (w 0x12d61d184b49b77 0x30e26dec6f71809 0x1b3c61c4d699ad2 0x2b560ae8ad49b7f))) (q (q (w 0x1e64409842d0501 0x20cc0a987cc8503 0xdc413a830e9b83 0x1a1237fc70d0dfe) (w 0x8c413e4dc38b46 0x371e03281ac9b8b 0x61e0038009030d 0x36de1b788891b6d)) (q (w 0xbc26e4c0ef0019 0x62a178c2cb0676 0x1ff20c5c0070012 0x19c0d44dcb82ba) (w 0x373e1af8dc69b9b 0xd76079835d0355 0x32521ecc04507b1 0x7fc1afc5e106be))))) (q (q (q (q (w 0x374e03080bc9ba3 0x34c00286c302c5 0x58e1e887d4800b 0x1b0e17b86430d01) (w 0x375624884990275 0x20ea6ebc2bd0639 0x6a26ecc8390ba6 0x7a43e34ddb90d6)) (q (w 0x377e07a81429bbb 0x378617f85a70cfd 0x378e3f786590fd1 0x21226f2c1e90f99) (w 0x22a26f3c8630a32 0x37a6317863101d2 0x1f2a33fc6430cfd 0x8d45374deb83a2))) (q (q (w 0x37b628d8a2e94df 0x1d8e11a876314f1 0x20226f7c8e30d11 0x37ce4078df18cba) (w 0x7446dfcdbf0e8d 0x37d60408ded9bda 0x37de1e8814d1581 0x37e628d88d31871)) (q (w 0x37ee0e881db0f25 0x22d660b88d11169 0x37f60fe83550bd1 0x217a6ffc2e30c61) (w 0x202a700c81f046a 0x380e4a78813135e 0x2aaa60cc3551831 0x30f43ca4aab9b7e)))) (q (q (q (w 0xa4c3ce4c3d9bf6 0x7343e84dbf9076 0x1e4c6fc879e9bf7 0x381e1a18d3e9c0b) (w 0x38263df81ef105d 0x382e0ee81d70f61 0x38360ee81ef0f55 0x316c3d481ed0f25)) (q (w 0x383e1ac8d3e98b7 0x1eaa708c2ad1945 0x1e42709c1db03da 0x384e709879503ae) (w 0x1f3270acdd9107d 0x1f5a70bc7b303c6 0x1a3a70cc7bf03c6 0x3da70dc83f1bb2))) (q (q (w 0x38760d381ad0932 0xaa615382a91341 0x24a410f85ad09e1 0xfc42e7421f979a) (w 0x986130806904de 0x1f32278c3571ac9 0x20460945ad987e 0x387e202850e9acb)) (q (w 0x38863a5842d1689 0x17a21cdc39b096d 0xd645c74bd597aa 0x88e31f8222971f) (w 0x2e3a711c39715c1 0x193e1ac85e10c9e 0x106a712c269056d 0x1bc4498827b0b16))))))) (q (q (q (q (q (q (w 0xe84713c7750ed6 0xa4c5df43a18526 0x28d451487ce977f 0x1efc26088428f9f) (w 0x38a64d4884a9087 0x92a715c1671231 0x20c62a498d931a 0x38b632c886098ab)) (q (w 0x24f2717c62d0b25 0x2540e4493d86ae 0x2c600c80b09c63 0x25a23cbc2730f2d) (w 0x7f43274969821e 0x3c60fe80f08c9f 0x341a5ecc1fb17b1 0x14fc4ec4d0785f2))) (q (q (w 0x342e15f8d0a93b3 0x34da6ccc1d91b31 0x7346fb4d3783b2 0x38ce2bb862e9bef) (w 0x276261dc0df1875 0xefc4e249d98c8a 0x228e19688a2877f 0x37e24e2c1e914a9)) (q (w 0x17042bc4a5583a2 0x38d612e824c9bf3 0x214a308c61106f5 0x1cbc63e4e378ba6) (w 0x38ee6a8800c9c73 0x13ce2b782b109e5 0x27271ec9f508b6 0x30c446b4e3f809e)))) (q (q (q (w 0x74c3c94c3193f6 0x390e0e68c389c83 0x15ba51bca370f55 0x72c7204e45945a) (w 0x138c5a14e41946e 0x38fc0e144e38ad6 0x10bc63e4e3f838e 0x392621788869c8f)) (q (w 0xfa725c153187d 0x1f9a474c56f11d2 0x30f661e87a11bf6 0x2b82485c3571215) (w 0x236c5804ae18716 0xc3455f8bde9bf7 0x15ba55fc6fb11b6 0x393626a8ca11a5e))) (q (q (w 0x11c453a89bb14b5 0x70c54b81889c9f 0x39261498e48952f 0xc32728c4710a15) (w 0x12e2729c3330296 0x2cb41c44e558b22 0x2be625d8af8965b 0x81a72bca0914f9)) (q (w 0x1b4c37986df0006 0x95416382130007 0x2274537830f04fa 0x1b2c46f86ed046a) (w 0x1a7a109c15d0d92 0xae45374e5991e6 0x396e5c781fe94df 0x28dc3e281df0f29))))) (q (q (q (q (w 0xa7c1be4a379c82 0x117446e8cb09c83 0x32c272ec1530a36 0x84c5384e5f82a6) (w 0x38343ef42138102 0x7b43cd4e0b9c16 0x9dc06d827c9c1b 0x20540f787ae81b7)) (q (w 0x146459786528f5f 0x398e2158c529cc3 0x21c2350c5d10d41 0x26843bd4e6582d2) (w 0x1f123bdc09500a2 0xdc2733c17b02e2 0x1c3c44446e98dd2 0x2ece5d9860e9cd3))) (q (q (w 0x2ecc3aa866f1cd1 0x2222734c2910ac6 0x19b4338860f0d66 0x38343d84e6b8522) (w 0x37ae6f587de9c1b 0x39b61b9866f0c1d 0x1f12737c46d0c65 0x37ae6f581e903ba)) (q (w 0x39c641281dd0fc1 0x20ae41581dd0fd1 0x19aa739c0370179 0x18d273ac519065a) (w 0x1e4273bc0e501ce 0x36aa73cc1f103de 0xcb46c74e7b81f6 0xae42264e7d91be)))) (q (q (q (w 0xe0c2ef8a8c9cff 0x39be3228e6e9d03 0x142a741c64114bd 0xefc22d4e8587c6) (w 0x1e060be87809d0f 0x3a261f181830a1d 0xfca4c9c4731325 0xf744dd4e859d0a)) (q (w 0x26264c4850c9d17 0x2b1a3afc2310ebd 0x1dc7244ac781f6 0x3a360bf88709c93) (w 0x2b9a747c1e50f21 0x43c6744ae7822a 0x7840f587929d23 0x3a56628800c9d27))) (q (q (w 0x1ea25d3c113174d 0x7ac3df4e8f9d1e 0x4344c547bf8f4a 0x3a666e0830e9d2f) (w 0x26a274dc29b1305 0x26a44064e9d867a 0x3a8674b800c9d3f 0x18c2751cc5710d1)) (q (w 0x274e3408a0f13a6 0x202c3e389550ff9 0x3a962fc857892ab 0x355c4064ea78bfa) (w 0x208a754c8010f32 0x1f2440e881f1d3a 0x1f1c74e880c9d57 0x1c243c288131016)))))) (q (q (q (q (q (w 0x2a8c2368a7e9d5b 0x300c2b54aa389ae 0x125c54a8a5e9d5f 0x71a758c4d7091a) (w 0x30ba759c9f70236 0xedc2584c2f822a 0x3ade08681c69d6b 0x3ae63cc8bf90ff9)) (q (w 0x3275dc32d1305 0x37407b4ebd985e 0x3b060bd89f09d7f 0x454761c0990391) (w 0x203450387fc9d8b 0x4544c54a079026 0x3b1e4f983889317 0x2032747ce931d1d))) (q (q (w 0x204c40587c7187e 0x20fc658884e9d93 0x3b243f9484f90c6 0xfbe20183ee9d97) (w 0x13fc714ce291091 0x213e3c28935109e 0x94439c82190d55 0x12042348b6717fa)) (q (w 0x12da355c36f0d1a 0x3362011c023003e 0x209441887398ba6 0x20bc3e58827105a) (w 0x1f1439c87ec9d9b 0x1ce63f287e10fd6 0x213c18680d50d55 0x1d43cc484f861e)))) (q (q (q (w 0x73c3c94ecf9002 0x27bc2b7479383b2 0x3b4e0ae84fe9da3 0x20de41e8659106d) (w 0x28a476ac7411da5 0x1c3c5b387fe9daf 0x3b661e884fb0e8e 0x20b43d1842d1199)) (q (w 0x227276cced910a6 0x13ec3a386f11936 0x3b6e405880507a2 0x7c42b04edd9002) (w 0x1f9a76fc8591062 0x348e70987b91a46 0x201a738ce711069 0x7744164a3b9476))) (q (q (w 0x7744134ee190a6 0x28ee51d87dc9dc7 0x1e841968ce71d35 0x3a6e414885510a6) (w 0x1bca772c1f10f45 0x86414a82c5019a 0x2d9c1b78a29061a 0x1e3438786cf0d6e)) (q (w 0x20940ae832d1c36 0xa563f0883b1066 0xcb453c88e31351 0x211c4298d0f0fce) (w 0x1f92162c82910aa 0x3b843f546f39dc6 0x1bc6df88869dc7 0x1b6c67289a10fe6))))) (q (q (q (q (w 0x20ec00681671aa2 0x35d2443c8351072 0x2b2c4d44ee786a6 0x3bae0f687bc9dd3) (w 0x300c3d981e10f99 0x20d441284d909aa 0x236c3c18e9e9ddb 0x3b32777ccb11d3f)) (q (w 0x72c3ef4ef19806 0x1ea2779c7cb0f62 0xccc6a04ef583aa 0x1ffa77bc3d102a6) (w 0x1ef277cc7ad03de 0x159277dc82d03de 0x2aa6554882f0856 0x86424085d70c79))) (q (q (w 0x2ff45b286530d1e 0x174c1844efd865a 0x2aa477e882f1352 0x1c3c65883d109f6) (w 0x1d2c3c788db0eaa 0x2aa62af874d0f0a 0x38a6413832d1c51 0x10ac589cb130f15)) (q (w 0x1f7a77ec84b1c52 0x2d9c413882d1b22 0x1d543a5870f11b6 0x39c414a4eff8abe) (w 0x39d43ef4295907e 0x236c1e88aa914f2 0x1aaa780c55f0e96 0x3b4c196830f019e)))) (q (q (q (w 0x1fac416815d1452 0x1adc46d87851e02 0x1d2c3a6870f0d9e 0x26a2355c55f0eaa) (w 0x7743f6842b1626 0x23742ad4b13865a 0x20bc3ef842b14f2 0x1aac77183d11626)) (q (w 0x349a355c5591dfa 0xbd441e4b1380ee 0x182c154866703fe 0xdec11282850aca) (w 0x386c344832506f2 0x1d3c3a6894f0f0a 0x20ec41f8dd90abe 0x38440ff45659072))) (q (q (w 0x1fb2771cc1d0ccf 0x32c2780c84b1b22 0x1e3c46d83d10612 0x3ba677489ae8613) (w 0x1d3c3a6894f0f0a 0x3c164678c029e07 0x3c1e5bb8a091919 0x3232784c2351ded)) (q (w 0x3c147834aa39546 0x24264848abc9e0f 0x15320face7503e9 0x3b6273ac383070a) (w 0x2acc27d4d979b2e 0xf4411a844d0b7e 0x2ace3c788db0df6 0x1c1c55981f510a5)))))))) (q (q (q (q (q (q (q (w 0x3b66196861716ce 0x1fca785c0230139 0x43c66d4d979b2e 0x365c0608c270046) (w 0x181476c82850c2a 0x336e2f885f50fe6 0x1afc3cf8d511d79 0x104466d8849046a)) (q (w 0x15342318409081e 0x2ddc2f88a0914b6 0x2e9c73a85510a26 0x17d43f988011e0e) (w 0x3b94429479f865a 0x43c4e9889a99b7 0x51434681c30c6e 0x8d45598d410f06))) (q (q (w 0x353c3de4d9787a2 0x214c66d81ef1aa2 0x144c5bb85f11b2e 0x20047838ba70aa2) (w 0x1e7c19685f50fe6 0x38842b0479f900a 0x353e216807719b7 0x1e823cfc79f0ffd)) (q (w 0x365e73c87b903d6 0x70c0e381671e15 0x1e7a710cd97021e 0xa144ef479f8bde) (w 0x1fcc4f28edd0caa 0x7fa73cc579060e 0x2e9c73c8ee71a22 0x17bc2f885f5127a)))) (q (q (q (w 0x67445f8c269cf3 0x39e4159837b0c2a 0x118c2a684090822 0x17ac2bc8a5b1412) (w 0x1e7c49e85f10bde 0x3c1c73a85510a26 0x3b7c3d345eb9026 0x32c23cfc85919ae)) (q (w 0x1bfc4484cd78e82 0x3b4c3a387450d9e 0x1adc06846ff82ba 0x1c1c3a380d196ca) (w 0x2acc145828709f6 0x1fac0fa83d1046a 0x118c37f87e70fc2 0x17c42fa8a5b0fe6))) (q (q (w 0x39d430286170a26 0x7d61968f070bd6 0x1ddc16682c9115d 0x157c3468427090a) (w 0xcb43aa878d0ac2 0xb2438780d08593 0x2044c0828b050e 0xfdc2fa87f3046a)) (q (w 0x17c42bc8a090a9a 0x1f9442488330cd6 0x144c19681f5108e 0x34678385eb0c2e) (w 0x1d1c3678a711a2d 0x1f7c416815d1962 0x144c0688827104a 0x17ac3ee40d18bd6))))) (q (q (q (q (w 0xf4411a8d4083eb 0x1fcc3ee8ee102ba 0x39c4289832d0bea 0x1ffc78385eb01a2) (w 0xb2437988468593 0x3462f58f0701a2 0x1c1c38486fb1211 0xb360ee88068593)) (q (w 0x17ae21688d31531 0x342335c2e514ed 0xb343ee40d18bde 0x5745e28ed2859b) (w 0x1bfe2b98e568de7 0x1d1657487670f31 0x29c23bbc5f11135 0x296c3f984631daa))) (q (q (w 0x39d428988010bea 0x76c6888744915f 0x1ddc2f888af100e 0x344783855103ea) (w 0x24f477381fe81a3 0x38425a41f59a22 0x2d7c61344b58012 0x103c20482b30c2a)) (q (w 0x34440247458822 0x12d445440d19026 0x123424b86330d02 0x20941968e1a896b) (w 0x15042a28c56915f 0x2a8423187c70962 0x202c1e885d3159e 0x144c3ff880d065a)))) (q (q (q (w 0x1a32484c0d11002 0x226a53bc30d1762 0x314a484c8051212 0x1e0c25889310716) (w 0x10ac56789a908c6 0x201c406880b1763 0x39e61968513178b 0x1f744058e9f1b21)) (q (w 0x1ffc73c88009b23 0x253c3368b829cf3 0x21344248efd0f12 0x211c419884b1c52) (w 0x34428989091cf2 0x253c58189ae9097 0x13ec35c8743064a 0x2cb42b784630846))) (q (q (w 0x2a843e385410a8a 0x20342e9880107a2 0x344289880b1136 0x30bc44346b99096) (w 0x19cc3ae484b974e 0x18244d783b30436 0x1d2c3b587830ab6 0x10ac2bf85d30612)) (q (w 0x2034405832f0662 0x20045e288071136 0x201406885130d72 0x213619687fe8d73) (w 0x226a443c4510add 0x1d3422e49098bee 0x1ae648486b8978b 0x15042a28cbd0cf9)))))) (q (q (q (q (q (w 0x38a65c88d7e985f 0xf046bf4e7994be 0x12c41db8d7e9d7b 0x3b7676984631dab) (w 0x3b7e32188bf1c39 0x16b641d85ad1071 0x217c3eb8e011ded 0xb943da4e01860e)) (q (w 0x16b4700829106da 0x1e0a2d6c32d0592 0x1f5c3dac9a91566 0x16b40a98dc10faa) (w 0x327c2fb8ef1065a 0x189c5b545ad8a26 0x300c59685a5072e 0x16b42a08545185e))) (q (q (w 0x1ae406885ff0fe6 0x2dae658880a8b5b 0x189c34285ff16d1 0x300c59685a5072e) (w 0x1da43c44ee1985e 0x16542e9868d10a6 0x1a043428abb0c6e 0x1da6148836d05ca)) (q (w 0xa4445182e51575 0x228e6ec883b104a 0x22a425b858f0c61 0xb945b28e09021e) (w 0x1a3431b86810cfa 0x217c55987070f06 0x17fc3f98ba710aa 0x10ac57e4abb860e)))) (q (q (q (w 0x1e144a788530d1a 0x1c1c384870b1566 0x1fcc55d82910ed2 0x1ed441647698bfe) (w 0x1fcc4518769105e 0xecc3ae47698bfe 0x156c304828d0ebb 0x10ac3a5876b135e)) (q (w 0x20b441485d30612 0xcbc1988825105e 0x17fc3f98769065a 0x213a3b4c57f0cca) (w 0x11743aa874d0d6e 0x1cda3dac45d1176 0x232427d8561084e 0x213e383870d11b6))) (q (q (w 0x2d9c5fe82190c79 0x2aa4242884f16ca 0x1a342ea85d707a2 0x11f458544858d1e) (w 0x236c46484fb0ac2 0x2aa424287830f16 0x86c3ae448587a2 0x1dac4d7855b1706)) (q (w 0x174c184842b0e96 0x2094417882d1052 0x86e196832f0662 0x121435b80cd0619) (w 0x7743a386c91452 0x1fb4780815d1cfa 0x2ec441783318c2e 0xb243da44858936))))) (q (q (q (q (w 0x20b43f5815d03ba 0x12142eac61710be 0x86c3b482c5052a 0x126c2bf85ad0bee) (w 0x199406886170a26 0x236c6d0421b8d72 0x18dc14ac68d0f06 0x2cd42318c8d1cf2)) (q (w 0x34428985791412 0xc1c35c8ba71002 0x3a0c64644858436 0x1ae410d80d1193e) (w 0x3b7c02585ce8b5b 0xd8c2f68167079a 0x236c0fc800d09f6 0x1e0c23186270602))) (q (q (w 0x1a342588b1f022a 0x190c5dd83b7114e 0x300c73c856f0c6e 0x144c24285ad0a8a) (w 0x86c35c8ba701a2 0x3b4a242c84d060e 0x2754231863719da 0x144c64f873914fe)) (q (w 0x3b4c15c8ce28b5b 0x57435b88db061a 0x22bc3f0878d0f06 0x1adc3c18a768baf) (w 0x5742f6c74711b6 0x18d239cc7ed1e02 0x1d7625988571752 0x3b4a39ccacf0e71)))) (q (q (q (w 0x1ce43f5815d0bda 0x300c2eb875d08c6 0xc1c28985790b5a 0x121435c821b01a2) (w 0x1e0c46d8edc8b5b 0x175e71486370d1a 0x346453f8acd13a9 0x15ba2f6c513193e)) (q (w 0xa441b682e51776 0x3b4c3f685fb0fe6 0x1c3c46d8ed508c6 0x18dc346878d0f06) (w 0x1ce660185131c52 0x300c39c85d70fbd 0x34428985ad0bda 0x121624286b90436))) (q (q (w 0x16b62e98def1961 0x2632242c84d0909 0x97e2fd8edf04be 0x5141e8880b0b9e) (w 0x236c27f84fb0baf 0x18dc313868d0f06 0x275423183070a26 0x103c5d386b901a2)) (q (w 0x12342a684030822 0x154473a880114b6 0x1ce6426821b090a 0x1ecc09e81a10181) (w 0x3ec090879d0846 0x1584172828500de 0x224c514855f1a9a 0x1b243a68b6516ce))))))) (q (q (q (q (q (q (w 0xcb40ae8e7d0592 0x20ec41287e11ce2 0x20aa090c513106a 0x117462985b90b0e) (w 0x1e0c4e589310f1e 0xcc44d485d30856 0x126c16285d507a2 0x161430742c98cca)) (q (w 0x10ac3f980db0522 0x1fb43f385fb0462 0x189c76985cf0fd2 0x253c52d851308c6) (w 0x103c20186f111b6 0x15343c687830f12 0x39d431b84970d1a 0x1ce42a881210592))) (q (q (w 0x34435c821b090a 0x86c35c89d50a26 0x36e06884851cea 0x4864d488e31961) (w 0x36e42680db0ffd 0x125c504858d0cf9 0x2eec3138b688437 0x2cb461785a5072e)) (q (w 0x17fc10d85550712 0x327c25a8c8c8593 0x274025825e8663 0x71440585fb0b9e) (w 0x20040a283cd07a2 0x144c46d84ff09f6 0x97e3138463060e 0x13c2242ccbf0c05)))) (q (q (q (w 0x17ec663800d02ce 0x1a34192837b090a 0x45407b825f0f06 0x18dc17d82fd0962) (w 0x8245dd83b7114e 0x15047738c031cf2 0x15bc47a82c90662 0x344183851313e6)) (q (w 0x97e35c80db174e 0x19f44f2858d0c61 0xbf477587a28593 0x7fc22e89fd183a) (w 0x2acc464885f10a6 0xcc634687830f16 0x38740b38b550019 0xcc4192837905fa))) (q (q (w 0x153420882c90c6e 0x17dc10d87f31096 0xc1c28985a10bfe 0x86e2a88ee7174e) (w 0x13fc27d85d71001 0x118c183851311b6 0x25c42e742c98c4e 0xde41bd82fb090a)) (q (w 0xb243c1868d064a 0x189c5d7840f0822 0x12d452d86370a9a 0x39d4773821b13aa) (w 0x144c5d3825f0aa2 0x1ae406d80d1060e 0x97e46f8d8e8437 0xb2633e858f0c5d))))) (q (q (q (q (w 0x15cc35b8a6f0c61 0xf4465887630e8e 0x20043ee880b02ba 0x5742d6880c8663) (w 0x2004242c7dd1016 0x17fc3f983310c6e 0x86c06885f70a26 0x18c417a8bb88b0f)) (q (w 0x1f522eac6810c5e 0xccc3e687d70b5a 0x175e2898d190bda 0x2a9a39cc0810fe5) (w 0x3dc0c58ad309e2 0x229c17e8475022e 0x300c2b78bbb0eba 0x175431b86430bae))) (q (q (w 0x36c18385791412 0x3442c3821b0d72 0x19f475e8c9e89e3 0xccc3e345d794be) (w 0x1ae42c3821b0bda 0xd5c70e45ed81a2 0x1c0c58ad304c2 0x12c423a8627022e)) (q (w 0x2eec1db88a705fa 0x190c2f68c030ade 0x34418384f10bae 0x161c10d86b901b6) (w 0x26844e58d4c8317 0x20d441d8dd90f3a 0x37646f78ed284c3 0xdea242c4850fc2)))) (q (q (q (w 0x1d1c19286f11aee 0x1f7476986f30102 0x8c42fd87f31002 0x118c31384850b9e) (w 0x12164ea863714b6 0x13c617d89d71945 0xe2420784030909 0x161c0c58e75096a)) (q (w 0x34418385130436 0x12c2068c6b901b6 0x123424b80db8592 0x204c06888048317) (w 0x7745318a7881a3 0x12160e78ef48437 0x38043e38e4b1015 0x20142ff87f30be2))) (q (q (w 0x226c28985f71002 0x12d606884d719e2 0x202c21582911d75 0x1fcc40688070ffe) (w 0x1aac16245878bfe 0x20042f88586858b 0x161e25a85f70a26 0x1ecc45781ef165d)) (q (w 0x21522f6c835104a 0x3bf442346ab9c6e 0x4840478a9e8d73 0x23e42a8e9b10a6) (w 0x1f847388e7d1499 0x1d762c3889a8de7 0x1fcc31886b71cfd 0x157c2fa86370eaa)))))) (q (q (q (q (q (w 0x1d8e19681ef1662 0x20943d988390bda 0x1ad422645ed906a 0x18c423182b909f6) (w 0x1e0c34686370c5e 0x214c19683d11566 0x3be42af47699052 0x1e8a3c4cab30e96)) (q (w 0xa141478615184e 0x1e243de81ef1db2 0x15e43b48605065a 0x17b42fa87f30ffe) (w 0x23c3f946058af2 0x23e4148769065a 0x3be43328aa91015 0x137c25d86170a26))) (q (q (w 0x103c2048605011e 0x17b4248854d0822 0x1d7426f85870af2 0x144c06884bb096a) (w 0x21243b186b8811f 0x23c3db8827108e 0x12d425d85130bda 0x15e4068875d09be)) (q (w 0x1bcc412408f8b0e 0x1faa2f6c8351066 0x29c42318605961a 0x17d433b87f30c5e) (w 0xa1436788db0c2a 0x157c77f87550e96 0x12ec2f688071c16 0x17b416288050a26)))) (q (q (q (w 0x144c24d8579011e 0x103c20484bb0c2e 0x161c25a84910a9a 0x23e068875d09be) (w 0x95c2ed82911939 0x2d945fe868f0432 0x1d543a6870f0f0a 0xcb42da855f1402)) (q (w 0x137c25d85131df2 0x23c1fb88070ffe 0x124425a854d0eba 0xa7c651408f81a2) (w 0x2882162c1ff04af 0x161e27f800d08c6 0x156c21587771019 0x20042c388db0e96))) (q (q (w 0x5140b38165100a 0x161e45e810f0386 0x174c215830914cd 0x1ddc406880b1b22) (w 0x124427a85871002 0x12d42a888071cea 0x201428980d10976 0x344449e81fe8b0f)) (q (w 0x7b4771879c8bb7 0x3b9c3d981f50aca 0x2f74708803e83eb 0x17c35d87588acb) (w 0xf4c01685d9042e 0x29c306827b014a 0xa4c6a78bbf00ee 0x253c3aa86bd0de2))))) (q (q (q (q (w 0x7b4215855b0e9e 0x174c18489a8805b 0x1d2c3a687851016 0x176c406842b0ab6) (w 0x12ec2898ee703ea 0x201426f88070aa2 0x23c06884b50b0e 0x29e25a880680bf)) (q (w 0x1eb401685650f31 0x63425d8801101a 0x201477384df0cca 0x10442fd85ef0fe6) (w 0x17dc44d80a707ee 0x154473a854d0812 0x144c0688491096a 0x3902016c08f00be))) (q (q (w 0xf44512405f85f2 0xb60168812811f 0x29e0ee8a3d14f1 0x78417782351309) (w 0x1f343d988390656 0x346412883d1b82 0x3b420facba71669 0x20da177c02d0a7e)) (q (w 0x34606887f30bfe 0x226a184c7971db5 0xc2425ac7f30bfe 0x12c423180d10613) (w 0x3462b78209076e 0x159645c83b7163d 0x150c28982ef01a2 0xb42a388f30a7e)))) (q (q (q (w 0x20cc76b87e081a3 0x202c3c387dc8b0f 0x12dc07d8587100a 0x1766596839708c6) (w 0x226a2edce2d10b5 0x7643ce45d98bb2 0x118c18488250fc2 0x17642b783b70962)) (q (w 0x144c06882ef110e 0xb4479853f0a86 0xbbe1cc888e81a3 0x20143e38e5f1015) (w 0x37743ff430991b6 0x3bec42945d9900e 0x202c72e88068bdb 0x350235cc80d0f8e))) (q (q (w 0x8d435dc1530656 0x1bce42987d11a1e 0x176440286b91001 0x20cc6b587cc8d73) (w 0x34435c4759906a 0x2c6c3a546b98eee 0x202c40383d108ba 0x244c25b475d901a)) (q (w 0x1cbc2ad87f50716 0x13ec58d87430e96 0x202c403842b07a2 0x2cb42318513101a) (w 0x2014400854b0a92 0xb435c877701a2 0x37ac40347639136 0x2cd407086348ed3)))))))))) (q (q (q (q (q (w 0x1e2659685790966 0x144c2c38e23162d 0x181676986048f6b 0x2cb4231875d0f69) (w 0x144c016854b0a92 0x21443fa885c8f6b 0x1cbc1c588650cb2 0x32c407d8743096e)) (q (w 0x176c0ae83d10f0e 0x144c3da88371bc6 0x1ae43b180d11476 0x201a068c8050eee) (w 0xe0c5cc45db8a8e 0x34648480d08d73 0xc3415c8cf30df1 0x1fcc65887470d6e))) (q (q (w 0x1f4437981530656 0x214c42388351052 0x23cc1e08bce8de7 0xc023b1c63f0cfa) (w 0x25d425b82db021e 0x22a437c8e6f0b1e 0x18fc507867d1252 0x22a431847b5974e)) (q (w 0x18fc5d387b50af2 0x39743f647b59252 0x20ce76b87c50fd6 0x20cc3f28d0d1675) (w 0x4b42c380c51342 0x1be42c784b701f6 0xd8413283011152 0x25d4204841105b6)))) (q (q (q (w 0x118c23a848d0a9e 0x1bcc50785a301b6 0x144c31f867d1252 0xb406887630f6a) (w 0x11d44544361860e 0x15e452d85878c62 0x1ae431f892906c2 0xc1c01680d10ec6)) (q (w 0x1d8c18387b50ed2 0x130a1b0c02d01a2 0x2c5c2d285790b0e 0x19f4494830706c2) (w 0xd8601680d10c7e 0x170c18085c1075d 0x1ae42f789d48b0f 0x168e2fb863f0ec6))) (q (q (w 0x1bce6cb8e0d1051 0x1f722c3cb1f0b0d 0x1ed640280fb1dae 0x201c70582f71ba1) (w 0xeec63185870f6a 0x168c2a3854b162e 0xd842fb84c308c6 0x19f450789290a26)) (q (w 0x34601680d10c7e 0x201a1b0c8db1ab5 0xcc440243bb9c16 0x36344ba43318a26) (w 0x18c459088f30b0f 0x17c42bc862f08ea 0x168e01680d1060e 0x168c3dac8cf0d71))))) (q (q (q (w 0x12c42c881f48b47 0x201c62d875c83eb 0x43c4c788051002 0x18c42c8800d096e) (w 0x102420883550582 0x7d4246854f12ea 0x2e9c183851316aa 0x2c842c3863083eb)) (q (w 0xc1c5d381f50af2 0x18cc08582c083eb 0x2ee44f545878966 0xcc43f985ff14b6) (w 0x37f418388f303ea 0x7d601680d10b46 0x201440582350ee1 0x15cc3f983319002))) (q (q (w 0xb04231863113d6 0x2e9c2b783b70962 0x18ba3f2cdfd060e 0x17fc2bc89eb1772) (w 0x161c07081169067 0x161e2598a570c66 0xb0431885730661 0x1fcc2c3846308ea)) (q (w 0x1f946fe83071066 0x144c2d181f50d72 0x18420fac0d1005a 0xd6c34d833186b6) (w 0x161e0fa802d01a2 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,34458149229023189350547495),(2,25087350714439489479065606),(16,11879637135),(17,118761685377159),(20,118211594215559),(22,76171292748756839694975035),(24,1121530463943221474),(25,6789163014883785252999),(28,954875282531164297),(31,62871522110316104501043340),(42,1094495120404078731),(47,106114617516185),(53,66498447197157976588845200),(69,788223404620783751),(70,7933036814230610911367),(71,109412398870107956041179215),(75,64683988425964372960100495),(79,927837191354318991),(80,4612203982417885093917),(83,240188176272918688670088126495),(88,114910240563337),(104,601705660287981833731079405627),(107,65289816507438526236926088),(109,75264635376620353927962834),(120,7121258451406152687760),(128,86441406191725022686732313),(131,3172948079714691530758),(140,17531121683048928624328710),(144,309519165923766794971609792538),(163,1841989291971141638),(164,309519165923789313519502458912),(177,8633778838071021232156),(183,1094495670428213395),(185,8966104026352293486731),(188,1053962723153666195),(194,7490215850328657715346),(195,981871590655615111),(197,75264598429083513422274773),(215,96217938993287),(249,2312459644814704246859858249646127),(250,40546383076396361060324123303507886139),(251,222104838832168),(258,31131758528153741401669642),(260,123709286916241),(265,2312459644815663563120083462258719),(267,1621361843598065703),(269,240188176272882659873069162527),(271,5132066197314019215469570044534936),(272,833262149740863630),(273,76473745663680668939780263),(278,1049444828667314345),(285,120407194804371),(299,136902151102633),(303,1032515439619671655611281924127),(304,2776769487173769353358490985398902126799339552),(320,623965304708416006500263616559),(330,579393721597479932114116403260),(331,279799839124937236307484409873),(332,1842034374364004401),(336,1139540462124204220),(340,7600927850414807457873),(341,132503232192657),(344,15101239504),(346,594274090083935937876026572940),(349,309519165923789298674753200160),(354,1121502422168363180),(356,75264635376620353927921863),(358,123155906043937),(359,7707625170669437038695704552898632),(360,128150416794022560659816468),(374,1000352270272777440785355505693),(375,968386083560824967),(376,37783359374302366711218200),(388,124830224933307445206966331),(395,9335142501614171562171),(396,846779545692659851),(408,1139543212782264477),(412,8633923006042299809964),(415,37478951172067865624117276),(430,9335043392731394293913),(431,9335174031210683146397),(432,12802549347244810297376),(434,9298028310144627409052),(435,76169411027718040785748122),(448,216059672625224),(461,1040450275608486038),(464,279805884750195533073965260814),(471,139104060121269),(474,124523196739434889154707464),(477,1008911880251703329),(479,1135044011537080521),(491,132505379938449),(492,12175328513094859710491),(493,32039854976035745423245318),(498,1058469622188712090),(503,1053963823470985419),(505,8634067138824709456076),(527,1013428677844287695),(542,1121520016837714127),(545,116562259992721),(549,1080987069898670224),(550,11585037196439035723823),(553,76473745663680668939780273),(558,12987016787981905813536),(559,134705611301043),(571,1089990971155439762),(578,702645109115854879),(583,1135041812513841332),(602,2031662),(607,1117015867252736089),(609,8597218685024632193230),(614,36271058496239748084465688),(625,132506252443801),(632,136903694753961),(633,9150598488137800417432),(638,240188176272891670371462545434),(666,139103053766856),(667,121510733349021),(680,1135030266232520860),(681,12987016787981636993041),(690,8302003219252859101337),(691,133055739748507),(707,40546383093731450729922666888785674299),(719,13577348635934797078569),(720,1121523315305357481),(726,309520072839559989372977274906),(728,74962293209714411527602344),(737,1139547611231772898),(742,34156139369260888915304480),(746,616567893005251421379734544570),(747,41875732791403442469363642498874540247),(748,123158188490785),(749,139103053258848),(753,12322934001327489499150),(756,9335151511563211866284),(757,29319845682366284873023505),(758,8634085138375918829601),(770,856725235175516114528133308475),(777,139104932995265),(781,9150454358104169881752),(783,940939013525403965817992208413),(786,103916265373864),(796,37783396502000237560561704),(797,36271648864101102483046444),(798,36272091640008663774887976),(804,9335174016365196017848),(806,1121515068766748853),(807,9335169527061300125869),(809,14020088509750865256508),(810,9298276039463032750258),(817,1837534626316075094),(819,1121502422168338577),(821,114857140314784724117061689),(825,7708187196958688130282974519984208),(826,1020099166546597742856454406176),(829,1753191),(831,1121529913448792245),(842,136355885326525),(848,1139544860908814445),(849,213856219643910),(850,117657945956491),(851,216055242899462),(852,213308745809960),(853,8855491120847081283680),(854,1823983689688825871),(855,224851335921670),(856,224853617901608),(857,3023169),(858,2842939),(859,3547451),(860,1008927827197239452),(861,27808651491859996669722653),(862,3547409),(863,23878683284360327426474001),(864,2351385),(865,1121529912375025817),(867,3383583),(870,1292568830941724704),(871,3547423),(872,218256548134952),(873,216057524879400),(874,3186983),(875,123709823869082),(876,218258695880776),(877,96217939001483),(878,3318087),(880,13355929156955920621615),(881,3350823),(883,5132063722038993922395282962063532),(884,19647258394225192691089440),(886,3481903),(888,3547439),(889,1008911879848984609),(890,116010960453811),(891,222656742391880),(892,1139547611231699122),(893,3383611),(894,32340979549718945017839630),(895,9298276039462697451619),(896,3121467),(897,1121502422705234089),(898,76473708734147778764562586),(903,3547457),(904,1013428677374484683),(905,123709756735695),(906,2842959),(907,11585118278274758623261),(908,11806208973589243494429),(909,224306009833544),(911,1053937981860438171),(912,30830781564451929039388678),(913,1053958323832209555),(914,1085491220020134095),(916,5132066197314388150353245138157755),(917,3023183),(919,3481935),(920,2744623),(923,34457559077345613054541842),(924,95662813470735),(926,9335174031207529119901),(927,34155733486843123370377230),(928,2842911),(930,9187564037727346761873),(932,7708172360418669915138071471022162),(936,3023201),(937,986403780672577675),(940,856722215075089812891990868027),(941,198467486580808),(942,4868357728522602319899572935712800),(943,1860080661596823626),(944,3416427),(945,9335174031210012451032),(947,132504104698001),(948,1008911880251736097),(951,118210050777247),(952,32342381650910976496230442),(955,2031857),(956,1121529913046376658),(957,2676343981455661902829077669005107745037615136),(958,34156139261156903793066016),(959,1085473625149415596),(960,990912328303370379),(962,3416445),(963,264946977058585753522872246294),(964,601709589223104099732432715962),(967,3383659),(969,702640711069343775),(971,1080969473349263407),(975,871585958248612627274888347740),(983,7084387477404552478753),(986,8892326058906917347484),(989,69518842983037269615321177),(991,8855121781696299016225),(992,1080981022584717456),(999,86446239585456102966550550),(1005,1135026963334570077),(1009,842272098110234792),(1018,12322934001327489499206),(1020,8264925050529462878257),(1021,1080959577744744497),(1045,8486367051903113371681),(1049,73753441168072725287567535),(1051,136354878570574),(1056,132506252288153),(1057,8855401009271242760281),(1058,136902151209113),(1067,1121514518809747640),(1076,1094495120471548102),(1077,14832836817),(1078,11142049619144025038865),(1079,2629919),(1080,103366643671194),(1081,1292568831210160160),(1082,132504104632497),(1083,119311441690777),(1084,3383599),(1085,12986944725439260139551),(1086,83022926962826),(1087,1589788262728417302),(1088,279803768724178316658479456278),(1089,119311240405195),(1090,1508768004556062768),(1091,123709555286161),(1092,11806425149669892284448),(1093,14206428078128464511811598),(1094,12987016787981636935697),(1095,968386083359498375),(1096,10551947470165694996494),(1098,2031703),(1099,2031830),(1100,1884281),(1101,2031846),(1102,11142315338119512449038),(1103,102816753819818),(1104,1094477525801844870),(1106,14020088512500382261301),(1107,118211527385238),(1108,102266997989522),(1109,9335106460720444039306),(1110,1445688469694529562),(1112,1121523864993988761),(1113,19647258394216945615552526),(1114,139101174177937),(1115,9187491964736656015496),(1116,123709018415257),(1117,3121505),(1118,118208171548814),(1119,118208171557017),(1120,87421510426710),(1121,716152614698401838),(1122,8302003194510626160776),(1123,7933005262641651941512),(1124,3514721),(1125,2892097),(1126,309514329630138468605683433504),(1127,132506252411081),(1128,139101174472872),(1129,1292586425543950368),(1130,3121473),(1131,842259452384133254),(1132,102814874558598),(1133,3383643),(1134,2892123),(1135,3416379),(1136,2580767),(1138,29319845686888028321480733),(1139,87421711769734),(1140,68009751991583457846370444),(1141,1139534415615631567),(1142,139103322177743),(1143,123709823811787),(1144,139103322103961),(1145,139103322218696),(1147,139102986444973),(1148,106115288629401),(1149,139103322202266),(1150,19647258430254539801411598),(1151,932332544308994191),(1152,123709286916303),(1153,123709823770777),(1154,8080642265626245783698),(1155,120407194820742),(1156,2031851),(1157,106114617548957),(1158,139101174358189),(1159,15101272217),(1160,1139531116342493384),(1162,1121530462063755417),(1163,869298644482138287),(1164,113810125045899),(1165,113812004135051),(1166,123705326796878),(1167,869298644347723834),(1168,106114953126063),(1169,842260551291682894),(1170,87421510426771),(1171,102815008759955),(1172,1139547611231617208),(1173,1292595222710714416),(1174,102815008776326),(1175,1589806406616612896),(1176,3383631),(1177,2892111),(1178,3416411),(1179,1139547611231748312),(1180,2744607),(1181,24181431293125797785845777),(1182,132504104575133),(1183,128655343083563),(1184,8154433764214355206280),(1185,990912328639307915),(1186,1134992872366907451),(1187,19647110820264355939139598),(1188,121508115734677),(1189,123709555384477),(1190,14508844000472858901004302),(1191,3481969),(1192,1135030266030686301),(1193,1013431426354913487),(1194,94909310753730187271462938),(1195,136351858401432),(1196,11806208971939372072977),(1197,19647110820272602746191886),(1198,1089974476467503274),(1199,34156139382775536758947882),(1200,136352328261805),(1201,8634062630277010899082),(1202,1022604971449958754996294475818),(1203,3121515),(1204,968361341193633816),(1205,118208171532426),(1206,102816753819802),(1207,986391685037899935),(1209,8633918497494601515146),(1210,76473561110659443088392348),(1211,32340684347767820887670790),(1212,58491143521554798647692929610321428559),(1213,11142315338119445266446),(1214,55617118538808251510825103),(1215,106115422945461),(1216,19647258394225192691040270),(1217,37783101309053563100954672),(1219,990912328639144095),(1220,66499000725604620498452614),(1221,118211392823431),(1223,515043509754858294182025461899),(1224,34155069304946488477171729),(1225,990912328974688403),(1226,3481963),(1227,109411771653779054783848495),(1228,716156463526002822),(1229,87421443301514),(1230,139102985756733),(1231,986391134678106271),(1232,1080977169931051089),(1233,1139544860908855483),(1234,1657454966879428688),(1235,8855301948225745174700),(1236,14020088508102268911676),(1237,1013428127551529110),(1238,1094495120404332698),(1239,13577366650333239574576),(1240,7969961830324536705174),(1241,1013431426891849928),(1242,7084252354570109820987),(1243,121510599164104),(1244,134704738697416),(1245,123709622509772),(1246,968389382498336903),(1247,136904298930380),(1248,8929066403223441719442),(1249,1089973925570625682),(1250,4612122915974116999197),(1251,1090000867967975594),(1252,8154433776310325674119),(1254,123709890977992),(1255,136904768684149),(1256,1139539913106366621),(1257,75264635376617605148704920),(1258,9187577558973267247304),(1260,76473524289237686672859340),(1261,9335151511563212128460),(1262,1013428677575844047),(1263,12953493680),(1264,1080970025589129360),(1265,76170997623370205348618379),(1266,106115355795602),(1267,15436898479),(1268,1859759),(1269,134156727500975),(1270,1116998823077904536),(1271,132506252378321),(1272,87421510361227),(1273,15101264077),(1274,1117016417008984216),(1275,10671513742),(1276,7969898747490334834833),(1277,869297544030929050),(1279,15101296841),(1280,29319845722916825407553568),(1281,120407194837134),(1282,1094495120471548054),(1283,623994322211665750065668292640),(1284,133605831188693),(1285,1094498968963555482),(1286,1121530462063894697),(1287,136905573990569),(1288,118211594494102),(1289,79167991570447),(1290,95667175546895),(1291,120410617782426),(1292,123709823754385),(1293,1121520016703504534),(1294,130304812941480),(1295,11806479192865420607517),(1296,118211594018951),(1297,986391685037965471),(1298,13356005721448725102666),(1299,7674741834561635860620),(1300,10551947470165694996502),(1301,12986944727638752886807),(1302,123709622419609),(1303,104576031414278396255133725),(1304,134702725243050),(1305,1292586425275514912),(1306,10551803340134145040406),(1307,711654513233231905),(1308,12765709902292852490266),(1309,123158188507169),(1311,29319845736440270149648410),(1312,1589814654229102662),(1313,29319698112943136233275424),(1314,29319698112917294823981078),(1315,34156139369260889183739936),(1316,12987052816778052313120),(1317,139101174431901),(1319,106115422945437),(1320,106115489980561),(1321,9335142475223274987690),(1322,3579078221848289452046),(1323,118761685926023),(1324,24181431311140196295327758),(1325,8486475169637500305608),(1326,111225344855148633803726895),(1327,75264635363109005894017224),(1328,1121520017039089872),(1330,37783212016548400826384464),(1332,1884374),(1333,1121530463808970968),(1334,1139547611231781084),(1336,86441553765684210439553055),(1337,7674534665130284777607),(1338,1058469622188753101),(1340,12765561280205473407007),(1341,1058466873409683661),(1342,9298276039463033012434),(1343,75264118786712700272099528),(1344,29319845686895725909377038),(1345,240188175867049786649616834577),(1346,1121530461929537689),(1347,995415378779332754),(1348,98416962224275),(1349,1842040971433844776),(1350,1139544861982859464),(1351,96215656964205),(1352,1433678),(1353,98416425255046),(1354,1040450275608510671),(1355,8043618173089700036754),(1356,10551893412126692425745),(1357,8264857502583775559738),(1358,23879015370781403396653070),(1360,4612172457219889520669),(1361,343046003006897065474038308232416303055004),(1362,990879339733221515),(1365,309517351944682983435171766286),(1366,1914091971287842864),(1367,119861331779735),(1368,9003105606939157643476),(1369,8377236837509392865375709563412527),(1370,66498742214450520209424524),(1371,123708816728209),(1372,1053937981860438159),(1374,1032515441575152628765896966170),(1375,8377239354492949303023205873852442),(1376,34155069322960886986653713),(1377,1139540462862344379),(1378,9187573047126564462797),(1379,1040449725516537879),(1380,9187573055923462873301),(1381,12952510513),(1383,309519165923766794971811274812),(1384,9150566928848098377817),(1385,136902151184556),(1386,29319845736439718850330655),(1387,4612208486017445355549),(1388,60147454136610015368790030),(1389,106115489955993),(1390,1139531664957341849),(1391,1139544860908806301),(1392,118761684787223),(1393,716152614832693382),(1394,87420973490319),(1395,118208171483271),(1396,106115557032093),(1397,869298643810885777),(1398,8855306451275415355536),(1399,132504104689837),(1400,13577366650333239771216),(1401,76473745650166570851860680),(1402,120960977551387),(1403,1121530462734844057),(1404,118207567044691),(1405,34155991687204313848217632),(1407,711653963477475462),(1408,12765709898993713274909),(1409,12953550897),(1410,66498742345067553988214924),(1411,37783211921949165929889821),(1412,29319808829428677921341469),(1415,12766097217358431739983),(1416,827042477460455760500823244872),(1417,24181431311148993462222865),(1418,972895731106177177),(1419,139103053611165),(1420,14020088509751939129436),(1421,8377170021389043374715695199281226),(1422,8929206035155875692742),(1423,968386083359547545),(1424,1139544311555875029),(1425,1139544311555645621),(1426,116008611299462),(1427,869293696008683665),(1428,1040449725516685447),(1429,7674768884196946591880),(1430,8523368657785053659340),(1432,37783211944482009621430304),(1433,123709555335313),(1434,1094498968359354514),(1435,1139516821147566234),(1436,1040450275608019079),(1437,29319845686869884500394006),(1438,846779546028187787),(1439,1058449279075721355),(1440,118207768879242),(1441,132506252443860),(1442,1860030631871332366),(1443,132506252443863),(1444,1089990971021205705),(1445,8929264583050610270409),(1446,120960977158219),(1447,1139514622124392616),(1448,968361341193699466),(1449,139100906021032),(1450,1040450275608092807),(1451,37782916796570231252451357),(1452,1139544862318362829),(1453,136903762043084),(1454,136903761952921),(1455,136902151110809),(1456,9298280542513307295960),(1457,1121523865061171353),(1458,11806479192865622130720),(1459,11806479192865622065184),(1460,574474002033400409435051335854),(1461,12766200791903456845850),(1462,616564265785070719723181252782),(1463,1139539913106481325),(1464,1139547609687875765),(1465,8966135553747701547142),(1466,9335174031210750632136),(1467,1974499),(1468,130306826453197),(1469,9335174031209609765079),(1470,118211594469399),(1471,76473745663681217957617864),(1472,842259452384067718),(1473,111225787599529900205940815),(1474,1121529911972421813),(1475,1121523863249158325),(1476,711652314142883979),(1477,932347937874485393),(1478,134704336044232),(1479,1139544861915488429),(1480,1121530462131069129),(1481,1121530463204868153),(1482,34156139337730741036646417),(1483,986399382491603098),(1485,136904298954956),(1486,911199133549191299056666550380),(1487,121510599155912),(1488,869298094591910033),(1489,1121529913046393045),(1490,1094495119531794579),(1491,1094493471136538771),(1492,102266997989527),(1493,1117015867454570701),(1494,1094477525197996179),(1495,121510196502728),(1496,35893516913776679601333252806903717948),(1497,34155991763778153507848224),(1498,1008911880251637793),(1499,1121523315305160857),(1500,8966086009753687195827),(1501,136903225057464),(1502,1589832797848731696),(1504,986402131471908998),(1505,8965964399367460831366),(1506,15348200029416728420384),(1507,8966104026902922125513),(1508,136902151209132),(1509,1121502422637977753),(1510,1139547611231748280),(1511,139104932864208),(1512,1139544311153000629),(1513,23878056036510077672480790),(1514,9335151511563211866289),(1515,106115557187752),(1516,9298280542513239957673),(1517,869293696008650897),(1518,106114953126033),(1519,12765561280206010277917),(1520,972895730300936330),(1521,693632412302975005),(1522,968361341394993287),(1523,134155586912370),(1524,120410953375858),(1525,851283140420542555),(1526,134154512908402),(1527,85770296107069),(1528,128651249983597),(1529,136349642924089),(1530,1013431425951080509),(1531,1058448728715903115),(1532,309519165923712737481087778833),(1533,119853948723275),(1534,114859759342597481028821024),(1535,1747432393037717551),(1536,1824007878944710662),(1537,123709890822301),(1538,1819489987075645487),(1539,986403780672577695),(1540,981904030141407378),(1541,124259378307186),(1542,102815008792718),(1543,29319845736440270149992480),(1544,1094478076094881962),(1545,34155733468823776722681870),(1546,106114684625049),(1547,106114214731921),(1548,139101174407321),(1549,106115020071065),(1550,106114483200145),(1551,1094478076094660755),(1552,1013423726149181585),(1553,990894734506696851),(1554,106115221594269),(1555,8597119583838369095820),(1556,139102986313901),(1557,85770296369245),(1558,1121529913046163637),(1560,58337607614445821954859142),(1561,66498447057536491931697290),(1562,1892458),(1563,1892430),(1564,10551947455322220896270),(1565,10403111055),(1566,1008893188419747873),(1567,309519165923766777377276010522),(1568,5829873757557927419934),(1569,19647258443765338347929626),(1570,8486470663288824971407),(1571,8486470663288824971398),(1572,1094498968963571890),(1573,1094498968963571893),(1574,18438037404183536125165574),(1575,8966135553749580988562),(1576,118210050646163),(1577,12322906976431257542726),(1578,120407194738827),(1579,1040449725651321031),(1580,42041784876348427154792627861454028955),(1581,702645114417979425),(1582,309519165923789295375412863002),(1583,1695846),(1584,1085473625619234989),(1585,128107534688406),(1586,1892398),(1587,1139531115805270173),(1588,1013431426220679325),(1589,123709555335325),(1590,87421241958547),(1591,1013429227130282184),(1592,1121520017039106255),(1593,1035947225669755014),(1594,927828394320977935),(1595,12987070831177165439005),(1596,12322906976431257542670),(1597,136903762042976),(1598,12322888959833724805134),(1599,118208171581587),(1600,1013422628717961364),(1601,102815008792726),(1602,73450730012249808406995078),(1603,968370137823658119),(1604,1121530463204679852),(1605,103366643671179),(1606,9298172442927037055132),(1607,1925232),(1608,8375794705195242995912),(1609,101716906614955),(1610,1139547611231781052),(1611,126449676312647),(1612,1925222),(1613,79170139185167),(1614,1925166),(1615,1135028616763613340),(1616,1135030815786868892),(1617,136902151110825),(1618,102816350888050),(1619,7969961829221736317074),(1620,1139516821147680944),(1621,8892393620597372297385),(1622,9335174003719671251113),(1623,1085491220020134100),(1624,12765628834750780792858),(1625,990912328639144093),(1626,4908912642396202648349303235002568),(1627,9187460452737296728210),(1628,1117024664621359272),(1629,1139547611231772903),(1630,1121524415823773900),(1632,131955220553809),(1633,123709756252314),(1634,123709488234700),(1635,68009899714159784504950952),(1636,113260301246479),(1637,132504104607760),(1638,1013431426891849943),(1639,1008925627905581208),(1640,87421443252359),(1641,123154966913105),(1642,1013428677441200273),(1643,10588913034053053702170),(1644,37782916841612276182507549),(1645,240188175867049786649616719886),(1646,106692315775975040330727453),(1647,433316796851192152527378808864),(1648,13356005721448725102634),(1650,87421711663243),(1651,8265069165717538734161),(1652,96217938968721),(1653,13355924648408021327914),(1655,37783211917454912755327005),(1656,1013431426757615773),(1658,65893947393870761792094364),(1659,1099011914909573335),(1660,1094495120471548039),(1661,15089576277628300705802),(1662,990912328102273181),(1663,106115422945425),(1664,1058466323049701515),(1665,995413729243398294),(1666,15200680128819680116784),(1667,1013428676367556761),(1668,75264635255001721095913624),(1669,9003105611335123452051),(1670,981870484633411611),(1671,8265123242997524987979),(1673,1139516821147631786),(1674,1139544861982597307),(1675,1974318),(1676,711654509138894875),(1677,6862891406993494630427),(1678,117657944973335),(1679,117658348617751),(1680,12323478996806590398478),(1681,1008893188151312417),(1682,225322920576877649162462814222),(1683,24181431311148993462222862),(1684,264946673646399610962649014289),(1685,1094495120403939478),(1686,1094502817254269129),(1687,1094495120404390089),(1688,1094502817254269082),(1689,87421510344839),(1690,11806425149670160719904),(1691,2398328957001978265617),(1692,136904298659993),(1693,972895731106341011),(1694,124806113878154),(1695,106115489964177),(1696,27808651491857247890653210),(1697,846763051944345693),(1698,14315236413281755627560),(1699,1837537373954220104),(1700,986375739837333638),(1701,6936682921528617214091),(1702,106390084321065885076029457),(1703,29319845682389375690997777),(1704,87421711687819),(1705,123709554925713),(1706,123705595469969),(1707,13577312602188029632529),(1708,7708172341677700124820318760296474),(1710,18136064199188363872485390),(1711,1121529912375124149),(1712,123709555376273),(1713,309514329630138465305336471574),(1714,279803768576604378913216659487),(1715,123709823746201),(1716,264946977058585738679398146062),(1718,136905372737756),(1719,123709823328401),(1720,1139547611231649980),(1721,539806541522666624701040877714),(1722,136902151209141),(1724,1121528813467566281),(1725,136904298856652),(1726,1121520017106133149),(1727,136904298856605),(1728,1139544311153205436),(1729,132506252443793),(1730,139103322177736),(1731,1121530462734917785),(1732,1089998668676251814),(1733,1292559484488859662),(1737,1139534415615631505),(1738,842271545871089778),(1739,1008889889078911009),(1740,2398346971400487747601),(1741,1982551),(1742,1121529913650340019),(1743,128648968003659),(1745,102816485367922),(1746,14942272553111431372815),(1747,1884247),(1748,75264635291046463315312792),(1749,10551893420373096783894),(1750,76473745663672971553325268),(1751,9335174031209408135340),(1752,279807093454708262015361998880),(1753,34155991763780352463994912),(1754,9298140877039728304144),(1755,792357796324418850233786949664),(1756,8855419025868774957083),(1757,279803768724178326555694850080),(1758,25390246441301327309316143),(1759,8855364976073895190575),(1761,1121528813870317752),(1762,1360181098864492558),(1763,8117414164280441520273),(1764,707149264137044102),(1765,102260688543771),(1766,8117490716677812420753),(1767,9335043388333347782801),(1769,7674552679528794251400),(1770,995412625906122888),(1771,1094478076094881946),(1772,8855491110951476633678),(1773,8006828266634064593036),(1774,85768417058849),(1775,7969952807728763314312),(1776,1121530463137374361),(1778,7600761173241754034209),(1779,9298212975316300472413),(1780,1099011914909302969),(1782,32342344752912628957028366),(1784,1884275),(1785,1982694),(1786,32342344752912630030786589),(1787,34156102417216046910119953),(1788,15906685155),(1789,15237573604870793191453),(1790,9335151511563211907253),(1791,1094498966950027442),(1793,15680867498409660645424),(1794,4421951574413229725848783705735182),(1795,106115422855313),(1796,8855301930079440609313),(1797,864778000075071521),(1799,139101174341777),(1800,136902151053457),(1801,711652313672720417),(1802,9298240005716868702286),(1803,7600761203479598972961),(1804,8855139800492855271457),(1805,940910601039015841510602686524),(1806,56826155056903920744022156),(1807,1067474072664383642),(1808,37222765414828516194724938216251072545),(1810,8855504605810728960144),(1811,111527207249060129654824974),(1813,113810125070475),(1815,73450803871286449283686566),(1816,932332544376094859),(1817,1099011915513651410),(1818,1053939631262097546),(1820,15680196381248863199246),(1821,716158662213771398),(1822,614090803336724210853124178064),(1823,7600842272124739649670),(1825,10551947454772330766350),(1826,123709018439833),(1827,100949475365900790123339790),(1828,37783101309046414865981457),(1830,9298253511568553222300),(1831,601709891971112877298493800648),(1832,1094495670428688586),(1833,11585118260681968443421),(1834,1040456322922463382),(1835,9298276039463033086162),(1836,1139540463197946044),(1837,9335151508811681267880),(1838,279806791223248854758038175773),(1840,37783211944481459865616416),(1841,100949475383920686996774982),(1842,103366643671197),(1843,842258351797813276),(1844,299615645240530850851462701088),(1845,36574175408367542557073440),(1846,911220587444230069240163860512),(1848,8265069192108837552161),(1849,7674750842310646415500),(1850,1135030266232520905),(1851,133605830647955),(1852,616567892894588976283856330909),(1853,10552217697139460145183),(1856,1139544861915750605),(1857,616567590663134072626495529160),(1858,8634067138824709456011),(1859,623997044361407779714067169424),(1860,990912328303599755),(1861,8302021240799134081227),(1862,120409141239967),(1863,702645114417717281),(1864,968370137823649937),(1865,702640711069343769),(1866,968376734893293702),(1867,113810125037703),(1868,777492238729148972721857060906),(1870,114852565058373786924490781),(1871,12803121319791655878716),(1872,932332544308953226),(1873,73450766923757856256327884),(1874,15436898511),(1875,1859791),(1876,13577884615420161097793),(1877,7707939643711617683618049972248634),(1878,97025595264079704783290433),(1879,123709555277981),(1880,616566683415326501548989210824),(1881,963857741633405062),(1882,972895731106586825),(1883,87421443227783),(1884,460557220555862572927285731360),(1887,954879131560116373),(1888,102815008694411),(1889,932332544376094855),(1890,968387730009702535),(1891,123709555376328),(1892,623994323982787374919075618842),(1893,623994323982868474898955067418),(1894,5111761502069282085085689812615227),(1895,113259361591311),(1896,132506252411092),(1897,12765561280206010277919),(1899,27808651527885493341773846),(1904,41377150566335502281676800138623418525),(1907,136902151151773),(1908,940945658153299779342303985744),(1910,547235089522879973916045590561),(1911,594249001736863102085932482586),(1913,7084261378817700397089),(1915,309517351981630540618521722909),(1921,106694824587215559564427344),(1922,1085491220087242909),(1924,309517351981630540618521763869)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2573744,get4 s2573744 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2573744 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd6c2d1cbd506f5 0xb4068858703ea 0x16c4116861483eb 0x1ed4150822d90ea) (w 0x7d432386950d22 0x27b2150c0d1005a 0x1a541838a97021e 0x3445d381f50c8e)) (q (w 0x7443ee4587805a 0x201c400875d0f8e 0xb428988f3100a 0x10622d8c5870542) (w 0x265c04082790c0e 0xf442ff87f3046a 0x226c40087dd101a 0x1bc439789951016))) (q (q (w 0x346427f87470e86 0x341c0ff4607900a 0x118c3034611921a 0x16c41c183070f12) (w 0x191428982a10b0e 0x4ea150c02d03ea 0x2c7c0e183bd032e 0x2c5c2a589ed021e)) (q (w 0x17fc39c85e28b0f 0x226c3ee880d07a2 0x1d0c39788071016 0x1ddc40088050c0a) (w 0x144c3c484630b0e 0x1a54322830701a2 0xa842a585470c8e 0x7d648481f5005a)))) (q (q (q (w 0x1f72150c3b70add 0x202c3e388011bea 0x16c64028587900e 0x163c1c4848d0961) (w 0x32542bc840f0b4a 0xbd40ff88d1171e 0x24a433e8a0f0baa 0xc1c06881f50c7e)) (q (w 0x135447940d1805a 0x163e6f2882483eb 0x20042af83090e95 0x7d440343098bb2) (w 0x2c222eac02d01a2 0x20b43ea885f0522 0x144c18485d48bb3 0x34401681f50976))) (q (q (w 0xb42ed83099212 0x5840af86a68bb7 0x2c4465880130e3a 0x1d2c49888db0fea) (w 0xf44215873f0ab6 0x202c400880d0afe 0x126c27a83a71136 0x21dc24884bb0a26)) (q (w 0x152c2a3877701a2 0x24242ed802d0612 0x2fcc1b9415f900a 0xcc41d789ec82c3) (w 0x39da184c35b1496 0x2a5c0e184751caa 0x17fc3f98587021e 0x13d444d8559060e))))) (q (q (q (q (w 0x156406884910d72 0xb418483318baa 0xb42a5887702be 0x2f52184c0d10662) (w 0xd6c1bd89ed0c8e 0xcc42a588770612 0x2424016815f01a2 0xb545dc415f900a)) (q (w 0x15e4184c6f90c5e 0x18fc4ba83070be2 0x57c26b8491005a 0x2acc74c433181a2) (w 0x8d43aa874b0d6e 0x17562158e088b0f 0x163e2af855b0b1e 0x18ba2ecc5870bb1))) (q (q (w 0x15e44058801161e 0x13ec0b187588bb7 0x15e4317846317be 0x236c2ec87f30bfe) (w 0x12ec198858f0e96 0x25d41928c7b09be 0x57c26b863f0922 0x58e289802d01a2)) (q (w 0x20e470b85870abd 0x17660a98abe8663 0x161e3a585870faa 0x157c2ad842b1c31) (w 0x20ca198c5870662 0x1fcc31f86131bfa 0x31ec0b186130662 0x137c25d83070a26)))) (q (q (q (w 0x18fc2488975064a 0x3440af84d7005a 0x136c0168b17100a 0xed20b1c0d102be) (w 0x1c6c214838d0b32 0xdc41b782990246 0x3ac07685ef10aa 0x2afc38386c5031e)) (q (w 0x2144414815303c2 0x12ec41a87b90fa2 0xc9426f863f09ae 0xa440f78a0081d7) (w 0x17643d487cb0fae 0x163c3a585fb0fe6 0x18fc25d80eb0bde 0x2682075c32509be))) (q (q (w 0x1f1a076c55d0cce 0x199c62d41238bb2 0x201c091874b01da 0x3ac3098b8f06aa) (w 0x137c31f84d70976 0x153c1fb8805064a 0x17dc31f849112ea 0x135c289802d02c6)) (q (w 0x136c58b80d102be 0xb601680d102be 0x1542068c14d0f8d 0x2fd43ff40eb991a) (w 0x1f1c0f087aa81db 0x57e77984850247 0x1e3c53e8573011d 0x3aac567878308c6)))))) (q (q (q (q (q (w 0x1f2440a881f067a 0x58e40b881d1046 0x1ffc5f98ead06dd 0x1ddc2aa851301da) (w 0x3b043c840ed8aa2 0xcc60f081e5001a 0x3473389f11d25 0xcc60d983310f52)) (q (w 0x1efc3e18acf0f79 0x71c23180891d26 0xcc41cf81150972 0x1ffc242812318a2) (w 0x71c0448e8e8247 0xe366288331022a 0x31043f843b58ffe 0x48c1da87ff090a))) (q (q (w 0x156407580ed1dda 0xb43bb81630aa2 0x24b2075c89b0a26 0x43c45e81c30046) (w 0x3bbc40540ed89b2 0x1f7406888011026 0x154428987ff17ea 0x3ac2aa855101da)) (q (w 0x144c3bb802d02c6 0x1f1c0e787dc81a3 0x133c64840eb8ffe 0x327c068848d1412) (w 0xb43fe40d18aa2 0x48e2178afa81db 0x346402890901a1 0x58e25885911cad)))) (q (q (q (w 0x322a1dac48d099e 0x1e0c00689a9064a 0x289425c878f022a 0x314453e85730b22) (w 0x16f4118889e8853 0xc944ca89ed06f2 0x13ec5678743090b 0x174c1e8842908c6)) (q (w 0x204c405880d1002 0xed464684d90a26 0x121474f44298aa2 0x174c1e88a2f0e86) (w 0x20343e388010fba 0x136421488131016 0x154428983b5191a 0x34407687771136))) (q (q (w 0x2a8a068c909100a 0x3442a884d7193e 0xf442178b12876b 0x1e5c416882f0f36) (w 0x1dc5a287068853 0x157646a8d34890b 0x161e3448bf11019 0x323426b818b1d05)) (q (w 0x34426b8c9f076a 0x24c02d40d18aa2 0x62e1e88d4e8127 0x2a0a1dac2bd0fc5) (w 0x34ec65345d9885a 0x181e59e8bc28c0b 0x12333c1111671 0x13ec658804100e2))))) (q (q (q (q (w 0x1d2c49888db0832 0x1e541e8842d0ac2 0x367c2ec40058fd6 0x201c40080050f32) (w 0xc7c1da831c80e3 0x6e466b87a2876b 0x62c3cd46918bd6 0x6e239cc825105a)) (q (w 0x22844b9473f99ae 0x12dc2318ad88eb3 0x7743ee47898966 0x1ed626b8f048f53) (w 0x18dc18e83250ca5 0x204c52d89d30c56 0x303c46d84bb0f06 0x201c40583d109f6))) (q (q (w 0x353c3cc47bf8af2 0xaac403880b07a2 0x296c31786770c2a 0x15e461687bf08c6) (w 0x17d428987f31002 0x153420784091cea 0x17c42bc8a090f6a 0x3b40688169117e)) (q (w 0x354437947bf8eee 0x45455c83231526 0x71443881c3069a 0x17d40b488bf0f7e) (w 0x3443bb80ed0f6a 0x1e243678e7a8de7 0x303c04087470976 0x1e623dfc7dd09f6)))) (q (q (q (w 0x18bc33b86150556 0x353c3df846314b6 0x201c2bc880b07a2 0x144c3f986159002) (w 0x103c2048e75185a 0x1ddc07687b50a9a 0x17c42bc8a0901a2 0x1ed451d85f50de6)) (q (w 0x1bce37980d10eee 0x20123dfc169117d 0xd1473246f38de6 0x1f8e26b8ed08fab) (w 0x1f543f98d230c29 0x39d46168bcb0a26 0x15343a2840f0812 0x15e450487fd0f6a))) (q (q (w 0x1ddc01685f50be2 0x185640286f301a2 0x23c344859f0c71 0x236c4a789950f06) (w 0x2b3c27d833b0e86 0x2cb22cfc5d307a2 0x18e62a0854519e2 0x1dac3c186731705)) (q (w 0x174c3b2878f1192 0x1bfc04746738856 0x118c31c881b0ce6 0x205440f88210b3e) (w 0x144c40b881d1046 0x2654047459f8afe 0xf4427d880d0e86 0x15cc40088131016))))))) (q (q (q (q (q (q (w 0x18e631c84630a26 0x31d41188d9f1a4d 0x23f2339c871063e 0x50c03787ff17e6) (w 0x6940d1831300b6 0x7ec32a8673064a 0x2f840128171041a 0x1e5c2c98b690402)) (q (w 0x108c10483c10786 0x17fc3f988010ade 0xe5c25b86390a82 0x181a31cccf11806) (w 0x202a303cb3d1702 0x19ce11886558ee2 0xfa038cbb500e1 0x2d0403881f904ba))) (q (q (w 0xc6c0b881691a7a 0xfe0c68513063a 0x2ae40e282b500e1 0xfc0ce834d0646) (w 0x12dc2a684090822 0x58c2c8848d0c5a 0x39d42ff818d0a26 0x18541f7859f0c72)) (q (w 0x304a01fc02d01a2 0x204405880d07a2 0x201c3ff87a90fba 0x124427a87bf1002) (w 0x17fc3f9803f0976 0xfbc2cf86391cea 0xfe01680d10c2a 0x1ffc3ae8e3b1b2d)))) (q (q (q (w 0x1c63df8b551002 0x1d720b1c42b10bd 0x200440387ff0f52 0x367c607407180e2) (w 0x200440387ff0f52 0x1c425d84f50f7e 0x282453e846308ea 0x167c31c8e75007e)) (q (w 0xfbc068802d0a26 0x135c770403f8c2a 0x26ba038c5410a8a 0x23243b5845d06d6) (w 0xdae21587650f1e 0x215404789671351 0x50a2cfc85910a6 0x24a31cc2ff006a))) (q (q (w 0x1a44002409382d2 0xdac4c14691900e 0x1fcc04782910856 0x208c40a881f1036) (w 0x2282047c817103a 0xdae18d831f02e2 0x12c2379c8d7034d 0x5c470e46ff8b22)) (q (w 0x5b460f4745801a 0xf440b147458e8a 0x1d120b1c41d0836 0x2d6c20884df170a) (w 0x2ed463a86908e8b 0x6342898145017a 0x6c3f988011c3a 0xe7c51084b9022a))))) (q (q (q (q (w 0x21ac20887450012 0x2e1437f84df16b6 0x1c42ff8573011e 0xb430a80d1007e) (w 0x195440046918a26 0x15cc46c83210462 0x6e400287e68cab 0x1d1c5da8c750d9e)) (q (w 0x144c0a284ff017a 0x7f418046ff831a 0xc841268a0f0d02 0x44400d88010dfe) (w 0x1c5aa8b390046 0x17b42af47458fe6 0x1aac42c476590a6 0x1aac705855e8d57))) (q (q (w 0x1d2c3b283d10b72 0x13fc3a188db132a 0xc82355c14502d2 0x137c40086ab0ce6) (w 0x104432a87450976 0x18b4313854d0812 0x23c3488463091a 0xfc03885ff0ae6)) (q (w 0x144c016861501a2 0x70c6a889688cab 0x268469a8e7103de 0xa443c689830e1e) (w 0x20e441d87f71c36 0x19ce41a883f104a 0x1e7c4168bb1105d 0x24c4387874b06da)))) (q (q (q (w 0xe2c17281630e66 0x18b431484b10d06 0x2ae46a883230f2e 0x2e9c0e2800d00de) (w 0xdb63f985730b3e 0x329c302800b12e5 0x144a387388d07 0x3ec062879718ea)) (q (w 0x8ac2a684b30812 0x125c31382e5134e 0xb47058a0f0d0a 0x1fcc28985730b3e) (w 0x169c0c6836d176e 0x15cc016808f0ce6 0x24c4690436d8a26 0x26842ad86918e96))) (q (q (w 0x714006806f1aa2 0x2cc443146ab98a2 0x18cc118863719d6 0x157c3a5878f0646) (w 0x1bc1c581628c67 0xc4c08b805b0972 0xc9431982bf1142 0x58e2af874b1262)) (q (w 0xf444168d3510bd 0x1c3c0b18463181e 0x1aac705855f0eaa 0x219a0b1c3250ae6) (w 0x167a319c8311a6a 0x12ec26f880102c6 0x67419283ef06da 0xd240ff87f3034a)))))) (q (q (q (q (q (w 0x15cc0478655069a 0xb430a80d100e2 0x58e2ff803f0a26 0x31d400288b30e71) (w 0x71407d8797176a 0x288425c886b056a 0x25cc2cf862d14ae 0x58c003839f0ce6)) (q (w 0x6740d2834d0fe6 0x15cc0478655064a 0x18540c6802d0a26 0x17fc068803f00e2) (w 0x1ebc26f8b1a811f 0x174c4d78db10ed6 0x1fcc1e882910856 0x208c40a881f1036))) (q (q (w 0x26a20b1c817103a 0x18ac4e9436d8aba 0x2edc2cfcca70abb 0xc7c450824103fe) (w 0x30b446c8c1f063a 0x19ce1488db28cab 0x1c40b18e650ca9 0x157418e46558a26)) (q (w 0x118c088801b0dfe 0x2d5452b8b390046 0x104420487f30caa 0x144c03881631002) (w 0x2154710836c8abb 0x195642c88531052 0x1aae2b0892f0e71 0x38242f68bb11061)))) (q (q (q (w 0x19544d086ab1b2e 0xc8c4508d510f2e 0x1fcc3df81c51572 0x2ed431c86828bdb) (w 0x7fc567836d08c6 0x2164429882910aa 0x2ec43d346558fe6 0x1afc15a87a50f46)) (q (w 0x27a341c23100a2 0xc8c02d859f0c72 0x2ed4341459f8016 0x8c402882b50852) (w 0x19543ac81ff0b3e 0xc942f687f3185a 0x169c2c942b5869a 0x1c1cf81ff17c2))) (q (q (w 0x6740d1834d056a 0x104420488010aba 0x144c0388163185a 0x10a646c8758856b) (w 0x10a446c800b1c39 0x2daa2aec4df185a 0x201c705855f11ba 0x12ec400814502d2)) (q (w 0x144c2ae80091c3a 0x137c616841100e2 0x2324346879e8abb 0x9ec37586ef0f0a) (w 0x169c31b85930402 0x35440ff862f0f2e 0x1d6403784ad155e 0x1fcc61681c50386))))) (q (q (q (q (w 0x34d44d4882c8b3f 0x1c3c3c28633101a 0x382c2af87550e9a 0x12ec3f9859f100e) (w 0x82c2c9459f89be 0x167c1cf81ff0b4e 0x1574192819d069a 0x15340b18c2d056a)) (q (w 0x1c42ff808f1412 0x3440168513007e 0xfe402861507de 0xc7c4b6824103fd) (w 0xde411288d90eb2 0x331a047c34506f6 0x33c4447856f12ae 0xe7c11285450a82))) (q (q (w 0xd141bd8379011e 0x1ff20b1c5ff0ffa 0xfc01685ff011e 0x2f4709408f81a2) (w 0x1024088801b0eba 0x39d44e48b390046 0x13d215ac513100e 0x295c25c84910222)) (q (w 0x156c15488f88abb 0x13d43a58a4f06f6 0x13fc15a88db0976 0x20044038345028a) (w 0x153420884630a26 0x39d41cf855d091a 0x93412e837a8553 0x1c1a282a9063e)))) (q (q (q (w 0x1ff43ea802d0ffa 0xfc06881630bfe 0x2014047802d0c2a 0x58e0ed85d8811f) (w 0xaa61a2890b1791 0x9846df84bb1729 0x20fc6ec883b0f3a 0xaf470e4261906a)) (q (w 0xc7c60f831d0096 0x2f2c1a288d90852 0x9847038bc8856b 0x20d43f087b303ae) (w 0x1cfa130cbcb068a 0x307418f8d23028a 0xdec1bc8ad304ba 0x144c42987e70102))) (q (q (w 0x12214cbcb068a 0x2f7463a8d230372 0xbd45b587470d9e 0x51471a831e800b) (w 0x10a41bd8379000a 0x144c15a800704c2 0x1fcc5e58345031a 0x1ff415480058faa)) (q (w 0xfc047880500e2 0xfe30a80d1005a 0x5a45f2408f9136 0xaa60b48c8684c3) (w 0x13fc46d87830b0d 0x18dc315831d028a 0x295c447846313a6 0xad62bc86070732)))))))) (q (q (q (q (q (q (q (w 0x12c431b84630529 0x35fc1e083b70cfa 0x151428982b5064a 0x180c40984d71806) (w 0x23c01687fd1002 0xa560688615007e 0xd141bd89210c05 0x18543fe8c2d052a)) (q (w 0x15e4047802d01a2 0x18ac4ea4295807e 0x91404942b594b6 0xc7a049c2a91d2a) (w 0x1a240a287830ebe 0xaa62e983d10b5a 0x236c403874b12f1 0x15e431785db155e))) (q (q (w 0x45c62344298976 0x11741b888288abb 0x22c08c8bb504a2 0x2eb40ff855d001e) (w 0x118c06982310086 0x1e3c4648acf0b7a 0x1e2c192834d0e1e 0xaa40a2878d0f06)) (q (w 0x10a431b85ad0d12 0x9cc1e8880d0ba6 0x30b426f880b1026 0x160c415408b8af2) (w 0x1d2c62986090ac2 0x174c215894f0e5e 0x13ec406874311b6 0x118c403880b07a2)))) (q (q (q (w 0x24c0458a5b1026 0x20042088e7507de 0xa542bc8a090a9a 0xfc047802d0ffa) (w 0x180c28980d10c2a 0xdea045c615007e 0x141a280939242 0x1ff461682950116)) (q (w 0x15e430a80d1005a 0x16402808f007e 0x77422e403f8bf6 0x23e48480048117) (w 0x34e246849114b5 0x2034403808b0fb9 0x18ac191408b9002 0xedc04e84b10492))) (q (q (w 0x35fc44381c3003e 0x1c40b48c0d1cf2 0x1e62128c4d71806 0x3ec3ee87ff1a6e) (w 0x8245dd88a705ca 0x1fcc60185411afe 0x3b401f85ef04a2 0x9460688005011e)) (q (w 0x9742e7845f0635 0x175c66383f104d2 0x13c459f837b1afe 0xfc12883450fc6) (w 0x15142a0800501da 0x23c26b80d100e2 0x24d43c28748807f 0x1c43a6808a80e3))))) (q (q (q (q (w 0x8c13087ff1026 0x189c2e78249001a 0xad423184750c6e 0x201a038ca5b13aa) (w 0x346a88d970ef6 0x2eb40e181c5022a 0x201a045c1690976 0x31445a8425188ba)) (q (w 0xa4404582490386 0x20343ff81690fe6 0x2ff41758d448117 0x1e143518dbb1b62) (w 0x3f41e987ff0e1e 0x35943aa874d01fe 0x1f743d6855f1102 0x201c4098e0b101a))) (q (q (w 0x12ec26f88010116 0x17bc3f9851300e2 0x100c207808f01a2 0x34c2a680ed0bf6) (w 0x1401f8e750bee 0x90c27881fe80e3 0x275415a86430636 0xc7a045c3450bde)) (q (w 0x106c0a2858b1b8a 0x1bc436789310372 0x75c3aa874b1012 0x1f743d6855b0102) (w 0x200440688070856 0x1fcc04584bb068a 0x3b43ea8bcb0bde 0x34428980710bf6)))) (q (q (q (w 0x142fb8e75011e 0x283c6844005807e 0xfe2468497170a 0x20b2002c0051009) (w 0x582038c7cb1ad2 0x22e2b28b550662 0x22c3ee81cf1b55 0x13ec3a3870f0d9e)) (q (w 0x12dc231847501f6 0x7d41488397165a 0x1ffc40683d111e6 0x1fcc40287c71016) (w 0x150c07685130bfe 0x1ddc40080050a7e 0x23e30286348117 0x3464a788871d51))) (q (q (w 0x3192045c08b1135 0x1c3c4a78e6d0522 0x10ac22e87550e9e 0x1ffc0f485f1101a) (w 0x200440887c7100e 0x22e44d808b0a26 0x221c5f981230f31 0x34436541238aca)) (q (w 0x48c3ee80811872 0x23cc0fa85970522 0x1f1c40487ff101a 0x20042a188051022) (w 0x17dc2f785fb0fe6 0xe32068c0050116 0x7943ca41238aca 0x1e4c09182618f8a)))))) (q (q (q (q (q (w 0x23cc0fa856f0412 0x1ffc002853f0a86 0x19ca068c0ed01a2 0x201c404880d0b2e) (w 0x17bc091c8011022 0x17dc28985fb0fe6 0x70a045c0d10116 0x1e840878cd11536)) (q (w 0x1f440f081e50f72 0xb404587691bba 0x3992016c7ff01a2 0x39ac6b2408b86a2) (w 0x22c40687dd0856 0x201c40583d10be2 0x1fcc40288011022 0xb407685470bfe))) (q (q (w 0x48a045c89b000a 0x17bc2fd87f30bee 0xb42a385130116 0x3994166408b800a) (w 0x151c07683510116 0xb63ff8005005a 0xc7412281870019 0xd1c23a862b1a26)) (q (w 0x27a459180928117 0x3b40168093868e 0x2f5430d40d1800a 0x27b2091c3470bd2) (w 0x17c41a381230c8e 0x28847178d12848b 0x3412e85b3073e 0x322c01088f905f2)))) (q (q (q (w 0x22f4493837b06f2 0xb41a385f1048a 0x8b2010c00501da 0x2c8c2a78409081e) (w 0x23cc2bc80d30c06 0x16c2116c005068e 0x3443f9822d0042 0x14076802d11e6)) (q (w 0x3464f089ec8043 0xc72116c3830aca 0x48c08b862b030e 0x189c2c94295868e) (w 0x15bc1068bd50782 0xa541778d0706f6 0x2cb425b8475045a 0xe141cb85ff0be2))) (q (q (w 0xd1c1c189bb110e 0xe0c2b289ec841b 0xe0c4dd88ce852b 0x48c045808e8553) (w 0xa5415486030c22 0x26ec10685791646 0xd1c01083830d72 0x86002802d01da)) (q (w 0x170468986291a29 0x26443cc408b8b96 0xe2c091c7dd101a 0x5140c38117096e) (w 0x200404784750e0a 0x22c2f78347146e 0x90c67a85ce811f 0x341c1bd82b71c4a))))) (q (q (q (q (w 0x7d4443822d011e 0x17bc2fd834711e6 0x3b401680210116 0xd1c4f6408f800a) (w 0x90c1a38adb030f 0x153c20784030b9e 0x22c591808f1642 0x1401680ed0042)) (q (w 0x23e412e836a8043 0x91452782ef06f6 0x23e1a38b170a96 0x23c2bc8b23030d) (w 0x3b4002802d0042 0x23e412e8c30811f 0xd1c52782ef06f6 0x22c59189ec830f))) (q (q (w 0x152c58b8187011e 0x3b401683470042 0xf440b14021800a 0x22e26b8762805b) (w 0x1f9a047c22508a5 0x214c42a87a11bee 0x209a0b1c8470fa2 0x36e46ab807180e2)) (q (w 0xa0c0378e050bd6 0x61e5e682230b2a 0x8841b7806f00e1 0x1c3c4a7818705ca) (w 0x163c3ee87550e9e 0x23c3b481631342 0x8ac5e640719002 0x23c03880c5184e)))) (q (q (q (w 0x137c55781ff0386 0xc4c20484110976 0x153c4ea8325069e 0x30b4317897518b2) (w 0x17fc2bc89eb1642 0x18fc07685130bea 0x14010808b0d72 0x274c55781c280e3)) (q (w 0x34c0c3c62f18b2 0x1ae431f85f116ee 0x836002802101da 0x2fa01fc491007d) (w 0x2f344d3822b15ca 0x209a110c58d03fe 0x316c4d08a010d56 0x12144ac42238f2e))) (q (q (w 0x1e846738d0f1b2e 0x88c429882910aa 0x19f417284bb1002 0x18fc2c68221179a) (w 0x8340c386030fe6 0xc9403885131a16 0x18fc4ba834f0696 0xfc2a784110812)) (q (w 0x14010808b01da 0x16ac6558bcc830f 0x88c0b1420d83fe 0x269c1158801018a) (w 0x169c5078bcd0976 0x2d4c30187f30c7e 0x10242088187041a 0xc9434b834b069e))))))) (q (q (q (q (q (q (w 0x144c01f89750a9e 0x84045863f01da 0x25d201fc071000a 0x3b40698071969e) (w 0x1ae400280210c7e 0x36c246807082c7 0x24a450782f702c6 0x3b4045803f09be)) (q (w 0xfe00280210c7e 0x1c6002808b0041 0x316c5008db3105d 0x12ec4008797100e) (w 0x144c2ca822f018a 0x1ffa045c4110812 0x1e5c4038c5b1402 0x31425d83250fe6))) (q (q (w 0x23c0458bcd0456 0x17ec3f985130bde 0x153c2088409064a 0xd3c0ff8a0f09be) (w 0x1ae406989750696 0xfc07680710bee 0xfe01080050c7e 0x1c617a8e5b0b45)) (q (w 0x103c5ad8929141e 0xfc30983471a2a 0x14010863f01da 0xbbc09486f2807f) (w 0x1be44e982bf18c6 0x1cf42f4857904de 0x2d6c33e85a50b52 0x7fa045c63f06a2)))) (q (q (q (w 0x170c2f085c7113e 0x152c39e8a0d0116 0x1c41a88b170c7e 0x1cf4506867d0b52) (w 0xd443948b1716b6 0xfc2a585490a8e 0x1407680210c7e 0x863c98260800b)) (q (w 0x1452d80d31969 0x1c632b8810807f 0x33c45a5408b901e 0x51428140d39806) (w 0xfe4e6803e81b7 0x2ac2076c2f50c99 0x18fc29f853116ee 0x19f42d488f282c7))) (q (q (w 0x58e31f816309ae 0x2f7a0c3c4e71365 0x28a468d420d8d6a 0xbd44ae4221836e) (w 0x32a2111cca9068e 0x88e111823f15a6 0x2d7a116c0750375 0x22f40a08aed015e)) (q (w 0x90e17e84df021e 0x106a122c33d0d19 0xb7c247426195c2 0x6a2137ca6b1b86) (w 0x14c45a4428380c2 0x34e29980d2852b 0xaa626284c90e35 0xad61e882351a4d))))) (q (q (q (q (w 0xbbe2208eb11201 0x1cda17bc7310835 0x1832198c47d093a 0x1d2c3b5856107fe) (w 0x16a45c6436b8862 0x106a1c6c6850d02 0x24e42f143d38102 0xfc663185ae87df)) (q (w 0x6ea214c14b0371 0x117e03984539b16 0x11f66d5842b1465 0x10c00a82151899) (w 0x6e413d82790196 0xb2c36786f10376 0x10e7358e68802b 0x1c3c1b9801506e1))) (q (q (w 0x121647c837e802b 0x123e0d4886b0285 0x13c609d886b0189 0x6c20cdc19b0179) (w 0x3b9c162454f816e 0x252409d42c59216 0x5ec5fb455d8ad6 0x161e27488868acb)) (q (w 0x374a2c7cd511335 0x59c0d4459f810e 0x24cc20d45a380c2 0x16c621585ad8ac6) (w 0xdc452e83250d41 0x1d543a7870f129e 0x16ce21582910ac6 0x522e0c33d1a69)))) (q (q (q (w 0xa4c43645cb8522 0x175e0bf850e8b9f 0x258a2ecc7150831 0x10622edc18101c6) (w 0x10b466d45eb8e56 0x181e16d869c8bdb 0x9ae132826b0189 0x140a304c3d110c1)) (q (w 0x34a43f346118e82 0x257230ac7a110a6 0x2fcc3ff461b913e 0x18a6104856c8c4f) (w 0x3612319c5470ad5 0x130c33e4639910e 0x361232aca6b0c9b 0x9d43f94673919e))) (q (q (w 0x574308889084eb 0x15a421184188d07 0x1cfc36585130e5e 0xc3a34bc3d10372) (w 0x88440c46a191c2 0x144c2b042218f9e 0x1ad614d860c8d57 0x6da379c5251579)) (q (w 0x15146e646ff894a 0x1ca60b289248e0b 0x1cae4208c0309c5 0xc0a398c5190abd) (w 0x376a39bc67905be 0x3bc0d44739815a 0xd1418f473d801a 0x1d2616d8b868e8b)))))) (q (q (q (q (q (w 0x23ea33fc2f50cfd 0x146422e475d82fe 0x1d8e21c85608ebf 0x1d966b7858711e5) (w 0x9741348c950c35 0x1da6215856284bb 0x192e0fe864b0bd1 0x227c4b685dd0e3d)) (q (w 0x39c23c45dd875e 0xce2283c48d0a0e 0x7f42f78b771bfe 0x3aa43ff471f857a) (w 0x1dee1e885028ee3 0x70a3c5c9cd0ad5 0x1b0409247939336 0x11a406780c9036e))) (q (q (w 0xdec64983788193 0x1b0647381c2824b 0x61628581850a19 0x37ca38cc1cf0e31) (w 0x9244e0479d88e2 0xa4413b45658aca 0x1e7e193829884ef 0x1b2359c6b314b9)) (q (w 0x1e8e06180c5008e 0x1cc21c892b0371 0x17ae2f5860c8f4b 0x258a3d3c4011655) (w 0x1c8e00581810e46 0x26da359c6b31a69 0xf1e09c813d078e 0x1072124c2490631)))) (q (q (q (w 0x235432943198102 0xa444d7465386e2 0x300c55b8b9a8f53 0x23b421e8bce8f5f) (w 0x1ed642188548f67 0x1ee66d589390631 0x1f164d08ce710a9 0xb224fc49f0835)) (q (w 0x3c243e8402d8a32 0x211c4298859106a 0x2c023e7c9511036 0x236c363814d0dfe) (w 0x1f4638387dd0dff 0x1a3c12d84890c79 0x6440c7824517fa 0x53437f86c50f06))) (q (q (w 0x149432d865f0fba 0x287c19e83710432 0x2b520c7c7d10ffe 0x17c440641918a32) (w 0x174c39383d88433 0xb3c36c84fb09fe 0x10c421a84bd093a 0x1e342b0855f08ba)) (q (w 0x196c32f87470eaa 0x220461b42458a32 0x6dc0a283b50fe6 0x17c440682450d9e) (w 0x29a43ee81f91b36 0x63c3e3834d0936 0x5212dc8070a32 0x2ff435487f30516))))) (q (q (q (q (w 0x1c3c3c286a3076a 0x1d340228145036a 0x28ac6078a3f0eaa 0x40c2508105094a) (w 0x1ffc403851904b6 0x1f7412781f91b36 0x40e0c787c7069a 0x1f740918a911429)) (q (w 0x1941048a728247 0x5c40b6800d0246 0x48e037890f1296 0x28540408c211001) (w 0x6e409183b50fe6 0x29a42f8834d03f2 0x1f7468e84a71b36 0x172c3f941238936))) (q (q (w 0x48c0a281b5076a 0xd343ee81f90d9e 0x126c53485f1101a 0x10bc20d41239b36) (w 0x20044808d7e82db 0xed61e88c3484b7 0x10721ecc49b14d2 0x96c1ec8503036a)) (q (w 0x252c09187330e8e 0x129c68e84a5121e 0x196c408849b0fba 0x30dc0408c648247) (w 0x182c1d8863a87b3 0x8f42e987a90763 0x1b7c37282070002 0xcdc10a86d30da2)))) (q (q (q (w 0x222469a8453129a 0x1c1c365894f0522 0x3194000c1bb0d8e 0x17c4406812307b2) (w 0x1f743e38a690206 0x196c330849b049e 0x29a2081c7ff031e 0x29a2091c49b0bfe)) (q (w 0x93e24d823d8be2 0x1ea440384231afd 0xa4400a8775048a 0x15dc405824f101a) (w 0x196c40887dd1b36 0x2eda127c49b14d2 0xcec45943d9921e 0x201c1ec8d1f0002))) (q (q (w 0x19841488015048a 0x29a432d88110fba 0x30b40ff82190936 0x366c09187f3049e) (w 0x126c534865b1022 0x1fcc0408c368003 0x424d8a690246 0x63c08187dd0f8e)) (q (w 0xdf2000c7fd0ffe 0x2eb440741038546 0x63e2568c728247 0x2f52122c6010fe5) (w 0x7f4529424f8c7e 0x12262d2853487b3 0x3224ec0330019 0x8ee11d8cd118aa))))))))) (q (q (q (q (q (q (q (q (w 0x1f2c3ef81cd0f35 0x18fc31740218042 0x12f62fa871e894b 0x1e022e5c38713b1) (w 0x250c742462f8a5e 0x1a8e2928ef68c7b 0x3a0a2edc00b0bb5 0x7f42ee46a9870a)) (q (w 0x976132825c8bbb 0xe822b2c00b0ac9 0xa4c3d243a1885e 0x9c0c78b328d8b) (w 0x24421081c70bfa 0x1dc1d0418f888e 0xa3c43981b88743 0x137c67c46d180e6))) (q (q (w 0x1b662d385788da7 0xfca372c16b0385 0xfbc0dd46ff8bfa 0x1c7e3b4880c87df) (w 0x492393cb290019 0x147c37b47819836 0xd545e8451f8a46 0x14062ec85008a47)) (q (w 0x350a2ecc0471c39 0x140e28184fb028a 0x14fc1bd865117a9 0x2d5a328c8f706b2) (w 0xb2237bc42b0ba6 0x1d040dc42c98c82 0x398c406474189fe 0x13fa3d2c8011016)))) (q (q (q (w 0x5743bd436186c2 0x11d415f86348f97 0x18d643c889c857f 0x26e004800b0135) (w 0x29b23e8c37d0ffd 0xdda3f1cd71143a 0x29b23f2c69f134a 0x371a3f5cd7104da)) (q (w 0x28cc0dc47f1828a 0x205e2318b008fef 0x25143e4833d1045 0x182c2158e149037) (w 0x31bc59948218c1e 0x63e6508447031e 0x2d8a01dc03b01ad 0x17542ad40d796ba))) (q (q (w 0xfb40b945d58abe 0xc6321803082e7 0x11c452b83ed1311 0xbc09d43ed9ca2) (w 0x1d543878d34904b 0x158c2138d46904f 0x179434f44278abe 0x57a414cb170712)) (q (w 0x330a415c34706a2 0x12640a1482d82ea 0x35fc22887ae905f 0x1a3c380830e8f5f) (w 0x18cc4ff89b8861f 0x26ec66a47018a8e 0x31f2419cab7198a 0x28da2cbc597110a))))) (q (q (q (q (w 0x214036483591e2 0x82411580c3018a 0x40c486835503fe 0x14fc2a38a510546) (w 0x1d940af406d8a86 0x7fa036c54700da 0x84486805f1832 0x1b62a3806d146e)) (q (w 0x7fc1aa82f306fd 0x2160108a37056e 0xbe4516803b11e5 0x150c29f854703f6) (w 0x1432786508077 0x1f62081c1fd0a62 0x193e3eb87d30b2e 0x1fa43f685970fdd))) (q (q (w 0x1f82327c64f039a 0x1e6432787cd039a 0x108c2b7464f98ea 0x1944581864e8ca3) (w 0x2bb417e81031006 0xec0428359145a 0x28dc41a80210fe6 0x8603685430a8e)) (q (w 0x1f1c3cc8df71015 0x14fc65e406d901a 0x325440740858a86 0x193e2fb8d208207) (w 0x20343cc80771c8d 0x32546cd46519012 0x1f36401826504d2 0x1f3458e82a111e5)))) (q (q (q (w 0x14fc1328269192a 0x4ea150cc290a62 0x1f220a0c14105ba 0x343440c814d1a32) (w 0xdec15089ec8a7f 0x1e8a150c1fd06b2 0x283a01cc2ad0072 0x2f743cc47a38c7e)) (q (w 0x1f361ad89ec8f93 0x1ad23e9cdcb1009 0xb7c30346b5885e 0x1f5e4d680048c0f) (w 0x4923ecc0091909 0xaf618e831f057a 0x13ea3f0c2f512fd 0xff42dc47e988c6))) (q (q (w 0x1e8c31243fd87f2 0x1c622dccd711252 0x12ca3f6c32b115a 0x36023f7c46d09a6) (w 0x37a434045498a92 0x7f41bd83009033 0x9a6136826903f2 0x10b403a8e390d95)) (q (w 0x300c2b6426d845a 0x20e62388a20906b 0xf6a41dc5871399 0x16e21edc04507f2) (w 0xd046eb43f98fd6 0x20fe1a08c10907b 0x20fc0ff808f1959 0x11942338720907f)))))) (q (q (q (q (q (w 0x32c427d80130082 0x24c446d8c79082e 0x7643ee401387a2 0x702020c7ff0f32) (w 0x6b220bc089021a 0x2c03080f705c2 0x5ac6998a0285c3 0xa3c039801488cb)) (q (w 0x13ee135836288cf 0x1a4138840f0359 0x210e1488bb284e3 0x15bc6b784111459) (w 0x1e2e2c3878a908f 0x1da2424ca751375 0xc7a425c8891196 0x143459a8cf70d2a))) (q (q (w 0x20c0e0447188e2 0x29843e2469582ce 0x85c13d484d8846 0x183a10bc2930c1e) (w 0x85e14982170766 0x296a427c4d70add 0x135c4f7844f08da 0x214675a8a5a889f)) (q (w 0xc266b8863f0611 0x2d6c1c482c90961 0x214e08a81c68593 0xa5a42ccbbd0ac1) (w 0x31fc00642978b3a 0x216e5738d510b3b 0x21762b58a19137d 0x1d9a42fcd750249)))) (q (q (q (w 0x13ac6834861868a 0x21044e684e290c7 0x14bc6bc89cc90cb 0x1c3c2e048679ada) (w 0x21c60d0814290db 0x14341e685131501 0x1aac28548738a22 0x296436383cd0e96)) (q (w 0x142e43981450372 0x32355cc551a91 0x59c36d48859d86 0x394c47084288db7) (w 0xf6611f83d8911f 0x8b2449c4d71971 0x24e463c48a183a6 0xb1c14680029147))) (q (q (w 0x1bb4188889d04fa 0x357436486cb11be 0x1a9a001c235037a 0xc36f815902aa) (w 0x222c1468289040e 0x712001c23508a6 0xc5434f41558bb2 0x32bc236885082b3)) (q (w 0x24da0dec7250ad2 0x2732042c3f9010a 0x19ac5b242899a5e 0xa24002428d865a) (w 0x1d4130822c8513 0x3a1c14a845a858f 0x2e3c2bc42958812 0x21431f8daf1032))))) (q (q (q (q (w 0x125417045d99abe 0x203a170c1670b46 0x3124407466b8b86 0x97e12f880e8e4b) (w 0x17a2373c6e70bd1 0xa9615283470bf6 0x7fc152827f1461 0x17d4373427f853e)) (q (w 0xddc111861b048e 0xf64049834704fe 0x62c3f940938126 0x1e644008807100a) (w 0x9744f642239016 0x7f41a3837906f6 0xde417e8896848f 0x20fa123c247068e))) (q (q (w 0x17a465d85c30b8e 0x91c1a3863f192a 0x4944ae425d8c26 0xde2092c34704ba) (w 0x4961a3812505a6 0xd1c092885f0635 0x24c1a380d0824b 0x17744f6425d824a)) (q (w 0x24c1a3825d06f2 0x17142f44093824a 0x27b416f83af113e 0xd1c049876706f2) (w 0x2002049c125048e 0x2b6c04941258bf2 0x35fa049c347048e 0x2d1a123c54113de)))) (q (q (q (w 0x27212ec67303ea 0x70c0e286a5003e 0xa9662281c884ff 0xc6e5d48a891151) (w 0x358410484eb11d1 0xf661a38338875f 0x117a127c24f101d 0x217222fc29303a6)) (q (w 0x37f22e1cbcf1b26 0x6240e245c58c8e 0xabc60a45dd93ee 0x19ce0028a6c8c8f) (w 0x192a373c2df0d39 0x180471e47678c26 0xbd41698a231942 0xa8c48b837903fe))) (q (q (w 0x225a14ec29f053a 0x20661a0837905ea 0x198440483b50a01 0x14943e483b5885e) (w 0x204c4068801100a 0x2f7464d483f828a 0xc7c41f888b9002 0x47c14e87f31006)) (q (w 0x217c0c6881906ea 0x47c40c830506ea 0xdd61ba8e8d044a 0x20fe0bf8bdd04fd) (w 0x217e1a18b2704fd 0x1e6444585250769 0x2034400880517ba 0x5143f988031026))))))) (q (q (q (q (q (q (w 0x20641bc883f10be 0x6341ba811f053a 0xdd63ec880e853b 0x2ccc3c580051add) (w 0x1a8c3fe478b89b2 0x2014409893f0f8e 0x3b3440a47d99016 0x228403a88a29033)) (q (w 0x99c1328b04907f 0x1e540ea879090bf 0x7ac0ec87aa8f23 0x3b3c69041d98f22) (w 0x1e560fe888a8f23 0x30aa018c5770061 0x23242ad88131dce 0x165421588210ee6))) (q (q (w 0x7ec2d780310976 0x203433f8d5f078a 0x17122adc801050a 0x332c2d7855b0062) (w 0x1dc33f8d5f078a 0x1ff22adc1fb1002 0x24b440987c718ba 0x1714405880d11ce)) (q (w 0x17dc1598ae7028a 0x226c3ee8799038a 0x1dc037855b112e 0x20122adc8010102) (w 0x31544098c3f0a4a 0x202c40687c70ffa 0x20cc496800d0b8a 0x51408a85f70566)))) (q (q (q (w 0x7144fb81c70f32 0x225c403889b0fba 0xd0448387ce8f57 0x3b9c0e2837915ce) (w 0x171417a88930fce 0xf140fd85af0062 0x35ca3e7c67f1abe 0x2bdc42e89cd0682)) (q (w 0xde40e289f7038e 0x1f3c3ee8ee7100e 0x357c1e28ccb056e 0x1eac17a86430cfe) (w 0x1bc13981fb0ab6 0x200404080770f2a 0x78c5d942b79116 0x12ec4498423100e))) (q (q (w 0x1a042ca83c5131e 0x3417187490092 0x71c1bc87ad01be 0x1f1c40681c515ce) (w 0x1f7461282b3117a 0x2040fd82f50f32 0x200c400888b00ee 0xa1415b808b1b36)) (q (w 0x3b46b0408b80de 0x18c440740ed89ae 0xf162bb880e856f 0x203a2adc6170af9) (w 0x185c16145778c5a 0x11ee30b847a8587 0x203a2bec63f101d 0x11b4407462d8c8a))))) (q (q (q (q (w 0x11be237880e88db 0x203a23ac475101d 0x1904407462b8c56 0x18fe4d6880e8c63) (w 0x203a2bdc6170af5 0x29f440746419416 0x1916536880e8c87 0x203a2e5c5cb101d)) (q (w 0x185c58e4749958a 0x1f9e564880e8f9f 0x203a410cb21101d 0x2e8c40748939412) (w 0x228630b8b4a913f 0x203a434c869101d 0x185c18b48a396f6 0xefe30b83be862f))) (q (q (w 0x203a453cb7f101d 0x2e9440748ad9562 0x232e5e3880e915f 0x203a0b7c16f101d) (w 0x312c40748cf989e 0x235e616880e91ab 0x2d8246ccb73101d 0x185c2b348dd8c2e)) (q (w 0x1be637c880e8acf 0x203a470c9eb101d 0x33dc40748e399f2 0x23b630b8bd891d3) (w 0x203a47acbcd101d 0x2cd440748fb970a 0x15602a880e91fb 0x203a483cb75101d)))) (q (q (q (w 0x34bc40749139a62 0x2486695880e922f 0x271a495cd0b101d 0x34b4407492f8c2e) (w 0x25166b8880e9287 0x203a494c929101d 0x32ec4074949957a 0x256630b895c9297)) (q (w 0x203a4aece33101d 0x393440749679c9e 0x87e10f880e92d3 0x203a354c6a9101d) (w 0x14407496d9cee 0x25c6728880e800b 0x203a1afc35f101d 0x2e9c40749799d46))) (q (q (w 0x26166ce880e92ff 0x203a3acc759101d 0x185c137408f811e 0x262630b8d8884df) (w 0x203a30dc6170c35 0x1294407498d9b5a 0x24de49b880e894b 0x203a0b1c163101d)) (q (w 0x19fc407498f9abe 0x12f625e880e8cff 0x203a2b2c6170ac9 0x185c4e146f38de6) (w 0x11de30b84769323 0x203a369c6d3101d 0x1fac40747798ef2 0x16e62dc880e8fd7)))))) (q (q (q (q (q (w 0x203a4cacdaf101d 0x1f5c40743ed87da 0x148e291880e8faf 0x203a3f1c7e3101d) (w 0x1e8c40742bd857a 0x5ce0b9880e8f47 0x203a15fc2bf101d 0x152440743098612)) (q (w 0x20f641e880e8a93 0x203a164c2c9101d 0xfe4407444f889e 0x265e502880e87f3) (w 0x203a3f7c7ef101d 0x20e4407447188e2 0x34e30b80d29073 0x203a0dec1bd101d))) (q (q (w 0xa244074085810a 0xa5630b82948513 0x203a2ecc5d9101d 0x19cc40745c58b8a) (w 0x19ce3c5880e8c2f 0x203a361c6c3101d 0x1eac40740318062 0x1eae41d8d6e8f17)) (q (w 0x24c400983ad18a5 0x15842e9874b148e 0x2014406880b1026 0x203e32e88071002) (w 0x1c5a41dcbe912c5 0x118c3e5420d841a 0xec61d8860c92c7 0x1c24d0c42b1485)))) (q (q (q (w 0x136c03849a589ae 0x3384118861a935b 0x186631b8619173a 0x3a7458c83250ffe) (w 0x17dc40585d31352 0x204c6f885f1101a 0x1d3c4a7874b0f1e 0x78c2af874d0f0a)) (q (w 0x144c3e384df0f5a 0x186e26b88070976 0x17fc6d9827519d5 0x4c60783ad0c42) (w 0x202c3d28d2107a2 0x157c3a5878f1262 0x10ac25d865d1be2 0x17dc009c80d1002))) (q (q (w 0x20146f885f10bfa 0x201c0f1861b0a72 0x137c5ad84d70f5a 0x9d603887c70a26) (w 0x37c230dc5ff1be1 0x179c19c49b38be2 0x26de1a38ac30bcf 0x264c16185e70d3d)) (q (w 0x179e5ad831716e2 0x20044dcc5fd1be1 0x1a4c40685b31383 0x82c4c445b38bca) (w 0x1a6433b8df1073e 0x179c1a781ff0b66 0xb0c00689b70ffe 0x12ec4c98e89062e))))) (q (q (q (q (w 0x2dc426b88070fe6 0x34d410c420b96b6 0x1c3c19283470ffe 0x4a18bc55f0eaa) (w 0x1a7c2ef85e50bfa 0x201428d8df1062e 0x1fcc13a84bb0416 0x201c0f18b5b0c36)) (q (w 0x1f1c26f87ad09ae 0x174c30c8b188027 0x17043ff85f71016 0x37c2105cdf10fe6) (w 0x23b45eb42758432 0x9d42e0820b0ffe 0x1c3c3c7894f0f0a 0x1d543a5874f0e9a))) (q (q (w 0x204c2958c771be2 0x1eb440381e30026 0x1f1c25d84df09ae 0x1e62009c61b0fe6) (w 0x1c2105c1df1432 0x267437040138026 0x1a7a18bc78f12ca 0xc4419281451c3e)) (q (w 0x1adc18b86230616 0x20043b487550e96 0x17fc3f985fd127e 0x37c43fe84bb0a6a) (w 0x337463b430b9016 0x12ec18588130666 0x201c0f180130ffa 0x136c5ad87c7134a)))) (q (q (q (w 0x30da185c80b00e2 0x203418588051cba 0x4c3fe880b0be2 0x1f1c4d2880703c6) (w 0x17dc6f840139be2 0x1c2009c0130617 0x4c3d6831789be 0x1eb411d87988027)) (q (w 0x7440f181e70fba 0x16ce3b287988477 0x4c2f2c65f1005 0x204426b85e48027) (w 0x103455a45e78cae 0x1ce461946198712 0xe1c26784950d4a 0x15b40e281c30c32))) (q (q (w 0x12560b5853313fe 0x37407b82d70639 0x122c00981750356 0x1c42038b5a81bb) (w 0x3741a48ebf0352 0x5d467e8cb30916 0x26b429b40dd8026 0xc5c00985e501ba)) (q (w 0xc5c2f240dd8bca 0x2dc42098b048357 0x2d6c268854b0d3e 0x200c009807106a2) (w 0x119c63242d78cbe 0xc5e3f087ff0f32 0x5c40db8ac70019 0xc5c03381ad028a)))))))) (q (q (q (q (q (q (w 0x37c40098c2308ee 0x2d6c39887550d9e 0x374402881300e2 0xc5e2f388070976) (w 0x2942fd87fb0ffd 0x21344078ecf11da 0x17c42fe879903fe 0x2c1402e806700d2)) (q (w 0x37c428c8013062e 0x2d6c39887550d7a 0xb5c409807109a2 0x197c40181d70976) (w 0x201c06e88050f5a 0x2a3c3f9405d8bce 0x1ffc2f8880d1a6a 0x146419283450d1e))) (q (q (w 0x1e143aa870f1be2 0x2622034c7310e9a 0xa143cc8201184e 0x9e42e7827d0716) (w 0x1fcc118808107a6 0x10ac40785fb125e 0x17c42fe880d1002 0x21ac20784030822)) (q (w 0x24c45ad806900ba 0x1d2c6f880710de2 0x204c28c87310eaa 0x75c32f880305ae) (w 0x37440281ab0f5a 0x179c40380130976 0x289c25c405d8fba 0x1bc76780fb08c6)))) (q (q (q (w 0x17f44488a291da6 0x2d6c29d8411100a 0x200c36788db09be 0x157c32f87550e96) (w 0x179c40380130976 0x144c02e87fd0fba 0x21143ff405d90d6 0x1a60eb81dd0f5a)) (q (w 0x31202ec05d1be1 0xd4c5748bdd006a 0x1eb43ff8799034a 0x75c0ee81db00d2) (w 0x179c403801300ba 0x176038886b0fba 0x3844052cae906f5 0x28ca06ec1ef0ffe))) (q (q (w 0x115a080c1010982 0xe241f684cf0bde 0x245c5f4840107e6 0x307447c41a592e2) (w 0x7761ad83790357 0x76c3ff87c70f32 0x1f7440382cd03a2 0x1d9445080208403)) (q (w 0x23cc475825d0512 0x8643582010a62 0x43c43583b7096d 0x8ac05888bc8403) (w 0xe2424c8dd5027a 0x21ac010810f0402 0x78c40340218812 0x80658b88f30f8e))))) (q (q (q (q (w 0x3b9c12ec85b112d 0xd6c1bd8bdd05af 0x1f743ff87990f8e 0x75c0f781ed03c6) (w 0x221c0fa8896862f 0x1f1c0ef87990b86 0x80418b88070a8e 0x1e541da42018f5a)) (q (w 0xd64486837b0fe6 0x201440681ff02a6 0x2474420803b1832 0x201c29888f311e2) (w 0x1ff445a879903ce 0x80428986870126 0x16cc403403b9006 0x331218bc1e903ca))) (q (q (w 0x840f388070a86 0x1ffc01d88b50f32 0x239a010c201062e 0x202408784dd1672) (w 0x196c32c88031182 0x1ffc52582fd1022 0x8040ed81f10fba 0x1f1c2a38807162e)) (q (w 0x37244fc403b8042 0xed658b858f0d2a 0x105c086819713f1 0x66a1dacb17076a) (w 0x266a0cdc4170112 0x10060e080bd00c2 0x239c20080830f25 0xdc1da886b0336)))) (q (q (q (w 0x7743ff419b962e 0x1e640cd81dd859a 0x843e385470076 0x2f741bd40218402) (w 0x66e3b281dc8077 0x20c04488e70e79 0x239a056c1c5015a 0x2b605681dd99a2)) (q (w 0x4e434e82250e6d 0x64c0cc899b104a 0x2f4200806111ce 0x2b605688b50186) (w 0x20c044899b0d81 0xd740ff40ad815a 0xbc01a88e71b9e 0x2b6010819b015a))) (q (q (w 0x1f1c18b88b50ffd 0x26ec44b40ad815a 0x170c31c8a190333 0x843e381e3100e) (w 0x2f720cdc0ad0f5a 0xd6c525837b0dce 0x172c4ae88988403 0x1c042f388110916)) (q (w 0x18cc3d786291b06 0x1ffc0f78807156e 0x2b43d680210402 0x1c0434e40ad8336) (w 0x4d43e6419b86b6 0x1a74640867905be 0x23e2100c35b0ad6 0x201a18bc7ad11ee)))))) (q (q (q (q (q (w 0x8418b81ed0402 0x80652580ad0f32 0x66c40381ed062d 0x1e640108a4b0402) (w 0x243c319419b815a 0x7ac40387ad0403 0x1e640cd87ff03e2 0xad4405419b815a)) (q (w 0x202440285f7056b 0x222c4cd85970c5e 0xcc14287f31c7e 0x23e40ff837d00be) (w 0x24c40888f70ffa 0x13ac60c880d1006 0x138c2118a2d09b2 0x240c48e856d0ad6))) (q (q (w 0x1eb43ee88070ffe 0x77c0e681e703ca 0x2b43cc819b0f8e 0x1eb2010c6870042) (w 0x1f1c4f9820b121e 0x4dc58a88968067 0x34fc135836516be 0x1eb401081fd054e)) (q (w 0x1f740f3879903c6 0xdf2056c7c703a2 0x36405688f912fa 0x70c0e3892701ce) (w 0x1eb4668899b001a 0x1f740f3879903c6 0x2b63e3880703a2 0x4bc5ee865f131d)))) (q (q (q (w 0x30405e8803112e 0x20c03188bd038e 0x1e640e887dd015a 0x201c0f187ad03ce) (w 0x1f62031c7c70066 0x29a4496865f0062 0x22f40e28803112e 0x2f7415180b30fe6)) (q (w 0xc666886ab0042 0x17dc74881531d95 0xdec44d8897123e 0x14ac0188b5f06fa) (w 0x1aac40280211026 0x1e640e887dd19a2 0x1f1c0f187ad03ce 0x18c21f83d71002))) (q (q (w 0xcc40381e70f32 0x29a2018c7c7070e 0x3b242fb889b0486 0xde45eb87fd02a6) (w 0xab415188f90fe6 0x1f1c01082b3054e 0xce66886ab100a 0x25fc46080830311)) (q (w 0x22545eb88bd10ee 0x30541bd8071112e 0x1aac295803316be 0x204c6b78cd1100e) (w 0xce01887c70042 0x15ac42e84cf112d 0x1eb40f188070c52 0x201a019c7c70066))))) (q (q (w 0x77c0f387ad1ace 0xc43e380330f32 0x201c6b787988063 0x72c0e881cd0f5a) (w 0xc63e380310fba 0x84403823b0aa1 0x225a019c7c70062 0x23e40a140639b0e)) (q (w 0x18a056c2a70172 0xe242468497162a 0x27ca06cc587145a 0xcc01880d9121e) (w 0x1b3 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,58034269075629479643529248),(1,155187536831858786468136517592989080600582),(2,995415378846400626),(9,14563901555),(10,130868618266211813188427790),(16,2072609),(17,118761685377159),(20,118211594215559),(22,37782879903088132489469969),(24,120959232344097),(25,123158255599649),(28,524949448326762068645235622033),(29,106115490021521),(31,69521536658088626178605256),(32,105563720646689),(33,36574175444396339576037408),(42,986406527370879090),(46,121510598787187),(47,106114617516185),(49,1099002018499403929),(52,1121499667818094623),(53,66498447197157976588845200),(54,72544182955744959367077919),(56,2031731),(66,9335174024612942643314),(69,927847637989056527),(70,7933036814230610911367),(71,76473745650164368942637170),(73,139102583791803),(75,64683988425964372960100495),(77,927828394523099279),(79,927837191354318991),(80,4612203982417885093917),(82,106114684616861),(83,240188176272918688670088126495),(86,65289705867504831157141649),(88,114910240563337),(100,460080703361113733852280054855622233112601),(104,74962256122560483270262928),(105,8523409193480435769459),(107,1121523864255864985),(108,7121159370564814643233),(109,1558330689328922698),(110,75262126232069474487640089),(117,105563720744993),(118,9187491976833968545937),(120,7121258451406152687760),(128,240186664709775253519741476889),(129,1139547610761625714),(131,3172948079714691530758),(140,17531121683048928624328710),(144,309519165923766794971609792538),(145,842266599142613106),(146,1925198),(160,972877035583225992),(163,1841989291971141638),(164,309519165923789313519502458912),(170,465519862299957406928664150155),(172,9335115471767922434203),(175,864778000343957537),(176,11807033183448947097632),(177,9335174030110500823154),(182,12322933991431280402446),(183,990912325082046578),(185,8670956121169920614514),(188,1053962723153666195),(194,66499000698567076326113426),(195,1121520017106231513),(197,264948488252807814148411097105),(199,76170628652453336196546705),(200,37782510941182860168790047),(204,136354543116492),(210,8117553798962124275826),(213,869296443445420177),(215,96217938993287),(222,72846267147486191104483442),(236,711652313672458273),(238,716158662817816721),(249,2312459644814704246859858249646127),(250,1139534415615697111),(251,222104838832168),(256,139103321694361),(258,31131758528153741401669642),(260,123709286916241),(262,37782326473739374294351901),(265,2312459644815663563120083462258719),(267,61151790221315500427250895706485039118),(268,1892464),(269,240188176272882659873069162527),(271,5132066192176010650078611258933362),(272,86446239720617418101612566),(273,579423646275164641214352556064),(278,10551893412126692392977),(286,1974486),(290,1695790),(291,1121528813467705501),(292,1058449279075737739),(295,76473745650166568704155762),(296,12987516696336636960800),(299,136902151102633),(301,1121520016501743694),(302,136350113439889),(303,1032479775902164654429017956383),(304,100953275899579284265820174),(308,130304544448664),(310,255044967754003262176997064721),(311,76171514199764863649734771),(312,61964385023750113577902234),(314,942192),(315,11142342363015744405542),(319,64685132191654785854931088),(320,623965304708416006500263616559),(321,8117274542246028517515),(324,8302030246898474532978),(326,7708108006276379231926934898696224),(330,5050914270538354700687120524247155),(331,2454451368228132777430305919533073),(332,1842034374364004401),(334,343044507260251580072509702285121284186137),(336,9335065929973400707224),(338,69521167673662054769836182),(340,1837521980254421017),(341,132503232192657),(344,15101239504),(346,579383444399789070069419859982),(347,134155586650226),(349,309519165923789298674753200160),(350,869298094726135922),(351,1017931725836279922),(353,98968060182643),(354,136902151102621),(355,6775032974612055878588697816588305),(356,75264155635162102235725938),(358,123155906043937),(359,7707625170669437038695704552898632),(360,128150416794022560659816468),(363,869294244556415121),(368,66498926681891257170665611),(374,1000352270272777440785355505693),(375,75264487721597473333584079),(376,37783359374302366711218200),(379,1364634672860545038),(388,76473745587108479151587442),(389,1925235),(391,37782916774041237999403034),(396,12322780866295170981919),(397,102266997989535),(408,4206258514807447158802),(412,8633923006042299809964),(415,37478951172067865624117276),(431,9335174026808475754610),(432,279803768724232379098615513114),(434,9298028310144627409052),(435,76169411027718040785748122),(437,15200626076826045120544),(438,309519165923766780676683456544),(442,8486470661086043594866),(448,216059672625224),(454,9187564034978970435768),(461,1040450275608486038),(464,4169432591649756012561),(471,75263934260703724724953228),(472,7464223873909382567510261274902572),(477,1008911880251703329),(479,1135044009322422387),(482,129208120270962),(483,8154379716068944035988),(489,12322785372643577421855),(491,132505379938449),(492,76473192036149335736828076),(493,32039854998553744164143110),(498,1058469622188712090),(502,8670960626972531286130),(503,279803768244540444497489870862),(504,8855486620552029077654),(505,8634067138824709456076),(508,1139547609688113266),(510,1630361895557537869),(512,515031116937019153477515985032),(523,716157013416091783),(527,1013428677844287695),(531,123323420671523352985853984),(532,10551803340134145040398),(542,1121520016837714127),(545,116562259992721),(549,1080987069898670224),(550,11585037196439035723823),(551,616566985831266860341619441778),(553,14508844018487257410486286),(558,12987016787981905813536),(559,34153888587224431340994577),(562,120407194837127),(563,15975173127648921772049),(566,118211795902578),(567,120410819158130),(568,614086571874999114571829100658),(570,118211661160562),(571,981904029939548275),(573,981901281160478835),(574,279803768576604364068803043350),(578,869298093988085913),(580,9335174025712856965339),(583,517514552801962505459857457288),(586,8302021240795375575192),(590,55616823417927968792658058),(591,12322825909438941618190),(594,1139547610090717298),(602,2031662),(606,132503701987442),(607,1117015867252736089),(609,8597218685024632193230),(614,36271058496239748084465688),(632,547222695745580433061920735368),(633,9150598488137800417432),(637,623984651026852626166946341000),(638,240188176272891670371462545434),(640,27808651518889292021841934),(641,104579020079579251822182474),(643,121510397894811),(645,542281209391555010140188172302),(655,1824008982483238941),(657,1139531664957284466),(666,139103053766856),(667,121510733349021),(671,8043618172539943247899),(676,1139527816330846322),(679,66498631664601462463430801),(680,1135030266232520860),(681,12987016787981636993041),(685,15705333875),(686,68010047157495888950247560),(690,8670811975195317854323),(691,121510196109427),(699,124808731189362),(701,15436898419),(702,139104933027954),(707,123708548259985),(711,716158662683582609),(715,299615645461887276137289482254),(718,968361341596287110),(719,7674777866107433869448),(720,1121523315305357481),(721,8117283551094550700171),(726,29319698112943135964528654),(728,34155733468823776454246414),(732,9335174018565024350322),(736,96718677764131256539545629),(737,139104932864145),(738,9335133493863415980146),(741,9335133493865563725938),(742,34156139369260888915304480),(743,11142342353119804121105),(746,871582330290318916059782643791),(747,990912328102273183),(748,76473745582602679024566386),(749,8634062628076712550547),(750,8043618173089699971210),(753,12322934001327489499150),(754,1753203),(755,15101272179),(756,9335151511563211866284),(757,34156139261164601313984526),(758,29319845682389374684241934),(770,7969961829223145652376),(771,139102986379445),(772,9150638968849547518027),(776,1292583126337929242),(777,139104932995265),(778,38884462527692584542482336373040078880),(779,76473745632143375913828466),(780,544757698065646726459652522136),(781,1433715),(783,940939013525403965817992208413),(786,103916265373864),(787,136352327991353),(788,123709823811729),(789,134704335839346),(790,139104664330354),(792,136905641074802),(793,139103322177693),(794,15237492522483032907790),(796,139103322177681),(797,36271648864101102483046444),(798,1053963273782313099),(799,986406529451376754),(800,1017933926604423282),(801,9298276030116244635762),(802,1139547610761887858),(803,132504104542361),(804,9335174016365196017848),(805,9335174029561348718773),(806,75264635318065312367788238),(807,12323465486007708286990),(808,100954161410884001644273711),(809,309520072249192106574746091552),(810,75264635367604908268863694),(817,1837534626316075094),(819,1040450275608043655),(821,1139547610694828146),(825,1013428123927191666),(826,1020099166546597742856454406176),(829,1753191),(831,1121523863517569138),(833,27506087995559712257204238),(840,13024455271607553359886),(843,4564076983260720467581598351704078),(848,1292566082363932698),(849,37782879876059936313393181),(850,117657945956491),(851,216055242899462),(852,75264487744117670493724786),(854,1823983689688825871),(855,224851335921670),(856,224853617901608),(857,279807093454649707523289243680),(858,13577312604387052888081),(859,3547451),(860,1008927827197239452),(861,27808651491859996669722653),(863,23878683284360327426474001),(864,87421711728774),(865,1121515066619011186),(866,279807093454505574191325200401),(867,3383583),(870,1292568830941724704),(871,3547423),(872,19647258389713345988214801),(873,9187464955233519591538),(874,3186983),(875,123709823869082),(876,1121524965713928361),(877,96217939026059),(878,3318087),(881,3350823),(882,120407194837142),(884,19647258394225192691089440),(886,3481903),(888,3547439),(889,1032495794575179479080858001434),(890,116010960453811),(891,309519165923789306371334471709),(892,1139547610090455154),(893,3383611),(894,32340979549718945017839630),(895,8634116678970970357964),(897,1121502422705234089),(898,8301958157414907936913),(903,3547457),(904,1013428677374484683),(905,123709756735695),(906,2842959),(907,11585118278274758623261),(908,11806208973589243486237),(909,224306009833544),(911,12987588745134313431072),(912,30830781564451929039388678),(913,8634062628076712738963),(914,1017933926738837618),(915,8523364151432687272074),(916,87421711753363),(917,132506251927705),(919,3481935),(920,12987070831177367224352),(924,65591937160266257146192015),(927,264946977058585738679398121486),(928,27808651527870649867649038),(930,869297543829495962),(932,9187491979034468393074),(936,3023201),(937,986403780672577675),(940,70729060313450380912541810),(941,198467486580808),(942,1139534415481233567),(943,106390084321065885076414496),(944,3416427),(945,12987016787981905428497),(946,139103321661585),(947,9335174026260062372021),(948,12987016787981637378080),(951,118210050777247),(952,13577884615423382650984),(955,2031857),(956,1121520566325100658),(957,12765628834200420999194),(958,34156139261156903793066016),(959,1085473625149415596),(960,869298093652418713),(962,3416445),(963,264946977058585753522872246294),(964,534855082268526168386226962446),(965,41209982822573691260624227613397991440),(967,3383659),(968,100953939941868726341206047),(969,87421510426762),(971,1080969473349263407),(974,126458535796947),(975,15089945594790528114737),(977,1139547609419292786),(978,100954161428932485685403718),(979,923349533773119624),(980,111225787599529898595065903),(981,123709756219537),(983,136904298438801),(985,139104932864207),(986,8855446079355061403737),(988,23879015370789649801011222),(989,69518842983037269615321177),(991,968376734893449369),(992,1080981022584717456),(994,1080987069696835665),(996,106114953125904),(997,104576031409769848825667615),(998,9335169500119573962904),(999,8043753311868605218931),(1000,12349472832),(1001,119859249930267),(1002,106115422740637),(1003,8154429267762761384050),(1005,1135026963334570077),(1008,136902151200949),(1009,9335174018562608398450),(1010,911200341589567198147782778960),(1011,9187564043226247241842),(1012,1558361475721683018),(1013,1139547609687761010),(1014,19647221536763092773609498),(1015,968391028141899890),(1016,8117414164280441446427),(1018,12322934001327489499206),(1019,29319698112917294823981070),(1020,8264925050529462878257),(1035,12766097227253968789533),(1036,5111761502069282085085691826634816),(1037,1135009371148263485),(1040,1139534964968824946),(1043,13023910258534991126560),(1044,9335137985368885264541),(1045,9334903784441547784225),(1046,123709756498077),(1047,8154433775209471484040),(1049,123709487816849),(1050,123709018407069),(1051,136354878570574),(1052,986406525491798130),(1053,70730241089747271422132338),(1054,869297544567668850),(1055,264946674421302464850335809553),(1057,279805884528870633537433624608),(1059,1013424275636494477),(1060,8670983144970735247570),(1061,279803768576604373966018437152),(1062,75264487699076176057335889),(1063,136904298914000),(1064,8486475169637500330190),(1065,118208171458695),(1067,1121514518809747640),(1068,34155991763780352531103776),(1069,118208171581585),(1070,136904298954897),(1071,66498742309037108775592088),(1072,1085473625619013777),(1073,1121520015226773657),(1074,132506252435609),(1075,136905372737755),(1076,986407080079966322),(1077,14832836817),(1078,130870832168244530724995101),(1079,2629919),(1080,66801121355896757796577416),(1081,542281211494560396289652293646),(1082,132504104632497),(1083,119311441690777),(1084,3383599),(1085,12986944725439260139551),(1086,83022926962826),(1087,1589788262728417302),(1088,279803768724178316658479456278),(1089,119311240405195),(1090,7637668203528969142410),(1091,123709555286161),(1092,11806425149669892284448),(1093,7600927852064342925327),(1094,12987016787981636935697),(1095,37781108803955435071840270),(1096,10551947470165694996494),(1097,124259646742642),(1098,2031703),(1099,2031830),(1100,1884281),(1101,2031846),(1102,11142315338119512449038),(1103,1121520566459342962),(1104,8523377665534265466995),(1105,9335174018015335997554),(1106,14020088512500382261301),(1107,76473745654661923538010226),(1108,102266997989522),(1109,9335106460720444039306),(1110,9003029041347177382002),(1111,986399381619105906),(1112,1121523864993988761),(1113,19647258394216945615552526),(1114,139101174177937),(1115,9187491964736656015496),(1116,123709018415257),(1117,3121505),(1118,118208171548814),(1119,118208171557017),(1120,87421510426710),(1121,716152614698401838),(1122,8302003194510626160776),(1123,7933005262641651941512),(1124,3514721),(1125,8080646800015688802418),(1126,309514329630138468605683433504),(1127,8338914727845094899826),(1128,139101174472872),(1129,1292586425543950368),(1130,1017933926738862194),(1131,1121520564580032626),(1132,8338914712448710787186),(1133,3383643),(1134,9298280537015010918515),(1135,3416379),(1136,134152365400178),(1137,986407080079450226),(1138,29319845686888028321480733),(1139,87421711769734),(1140,1099002568590942322),(1142,9298280536463375671411),(1143,123709823811787),(1144,139103322103961),(1145,139103322218696),(1146,1139547610493157490),(1147,139102986444973),(1148,106115288629401),(1149,1121511768487010418),(1150,1017928976990093426),(1151,932332544308994191),(1152,123709286916303),(1153,123709823770777),(1154,8080642265626245783698),(1155,9335174027361318928498),(1156,2031851),(1157,106114617548957),(1158,139101174358189),(1159,15101272217),(1160,1139531116342493384),(1161,1049459124130234482),(1162,1121530462063755417),(1163,986406529921523826),(1164,113810125045899),(1165,113812004135051),(1168,986406526230118514),(1169,842260551291682894),(1170,87421510426771),(1171,102815008759955),(1172,1139547609419415666),(1173,9003065053099081228402),(1174,102815008776326),(1175,1062978718233084019),(1176,3383631),(1177,2892111),(1178,3416411),(1179,1139547610493419634),(1180,2744607),(1181,24181431293125797785845777),(1182,132504104575133),(1183,128655343083563),(1184,8154433764214355206280),(1185,1049459124130619506),(1186,1139547609687883890),(1187,19647110820264355939139598),(1188,1032495794575179479632694444058),(1189,1139547610694869106),(1190,14508844000472858901004302),(1191,3481969),(1192,1135030266030686301),(1193,1013431426354913487),(1194,94909310753730187271462938),(1195,136351858401432),(1196,846779546363838579),(1197,19647110820272602746191886),(1199,34156139382775536758947882),(1200,136352328261805),(1201,104579868404599722252656671),(1202,1022604971449958754996294475818),(1203,581901340000777810079152406642),(1204,9298172441276762521714),(1205,118208171532426),(1206,124255217016946),(1207,986391685037899935),(1208,990912328974811250),(1209,8633918497494601515146),(1210,76473561110659443088392348),(1211,32340684347767820887670790),(1212,69823546729544850863652978),(1213,11142315338119445266446),(1216,19647258394225192691040270),(1217,37783101309053563100954672),(1218,1121525513992953970),(1219,990912328639144095),(1221,118211392823431),(1222,76473745587107379573063794),(1223,1121515067424546930),(1224,842266599142604915),(1226,9335174016363585175666),(1227,986407080079573106),(1228,716156463526002822),(1229,87421443301514),(1231,986391134678106271),(1232,34155733468823776722993184),(1233,1139544860908855483),(1235,8855301948225745174700),(1236,14020088508102268911676),(1237,1013428127551529110),(1239,13577366650333239574576),(1240,7969961830324536705174),(1241,1974387),(1242,7084252354570109820987),(1244,1695859),(1245,123709622509772),(1246,968389382498336903),(1247,136904298930380),(1248,942158),(1250,4612122915974116999197),(1254,123709890977992),(1255,136904768684149),(1256,1139539913106366621),(1258,9187577558973267247304),(1261,9335151511563212128460),(1262,1013428677575844047),(1263,12953493680),(1265,76170997623370205348618379),(1266,106115355795602),(1267,15436898479),(1268,1859759),(1270,1116998823077904536),(1272,87421510361227),(1273,15101264077),(1274,1117016417008984216),(1277,869297544030929050),(1279,15101296841),(1280,29319845722916825407553568),(1281,120407194837134),(1283,623994322211665750065668292640),(1288,118211594494102),(1289,79167991570447),(1290,95667175546895),(1291,120410617782426),(1292,123709823754385),(1293,1121520016703504534),(1295,11806479192865420607517),(1296,118211594018951),(1298,13356005721448725102666),(1300,10551947470165694996502),(1302,123709622419609),(1306,10551803340134145040406),(1308,12765709902292852490266),(1309,123158188507169),(1311,29319845736440270149648410),(1312,1589814654229102662),(1313,29319698112943136233275424),(1314,29319698112917294823981078),(1316,12987052816778052313120),(1317,139101174431901),(1319,106115422945437),(1320,106115489980561),(1322,3579078221848289452046),(1324,24181431311140196295327758),(1326,111225344855148633803726895),(1327,75264635363109005894017224),(1328,1121520017039089872),(1330,37783212016548400826384464),(1332,1884374),(1336,86441553765684210439553055),(1340,12765561280205473407007),(1341,1058466873409683661),(1343,75264118786712700272099528),(1346,1121530461929537689),(1347,995415378779332754),(1349,1842040971433844776),(1350,1139544861982859464),(1354,1040450275608510671),(1356,10551893412126692425745),(1358,23879015370781403396653070),(1360,4612172457219889520669),(1362,990879339733221515),(1365,309517351944682983435171766286),(1366,1914091971287842864),(1367,119861331779735),(1370,66498742214450520209424524),(1371,123708816728209),(1376,34155069322960886986653713),(1377,1139540462862344379),(1381,12952510513),(1384,9150566928848098377817),(1386,29319845736439718850330655),(1387,4612208486017445355549),(1390,1139531664957341849),(1391,1139544860908806301),(1393,716152614832693382),(1394,87420973490319),(1396,106115557032093),(1397,869298643810885777),(1399,132504104689837),(1400,13577366650333239771216),(1401,76473745650166570851860680),(1402,120960977551387),(1404,118207567044691),(1405,34155991687204313848217632),(1407,711653963477475462),(1411,37783211921949165929889821),(1416,827042477460455760500823244872),(1417,24181431311148993462222865),(1419,139103053611165),(1420,14020088509751939129436),(1426,116008611299462),(1428,1040449725516685447),(1432,37783211944482009621430304),(1435,1139516821147566234),(1436,1040450275608019079),(1437,29319845686869884500394006),(1440,118207768879242),(1441,132506252443860),(1443,132506252443863),(1446,120960977158219),(1448,968361341193699466),(1449,139100906021032),(1450,1040450275608092807),(1452,1139544862318362829),(1453,136903762043084),(1454,136903761952921),(1455,136902151110809),(1459,11806479192865622065184),(1462,616564265785070719723181252782),(1463,1139539913106481325),(1467,1974499),(1468,130306826453197),(1470,118211594469399),(1476,711652314142883979),(1477,932347937874485393),(1480,1121530462131069129),(1481,1121530463204868153),(1483,986399382491603098),(1487,121510599155912),(1488,869298094591910033),(1493,1117015867454570701),(1495,121510196502728),(1501,136903225057464),(1504,986402131471908998),(1506,15348200029416728420384),(1509,1121502422637977753),(1513,23878056036510077672480790),(1515,106115557187752),(1517,869293696008650897),(1518,106114953126033),(1521,693632412302975005),(1523,134155586912370),(1524,120410953375858),(1525,851283140420542555),(1526,134154512908402),(1527,85770296107069),(1529,136349642924089),(1532,309519165923712737481087778833),(1533,119853948723275),(1535,1747432393037717551),(1536,1824007878944710662),(1537,123709890822301),(1538,1819489987075645487),(1539,986403780672577695),(1540,981904030141407378),(1541,124259378307186),(1543,29319845736440270149992480),(1546,106114684625049),(1547,106114214731921),(1549,106115020071065),(1554,106115221594269),(1562,1892458),(1563,1892430),(1564,10551947455322220896270),(1565,10403111055),(1566,1008893188419747873),(1569,19647258443765338347929626),(1576,118210050646163),(1579,1040449725651321031),(1583,1695846),(1584,1085473625619234989),(1586,1892398),(1587,1139531115805270173),(1588,1013431426220679325),(1589,123709555335325),(1590,87421241958547),(1592,1121520017039106255),(1594,927828394320977935),(1595,12987070831177165439005),(1596,12322906976431257542670),(1598,12322888959833724805134),(1599,118208171581587),(1600,1013422628717961364),(1601,102815008792726),(1604,1121530463204679852),(1606,9298172442927037055132),(1607,1925232),(1611,126449676312647),(1612,1925222),(1614,1925166),(1617,136902151110825),(1618,102816350888050),(1619,7969961829221736317074),(1620,1139516821147680944),(1623,1085491220020134100),(1624,12765628834750780792858),(1625,990912328639144093),(1627,9187460452737296728210),(1632,131955220553809),(1633,123709756252314),(1634,123709488234700),(1635,68009899714159784504950952),(1636,113260301246479),(1638,1013431426891849943),(1639,1008925627905581208),(1640,87421443252359),(1641,123154966913105),(1644,37782916841612276182507549),(1647,433316796851192152527378808864),(1650,87421711663243),(1652,96217938968721),(1653,13355924648408021327914),(1655,37783211917454912755327005),(1656,1013431426757615773),(1661,15089576277628300705802),(1662,990912328102273181),(1663,106115422945425),(1664,1058466323049701515),(1665,995413729243398294),(1666,15200680128819680116784),(1667,1013428676367556761),(1674,1139544861982597307),(1675,1974318),(1679,117658348617751),(1680,12323478996806590398478),(1681,1008893188151312417),(1682,225322920576877649162462814222),(1690,11806425149670160719904),(1692,136904298659993),(1696,27808651491857247890653210),(1701,6936682921528617214091),(1702,106390084321065885076029457),(1703,29319845682389375690997777),(1705,123709554925713),(1706,123705595469969),(1708,7708172341677700124820318760296474),(1712,123709555376273),(1713,309514329630138465305336471574),(1714,279803768576604378913216659487),(1716,264946977058585738679398146062),(1718,136905372737756),(1719,123709823328401),(1725,136904298856652),(1726,1121520017106133149),(1727,136904298856605),(1729,132506252443793),(1731,1121530462734917785),(1738,842271545871089778),(1740,2398346971400487747601),(1745,102816485367922),(1746,14942272553111431372815),(1747,1884247),(1748,75264635291046463315312792),(1749,10551893420373096783894),(1752,279807093454708262015361998880),(1754,9298140877039728304144),(1755,792357796324418850233786949664),(1757,279803768724178326555694850080),(1758,25390246441301327309316143),(1770,995412625906122888),(1775,7969952807728763314312),(1776,1121530463137374361),(1779,9298212975316300472413),(1782,32342344752912628957028366),(1784,1884275),(1788,15906685155),(1789,15237573604870793191453),(1790,9335151511563211907253),(1793,15680867498409660645424),(1795,106115422855313),(1799,139101174341777),(1800,136902151053457),(1811,111527207249060129654824974),(1813,113810125070475),(1816,932332544376094859),(1822,614090803336724210853124178064),(1825,10551947454772330766350),(1826,123709018439833),(1827,100949475365900790123339790),(1828,37783101309046414865981457),(1836,1139540463197946044),(1838,279806791223248854758038175773),(1840,37783211944481459865616416),(1849,7674750842310646415500),(1850,1135030266232520905),(1856,1139544861915750605),(1860,990912328303599755),(1861,8302021240799134081227),(1862,120409141239967),(1863,702645114417717281),(1867,113810125037703),(1870,114852565058373786924490781),(1872,932332544308953226),(1874,15436898511),(1875,1859791),(1879,123709555277981),(1881,963857741633405062),(1883,87421443227783),(1884,460557220555862572927285731360),(1889,932332544376094855),(1890,968387730009702535),(1891,123709555376328),(1892,623994323982787374919075618842),(1895,113259361591311),(1899,27808651527885493341773846),(1907,136902151151773),(1908,940945658153299779342303985744),(1921,106694824587215559564427344),(1922,1085491220087242909)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2573744 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x16bc0a985f71d91 0xa7433f87f30ffa 0xacc1568bdd0546 0x20141c187ad0a26) (w 0x27cc2f3800513ea 0x84018852f031e 0x4be3e3803301b2 0x27d40978ca3075d)) (q (w 0x27cc0c785e7000a 0x841c3852f0822 0x4be06c80330062 0x202c09bc5f713a9) (w 0x1ff440281530242 0x273424b8801101a 0x824223845517ae 0x35ec4df8ca308a2))) (q (q (w 0xc428980211026 0xdec192812f0066 0xa2444b41898f8e 0x842aa82b10cae) (w 0x204409780330062 0x114401c419b8312 0x66a01cc9cd0a5a 0x255c1828039031e)) (q (w 0x841be89df0312 0x4bc06c80330062 0x2cc038878a8073 0xc401085550562) (w 0x28c01981b30ab2 0xa8c3f98bdd025e 0x135444b40a38072 0xc405189cd110e)))) (q (q (q (w 0x1c2ee40a38066 0x11440598eb3139a 0x28c6bd80ed0fc2 0x364097803917ba) (w 0x3ada01cc0330062 0x25041e1803d0162 0x218c27582fd0ade 0x28e61a8808807b)) (q (w 0x1eb401e88bd112d 0xcc01c879903be 0x15ba06cc7c70062 0x1e640ef87ad121e) (w 0x3b63e380330072 0xc4019803d112d 0xe43cc81df0f5a 0x1574460403d8f8e))) (q (q (w 0xbcc01e849b021e 0x21ac68380b11282 0x77c3d680d901da 0x1f1c01880390f32) (w 0xbf403840398066 0x82424c80ad06fa 0xf626c86730ade 0xf4104849700c5)) (q (w 0x72c3d681cd0f32 0x1f1c01980310ade 0x1eb448780390fba 0x1f1c01c87dd0396) (w 0x17dc53440318066 0x260c462880b0067 0x108c28982850172 0x20346b78c8d0932))))) (q (q (q (q (w 0xcf4487856f08aa 0x7843d687ab1026 0x1e6401081cf0fba 0x1ffc0f4880703ca) (w 0x27c201cc7c70062 0x266c04180bb0092 0x243c6468d6f1baa 0x840f087ad0f56)) (q (w 0x7943cc81cf0fba 0xc43ff81e9100e 0x71a01cc0390f8e 0xe401a80b1025a) (w 0x7843d6890f0ade 0x7943cc81cf0fba 0xc43ff81e9100e 0x12641e340398f8e))) (q (q (w 0x4dc44d403d870e 0x514090880b0bee 0x1154058880d17c6 0xcf424884970562) (w 0x20146b785130b0e 0x1eac0c788011026 0x201c01081cf0fba 0x7943cc803503d2)) (q (w 0xc43ff81e10f5a 0x243c64640498f8e 0x7a440387ab0092 0x7843d681e50f32) (w 0x843e380310ffe 0x3463681388093 0x1eb404180891336 0x1f740f2879903c2)))) (q (q (q (w 0x1f1c01887ff039e 0x822031c0490072 0x2f2044c86b105e 0x1240318089108e) (w 0x1eb43cc8d6f0072 0x7a40f081e5100e 0xc63e380310ffe 0xe651688710ae1)) (q (w 0x1ffc024cc1b17b9 0xc409c899b059a 0x2f742008a3a80c7 0xe403180f30326) (w 0x2f4061806700c2 0x105c16640638062 0x3bc1bf800d0ffe 0xc4030819f0326))) (q (q (w 0x266c16687d08113 0xc403080890272 0x377c10440ad816e 0xc420680ad145a) (w 0xb342d1899a815b 0x21ac2a78aeb0ffe 0x2c601881430272 0x1ffc16681dd0389)) (q (w 0x355405880f317ba 0xc403180ad0176 0xdfc60b8ae880c7 0x2b9416687ff0163) (w 0x355403180b301de 0x30ec09c40b38062 0xc405680b3091e 0x1c1451640ad80c6)))))) (q (q (q (q (q (w 0x31457581a68167 0x2ac05840b78062 0x2cc16687ff016e 0xc44cd800d01be) (w 0x4e400f8143015a 0x1743eb40ab80c6 0x14c027811d0352 0x2c0418061010e)) (q (w 0x50c09c801f0156 0xb32055c0630062 0x2f743ff80b19aaa 0xe404440b38062) (w 0x2b401880c500ce 0x3cc05940398156 0x3bc57280390062 0xe601880630156))) (q (q (w 0x2f7457484f10361 0x4c401882f305f2 0xf5c4d34063826a 0x2b92044c0bb017a) (w 0xb34674808918fe 0x19c03187ff12c2 0x136426984df10ee 0x2ae01c81310062)) (q (w 0x69c39c82db09f5 0x4c464181650382 0x8405880ad826a 0x2ce3ff80390062) (w 0x6c405bc2250c49 0x8242a28961018a 0x2e61c380310f5e 0x22443582650a9d)))) (q (q (q (w 0x33a457280bb017a 0xe1c05980b9059a 0xe409a81310062 0x2b940e340b38ffe) (w 0x2cc51682cd015a 0xe409880310042 0x2d7444b40ad8ffe 0x2ac01880ad00ce)) (q (w 0x23e403280628157 0x18e01c80310156 0x3bc0c984170019 0x184031899b0276) (w 0x23e43ff80b10062 0x2ae01c803100ca 0x8940b8887d0175 0x37c16d81ff06c6))) (q (q (w 0x15044b081a90362 0x2b601880210f5e 0xda4056858f0599 0xe409480ab0062) (w 0x2ec61d81a6815b 0xbcc17c8bdd15d2 0x312058c1290062 0x8240d38961016e)) (q (w 0x3416680df0f5e 0x2b409480311336 0xe405580b10ffe 0x1ebc03887d68167) (w 0x13c166811d0352 0x2c041808700a6 0x4a4018801f0166 0xe405580b10ffe))))) (q (q (q (q (w 0x69c1328088809f 0x266c08688e70db6 0x2ec05e8209059a 0x2c43ff80ad009e) (w 0x2ac01c80310252 0x8240e382cc809f 0x4ec07a80ab017a 0x20e0188063009e)) (q (w 0xc0c044c2250189 0x2b9416687af0412 0x2ac01c83690106 0x4ec07780f50282) (w 0x13e0188063009e 0x13c3ff81ab0071 0x140d440398062 0x43c572892101de))) (q (q (w 0x2ba432b87ff059a 0x144138404f8062 0x3d40778389001a 0x2eaa031c031034e) (w 0x6a4027c3c7009e 0x4240778091027a 0x1ffc18182cd15ca 0xc40fe806315d2)) (q (w 0x13c09e40639022 0xb3457280910212 0x6a416d83530ffe 0x18c0ff80f3034e) (w 0xdfa027c8110062 0xb343ff8ae90356 0xdc018804f11ce 0x2a40578035005e)))) (q (q (q (w 0x239c492404f8072 0x2d7c3ff82cd15ca 0x2bc0178031009e 0x13e0188d550072) (w 0x712031cd550061 0x1ffc166808391ce 0xd4017803115d2 0xd6031804f0072)) (q (w 0x7040938d4b1335 0xe4017803111ce 0xde2017c035009e 0xbc16687ff025a) (w 0x24601c803500c6 0x1ffc02e81ab0279 0x244031802f059a 0xf4277405d8062))) (q (q (w 0x30201ecba1027a 0x143f784430092 0x1a4027805d007a 0x1ffc01a88070fba) (w 0x14dc031802f059a 0x24401c80370062 0x19447c83c6806f 0x1ffc018803700ce)) (q (w 0x244031802f059a 0x4cc5ee837e806f 0x121201ec03101e6 0xdc0d88065016a) (w 0xbc16687ff007a 0xc401c8063006a 0x89c4cd8138805f 0x28a01acc15154a))))))) (q (q (q (q (q (q (w 0x20442cb80379c92 0x200421182931006 0x15b440684d909d6 0x201c395856b1206) (w 0xd43ee81db142a 0x1ff4574805f0fe6 0x844098a4f06f2 0xd601787990062)) (q (w 0xd5c0d8826706f5 0xd6018803511f2 0x201c01cc90f0ad5 0x1e6401a87ff03e2) (w 0xf442f54035805e 0x202461a803d8ba6 0x1dc027c6610093 0x200c4cd86db0fe6))) (q (q (w 0xa6c09d84231002 0x11041e188c7100a 0x14cc40684e91172 0x7c4403872b1806) (w 0x8440987ff0082 0xd401787990062 0xa4c32c804880bb 0x204448587f300ee)) (q (w 0x20140a188b711f2 0x112c22d85330786 0xc40108813101a 0x108c017879900ba) (w 0x200401a840910d6 0x50c49e88f88093 0x12439584590786 0x21ac02e802f0062)))) (q (q (q (w 0x3052024c0350812 0x306c49e81ff10ea 0x23fc501405f8062 0xf0c73a87dd0276) (w 0x84403846103b6 0x21ac02f84090062 0xc40248c690f32 0x12602e8035005e)) (q (w 0x3202fc5451c89 0x18e74b88e71232 0x201c0ed87dd0e52 0x1e6401a804900be) (w 0xda032c031005e 0xabc40680378cc2 0xd1460a80698ffa 0x230402381a715d2))) (q (q (w 0x1b6c0b38ce50fe6 0x76c3ee80211026 0x17c40380651002 0xc401a805d0092) (w 0x13ba023c02f0f32 0x375417e8071000a 0x6473a81390276 0x266c00681c70dca)) (q (w 0x1f743948065008e 0x12402f880703b6 0xc4010803500ba 0x200a00cc02f0f32) (w 0x1964404865b1672 0xde417e81351022 0x640ca80ef001a 0xd6018899b0386))))) (q (q (q (q (w 0x200c40885971011 0x136427584230bee 0x15ac2b6880b101a 0xcb440386fd0e56) (w 0xd43ff81f1051e 0x5140cb81690ffa 0x266c01088130386 0x1e640d787f300ee)) (q (w 0x3bc0068801005e 0x201201ac0310032 0x20342998423009e 0x201c395856b0ade) (w 0x8440981f1051e 0x1fcc017879900ee 0x70c09588c10db6 0x11e01881670032))) (q (q (w 0x293c1be806915d1 0x4a402387ff06f2 0x59c3f981c31182 0x8440980350db6) (w 0x6401787990062 0xf3428040359002 0x27c3fe805b02ba 0x1e04402890b063e)) (q (w 0x6840cb853303fe 0x15ac68385130346 0x104767801901e6 0x201c395880d085e) (w 0xc401a87dd03b6 0x243c01787991002 0xd43ee81db100e 0x83a023c02f0f32)))) (q (q (q (w 0xa4c015803d186a 0xbe448587f3013e 0xf0c40288f90252 0x300c2998379076e) (w 0x204c2b5856f0346 0x10bc0208ecf0042 0x76c403872b101a 0x1e6440080350fba)) (q (w 0x3bc023800d005e 0x201c48780310032 0x1e6401a87dd03b6 0x24042b6402b805e) (w 0xac018801901ea 0x6407a890100be 0x1f7201ac02b0062 0xd440381db00c6))) (q (q (w 0x1e6400c80ef0056 0x2fb200cc031005e 0x1ebc44b402b8572 0xd6018802f9066) (w 0x1060188cf1112d 0x3ba4023cc351135 0x1e0c3b580211026 0x2d0c2458bec8093)) (q (w 0x1a3431b8049101a 0x108c2f380211026 0x225a024c7830ada 0x2ba46518041168e) (w 0x7ac3ff803106f6 0x13e00c87ad0f32 0x2bc44d788a5052d 0x226c2fb880b0ba6)))))) (q (q (q (q (q (w 0x1e0c02485210a3a 0x20140f587ff0ed6 0x844098031092a 0x15b421188110422) (w 0x643d681d30fba 0x239c03788528093 0x133c2fe86191a42 0x202449885f7112e)) (q (w 0x13c40686590092 0x1044ff856d0846 0x328c3fe831b1022 0xdf41928ae9068a) (w 0x20140f587ff06f6 0x1e640e987dd092a 0x10601880190f5a 0x126408865918bd))) (q (q (w 0x844098e491002 0xa7c3fe87f3008e 0xc44f68ae9068a 0x1ffc0208875101a) (w 0x1eb401a879903d6 0xdc3f9404f8032 0x7fc0b4829f0ffa 0x200c42f861904b6)) (q (w 0x35fc26b84e11806 0x21d4406804f09ce 0x7ac3ee87ff0082 0x204c01a879903a6) (w 0x643d680310042 0xde1df8eae806b 0x1433d40418ade 0x20242b585331afa)))) (q (q (q (w 0xc401a80410bee 0xf044e740418042 0x144c60187851632 0x108c4d7856b0eda) (w 0x74c3e487fe809f 0x16e00c87ad03aa 0x204c020804f1015 0xc4010856f050a)) (q (w 0x91c4064021806a 0xd4018856b0042 0xa7c002827e8043 0x27b4574819d0cae) (w 0x14cc0f584410ffe 0x15bc40887991806 0x1f740108d530ad6 0x643d6803100b6))) (q (q (w 0x1444b4021806a 0x300c29984410cae 0x2044018856b0ade 0x3c142b54041806a) (w 0xdec6518ae880b7 0x354c3cc81eb0ffe 0x10400c87ad0062 0x972010c0350042)) (q (w 0x7b43cc8bdd01ba 0x7bc3ff81d70fba 0x643d68021100e 0x118c5f340218062) (w 0x1061a9837a806b 0x1e6440385e71aa5 0x1eb401881eb03de 0xbd4038405d8032))))) (q (q (q (q (w 0x1ffc018835306f2 0x1f7202ec02100ba 0xc401081d705ae 0x7bc3ff81ed0f32) (w 0x17e40380190f5a 0x18e01882d70041 0xb7c169805d11c1 0x1960108031184a)) (q (w 0x331c6628a8717d9 0x3c4035854100ca 0xb7c16e8c8100c6 0xc41a98c2505a6) (w 0x17401081fd03f6 0xbc3cc405d80be 0x174031c7ff03d6 0x17c00c87ad0062))) (q (q (w 0x1eb4031803080bb 0x174020805f0032 0x330a020c0210062 0xc4020805d82d6) (w 0x20cc44b404180be 0x1e641bc82f500be 0x7543ff835303a6 0x643d680410fba)) (q (w 0x294200cc0310042 0x26c08b402195d2 0x20d40df86188063 0x20a018ca210062) (w 0x201441f87dd022a 0x220c2fb89711016 0x3ec018856d0846 0x1eb401787990972)))) (q (q (q (w 0x226c2f380491002 0x225c26784d519e2 0x6a41a480f68063 0x24d40a287fd0a06) (w 0xf443968a590d06 0x10342fb880b1a42 0x226c40080190846 0x225c2678cf11376)) (q (w 0x1240178ecf0ada 0x201423a846319e2 0x225c2f3803117d2 0x70c49a80da8083) (w 0x3484405872d07a2 0x71c211806f0bee 0x201402087dd106a 0xc42318be9155e))) (q (q (w 0x226c2f380491002 0xdba018c89709aa 0x1063ff8627064a 0x16fc3ff82310e89) (w 0x1d5c3f9857508ce 0x3fc3fe86af0bfe 0x22440a280cb02b6 0x1b043ee8a9d045a)) (q (w 0x1ccc39686cf0ec2 0xbc3cc8019083a 0x204432c85e70f5a 0x12b444d839f0716) (w 0x20041e888970062 0x239c0e0405f8092 0x18e03780750fba 0x5bc032c63d0019)))))))) (q (q (q (q (q (q (q (w 0x179c405805f100a 0x12b403184a919e2 0x225c44d8031073e 0xbc3cc80491002) (w 0x12018c89b0bee 0x110402fc89700e2 0x15ac2b78c030a66 0x18c487803080c7)) (q (w 0x1ffc16287f280c7 0x17dc4058bf91c92 0x640b487fd14d2 0x20343228813156a) (w 0x1124205840d04b6 0x135c4df84e110d6 0x108c017879909d6 0x3192034c0631afe))) (q (q (w 0x17dc405804f0526 0x18cc409802f0f32 0x35fc2b58247101a 0x1984404806300d2) (w 0x15ac6be80051006 0x13e031805d00d2 0x13c2f38633006d 0x1f3a01bc0631afe)) (q (w 0x24c4163404f8716 0x34c2b540698d8e 0x37c42f3865f1006 0x1c243c2868a80d7) (w 0x204c2e98b67065a 0x20e00c86370afa 0x2466bf843d18d5 0x17dc3f980031015)))) (q (q (q (w 0xe4440480190bfe 0x8b4365872f02da 0x135c4018d1f0cc2 0x1ac00c856b09d6) (w 0x1f740178ecf0f32 0x24ea001c801006e 0x57440187410946 0x144c2998805000a)) (q (w 0x2004767842f0006 0x1f7400c880d0122 0x1e643fe806b006e 0x24611e8003805e) (w 0x6f204dc5330009 0x135c04d8caf0fce 0x17cc001806b0122 0x24602480038006))) (q (q (w 0x26c2b584d90061 0x225c048800300d6 0xc44a40918006 0x26c00088028007) (w 0xdc00c8bcb1afa 0x204c048830700d6 0x12402f409f8a8e 0x20b44028039013e)) (q (w 0x20fc05140398122 0x10bc4018d1f0cc2 0x15046be825b0136 0x1eb43cc80370fba) (w 0x326204dc06b101a 0x20fc397880b1c8e 0x8b403a842f0d96 0x13844018d1f04b6))))) (q (q (q (q (w 0x18c04d856b09ae 0xdc3ee8019101a 0x20b4402802f0f32 0xbe01c87ad0122) (w 0xbc01bc2471ad9 0x18c018805a80c7 0xaf2017c039005e 0x135c5344031868a)) (q (w 0x26fc0cc40399136 0x18e2fc800480b7 0x1c944b680e11241 0x2d6c44d4091919e) (w 0x2fa04dcbe9142e 0x10b440687990556 0x29042b0409f8856 0x190a051c019013e))) (q (q (w 0x28c40385311af6 0xef44008053009a 0x21a4465800d0716 0xf3448b809b11c6) (w 0x18fc50b83890a26 0x23545f486410a1a 0x15e40488725194a 0x2de40ac8a168137)) (q (w 0x135c4dd86430a5e 0x28e605872517d2 0x13d44a185931131 0x28c60584a51022) (w 0x2364088802510d2 0x12e4048850d0306 0x21fc63b402597d2 0x5143ee80251026)))) (q (q (q (w 0x32cc28689870f8e 0x2fa425c80fb0032 0x21a405188070976 0x340404d40258122) (w 0x2d6c4718979001a 0x1c946528be9142e 0x2f476740a98122 0x1bc25c89bd003a)) (q (w 0x640db81b901f6 0x1d2c0bf86c70fba 0x104447184bb0abe 0x60c2ab88d90812) (w 0x190c054814502ea 0x15640488be90032 0x6da055c8930a26 0x1d5468186cf01f6))) (q (q (w 0x201c055855f0a72 0x1f7447184bb0146 0x640c1817f11b2 0x2ae289809117d2) (w 0x9c2c989090135 0x2a449089130052 0x11c2014cbe91126 0x2a4014800d00aa)) (q (w 0x224c0488725194a 0xa40a280aa8053 0x101c04f8a428053 0x220c1c48801100e) (w 0x7425d8c0b0146 0x20e44718399073a 0xf340c1838b11b2 0xa44b8850d004a)))))) (q (q (q (q (q (w 0x2fa400c88d50122 0x14ac2158b3a803b 0x19142f88813101a 0x1f7400c855909ea) (w 0xa65128218804b 0x204c56180410d3d 0x1b1c3b087070052 0x135c00c81b70d92)) (q (w 0x3ec0888025100e 0x202c2bc839f0972 0x2de41ee83e11002 0x742b98383070e) (w 0x14340a28971079a 0x1f7465987c711c6 0x1bfa012cbe9130e 0x11f46474029878a))) (q (q (w 0xf9c2fd88010fe6 0x6407d80290af2 0x1f7425d8971003a 0x26ec4038be9130e) (w 0x2a72014c8e3004a 0xfcc2fd87f31992 0x12e44de838b1002 0x261c3ee80250052)) (q (w 0x5144b883cd0032 0x323a012cbe90a1a 0x259c4038a430856 0xe641cf88010af2) (w 0x6425c89bd0716 0x25c41e6801d17d2 0x323a014c8e30976 0x25c41f388010ed2)))) (q (q (q (w 0xbc40388e30976 0x1b1c3a58009030a 0x9408a87dd036e 0x51401480fb0032) (w 0x1c7a020cbe90a1a 0x15e42fe88010be2 0x1b1c403874b0082 0x1f740c281b7005e)) (q (w 0x9401480fb022a 0x6400488e30976 0x2fa42868145003a 0xf742c883a28013) (w 0x2fb41dc84930712 0x37c07284b9132e 0x143402b8009001a 0x2600e8be912e2))) (q (q (w 0x2cc418686370055 0x204c00c87fd0666 0xe7c4f387f2804b 0x641c585b11992) (w 0x1f7459d8b7d1002 0x22bc0c1817f001a 0x1f1c3eb8145004a 0x2fa429b8535173e)) (q (w 0x1adc2158513003a 0x333440387690eaa 0x6425d88010012 0x27a423e87f2804b) (w 0xa600c817f0fba 0x17fc3ff82ed0fe5 0x1545888b370dba 0xa431f883b079a))))) (q (q (q (q (w 0x155c48485790afe 0x124400e849b031a 0x24c43aa870f0856 0x333440387690e96) (w 0xe9c00c84bb1002 0x340c07d84db1022 0x2fa400480250706 0xf3451280468053)) (q (w 0x14f40ba88130c7e 0x742b980290f8e 0x201c3b4874b0f1e 0x6425d8801199a) (w 0xa601284db0012 0x15e42df823518c9 0x742b989091016 0x201c3b4874b0f1e))) (q (q (w 0x6425d8801199a 0x1ff4004802509b6 0x1f72014c80d0052 0x51406f8b3b120a) (w 0x3ec01483cd0fae 0x10ac01283831a06 0x144c5f48019101a 0x20040048ccd100e)) (q (w 0x74753801d16ee 0x2fa454a8ea4804b 0x1e62014c025003a 0x1cbc3d5802b82da) (w 0x28d444086cb100e 0x1f1c3ee8ca71992 0x34040b9817d0ffa 0x17243eb80df001a)))) (q (q (q (w 0x164440687f30af2 0xa44008b7713d2 0x21a44cb838b01f6 0x24289802511c6) (w 0x2600c8be9003a 0x2d6c401401d8066 0x862012c65f00e2 0xb2c19f40298856)) (q (w 0x34d44218259043a 0x1c3c2158a5d1112 0x1da43a7894f0eaa 0x33240a287f68083) (w 0x646338b970fba 0x1da441387fe808f 0x1a7c406832506b6 0x152c00c84050be2))) (q (q (w 0x26c01480468137 0x12ec6f889b91002 0xe0c2f388070026 0x11e40987f3004a) (w 0x10b403b86910ac5 0x646f885fd1002 0x154c647409f8fe6 0xa3c1b8870d1192)) (q (w 0x1a7c192835b0ffe 0x27c2a580190bbe 0x9d204fc8130fe6 0x27042f388070856) (w 0x26c125892e8147 0x152c3f985df13a2 0x113419285028137 0xf4467586230c42))))))) (q (q (q (q (q (q (w 0xb8404d880b127e 0x26e44008a710fba 0x1b3c35b88db0f1e 0x158c3aa874b1be2) (w 0x27c3cc80670146 0x11c402807109be 0x201c00c84bb0ffa 0x204c2a587f30bce)) (q (w 0x11e2f280250026 0x1d3c3ff894f0fc9 0x6421587690082 0x19e44e08813060e) (w 0xe1c414880d15be 0x179c40387f30706 0x11c1a884bb031a 0x9440980130a96))) (q (q (w 0x23b4052402580e2 0x26bc3d482850ffe 0xc2c3a7880b129e 0x26e4400842b0ed2) (w 0x6425d8df104ea 0x1fcc2f388070026 0x186c03880250d0e 0xa60148800804b)) (q (w 0x106406842b186d 0xd92023c6011d9d 0x20c2033c37905c6 0xa3204dc81b136a) (w 0x117204fc70f0f06 0x174c6d840a38a26 0xd141bd40a58a32 0x21c22184208153)))) (q (q (q (w 0x28a40ae86108157 0x26c40d8814815b 0x2be2fe8a688137 0x2c63d08db50ac1) (w 0x6ec3658aad1019 0x2bc4dc8be88167 0x201c21c80b2816b 0xa4c03988130ba6)) (q (w 0x203440587f307f2 0x17f43cc86011136 0x12ac07d81710506 0x2bc2f987dd0bf2) (w 0x1d2c3b140b39372 0x6ec4a886c7100e 0x226c406807307f2 0x2de30087f30f32))) (q (q (w 0xf7c0268e730711 0x13622180870156 0x13602685fd016d 0x2d425580fb0166) (w 0x26e423685f30fba 0x1c08b80af095e 0x17cc02640b381c6 0x36643cc404d88da)) (q (w 0x1fcc19283450ffe 0x6b4025831e816f 0x12e0b88601016e 0x13402584430b3d) (w 0x12ac07d80b3024e 0x11b43ee80b5095e 0x1c08b80af1372 0x39cc5d7404b81c6))))) (q (q (q (q (w 0x110c04380ab00c2 0x16405b831e809b 0x1660b884210c02 0x15341e089370091) (w 0x11b402c84090712 0x20343b1880680b3 0x1b1c3a580618f32 0x13402c806f0376)) (q (w 0x136289846d0be6 0x17f444d857d13a9 0x12c02685510d72 0x1f7405a84ab01f6) (w 0x2bc25789b90be6 0x12e0718007022e 0x118c3fe8ed71009 0x201202cc513009b))) (q (q (w 0x1fe430a4087816a 0xfe444d40b390aa 0x2cc28c85fd1026 0x2aa059c6010fe6) (w 0x1ff405680b3079a 0x11b42f98463010e 0x26e40258059009a 0x12bc2fc80b50fba)) (q (w 0x6407d80af0956 0x340888d228097 0x85c28b875a809b 0x10e43b184c9098a) (w 0x17cc4068807111a 0x1b1c4a786ed0e96 0x1e6403981bb0d96 0x1fcc3d68899100a)))) (q (q (q (w 0x13400681110c02 0x1f7405a80e301f6 0x136057804b0bfa 0x7c04687a707e9) (w 0x12c2fc80b50036 0x26e4236804d0886 0x12c071800d015e 0x108438883f48037)) (q (w 0x240c4a9856e8097 0x6c4ee856e809b 0x15aa00dc0af0956 0x166480848d0916) (w 0x15bc2b689cd1811 0x21e071811b1172 0x23602c84ab0add 0x10842b485050095))) (q (q (w 0x122c28288ee8097 0x9c210804b1812 0x23404380070132 0x17e402c801b01c6) (w 0x6c08a8b24800f 0x26bc3a88d4c8097 0xe1c1ee847880b3 0xfd428481c4810f)) (q (w 0x1a9404380990bf2 0x23600d80e30236 0x15e04a80570389 0x12e00d808d0096) (w 0x266a02bc05707e9 0x23600d804b07d6 0x12c087808700ad 0x2f0404680e30036)))))) (q (q (q (q (q (w 0x6c071804b021a 0x15e3ce8a688097 0x11e41c285fd0749 0x9c25780e3016a) (w 0xc041348d14804f 0x24a43d188d7132a 0x24a437c88a90afa 0xa4c40380591026)) (q (w 0x43c23680ab0f32 0x201444d8a69101a 0x17e421185791016 0x38c04a85f30842) (w 0x1fcc05a8aaf000e 0x6c02580270c02 0x45405740078bfa 0x26e400d8007164a))) (q (q (w 0x10e402c40078032 0x20143cc88130037 0x201c40680279016 0x1ff46b188128097) (w 0x1f7400c8807100a 0x21e23d800480b3 0x22c2046cae906f1 0x1c1cd40958b56)) (q (w 0x2ae26b8099952a 0x2d6a056c74b0abd 0x2ce2be83f916b2 0x6e205bc00514c1) (w 0x33ea03dc07b02b6 0x82453040b981fa 0x2ce00280b28177 0x5c1d680450e41)))) (q (q (q (w 0x11f42d887f70196 0x5e21580811aca 0x1160db886f06dd 0x6da05ec6cd0371) (w 0x74c3ef40bf8d42 0x3060ec87b10f36 0x30e10f86d911e9 0x1a22069cc0b1319)) (q (w 0x36628c87311176 0xfb206dca191375 0x6da06ecbe91092 0x158a06fc1bb1b4a) (w 0x158a071c733093e 0x1ed42ea40e58982 0x150c2b640ed90aa 0x240422d40ef998a))) (q (q (w 0x27cc5dd86310412 0x13ac17e8d870ade 0x3ce08584b281e3 0x1d9a07ac1b30a7d) (w 0x21c54340f786aa 0x42622282ee810f 0x1b12080c1d70201 0x1114227411d83b6)) (q (w 0x2e0058154824f 0x207c411836d1039 0x3ae44064129902a 0x4ae3ff880b1026) (w 0x2d61f480b50a21 0x4b66f8809114d1 0x60c2fc812f8af2 0x143205ac5fd016a))))) (q (q (q (q (w 0x1dc13c413197d2 0xbdc13d4133851e 0x389c30785850b06 0xd631b8034826b) (w 0xfc209bc2a90e61 0x142a09cc9370f46 0x234c448413b8856 0xecc31d413d8a32)) (q (w 0xdc41b987690596 0x41a0a0c7070e96 0x1ec4488a2900fe 0x292c30387cc820f) (w 0x18e40fa80da8287 0x15ac443803e82ab 0x36e06d856a807f 0x15ac144804d083d))) (q (q (w 0x8a026c4d90ade 0x11dc25c402389be 0x3a3c3ff4159896e 0x596508838882b7) (w 0xfe20b5c93907a5 0x18c45f6416f89be 0x1c258417188da 0x5d64d5839502e7)) (q (w 0x1912085c10b06e9 0x4444de41858bbe 0xb241c289788313 0x59c005418d96b6) (w 0x8fc3f9400b95d2 0xfe4244893682cf 0x64e1948370831f 0xdea0cac46f0ef1)))) (q (q (q (w 0x1bca0cbc359049e 0x1e1474e41998572 0x202c37b880c8337 0x67640087fd0f8e) (w 0x13b45ae85df120d 0x1b3c3a580e2833f 0x8b403a80e38d8e 0x16b203ac799085a)) (q (w 0x1d40d0c4a1094e 0x81a03ac8011d9e 0x204a0d1c6a70dbe 0x50430741a78eca) (w 0x1e7c38d41418856 0x19c42638675008a 0x291436385150a2e 0x6a60ae8a291676))) (q (q (w 0x1da452480cf0661 0x1b1c49a874b0f96 0x1cbc16841ab8d92 0x31c14c87f5064e) (w 0x41c38d838b019a 0x132c26384b715f6 0x12ec33686690ce2 0x145c28a81a901f6)) (q (w 0x12e2063c42b0436 0x1d2c1c588db12c6 0x6ac06387691342 0x202c1e8821b0a2e) (w 0x20440d480fb0bee 0x225c44a87fd0856 0x86440288071002 0x69c5f940c780e2))))))))) (q (q (q (q (q (q (q (q (w 0x5743c380450a4a 0x11fc06440458656 0x236c39d87cb14f2 0x12ec38382390d5e) (w 0x1c643f680fd01fe 0x82431387ad0ad2 0x5741e885cb0eca 0x2a82064c02f0f8e)) (q (w 0x11406488130ba6 0x2b0401787990f8e 0x17c3fe83d102ba 0x202c4028801112a) (w 0x17c410c80c70bee 0x643ff85fd00e2 0x10942948560808b 0x31e154842680bf))) (q (q (w 0x32602f82e70d62 0x64c066c76b0281 0x2444b41078e0e 0x14bc66689788283) (w 0x1c40a041938a5a 0x25c2022c045034f 0x6a604c81931d16 0x13ca0d5c51b0d75)) (q (w 0x1d94419820913fe 0x10144ed41ad8a8e 0x202c3bd8800835f 0x11444d41b1900a) (w 0x31f41ed841c808b 0x2be439841bf820a 0x1b1c49a874b09fe 0x26c20e0c5190d92)))) (q (q (q (w 0x1f4c49d41cb90ee 0x201a0e6c7991002 0xad43fe41cf8052 0x17dc4008081100a) (w 0x20342ff87f30522 0x5ba0e7c5f1039e 0x9840dd416f800a 0x1d2c49887550d9e)) (q (w 0x6145ad83f883a3 0x34e06983f883a7 0x2f120eac1cf1be1 0x204c196851904be) (w 0x140e98801101a 0x17bc40287fd14d2 0x75e0e7804503aa 0x1d1c46d84bb013d))) (q (q (w 0xf4428c8a39014e 0x57440588011026 0x15e400283090ffa 0x144c0698812813f) (w 0x27c401819115aa 0x75440285790ffa 0x201c0e7804503ae 0x29e26d8b6c813f)) (q (w 0x25e2069c8a3031d 0x5761c1838509b6 0x6ea0c8c6a10371 0x1952071c1a101c6) (w 0x6865f4857d1146 0x2fa42be88a30c99 0x1a141c684c2839f 0x75e2bd812c83ab))))) (q (q (q (q (w 0x41a0ecc09f0be2 0x1fcc14880810c6a 0x20342fb880b0bfe 0x15fc02286651002) (w 0x27c0eb81d90ffa 0x75c004809e83af 0x38c6648c6483b3 0x2004660880303b7)) (q (w 0x7660ec85f10366 0x31920eec00914d1 0x1ff440581df8426 0x7862fb88051002) (w 0x27320f1c57f00e2 0x78a0f2c56b110e 0x187410641a7834e 0x7320f1cad70a4a))) (q (q (w 0x170c30988f3109a 0x118c1c581e31026 0x20142f384b3096e 0x197c401806b0f8e) (w 0x1f0402741e78ffa 0x23cc4268a61039a 0x187c40985c30c26 0x1b2446f89350f0a)) (q (w 0x22840f380fb0442 0x1ff43e3865f1006 0x69c03585e7100a 0x632027c57f03c2) (w 0x25520c6cbe90e92 0x1b2446f814b0bee 0x1f1c0d98cc90852 0x117c3d641cd8ffa)))) (q (q (q (w 0x1e64406893f1a3e 0x170c309894b09d6 0xc0e68813010a 0x17fc3f9818d1006) (w 0xe02781a70366 0x108c52c85b71869 0x1a34345851314c2 0x223c199861d017e)) (q (w 0x2fe03587c70296 0x1fcc2e785f7127d 0x1bb430985ff101a 0x7943cc8a990d96) (w 0x1ac3e3814b0bce 0x213420d41cd8ffa 0x12dc289826f0716 0x187407d868d0966))) (q (q (w 0x204c4478333017e 0x1cbc32f8803039a 0x2a6436486cb0f0a 0x7940a587991d9e) (w 0x179c40087fd0f8e 0x69c027800300d6 0x30d42bf81de8007 0x13e3fe8801100a)) (q (w 0x9bc28c83611019 0x1ae23180251026 0x20140d887150f49 0x1fcc0b58a70817f) (w 0x184c66080bf0bf6 0x12dc231838b00d6 0x9440088050966 0x17ec528879080d7)))))) (q (q (q (q (q (w 0x1fcc040864e817f 0x146c3e38ae9017e 0x1b2c39780291676 0x200c03580fb1452) (w 0x9403885a10cbe 0x201440087d30ffa 0x13e001804f100e 0xe5c18c85351699)) (q (w 0x11ac62b406b8716 0x6e205fc4b3096e 0x1584367851315ea 0x33241e981d10e66) (w 0x341f185ff0fe6 0x12dc259838b08e6 0x20040d98b39017e 0x3ec2f2814b8052))) (q (q (w 0xc4038025009e 0xe4c007811682d7 0x1334239871d023e 0xeac1fd84b10702) (w 0x120c1e984190716 0x1b2c2b085630e5e 0x1fcc6648dab03a2 0x6cc24d814b0bfe)) (q (w 0x94400804f0afe 0x201c03880290cca 0x3e2f2816b0006 0x24401802903b5) (w 0x13c4038801001e 0x232001c1b30006 0x17f4001400f85fa 0x13e3188a848007)))) (q (q (q (w 0x23638989cd18e1 0x45e0f2818710b9 0x37c4001c0190005 0x5ae001812e8297) (w 0x226c1bc82f50075 0x4741878799064a 0xc40985190ba6 0x201c3f9880b046a)) (q (w 0x20340b587d3100a 0x1be423a82c08077 0x226c534811d894a 0xc2bc803b0b8a) (w 0x84023403b8296 0xc9419987030f8e 0x29a40e088911136 0x201c40987d30006))) (q (q (w 0x337c0b588050076 0x201401d88070a32 0x2034405881302d6 0x1d2c16787308043) (w 0x1b1c21a84310f0a 0x6dc02c803b8d92 0x14642e9802101f6 0x201c40581b31026)) (q (w 0x5ac3e98805101a 0xc44c88090cba 0x842e2811c8043 0x202432e889b14d2) (w 0x8600c80030af2 0x74c40940478bf6 0x33046648005027a 0x17e444d88050366))))) (q (q (q (q (w 0x201c0a587f3003a 0x29a401080470006 0x17d4010c0190006 0x1662f98cc8808f) (w 0xc2bc812d0fa5 0x3541ea8204823b 0x1bb41888a3912f6 0x95419788df126a)) (q (w 0x1d040c886c90d96 0x146402c88911a4a 0x4b430988051026 0x8d4404811d1136) (w 0x15e440580470fe6 0x17bc01080030366 0x1ff400c88070042 0x21dc0b981ca8043))) (q (q (w 0x204a023c389072a 0x176450d8935102e 0x29c444d80390d92 0x8400185fb0fe6) (w 0x20143e3880114d2 0x3ec0a5801d005e 0xc2fc87fd0042 0x3560a5801c80b3)) (q (w 0xccc29289851291 0x204c3e388510d92 0x1f4c00285691452 0xe440285d9005e) (w 0x3540a5889b14d2 0x8400185f900b2 0x49c05b40598ffa 0x16600c8058816f)))) (q (q (q (w 0x4ba06ac02f0041 0x3b1a08ec00300b2 0x29a401c81750d52 0xc0108df11136) (w 0x29a401c803e824f 0xfe09380030042 0xfc402806d1001 0x354093811d00b2)) (q (w 0x115401c856e807f 0x1b601f80210006 0x200476780390d2d 0x3d4036880b100a) (w 0x47401f85f301aa 0x6400180590042 0x129407489e48007 0x17f409740218df2))) (q (q (w 0x54c764403f8bf2 0x38ac2ce40598f8e 0x1fcc409851900b2 0x17e42bc86010042) (w 0x29a46f8889b1316 0x201400187dd0ffa 0x6e149801a80db 0x17cc40385fd00d9)) (q (w 0x11cc079403f807e 0x292c17c814280db 0x23440478ca281ab 0x3a60108df90206) (w 0x3a42c681971911 0x32010c0210afa 0x2e0078c7f0016 0x9ea007c0e91135))))))) (q (q (q (q (q (q (w 0xa4c03b80e98b0a 0x66438b40f58742 0x216c3e381530666 0x1bc435b80f50f32) (w 0x17ec3aa874d0fe6 0x201428c8a6908ba 0x20240078813003a 0x1ff4406830b0bee)) (q (w 0x1f7401f8801100e 0x23da007c5ef0006 0x227437788c90146 0xdec3f982930116) (w 0x383c1ac890d0f32 0x1c407b85a103fe 0x201c3fe880d1be2 0x76012880b1002))) (q (q (w 0x3c00e861300e1 0x2d54005401d807e 0x1c440188ed1dce 0x201c0ce8df10cbe) (w 0xfc00780030fba 0x26cc00e8813004a 0x1f1c06a81fe8017 0x1440288f71cba)) (q (w 0x204432d88030012 0x20043fe85c50042 0x76403880d1016 0x2b94045ce490f31) (w 0x5e450184651186 0x3c0c22e40d59002 0x67406a88050a32 0x2034660801d1026)))) (q (q (q (w 0x1f7440088070ffa 0x1dda00ec80b0006 0x4ba06ac01d0c26 0x1a8c3e3411d8be2) (w 0x1fcc111893f10b6 0x14642f885f514d2 0x354409811d100a 0x3c405800b003a)) (q (w 0x1f743fe88071002 0x1292005c003007e 0x21a2007c6f90dea 0x8d468b401d8b22) (w 0x15ac14a85d8807f 0x35642784d702aa 0x3744b3853312d1 0x49e002856a81bb))) (q (q (w 0x139c046412d89ae 0x25c0e2408d8e26 0x19e42b585070386 0x279447e82b700ce) (w 0x15e4048860302f2 0x51403781c480cf 0x25e139809c8123 0x180a04ec2730499)) (q (w 0x9cc3fc413d84e6 0x52e4f487f28287 0x25ca0b5c2731255 0x9cc3ac417384e6) (w 0x6461398338830f 0x3420cbc2730e45 0x9cc1ec40d184e6 0x69e3b787f28333))))) (q (q (q (q (w 0x1fca053c273014d 0x169432441b384ae 0x35e17e80d716ba 0x2a0e5c0770269) (w 0x1dc63c400b8032 0x145a341cd885e 0x35c27589f283b7 0x1ecc06a867a81af)) (q (w 0x35644d88090016 0x37640480dd0cf5 0x17e406e812d14d1 0x226c00580d51be2) (w 0x149409040dd8bde 0x19c090c80502a6 0xccc32e80f11002 0x204c01787c70ffa))) (q (q (w 0x374405880d01aa 0x226c00187dd1012 0x149402c40678016 0x19c0468245100a) (w 0x1f1c3fe80d51026 0x37444d800b005e 0xfc351880480cf 0x184c43388011026)) (q (w 0x37440580670be6 0xbc3e387fd1136 0x19e2fb803f8016 0x7fc0be88f90939) (w 0x18a447b86d71c7a 0x14c40bc800913fe 0x2362e585c5005e 0x1e6421182931625)))) (q (q (q (w 0xf4444b815501de 0x24fc400808d100a 0x202c01f8c650bfa 0x20440338657101a) (w 0xe00580030fba 0x482046c5fd007d 0xccc04688010282 0x203432b80031026)) (q (w 0x2c01787c70ffa 0x17c4033880b1022 0x2840f14003807e 0x3dc15081fe8143) (w 0x201206ac5a101ae 0x204c1df89cd0142 0x4c2b5856f01aa 0x3192009c02f0f8e))) (q (q (w 0x2012045c1170116 0x234400808b19b2 0x4c01088130ba6 0x17c440680671016) (w 0xbc3e3803f0006 0x3aa001c00b0ffa 0x1b0c4ca400b8c66 0x73c002401386be)) (q (w 0x152c0c2402183a6 0x57a009c01316ba 0x13ac4df80c1156e 0xa44305400b8016) (w 0x19e00187fe807f 0x192a036c4df00d9 0x3e37c800f05aa 0x174446480a30c89)))))) (q (q (q (q (q (w 0x22e69a86b30e1a 0x40c28985d11b61 0x22e0458325128a 0x1dc21785b70831) (w 0x262046c1330d6a 0x68405940a189be 0xc02287dc8147 0x2ce0038138808b)) (q (w 0xc3cc84390255 0x16244af40d5901a 0x35e14882770b0a 0x1e1406ec2cf0abd) (w 0x1db421a84311192 0x3be30588590ee6 0x236c06f80cf09fd 0x1f460086ad0d8e))) (q (q (w 0x1e0c1b580dc80fb 0x2a1c1fc40cf8e96 0xc944c040dd9812 0x1c4d58a5e81ef) (w 0x172c2bc84a5115a 0x3c40941218afa 0x201c406880b0576 0x91400187ff0ffa)) (q (w 0x17e42bc8df10092 0x297a007c5f30bfa 0x20c534803902ea 0x1ff4406880b0522) (w 0x3c12280030ffe 0x17cc2fc80491be2 0x20c05585e48107 0x68a024c049001e)))) (q (q (q (w 0x53c0a882150022 0x310c4c086e903e6 0xa44195893f1016 0x203401787c70bee) (w 0x91400187ff0ffa 0x12400780830afe 0x3c2f88082801f 0x75c403400f8032)) (q (w 0x3c00187ff0fba 0x27c0ec81dc8023 0xc3ff87dd100e 0x29a008c011001e) (w 0x5c2e640498b4a 0x35442d819c802f 0x20e008800f1026 0x2592053cc651be1))) (q (q (w 0x201422685130c46 0x1f1c72e832b11ca 0x202c099879910b6 0x21e437d830b127e) (w 0x443fe865d020e 0x330402182911002 0xc3ff800f014e 0x4640385e5101a)) (q (w 0x1401085790611 0x3194053c00f0012 0x4425a8c9d0106 0x20c6328a688107) (w 0x233404588128107 0x2414888051136 0x1ffc3fe88011982 0x20c008800f0006))))) (q (q (q (q (w 0x10c40840ab94d2 0x19c00780d59982 0xaec61a41078106 0x1ff4400808b1026) (w 0x19c0558011001e 0x201c40681070106 0x20e27583f88023 0x2ae35480050175)) (q (w 0x4aa05dcc9d025d 0x1405380ab109a 0x440018c9d14d2 0x226c05d8df1001e) (w 0x202432e81dc814f 0x29a405587988177 0x197405d889b01ea 0xcac69a870710f2))) (q (q (w 0xbc40088090f8e 0xc3ff87fd101a 0x29e053800f0022 0x135c5f4885114c1) (w 0x4ae63280a6820f 0x201449f81531885 0x1f1c00485f70656 0xbc03888970522)) (q (w 0x4400187ff0ffa 0x4be406812b014e 0x135c42782950ad5 0xc944a2809a8267) (w 0xc04d88f30006 0x1ffc1488a068137 0x15ac21188dd0b2a 0x135c0018155109e)))) (q (q (q (w 0x44097865f1006 0x197c40181330256 0x4ae008812f001e 0x19f4172859515f5) (w 0x18c421182910d02 0x2146b0856f1032 0x1ebc632800f0006 0x4ac09781170bee)) (q (w 0x2012099c0a70022 0x144c479812900b2 0x138427386290136 0x319408b85f70266) (w 0x4bc05380030f5e 0x1afa02cc12b0022 0x1e643e3893f0656 0x1ffc3fe802f1002))) (q (q (w 0x319404dc00f0006 0x29c00880590bee 0x772008c019101a 0xc04f880703ae) (w 0x6f202cc067001e 0x197453481dd000a 0x164008800f1012 0x29a402c804509ae)) (q (w 0x17c400840458fba 0x17e02f80c680b3 0x11600c80590089 0x4202ccd170021) (w 0x1ddc00840679366 0x442f7811c813f 0x31e2f78010814f 0x44051885b0501)))))))) (q (q (q (q (q (w 0x1ffc04f8067008a 0x3c40087fd0006 0x1640538805100e 0x345a022c011047a) (w 0x202c1e881ab127e 0x1f1c0538805018e 0x1ffc0088807008a 0x3c40087fd0006)) (q (w 0x360c2898d40808b 0xf4402c809b127e 0x20140a980c71016 0xdc3e3832b014e) (w 0x1ff400c8801008a 0x4400780030ffe 0x3742524003813e 0x461838002801f))) (q (q (w 0xa01bcda30005 0xd2c00140458682 0x19e6ca800280b3 0xa04dc1830005) (w 0x5fc001409f8302 0x31e0bd8002814f 0xa08ec3150005 0x5dc001412982d2)) (q (w 0x4be19080028257 0xa099c31d0005 0x59c001414f8646 0x54e1a3800282a3) (w 0xa0afc3430005 0xc4c0014167994a 0x5d6120800282d3 0xa0bbc34f0005)))) (q (q (q (w 0x249c0014179869a 0x5f6491800282f7 0xa0bfc92d0005 0x2bbc001418193f6) (w 0x6765b780028307 0xa0d0cbeb0005 0x2b0c00141238246 0x6ae3a980028347)) (q (w 0xa0dec8d70005 0x4408c41cf966e 0x74e4b780028233 0xa0ebcca90005) (w 0x340400141d998a2 0x7865e5800283bf 0xa0f1c8fb0005 0x2d4c001416b82d6))) (q (q (w 0x7a6630800283cf 0xa0f5ce070005 0x33fc00141ed949e 0x7c6744800283df) (w 0xa0f9c3670005 0x1f5400141f58f7e 0x5ce0b9800283f7 0xa0c3c1870005)) (q (w 0x2564001420599fa 0x82e4d180028413 0xa106c5db0005 0x3a34001420f8bae) (w 0x84e3ae80028423 0xa0c8c1910005 0x12f40014197832e 0x85e2b28002842b))))) (q (q (q (q (w 0xa000c0110001 0x301c00140118492 0x8764c880028437 0xa10fc82b0005) (w 0x2b7c0014221857e 0x89643080028447 0xa116c83d0005 0x1f8400140938126)) (q (w 0x8e64cf8002846b 0xa0ccc1990005 0x2e2c00140318062 0x69e0d380028477) (w 0xa11fc91b0005 0x144c10240038152 0x5a42f440a9879a 0x7fa0b4c57d0df2))) (q (q (w 0x101434f41b38366 0x28440b285351222 0x6be0d7850e82cb 0x20141e881a1181d) (w 0x16e425d88011016 0x37400289450fd6 0x1be4252816708c6 0x91464e85791be2)) (q (w 0x46206ec0bb1136 0x16f403f815704a6 0x1e3c03d8c791472 0x1d2c367893111b6) (w 0x14642b081490eaa 0x201421585d307a2 0x2034400880b1026 0x37412287dd193a)))) (w 0x345c40380190176 0xf7 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,7084261361771176714272),(1,12953452701),(2,995415378846400626),(3,14161666199),(4,14698602610),(5,9335174021312192692257),(7,76473745587107379572523122),(8,129205234032779),(9,9335174026807401980018),(10,130868618266211813188427790),(11,18777536193268218797529601841205346335),(12,33),(13,309519165923789312967598931985),(14,8523418199580246466674),(16,76473745627646373356224626),(17,1121514514984067207),(18,1777779),(19,623992510003708110968501698592),(20,127007418228817),(21,12323073621712030973966),(22,37782879903088132489469969),(23,1843357),(24,106113409433714),(25,1925334),(26,124252666609747),(27,12148170866),(28,15436882137),(29,390664928846842932289765026626276887765024),(30,309519165923762285324668370958),(31,13577312604388730609711),(32,131956898275409),(33,36574175444396339576037408),(34,12953559221),(35,968390482010407065),(36,9187519004480523280431),(37,623994323983093688968673624096),(38,123709487784050),(39,1121513417552896114),(42,986406527370879090),(43,15436832979),(44,16980091061),(45,15101272268),(46,123709756268701),(47,123323420671523352381489177),(48,12987588814957059997728),(49,1058467423098429554),(50,8634067138824708964486),(51,98415552807026),(52,1022603762376443580140264611857),(53,55500400845644456337817044060641550367),(54,1121516718168154259),(56,2031731),(58,62264992809343628827951135),(61,126458870874158),(62,1022660879583570851239934812175),(65,9335174021314071699570),(66,9335174024612942643314),(67,8154442781860782784658),(68,7674678793512701493384),(69,5132066158321991996705743103713312),(70,7464753769368126177029977337618449),(71,76473745650164368942637170),(72,10670530575),(73,16980295873),(74,9187564034427402395801),(75,7600707155339020124207),(76,127008090284239),(77,14698111115),(78,1053936882281431087),(79,14698111123),(80,1121523315238363289),(81,9335174030109829611634),(82,2535581007247682051848164851703840),(83,14698143899),(84,120407060095051),(85,5050914272049659562672094086045810),(86,1855536378965327904),(87,1753295),(88,871585958248666644077842006032),(89,5132066196407472388682942389018738),(90,14698537099),(91,616566985831266861991289536626),(92,1841989291702673418),(94,19647110820264355939172366),(95,8523382169133892862102),(96,864778000075456545),(97,5132066194593862289307869608345714),(99,10671579275),(100,58488567355921001171205125268318715929),(102,68457675951880885720917222853313921056),(103,560806112307312164021452330342159718154272),(104,74962256122560481793802287),(105,9335174024612539981938),(106,614090802635293012557352525856),(107,747749939867752461023859564586),(108,37783211994024354503131168),(109,123709823836305),(111,122414291183444772564230166),(113,29319661219454985995280398),(114,12986944724889504055321),(116,11142306355109513519118),(117,105563720744993),(118,7140002459411986941418864359735375),(119,20771621605576233811008822553218514976),(120,9187559536325937012850),(121,972895731106128019),(122,11142342383908612857873),(123,57124143269719434202447886),(128,29319661219454987001913369),(129,1139547610761625714),(131,616563661100772963575582539890),(132,9187491980133980053711),(133,8486470661086244921458),(139,136904298946705),(142,12685041819),(144,5132066196407620025691424876519538),(145,93468824330354),(146,1925198),(147,8302016736649750888562),(148,10671595675),(149,10671579283),(150,9187491978484712587378),(151,103366039781530),(152,990912328974418034),(153,12617924762),(154,34155954793723862473629710),(155,1010265462141119309309181952025),(156,626472924366146531821647741042),(157,542281209981927381692559122446),(158,1080992568866095151),(160,16644792434),(161,8264789925497070297135),(163,1841989291971141638),(164,309519165923789313519502458912),(165,1859630),(167,11946770586),(168,11611234350),(169,16980123837),(170,139103322169489),(172,8043748798918967836787),(173,864776900563828769),(174,9187519000632232583282),(175,12953559213),(176,11807033183448947097632),(177,9335174030110500823154),(178,76472638732920062295376022),(179,12013690994),(180,626472924366164551714829852786),(181,1099006961804787759),(182,12322933991431280402446),(183,76473745551076932749303922),(184,1121514519010885746),(185,1053940179675463727),(186,11611234443),(187,16980091053),(188,12684992669),(189,10671562899),(190,87420973400142),(191,10671579270),(192,106114483306650),(193,16174817453),(194,9335174026811630264434),(195,8633769856713981050927),(196,968389382498361479),(197,264948488252807814148411097105),(198,9187519003931036016754),(199,9335174024612539990130),(200,1053945678844493871),(201,8523409193480704680050),(202,1121520566727778418),(203,1053962723153567791),(204,9335106449724656681007),(205,126035128889809106790522909),(206,139103993299117),(207,76473745627640326176055410),(209,139104060408001),(210,8117553798962124275826),(211,14429708334),(212,8523409192380924551282),(213,120410617757835),(214,9335169517713907490961),(215,626471413208903548628511711386),(216,12766200861180406939674),(217,1121502422168338478),(222,136904365744242),(223,3724368744993824620565539639617852106329964558),(224,710642567847198789508945674266),(229,34155954793723862473629713),(230,100949475383917387656323089),(231,139101174317210),(232,874050957662197947152369704974),(233,120409141100703),(234,616566985831226327944771764408),(235,139101174431920),(236,14429708435),(237,8892344073305359761522),(238,15436832882),(239,129207314825355),(240,136902150955161),(241,136903292002418),(242,123709756735633),(243,16980091048),(244,132504104665261),(245,12953428113),(246,12953518237),(247,12953518225),(248,120960977576075),(249,9298023803246062305434),(250,118208171581593),(251,222104838832168),(253,12953313437),(256,139103321694361),(258,120960977551517),(260,103366173999219),(261,139104597278913),(262,1053962723153600659),(263,120960977551519),(264,14698381471),(265,139103322202271),(266,16174719090),(267,1058433333942378611),(268,1892464),(269,120410617757855),(270,93468824322163),(271,1139514620178006049),(272,124259243548786),(273,139104597278877),(274,132504104444049),(278,106115020046450),(282,16711688373),(284,120408470012063),(285,113810125070481),(286,1974486),(287,13892837515),(290,1695790),(296,12987516696336636960800),(310,255044967754003262176997064721),(324,8302030246898474532978),(338,69521167673662054769836182),(340,1837521980254421017),(353,98968060182643),(356,75264155635162102235725938),(376,37783359374302366711218200),(396,12322780866295170981919),(437,15200626076826045120544),(438,309519165923766780676683456544),(448,216059672625224),(472,7464223873909382567510261274902572),(477,1008911880251703329),(498,1058469622188712090),(502,8670960626972531286130),(503,279803768244540444497489870862),(508,1139547609688113266),(510,1630361895557537869),(549,1080987069898670224),(553,14508844018487257410486286),(558,12987016787981905813536),(563,15975173127648921772049),(566,118211795902578),(570,118211661160562),(594,1139547610090717298),(607,1117015867252736089),(609,8597218685024632193230),(638,240188176272891670371462545434),(643,121510397894811),(655,1824008982483238941),(657,1139531664957284466),(676,1139527816330846322),(685,15705333875),(691,121510196109427),(699,124808731189362),(702,139104933027954),(720,1121523315305357481),(736,96718677764131256539545629),(741,9335133493865563725938),(753,12322934001327489499150),(754,1753203),(756,9335151511563211866284),(758,29319845682389374684241934),(770,7969961829223145652376),(772,9150638968849547518027),(777,139104932995265),(779,76473745632143375913828466),(787,136352327991353),(788,123709823811729),(789,134704335839346),(790,139104664330354),(792,136905641074802),(799,986406529451376754),(803,132504104542361),(805,9335174029561348718773),(808,100954161410884001644273711),(809,309520072249192106574746091552),(810,75264635367604908268863694),(817,1837534626316075094),(819,1040450275608043655),(821,1139547610694828146),(825,1013428123927191666),(843,4564076983260720467581598351704078),(850,117657945956491),(857,279807093454649707523289243680),(865,1121515066619011186),(867,3383583),(871,3547423),(872,19647258389713345988214801),(873,9187464955233519591538),(874,3186983),(881,3350823),(888,3547439),(892,1139547610090455154),(903,3547457),(909,224306009833544),(914,1017933926738837618),(915,8523364151432687272074),(919,3481935),(927,264946977058585738679398121486),(932,9187491979034468393074),(936,3023201),(943,106390084321065885076414496),(944,3416427),(946,139103321661585),(948,12987016787981637378080),(952,13577884615423382650984),(955,2031857),(958,34156139261156903793066016),(959,1085473625149415596),(962,3416445),(964,534855082268526168386226962446),(967,3383659),(969,87421510426762),(971,1080969473349263407),(977,1139547609419292786),(980,111225787599529898595065903),(981,123709756219537),(988,23879015370789649801011222),(989,69518842983037269615321177),(992,1080981022584717456),(994,1080987069696835665),(1003,8154429267762761384050),(1005,1135026963334570077),(1009,9335174018562608398450),(1012,1558361475721683018),(1013,1139547609687761010),(1016,8117414164280441446427),(1040,1139534964968824946),(1051,136354878570574),(1052,986406525491798130),(1053,70730241089747271422132338),(1061,279803768576604373966018437152),(1062,75264487699076176057335889),(1063,136904298914000),(1064,8486475169637500330190),(1067,1121514518809747640),(1068,34155991763780352531103776),(1069,118208171581585),(1074,132506252435609),(1077,14832836817),(1078,130870832168244530724995101),(1081,542281211494560396289652293646),(1083,119311441690777),(1084,3383599),(1085,12986944725439260139551),(1088,279803768724178316658479456278),(1090,7637668203528969142410),(1092,11806425149669892284448),(1093,7600927852064342925327),(1099,2031830),(1101,2031846),(1103,1121520566459342962),(1107,76473745654661923538010226),(1109,9335106460720444039306),(1112,1121523864993988761),(1113,19647258394216945615552526),(1114,139101174177937),(1118,118208171548814),(1119,118208171557017),(1124,3514721),(1133,3383643),(1137,986407080079450226),(1140,1099002568590942322),(1144,139103322103961),(1145,139103322218696),(1146,1139547610493157490),(1148,106115288629401),(1152,123709286916303),(1156,2031851),(1159,15101272217),(1161,1049459124130234482),(1162,1121530462063755417),(1168,986406526230118514),(1172,1139547609419415666),(1176,3383631),(1177,2892111),(1179,1139547610493419634),(1186,1139547609687883890),(1187,19647110820264355939139598),(1189,1139547610694869106),(1190,14508844000472858901004302),(1191,3481969),(1192,1135030266030686301),(1197,19647110820272602746191886),(1205,118208171532426),(1206,124255217016946),(1208,990912328974811250),(1210,76473561110659443088392348),(1211,32340684347767820887670790),(1218,1121525513992953970),(1223,1121515067424546930),(1226,9335174016363585175666),(1227,986407080079573106),(1228,716156463526002822),(1236,14020088508102268911676),(1239,13577366650333239574576),(1241,1974387),(1247,136904298930380),(1250,4612122915974116999197),(1254,123709890977992),(1258,9187577558973267247304),(1261,9335151511563212128460),(1265,76170997623370205348618379),(1270,1116998823077904536),(1272,87421510361227),(1280,29319845722916825407553568),(1289,79167991570447),(1291,120410617782426),(1293,1121520016703504534),(1295,11806479192865420607517),(1298,13356005721448725102666),(1311,29319845736440270149648410),(1322,3579078221848289452046),(1324,24181431311140196295327758),(1326,111225344855148633803726895),(1327,75264635363109005894017224),(1328,1121520017039089872),(1330,37783212016548400826384464),(1332,1884374),(1341,1058466873409683661),(1343,75264118786712700272099528),(1349,1842040971433844776),(1350,1139544861982859464),(1358,23879015370781403396653070),(1365,309517351944682983435171766286),(1366,1914091971287842864),(1376,34155069322960886986653713),(1381,12952510513),(1384,9150566928848098377817),(1390,1139531664957341849),(1393,716152614832693382),(1401,76473745650166570851860680),(1405,34155991687204313848217632),(1407,711653963477475462),(1411,37783211921949165929889821),(1416,827042477460455760500823244872),(1419,139103053611165),(1428,1040449725516685447),(1436,1040450275608019079),(1437,29319845686869884500394006),(1440,118207768879242),(1448,968361341193699466),(1452,1139544862318362829),(1453,136903762043084),(1454,136903761952921),(1455,136902151110809),(1467,1974499),(1476,711652314142883979),(1480,1121530462131069129),(1481,1121530463204868153),(1487,121510599155912),(1513,23878056036510077672480790),(1517,869293696008650897),(1524,120410953375858),(1527,85770296107069),(1529,136349642924089),(1533,119853948723275),(1535,1747432393037717551),(1538,1819489987075645487),(1543,29319845736440270149992480),(1547,106114214731921),(1563,1892430),(1564,10551947455322220896270),(1566,1008893188419747873),(1586,1892398),(1594,927828394320977935),(1596,12322906976431257542670),(1606,9298172442927037055132),(1607,1925232),(1611,126449676312647),(1614,1925166),(1619,7969961829221736317074),(1624,12765628834750780792858),(1627,9187460452737296728210),(1632,131955220553809),(1636,113260301246479),(1639,1008925627905581208),(1640,87421443252359),(1641,123154966913105),(1655,37783211917454912755327005),(1666,15200680128819680116784),(1675,1974318),(1679,117658348617751),(1680,12323478996806590398478),(1681,1008893188151312417),(1690,11806425149670160719904),(1692,136904298659993),(1703,29319845682389375690997777),(1708,7708172341677700124820318760296474),(1716,264946977058585738679398146062),(1725,136904298856652),(1740,2398346971400487747601),(1747,1884247),(1748,75264635291046463315312792),(1749,10551893420373096783894),(1752,279807093454708262015361998880),(1755,792357796324418850233786949664),(1757,279803768724178326555694850080),(1758,25390246441301327309316143),(1776,1121530463137374361),(1779,9298212975316300472413),(1782,32342344752912628957028366),(1784,1884275),(1789,15237573604870793191453),(1790,9335151511563211907253),(1793,15680867498409660645424),(1800,136902151053457),(1816,932332544376094859),(1825,10551947454772330766350),(1836,1139540463197946044),(1840,37783211944481459865616416),(1856,1139544861915750605),(1870,114852565058373786924490781),(1872,932332544308953226),(1889,932332544376094855),(1890,968387730009702535)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2573744 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x5a203fc51b1961 0x29a205dcd1702a2 0x1ee03d80dd834e 0x7ca08cc1af0d31) (w 0xcf41b84157805e 0x1ffc01787c71026 0x686560879882d3 0x5460a882350365)) (q (w 0x69e5f4885714fd 0x8b40a881810365 0x265a0a8c89b1be2 0x60607d8d1f09ae) (w 0x29a401c8057194d 0x52c4b68d1701e2 0x37c40a8889b00f6 0x29a401c812680af))) (q (q (w 0x1ec6f8824500ae 0x54611785ae80af 0x41c3a482891af5 0x37c41228a69020f) (w 0x21a0d7c07b1136 0x12942e583f90246 0x32741228d170176 0x2e4452f40878296)) (q (w 0x2ec31581568177 0x2ee0028a6110a2 0x29a2091c63113a9 0x91468b80570176) (w 0x6bc043814b037a 0x15e03d889b1be2 0x201405583d10341 0x203453488011016)))) (q (q (q (w 0xe402b87dd028a 0x345c1228c9d035e 0x6403d889b1be2 0x1ee50f87c680af) (w 0x3202bc0dd00ad 0x319402b40878136 0x2b628c80ac80af 0x201a04fc09f0019)) (q (w 0x202c40988010292 0x440240bb901a 0x1d440340019026 0x440140758fba) (w 0x376063800c8003 0x37f204ac2ff0129 0x5260fe819905b2 0x38440a5c1eb03fd))) (q (q (w 0x1ac5fd831882af 0x1ae02b84b70716 0x6c400681f115e5 0x118c0738567028a) (w 0x9459c84b300d6 0x156c02488011016 0x1ae3a3873300ae 0xec440385d11cb1)) (q (w 0x8cc19282cb019a 0x114c4a388b30d8e 0x1dd403580fb0376 0x195c2bf8291002a) (w 0x200c02b855b0092 0x203440080710cbe 0x35a43e3406b9016 0x144c29c8b17100a))))) (q (q (q (q (w 0x98c45581a30712 0x16840ff820902ea 0x1ac3ff81530292 0x197c03888030092) (w 0x942ad80571002 0x37c44d985fd1016 0x17f4664406b8fba 0x17dc6f8805700d6)) (q (w 0x8d40ab406b9be2 0x39e4bb827c819b 0xf3428982050f8d 0x1ccc2f1845d0a56) (w 0x144c0f841758eaa 0x2fc0e8800d0ac2 0x197c40184731672 0x5d43678dab01f6))) (q (q (w 0x20040128cc10276 0x341205fc80d00ae 0x7943cc829300d2 0x1244e68a610846) (w 0x201c32f80711006 0x15c4008025017e 0x126405880d0ab6 0x3304034c1d10ebd)) (q (w 0x200c3e3802f100e 0x124402865f1556 0x20044098025101a 0x33242f885f71016) (w 0x1ac3ee8df100ae 0xdba012cdf10bfa 0x192a024c2e9066a 0x2a2c1b7405980b2)))) (q (q (q (w 0x17c143828b0192 0x9f2035c7070e96 0x1b8c05c8207046e 0x81c073407181fe) (w 0x2fe1458bff0daa 0x2fc173833706dd 0x1c402f87550e1e 0x36ac06580ff0516)) (q (w 0x20403586c70372 0x2b202fc06b10f2 0xc643c489310976 0x6fa038c08107a2) (w 0x92056c0cb071e 0x52c61e40258032 0xc5ed8d22817f 0x2fe11a80bf03c2))) (q (q (w 0x7b461e40cb9c22 0x2fe05f80cb05f6 0x712065c04506f1 0x562073c17f15c6) (w 0x4ac0bf839f022a 0x8c407b4115814e 0x4ae19e836c81ef 0x7f404e413b8a56)) (q (w 0x2760b9821d0586 0x197c40181151be1 0x52e10b800c822b 0x74a0acc84b1001) (w 0x34d413c83250462 0x920bfc70f0de2 0x3840b9414b8296 0x201403f880a81c3)))))) (q (q (q (q (q (w 0x87203fc8010f8e 0x4f402b417380a2 0x7fc47c80ca8333 0x60e32381830197) (w 0x4aa04ec1730139 0x1e5c0b4412b8a4a 0x6860a5809c82e7 0x7c0a581d90bc9)) (q (w 0x52e01281c3038a 0x7140e181130139 0x2760a5802500ae 0x27408d86a501c1) (w 0x71400f80570296 0x68204ec0250386 0x71400f809d02f6 0x27601280570386))) (q (q (w 0x21e4498894f0119 0x9408a809c81c3 0x201c045880c804b 0x1ffc02b8801013b) (w 0x4ba089c0250776 0xdc0f185c70a0e 0xfe40f383010d36 0x19ac2be89290f46)) (q (w 0x44e2f78112822b 0x4540898e81137d 0x942be894b0042 0x33244a341139212) (w 0x15240d6411b8522 0x9407580c1043e 0x202466081348183 0x20341488081100e)))) (q (q (q (w 0x1ffc3ee880100ae 0x4be2f780eb8bee 0x1ee409802f00f5 0x46e02b811b191d) (w 0x118c3e38dfb0e0d 0x286c017807b100a 0x29a408d80fb0302 0x44c012889b1026)) (q (w 0x1f742fb812f0ffe 0x1f1c2318cee80f7 0x201401786370986 0xe40d386810d0a) (w 0xb94089881314d2 0x1ffc03d8bf3004a 0x643ee812f0bee 0x94051809c80f7))) (q (q (w 0x36a43f1409d80ae 0x201a061c57d0186 0x203402b809d01aa 0x34e01280d281ab) (w 0x3562f880d51001 0x2004403802901c5 0x15c06a88031992 0x2012014c7ff0776)) (q (w 0x201c0048cc1007a 0x2034148880b1026 0x17c402b8081004a 0x20ec1068b8881ab) (w 0x35440040e39242 0x35601487ff00f6 0x1d2c17582330191 0x17c363894708a6))))) (q (q (q (q (w 0x20043d688070376 0x347c409880b1992 0x1ec2bf802901aa 0xa63ff83bb00ae) (w 0xeec44d809d1001 0x2f4a02fc0290ffe 0x1ee4363858b00d6 0x118c607406b9b56)) (q (w 0x1e241c584bb0972 0xf4403580fb00e2 0x2440488050a32 0x202c40988070f5a) (w 0x200401280570102 0x1ffc1dd807b00be 0x1f740148a690052 0x5840248c048053))) (q (q (w 0x135c383851f1022 0x1a5c39f86c70752 0x53461c8a59153a 0xbc40287c707a2) (w 0x94040880b0012 0x1ec3ff880100ae 0xc9469a40498052 0x150c2f88945101a)) (q (w 0x9402b808500b6 0x204c2e0821880b7 0x1f1c363870700b6 0x225c664802f0376) (w 0x200c68f8da70ffe 0x6401480570092 0x26fc1fc40298fba 0x942be816316b2)))) (q (q (q (w 0x24840ef8b508093 0x16e0538be903b2 0x201c409875f1009 0xc9469a870d1192) (w 0x4600c896b0022 0x4cc0a7806f01ed 0x261402fc0570392 0x20341488019054a)) (q (w 0xa42fb80570ffe 0x21b43e3406b804a 0x201c409845d0eaa 0x44035812912a2) (w 0x203400c87ff00ae 0xa402d85f70042 0x460198801004a 0x212c57d87bb1021))) (q (q (w 0x201c41b82910856 0x15c40680190bee 0x4600886270ffe 0x213447a822b0111) (w 0x104c205877d0b4e 0x1fac4ed832503fe 0x185c00285d10d3a 0x642be805901a6)) (q (w 0x15c012880d0522 0x18c45c98dba80d7 0x285c1c48513173e 0x18fc0ae81311226) (w 0x9402b80a717d2 0x23405840718032 0x24c44a788c910b6 0x1c346f387db10f2))))))) (q (q (q (q (q (q (w 0x22246dd87070e16 0x1aca03dc42b0032 0x204c33185d31516 0x126c02b82eb1016) (w 0x226012880d0032 0x1f0c3de80a50f6d 0x15c038807b0112 0x15fc40680190cca)) (q (w 0x1ffc008880700d6 0x712035c8010052 0x29c31f883b00a6 0x15c035813c80e3) (w 0x944076406b8022 0x144c38688011192 0x333c19289db06de 0xc040fc87a30bd2))) (q (q (w 0x15f402c80c305ca 0x1ac00c80250ffe 0x380c3a7407b8022 0x1eb4215829101ca) (w 0x1ec40688071002 0x1ffc03588030032 0x1822035c01100ae 0xf341078ad10086)) (q (w 0xecc1c0871d1622 0x2bec28983ff0906 0x10ac6dd8a5d0ed2 0x1c1c49882910936) (w 0x1c2c4a7870d1192 0x201c40080191112 0x15c3ff80290afe 0x203403586270022)))) (q (q (q (w 0x460088057027a 0x12fc4068159100d 0x1ac31380110032 0x1952008c7ff00ae) (w 0x12ec31b88db0fd2 0x287c4e28b070e0e 0x194a035c5190032 0x75431b83f71b7a)) (q (w 0x12ec26284c90d02 0xd4730407b8032 0xb94173807b181e 0x216c3e3833d00d6) (w 0xf4428c8d4f0f32 0x202c3d68813100a 0x1c400c8b7700ae 0x942f780a30be2))) (q (q (w 0x1ffc53488071002 0xd601480110be2 0xd444d85f10021 0xd650088068023) (w 0x1c1c49886511001 0x26fc401811502e6 0xf9402e805b02b6 0x17dc02b80a7022e)) (q (w 0xa401285ef0022 0x1e6442681ca80bb 0x9402b80ab000a 0x29a4404880d1002) (w 0x17bc02e880d0522 0x443ff80570bee 0x14c408c405d9212 0x204a035c0250afa))))) (q (q (q (q (w 0x10bc03587750f52 0x202c053880d02fe 0x45c3cc8077051e 0x8f4035c0571002) (w 0x443ff80250012 0xa6014805d0032 0x1c601281930261 0x940048029112d)) (q (w 0x1e64217877c8053 0x251431485d1064a 0x21427388f3151a 0x64012857d0b96) (w 0x1ee02b880d0522 0x201403d812b1025 0x202c01787c7101a 0x1ffc09e80191002))) (q (q (w 0x44014805700ba 0x22601280b680f7 0x4403d85f114d2 0x3843cc407b8052) (w 0x202c40087070e16 0x15c40681551112 0x17400887ff112e 0x1f1a046c07b0c4e)) (q (w 0x2014409802f0256 0x15c046880d1016 0xa402e80110ffe 0x4603d87770032) (w 0x17f400840298bf2 0x146c11187c680bb 0x2c5c4ba407b8a26 0x1ec5008325128a)))) (q (q (q (w 0x1ffc1488807100a 0x48409c84bb09b6 0x15f425288e9000e 0x208440680570022) (w 0x94014805d0af2 0x442f9805d1136 0x23402e8a68811b 0xeec00580c0811b)) (q (w 0x1d4443d400b811a 0x21ac4b8408d8f52 0xe7441c83dd0842 0x1c94653806716b6) (w 0x2d40128be90442 0xa42bc8a69013b 0x4da052c05d0022 0x1b1c545875506d6))) (q (q (w 0xa440dd88b3002a 0xcdc27c836c802b 0x16042cd81f7144a 0x37c06b803f0466) (w 0x21e43c7894f036e 0x174c383870b0d8e 0x1f42cc80ce8157 0x7dc28c801501de)) (q (w 0xbac173833b100e 0x2ac1b9837102d2 0x174c02b8291004a 0x10ec2938d58802b) (w 0x1c6c03981b5066e 0xff44ad89770e6a 0x16042c2859b0172 0x26bc01f82370b32)))))) (q (q (q (q (q (w 0x1e3c3c2894f01ae 0x1c24385887911b6 0x174c14883730e0e 0xfa055c0fd01fe) (w 0x1d843b585bb0b02 0x25dc06b86eb10f2 0x3f405582eb05ce 0x174c404801501fe)) (q (w 0x202c40987ad100a 0x1f7402b8011082a 0x2c3ff880d0052 0x2e052805d0cca) (w 0x11b40b884d10c09 0x442f9800a802b 0xfe02e889a8017 0x2212005c0190016))) (q (q (w 0x2212052c0a7016a 0x1ec51f81451c62 0x4e440284bb100e 0x1c052800f0242) (w 0x15f4252816b08c6 0x942f9857900ae 0x61c7628a6880f7 0x9402b80a7016a)) (q (w 0x44005805d0052 0x8ec5f7836c814b 0x204c403804b0a32 0x2014014880b00f6) (w 0x17cc4068291014a 0x1ffc02e80110016 0x144c0cd40a580ae 0x5a453087c70e12)))) (q (q (q (w 0xa44052802f1202 0x204c406880b113e 0x17cc3ff807b14d2 0x4402b80290af2) (w 0xfc02e800b004a 0x8444d400b8032 0x2c01280930bee 0x251406980048023)) (q (w 0x5244f64021804a 0x24c0a9802100ae 0x86008800b0be2 0x8409e86131135) (w 0x46008800b00ae 0x2bfc3eb85c90441 0x265c47183ed194e 0xa010c02517d2))) (q (q (w 0x295409a87c7050a 0x2440388051982 0x1f7466488011012 0x17bc40680570bee) (w 0x17dc53480250016 0x135c01081268007 0x17dc44d80250006 0x2012001c5f714d2)) (q (w 0x5c00484bb00d2 0x15c21581011006 0x10bc5564017804a 0x36ac3cc86cb0526) (w 0x2aac4028181022e 0x5c403802f0f8e 0x204c405880d0ba6 0x1f7466488010f5a))))) (q (q (q (q (w 0xc008857f0be2 0xdda010c02500ae 0x47433c81e90efe 0x2fa439288e9194e) (w 0x224110821501c6 0x15c012800b027a 0x8943e340298af2 0xfe0168aab0f32)) (q (w 0xfe01f81dd1009 0xfc403802914d1 0x332440088131016 0x2c010813d0022) (w 0x1f740018057004a 0x2aac0a088048043 0x5c403802f0f8e 0x204c405880d0ba6))) (q (q (w 0x4466488010f5a 0x15fc01080570006 0x226c3ee80250be2 0x462fe80038042) (w 0x103c0038cb70271 0x2514081809d094a 0x15e411085f302a6 0x9400580930bf2)) (q (w 0x1e00880031136 0x5140a680310f8d 0x6dc01d8b3a802f 0xf3c27e40218a32) (w 0x131415484690862 0x120423440298e76 0x1cec01480d9147e 0x7040dc80790172)))) (q (q (q (w 0x5c01080fb01fa 0x174c01280570a32 0x323200bcda714d2 0x5c403802f0072) (w 0x29a400a809d100a 0x1eb4409880b101a 0x17cc2fc85790fba 0xc00580250cca)) (q (w 0x4444d80070022 0x2fa450b82c88007 0x1e053802502ba 0x54c2be88e912e9) (w 0x1c0964011913e 0x61a003c0250bfa 0x70c0e286a5003e 0x1fa00ac02500ae))) (q (q (w 0x24c446d8d210122 0x17f466085610e96 0x201428d85f10bee 0x7ec3e388070012) (w 0x3343cc4017804a 0x1bc4404805701ea 0x17e4400845d0eaa 0x201428d85ef101a)) (q (w 0x940fd87c70012 0x7e00580031136 0x17cc010c18b1001 0x55c3cc801b101a) (w 0x15c0de80111026 0x201c00488050a36 0x226c01281fb0f8e 0x5c00f880b0af2)))))))) (q (q (q (q (q (q (q (w 0x4600588070006 0x26a46608acb0c19 0x203440585fd0ba6 0x204c29585f10bee) (w 0x29a40fd87c7100e 0x1d3c3a6894f0f0a 0x204c260852b0abe 0x201c00880931006)) (q (w 0xc0fd87c70f5a 0xf440940118016 0x108c149807702a6 0x36c2b6879901a2) (w 0x240038805000a 0x202c2f8880d00ae 0x442fe88010bee 0x1e0058003004a))) (q (q (w 0x33439781cd0f31 0x149465888970e86 0x204c0a280a7100a 0x20040038093002a) (w 0x17dc2fe880d1016 0x7ec3e380570be2 0x15aa001c00b0006 0x135c427812d0212)) (q (w 0x94004889b004a 0xc53480030022 0xdc02281908007 0xe00c8002800f) (w 0x26540f385e10205 0xc01286c30f46 0xc012819f0017 0x265c0ef8b408023)))) (q (q (q (w 0x9400184df17d2 0x6e1c28122802b 0x265a00fc3c902a1 0x2fa40ef80031682) (w 0x2b40dc4029804a 0x1d543a586cf1262 0x21dc29c8a7a8063 0xc0128be90052)) (q (w 0xde2fc80ea8053 0x22cc4a3820305e1 0xc08f8057129a 0xde2f780368073) (w 0x1ccc36880ad0249 0xa3c233833d0072 0x20243cc8a130f8e 0x15c3ff8813005e))) (q (q (w 0x13dc2fb86650b6a 0xdc00880030f56 0x6a01cc0151006 0x1e64646856f08aa) (w 0x1f1c0a6833d0da2 0x1ffc4028813005e 0x13ac2fb80390016 0xdc001802500ae)) (q (w 0xc23a80f28037 0x6c4844037804a 0xc275800a8037 0x6e00d87dc8073) (w 0x4e00180250025 0x1f8a00dc0190035 0x15f45ae8de10a72 0xc0128059031e))))) (q (q (q (q (w 0x220405483ee8077 0x100c2ab403f8102 0x1c9403380650356 0xc3698be900da) (w 0x30da022c025032a 0x15c09d87c7007e 0x1284020808c807f 0x203401d8813007e)) (q (w 0x2440180571016 0xfe3ff85f1004a 0x229c27685a9126d 0x1760018025094a) (w 0x201c004803f14d1 0x5ba004c01b004a 0x59c00784df0166 0xc01286f9094a))) (q (q (w 0x1cfc3f88798807f 0x144008081005a 0x201428c802500ae 0x22c61b402d82f2) (w 0x19602b880d004a 0x36c400080a11001 0x19440985190ba6 0x20143ff8003101a)) (q (w 0x17c402b801b1016 0x21e403e80e880cb 0x16642cd80cf03ee 0xdb407783370676) (w 0xa4440985190ba6 0x1994012880d007e 0x1a64048057100a 0x59c00785f302dd)))) (q (q (q (w 0x1b600180250df2 0x20040168ded0f8d 0x29a440280571992 0x29a404a81ff0be6) (w 0x6f4034806d1026 0x201c40580650af2 0x6c00180090ffe 0x10a004c7dd004a)) (q (w 0x201c408880d0082 0x15c00487ff005b 0x64004889b0be2 0x9427580848013) (w 0x6942b440418006 0xc01284d90352 0x80400140438a62 0xc012808280cb))) (q (q (w 0x104021889680d3 0x2643b840438012 0x243c44b866f0be2 0x119c0a68775017a) (w 0x1f1c4088805051e 0x10c3ff87991426 0xc3b280570082 0xfa021c00900ca)) (q (w 0x226c02480690a62 0x2400d80430af2 0x121c38d40438fba 0x51c34584370866) (w 0x4142e987a91d3a 0x1e346cc86d1101a 0x119c19e85f10eea 0x202c3cc87c71026)))))) (q (q (q (q (q (w 0x1eac40187ff005e 0x10c00d8057031a 0x1960048003004a 0x10c01286730001) (w 0x49a034c0090006 0xc27580250142 0x19400080650012 0x21c03840018086)) (q (w 0xc26c8667006e 0x40048037912e 0x2004040803c80cb 0xa4440588051026) (w 0x76c2b8880d0846 0x1ffc021801b00ae 0xc26c8099000a 0x225c01280650012))) (q (q (w 0x1eac03440018002 0x41a01ec0090006 0x6540018749008e 0x15e40048a69004a) (w 0x390a00dc01b0002 0x5a43e387070d8e 0x2014039828f005e 0xf43ff801b0f32)) (q (w 0x226c02b80430012 0x600c87dd0002 0x24da004c10d1d85 0x40c2c6840f16ba) (w 0x5bc3f58177001e 0x37840b585fd03fe 0x15c01d857d00b2 0x5f200dc0250006)))) (q (q (q (w 0x1bc0bf881302ea 0xc0e181c5021a 0x201c02b8291014e 0x61a01dc057032e) (w 0xec004c0b50012 0x15c05387ff101a 0x17dc00d8003004a 0x3344073403b8002)) (q (w 0x9c01ec00302f6 0xec3ff8291100e 0x15c2fb80010036 0x9e11f8ea08037) (w 0x15a00dc01b1019 0x6e3ff801b005a 0x9402b80a70011 0x17c400d40098006))) (q (q (w 0xd43ff401b8032 0x23d400f80c50f2e 0xc940f382ff011e 0x102420889750a26) (w 0x12ec5ae84e5030a 0x15c00980110016 0x942be801b0006 0x4f4004803e8017)) (q (w 0x402b800b0af2 0xf400040098036 0xc4cc805e8017 0x226a008c02500ce) (w 0x2444d40138036 0x27c400840098036 0xc0bd8cd101ba 0x43ff880d0522))))) (q (q (q (q (w 0xb94458401180ae 0x1d542ca870f1b6e 0x7d402b856110b2 0x254440380030002) (w 0x400181f500b6 0x240088797004a 0x1f1453487ff00ae 0x17e4406801b0022)) (q (w 0x11402540138026 0x29a42bc800303ea 0x4c004801b0002 0x226c02b800b0f2e) (w 0x3a004c0190036 0x22007c02500ba 0x5ac00740138bde 0x9402b80a30afa))) (q (q (w 0x202c0108804801f 0x265c4a888070f32 0xc08781f509be 0x3c01280570016) (w 0x24009801b0af2 0x226c00d8a690002 0x6400485f30036 0x12401c813c8013)) (q (w 0x372005c0570082 0x5ec0e381c5021a 0x1364093400f8006 0x4e44b8003004a) (w 0xc478800b0426 0x5b2005c0010012 0x1e644008931192e 0x20341b9806f0e0e)))) (q (q (q (w 0xa243cb8803001e 0x15bc3ff801105ca 0x13ac2f78d390ad6 0x242fb8003004a) (w 0x17dc44d80570002 0x43ff806b001f 0xbc64640118012 0x17c4008803d0f82)) (q (w 0x400484eb0ade 0xdc005c00b0006 0x2c00480130012 0x2c00781988017) (w 0x21940ed8a68801f 0x24012800b001e 0x40bd80270006 0x73a000c0190006))) (q (q (w 0x24c012809b00aa 0x2fa439380098002 0x17dc0018057032e 0x2e0008093004a) (w 0x40a98add0005 0x940058005800a 0x2002005c0010126 0xe2c3b589310056)) (q (w 0x89c14283cb0c1a 0x21dc1c481d70452 0x17442ef88f903fe 0x68c0ce85230c5a) (w 0x203401480630416 0x942f787c50896 0x22d402b8c750126 0x19a007c0030002))))))) (q (q (q (q (q (w 0x2439281650222 0x20840a9800317d2 0x260008093004a 0x3c09e80a31135) (w 0x9404980570016 0x844002400b8002 0x54c04980250016 0xfc44d40058002)) (q (w 0x17f42bc80090be6 0x112002c0050bf2 0x940f084df003a 0x2600280010006) (w 0x305c0f5800703fd 0xc000802500ae 0x417e81ee800f 0x17dc003400b8006))) (q (q (w 0x200c3e28074800f 0x1c2fb80bf0012 0x2002004c0010be2 0x3404d880710e6) (w 0xc00c8be91652 0x15c63a85f7032e 0x942f880070f8a 0x226a003c009112e)) (q (w 0x182004c0070016 0x1f1c136852b0062 0x1f7440087991012 0x544098803100e) (w 0xc0f080bf0bde 0x1c27b80050002 0x16d402b800918ea 0x29a2004c0071136)))) (q (q (q (w 0x1400181e1008a 0x400480070af2 0x32a003c0071136 0xc0008c1703d6) (w 0x183c2b081428013 0x1b2c363894f0e96 0x7c09f80fb0376 0x22c44c780f90b2a)) (q (w 0x15c26f810b101a 0xbf402781e10f8a 0x29a401280010006 0x78405f89510fba) (w 0x1c00280010006 0x2444d805718ea 0x31e2005c5ef0bee 0x2004402875f1266))) (q (q (w 0x1440688071026 0x31d4005880b000e 0x1e00487c500ae 0x7a40ff809514d1) (w 0x15e400182fd037a 0x9400080070be2 0x1c2f8889b0016 0x29c3c940078032)) (q (w 0x278c05d400b8006 0x86c28785770a26 0x2c02880530472 0x8440e2832502be) (w 0x40128005014e 0xf4003400b800e 0x1c00b8000801b 0x31c04b80231136))))) (q (q (q (w 0xc02b88bf117a 0x17b2007c00d000e 0x201c3cc888b07a2 0x201411a8b5f1002) (w 0x15c001880b112e 0x7ec002800b12a2 0x4007800d000e 0x60c00c800f0066)) (q (w 0x17f4003c0010006 0x15c04f81868017 0x2fa42fc8189004a 0x2bc05a8003004a) (w 0x334c532400d800e 0x204c2e985950c6e 0x1440688b1122a 0x202c00182fd0012))) (q (q (w 0x29a400080070bf2 0x344a880070bfa 0x2c44d4005800a 0x78444d4005800a) (w 0x2c0008003000a 0x142f98006800b 0xc0c18000800b 0x3c40268896800f)) (w 0x40028003000e 0x4a 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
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
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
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
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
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
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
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
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1990 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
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
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2178 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2184 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2186 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2190 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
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
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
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
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2602 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2603 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2614 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2915 := (m.upC 56 0 [57, 58, 40] (by decide))
  have Z2916 := (m.upC 56 0 [57, 58, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [58, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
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
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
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
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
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
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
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
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  intro h27 h59 h61 h80 h91 h95 h119 h125 h128
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u55 := (R u119 Z2806 119)
  have u123 := (R u59 Z3018 59)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u59 Z3233 59) 63)
  have u47 := (R u63 (R u59 Z3242 59) 63)
  have u31 := (R u63 (R u59 Z3243 59) 63)
  have u111 := (R u127 (R u119 Z3260 119) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3983 u27 27) u91 91)
  have u81 := (R (R Z3984 u27 27) u91 91)
  have u33 := (R (R Z4036 u27 27) u91 91)
  have u97 := (R (R Z4037 u27 27) u91 91)
  have u50 := (R (R Z4042 u27 27) u91 91)
  have u114 := (R (R Z4043 u27 27) u91 91)
  have good : Claims4 f s2573744 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z4038 u27 27) u91 91),(R u1 Z8 1),(R u1 Z8 1)⟩,Z917,(R u98 Z1932 98),(R u127 (R u119 Z2852 119) 127)⟩,⟨Z320,Z1161,(R u34 Z2125 34),(R (R Z3120 u123 123) u128 128)⟩,⟨Z519,(R Z1441 u91 91),(R (R Z2300 u47 47) u61 61),Z3596⟩,⟨Z663,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R u59 Z2596 59),Z3868⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4063,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u82 Z998 82),(R Z2006 u111 111),(R u59 Z2926 59)⟩,⟨Z351,Z1214,(R u59 Z2180 59),(R Z3228 u125 125)⟩,⟨Z575,(R Z1498 u125 125),Z2337,Z3651⟩,⟨Z715,(R Z1793 u97 97),(R Z2671 u50 50),Z3909⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4115,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1057,Z2042,Z2994⟩,⟨(R Z403 u80 80),(R (R Z1282 u81 81) u91 91),Z2230,Z3432⟩,⟨(R Z616 u80 80),Z1527,Z2368,Z3735⟩,⟨(R (R Z772 u80 80) u111 111),(R u98 Z1837 98),(R u119 Z2727 119),Z3938⟩⟩,⟨⟨⟨Z275,Z4160,Z275,Z275⟩,(R u82 Z1108 82),Z2063,(R u63 (R u59 Z3035 59) 63)⟩,⟨(R u65 Z446 65),(R u82 Z1331 82),Z2261,Z3505⟩,⟨Z638,Z1547,(R (R Z2459 u47 47) u64 64),Z3803⟩,⟨Z789,Z1886,Z2788,Z3969⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4044 u27 27) u91 91),(R u65 Z25 65),(R u65 Z25 65)⟩,Z949,(R u98 Z1942 98),(R (R Z2880 u55 55) u64 64)⟩,⟨Z331,Z1186,(R u34 Z2137 34),(R (R Z3198 u61 61) u64 64)⟩,⟨Z539,Z1455,Z2320,Z3615⟩,⟨Z669,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R u59 Z2609 59),Z3877⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4070,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u82 Z1009 82),Z2017,Z2947⟩,⟨Z380,Z1223,Z2198,Z3321⟩,⟨Z594,Z1502,Z2343,Z3670⟩,⟨(R Z719 u80 80),(R u34 Z1800 34),Z2690,Z3918⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4128,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1069,Z2051,Z3003⟩,⟨(R u1 Z415 1),(R u18 Z1297 18),Z2241,Z3462⟩,⟨Z620,Z1532,Z2374,Z3756⟩,⟨(R (R Z776 u95 95) u111 111),(R u98 Z1841 98),(R u119 Z2738 119),Z3945⟩⟩,⟨⟨Z293,(R u82 Z1115 82),(R Z2088 u33 33),(R u59 Z3074 59)⟩,⟨(R u65 Z452 65),Z1407,Z2267,Z3536⟩,⟨Z647,Z1606,(R (R Z2482 u111 111) u128 128),Z3816⟩,⟨Z793,Z1893,(R Z2802 u114 114),Z3975⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),(R (R Z4048 u27 27) u91 91),(R u1 Z100 1),(R u1 Z100 1)⟩,Z970,(R u98 Z1949 98),(R u119 Z2889 119)⟩,⟨Z335,Z1191,(R u98 Z2154 98),Z3220⟩,⟨Z547,(R (R Z1473 u31 31) u61 61),(R (R Z2328 u111 111) u125 125),Z3620⟩,⟨Z695,Z1764,(R u119 Z2632 119),Z3895⟩⟩,⟨⟨⟨Z173,Z4078,Z173,Z173⟩,Z1023,Z2025,(R (R Z2960 u123 123) u125 125)⟩,⟨Z386,Z1227,(R (R Z2217 u111 111) u123 123),Z3328⟩,⟨Z601,Z1509,Z2358,Z3686⟩,⟨(R Z723 u80 80),(R u34 Z1811 34),(R Z2697 u114 114),Z3925⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4135,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u18 Z1077 18),Z2055,(R Z3015 u114 114)⟩,⟨(R u1 Z423 1),Z1311,Z2252,Z3488⟩,⟨Z626,Z1536,Z2378,Z3762⟩,⟨Z781,Z1866,Z2753,Z3952⟩⟩,⟨⟨Z307,Z1126,Z2102,(R u59 Z3081 59)⟩,⟨Z491,(R Z1418 u27 27),Z2271,Z3543⟩,⟨Z652,(R (R Z1630 u31 31) u64 64),(R (R Z2487 u80 80) u128 128),Z3830⟩,⟨Z797,(R Z1900 u97 97),(R u127 (R u119 Z2837 119) 127),Z3980⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z4055,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u18 Z981 18),(R (R Z1982 u47 47) u55 55),(R u59 Z2914 59)⟩,⟨Z344,Z1200,(R u98 Z2161 98),(R (R Z3224 u125 125) u128 128)⟩,⟨(R Z561 u91 91),Z1490,Z2332,Z3639⟩,⟨Z705,Z1781,Z2653,(R (R Z3901 u27 27) u91 91)⟩⟩,⟨⟨⟨Z186,Z4109,Z186,Z186⟩,Z1043,Z2031,Z2966⟩,⟨Z398,Z1235,(R (R Z2222 u111 111) u123 123),Z3341⟩,⟨(R Z612 u80 80),Z1514,Z2363,Z3703⟩,⟨(R (R Z748 u31 31) u47 47),(R u98 Z1827 98),(R (R Z2721 u55 55) u61 61),Z3931⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4140,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u18 Z1094 18),Z2059,(R u63 (R u59 Z3023 59) 63)⟩,⟨(R u65 Z437 65),(R u82 Z1323 82),Z2256,Z3495⟩,⟨Z632,Z1541,Z2435,Z3794⟩,⟨Z785,(R Z1875 u33 33),Z2768,Z3959⟩⟩,⟨⟨Z314,(R (R Z1153 u31 31) u55 55),(R Z2112 u97 97),Z3113⟩,⟨(R Z510 u66 66),Z1437,Z2285,Z3582⟩,⟨Z657,(R (R (R Z1655 u80 80) u95 95) u128 128),(R (R (R Z2537 u81 81) u97 97) u114 114),Z3849⟩,⟨(R u82 Z906 82),(R u34 Z1906 34),(R u127 (R u119 Z2846 119) 127),Z4025⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4039 u27 27) u91 91),(R u1 Z9 1),(R u1 Z9 1)⟩,Z924,(R u98 Z1936 98),(R u119 Z2855 119)⟩,⟨Z328,(R Z1176 u95 95),(R u34 Z2128 34),(R Z3121 u123 123)⟩,⟨Z525,(R Z1442 u91 91),(R (R Z2302 u47 47) u61 61),Z3602⟩,⟨Z664,(R u98 Z1735 98),(R u59 Z2602 59),Z3873⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4064,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u82 Z1000 82),Z2011,(R u59 Z2927 59)⟩,⟨Z353,Z1216,(R u59 Z2184 59),Z3317⟩,⟨Z579,(R (R Z1499 u95 95) u125 125),Z2338,Z3652⟩,⟨Z716,(R Z1795 u97 97),Z2678,Z3913⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4120,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1058,Z2044,Z2995⟩,⟨(R Z404 u80 80),(R (R Z1285 u81 81) u91 91),Z2233,Z3445⟩,⟨(R Z617 u80 80),Z1528,Z2369,Z3738⟩,⟨(R (R (R Z773 u80 80) u95 95) u111 111),(R u98 Z1838 98),(R u119 Z2729 119),Z3939⟩⟩,⟨⟨⟨Z277,Z4161,Z277,Z277⟩,(R u82 Z1109 82),Z2064,(R u59 (R Z3042 u27 27) 59)⟩,⟨(R u65 Z447 65),(R u82 Z1332 82),Z2262,Z3506⟩,⟨Z639,Z1548,(R (R Z2460 u47 47) u64 64),Z3806⟩,⟨Z790,Z1887,Z2789,Z3970⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4045 u27 27) u91 91),(R u65 Z28 65),(R u65 Z28 65)⟩,Z953,(R u98 Z1943 98),(R (R Z2881 u55 55) u64 64)⟩,⟨Z332,Z1187,(R u98 Z2145 98),(R (R Z3199 u61 61) u64 64)⟩,⟨Z542,(R (R Z1469 u31 31) u61 61),(R (R Z2323 u111 111) u125 125),Z3617⟩,⟨Z670,Z1746,(R u59 Z2614 59),Z3878⟩⟩,⟨⟨⟨Z139,Z4073,Z139,Z139⟩,(R u82 Z1010 82),Z2019,Z2948⟩,⟨Z382,Z1224,Z2200,Z3324⟩,⟨Z595,Z1503,Z2345,Z3680⟩,⟨(R Z720 u80 80),(R u34 Z1801 34),Z2691,Z3919⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4129,(R u65 Z226 65),(R u65 Z226 65)⟩,(R Z1070 u81 81),Z2052,Z3004⟩,⟨(R u1 Z417 1),(R u18 Z1299 18),Z2242,Z3464⟩,⟨Z621,Z1533,Z2375,Z3758⟩,⟨Z778,Z1850,(R u119 Z2739 119),Z3946⟩⟩,⟨⟨(R Z296 u66 66),(R u82 Z1119 82),Z2091,(R u59 Z3075 59)⟩,⟨Z471,Z1411,Z2268,Z3538⟩,⟨Z648,Z1620,(R (R (R Z2484 u80 80) u111 111) u128 128),Z3826⟩,⟨Z794,Z1894,(R Z2804 u114 114),Z3976⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),(R (R Z4049 u27 27) u91 91),(R u1 Z101 1),(R u1 Z101 1)⟩,(R u18 Z971 18),(R u98 Z1950 98),(R u119 Z2892 119)⟩,⟨Z340,Z1192,(R u98 Z2157 98),Z3221⟩,⟨Z551,Z1478,Z2329,Z3632⟩,⟨Z702,(R Z1770 u33 33),(R Z2644 u123 123),Z3896⟩⟩,⟨⟨⟨Z175,Z4104,Z175,Z175⟩,Z1027,Z2027,(R (R Z2961 u123 123) u125 125)⟩,⟨Z389,Z1228,(R (R Z2219 u111 111) u123 123),Z3335⟩,⟨Z605,Z1510,Z2359,Z3688⟩,⟨Z724,(R u34 Z1813 34),(R Z2699 u114 114),Z3928⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4136,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u18 Z1081 18),Z2056,(R Z3016 u114 114)⟩,⟨(R u1 Z424 1),(R u82 Z1316 82),Z2253,Z3489⟩,⟨Z628,Z1538,Z2379,Z3763⟩,⟨Z782,Z1867,Z2755,Z3955⟩⟩,⟨⟨Z308,Z1129,Z2103,Z3085⟩,⟨Z497,Z1432,Z2273,Z3553⟩,⟨Z653,(R (R Z1631 u31 31) u64 64),Z2488,Z3831⟩,⟨(R u18 Z891 18),(R Z1901 u97 97),(R u127 (R u119 Z2840 119) 127),(R (R Z4017 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z4056,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u18 Z983 18),(R (R Z1983 u47 47) u55 55),(R u59 Z2915 59)⟩,⟨Z348,Z1202,Z2170,(R (R Z3225 u125 125) u128 128)⟩,⟨(R Z562 u91 91),(R (R Z1495 u95 95) u125 125),Z2333,Z3641⟩,⟨Z706,Z1789,Z2654,Z3903⟩⟩,⟨⟨⟨Z187,Z4110,Z187,Z187⟩,(R Z1044 u17 17),Z2033,Z2978⟩,⟨(R Z400 u80 80),(R (R Z1259 u17 17) u27 27),Z2223,Z3373⟩,⟨(R Z613 u80 80),Z1515,Z2364,Z3706⟩,⟨(R (R Z749 u31 31) u47 47),(R u98 Z1828 98),(R (R Z2722 u55 55) u61 61),Z3934⟩⟩,⟨⟨⟨Z244,Z4153,Z244,Z244⟩,(R u18 Z1095 18),Z2060,(R u63 (R u59 Z3024 59) 63)⟩,⟨(R u65 Z440 65),(R u82 Z1325 82),Z2257,Z3496⟩,⟨Z633,Z1542,(R (R Z2456 u47 47) u64 64),Z3799⟩,⟨Z786,(R Z1877 u33 33),(R Z2776 u50 50),Z3960⟩⟩,⟨⟨Z315,(R (R Z1154 u31 31) u55 55),(R Z2115 u97 97),Z3117⟩,⟨Z512,Z1438,(R (R Z2297 u47 47) u61 61),Z3589⟩,⟨Z658,(R (R (R Z1656 u80 80) u95 95) u128 128),(R (R (R Z2538 u81 81) u97 97) u114 114),Z3854⟩,⟨(R u82 Z907 82),(R u34 Z1910 34),(R u127 (R u119 Z2847 119) 127),Z4030⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R Z4040 u27 27) u91 91),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,Z936,(R u98 Z1937 98),Z2859⟩,⟨Z329,Z1182,(R u34 Z2131 34),(R (R Z3122 u123 123) u128 128)⟩,⟨Z530,(R Z1444 u91 91),Z2307,Z3613⟩,⟨Z665,(R u98 Z1736 98),(R u59 Z2603 59),Z3874⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4067,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u82 Z1007 82),Z2013,(R u59 Z2928 59)⟩,⟨Z377,Z1217,(R u59 Z2186 59),Z3318⟩,⟨Z588,Z1500,Z2339,Z3661⟩,⟨Z717,(R Z1796 u97 97),Z2681,Z3914⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4122,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1063,Z2045,Z2997⟩,⟨(R Z405 u80 80),(R u18 Z1290 18),Z2236,Z3451⟩,⟨Z618,Z1529,Z2370,Z3739⟩,⟨(R (R (R Z774 u80 80) u95 95) u111 111),(R u98 Z1839 98),(R u119 Z2730 119),Z3940⟩⟩,⟨⟨⟨Z287,Z4163,Z287,Z287⟩,(R u82 Z1113 82),Z2076,Z3071⟩,⟨(R u65 Z449 65),Z1394,Z2265,Z3521⟩,⟨Z645,Z1551,(R Z2461 u64 64),Z3808⟩,⟨Z791,Z1888,Z2793,Z3971⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R Z4046 u27 27) u91 91),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,(R (R Z964 u81 81) u91 91),(R u98 Z1944 98),(R (R Z2883 u55 55) u64 64)⟩,⟨Z333,Z1189,(R u98 Z2148 98),(R (R Z3200 u61 61) u64 64)⟩,⟨Z543,(R (R Z1470 u31 31) u61 61),(R (R Z2325 u111 111) u125 125),Z3618⟩,⟨Z671,Z1752,(R u119 Z2621 119),Z3879⟩⟩,⟨⟨⟨Z159,Z4074,Z159,Z159⟩,(R u82 Z1011 82),Z2020,Z2958⟩,⟨Z383,Z1225,Z2205,Z3325⟩,⟨Z599,Z1504,Z2356,Z3682⟩,⟨(R Z721 u80 80),(R u34 Z1802 34),Z2693,(R (R Z3923 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4131,(R u65 Z227 65),(R u65 Z227 65)⟩,(R Z1072 u81 81),Z2053,Z3007⟩,⟨(R u1 Z420 1),(R u18 Z1303 18),Z2247,Z3465⟩,⟨Z622,Z1534,Z2376,Z3759⟩,⟨Z779,Z1852,(R u119 Z2742 119),Z3949⟩⟩,⟨⟨(R Z298 u66 66),(R u82 Z1120 82),Z2093,(R u59 Z3079 59)⟩,⟨Z472,Z1412,Z2269,Z3540⟩,⟨Z650,(R (R Z1628 u31 31) u64 64),(R (R (R Z2485 u80 80) u111 111) u128 128),Z3827⟩,⟨Z795,Z1898,(R Z2805 u114 114),Z3977⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4050,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u18 Z972 18),Z1958,(R Z2911 u128 128)⟩,⟨Z341,Z1197,(R u98 Z2158 98),Z3222⟩,⟨Z556,Z1479,Z2330,Z3633⟩,⟨Z703,Z1777,Z2647,Z3897⟩⟩,⟨⟨⟨Z184,Z4105,Z184,Z184⟩,Z1038,Z2028,(R (R Z2964 u123 123) u125 125)⟩,⟨Z391,Z1230,(R Z2220 u123 123),Z3337⟩,⟨Z607,Z1512,Z2361,Z3696⟩,⟨Z735,Z1824,Z2700,Z3929⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4137,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u18 Z1087 18),Z2057,(R Z3017 u114 114)⟩,⟨(R u1 Z426 1),(R u82 Z1319 82),Z2254,Z3491⟩,⟨Z630,Z1539,Z2380,Z3764⟩,⟨Z783,Z1872,Z2761,Z3956⟩⟩,⟨⟨Z309,Z1132,Z2106,Z3091⟩,⟨Z498,Z1433,Z2275,Z3560⟩,⟨Z654,Z1643,(R (R (R Z2512 u17 17) u33 33) u50 50),Z3832⟩,⟨(R u18 Z894 18),(R Z1903 u97 97),(R u127 (R u119 Z2841 119) 127),Z4019⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z4060,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u18 Z985 18),(R (R Z1984 u47 47) u55 55),(R u59 Z2916 59)⟩,⟨Z349,Z1210,(R u59 Z2173 59),(R (R Z3226 u125 125) u128 128)⟩,⟨(R Z564 u91 91),(R (R Z1496 u95 95) u125 125),Z2335,Z3644⟩,⟨Z707,Z1790,Z2664,Z3906⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4112,(R Z190 u66 66),(R Z190 u66 66)⟩,(R Z1048 u17 17),Z2039,(R Z2989 u50 50)⟩,⟨(R Z401 u80 80),Z1268,Z2224,Z3399⟩,⟨(R Z614 u80 80),Z1516,Z2365,Z3726⟩,⟨(R (R Z750 u31 31) u47 47),(R u98 Z1829 98),(R (R Z2724 u55 55) u61 61),Z3935⟩⟩,⟨⟨⟨Z247,Z4154,Z247,Z247⟩,(R u82 Z1103 82),Z2061,(R u63 (R u59 Z3029 59) 63)⟩,⟨(R u65 Z441 65),(R u82 Z1328 82),Z2258,Z3498⟩,⟨Z634,Z1545,(R Z2457 u47 47),Z3800⟩,⟨Z787,Z1880,Z2781,(R (R Z3964 u27 27) u91 91)⟩⟩,⟨⟨Z317,(R (R Z1155 u31 31) u55 55),(R u34 Z2119 34),(R (R Z3118 u123 123) u128 128)⟩,⟨Z513,Z1439,(R Z2298 u47 47),Z3591⟩,⟨Z659,(R (R (R Z1657 u80 80) u95 95) u128 128),(R (R (R Z2539 u81 81) u97 97) u114 114),Z3857⟩,⟨(R u82 Z910 82),(R u34 Z1917 34),(R u127 (R u119 Z2849 119) 127),(R (R Z4034 u27 27) u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4041 u27 27) u91 91),(R u65 Z24 65),(R u65 Z24 65)⟩,(R (R Z941 u17 17) u27 27),(R u98 Z1938 98),Z2875⟩,⟨Z330,Z1184,(R u34 Z2134 34),Z3177⟩,⟨(R Z536 u27 27),Z1447,Z2309,Z3614⟩,⟨Z666,(R u98 Z1739 98),(R u59 Z2608 59),Z3875⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4069,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u82 Z1008 82),Z2016,Z2946⟩,⟨Z378,Z1222,(R u59 Z2190 59),Z3319⟩,⟨Z593,Z1501,Z2341,Z3665⟩,⟨(R Z718 u80 80),Z1799,Z2682,Z3917⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4124,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1064,Z2046,Z2998⟩,⟨(R u1 Z408 1),(R u18 Z1293 18),Z2240,Z3460⟩,⟨Z619,Z1530,Z2371,Z3741⟩,⟨(R (R (R Z775 u80 80) u95 95) u111 111),(R u98 Z1840 98),Z2733,(R (R Z3944 u27 27) u91 91)⟩⟩,⟨⟨⟨Z288,Z4164,Z288,Z288⟩,(R u82 Z1114 82),Z2083,(R u59 Z3073 59)⟩,⟨(R u65 Z450 65),Z1406,Z2266,Z3524⟩,⟨Z646,Z1552,Z2472,Z3813⟩,⟨Z792,Z1892,Z2799,Z3972⟩⟩⟩,⟨⟨⟨⟨Z88,(R (R Z4047 u27 27) u91 91),Z88,Z88⟩,(R (R Z965 u81 81) u91 91),(R u98 Z1948 98),(R (R Z2884 u55 55) u64 64)⟩,⟨Z334,Z1190,(R u98 Z2151 98),(R (R Z3201 u61 61) u64 64)⟩,⟨Z545,(R (R Z1471 u31 31) u61 61),(R (R Z2326 u111 111) u125 125),Z3619⟩,⟨Z694,Z1763,Z2623,Z3881⟩⟩,⟨⟨⟨Z172,Z4075,Z172,Z172⟩,(R u82 Z1012 82),Z2021,(R (R Z2959 u123 123) u125 125)⟩,⟨Z385,Z1226,Z2211,Z3327⟩,⟨Z600,Z1507,Z2357,Z3684⟩,⟨Z722,(R u34 Z1810 34),(R Z2696 u114 114),Z3924⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4132,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1076,Z2054,(R Z3013 u114 114)⟩,⟨(R u1 Z421 1),(R u18 Z1306 18),Z2250,Z3467⟩,⟨Z624,Z1535,Z2377,Z3761⟩,⟨Z780,Z1860,(R Z2751 u125 125),Z3951⟩⟩,⟨⟨Z300,(R u82 Z1121 82),Z2096,(R u59 Z3080 59)⟩,⟨Z486,Z1413,Z2270,Z3542⟩,⟨Z651,(R (R Z1629 u31 31) u64 64),(R (R (R Z2486 u80 80) u111 111) u128 128),Z3829⟩,⟨Z796,(R Z1899 u97 97),(R u127 (R u119 Z2834 119) 127),Z3979⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4053,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u18 Z974 18),(R (R Z1979 u47 47) u55 55),Z2912⟩,⟨Z343,Z1198,(R u98 Z2160 98),Z3223⟩,⟨(R Z559 u91 91),Z1481,Z2331,Z3635⟩,⟨Z704,Z1780,Z2652,Z3900⟩⟩,⟨⟨⟨Z185,Z4108,Z185,Z185⟩,Z1039,Z2030,Z2965⟩,⟨Z395,Z1231,(R (R Z2221 u111 111) u123 123),Z3339⟩,⟨Z611,Z1513,Z2362,Z3697⟩,⟨(R (R Z747 u31 31) u47 47),(R u98 Z1826 98),Z2710,Z3930⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4139,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u18 Z1089 18),Z2058,(R u63 (R u59 Z3019 59) 63)⟩,⟨(R u65 Z434 65),(R u82 Z1322 82),Z2255,Z3493⟩,⟨Z631,Z1540,Z2381,Z3774⟩,⟨Z784,(R Z1874 u33 33),Z2762,Z3957⟩⟩,⟨⟨Z310,(R (R Z1151 u31 31) u55 55),Z2109,Z3111⟩,⟨(R Z509 u66 66),Z1436,Z2276,Z3568⟩,⟨Z656,(R (R Z1654 u95 95) u128 128),Z2525,Z3848⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z1905,(R u127 (R u119 Z2843 119) 127),Z4022⟩⟩⟩,⟨⟨⟨⟨(R u65 Z125 65),Z4061,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u82 Z997 82),(R u119 Z1990 119),Z2922⟩,⟨Z350,Z1213,(R u59 Z2178 59),(R (R Z3227 u125 125) u128 128)⟩,⟨Z565,(R (R Z1497 u95 95) u125 125),Z2336,Z3649⟩,⟨Z714,Z1792,Z2665,Z3908⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4113,(R Z191 u66 66),(R Z191 u66 66)⟩,Z1051,Z2041,Z2992⟩,⟨Z402,Z1280,Z2229,Z3424⟩,⟨Z615,Z1525,Z2367,Z3733⟩,⟨Z761,(R u98 Z1836 98),(R (R Z2726 u55 55) u61 61),Z3936⟩⟩,⟨⟨⟨(R Z272 u2 2),Z4158,(R Z272 u2 2),(R Z272 u2 2)⟩,(R u82 Z1107 82),Z2062,(R u63 (R u59 Z3030 59) 63)⟩,⟨(R u65 Z443 65),(R u82 Z1329 82),Z2259,Z3500⟩,⟨Z637,Z1546,(R (R Z2458 u47 47) u64 64),Z3801⟩,⟨Z788,Z1882,Z2787,Z3966⟩⟩,⟨⟨Z318,(R u119 Z1159 119),(R u34 Z2122 34),(R (R Z3119 u123 123) u128 128)⟩,⟨Z517,Z1440,(R (R Z2299 u47 47) u61 61),Z3595⟩,⟨Z660,(R (R Z1658 u80 80) u128 128),Z2594,Z3866⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u34 Z1922 34),(R u127 (R u119 Z2850 119) 127),(R (R Z4035 u27 27) u91 91)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
