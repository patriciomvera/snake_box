import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1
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
private def s2400130 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 13825064995) (lf 155659) (lf 155659)) (lf 1876141) (lf 13490512009) (lf 1666395641519816786)) (node (node (lf 918828891648401546) (lf 15369502784) (lf 918828891648401546) (lf 918828891648401546)) (lf 3154468903) (lf 132505178595529) (lf 3490077)) (node (node (lf 14161240211) (lf 16643981426) (lf 14161240211) (lf 14161240211)) (lf 12685090997) (lf 16711885001) (lf 3244381)) (node (lf 50031738740763) (lf 33539064504349) (lf 127558852821190) (lf 9664692240))) (node (node (node (lf 1543626759) (lf 100067235512366) (lf 1543626759) (lf 1543626759)) (lf 6715398561535624495238) (lf 6241755211) (lf 136355885383860)) (node (node (lf 113809185431687) (lf 16107724912) (lf 113809185431687) (lf 113809185431687)) (lf 62125695688721) (lf 63228026200147) (lf 3244331)) (node (lf 17044108140551) (lf 101167352037526) (lf 1810525) (lf 3342697)) (node (lf 157232243359758) (lf 175926223011896) (lf 8855486620552901755048) (lf 131951596797976))) (node (node (node (lf 9740205152083120300038) (lf 105565330604086) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 15637815465) (lf 8707854109071898132620) (lf 1711436585662906428)) (node (node (lf 1187857) (lf 15033172058) (lf 1187857) (lf 1187857)) (lf 106114751733905) (lf 16443416787) (lf 3359035)) (node (lf 10671546515) (lf 66524279021593) (lf 123160135041180) (lf 3309941)) (node (lf 12953297049) (lf 630857) (lf 13429734148748914294828) (lf 131951865233436))) (node (node (node (lf 80396297311661228071944203) (lf 13825065018) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (lf 7315365933) (lf 53331750412365) (lf 3391755)) (node (node (lf 1204243) (lf 15436914790) (lf 1204243) (lf 1204243)) (lf 92487031319405306755432466) (lf 14094483606) (lf 3260741)) (node (lf 14563877015) (lf 136901614182553) (lf 893029) (lf 3539325)) (node (lf 417827) (lf 15503843527) (lf 7584194609) (lf 15369224222)))) (node (node (node (node (lf 1335431) (lf 15033172003) (lf 1335431) (lf 1335431)) (lf 30239724216359) (lf 15638143177) (lf 2007157)) (node (node (lf 43431850270731) (lf 136352327729216) (lf 43431850270731) (lf 43431850270731)) (lf 97318524510351) (lf 132505178595473) (lf 3440927)) (node (lf 29139004497941) (lf 9002857885867424759956) (lf 123709622493337) (lf 3440993)) (node (lf 86871888846994) (lf 68723570860061) (lf 1908841) (lf 95667712540696))) (node (node (node (lf 11208302727) (lf 13087653934) (lf 11208302727) (lf 11208302727)) (lf 3288670247) (lf 7315529805) (lf 1693419988130267224)) (node (node (lf 96217938911371) (lf 16644595832) (lf 96217938911371) (lf 96217938911371)) (lf 91882494582086001678942224) (lf 116562394103954) (lf 3244337)) (node (lf 30238650327047) (lf 31339772813337) (lf 53332555816989) (lf 3342701)) (node (lf 87421510402190) (lf 12953559225) (lf 15906660555) (lf 86871887822876))) (node (node (node (lf 900812294652502150) (lf 12214550582) (lf 900812294652502150) (lf 900812294652502150)) (lf 32438747504683) (lf 5302214671) (lf 3195139)) (node (node (lf 10035389090457605750796) (lf 16107044954) (lf 10035389090457605750796) (lf 10035389090457605750796)) (lf 8855234388183685070992) (lf 16443482325) (lf 3522875)) (node (lf 12282224791) (lf 106115288719529) (lf 193520556802136) (lf 3408249)) (node (lf 15101075613) (lf 1745091) (lf 132507057627309) (lf 10603487262))) (node (node (node (lf 11476787339) (lf 1876026) (lf 11476787339) (lf 11476787339)) (lf 15906218155) (lf 62128917192783) (lf 3522833)) (node (node (lf 1812127763) (lf 1876082) (lf 1812127763) (lf 1812127763)) (lf 1482805) (lf 66526426865689) (lf 3162443)) (node (lf 7969822186296669536392) (lf 9150449853405433495704) (lf 1941733) (lf 86871082516496)) (node (lf 1466531) (lf 8486430125394151096454) (lf 132507057856721) (lf 136350046027806)))) (node (node (node (node (lf 1597579) (lf 16107044899) (lf 1597579) (lf 1597579)) (lf 88859811084653856798556166) (lf 50033081294923) (lf 68727329415253)) (node (node (lf 43432789811215) (lf 737347) (lf 43432789811215) (lf 43432789811215)) (lf 96768768688270) (lf 132505178546321) (lf 3178789)) (node (lf 99516339626131) (lf 1396146674501828630) (lf 136904298930329) (lf 3162467)) (node (lf 1286173) (lf 106115557138589) (lf 108807456308923179341512744) (lf 10201096216))) (node (node (node (lf 11208417415) (lf 11677769774) (lf 11208417415) (lf 11208417415)) (lf 7046832169) (lf 14027432139) (lf 136904835801273)) (node (node (lf 113810124955783) (lf 123159127523406) (lf 113810124955783) (lf 113810124955783)) (lf 106114751783081) (lf 7852433491) (lf 3309875)) (node (lf 10268893331) (lf 66524816023607) (lf 68725987057749) (lf 3285391)) (node (lf 15100797085) (lf 1597507) (lf 15906463915) (lf 10469457948))) (node (node (node (lf 1812045835) (lf 126456051843126) (lf 1812045835) (lf 1812045835)) (lf 11745452171) (lf 114912858300559) (lf 3293443)) (node (node (lf 114908697059465) (lf 15033213024) (lf 114908697059465) (lf 114908697059465)) (lf 63225610018867) (lf 14564352199) (lf 3440961)) (node (lf 48929945346057) (lf 136901614297257) (lf 15101305049) (lf 3539321)) (node (lf 15101075601) (lf 1745101) (lf 925743) (lf 10603675678))) (node (node (node (lf 13624500363) (lf 16643981370) (lf 13624500363) (lf 13624500363)) (lf 15906349229) (lf 53331750363153) (lf 3326229)) (node (node (lf 5570256915) (lf 1876092) (lf 5570256915) (lf 5570256915)) (lf 4094107701) (lf 66526426767385) (lf 3293521)) (node (lf 32437539397651) (lf 1414163272303001626) (lf 57731273482279) (lf 105562780467216)) (node (lf 10773348927599370633250) (lf 7047094345) (lf 132506990739664) (lf 12214255651)))) (node (node (node (node (lf 1105927) (lf 16643981347) (lf 1105927) (lf 1105927)) (lf 100617059360903) (lf 13893197963) (lf 112434528969722038816768052)) (node (node (lf 43433863667727) (lf 1876163) (lf 43433863667727) (lf 43433863667727)) (lf 35737416622125) (lf 8855446076609906966672) (lf 3309861)) (node (lf 954862087519248530) (lf 101717107859607) (lf 1558296054712647754) (lf 3359079)) (node (lf 8117414155484147122316) (lf 103915929829532) (lf 136904835915977) (lf 123155503644696))) (node (node (node (lf 13745036271623) (lf 11677876270) (lf 13745036271623) (lf 13745036271623)) (lf 12416524455) (lf 15906513101) (lf 136904768684216)) (node (node (lf 7600770206283894702214) (lf 131955220676686) (lf 7600770206283894702214) (lf 7600770206283894702214)) (lf 132504104607919) (lf 6241820693) (lf 3408183)) (node (lf 100615582834823) (lf 66524816023605) (lf 123709890928797) (lf 3391859)) (node (lf 12953313425) (lf 1630403) (lf 1663147) (lf 113260167282716))) (node (node (node (lf 2885804043) (lf 12214829110) (lf 2885804043) (lf 2885804043)) (lf 3020251149) (lf 114363102478478) (lf 3514795)) (node (node (lf 11879456905) (lf 15033319520) (lf 11879456905) (lf 11879456905)) (lf 63225610002451) (lf 14497235142) (lf 3547567)) (node (lf 84628054252196339615170568) (lf 136901614280857) (lf 13060754226330580041762) (lf 3391869)) (node (lf 1008911880251703440) (lf 1630279) (lf 1648379043114500142) (lf 113260301500446))) (node (node (node (lf 9887797121270329483274) (lf 113262583201856) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 3288719403) (lf 123709085573325) (lf 3490073)) (node (node (lf 10403111059) (lf 15436054630) (lf 10403111059) (lf 10403111059)) (lf 12416622771) (lf 14564368537) (lf 3391835)) (node (lf 32437673615379) (lf 35738222026805) (lf 128108608643271) (lf 126453501706256)) (node (lf 1417385) (lf 99135754527527676485877768) (lf 132506722107568) (lf 12885426211))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 13825761358) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 1876149) (lf 14564335817) (lf 1666395641519816754)) (node (node (lf 918828892453707914) (lf 126456722931776) (lf 918828892453707914) (lf 918828892453707914)) (lf 3154468879) (lf 114912858284177) (lf 3522845)) (node (node (lf 14161436819) (lf 1015922) (lf 14161436819) (lf 14161436819)) (lf 12416622741) (lf 14564270233) (lf 3318163)) (node (lf 50031738707979) (lf 68723570860085) (lf 127558852821158) (lf 85772107743256))) (node (node (node (lf 2617368583) (lf 11677417518) (lf 2617368583) (lf 2617368583)) (lf 8486285992611741450374) (lf 7315497035) (lf 134705476960436)) (node (node (lf 96217938927759) (lf 933955) (lf 96217938927759) (lf 96217938927759)) (lf 35737416605713) (lf 63228026183699) (lf 3309867)) (node (lf 30238650343447) (lf 100617260679318) (lf 53332555817045) (lf 3178861)) (node (lf 157232243326990) (lf 175926223011888) (lf 9150634525732254580904) (lf 10201481240))) (node (node (node (lf 92919001391241) (lf 12214362166) (lf 92919001391241) (lf 92919001391241)) (lf 15637881001) (lf 1695823) (lf 1711436585126035516)) (node (node (lf 26939175854093) (lf 827482) (lf 26939175854093) (lf 26939175854093)) (lf 132504104607913) (lf 14832836821) (lf 3391803)) (node (lf 12282159251) (lf 106115288719541) (lf 121510263619740) (lf 3342709)) (node (lf 15100780697) (lf 11953940565911115726914) (lf 16175177933) (lf 10469916700))) (node (node (node (lf 9597722763) (lf 737338) (lf 9597722763) (lf 9597722763)) (lf 7315234829) (lf 44535523155985) (lf 3326221)) (node (node (lf 1543675923) (lf 16107044965) (lf 1543675923) (lf 1543675923)) (lf 100617462112403) (lf 1777753) (lf 3293509)) (node (lf 12416393353) (lf 7084382990303170461848) (lf 958565) (lf 3383707)) (node (lf 811043) (lf 13893165191) (lf 7584161873) (lf 126454441230366)))) (node (node (node (node (lf 1597575) (lf 15033720928) (lf 1597575) (lf 1597575)) (lf 56628540153895) (lf 15638012041) (lf 68727597867123)) (node (node (lf 17043571204103) (lf 12885917760) (lf 17043571204103) (lf 17043571204103)) (lf 97318524477583) (lf 132506252353741) (lf 3473695)) (node (lf 10182981059645284720658) (lf 1499191) (lf 136903762026649) (lf 3490145)) (node (lf 86871888846986) (lf 68723839311925) (lf 66527500755017) (lf 100065759117336))) (node (node (node (lf 10134610055) (lf 113261375242286) (lf 10134610055) (lf 10134610055)) (lf 3825541159) (lf 5436448781) (lf 1693419988130267192)) (node (node (lf 113810124955787) (lf 1015875) (lf 113810124955787) (lf 113810124955787)) (lf 106114751783085) (lf 1744981) (lf 3162419)) (node (lf 10256632912558071889926) (lf 66524279136309) (lf 68725718605909) (lf 3162479)) (node (lf 10671595673) (lf 12953559217) (lf 15906660523) (lf 10940022812))) (node (node (node (lf 900812294652559497) (lf 123157516910646) (lf 900812294652559497) (lf 900812294652559497)) (lf 10994466657705893576714) (lf 5302181903) (lf 3219847)) (node (node (lf 10035389090457605750792) (lf 933978) (lf 10035389090457605750792) (lf 10035389090457605750792)) (lf 8855301943827363070096) (lf 14832803989) (lf 3350935)) (node (lf 12282159239) (lf 106115288719513) (lf 193520556802128) (lf 3424633)) (node (lf 12953264273) (lf 1679561) (lf 1080994217999302828) (lf 10940039198))) (node (node (node (lf 13624270987) (lf 15435874362) (lf 13624270987) (lf 13624270987)) (lf 12685025453) (lf 53331750412305) (lf 3178773)) (node (node (lf 3422740499) (lf 16643981413) (lf 3422740499) (lf 3422740499)) (lf 3825639475) (lf 66526963769417) (lf 3342667)) (node (lf 1269787) (lf 9150449853405299277976) (lf 2007269) (lf 95667175669776)) (node (lf 1859747) (lf 1646665) (lf 132507057856689) (lf 10604216350)))) (node (node (node (node (lf 1335443) (lf 16107462768) (lf 1335443) (lf 1335443)) (lf 100617059377319) (lf 50033081278475) (lf 68727329415221)) (node (node (lf 43433863553039) (lf 1597530) (lf 43433863553039) (lf 43433863553039)) (lf 96768768655502) (lf 132506252353681) (lf 3195173)) (node (lf 99516339658901) (lf 1396146674501730326) (lf 136903761928345) (lf 3195235)) (node (lf 10478020865789331144716) (lf 106115557073053) (lf 136905372803303) (lf 13087473688))) (node (node (node (lf 13355901063) (lf 15369355310) (lf 13355901063) (lf 13355901063)) (lf 3825541129) (lf 14832738507) (lf 136905574121688)) (node (node (lf 113811198697607) (lf 13825253454) (lf 113811198697607) (lf 113811198697607)) (lf 97318524493969) (lf 6241853525) (lf 3326259)) (node (lf 87421443301511) (lf 66524279136297) (lf 68725987057741) (lf 3342703)) (node (lf 10671562897) (lf 614467) (lf 1859787) (lf 105563585773596))) (node (node (node (lf 2885787659) (lf 131953610063926) (lf 2885787659) (lf 2885787659)) (lf 783720904639398026) (lf 114912858267791) (lf 3326211)) (node (node (lf 11879456911) (lf 15369764960) (lf 11879456911) (lf 11879456911)) (lf 63225878454323) (lf 14564352151) (lf 3473729)) (node (lf 48932092846103) (lf 136901614297241) (lf 15101272273) (lf 3187075)) (node (lf 864778000343957648) (lf 1876173) (lf 843855) (lf 105563719991326))) (node (node (node (lf 15944059559947) (lf 1015866) (lf 15944059559947) (lf 15944059559947)) (lf 15906218125) (lf 62128917192721) (lf 3211543)) (node (node (lf 10134659219) (lf 131956831289446) (lf 10134659219) (lf 10134659219)) (lf 3825639445) (lf 12691900403601361141784) (lf 3293523)) (node (lf 50029725442067) (lf 1414163272302936090) (lf 7047274535) (lf 113259361976336)) (node (lf 1384611) (lf 5436416009) (lf 132506990739632) (lf 12215148598)))) (node (node (node (node (lf 1006706695) (lf 16644333688) (lf 1006706695) (lf 1006706695)) (lf 127005875364007) (lf 927853687049044106) (lf 112434676543674628493180980)) (node (node (lf 81605370723237347941498886) (lf 15435874371) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (lf 35737416622121) (lf 8855446076609906933904) (lf 3326245)) (node (lf 1237015) (lf 100617327796375) (lf 1558296054712647706) (lf 3178857)) (node (lf 1302559) (lf 1581121) (lf 136904835915945) (lf 10201374744))) (node (node (node (lf 22541666230281) (lf 136351119769646) (lf 22541666230281) (lf 22541666230281)) (lf 11342766217) (lf 14027432077) (lf 68727329235005)) (node (node (lf 7600842263877932630150) (lf 13825359950) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 132503030849681) (lf 7852433429) (lf 3424567)) (node (lf 10268893319) (lf 35737953443865) (lf 123709890863261) (lf 3424627)) (node (lf 15100797073) (lf 1663171) (lf 129757540335786) (lf 10469720092))) (node (node (node (lf 5033287691) (lf 12885426234) (lf 5033287691) (lf 5033287691)) (lf 7315234859) (lf 114363102445710) (lf 3547567)) (node (node (lf 114910844559497) (lf 136354475212896) (lf 114910844559497) (lf 114910844559497)) (lf 63225878437907) (lf 118761350283414) (lf 3178821)) (node (lf 10330573028832560988168) (lf 106115288604825) (lf 1035953273856082082) (lf 3416479)) (node (lf 1008911880117485712) (lf 13893181639) (lf 1974385) (lf 10603937822))) (node (node (node (lf 95117487743115) (lf 12885639232) (lf 95117487743115) (lf 95117487743115)) (lf 26941189316623) (lf 132505178595533) (lf 3522841)) (node (node (lf 12013723795) (lf 16107061360) (lf 12013723795) (lf 12013723795)) (lf 12685058227) (lf 15101272265) (lf 3440987)) (node (lf 50029859659795) (lf 35738222026797) (lf 128108608643239) (lf 131951059927056)) (node (lf 1482921) (lf 14027399367) (lf 1085497268139327664) (lf 12886237248))))) (node (node (node (node (node (lf 1138823) (lf 737315) (lf 1138823) (lf 1138823)) (lf 1026919682631073954) (lf 15638077641) (lf 1666395641519685682)) (node (node (lf 1171471) (lf 131954281152576) (lf 1171471) (lf 1171471)) (lf 3154436111) (lf 132506252353743) (lf 3359007)) (node (node (lf 1220629) (lf 16644014200) (lf 1220629) (lf 1220629)) (lf 16443187381) (lf 16711884953) (lf 3375457)) (node (lf 87421711769747) (lf 33539064438813) (lf 127558852591782) (lf 86871619387416))) (node (node (node (lf 2617434119) (lf 105564793733166) (lf 2617434119) (lf 2617434119)) (lf 8486322021408760414342) (lf 5167996941) (lf 2039929)) (node (node (lf 113810124972175) (lf 1597554) (lf 113810124972175) (lf 113810124972175)) (lf 35737416572945) (lf 12470512450370236071954) (lf 3326251)) (node (lf 30238247673863) (lf 1515577) (lf 53332555817037) (lf 3244397)) (node (lf 1288046537603203086) (lf 175926222979120) (lf 9150666052578913616040) (lf 136349643374616))) (node (node (node (lf 756688309946753158) (lf 13087719478) (lf 756688309946753158) (lf 756688309946753158)) (lf 15637749897) (lf 5436465227) (lf 3162371)) (node (node (lf 44533509398541) (lf 1876058) (lf 44533509398541) (lf 44533509398541)) (lf 132504104607889) (lf 16443449557) (lf 3440955)) (node (lf 100615985488007) (lf 101717107974297) (lf 1843297) (lf 3252619)) (node (lf 12953297041) (lf 1646787) (lf 16175177901) (lf 136349911810076))) (node (node (node (lf 13624254603) (lf 15033172026) (lf 13624254603) (lf 13624254603)) (lf 11879686315) (lf 53331750412361) (lf 3244303)) (node (node (lf 1812111379) (lf 16108003440) (lf 1812111379) (lf 1812111379)) (lf 819754100241744018) (lf 66526963769429) (lf 3342661)) (node (lf 14563877001) (lf 9150449853405433594008) (lf 1876195) (lf 83572547584016)) (node (lf 1368227) (lf 127007486173319) (lf 7584161841) (lf 131951999451166)))) (node (node (node (node (lf 1204363) (lf 15435874339) (lf 1204363) (lf 1204363)) (lf 30239724199943) (lf 8560262142083443769480) (lf 66528306159701)) (node (node (lf 43431850270727) (lf 13825065027) (lf 43431850270727) (lf 43431850270727)) (lf 96218744414351) (lf 132505178579089) (lf 3490079)) (node (lf 10182981059645553156114) (lf 31339772796951) (lf 136904298930377) (lf 3514795)) (node (lf 85772310036618) (lf 68723839311917) (lf 66527500754985) (lf 10201022488))) (node (node (node (lf 11208351879) (lf 11677679662) (lf 11208351879) (lf 11208351879)) (lf 7046766631) (lf 7315628109) (lf 1693419988130136120)) (node (node (lf 113811198697611) (lf 1597564) (lf 113811198697611) (lf 113811198697611)) (lf 97318524526737) (lf 5973385299) (lf 3227955)) (node (lf 87421443301523) (lf 35737953558569) (lf 68725718605901) (lf 3211631)) (node (lf 10671595665) (lf 12953526449) (lf 1941707) (lf 95667980976156))) (node (node (node (lf 1138699) (lf 12214640694) (lf 1138699) (lf 1138699)) (lf 11745468587) (lf 12322785372643846045710) (lf 3227907)) (node (node (lf 10035389090457605734408) (lf 16643981402) (lf 10035389090457605734408) (lf 10035389090457605734408)) (lf 1466419) (lf 16443416725) (lf 3375425)) (node (lf 6715326495144419672198) (lf 136902151184567) (lf 193520556769360) (lf 3449251)) (node (lf 15100747921) (lf 1745097) (lf 925799) (lf 95668115193886))) (node (node (node (lf 11476885643) (lf 16107044922) (lf 11476885643) (lf 11476885643)) (lf 11879686285) (lf 62127843434513) (lf 3227925)) (node (node (lf 5570224147) (lf 16644874360) (lf 5570224147) (lf 5570224147)) (lf 4094074931) (lf 53332287234073) (lf 3359055)) (node (lf 32437673631771) (lf 33539064487979) (lf 1892455) (lf 100065222246416)) (node (lf 368681) (lf 4899528713) (lf 132507057660081) (lf 11677319203)))) (node (node (node (node (lf 1597587) (lf 933923) (lf 1597587) (lf 1597587)) (lf 127005338443943) (lf 12175202411205714526218) (lf 68727597867093)) (node (node (lf 43432789794827) (lf 15033172035) (lf 43432789794827) (lf 43432789794827)) (lf 96218677297294) (lf 8265082710607389065360) (lf 3227941)) (node (lf 117110136316053) (lf 1396146124410372118) (lf 9150593986187708924056) (lf 3309923)) (node (lf 10478164998020038606868) (lf 105565801316508) (lf 132506789404873) (lf 113259898847256))) (node (node (node (lf 13356032135) (lf 126455514972206) (lf 13356032135) (lf 13356032135)) (lf 7046897705) (lf 15906480331) (lf 136905574121656)) (node (node (lf 113811198828687) (lf 15369617486) (lf 113811198828687) (lf 113811198828687)) (lf 132503030849705) (lf 5973385237) (lf 3391797)) (node (lf 100615985504407) (lf 66524279136281) (lf 68725987057693) (lf 3482023)) (node (lf 12953313433) (lf 680003) (lf 1859755) (lf 10469531676))) (node (node (node (lf 5033271307) (lf 12214747190) (lf 5033271307) (lf 5033271307)) (lf 3288703019) (lf 114363102478534) (lf 3350935)) (node (node (lf 14026940559) (lf 126458870415456) (lf 14026940559) (lf 14026940559)) (lf 32439284424723) (lf 14564253847) (lf 3506497)) (node (lf 10330573011789929414664) (lf 106115288703129) (lf 123709823844560) (lf 3219847)) (node (lf 1008893188419813520) (lf 1876181) (lf 843823) (lf 10603749406))) (node (node (node (lf 24740957921293) (lf 12885450816) (lf 24740957921293) (lf 24740957921293)) (lf 8707709976289488486540) (lf 101553901350691461298487368) (lf 3375385)) (node (node (lf 12013707411) (lf 15435972710) (lf 12013707411) (lf 12013707411)) (lf 7852204085) (lf 15101272277) (lf 3211609)) (node (lf 32437539397643) (lf 1414162721943142426) (lf 6913024039) (lf 9664413712)) (node (lf 1417379) (lf 7047159881) (lf 1085497268139327664) (lf 475171)))) (node (node (node (node (lf 1543577607) (lf 1015843) (lf 1543577607) (lf 1543577607)) (lf 127005338427527) (lf 1679437) (lf 112434676557187076642734132)) (node (node (lf 96216999387275) (lf 15436636262) (lf 96216999387275) (lf 96216999387275)) (lf 35737416622097) (lf 8855446076609772716176) (lf 3162407)) (node (lf 17044108140563) (lf 101167352135846) (lf 1558296054712582170) (lf 3211625)) (node (lf 17044242358287) (lf 35738222010417) (lf 136905372803273) (lf 15369175064))) (node (node (node (lf 40133852274697) (lf 11677958190) (lf 40133852274697) (lf 40133852274697)) (lf 15637749927) (lf 15906611405) (lf 1711436585663037532)) (node (node (lf 7600842271574581174410) (lf 136353267253326) (lf 7600842271574581174410) (lf 7600842271574581174410)) (lf 132504104607917) (lf 14564368595) (lf 3506487)) (node (lf 12282175639) (lf 66524816023593) (lf 123160135106764) (lf 3506547)) (node (lf 15101075615) (lf 1728707) (lf 1941613) (lf 123155772080156))) (node (node (node (lf 2885902347) (lf 548922) (lf 2885902347) (lf 2885902347)) (lf 3288702989) (lf 113813011087502) (lf 3383707)) (node (node (lf 14027202705) (lf 15033401440) (lf 14027202705) (lf 14027202705)) (lf 92484965266054652776169490) (lf 14497235094) (lf 3195205)) (node (lf 10330573028832560971784) (lf 136902151184553) (lf 827491) (lf 3441021)) (node (lf 319523) (lf 127007486189767) (lf 7584194665) (lf 123155906297886))) (node (node (node (lf 112709673787531) (lf 123158187999296) (lf 112709673787531) (lf 112709673787531)) (lf 3288719399) (lf 114912858316945) (lf 3375389)) (node (node (lf 14161207443) (lf 136355548954736) (lf 14161207443) (lf 14161207443)) (lf 12148170901) (lf 16711950553) (lf 3490139)) (node (lf 32437673615371) (lf 35738222026781) (lf 128108608413863) (lf 9664610320)) (node (lf 1876137) (lf 14564270279) (lf 64329148424243) (lf 1335363))))) (node (node (node (node (node (lf 1204359) (lf 1335386) (lf 1204359) (lf 1204359)) (lf 1368103) (lf 14027399305) (lf 1666395090623021106)) (node (node (lf 17043571204107) (lf 12885835840) (lf 17043571204107) (lf 17043571204107)) (lf 97318524510375) (lf 123709085573265) (lf 3408159)) (node (lf 15944596496403) (lf 16443220149) (lf 136904298930389) (lf 3408225)) (node (lf 87421711769739) (lf 68723570860077) (lf 127008761233574) (lf 10939990040))) (node (node (node (lf 9597689991) (lf 11677491246) (lf 9597689991) (lf 9597689991)) (lf 1384489) (lf 6241787981) (lf 66528305946681)) (node (node (lf 113811198713999) (lf 16643981379) (lf 113811198713999) (lf 113811198713999)) (lf 62126769446929) (lf 14295916691) (lf 3211569)) (node (lf 30238650327059) (lf 35737953558581) (lf 68725987057755) (lf 3309933)) (node (lf 10671546511) (lf 106115557171377) (lf 1941731) (lf 10201563160))) (node (node (node (lf 900812294115631238) (lf 113261912113206) (lf 900812294115631238) (lf 900812294115631238)) (lf 1400875) (lf 5436465167) (lf 3187075)) (node (node (lf 10035244958226898321416) (lf 15435874394) (lf 10035244958226898321416) (lf 10035244958226898321416)) (lf 7084346957107568115856) (lf 14564368533) (lf 3506491)) (node (lf 10671546503) (lf 136901614297269) (lf 1585320401323098192) (lf 3375481)) (node (lf 15100780689) (lf 1679555) (lf 15906480301) (lf 10469998620))) (node (node (node (lf 10403045515) (lf 827450) (lf 10403045515) (lf 10403045515)) (lf 12684992683) (lf 44535523123217) (lf 3457297)) (node (node (lf 3422724115) (lf 933989) (lf 3422724115) (lf 3422724115)) (lf 98968060313746) (lf 53332287332377) (lf 3457353)) (node (lf 14564139161) (lf 9150418326558640242840) (lf 1908965) (lf 85771570872336)) (node (lf 1400995) (lf 15503777927) (lf 7583965233) (lf 10604134430)))) (node (node (node (node (lf 1335435) (lf 15436374118) (lf 1335435) (lf 1335435)) (lf 56628540137479) (lf 1663051) (lf 66528306159669)) (node (node (lf 25840603766799) (lf 13826023502) (lf 25840603766799) (lf 25840603766799)) (lf 96768768688294) (lf 132506252353737) (lf 3522847)) (node (lf 99516071190675) (lf 1396146674501828646) (lf 123709622395033) (lf 3539297)) (node (lf 86871821664394) (lf 68723839311901) (lf 66527500509225) (lf 105563317338136))) (node (node (node (lf 13355835527) (lf 123156980039726) (lf 13355835527) (lf 13355835527)) (lf 3825606697) (lf 7315496973) (lf 1693419987324829752)) (node (node (lf 96217938911367) (lf 13825163342) (lf 96217938911367) (lf 96217938911367)) (lf 132503030849709) (lf 6241820755) (lf 3277107)) (node (lf 100615582834835) (lf 35737953558553) (lf 68725718605853) (lf 3244399)) (node (lf 12953313437) (lf 106115490054320) (lf 1941675) (lf 100066027552796))) (node (node (node (lf 1006739467) (lf 15369420854) (lf 1006739467) (lf 1006739467)) (lf 11611234443) (lf 114912858300615) (lf 3260675)) (node (node (lf 9731956873) (lf 1015898) (lf 9731956873) (lf 9731956873)) (lf 32439284441139) (lf 9003002018649834406036) (lf 3408193)) (node (lf 1253401) (lf 101717107875993) (lf 1585320401323098192) (lf 3506553)) (node (lf 15101075609) (lf 1876169) (lf 925775) (lf 100066161770526))) (node (node (node (lf 13624369291) (lf 933946) (lf 13624369291) (lf 13624369291)) (lf 15906250925) (lf 53331750395921) (lf 3277077)) (node (node (lf 3422773267) (lf 1015909) (lf 3422773267) (lf 3422773267)) (lf 7852171315) (lf 66526963769369) (lf 3244369)) (node (lf 50029859676187) (lf 1414163272303001642) (lf 7047274595) (lf 9664151568)) (node (lf 434217) (lf 5973352521) (lf 132506789224625) (lf 11678277678)))) (node (node (node (node (lf 873787397950750854) (lf 1335410) (lf 873787397950750854) (lf 873787397950750854)) (lf 127005875314855) (lf 13893214411) (lf 68727597867061)) (node (node (lf 43432789794823) (lf 15033983072) (lf 43432789794823) (lf 43432789794823)) (lf 1450033) (lf 8855378520966094717072) (lf 3260709)) (node (lf 954862087250813074) (lf 101717107957911) (lf 50033349713947) (lf 3342691)) (node (lf 10478164998020038606860) (lf 105565801250972) (lf 132506789404841) (lf 10201284632))) (node (node (node (lf 7305658333200028598407) (lf 131953073193006) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 11879653543) (lf 14832771277) (lf 136905573990584)) (node (node (lf 6420178585566483398790) (lf 126457662455886) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 106114751783057) (lf 7852499029) (lf 3359031)) (node (lf 10671562903) (lf 35737953542169) (lf 105180088500219139439820828) (lf 3359091)) (node (lf 15100797081) (lf 811075) (lf 15235375275) (lf 13087506460))) (node (node (node (lf 1812062219) (lf 136351656640566) (lf 1812062219) (lf 1812062219)) (lf 4094009387) (lf 936862535504150670) (lf 3449251)) (node (node (lf 14026940557) (lf 131956428636256) (lf 14026940557) (lf 14026940557)) (lf 63225878470707) (lf 14161600663) (lf 3522881)) (node (lf 10330573028832560988180) (lf 136902151184565) (lf 1859683) (lf 3375485)) (node (lf 1008911880251736208) (lf 1026937276964864194) (lf 647215) (lf 13087522846))) (node (node (node (lf 42333143965709) (lf 13087801408) (lf 42333143965709) (lf 42333143965709)) (lf 1433647) (lf 101553901283135817486237712) (lf 3424537)) (node (node (lf 14161191059) (lf 136354877866086) (lf 14161191059) (lf 14161191059)) (lf 93091568025198314593337364) (lf 16711885013) (lf 3359067)) (node (lf 50031738724379) (lf 1548349) (lf 13208337187768711561254) (lf 123154966773776)) (node (lf 1482915) (lf 7047028745) (lf 132506990543024) (lf 1335354)))) (node (node (node (node (lf 2617319431) (lf 1335420) (lf 2617319431) (lf 2617319431)) (lf 127005875298439) (lf 5436448843) (lf 136905641074869)) (node (node (lf 113809185431691) (lf 16107044931) (lf 113809185431691) (lf 113809185431691)) (lf 62126769446959) (lf 1728595) (lf 3309863)) (node (lf 30238247673875) (lf 101167352135830) (lf 1558295504352788506) (lf 3309929)) (node (lf 157232243359766) (lf 1441187618913452080) (lf 136905372803241) (lf 126454038577176))) (node (node (node (lf 40134926082057) (lf 12214288438) (lf 40134926082057) (lf 40134926082057)) (lf 12416589993) (lf 15906480269) (lf 1711436585663037500)) (node (node (lf 7600842271574581174406) (lf 13825441870) (lf 7600842271574581174406) (lf 7600842271574581174406)) (lf 132503030833297) (lf 14832804051) (lf 3522871)) (node (lf 100615985488019) (lf 66524816023577) (lf 123160135106716) (lf 3539315)) (node (lf 10537345169) (lf 1859779) (lf 68726792233005) (lf 126454307012636))) (node (node (node (lf 5033517067) (lf 1597498) (lf 5033517067) (lf 5033517067)) (lf 7315267629) (lf 1712209) (lf 3211529)) (node (node (lf 7674638247921714299016) (lf 15435874405) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 92487031301390908245950482) (lf 14497136790) (lf 3227973)) (node (lf 12416393367) (lf 136902151184537) (lf 860261) (lf 3506557)) (node (lf 352291) (lf 15503794375) (lf 7584194641) (lf 10604027934))) (node (node (node (lf 95118293049483) (lf 12885729344) (lf 95118293049483) (lf 95118293049483)) (lf 3288719375) (lf 123709085573321) (lf 3391773)) (node (node (lf 12013756563) (lf 16107143280) (lf 12013756563) (lf 12013756563)) (lf 16443154611) (lf 15101272217) (lf 3539291)) (node (lf 50029859659787) (lf 68723839311931) (lf 127008828350631) (lf 136349106503696)) (node (lf 1482925) (lf 15638012103) (lf 63228563054643) (lf 1597603))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xa8615082a71049 0xa843b5829f0ee1 0x17342e788b68543 0x20d40538778920f) (w 0xf5a484c5cd0ba2 0xfec22c490b8806 0x174441a490d88ba 0x175441b490f91e6)) (q (w 0x1c62487c90f0b9a 0x1d8c34247198ec6 0x67c489c6cd1223 0x245e277879e922b) (w 0x1e8248cc7630d99 0x246e47e88d709de 0x2da48ec181033d 0x11f422c491f80d2))) (q (q (w 0x196c36b4921814e 0x2352491c3a50daf 0x1b5248bc8f7122e 0x249634683a50cb2) (w 0x1b44493c74d0e95 0x24ae1d2862b1253 0x1452496c18110c9 0x140c1eb492f8806)) (q (w 0x1d2c3a687088a07 0x18b4499c54d1263 0x231c0c0886a926b 0x24e64888704926f) (w 0x1d8c3a3493b8346 0x1b063b186c0927b 0x11cc3bc493f8e0a 0x11cc3b4494191e6)))) (q (q (q (w 0x1c0c34c49438fca 0xf0c4a2c1f10dc6 0x18b449483a4928f 0x252e11c831e9293) (w 0xc7a49ec93d0d6d 0x8f42d2494d864a 0x2546015845a929f 0x116c4a9c4311215)) (q (w 0x11f424183d692ab 0x1a3e32d868e92af 0x256646485290f81 0xc7a4adc37d0f81) (w 0x4ec26f495d8236 0x25860c081a092bf 0x1aaa4aac95508b9 0xb7c34886ab8ea6))) (q (q (w 0x5240d4496383e2 0x259e198830e92cb 0x25a61ff857d0b45 0x25ae2fc84390be5) (w 0x137a4b6c0290091 0xf5a4b7c3fb0806 0xfec1f4897188f6 0x25d609181a292e7)) (q (w 0x1b32172c2f905c9 0xe841b789778d82 0x12142f8497986fe 0x19b63a2866c92f7) (w 0xf0c38087450dbd 0x86c2c1497d8a6e 0x2606282863892ff 0x260e1d189130345))))) (q (q (q (q (w 0x26163ac875b0e0d 0x1bd427949878a96 0x2d442344f38c96 0x2a400b464b9042) (w 0x1bd641088450fe6 0x1c2a32ec65d0ead 0x262636a870b8e1a 0x195c35d498b8a96)) (q (w 0x1a124c6c3130d77 0x24e42a5465d8cba 0x1d643ad86ce8d0b 0x1bda4c8c3a3131f) (w 0x265638289938ec6 0x1b0a4cbc6590d8d 0x266634386c38eb6 0x5a4cbc9970df9))) (q (q (w 0x1d5a403c893100e 0x262c1d1499b9326 0x207c4568016933b 0x21dc3fd8016933f) (w 0x202c44b80168ff7 0x217c3fb80169017 0x26860c281870fef 0x140a4d1c3e108a9)) (q (w 0x26241d1450389f2 0x22c405a882e934b 0x62c0068188934f 0x62e23c83d68313) (w 0x18b235bc7630d6d 0x1adc36649a99252 0x1af24d6c3131357 0x1aec34449af8cb2)))) (q (q (q (w 0x1a344d783149363 0x21143f98016935f 0x26ce10d83228fe7 0x1a323acc75b0eb1) (w 0x141431b46598cb2 0x21f419888da8d1b 0xaac10249b59096 0x26e605a8290936f)) (q (w 0x8124ddc6db0785 0x1f6240fc8f1103e 0x16424dec7e50b9e 0x21e24dfc5d10baa) (w 0x270e44289c18b9e 0x19560f886550d35 0xbce1e182f31289 0xc8a34dc2b1136d))) (q (q (w 0x6a24a2c1e503d2 0xef427049b78152 0x2d40d449c58772 0x272615c83ae938f) (w 0x1e524e5c6c30d71 0x1bb24e6c789016a 0x1d6c37c46ed8ec6 0x27461f0845a939f)) (q (w 0x274e10a85970b09 0x275641a8593106d 0x1b724ebc3250c6d 0xc72279c3c309e6) (w 0x2da4ecc1e503d2 0x276e22d845500d6 0x22824eec2fb0639 0x1a6a4efc89d0b9a)))))) (q (q (q (q (q (w 0x1a6e4ec821b13ba 0xa524ecc21b0b09 0x174c3ec49dd8436 0xdf43e349e18fc6) (w 0xdf43df49e386fe 0xdf443749e590d6 0xe3c41e49e78f86 0x175c43c49e98f5a)) (q (w 0x161a4f6c82513d7 0xa3a4f7c3b9077e 0x121415785f704d2 0x27ce49281a293e3) (w 0x27d64f085931379 0x1fbe3f78829002d 0x25164e28945002d 0x200e4478803002d))) (q (q (w 0x25aa08cc2fd0231 0x171c2dd49f7855e 0x17c22e3c417049a 0x27e61eb89730b92) (w 0x13e44fdc4a709b9 0x88e0f2822293fb 0x17dc2f984050b45 0x280617f82e693ff)) (q (w 0x280e10982b10525 0x21ac3f1816d0f7d 0x159c2b58634940b 0x100c20485f8940f) (w 0x100c218849c9413 0x2302505c45b08ba 0x28363de88dd0a5e 0x283e2b484390b95)))) (q (q (q (w 0x28461e683d10939 0xd92509c3e508b5 0xe921b2c36903f6 0x1d3439d4369853a) (w 0x1cde3b187368e77 0xe8250ac23f058d 0x263c3204a17931e 0x153e498854e9433)) (q (w 0x1d2c32086570eb9 0x1d2e3ac87488caf 0xdc250dc2b90be5 0x191250ec3a112ee) (w 0xc3488a1f8ea6 0x18343164a2183e2 0x2896277862c9447 0x1ce2513c60b0fd1))) (q (q (w 0x289c3f547398eb6 0x191c3228002944f 0x191e019845a8c8b 0x1e92514c60b0c09) (w 0xdca515c32f0662 0xe641d74a2d92ee 0x7e40fd8a2f8586 0x208419888249463)) (q (w 0x28d6197883e9467 0x1b2251bc48107ad 0xcd4512465b8cb6 0x153e277854f0d93) (w 0x156e0f585650ab5 0x18f2512c6c10ead 0x106422e4a398a6a 0x28f60a3880a9477))))) (q (q (q (q (w 0x17cc2fb84050929 0x290619883a4947f 0xa52521c9310c5d 0xc3a522c207048e) (w 0xcc43e949cb9396 0x292616b8606948f 0x26ae1d089ab0621 0x292e133826b0521)) (q (w 0xdc2526c2370521 0x16f42f84a4f85ae 0x1ba63a986e894a3 0x1552529c60b117d) (w 0x2d43f74a55890a 0xa743bd4a578162 0x9dc14f8a59906e 0x29661508a5894b7))) (q (q (w 0x222252ec2cd063d 0xc40d44a5f866a 0x13d41eb4a618162 0x298e27084dd07b6) (w 0x299627d83db09bd 0x12fc2aa844f09bd 0x299453183d7097a 0x252e4a5822294cf)) (q (w 0x1eca534c3e108b9 0xd42704a6b8712 0x130c1eb4a6d8062 0x29c605a845894df) (w 0x137a539c3db08a9 0xb2a53ac031006a 0x9042d14a7783fe 0xf5a53cc5f10bee)))) (q (q (q (w 0x210253dc4f509f6 0x29f619283350642 0x17da53fc3e309c1 0x14341eb4a81890a) (w 0x2a160fc836a9507 0x188a543c4bf07ad 0x2a263198639060a 0x18cc31b82430b41)) (q (w 0x2a3612882949517 0x11720c5c47f0315 0x121422a4a8f816a 0x252e4a583229523) (w 0x1e1e3c98787002d 0x1b6a549c7570c85 0x1b6e1e18003143e 0x287e16782d51441))) (q (q (w 0xf5a0f9c1f3002d 0x15ac5444a95891e 0xc9418e4a978c66 0x26964d285489533) (w 0x14fe29f83d10a81 0x257a2a0c4730a99 0x24e42a4495f8a06 0x156a54ec19f1537)) (q (w 0xb8c18f457f8afe 0x2a863ad8686953f 0xdfc1b889990341 0x104420986da9547) (w 0x2a9627e84dc8823 0x2a9e18889b10345 0xe82554c38f0741 0x71c24b49a99352))))))) (q (q (q (q (q (q (w 0x2aae1e883cd0aaa 0x133e26b84d5099d 0x17e2556c2c30be5 0xdfc42c4aaf8b26) (w 0x2a8655086f89563 0x2ace0c0851d123a 0x1426287850907ad 0x2ad614b85890bf1)) (q (w 0x2ade19f83a50c5e 0x2a52541c5071505 0x10e42dd4a958916 0x2ae6201895307ae) (w 0x68455dc9390a99 0x2afe048846b157b 0x1382560c16d033d 0x149c28e4ac387c2))) (q (q (w 0x29365268294958b 0x2b1e22d802d13b5 0x2b26037806708b1 0x2b2e28d89950a91) (w 0x1bf4300870d0e79 0x194c36586ea959b 0x116a567c003082a 0x173c41b4ad1814a)) (q (w 0x2b562e9883495a7 0x67a56bc9b10621 0x165c2c14ad99576 0x11942a64adb842e) (w 0x45608a816895bb 0x1e22372c6e50785 0x263c3214adf827a 0x2b8e1bf83a115c3)))) (q (q (q (w 0x18f2572c45f0a95 0xdfc4114ae7930a 0x1c3c36b8aa895d3 0x2bb60d7882495d7) (w 0x137235fc6d90d7d 0x1152577c4d90066 0xc943154af188be 0x2bd61c4837095e7)) (q (w 0x136257bc03308b9 0x68257ccaef07d2 0x155257dc54b1272 0x138c2aa4afd89fa) (w 0x2c0627184dc95ff 0xc7418f80310445 0x2c164ca854a9607 0x2c1e21e84390aa9))) (q (q (w 0xc7a584c23f0641 0x8e431c4b0b81fa 0x160a586c59b0b06 0x1b7c1e14b0f842e) (w 0x2c462e7882a8dbf 0x161a1f2c3e50b0d 0x18ca4a7c581129e 0x27a44124b138b26)) (q (w 0x2c5e11e85a0962b 0x147258cc6090c81 0x4f428a4b1b8302 0xf0a58ec4d909c2) (w 0x24c431446e38dc6 0x2c8627e8af8963f 0x1bda37ec70d0df9 0x29424e49199232))))) (q (q (q (q (w 0x2bae57585489647 0x2094519833f15bd 0x2b7e49483a09467 0x17ca592c377075d) (w 0xf8426c4b278b12 0x2cae51286409653 0x1f32596c5930be1 0x7443b54b2f8352)) (q (w 0x6844f48091104a 0x1d6c3ab86870c82 0x146c37b86f90ec6 0x1bde41e87ad02de) (w 0x18da37cc0910341 0xefc2ad4763869a 0x8ee11d896c8ab7 0x15fa07ac0f50231))) (q (q (w 0x7a417341198772 0x8860f2822085cf 0x12a22bfc56b0c45 0x79c12944a9877a) (w 0x106e1dd841a84a7 0x25a2112c1e50449 0xee41f446238ace 0x18862b5862087d3)) (q (w 0x254a484c909120d 0x159c2d049538776 0x16962b385a48b43 0x168a2e5c5690b95) (w 0x7a417245a38ace 0x25a60f48a0085cb 0x295a4b6c39b14b1 0x77c1254a018156)))) (q (q (q (w 0x16462af85908497 0x105230dc5630c35 0x158c30e44158766 0x18662b186188c3b) (w 0xb7a170c1e105c1 0x78416e42df83c2 0x17062b085c085bb 0x842252c3b50949)) (q (w 0x78c2ac421183ba 0x26fe2af89be8ab3 0x2a324fec13113f9 0xee44b94a578152) (w 0x258e0f0896292e7 0x29f21d3c3a70d35 0x14e4555469b867e 0x29f61d98ace94b3))) (q (q (w 0x1042531c9c514c5 0x271453344118766 0x27e610089f894cf 0xa328c6510005) (w 0x192400146538ca6 0x193632680028c93 0x182001c64f0005 0x1a440f840618cc2)) (q (w 0x198634981f08c9f 0x7c2348c69503e1 0x1a640f846938d2e 0xbde35a82f683e3) (w 0xf0a34ac6dd0785 0x1b9c1fc43c38dc2 0x1a5e39785d887f3 0x176234cc72d0bb1)))))) (q (q (q (q (q (w 0x1cac2ec46b58e66 0x19fe3ad867e8bb3 0xbda030c75b00c1 0x1d3433b42f78eb6) (w 0x199e39a86668cef 0x19e21fcc73507f1 0x1c3434046798e1a 0x19a636c86688d03)) (q (w 0x1a0a33dc6d90cf5 0x1d4c38846838db2 0x1a763a9869c8db3 0x1c4a2ecc7530bb1) (w 0x1d5432446dd8eaa 0x19863aa86608c93 0x1ab234ac7550d29 0x1d1432646ad8e8a))) (q (q (w 0x1a463a286908c9b 0xa36fc7450dbd 0x1cc434940038e62 0xf0e39883c28d27) (w 0x1bca370c7030de1 0x1c0c32846e78e06 0x1b8e38186e28ca3 0x19c2331c6cb0cc5)) (q (w 0x1b2c35246718d96 0x1ace36586b28d4b 0x5a329c6cb0ca5 0x7dc00b41e583ca) (w 0x7ae0f5801683ef 0x5a0f3c1e7002d 0x7d400b41e983d2 0x1b2e3fe801683eb)))) (q (q (q (w 0x5a378c7cb002d 0x205c00b46f3901e 0x1c3640980168e07 0x5a388c7ab002d) (w 0x2410240179036 0x3e00782048013 0x812009c0130409 0xedc2ac42058ffe)) (q (w 0x8f431145598aba 0x7ae1df81ea8abb 0x812311c3b10d95 0x1f5c37842059132) (w 0x1bc644e86f28d97 0x1c32379c8a50e05 0x1edc38847039142 0x5e45480168e1b))) (q (q (w 0xdc2388c3b913f1 0x5dc57a47138d86 0x1cb60a488208e57 0x7a2172c31705c9) (w 0xe8218bc00f0012 0xcfc554472f86fa 0x1cce21e85f68e63 0x251a39ac33f0749)) (q (w 0x1ac23a2c58b0b1a 0x129616f84a50dce 0x1b9e00380fd1295 0x1ac23a6caa10341) (w 0x1c4c34346b18ca2 0x1d4e1c686548e27 0x5dc321899b0a39 0x1f323aac3890a5e))))) (q (q (q (q (w 0x127c561472d8e5a 0x1eae57083a28eb7 0x18ba3e5c6530e2d 0x16243fec3a51252) (w 0x1ffe2fb85f1052e 0x3c00980090fdd 0x204e34781a2901f 0x253240bc0070319)) (q (w 0xa5c3d5481b859a 0x164c2f885f90b7a 0x22661928b248f57 0x251e0a1814b0fdd) (w 0x13824fcc2370639 0x128c2084aab87ce 0x2bd628d851d159f 0x203a592c99b0a35))) (q (q (w 0x2cc6419835706ba 0x2cce32185bd0bed 0xe240bb8b250c81 0x2cde5948b10966b) (w 0x208a59cc837121e 0x2ce259dc6410712 0x20cc1eb84bf0986 0x69c3e64b399052)) (q (w 0x16b44118459123a 0x16f431e87610d1e 0x298c242811b14f2 0x12fc261852115f2) (w 0x20e441d860b105a 0x20a441983d7107a 0x6943964b399672 0x1474395844905ae)))) (q (q (q (w 0x1d5c347865b1326 0xe240bb86410ec2 0x1cb608d860b1046 0x2ce459484dd1056) (w 0x1eb425f84c30a42 0x20e441d882d0a72 0x20a441983d7107a 0xd3455488249673)) (q (w 0x196c39582d71042 0x5dc28d86ff0dae 0x146a59ec3251046 0x2cfe320872b0bfa) (w 0x20cc41b8b371515 0xeb42e285f6966f 0x17f43204b419662 0x1b3c36087590e56))) (q (q (w 0x2d0441283a10d9a 0xc944118b3d0712 0x2cdc5898b21090a 0x1eb441e84bf0a42) (w 0x18dc41c882d0a72 0xf5c26184c91672 0x20da59bc8291066 0x26443204b119622)) (q (w 0x2646305852f071e 0x73436b87310f11 0x264432082a10ec2 0x182c412852f071e) (w 0x2ce608d84de8e63 0x257259ec02d03c9 0x195c316495d859a 0x182c297838f0caf)))))))) (q (q (q (q (q (q (q (w 0x1c7e371871e9683 0x2d0e2e086e30e4d 0x1c742c84b4584c2 0xe2c5a4c661168f) (w 0xe8431582a3054a 0x2d2e3668747074a 0x4740bf87cb0ab1 0x68c0d086010242)) (q (w 0x174c5a589110e6e 0x1f2e305833f0122 0x27a4554852f1431 0x1f2c3e681b10f5a) (w 0x1fb441388310c16 0x1ac3f747cb867e 0x286639887ac93d3 0x1cb25a0cb411079))) (q (q (w 0x1eb4396c83d0a5e 0x20f25a6c1c91697 0x244436683a115d2 0x6044114ae9833e) (w 0x2d2a574c7cd15d2 0x20945198ae90362 0x20ac26e811b169a 0x2954594890e9467)) (q (w 0x14bc41e4a339466 0x68434389cf0a36 0x1eb43e6809102de 0x7440e481bd0ed6) (w 0x2cdc41d8a33093e 0x2862574c82b1072 0x16ea50cc83714b2 0x91c20785570b7a)))) (q (q (q (w 0xdcc28f86010c7e 0x1b0c4e787390eb2 0x124c3b586f90d0e 0x182c0c0837f1432) (w 0x2094415883d1046 0x1f2c41e4a198f9a 0xcfc2ed8b4109e2 0x1eb43c4876b092e)) (q (w 0x28640d881b70376 0x15544158ae9104a 0x2cdc41d8a33093e 0x20e4414883307ae) (w 0x14bc5928b3a892f 0x1f340b7883d0c16 0x1f2e0e481bd0f5a 0x47450cc42314f9))) (q (q (w 0x147c31f80870116 0x264c3ac81a1123a 0x1b3436787891222 0xdfc3d683a30386) (w 0x208c30587310302 0x1f3441287ed107a 0x121c150876b0886 0x296652a88370aaa)) (q (w 0x6c43d687311079 0x295441b87cb14b2 0x20ec519849f092e 0x125e4168b371072) (w 0x26a2398c52f1669 0x125a3e5c33f06fe 0x20a441983d709ea 0x28ce24f84dc892f))))) (q (q (q (q (w 0x2cc41d685c50be5 0x1f340c086f894b3 0x190429787ad0362 0x1b3436789110eb2) (w 0x2964412837f0742 0x164c3048639064a 0x20ac4118ad51626 0x155458884930ed6)) (q (w 0x20cc1eb8507166e 0x18da52cc4971052 0x2c461928ae98c12 0x1caa52cca591079) (w 0x48c16b819f1332 0x13045944b2582de 0x20841a68637166b 0x1e243d687cd164a))) (q (q (w 0x141c0e781c9037a 0x14bc0bb8b3e964b 0x2ce61f08b389677 0x1eb40d887cd123a) (w 0x1b044c987591676 0xe8c36686cf1222 0x2c9441282a106fe 0x208c41b8507121e)) (q (w 0x296452a883d090e 0x141c59b85551072 0x125c414883307ae 0xd3431c4497905a) (w 0x5bc297851a94b3 0x1b9e08186e6964b 0x1eb4305852f0ded 0x18ac0a986288def)))) (q (q (q (w 0x127c39684dc966f 0x20940de87cd0dee 0x17dc3d682971322 0x122c2aa843d0a76) (w 0x125c41e85cf106e 0x20e441d882d1056 0x1cb639d86fa8def 0x138259fcacd0a31)) (q (w 0x16242f84b41805e 0x2d2e37d89270c52 0x1642407c833101d 0x4dc26e4b4d846a) (w 0x2d462ab8606969f 0xe825a9c2bf101d 0x1d6431e4b55867e 0x136407e84a896af))) (q (q (w 0x9842e04b5989be 0x2bd25adc63d0c82 0x170257ac1a10042 0x16542c04b5d8e4a) (w 0x16245284b5f87be 0x2472528c6290c7a 0x2bd6411818115ea 0x1d843ab868f1326)) (q (w 0x127c5a787cd16b6 0x1c9438a8559167e 0x111423086df0dc6 0x138c3f688271062) (w 0x6d458a47158ba6 0x2bd43e64b158356 0x264c3ac8641162a 0x1c3c38287070d1e)))))) (q (q (q (q (q (w 0x20f430587150a96 0x13ac2e787ed1062 0x20ec277878909ca 0x8d434a8b468e2b) (w 0x1464314862d0942 0x1d5c3ae8993124e 0x1b7c250851895eb 0x2d6c2de87251696)) (q (w 0x11942308af50c7a 0x182c2e9845f088a 0x16441e08b5a95eb 0xbc432a87210e52) (w 0x18a43168261046a 0x1d64493863d0c82 0x2bd42a387070e12 0x209c418883d0c16))) (q (q (w 0x173c41b883b0fda 0x180a11ac7150ba6 0x149c41e42f18ab2 0xfec2f84235846a) (w 0x8d441c471587fe 0x18a45a6862c846b 0x2c5634a871d15eb 0x2aaa11ac2351059)) (q (w 0xf0457a4aab8296 0x26142a44af596b6 0x15225a5c641168f 0x2d6a5a6c3a11312) (w 0x5a25b0c6e30e4e 0xffc2c140f581ea 0x1a3c0cf4b638b0e 0xf9c26f4b658236)))) (q (q (q (w 0x2da6342819e96cf 0x3e45b5c0ff063d 0x2dbe2de85fa96db 0x125a5b8c5570c01) (w 0x123e2aa848f0916 0x1e2419f85c30ffd 0x138c2a98a7b09fe 0x20bc4198829091e)) (q (w 0x2d625b9c83b046a 0x2b4a1fdc3cd07f6 0x2d625b9c82516e6 0x2b545bac3cd07be) (w 0x20bc22185510dee 0x18125b9cb73046a 0x249c5284b77893e 0x1a1c3448a518eb2))) (q (q (w 0x20b4297816f0df2 0x6f43b587ad0f9a 0x20e430581d10392 0x125c245883b107a) (w 0x20bc5b986f709c6 0x150a37bc443046a 0xf3427d848f0392 0x20bc5b986f70796)) (q (w 0x18d211acad3046a 0xe8432083250c12 0x1c3c38386d70eb2 0x123e3d5845f0a96) (w 0x1bde34886a10495 0x137a3d5c14716cd 0x164c2474b73828e 0x2de61a683ae891f))))) (q (q (q (q (w 0x190a588cb110c81 0xe245bdc54b130a 0x5043f74b7d8a6a 0x160401a822096ff) (w 0xbe41734b818b06 0x87c5c1c3230642 0x140426f4b85828a 0x2dfc26e4b8787be)) (q (w 0x12f44a94b8995de 0x8fc5a9849492a7 0xf5a5a9c5f30be2 0x13dc1eb4b8b8b3a) (w 0x52c5b34b8d8a02 0x144c28583d6971f 0x2c4c2648a888a17 0x10dc48545138b26))) (q (q (w 0x1674544490b8986 0x170c2f84b91879a 0x2e5611f880e9727 0xc825cbc37f0741) (w 0x4f431c84df0afa 0x2e6e1bf83a29733 0x2aba5cec8250542 0xc1c2bf4b9f88be)) (q (w 0x1714586880e9743 0x187c1e88b530b4e 0x164c5898a890c72 0x110c5ba8ad31066) (w 0xb1a569cad5046a 0xf4424b4b5384ca 0x173c4ea4ba3879a 0x10cc57e49d58ba6)))) (q (q (q (w 0x27545444ba58862 0x2b4c11a8ba31066 0x16840fd857e93ab 0x5dc086815495a7) (w 0x6a441186130236 0x1b943378b5b007a 0x194c00187cd0e52 0x21404680890122)) (q (w 0x173c3f688271062 0x20a44198b8d083a 0x149c27185050f12 0x275411a8839105a) (w 0x14436d408982d6 0x1134064803907da 0x128425180890196 0x209c4188ac50a32))) (q (q (w 0x20cc5c6841d0fda 0x20e428287891052 0x1c3c33d8669046a 0x1d6438289930dda) (w 0x20b429385470e0e 0x2b3a044c9d509c6 0x60459741558942 0x94c411806907db)) (q (w 0x160455c84d504ca 0x184e0b588331052 0x181c30880ef0821 0x184a208c1550c02) (w 0x55428d84110aae 0x11240658039007a 0x19a44c987370112 0x151c3b5870f0e0a))))))) (q (q (q (q (q (q (w 0x17cc22f848d052e 0x1fb441885c30be2 0x2e342e788370b26 0x1e2427b88291066) (w 0x20b429384e30a0a 0x2264ea82351072 0x2692208c57b0641 0x6043e6461386fe)) (q (w 0x226044883c8ed7 0x10423f6c9950a39 0x117c2fc44118c62 0x2b54044882e9573) (w 0x2b3e54a8b928113 0x8d44ea84fd0111 0x8d650b86408113 0x67a4eac37f091d))) (q (q (w 0x17145ca4a178246 0x94a56ac5f10bf2 0x17dc2dd826500d2 0x11642ad890f0b86) (w 0x2cea597c4171346 0x6bc3e64b3b8712 0x2cec5ce89610f5a 0x1d6422e80851046)) (q (w 0x1b5c347865b1326 0x1c3c382870707c2 0x11f42a38837121e 0x105c597845f08f6) (w 0x138c4198829171a 0x2e5641c80891056 0x20b25cec5c307ad 0xf842c04b95972a)))) (q (q (q (w 0x20f45ca882e974f 0x2ea60a089fa972b 0xf5c4b087cd1402 0x115422c83db010a) (w 0x1f325d5c8331052 0x14640c0849f1712 0x103c20c8b89958a 0x1c1434789931756)) (q (w 0x22441585490e1e 0x2244158b2f1046 0x2dfe5bf87cc975b 0x17f420a805f06e9) (w 0x107c4dd8b610dd2 0x2ebe0c08ab30a36 0x2ebc3e681411401 0x20ac41388310236))) (q (q (w 0x28043b548318112 0x137424f84a70a36 0x1c142a583ef1062 0x244436189cf0eb2) (w 0x12ac22c8bab0d0e 0x20ac22a83db07ae 0x173441488330112 0x22441589a3106a)) (q (w 0x251c110476b9046 0x137c22d85870056 0x18da418c3e10b36 0x2cc440789478c3e) (w 0x2e6c4124b31857a 0x2e2437f86d71662 0x167c2fb83d7052e 0x1064418890f1722))))) (q (q (q (q (w 0x1dac20785b30b5a 0x20e441988291046 0x2244158b2f107a 0xaa433086a68ed7) (w 0xf8c4a884de8d4f 0x20f43b58bac9063 0x2ca456a890e8ed7 0x18e4544861f0982)) (q (w 0x20ac419876b0c66 0x27c22e476b8112 0x2b5626083d692a3 0x1fbe050809f0fdd) (w 0x2c162078b050a31 0x2c4c50887ef08ba 0x127c5ac84c1094e 0x117c4178b2907c2))) (q (q (w 0xac500891e9663 0x1464207845d0b76 0x136426f849f094e 0xdbc1bf8aec923f) (w 0x1f340a4882105ae 0x2806123811b123a 0x127c28d816b07d9 0x2cec3d68a0109ba)) (q (w 0x113c22985bb1046 0x196c4c98759123e 0x1c3c38287070d1e 0x117c044882b0a96) (w 0x20ac24485e907db 0x16f45ab444f8112 0x117c2a583ed0e0e 0x113c319860907db)))) (q (q (q (w 0x243c244847b07ae 0x20cc4148b310ab6 0x20ac3b583fb1072 0x20f45ca882f0112) (w 0x26ec374841487f7 0xfee1fd882c889f 0x268c41889e908b5 0x68c5bf46e987c2)) (q (w 0x127c270811b0056 0x1c1434789930a32 0x106404285490e1e 0xf844d1845b081e) (w 0x1dae27180891056 0x3f426f491f905e 0x247c59483e10dd2 0x18f2374c0891056))) (q (q (w 0x247e30586290bba 0x1c243ac8927107a 0x20ec27185470e0e 0x20de22f88371072) (w 0x129c3f785b308b9 0x2dd45ac894f1422 0x20dc4198b2907c2 0x20bc044882b0dd2)) (q (w 0x1ba6487882d07f6 0x1c8c41e860b15e9 0x1d6449385d90e36 0x117c2a387070e12) (w 0x176c04484e30ed6 0x108c5ad471b8ada 0x2cfc39d875d0c7a 0x1c8c36e85590c02)))))) (q (q (q (q (q (w 0x20f430585d90d32 0x1c6c594849f0112 0x20b4044882b0ada 0x1c222ecc5db1072) (w 0x152436ec70714a2 0x20e430584e30e37 0xb34184880e8ed7 0x17cc3018aad057a)) (q (w 0x16242b78325104a 0x18b42de837706fe 0x249c31e86410c52 0x131426387370eb2) (w 0xf5c38287070e12 0x117c201847b0a8e 0x208c41e860b0ed6 0x22441588331052))) (q (q (w 0x20d441d84e31072 0xf341ed8b588ed7 0x1d843478baa901f 0x29e42de85ad0c7a) (w 0x2244158833165e 0x1dac41e860b1046 0xf5a411c8391076 0x208c244847b07da)) (q (w 0x20cc414883d0c16 0x224415883b1072 0x11621f6c76b0ab6 0x203c1f6482380d2) (w 0x20ac41d85d90ed6 0x20bc374882d0112 0x249c48f43ed87f6 0x151c38387090eb2)))) (q (q (q (w 0x18bc2f283a487f7 0x179652e86028bb3 0x2b0a374c9850c81 0x182c320476b8286) (w 0x20de4988548906b 0x178c31e874b0c51 0xfee30583fb0bbe 0x11623a5c2eb12c5)) (q (w 0x21422c491f881e 0x27a620c84589263 0x164c4d184350be1 0x105c22a4a0188f6) (w 0x28de23d8a3694a3 0x1c3a52ec48114e5 0x8fc2fc4a739246 0x2bd65b7864295db))) (q (q (w 0x190a543c433150d 0x164c5d34b318bbe 0xdfc16b89aa96af 0xf9610f83e49357) (w 0x12a25b7c4bd0951 0x3f45944b7f89ee 0x16125c4c3e109be 0x3e45614b95846e)) (q (w 0x10244a74bab8202 0x149c4164bad8b02 0xfb641e882f07da 0x182c4d4482d838e) (w 0x62c5978a7a905f 0x22441583ed1746 0x15545d7c8291066 0x20ac1f68ba30316))))) (q (q (q (q (w 0x2ec641488330112 0x6c41ed883113b5 0x2ec429d84970aa2 0x20ac1f68ba30316) (w 0x20b441488330112 0x20b620b89a2892f 0x243a4a4c33f1291 0x62c597482d905a)) (q (w 0x20a441983ed1746 0x125c2a180891056 0x2e8c0c58baf0aaa 0x22441588291066) (w 0x265c1b9408987da 0x125e1ed84d887db 0xf5a414c33f0ffd 0x48c553482b8992))) (q (q (w 0xf5c21e85f09067 0x2e8e2c98580965f 0x15fa5d7c35d0c71 0x2ece31a8bb1898a) (w 0x2d2a5dac3070c69 0x9042d24b4b8a6a 0x5dc28d4bb78812 0xc407e81e49773)) (q (w 0x2ef61f184de9777 0x2ac5dfc5d7108d 0x184a37ac7f30dea 0x12d417946138a4e) (w 0x654117825d0856 0x13fc26f425d832e 0x12d629a8aea85e7 0x2bae2e785d10c95)))) (q (q (q (w 0x1e2a5e0c33f10ad 0x262c5cd4bc3826e 0x13bc5e14bc58a4e 0xe243214bc390ae) (w 0x137c25e8954978f 0x2e6a5e4ca7f07c6 0xcfc5a64ae195c2 0x5f43294bcb89de)) (q (w 0xe2c1d04bcd82f2 0xbd43204bcf8672 0x2e6a5e8c38b0742 0x19425e9c37f145a) (w 0xf5a5eac17b02fe 0x15545ebc53b0a72 0xde419b83a097b3 0x248620b892097b7))) (q (q (w 0x213c009800f0fe5 0x2f7e305860097bb 0x18f419f89230ec1 0xa5c15c85bd1082) (w 0x1e2c50485f10c16 0x2114541850f10ae 0x175c41083cb109e 0x173c429885910aa)) (q (w 0x1db25f0c4090806 0x1b7415d854708d6 0x175c41084e31412 0x21643058be11096) (w 0x215420185cf10a6 0x1b7428088568dbb 0x11ac4998b148dbb 0x173c2e985330a62))))))))) (q (q (q (q (q (q (q (q (w 0x143c4a4878a9267 0x21043b689331096 0x210c14b82b90576 0x20841f584e3109a) (w 0x215c30586dd0bae 0x173c42988590a02 0x173c42985f910aa 0x211a287c4030812)) (q (w 0x16042d988511346 0x1024287840310a2 0x16b42f846dd87fa 0x100c1fe840908aa) (w 0x1734429850f108e 0xe245a5450f8dba 0x182c293871a8dbb 0x24ce2948aca8e37))) (q (q (w 0x2e324a4c00917b9 0x174c42885931726 0x1c6a58ac84f108a 0x29ec4254b9389c6) (w 0x170c42c8b9317bb 0x2f8642a884f108a 0x7243c587351081 0x14bc42587af09fe)) (q (w 0x4340ac47358a4e 0x46c59d8341007e 0x13845b082dd0d22 0x127c25184a105da) (w 0x19b42ac86010c06 0x1c8c39286d90d56 0x13fc20e878b16b6 0x210c427884514f6)))) (q (q (q (w 0x984271884d0fe2 0xfe30586410c7a 0x1cd401f871b1095 0x196c4c987370eb2) (w 0x1d1c3a486d70cf6 0xa5c2b686290ea2 0x17c42fb8a790b12 0x213c3128be10c16)) (q (w 0x21542ed850f09c6 0x2944423403f90b2 0xfc42b8b8d162a 0x211a01fc84f108a) (w 0xfc42441598ba6 0xf5c27b894e807f 0x211c22a84170b66 0x214c2e685cf10a2))) (q (q (w 0x143c4278845007e 0xb762ab8bde807f 0x6bc28a89d51081 0x20fc59d87af0356) (w 0x173c429850f10aa 0x212c29385d310a2 0x19b60c08abe85db 0x196c4c9875905d9)) (q (w 0x151c38787050e0e 0x19b43e7845f0a4e 0x212c41f83d11092 0x214c246876d0916) (w 0x2164271803f0b9e 0x1c6e1bf883485db 0x1c2c2a9854d1095 0x138c192862d0e9e))))) (q (q (q (q (w 0x1532391c85708be 0xddc42585270dd2 0x182c39183af0aa6 0x1ba622f84e310ae) (w 0x1c8e2c085a70be5 0x1c9642788450a05 0x173c42982b90dd1 0x2102374c5d71042)) (q (w 0x215c30586e90f96 0x1252374c78b09c6 0x164c28387230576 0x215442487250dd2) (w 0x110c01f8859107e 0x173c42985d310a2 0xbb41eb85d71042 0xbb6422884f0a1e))) (q (q (w 0x28ea391c2bb0521 0x51c0a087f30dea 0x11ec1eb84bd09c2 0x2114427850f007e) (w 0x210237ac2ed108e 0xa4414b82b7178a 0x12742dc8859107e 0xfc22f850f0a8a)) (q (w 0xf442e8882108ba 0x214c57589551092 0x211c422884f0dea 0x25541e88bdd05da) (w 0x211437a885315d6 0x1bd61768847109e 0x213c01f84f50315 0x1cd61768847108a)))) (q (q (q (w 0x149c0c087ed0a8d 0x1f2e2078859107e 0x1fb60428961107d 0x1a3c3f687cb08b9) (w 0x117c271854d0e1e 0x1f3c1768847007e 0xfe39a884b0dea 0x2122176c5ed0521)) (q (w 0xabc148403f807e 0x1cd6056845c8deb 0x1f2e42883e1007d 0x1fb652682250529) (w 0x29e22a3c5270a8d 0x29ec24285c309fa 0x15b4287884f108a 0x143e3e585cd10a6))) (q (q (w 0x210251dcb9310ad 0x18a41bf85891436 0x16bc3ac89270c82 0x151c3f687070e12) (w 0x182c51d845f08a6 0x21145c683e310ae 0x20fc01f84e3109e 0x1734429856d10aa)) (q (w 0x149c3e585d51042 0x2164424850f1096 0x16ec14485f688a7 0x105c23d85c308b2) (w 0x156c429882108a6 0x1f2c2b685cd0baa 0x143e01a829488a7 0x1f2e2838acf1505)))))) (q (q (q (q (q (w 0x1c3c36b8b9b10b1 0xae4420883f0a9a 0x2cb42f9845f052e 0x175c41084e30b86) (w 0x21442c987cb1096 0x211c2e788530ba6 0x2e34422884f08a6 0x20fa50dc84f108a)) (q (w 0x153438786d71736 0xaec420876d08d6 0x17e451dc2970572 0x173c42984e310b2) (w 0x114c42385d71042 0x212439286e895d7 0x216450d883f10aa 0x2bac374c453108e))) (q (q (w 0x2bae2d785f68e4b 0x28ec2be86e9051e 0xfc27188590e4a 0x173c42985d310a2) (w 0x114c42385d71042 0x1c962e185f68dd3 0x216258ac5cf10a6 0x208458a8a3b9476)) (q (w 0x2d6e2e788530bae 0x21542a3860b163d 0x17cc2c4884910b2 0x2d6c51d845f10ae) (w 0x208450d86e90b86 0x211c2e788530bae 0x20ba374c4e308a6 0x13541bf878b0d36)))) (q (q (q (w 0xae42be884109fe 0xf442458b15159e 0xfc271884f108a 0x175c41085d310a2) (w 0x1ba44258a1b10ae 0x20fc42c85cf10a6 0x29ec229884710aa 0x1ba4425884f108a)) (q (w 0x114e2e18a7a807f 0x146234dc0b508b5 0x2522374c549132a 0x8f41124821909e) (w 0x265610a828e9293 0x116a50dc16f0341 0x2a2a050c3e30142 0x137a51dca8915a6))) (q (q (w 0x27fa544c4d91776 0x25c2569c1f9055e 0x12524b8c45514ba 0x28b41d14b158862) (w 0x26b64d683a4963f 0x7a25adcb6f09bd 0xd4c18f4b6181f6 0x2f761d681da9727)) (q (w 0x254e22d895309bd 0x2f861f18a7f151e 0xfa25f1c3e11415 0x138426e8be587fa) (w 0x2fa610d832097cf 0x2fae0f381e50529 0x2fb61dc83bb151d 0x2f8605a814717c1))))) (q (q (q (q (w 0x76a5eec16717b9 0xcbc4d64bef8572 0x161c11e8220935b 0x163451042218b02) (w 0x2fce1be83a297e3 0xf8c53f84bd09bd 0x272e4e5837097eb 0x161a5fbc1410f0d)) (q (w 0xf841104bf987c2 0x8e4173831e97f7 0x2ff65c1822303f6 0x23b25ffc4f712a9) (w 0xb5c1874c01940e 0x159c5d388e09807 0x254c5614c058aca 0x25524a9c3e114d2))) (q (q (w 0x1612603c4bd09a2 0xffc26f4c0987c2 0xbc5f24c0b8812 0x2e0a5f2c4e109ba) (w 0x23ea606cbfd005a 0x145426e4c0f88e6 0x247e22f891e9823 0xc8418e814516c1)) (q (w 0x30562c985829827 0x195e30584ef0cad 0x2e72509c0b11425 0x13242aa4c179412) (w 0x30661eb8a830c6e 0x306e03980751441 0x41e0b981070329 0x1da20b9c59d0be1)))) (q (q (q (w 0x1dca049c0930132 0x24e04987d9011e 0x21843ec816d0f71 0x1f940b687c0983b) (w 0x14d42a44c1f90da 0x308e32886a29843 0x30963be82b7110d 0x23a400780090de5)) (q (w 0xac41558008984f 0xac415583169853 0x3c00487f69857 0x7941474c2d90d2) (w 0x814007800903ce 0xa3c0338b3c985f 0x4c6164b3d8522 0x30be0098c2e985b))) (q (q (w 0x1f84004800f0d95 0x1fea618c7e10026 0x2204004800f0026 0x30d605787fa9867) (w 0x30de05480af03ed 0x2d3a61ac0a91869 0x20dc3164c3982ce 0x8fc11c828e906f)) (q (w 0x30f612682949877 0x30fe23584731171 0x310629385290f8d 0x310e10085c513fd) (w 0x31163e284ef0f05 0x311e46684ef0f2d 0x17e2605cc0b0b45 0x14a43d84c49952a))))))) (q (q (q (q (q (q (w 0x2bc0d44c4b90ca 0x153a627c147189b 0x2512628c46b0a6a 0x8641914c538292) (w 0x315e25383d698ab 0x6a229fc53f0881 0x12a46084c598176 0x233a62dc3cb07a2)) (q (w 0x310662087bb0a6a 0x22ea62ec46b0efd 0x1d1447c4a5394a6 0x157c305860f103a) (w 0x318630588ca98bf 0x318e1e583cd0a85 0x532506cc411419 0xa4a632c4dd15de))) (q (q (w 0x2d84633c02b0062 0xad41578c3098d3 0x31b62ad85ba98d7 0x18d431b8409162d) (w 0xf3458b863898df 0x31c6637857f098a 0x126624c83cb0935 0x152a24dc3d10929)) (q (w 0x164c2f94c7388d2 0x31de2eb87d898eb 0x155263cc0850521 0x12441eb4c7b952a) (w 0x248e14b892298fb 0xfa263fc4c10315 0x32062548b59000e 0x90c641c4090b49)))) (q (q (q (w 0x149c3ed4c858c62 0x173456187e2990f 0x160a644c7e5137a 0x17443f24c8b8b36) (w 0x121c0538458991b 0xe540ff8396991f 0xe5e1a6831c872b 0xb9a648c4ef0f09)) (q (w 0xa42649c2ff0206 0x101620285a10bde 0xc7c649cc9309b9 0xc7264ac34d0ec6) (w 0x50c3654c9785fe 0x13641ff8af89933 0x3276034828e9937 0xc8418e80fb05cd))) (q (q (w 0xe4c1c88c30993f 0x327664e82929943 0x328e24284930125 0x18e431a84c5182d) (w 0x90411e8292982f 0x1bae35286ea994b 0xc22200c401008d 0x190408282cd0c12)) (q (w 0x1b0c3ac819506e2 0x2672184c3890cfe 0xef45dd499d86fa 0x2c5e2b38b169777) (w 0x2a1a3f7c0a70fdd 0x4c18b4a87877a 0x5ce2408172862f 0x3152240c24d0de9))))) (q (q (q (q (w 0xf3c5c84c558296 0x257e005895e9723 0x113a5c2c0071709 0xef4603444f8766) (w 0x31be5038c6e980f 0x2f22621c1f91885 0x157c3a24bc98016 0x317e3068c5e8e8b)) (q (w 0x2f605e8005017d 0x203a05fc205062d 0x80456943178a02 0x1934332809a95a7) (w 0x19964348c2c8137 0x2e0a5a0c02b1681 0xe3c11a4c2d8432 0x205e0028816994f))) (q (q (w 0x32a601a857d1291 0x32ae45f846b0f01 0x32b63b3846b0f71 0x1d8a657c343075d) (w 0x318c63d4cb19506 0x2a7e09f8a9e9967 0xc7a65ac5b90521 0x1c1114cb785f6)) (q (w 0xbec65ccc9f05ce 0x159c2b485f29977 0x32fe1f484de997b 0x31ba660c02b0641) (w 0x1b459e4cc38436 0x160c5b185a4967b 0x2d8e0a181e68b4b 0x33163ee81d10ed1)))) (q (q (q (w 0x18d2046c08d0195 0x8640f24cc78b26 0x5145f54c139826 0x11b44584cc9827e) (w 0x2b4365446d8eee 0xb8c18e4ccb8166 0x18d417f831e999b 0x33461c48834999f)) (q (w 0x1d8a669c4fd14b1 0x4f43c24cd589fa 0x33660098bea99af 0xac41028c29001e) (w 0x4c3784cdb8556 0xac41558c29001e 0x30a647088830686 0x240078013002d))) (q (q (w 0x2daa66fc8ed19bb 0x304c66489c7027e 0x2fa25b5cbed016a 0x5244e24c138292) (w 0x33860de88d89993 0xa3a671c0a912c9 0xddc4e44ce5849a 0x2c944cd864099cf)) (q (w 0x12620580489337 0x33a6244848503a9 0x37a21fc43f0105 0x4f418f4ceb814e) (w 0x14ee29d8a7a99db 0x24007801303d5 0x4c0f24cef8aca 0x33ce102800f19e3)))))) (q (q (q (q (q (w 0x23ea67ac4c10afd 0x233267bc8ff0c16 0x232a67cc7c50a5e 0x215a67dc7c30a5e) (w 0xd422d4cfd8c16 0x34060a1831e99ff 0x13844e283fd14dd 0x315464c4a6f89ba)) (q (w 0x33060168cc09933 0xc72681c2190529 0x17543e64d058436 0x15244c288348f9b) (w 0x341e5d98a58930b 0x18e2684c2b11329 0x166c685c6351762 0xb5c1884d0d86ba))) (q (q (w 0xd1c1a88cee9a1f 0x2fde0a38bf69a23 0x27362e885cf1399 0x1e7400780130f0d) (w 0x79a689c79d0012 0x200a68ac0130012 0x22d4009800f0012 0x34660b687ba9a2f)) (q (w 0x1a2268dc1a112c2 0x346268ec6030e76 0xee426c4d198302 0x17543784d1f877a) (w 0x81c123828e9a43 0x34960c08a169a47 0x349e0bb81810f51 0x1bc2694c16f0f61)))) (q (q (q (w 0x238400780130012 0x309e0098c269a57 0x17e2696c149063d 0x5b450b4d2f8912) (w 0xa7e14f83a29a63 0x92a699c32f0741 0x34d61b7837100ba 0x1aec1b982810625)) (q (w 0x34de34386890d86 0x164269cc5d71161 0x23c4f94d3b87ea 0x1acc3a14d3d853a) (w 0x186617782df0c32 0x34620380d1008d 0x101e2b585670c65 0xa8652d82a11109))) (q (q (w 0x15ae1c7852f1335 0x1ace1ac83611a2d 0x14724cdc1ff1509 0x4340ae43ed87da) (w 0x60404781a094b7 0x1c9e39385c0950b 0x1b923a9c38b0ea5 0x2b72298c5330a62)) (q (w 0x4e41904add89d6 0x941084d3f843e 0xccc19586548423 0x350e2078b1a9a83) (w 0x152a6a2c2510521 0x2b41484d478a4e 0x352e32985309a93 0x353605982190525))))) (q (q (q (q (w 0x18da0bec17d0c89 0x8546454d4f8a22 0x2d763488b5c9917 0x351a6a8c0850525) (w 0x4a43224d4788e6 0x355614b83a29aa7 0x38c01083ef0db5 0x1904215804f0976)) (q (w 0x6840cf85490a96 0x1c2c3ab8197032a 0x1b1c36086810cb2 0xe240b6853506e2) (w 0x6042938b68809f 0xbec17c89c88857 0x356601689489aaf 0x18726adc5291771))) (q (q (w 0x1a74327461d8962 0x31e663c89608d3b 0x31225bbc60916ed 0x1b045274c498b3a) (w 0x105c22c4d5d8d9a 0x282421e83d69abf 0xb146974d618bee 0xccc104830e9a5f)) (q (w 0x5f60bc817c9ac7 0x49c6a94d658c9e 0x359e29386409aa7 0x1b6632786d90ab1) (w 0x1564301861d0c0d 0x35822acc7170e86 0x12142fc461d8986 0x17e42e48b8a8e87)))) (q (q (q (w 0x123463e45c98bee 0xdbc077874a9717 0x46c48e474b86e6 0xc7464e8c6898fb) (w 0x31c2634c21b17d2 0xdc26b0cc6f05fe 0x1b0448e8d6992ba 0x6041d186cd1222)) (q (w 0x90e1218b0e9ad7 0x12462ca84910bf1 0x165617d83010639 0x2a12587c213193d) (w 0x17ca6b6c5271536 0xae45814c17982e 0x1f1a6b7c34d0b26 0xb826b8c7c30c16))) (q (q (w 0x149c46646b18d62 0xa745204d73920a 0x18ee31d85489483 0x2226bac9130341) (w 0x81c13d8d778526 0x1ac213dc297010a 0x17e2077c1e101de 0xa941d246b18b3e)) (q (w 0x5a26bdc32d1af3 0x9ac63a4d7d848a 0x2cc14a426b84e2 0x102e20580469aff) (w 0x30fc3b984690ef5 0x175c2ea88b6987f 0x2a760b78a9c9b03 0x1534293846b115d)))))))) (q (q (q (q (q (q (q (w 0xab41484d838a92 0x28ac5e0878a855b 0x28ac52f878e9783 0xacc109829294bf) (w 0x8140078d148567 0x4ac32486729a2b 0x2a762948a9c9b0b 0x22e2613c8e9184d)) (q (w 0xc726c3c5d70ba2 0x149c3ba4d8983ca 0x10dc24a4d8b8f02 0x363e2eb80889b1b) (w 0x23fa643cc870fd5 0x23226c8c7c1071e 0xe8a6c9c7c102de 0x1b0c366837304f2))) (q (q (w 0x1ee26cac6871222 0x2cea6cbc8af02ee 0x327a6ccc9930eb2 0xa0c5e94d9b842e) (w 0x6046ca896104fe 0x157c3144d9586fe 0x175c4304d9d8ac6 0x36862c986389b3f)) (q (w 0x8ce32282330c9d 0x18f432084291689 0xefc1dc8580968b 0x1a2413e898c9b47) (w 0x20fa4c6c1a313e6 0x8f464f4da58302 0x36260f48d889b4f 0xd861b0859f1301)))) (q (q (q (w 0xefc00583b90441 0x36ae339812a9b53 0x337a6d6c12f0d95 0x1c0a66fc8210662) (w 0x36be00780090026 0x220a6d8c7610c81 0x9c42f94db38baa 0x36de2e788849b6b)) (q (w 0x682132c2651a29 0xd7c4c04db982da 0x1f6454287729b77 0x1f6c04c8d1a9b7b) (w 0x286a6dfc863115e 0x36fa6e0c5290d0a 0x25843f54dc39436 0x3d46764dc590e6))) (q (q (w 0x7fc16440f5827a 0x2643e84dc783f6 0x370c3d84dc990c2 0x2226e5cd1b1b87) (w 0x173c3814dcd9b0e 0x37462e788d69b9f 0x244034dd39162 0x36ba6eac013001e)) (q (w 0x13bc45e4daf91ca 0x23146ea4dd78f2a 0x376627788709bab 0x11ac3bf84ef0ec9) (w 0x376e2a4854b1bae 0x37763d384ef1209 0x370e3e88dc91b85 0x1f126eccdd90f19))))) (q (q (q (q (w 0x149c6554ddf8a6a 0x37726f0c54d0a92 0x24126f1cddb0a4e 0x378c6f04ddf9bbe) (w 0x22bc2e788c89bc7 0x2cce22f8b329bcb 0x152c6eb84691235 0x327a6f3c5450a92)) (q (w 0x2a6c48e4de98b2a 0x300405f4deb8a4e 0xe4c1c88dd49bdb 0x21846f588ae9bdf) (w 0x138401a8be69bd7 0xb040ea4df18642 0x7e40fd8399075e 0x18d428085a08583))) (q (q (w 0x36fa6f9c34d0ec6 0x1c3c3478dc3123a 0xebc13681989b7f 0x36fc6f3426d8726) (w 0x311a6dfc545141a 0x379e6ec8ddd0856 0x37846558d830ee9 0x37d648887050a9a)) (q (w 0x362c4678c471b05 0x233a6c1cddb1bc6 0x24ec6c14dc59b8a 0x375c6f5493b8126) (w 0x37de2eb8de3917e 0x36d615e8db5075d 0x233a160c1c50581 0x6626fcc8730302)))) (q (q (q (w 0x1dba03fc39300fe 0x67c04787750302 0xf4428a4dfb8346 0x50c0a581ea9bfb) (w 0x175c6f588be9bff 0x37ae2c98a5909c6 0x754700c391195d 0x361a164c1ff0592)) (q (w 0xefc5c64deb9bd6 0x164c5ab8a0114b2 0x10ac22f89a296af 0x7944cf88070776) (w 0x10dc1364e038fee 0x28440ea800f022e 0x27c03382c9093a 0x380c20c89a314d2))) (q (q (w 0x34046f5831716ae 0xe5c503814f0a8a 0xc41a682771606 0x14fa136c11b072e) (w 0xb2403e80dd038a 0x7dc5c685b30b4e 0x281c4f78587198e 0x68a03ec763069a)) (q (w 0x17bc4ed80931bea 0x135403e8df3058a 0x46c2a282770296 0x1d8c271834d0c6a) (w 0xb9c17d82ff16f2 0x53c13680fb0636 0x311459d890080fb 0x37646ee84ef188e)))))) (q (q (q (q (q (w 0x273c3ac87050a92 0x68c34389110d86 0x378c0e28099141a 0x9b60a785451276) (w 0x117c0d18de71575 0x14fe53489a3010a 0x2c0c6fb8e030832 0x52c0a18277063a)) (q (w 0x24ee0a7811b00fa 0x14fe5fc85b30a7d 0x1c4440f85271ba9 0x276c1ed84cf0b46) (w 0x1524082845f0a42 0x19dc38281570a9a 0x1c4608d86891222 0x337422f85c514f1))) (q (q (w 0x13bc6f3880f11da 0x37ea55dc14f09c6 0x1c4608d82770e22 0x27fc2d185ad14b9) (w 0x1c441628d2f197a 0x53c136853f1576 0x243a2d6c6210236 0xc642d68df70a7e)) (q (w 0x52c49d83250686 0x1f408d814f04ee 0x133c5ce8a788b5b 0x117c4ed83b907b6) (w 0x133e2a4854d0a42 0x133c310c5d5122d 0x37ec29f89110e0a 0x151413b82c504da)))) (q (q (q (w 0x36fa267c11b029e 0x10640f4453f829e 0x71429f84590776 0x133c16480dd01a6) (w 0x53c2a282770296 0xbfc101807d0236 0xc6c2ca8caf05fa 0x1f62d680fb05ce)) (q (w 0xbec65d85931a0d 0x2dfc6f842c9869a 0x2ff42f78035158e 0xb8c6678763198e) (w 0xaf416280bf05fe 0x281c13b82c916f2 0xb261a6831f0642 0xb9c2be810309c1))) (q (q (w 0x12a427042fd9a0e 0x333c3b1857d09ee 0xc7c19082ff05c6 0xb246b082fd069a) (w 0xd3418f8321140e 0xd346678d068593 0x22ec235877c85fb 0x21846de88ae899f)) (q (w 0x1c3c34785d70a7f 0x1c460a785ad9b06 0x24ee56183e116b5 0x2b0a55dc31f05c6) (w 0xc7c55d82e70206 0x80c5fa8a369577 0x2c01a82e7158e 0x1c4455d8223000e))))) (q (q (q (q (w 0xc8418f82c904ee 0x1574270471180fa 0x2fc1738db50206 0xb141d78cbd05f6) (w 0xc7c19082c90e22 0x6741ba471180fa 0x1a3c32d8dcb1b86 0x7142dd870f048e)) (q (w 0x15e4136841b0a9a 0x17cc561845f092a 0xaf42e289ff0bee 0x14541ea83d1017e) (w 0x138426e83fd09c6 0xc8c0068103059a 0x1c441a185451706 0x9b60a7807d0592))) (q (q (w 0x2b1c26f84bd146d 0x15b456183e1180a 0x2fd425443d5938a 0xf54111800714da) (w 0x9d22bcc2770b5a 0x1ec12785c50752 0x1ee1628cbd001e 0x15741eb84a709c1)) (q (w 0x17142fb85f3091a 0x124403d81e50026 0x32f44e28343043e 0x1714004407b858a) (w 0x32f403d822313fe 0x9dc1368579058a 0xd0c0a7807d0592 0x15f42fc407b8e22)))) (q (q (q (w 0x23346b6877e849f 0x361a136c871120a 0x24bc4d1427580f6 0x137c5d684bd0b66) (w 0x9d456183e1180a 0x1f416485450ada 0x9dc487807b029e 0x10644a8407b80f6)) (q (w 0x2eb45ba894e80fb 0x9d62b683e1180a 0x2e0c6068cff17f9 0xea60fd8d9a8593) (w 0x23e447a860b0c7d 0x9b438387590baa 0x2ab422f85bd0a9a 0x327c11e8d070bf2))) (q (q (w 0x53c16083a903f6 0xb0c1d783770a8a 0xea4487807b0692 0x9b603d834904ee) (w 0x327c11e8a590c41 0x138c1a483a903f6 0x53c2a2807b04da 0x9b613b890e80f7)) (q (w 0x137a160c3490751 0x174447e449187c2 0x2fc004894a8af3 0x8140048cf08b5b) (w 0x6044574621801e 0x68c0cf80991b92 0x13841fe85148e23 0x8dc1d743fd89ba))))))) (q (q (q (q (q (q (w 0x2552497c31d1606 0x312c43149518776 0x29b603d8c7692ab 0x2d5c556c5d50fc5) (w 0x3234536807b0fc2 0xf044df4a6d80f6 0xd0432a8b5d0e42 0x18a431683870706)) (q (w 0x1d6449386410c7a 0x321c2a487070e12 0x13bc3f587df0f92 0x1fa43e887e7144e) (w 0x32342ed807b14da 0x13c3e0407b80f6 0x21b444f881111c6 0xc7c16685d111fe))) (q (q (w 0x1c3c3478dfb0236 0x15140e08a0d0a92 0xf064a8845c8683 0x36621a0c1cb0681) (w 0x1c1438387830cb6 0x1d942a481c50e1e 0x1e8c3cb85271ada 0x372a4a8c78d0f4e)) (q (w 0x5bc4314a6d8126 0x29b25abc7b11577 0x37ec08d832107aa 0x28342a4870f0d1e) (w 0x25442a282770382 0x1ec4a881cb00f6 0x29b62e887a092a3 0xd064a8807b0682)))) (q (q (q (w 0x152a4a8c59314b1 0x24443ac8705168a 0x2dfe2938a850d0e 0x175c24f8b290f29) (w 0x1d940e28c450e62 0x182c27284eb16fe 0x1e9c3d187a50f2e 0x138c3cd87910f1a)) (q (w 0x20040274b9d8bb6 0x1ee4430888d1166 0xc841ea82cd117e 0x7042eb813d19da) (w 0x1ec13b8b9d0396 0x29b41a084e312a2 0xc1c5bc4b9d80f6 0x4541734bad9b8e))) (q (q (w 0x2dd408184a9008e 0x4f46768b8f09ba 0xd045ce83a909c6 0x1e7a023cb9d0396) (w 0xd0603d81158baa 0x2e765038c71193d 0x23e43bc8d6d118d 0x2ff2606c5d510d6)) (q (w 0x137419080350206 0x138c09e8ced09be 0x11c1a08277181a 0x11e0238340981b) (w 0x11a1a0ccb91605 0x1e12023cc0d0396 0x3036023807b0382 0x113a5ccc5051731))))) (q (q (q (q (w 0x13ac237837300be 0x349c56287310942 0x1da43ed8b4b0a96 0x196c4c9870b0396) (w 0x1d843ab875f0bae 0x2e643f48a27106a 0x30343d485350712 0x1f7c03d87850fce)) (q (w 0x2ab402387d10fd6 0x13ac5bf4047808e 0x1e6c3cb8d6d09ca 0x1e9430587850f22) (w 0x7143b285db00f6 0xd2c3d387a30f1a 0x29b4023834d00f6 0x1e4603d80470696))) (q (q (w 0x1e8c22f89871069 0x29b415e85c50bee 0x1e443c185350712 0x344c3c687a70f4a) (w 0xd0c1a5834d0692 0x1eea023c07b008e 0x259203dcac1123a 0x1e460028cc1031a)) (q (w 0xbf2517c1f9145d 0x362217ec5930292 0x12a2536c3bb0832 0x2b0c26f84bd0206) (w 0x2cec4574b4b87c2 0x218445d87b9117e 0x196c4c987590bae 0x376c38787050e0e)))) (q (q (q (w 0x28340a4831f1696 0x151402382fd035e 0x88c54f879085fb 0x28c40a483210682) (w 0xbf40238277035e 0x117c22d8c3e85fb 0xc7c5a58d868f23 0x243c17e80470292)) (q (w 0x1b7217ec2fd04ee 0x23fc43687c119ee 0x11a36ec5790ba2 0x11c0da82fd0372) (w 0x2a7e2eb88be85fb 0x23325a5c0ab12a5 0x1f144808b7f9676 0x290c5ccc871120a))) (q (q (w 0x1c144c987070eb2 0x28342a5870f0cb6 0x2cec3d14c0d8a8a 0x31146ec8c4709de) (w 0x1d645cc8c0d1bba 0x1c14383865b1326 0x117c2c4854b0e1e 0x4c2e285f70be6)) (q (w 0x30362a28a0d197a 0x3c5a585c5147d 0x30345c181e518b6 0x151465e8149138a) (w 0xd341a58343064a 0x6bc17e83ad0692 0x360a51fc047170a 0xf844c98c0d8e0a)))))) (q (q (q (q (q (w 0x137426f849f1772 0x138c6228dd9188e 0x28fc0a48a0d0dba 0xd3402381af0a8a) (w 0x16b236ec2fd0696 0x52465e89ff0b8a 0xeb41a4834304ee 0xbf41a686dd008e)) (q (w 0x6e413b86dd121e 0x9140244047808e 0x9ce139843e8093 0x332a068c02701a1) (w 0x9dc15042fd816a 0x10fe09b8bf68543 0x333a2d6c3d3159d 0x7ec68646dd868e))) (q (q (w 0x2b3e0a48c98947f 0x27fa5fbc59f1add 0xc0465b49ff997a 0x2d0e2b08b429897) (w 0x31225aec56116b9 0x78450f4c49879a 0x172610085c8943f 0x305a62dca071ac1)) (q (w 0xf1c2d64c17997a 0x31261e28c488b5b 0x126a30eccbd0c39 0x4fc0f3449b879a) (w 0xbc5ad4c71828a 0x14a43b34b419682 0x5dc49947678eea 0x7ec1a48da69267)))) (q (q (q (w 0x196c1b84b5b9816 0x31de12d836e9817 0x326656385b30b0d 0x164c65bc7cb12a1) (w 0x332e0bb87c69973 0x333e431852f0f61 0x232c3e1808f1435 0x231a50dc7e70efa)) (q (w 0x169266ec7bf02ee 0x174c45c4cf18436 0x31a267fc90711e6 0x222683c21b13de) (w 0x174c4584d0d9392 0x174c45f4d2f91aa 0x1a3c0d189e09ac3 0x28246594d6f8ec2))) (q (q (w 0x168c1e28cb3879a 0x366665e8ce90bf2 0x190c31f852f1ae1 0x1de2630c63f18c2) (w 0x36ba6b8c0910ba6 0xf2458e4d9b8b9a 0x149c46343c98772 0x28146b48ac0963b)) (q (w 0x1efc43581bd0fc6 0x25040e589169ad3 0x35a446a8b7d1842 0x1ef26b4c86b0f7e) (w 0x91c1b94da7988a 0xa2422c4db58522 0x17344354dbd98da 0x103c2dd4dbf90da))))) (q (q (q (q (w 0x35a428e82470b7a 0x196c4c9870b06e6 0x1d843ab875f0d1e 0x182c1c4852f0c82) (w 0x23d43df88c719ba 0x35a66df855b0b9a 0x92c21286eb0829 0xdcc28e805504b2)) (q (w 0x1a0c32d8993032e 0x5dc32087610eae 0x17542e988c90a5e 0x33dc47987c10712) (w 0x23e26b4cdbf1ad2 0x372647f8dc38b9a 0x298c46a4d699ad2 0xa3c24f86570632))) (q (q (w 0x9342e387310a5e 0x1e7c463860b0712 0x238443587bf1a56 0x372e2ad832511ea) (w 0x195c18c8a6311ad 0x1cc4297828f093e 0x372a32bc24d0b8e 0xd2c1a1839b1852)) (q (w 0xaac32b4c298692 0x1e846d788c90712 0x239467b886d0f82 0x33fc61485cd11f6) (w 0xd2c1a18325121e 0x37242ad8d690692 0x195e0fd8b0e8697 0x2c3e1c982ab075d)))) (q (q (q (w 0x231c614c52707f5 0x23d446a89171ad3 0x7240e08dcb8b9a 0x21c50c4ddb8696) (w 0x258458d863d0042 0x1a3c4c98759123a 0x1c3c38287070946 0x6042a485d31596)) (q (w 0x1dec3f288c90a4e 0x6bc0e088d71236 0x204447d81c9038a 0x376c67b886d11e6) (w 0x22fa1a5cdc90696 0x23da6edc8ff0b9e 0xd2c6f3c8fd0b9a 0x37ae2e880888697))) (q (q (w 0x365c56083890e25 0x26f445f88610f72 0x2d8416680ad0b9e 0x2fa418e8cc10236) (w 0x277414783ad1826 0x86c4f78cf10b6a 0x1c4e1a582c11bd6 0x273c3ac8b3b1191)) (q (w 0x23c0d086870d86 0x74460f87e50ef6 0x22402388d7037a 0x258260fc86d0f82) (w 0x327c18487e50d0e 0xeb429781771826 0xa3c4648085074e 0x86c67885b513ba)))))))))) (q (w 0x23fc43687c1183e 0xb0438988fb11ca 0x5b41b843a78696 0x235a60fc3890e27) (w 0xe9c0e48df18ba2 0x6f9c089008e 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14794586003383372562438),(4,1026919682631073927),(7,1026919682631073931),(9,1026919682631073939),(11,1116972981198831736),(31,14564114486),(35,106115153797167),(36,128103306305670),(39,2535548817783202240660741470543901),(48,126033247002113479417102347),(61,1288115259294605334),(62,113812742217867),(63,66498041301226114029617291),(68,1425454),(70,82209907568657337390530567),(73,927828394320977935),(77,1582191371073917348503010435743750),(80,114363102011527),(94,927837191354318991),(95,1026919683100868776),(104,114910240563337),(119,282270278373146871828672757766),(122,65289816507440175504367752),(131,85837127803408787347546131),(138,126454038126616),(140,15235342503),(170,2332724719933924086383570313297926),(172,113261912318006),(185,1121528814205788361),(190,117570471193471488694116358),(196,10604478619),(197,8412728724089973891266),(242,873790146729820294),(243,873792345753075846),(244,873796743799586950),(245,124804368777350),(248,14905419600110310195234),(249,873791246241448070),(250,873793445264703622),(251,873797843311214726),(258,107214464712872),(264,10847144907794660253719),(272,8523413684433464967302),(273,1035923583082487942),(274,1035927981128999046),(281,16616688727486171559200521059907477510),(282,4612208486566060326968),(285,109962371203209),(289,1040455771153162409),(293,1342097980676988938),(295,8892371089404491858087),(297,95669055742090),(302,25942769225122153660684405521167855167062856146970),(306,1026919682966642856),(309,1121528813870096557),(310,16108011567),(313,130302598029450),(314,1117024664487215311),(317,3288653839),(335,1441214007528095791),(336,1080969473349263407),(342,788225053955334286),(345,824254950418817166),(352,127006546518185),(356,69520909405721580576882834),(366,13651613000388079149138),(367,11289920813158069854226),(368,11289920815357093109778),(370,101716839293074),(371,12081062034),(374,8892398111550401233038),(376,13652184952592550117426),(377,123708346933398),(379,126034796609696959604080660),(382,932341339932188702),(388,8458230325794783856397525666996250),(395,16711803081),(416,8486331036855224877224),(421,1117024664419836087),(432,136905372278937),(434,1116998273120780440),(436,1441187618644942865),(458,12886450332),(459,1121502422369714342),(467,1117024661936726172),(468,127005942538409),(480,8412692695292820635790),(481,14794739153262386675778),(484,9150593982338612879543),(490,596756922039371802006959341712),(498,1040455772629557383),(500,1035941177416278150),(502,27808651491857247890653210),(508,128452205653182433972502536),(509,37783396492999085485949016),(510,9150593983438795243670),(512,896308694488260742),(514,70428415436174596618125454),(515,16711983320),(517,1049431081818857606),(520,75264229494205337832972438),(522,1486230763086635018),(525,113263389532298),(533,37782510941179011878084630),(543,87421308977176),(551,30226244894692669982834698),(553,8892398121999117525186),(566,8265069165717538734161),(576,132502896615566),(583,616566985867709923647262564412),(584,127008090218646),(587,118761350357193),(588,1080987069898670224),(589,1008923428546789520),(594,34457485285849774059577362),(596,14228807826),(602,4612122915974116999197),(615,927820695726727249),(633,297135835857880420980431011864),(641,1026940025743884441),(644,8412728726838417309849),(645,9187505488733100589209),(647,896312544523829383),(649,9187564043226448634072),(664,123315045737123898500644930),(669,8412728729038312980637),(671,10552465438556184756271),(672,1585329197751664657),(675,12987070831177367224400),(679,36574286124867379909812249),(684,1010270902270517682980363075634),(685,1884387),(686,136355079839911),(693,37783211917454912755327005),(700,136355548954671),(703,16443408564),(712,13282160193960348811304),(714,103916131229862),(720,1080992019110232232),(721,1117020816129196200),(722,9150666051479267508390),(726,1085495068646342861),(736,1639371844329504812),(739,1017927328997957805),(740,75264524556531677361733805),(741,131957301805228),(748,113650833504979999760326712),(754,111832427540413526741770338),(777,37782510941183410327478320),(780,36272091640008663909163026),(781,13724936101522781667380),(782,8892326058356624605360),(784,1026919682631073959),(785,80273610948675),(797,12987070842172886155325),(802,14351864145614343323654),(803,936862532081139847),(804,14499438098204019736582),(805,6715330993791345016878),(806,14647012050793696149510),(807,14315123789751604543522),(808,14942159955973048975366),(809,15089733908562725388294),(810,15089887040847405711394),(811,101167352111273),(812,3514655),(813,3547451),(814,3121439),(816,14499591230488700059682),(817,3350797),(818,98967590600762),(819,3481873),(820,3547409),(822,29319808829436374502596625),(824,3350805),(827,3449113),(828,3514649),(829,3547417),(831,3416349),(832,3514653),(833,3547421),(834,157786428899408),(838,136905573728409),(839,3547423),(840,14647165183078376472610),(841,14794739135668052885538),(842,14499591248083033849922),(843,1783487031935615022),(844,1765472633426133038),(845,936862535235526815),(846,10884029392041627942946),(850,3350827),(851,2271877479334687806636249575604240),(853,3186995),(854,3252531),(856,1121528812326486185),(857,9187406391946964574286),(858,1837530227464060974),(859,3383607),(861,3449143),(863,3547447),(864,3383611),(865,3416379),(868,13872496542762679066649),(869,711649014735487006),(875,3547457),(876,30831298194872739230449698),(877,2028448957264014187361744988487686),(878,1121523862846480534),(879,14647165200672710262850),(880,3318097),(881,14942313105852063088706),(882,15052993570294320398402),(883,1035943925054292115),(884,3579082731499056414794),(885,2711851),(886,3383631),(888,1035908187906162790),(889,80273610948722),(890,1085463729074946190),(891,247603725590029681966163705866),(892,1288072926217846801),(894,3514715),(897,1080944184179867760),(901,3514721),(902,702641815480746012),(904,10552465438549674811414),(905,11584825526706189361181),(906,132506990485703),(908,3383655),(909,114852565094406981989965883),(911,13318999627365622546498),(913,1085463728873414798),(914,132505111470256),(915,1819515829424324652),(917,11585118278274758623261),(918,3039579),(919,1441187618846343197),(920,4612208486017445355549),(921,1085489020191482032),(922,932356186829086859),(923,3383667),(924,3416435),(925,3449203),(929,1085495068646301872),(930,2454431560583041301546289728946210),(933,52174511276858908223245567086349860904),(934,190767348006926),(937,123617277192009961460531234),(938,4612172457219889520669),(940,3416445),(941,127007485771859),(945,1121530462130938039),(947,702640713217318928),(949,1040446976536535187),(963,684627416971264024),(968,8855328947281171587153),(981,127008089825415),(997,75264524646614667106132162),(998,95668115660830),(1014,8486322025257252274310),(1015,932325396946477102),(1017,819735405792378934),(1019,80273610948666),(1021,864771402066083904),(1022,4464580488581832179760),(1023,72846488431799447537066040),(1025,927821796849270862),(1027,80273610948698),(1029,1008886590141939808),(1031,14497210569),(1033,238046347968526),(1035,10470252679),(1037,100615380738099),(1039,98967590600828),(1040,819754099772031030),(1041,936862535503929483),(1044,72846488431799447537066009),(1045,9039931538342447481026),(1046,1080978273671422126),(1047,37783396492985339442855992),(1048,118761216139399),(1049,2066283061724846432270),(1050,14020088512500852293692),(1051,4464634536726975152184),(1100,106114683740217),(1155,15436726385),(1156,126453434687504),(1157,1026942225639678146),(1158,113813011112078),(1159,16108011694),(1160,3383583),(1161,2629919),(1162,176473696845846),(1163,9150621011629736509529),(1164,2842945),(1165,9150666047626010296409),(1166,1288079525166702614),(1167,113808983597131),(1168,113813212225681),(1169,238056146214968),(1170,157784281120816),(1171,3449209),(1172,3088705),(1173,4464634540573453647920),(1174,1008859099196284955),(1175,69520355917831526730317998),(1176,114363102478351),(1177,3579078226249758760989),(1178,4464634536726706651192),(1179,126450682552347),(1180,2892063),(1181,127007485771922),(1182,3088695),(1183,2892091),(1184,8855473062466563088465),(1185,8855148803293056737310),(1186,824241204979908742),(1187,1121515068766748853),(1188,1049465169229701254),(1189,8486326530506415587462),(1190,100617260548153),(1191,74962256293719262832951494),(1192,9187564043225643098295),(1193,1040456872140914830),(1194,123155772055610),(1195,8412670175645416308881),(1196,1080949679992873053),(1197,8855139778499468304443),(1198,101167351095319),(1199,1026932878515314823),(1200,1288079525166702606),(1201,282280554095039643588122443794),(1202,100615985512590),(1203,11437526296992653131814),(1204,16443138194),(1205,132506722082992),(1206,1080959577744744497),(1207,14027399318),(1208,72846193301955953345216706),(1209,72846267160992591470190726),(1210,1288059732078305294),(1211,2629947),(1212,4611978784842518511658),(1213,1085497268139466959),(1214,2028478672963555933725056765018140),(1215,1044962122311065775),(1216,136904768422041),(1217,2398346971950243561486),(1218,37783396492990289057349692),(1219,209463475404880),(1220,2892097),(1221,176478126571600),(1222,19647110851797799667941390),(1223,3121473),(1224,37783396492986988710199325),(1225,3383643),(1226,1040428282691272873),(1227,2842939),(1228,2580767),(1229,1116998273120706712),(1230,29319845686888028321480733),(1231,80273610948732),(1232,716158662817660986),(1233,127007553347786),(1234,3579082729848245289008),(1235,8264857495984155508782),(1236,4464634531777360658488),(1237,37783174906860530037088278),(1238,2398324453952576495638),(1239,1292563332980850710),(1240,2547999),(1241,1040432131183337622),(1242,9150593972441799458873),(1243,788217356300238987),(1244,932341891634380959),(1245,14315123807345938333762),(1246,131955221053470),(1247,1621353595046060072),(1248,113262583488576),(1249,131955221332032),(1250,1597590),(1251,932341340804694166),(1252,1085473625686343855),(1253,18136064262251954405949466),(1254,716155913233113112),(1255,3416411),(1256,127007553347726),(1257,1085494517078286505),(1258,616566985867709923647262564411),(1259,136905573990457),(1260,1044962120432017583),(1261,62871780463815627174445190),(1262,1040432130981970062),(1263,16108011715),(1264,126457662914590),(1265,85766269542459),(1266,1035913683047817277),(1267,85769557909565),(1268,114363101986955),(1269,113262583087151),(1270,113262583988288),(1271,15503745190),(1272,8892344067255361183910),(1273,2398328957551734079502),(1274,1121524414145609758),(1275,1085495067303862445),(1276,828762948696940713),(1277,118761551216787),(1278,14295441555),(1279,9150670557827942449320),(1280,1121528813870244045),(1281,869295345141883022),(1282,1035914786183626779),(1283,16711983288),(1284,132505715417264),(1285,72543814295617704243101838),(1286,15033663581),(1287,131957301846188),(1288,1080987070167130256),(1289,1040445877024710791),(1290,7084382987553988771984),(1291,1288059732078313497),(1292,32946106614362808659296262),(1293,10552249264674559639599),(1294,2398346977999235465242),(1295,2028404386284037923462673126735878),(1296,2028404384168011861222355525255174),(1297,13872496542212319518776),(1298,3121467),(1299,1116979576859156510),(1300,13651153631026661179442),(1301,1116976274834137143),(1302,1445688469694529562),(1303,8892199939423237120156),(1304,1085473625417785500),(1305,14496743507),(1306,819690870202114073),(1307,8892357580805304344770),(1308,14020088509751603503133),(1309,75264487744119319828267208),(1310,8264857500385557954656),(1311,136904701386921),(1312,11806461178466844139537),(1313,1589837195895308344),(1314,96216797241383),(1315,7084261359569871495198),(1316,13651108582383788974135),(1317,103915594293390),(1318,96218677321870),(1319,11585073225236054728730),(1320,114363102503110),(1321,113257818792014),(1322,1085491220020134095),(1323,96218408804491),(1324,1121523865061171383),(1325,46528578015425499835378630977015398408),(1326,132505044336841),(1327,1116998270905163831),(1328,932336942758183047),(1329,8412728722990328021142),(1330,123708951306390),(1331,8412728721340859244694),(1332,127007486197902),(1333,7084252354570109820987),(1334,7637866378407462453382),(1335,1026942225169875094),(1336,936862535503962271),(1337,194068164837424),(1338,14496882823),(1339,8855301946026721869968),(1340,74962293209726508034818248),(1341,1026944424662892738),(1342,23576857725373137717116934),(1343,115462613680263),(1344,1085497267669557424),(1345,9187505493132019597506),(1346,10551947470166701629457),(1347,1026942225236975816),(1348,972886384183664778),(1349,75264635363109006095352008),(1350,96218408665227),(1351,932356186829086879),(1352,1085491219147604166),(1353,1855551773201891388),(1354,8892357587952331268290),(1355,136904768684244),(1356,100617260679225),(1357,157786428899416),(1358,3579078226246335963158),(1359,13825441839),(1360,2842911),(1361,37781330205426611837419534),(1362,136904298872982),(1363,2066283061724846407694),(1364,1441220604597829661),(1365,127007687368839),(1366,126454440779806),(1367,1121528813870252208),(1368,819690870403457078),(1369,3394610777814538117142),(1370,132505110650929),(1371,931027632500442595834974445593),(1372,132506721845329),(1373,31887917817883),(1374,3579064711049407315982),(1375,3579064710499651502097),(1376,1288061931101593622),(1377,127007687565462),(1378,12765709902292852490266),(1379,62871780463815627778539664),(1380,114363102093451),(1381,3579082731499056414746),(1382,1562812850090295378),(1383,6752310067928769839134),(1384,936862535235395729),(1385,9150670557827942441133),(1386,9039931532844889342146),(1387,1292563883072307222),(1388,3579064711049407315990),(1389,1085494518957400233),(1390,1585333595798102089),(1391,207262304403512),(1392,37782916774043986845720624),(1393,4612172457769041354808),(1394,193528073035868),(1395,1589839395724034140),(1396,136903694680181),(1397,132505111232683),(1398,1085495067505270953),(1399,14497235079),(1400,113813011087441),(1401,1693455172837998696),(1402,940907276197746886020248076348),(1403,932356183674699911),(1404,8486475166888452751554),(1405,3579082725447916797966),(1406,136904298954960),(1407,123709823778905),(1408,14094090329),(1409,8486331036855090659496),(1410,7489814993673575350352),(1411,130307229155533),(1412,824256049930616982),(1413,950360688727310483),(1414,1121523315976634537),(1415,869295894897729693),(1416,114857140314784724117061689),(1417,1121530463808970968),(1418,8265082710607321956496),(1419,1080992019110232231),(1420,1711502556964552764),(1421,12765561280205473407007),(1422,1035896640617848925),(1423,2398346977998698528794),(1424,75264118786709951224545474),(1425,594278926414552331282430550159),(1426,12765709898993713274909),(1427,132506990280809),(1428,127008090243279),(1429,1418702609883824188),(1430,1121528814205984976),(1431,596757225045801650684908077250),(1432,14020088508101262188604),(1433,114856844986735559669588028),(1434,1103508916796039375),(1435,13872496542763148582935),(1436,127008090218519),(1437,940939013525403965817992208413),(1438,7158129430351393734795),(1439,35063091961364546388115530),(1440,82473171148935),(1441,33853944717761840547381292),(1442,63140865388219903148654454255768895554),(1443,209463475404888),(1444,2271889873848535090615370251567138),(1445,8523422696578978332811),(1446,3579082729848245289016),(1447,118761349963929),(1448,1666456664415027250),(1449,7084346957107501006992),(1450,1441218405574606873),(1451,85765799534619),(1452,14497251526),(1453,9150634525729905631382),(1454,33853944681719847509622818),(1455,132506655146185),(1456,873796744135131270),(1457,7158160953349493571718),(1458,238054401105946),(1459,127008089751687),(1460,3579082725447916797974),(1461,7637780809464249835658),(1462,101167351947411),(1463,14564352146),(1464,1666456664482406482),(1465,118760544657543),(1466,15503917257),(1467,1666466566462398514),(1468,1121502422705299632),(1469,4612172460519632535612),(1470,4612172460518827057181),(1471,7708172398804647232075067671666717),(1472,8560329705972183711912),(1473,100616455241874),(1474,127005875232903),(1475,136904701452438),(1476,127008090218643),(1477,8892357580805304238225),(1478,1121521666105114818),(1479,127008090022023),(1480,136905372664009),(1481,1121496924475826326),(1482,1044962120431968425),(1483,1441220604597854264),(1484,14021083914130299256952),(1485,1441220604597854256),(1486,9187559539074112348340),(1487,1121528813869989969),(1488,16443408573),(1489,1121528813870399686),(1490,136904298832075),(1491,127558852821199),(1492,118761551290515),(1493,127007485812883),(1494,616568195125877223662843969680),(1495,1121523865061171369),(1496,16443449524),(1497,1121523865128206516),(1498,1121523863249158325),(1499,1117024664621359281),(1500,12765561280206010277917),(1501,116009685147786),(1502,118761148563591),(1503,113261911916591),(1504,1116992773347090489),(1505,74960116147105199498666038),(1506,37782510941179012280967216),(1507,14020088505352482938909),(1508,1026934524561440903),(1509,4464548965583463874585),(1510,123615100291544634567647238),(1511,1441220608355999797),(1512,14020966716625669070901),(1513,4611978784841981575194),(1514,122407096840658888262115334),(1515,8412728729037172129949),(1516,68917073725758914401157277),(1517,1441187618846318617),(1518,8265118727857723637904),(1519,13651153631026661310546),(1520,1026934526239301767),(1521,72544072581565431730536590),(1522,1035943376841785487),(1523,1035943376841785478),(1524,1040432681274695830),(1525,7158124910807975280774),(1526,113812541137055),(1527,72846045570359781437407376),(1528,164714113796514690470278985388312387207174),(1529,1441187618846277661),(1530,117111881121927),(1531,75264524651099022461124785),(1532,127008761307302),(1533,8523413689381267292294),(1534,8486326528305781686406),(1535,75264044963703209563013262),(1536,15369437304),(1537,11437499272096421175334),(1538,15369625702),(1539,1026940026213752974),(1540,127558852665510),(1541,1950091627960090650),(1542,15201234122704157802593),(1543,1080926589241925649),(1544,74961665912330613857386646),(1545,1040432681274695839),(1546,1121528813870399654),(1547,9187564043773922443440),(1548,616563056637809104818122801336),(1549,16616688715103144019930474951534026758),(1550,927828395126538267),(1551,11585118260681968443421),(1552,1585335794821431325),(1553,11031450212346624032774),(1554,797233348962942992),(1555,98967590600818),(1556,37783396492999085485940824),(1557,564559297937638673671957897362),(1558,824254949143756935),(1559,8412526042313250930856),(1560,810742502202261534),(1561,864790096045736000),(1562,7084337941660231131200),(1563,7158151948349799022735),(1564,115461137359001),(1565,101716571013289),(1566,96218878623886),(1567,1080977169931051089),(1568,10469777501),(1569,1117025214175510701),(1570,9150287705671201398812),(1571,1116976276981891161),(1572,9187564041576979701936),(1573,103916131229846),(1574,788217356300238983),(1575,96217939001479),(1576,2535600817008393658009086796701713),(1577,824246152782233734),(1578,100617260753031),(1579,8412665669296540106899),(1580,510083890325488161882828259462),(1581,9187559539074112315559),(1582,9150233644883486842959),(1583,569488992394374353920775962668),(1584,14020228126288726818876),(1585,14832705692),(1586,7969939295830436675730),(1587,96768768532615),(1588,8523269561548874842287),(1589,8892141388779454971934),(1590,129757808771242),(1591,9187577558973266985127),(1592,7158160953350030549130),(1593,1585329197751697487),(1594,1121528814205984944),(1595,11585046203638290464813),(1596,86444690144583331139248159),(1597,72846193360509896266252482),(1598,1288112512663248927),(1599,74055119180119577168830658),(1600,8486475167988299972808),(1601,1117024664621359272),(1602,131957033476281),(1603,86867928915998),(1604,1080979369894264862),(1605,1121523315976298665),(1606,131951998918686),(1607,1013423729169260689),(1608,5829855740962542395422),(1609,134704671383702),(1610,1121515067424563350),(1611,1103483076057931942),(1612,571991169930332033823920078992),(1613,8597218685024296616130),(1614,96768768655499),(1615,101167352152230),(1616,7121294485151041167390),(1617,8892344068353730928655),(1618,128104850071694),(1619,4612208486566060294173),(1620,128106460790951),(1621,927820696397815889),(1622,7600761199081552486428),(1623,869298094457921712),(1624,616567892451844588970341572791),(1625,72846193360499449429098652),(1626,111612242813070),(1627,5050916748534422449210336013197495),(1628,616566985868173864784472055991),(1629,69520208325863988520140968),(1630,16175112368),(1631,8486475164689026433158),(1632,101167351849095),(1633,75264635363083714307678375),(1634,869281595943796752),(1635,1121530463808970936),(1636,13087727775),(1637,702629717698109467),(1638,828762948898177171),(1639,85770296336442),(1640,114852565094406981989916701),(1641,1121523865665151159),(1642,1121530462734917815),(1643,824245603361079320),(1644,4624869764775942602002249773301894),(1645,8412584591307564245134),(1646,1035913683047768091),(1647,74960116241692341310070841),(1648,106113543323744),(1649,824254949747802251),(1650,96768768712870),(1651,1085473625417834557),(1652,8892272009660182266008),(1653,62871780364736984255660168),(1654,101167352135833),(1655,124806650757288),(1656,74962256293718160435437736),(1657,8412526040113757872262),(1658,16443400372),(1659,131949516464240),(1660,1116978477884440669),(1661,85770296508509),(1662,9150404784419448447030),(1663,16108011726),(1664,101167352135827),(1665,824254950485901447),(1666,1040432681274720431),(1667,1040432681274704047),(1668,1040437628540108969),(1669,136904768422068),(1670,1085473625686343726),(1671,11437499272096421175318),(1672,1121521114201645228),(1673,810742502202212376),(1674,1026919682631098536),(1675,927840490828922958),(1676,85765866643483),(1677,1288115259294605326),(1678,1292596872448065586),(1679,1769667),(1680,1035908187906162735),(1681,96768767647783),(1682,10551947470167238500377),(1683,711654509138894875),(1684,702611573541429275),(1685,1035926881885814886),(1686,101167352135839),(1687,126458871267424),(1688,10551803352778528759833),(1689,1441187618913443865),(1690,94911671369464737698267180),(1691,710595718614070529746301829142),(1692,123159127523375),(1693,13282160193960348950568),(1694,2398328957001978265617),(1695,1040432681274515591),(1696,123617129618052973334986786),(1697,12766061180315008196639),(1698,96768768458891),(1699,12987070839973862924305),(1700,932341891634380939),(1701,20771215915288153484462596383238602758),(1702,932345739992227975),(1703,1121530462734844057),(1704,96768768655375),(1705,117570471175457090184601610),(1706,175933739245628),(1707,1085473625216540847),(1708,1049465169229701263),(1709,12765583798204147130397),(1710,11843327642267988451354),(1711,114363102503054),(1712,13825441895),(1713,11437526291494759424041),(1714,16616688732437931716369072554770653190),(1715,14020088509750865256508),(1716,569490201467767925539418677336),(1717,455617246170867498827846647839),(1718,309514329630174494103362068497),(1719,14057454925341274587150),(1720,1035907084434268175),(1721,136347495702621),(1722,176473696845838),(1723,96768164479022),(1724,1441187618644893713),(1725,1441187618577784849),(1726,70427898814747242390536340),(1727,932341341542989959),(1728,15436726319),(1729,12987624833859011608673),(1730,163424406938721689829441093638),(1731,16107814959),(1732,7158165463545855164550),(1733,79171347521552),(1734,8265136755452319170704),(1735,1425487),(1736,1080949679992610877),(1737,1080949679992332315),(1738,4612095881731566329887),(1739,927827290380263451),(1740,41210956499567299898963211920677765272),(1741,1080962878159519847),(1742,206716307021912),(1743,13824901167),(1744,1121528813870317752),(1745,15571148995),(1746,819705163584626715),(1747,9150593952648576835612),(1748,127006680727726),(1749,14462490561363849658374),(1750,55314186107630342338822174),(1751,1080962878159519856),(1752,1945623766286172220),(1753,126456722620463),(1754,94907170881870340119027738),(1755,131954280882240),(1756,1288061931101593614),(1757,136904768495769),(1758,71335109796399563205386415),(1759,16108011578),(1760,3579078221848289452046),(1761,15436054641),(1762,157240766988302),(1763,1080963428250927248),(1764,16108011644),(1765,74961887327270803029827697),(1766,16107815086),(1767,1080944184179867727),(1768,131956428505167),(1769,131956429406304),(1770,98967590600794),(1771,9150512885652569923662),(1772,1116976276981882938),(1773,16107815036),(1774,1116976278793887833),(1775,1116978477548707933),(1776,12987435648586110165080),(1777,74961001559265852076056598),(1778,16107815002),(1779,136355549855864),(1780,103916198355110),(1781,1425521),(1782,6789212565475876470904),(1783,869298643206905946),(1784,131956428505135),(1785,1117024661936726190),(1788,8321753115),(1789,1288108661419532310),(1790,9150593986187239162008),(1791,124806851911818),(1792,869295345544593565)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2400130,get4 s2400130 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2400130 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x37d61a482b118d1 0x22c26fbc5cf1bc5 0x2b626fbcdf70b9e 0x2324701cc3f0302) (w 0x37dc43688d71236 0x46c6ff80ad137a 0x7240d781c117d2 0x277414783ad056e)) (q (w 0x37d467883a70b6a 0x37cc1a5821b13de 0xe9e2718a328697 0x20f641e804711b9) (w 0x6f46f9c5d511a9 0x20d26fbc089008e 0xe242978a850cba 0x1efc3f188c710d6))) (q (q (w 0x7242ea88f50ef2 0x11c6fb8df303a2 0x175447c4a858112 0x2a160448a851bef) (w 0x20ea702c5d51a55 0x2a14703c8f70baa 0x328c4e88092950b 0x2b0c4584ca3810a)) (q (w 0x230439885d7093e 0x20f446c87bd0c16 0x2a140a481bd10ca 0x31f2704c089008e) (w 0x127c3b08ac30d1e 0x23045068731106a 0x182c1c485d71162 0x20f43ee88d90f7a)))) (q (q (q (w 0x382e044804710ca 0x190430a86170949 0x232c2978107164a 0x1b0c4e78759183e) (w 0x5b40d086870cfe 0x1f0c43787e70712 0x2a42083c9030f46 0x12961f084851932)) (q (w 0x22fc64cc52f19a1 0x21843dc86870eb2 0x175c252853f115e 0x73c0e88ca3020e) (w 0x2a141858e091c16 0x29a2083c0890696 0x202c53685bb00d2 0x2b1c0a183190bd2))) (q (q (w 0x2fe45d3821f07aa 0xe44677406987c2 0x19c031807f0332 0x2ca405b84c3098e) (w 0x29a424f8a371556 0x155c2d986011346 0x2584343873900d2 0x23c2eb88b11182)) (q (w 0x225c46987770c16 0x219441e87dd11b2 0x41c0e481c5035e 0x2a141608089008e) (w 0x1d645cc40698696 0x68434386c3139e 0x1fa4651887102da 0x7240de81d10f8a))))) (q (q (q (q (w 0x1a441d804711b6 0x28ba034c34b150a 0xa4203fc1fb0692 0x25bc24a80b50b5e) (w 0x6e45ad85f912d6 0x41e15c8149037a 0x5c3798c99133d 0x35bc38688070fee)) (q (w 0x75408d809d014e 0x2146808ced063e 0xa446ab83430432 0x17142d78c2f051e) (w 0x1fc4ff8107197a 0x87e1a580690572 0x3184160cd6111f1 0x1a1c36189cf1732))) (q (q (w 0x46c6b789e10346 0x3664042831f06ee 0xa446ab8343195e 0x73c62185af185e) (w 0x27fc2de8107043e 0x1a415c8cbd00fe 0xd2432b41078696 0x17147008c2e843f)) (q (w 0x87c4ff8cbd020e 0x41e1a580690572 0x31a41a1824d185d 0x86c14789ef1bea) (w 0x1a415c8cbd020e 0x2dc22e40698696 0x2c1dc80110776 0x87e4fc8b02820f)))) (q (q (q (w 0xd0e46b85cd11a9 0x1f6a1a4c24706dd 0xff21a5cd271a32 0xef41e443d58936) (w 0x84c64e43c9878a 0x125604e8d4487fb 0x2212252cd9b1a55 0x283a263c8830b9a)) (q (w 0xa44636845904de 0x14fe1288419015a 0x61462089e31699 0x2dac0d48945064a) (w 0x1bc22f4c149016a 0x23e2300c7030b9a 0x2f2a41dc5cd1b96 0x1e84464837f0a4e))) (q (q (w 0x36fc263883b11fe 0x251241dc0690a8a 0x35a447a483d827a 0x359a4b7c5cd11f2) (w 0x23244fcc527168e 0x25bc47f8cf706fe 0x25be0348dbf098e 0x27fe19181031705)) (q (w 0x33b42e383450025 0x25144fe810307ae 0x173429f83db11c2 0x15141e4855b19fe) (w 0x13744ff821309be 0x25bc41d813d09c6 0x271c3f24a2f921e 0x1c0c28d81010302)))))) (q (q (q (q (q (w 0x33fc3ab853f1326 0xdfc46485271ace 0x221447f886d19ee 0x4f426e849f145e) (w 0x1a4487896f09c6 0x50c3fd483b9076 0x28be5f68bea92df 0x36b2536c0a303b5)) (q (w 0x27c4f44a85826a 0x3e409e87869557 0x146c258844e958f 0x25344d444b18a3a) (w 0x376448e8c46968f 0x2d3608d813d0f0a 0x176241ec83d0f0d 0x1c3c38486d7124e))) (q (q (w 0x179c2f187fc8bb3 0xdaa2ecc5d90a9a 0x36240f981f7029e 0x36d22f1c3c9107a) (w 0x16c5f847fd8cb6 0x247428e862f0042 0x1a3c4c9892712c2 0x1c14384837b06f2)) (q (w 0x6042a48bcb0e1e 0x17fc2bb483d867e 0x103c1ec83750a3e 0xa4422c845b048e) (w 0x153414b827b08be 0x264c38c870b074a 0x1d1c3a786d70cb6 0x9ee042862f0ea2)))) (q (q (q (w 0x1c3c307867b14b5 0x10423b854d126a 0x197c3378653010e 0x1a541e186e50dde) (w 0x9ec2c6858b0dbe 0x6044b0891d0042 0x20f42918525067e 0x140c40783d68083)) (q (w 0x271a13dc9fd002a 0x20ec6f34477827e 0xf3425e8cbe8aef 0x1f343f145ff8952) (w 0x1bbe03888228cbf 0x37a38cc09d0e45 0x5245a640438086 0x17fe2ff8be68f9b))) (q (q (w 0x23e40a48d950fc5 0x220c435808917fa 0x1a4411c0890baa 0xcf46bc483b801a) (w 0x116417685ba94b7 0xbb61288419015a 0x378c3478d710345 0x2d366f089e10e1e)) (q (w 0x2d6e48b85d31bad 0x17fc08d813d169a 0x94438c8ce305da 0x15dc2a2855b1076) (w 0x1754435483b801a 0xff615a83fc9733 0x27e25f8c9610fcd 0x31863058c4386fe))))) (q (q (q (q (w 0x220c43588f511f2 0x2c02651c0890baa 0x175437881430dce 0x1a4044883b1946) (w 0x1bcc630899e9947 0x21e2630c7fb0fee 0x310e45f8a531886 0x1792578c40f15e1)) (q (w 0x18a4316856f064a 0x1c2439b89270bcb 0x182c2a48caf8e0a 0x21bc4398cbf8a4e) (w 0x16c6c24cd190d6 0x2c6c41e891d0042 0x222c40e88ab1b8a 0x11dc657860b144e))) (q (q (w 0x38418585d31886 0x264c387868f0286 0x1c244938d9d0e0a 0x1c6c47c4caf8a92) (w 0x1c1c3ac8caf1106 0x1c6e0a18cd10a92 0x27f413d8a371abd 0x371402080850f4e)) (q (w 0x23c447780e10bb6 0x18ba020c8ab103a 0xdc419f837b18be 0x147c13d85fd0f4e) (w 0x22ac478840f082e 0x195419e862e995f 0xe8a67bc60f18be 0x1b9467b837b0546)))) (q (q (q (w 0x1164053878108e2 0x22ac40e88ef195e 0x1c142a685e508be 0x273c39c89270d9a) (w 0x1a1c34489110d86 0x11dc64381810082 0x23e444585d31886 0x148c29485250a4e)) (q (w 0x33442a283c90e36 0x1c922f2c14300d2 0x1e8c4fe827b146e 0x149c14b8bcb1176) (w 0x240c309837f0ba6 0x179444388f511d2 0x15141e4806919a2 0x20ec2f185770286))) (q (q (w 0xf2603485451946 0x199415785c50be9 0x21a46ec8973068a 0x17d61bf82348bcb) (w 0x30ca332c5270c16 0x21e41a2827b0b8e 0x9ea2e3c8810f1e 0xd1440f88bf13ee)) (q (w 0x171c33288f11bba 0x23e22e3c32509de 0x171c2e988830cca 0x171e192855b00d2) (w 0x1b3c157875915e9 0xdfc1a283a1184e 0x240c3d189730a4e 0x1a42e3888711d2))))))) (q (q (q (q (q (q (w 0x138c26f84ef0aee 0x15742f283250286 0x40c4ff8d010426 0x138c58084df094e) (w 0x1a42f181430792 0x15dc651883b0a8a 0x174c17688ae8793 0xad4109828e8abb)) (q (w 0x17962e28ad28b8f 0x19961718657017d 0x231c38dc5d50111 0x231c2ae88069077) (w 0xc7a2aec5770ab6 0x231441783250cca 0x233c1bf88cb0286 0x29e2332c87b10c6))) (q (q (w 0x27f413d89730b86 0x138c62384df101e 0x174c2f288af0cca 0x1a441d855d0286) (w 0xf2446388c50aee 0x1df402187a284f7 0xf261bf89848087 0x2182332c1031615)) (q (w 0x30324b9c86b0ba6 0x17fc3e6813d1222 0x2b4e63088068f9b 0x1a400688231075) (w 0x4f45a6855c9047 0xbb42ff811b0292 0x1b400688230e32 0x157613d855b0aee)))) (q (q (q (w 0x208c38c82ed0f99 0x34036855d09de 0x15762bb855b04f6 0xdcc19e825512c5) (w 0x1b5c32d83a106e2 0x26142b186170e1e 0xdfc29389f90a92 0x32fc44547198c26)) (q (w 0x33423e6c883110e 0x317a38cc30b0e32 0x18b4317852506f6 0x249c366883d16aa) (w 0xd1434489110f4e 0x84c0c880130082 0xc8c0c487eb064a 0x2242f285e9063e))) (q (q (w 0x22ac48188730baa 0x23bc47c88f1103a 0x5ac2bb87cd0e32 0x110c07f80e1002a) (w 0x2b4c08080f917ce 0x10613d80690aba 0x218c305837f168d 0x10443d88cb119e)) (q (w 0x1a456980ff01f2 0x178a020c55d04f6 0x13bc5638b010202 0x1514034855d0082) (w 0xe244c2404184f6 0x62649f837281f3 0x2aaa13dc9230e1d 0x104703455d8912))))) (q (q (q (q (w 0x17a62e988f68bc7 0x178c23b88bd0082 0x5c67185e288ef 0x17a445e47198082) (w 0x10423b87188bd3 0x1c662e988bc88ef 0x1c642ad82ed002d 0x1042bb85e311ee)) (q (w 0xe8440d837085db 0x15222f1c6d50d8e 0x1c2c1d3c51b074e 0xdfc29385e30dfa) (w 0x50c4388181120a 0x1a444484770fd2 0xbb602088cd05da 0x29fa23bca2d17e5))) (q (q (w 0x1c660038bf50952 0x28ba3e6c0071681 0x172c636481b816a 0x20ee035845a9047) (w 0x298a08bc1170331 0x20f6532801518ae 0x248e1dc83bb08a9 0x3624191813506d5)) (q (w 0x7dc0f981e503d2 0x3d61a980f4826b 0x28b62b385690be1 0x2fe24f4c0ab13d1) (w 0xf845c48a8903d6 0x1ee460f8860945f 0x90c1d44a7f8fb2 0x2a260b58a4e8753)))) (q (q (q (w 0x2aae1dd841714f5 0x2a4453c83b908a5 0x295427d8aab1346 0x13ee20c8a2e88a7) (w 0x347a563c8311346 0x24f46874ad389fa 0x2c2e01e86da95eb 0x284c0f281f30b49)) (q (w 0x8d20f9ca1303d6 0x8d22d2c38f0c16 0x18e431983250c12 0x2d1e1f18b729683) (w 0x80c0fe8363140d 0x187c1b18638969b 0x2c365898b0d0b26 0xbda5b9c0ab0e05))) (q (q (w 0x6a2084c109059e 0x2e260a382f78162 0x21025fac37f07d9 0x332c4674a5f94be) (w 0x310e2e788fe981b 0xbe017802b09bd 0x315e43085cf10d9 0x1e0262fc1810a35)) (q (w 0x2a8462f4c618122 0xbc1f44ca3923a 0x32be0a4896509be 0xfb60bb838907d9) (w 0x30c265fc5cf1169 0x17e42fb859f0b8a 0x1cce21b87329863 0x332e43c85d31105)))))) (q (q (q (q (q (w 0x334645785d3118d 0x10f621b843d14f1 0xb92671c3eb17ad 0xa9c3bc42e581f6) (w 0x35861a98cec99ef 0x23f2545c4071515 0xaec1494d698b9e 0x256e4ad88849adf)) (q (w 0x2d9a6bccbc10749 0x8742c34b6798ce 0x130c57c4d8587ce 0x9446ff4d99897e) (w 0x36762e788529b37 0x17c2536ca6d0351 0x36646404dad8b3e 0x294c45e4d9995f2))) (q (q (w 0x3264512872a94a7 0x2f5c29d8b749b6b 0xdc451288349b97 0x11242228afa944b) (w 0x684223854a95f7 0x1bfc4c9868f0e0a 0x2d8a57dcafb0a3a 0x28725b1c32318aa)) (q (w 0x2fa41918325059a 0xac6814a1d8436 0x27c64f880889a07 0x2eba6f0c2910111) (w 0xd5c4a34de38b3e 0xd745d98de29beb 0x1eca5d9c1fb0b3e 0xae40444de38362)))) (q (q (q (w 0xfb629783ec9c03 0x21aa703ca8709b1 0x2c0a704c7bf0712 0x13f431b4cbb9976) (w 0x383601682249c17 0x30ba4cbc9971771 0xa421abc35d06ae 0x34a21aec28f1ab2)) (q (w 0x150a5dcc19f123a 0x34a668f8c7b0e66 0x28ba6acc0910345 0x268c23e809f171a) (w 0x24e44ba447d94d2 0x1f3601587cc9273 0x28ba707c5271205 0xc1467a402f805e))) (q (q (w 0x1b92708cb131b42 0xd8a709c4e709da 0x5043794e15860a 0x38664c4854c9c2f) (w 0x386e4b08913172d 0xc9414b8c690111 0xa7e1d1829f0742 0x31a61a38c970c6d)) (q (w 0x35d60b68d7517e5 0x340270ec09f08b5 0x50c4fd4e1f85c6 0x2ef60a58bbc93f7) (w 0x18e431b859d15a9 0x1184292854a95ab 0x388608e865288c3 0x1df2711c23f0cad))))) (q (q (q (q (w 0x325c6634e258576 0x3c436d4c97868e 0x39436d40f1895e 0x7411940e58972) (w 0x2cb41378aae803b 0x1c3738be68467 0x1b6e70c8368895f 0x31d2373c48f1201)) (q (w 0x138c2484e198b8a 0x38a604289529c4f 0x18e41ff8b170641 0xffe282835309be) (w 0x1bca58bc1850de5 0x23ea715c133025a 0xd546134e2d8ba2 0x175c45d435586b6))) (q (q (w 0x38be2eb883886b7 0x1a2718c5cf11f5 0x174441c4a5994b2 0x38d60c088ca9c67) (w 0x309a59ec00d1679 0x149c28c4e37868a 0x38ee235854a9c73 0x35fc71ec0ad03d1)) (q (w 0x39060a587fa9c7f 0x149c43e852f1bc5 0x390e10d85869bc7 0x39160a381410ff5) (w 0x2c4a550caa10a3d 0x2ec2723c5930f96 0x2466c4bb183f6 0x3e2408009801e)))) (q (q (q (w 0x116406f806504e5 0x37e16b886c80cb 0xdca139c5931b45 0x297a240c26104b6) (w 0xb5c4e54a5f9782 0x39264bf808899b3 0x2582725c59d0bf1 0xdca726c1811542)) (q (w 0x2ee44314e4f9332 0x4f45f4407b80f6 0x1054375824a9773 0x95c02f8421082b) (w 0xdd41b88c5f0a3e 0x1cfc39e865b0dfa 0xab212bc1810c0e 0x327405c42ad849a))) (q (q (w 0x17da210ca030426 0x149c2a446eb8912 0xc061808bb49ca3 0x18e2573cae71ca1) (w 0xa3a5dac6331c2a 0x152a706c2911c1a 0x14a428e4e1588e6 0x395610e8d7e9ca7)) (q (w 0x24aa118c2311691 0x17dc2f882970b12 0x1b343a38ab69257 0x2d2653d8a54956f) (w 0x271a23bc37d08ed 0x5dc7294e578282 0x1cc630587309ca7 0x396623784711375)))))))) (q (q (q (q (q (q (q (w 0x396e57e84fd1b31 0x33c01381630089 0x10342c2845b0472 0x14342cc83dd0c72) (w 0x116519851a804f 0x327414a809d0595 0x58e48a83a0819f 0x10360a1814b0e05)) (q (w 0x1436438833110b5 0x2456464818110d9 0x28ce19283af1369 0x265272ec999183d) (w 0x1b42024995856a 0x2dac4b280b51592 0x2b260fd80b5068e 0x397e05a85b908b1))) (q (q (w 0xa4c65485b908b9 0x397e05a8e5f0bde 0xa542028ca90d35 0x2d42c98ac91cbe) (w 0x100c24e440583f6 0x7ec20485a08807 0x2da224ecb9d0c6a 0x2bc60c08ab315e2)) (q (w 0x3682714c11b1c51 0xcc43d189010a16 0x22944748325065e 0x398608d89529cbf) (w 0xa540444e6391d2 0x389e08d8e269ccb 0x399e197812313e5 0x2f2734c32f1065)))) (q (q (q (w 0x375205ecb8b146e 0x18725c5c34f068a 0xabc05f461d9216 0xe8c4c78d669bab) (w 0x116c2a98a0a931f 0x39b626084a89cd7 0x39be4428d910745 0x39c65b78e6d0c6d)) (q (w 0x235a739cc870fb9 0x29a2236cc3f08da 0xae465e4e758832 0x30fc34281a29cef) (w 0x30fe54680ad010a 0x21cc3e38db90fd5 0x39ee6f880889cf3 0x228273ec923111d))) (q (q (w 0x32a42fc4e7f84e6 0x3a0e26a8e6a9d03 0xadc74183171475 0x3a0e034821b0516) (w 0xc8418f8be918b5 0x241a62dc069069a 0x22c2483c8b90436 0x69c27e87d91c06)) (q (w 0x161c2da89dd115e 0x135431a84090b42 0x30ac63482ff09c6 0xd3450382b70562) (w 0xe5c07d888f0236 0x37a41d745a180d2 0xd3443089070b42 0x2e722d0cc5b00d2))))) (q (q (q (q (w 0xebc6f48cc3060e 0x241e034834d1a0e 0x330c5ce861f1d05 0x1a41a68a070436) (w 0x330e1f08e6a973b 0x27bc661802b1c79 0x3ec63482ff093a 0xd345ce8397193e)) (q (w 0x168448382b700d2 0xeec22e449d98b6 0x10c422d45a18772 0x15f4735443188ba) (w 0x1a41a687630c6a 0x10c459a83d6920f 0x29643b185990afa 0x1a41a685a1140e))) (q (q (w 0x141c2bf89068b33 0x16646f588d703a2 0x141e0348089008e 0x141c581823d1a15) (w 0x8f618d8069069a 0x141e0348bad120d 0x1d8c31a857d17fd 0x15f62d0834d140e)) (q (w 0x15f430f895713a1 0x1684034834d140e 0x8f40fd82230a0e 0x72473d42238062) (w 0x24bc58181f90732 0xc6c0448047069a 0x268c63f8b28847b 0x1ac6f884fd1c16)))) (q (q (q (w 0x281c0d380b70022 0x8f2283c031069a 0x141c4978c6f060e 0xc6c0448047069a) (w 0x7440a1880a847b 0x27c0188089008e 0x88e0348223047a 0x8f602381d11be1)) (q (w 0x382a283ce5d1581 0x371c64f457d92d2 0x1a41a68b790b33 0x8f60448223047a) (w 0x3ec034834d0af9 0xd346f4823c8afb 0x3252111c22300d2 0x88c11ec06909fa))) (q (q (w 0x361c04480471be2 0x3352111c49d0112 0x46c283449d860e 0xd341cb8321059a) (w 0x241e27e8c688c6b 0x25a4663857d1be5 0xd341cb832101f6 0x15f61118069008e)) (q (w 0x1b7466385ef0591 0xd3418d82e305fe 0x52426a89da8593 0x187c1a68a07146e) (w 0xc473f8951198e 0xb14164831f043e 0x2c0a164c34d0bb6 0x2de417d8307198e)))))) (q (q (q (q (q (w 0x33ca164c34d0592 0xc7c581803104d6 0x37b41358cba8063 0x281c3128b790062) (w 0xaf43104031869a 0xb241a68a070062 0x88c044857d00d2 0xb265d980688063)) (q (w 0x2c0a018c2230062 0x1b0c53f82cd1972 0x1f640498db90d0e 0x7240de87b900fe) (w 0x22fc034834d03a2 0x22d444780890446 0x22c2049c03110c2 0x2240188093008e))) (q (q (w 0x317c2fe8d668063 0x273c3ac83710127 0x25840c086870d86 0x69c18f42ff8a4e) (w 0xdc412382cd0522 0x13b4258457d86e6 0x30846b3807300ee 0x1bf43858757032e)) (q (w 0x15f436386c10d02 0x1dcc3ca87b91b2e 0x22cc0dc81b5035e 0x2da22bec8af0a4e) (w 0x355c22f831f0236 0x214148800f15d6 0x15f43ec818105fe 0x32f445d88af0a4e)))) (q (q (q (w 0x22fc1a688b1111e 0xae40348b7906ee 0x15f6111803110c2 0xd342be859f182d) (w 0x88c01882b900d2 0x12745bc457d911e 0x88c03480310572 0x1ac636449d8afa)) (q (w 0x9c41338a4b0172 0x18d410c849d185e 0x6f43dc807f0fb2 0x341c0e888bf0392) (w 0x32f4034834d16f2 0x218411180310572 0xd34034449d8afa 0x24be053845a8afb))) (q (q (w 0x58426a8ce903aa 0xe4418f8ac90ec6 0x27246ab8301060e 0x1a415c857d1a0e) (w 0x17dc2288c6c92a3 0x30bc1338a4b04e2 0x341c4e48cbd12a2 0xb2616482b90afa)) (q (w 0x170c6588cb30b45 0x12142fb8743197a 0x9c403f8c2f060e 0x12140e48e7d0bee) (w 0x15f44e48d070592 0xc415c8cbd093a 0x38744ed40318446 0x88e1e885ac80ff))))) (q (q (q (q (w 0x9a164c1391509 0xf3c624402788fe 0x11fe0088b3c879f 0x187224ec2731c8d) (w 0x28b453c457d997a 0x187668f8af88b5b 0x1c424a8cd1f1935 0x141407a47118336)) (q (w 0x274668f8ac681eb 0x422229c48508a5 0xf2c21e41098702 0x2610280088703) (w 0x1372102c1df0ded 0xef456a443d8206 0x8c62af82308def 0x3c203fc00500fd))) (q (q (w 0x101c51d40f1876a 0x28ee68f8d988abf 0x16ea258c5630961 0x1ac63685f30af6) (w 0x93414785c50dea 0x18940204a59855e 0x42619481088083 0x10f2194c3d30701)) (q (w 0x50c25740fb81f6 0xf4e09e83fe8703 0x305a1ffc2b10841 0x4cc62644218b26) (w 0x12be52387ce8267 0x20da523c2971aa1 0x5ac1b94a79866a 0x2a1668c8aba94ff)))) (q (q (q (w 0x30046f686210639 0xc76034834d0c4a 0x33fa55dcc610fd5 0x363a564c0310886) (w 0x1f9431a8ad58436 0xc43e0886d11fe 0x2b240e481bd00d2 0x18d42e780308c6b)) (q (w 0x2be66c780308c6b 0x2cd668185b50b0d 0x2cd259ec5d70061 0x2fa44f78b610066) (w 0x1a41a6821b1a0a 0x1ef257ccaf91592 0x46c0e28cc50a0e 0xe5c19081b9059a))) (q (q (w 0x21940608069069a 0x1a41a68598966b 0x22402388dd166a 0x37a45bc40478c6a) (w 0x11e034834d008e 0x37442e78c3f0fc9 0x2e3403184410a42 0x169c2d98a57151a)) (q (w 0x126463484d50b0e 0x11c68382b71856 0x110c1cb83210236 0xd343128c010062) (w 0x34008863500d2 0x2b2456a8ac915f2 0x123458a40478062 0x29642fb85bb0836))))))) (q (q (q (q (q (q (w 0xc742ce85c5049a 0x2ecc01884431a16 0x11c15c8d070ab6 0x1a41a68b3d0112) (w 0xc42218d2e872f 0x22402382b91a0e 0x106e034834d167a 0x34424d80f503a9)) (q (w 0x292c13885f701aa 0xc422181f9161e 0x2cf404482b91392 0x3460238069069a) (w 0x34044cf8c210e19 0x2b3c0d189110e0a 0x21420d8b3d0112 0xd3418f811b1982))) (q (q (w 0x5840ea809d00d2 0xc1c18f876309c6 0x2244e483991aae 0x11c034834d167a) (w 0xffc18e40d581a2 0x330406a81c50722 0x2244e480310886 0x1a41a68047167a)) (q (w 0x1ec4fa40d581a2 0x28342a4870f0d1e 0xc7c3b1811b09c6 0x355c1c88301060e) (w 0x3541488a031a2a 0x3004018844301a2 0x22415c89c90c4a 0x1a41a68047167a)))) (q (q (q (w 0x355c69640d18836 0x30041488a4b1a2a 0x6bc51889c90c4a 0x2cf404482b901a2) (w 0x3560238069069a 0x69c18f8d57072d 0x2cf404480d101aa 0x3460348047069a)) (q (w 0x396c590848b0ded 0x6f405c801109fa 0xae40e883cf1a0e 0x189460080310886) (w 0xd3466080d1008e 0x9cc65b403180d2 0x1894600821f17ee 0xae40688069069a))) (q (q (w 0xc6c48340d5808e 0xb0c15e831d00d2 0x8f406a804701a2 0xc437a40d581a2) (w 0x3545bc8267008e 0x28ec57e403180d2 0x28c41a040f589fa 0x7241cc8031069a)) (q (w 0x3540348b7905f6 0xe64135804701a2 0x3440e4804705f6 0x58603480d516f2) (w 0x34210fc2730841 0x382a11ec06919a6 0x8f42cf831d060e 0x3545bc80d1008e))))) (q (q (q (q (w 0x2c0a068c069069a 0x87c06881f90062 0xd3402380d502c2 0x2f44349403180d2) (w 0x290c72840478536 0x3463a6851a80d3 0x3563cb81231091 0x24143d386c910b1)) (q (w 0xcfc438416191ba 0x2f143e9423d8f1a 0x99e3ed87d10fd6 0x1f64457818110c1) (w 0xa6e1268e0c84e3 0xb0e68d8b570341 0x63a11bc2371611 0x3405c406780ce))) (q (q (w 0x12bc3f442fb800e 0xc6e286883e860f 0x214c442833111f9 0xd061988b96863b) (w 0x1da21a6c1230855 0x99c3e987e5054e 0xe5e29388be84cf 0x2663f280991171)) (q (w 0xa4a1ccc3590d19 0xe3c43943ff844a 0x66220dc9e30f62 0x23fa033c06300ce) (w 0x22ba210c7a7156e 0xad46ea4397872e 0x123671f82948883 0x123224cc37f15c1)))) (q (q (q (w 0x86c0978b6104a2 0x1bba097cbe91a0a 0x6242a5448d890a 0x9c41585548313) (w 0x1214111849d0f96 0x149c445450d8b26 0x181c16689b28b33 0xb2a2cec5570ab6)) (q (w 0x2d45268c6d04de 0x93411b82ca8c4b 0x8de01880dd0c4a 0xa4c23f803503cd) (w 0x1802312c0b51372 0x18d667f810107c6 0x10643f68149046d 0x18d4002806d13d2))) (q (q (w 0x33fc05a89df0c4a 0x39ac26f42378202 0x18040c68147035a 0x40411b8a8f0832) (w 0x18964878cff016a 0xdd41bf82d71205 0x33ec481463586e6 0x130c4858b2e8d27)) (q (w 0x1ac615a86b08987 0x33a377c5c31b59 0x119429840cf84a2 0x193a232c5490a9a) (w 0x8bc3218bd104be 0x81237ac3a30742 0xdbc02e870d84aa 0x4102474d86e2)))))) (q (q (q (q (q (w 0xbd42b1874b12c6 0x1e1419f87e88003 0xc7c676814905eb 0x52466b4763864a) (w 0x9761f7825c9057 0xf6c51b883b14b9 0x241e216897c9077 0x2224bec21d0529)) (q (w 0x1ccc2ea89df9b7a 0x1f8c2aa8b070866 0x15453e443389fa 0x65c28e84a3084a) (w 0x1a0437e873b0c0e 0x1b1c3628575041e 0x349c1c4872b1396 0x18dc19287d105ae))) (q (q (w 0x2f6426487a90fb6 0x1fac3f38b9107ae 0x10cc54185550a42 0x1f243eb87e10f9e) (w 0x30c2107c7e30886 0x387c17e443398d6 0x105c60c49f588b2 0x1f84219834713ea)) (q (w 0x1f8c38d820f0fae 0x1f4c55487a88867 0x164c261851293eb 0x1d6459d87d08987) (w 0x1b3436786c11326 0x130c3f2829f1407 0x1f4c1c787db0fce 0x1fac5eb87a90062)))) (q (q (q (w 0x27d214fc7e10fae 0x27d63e98785067e 0x1da4044829d1321 0x1f4c09e81cd17d2) (w 0x1fa43ed83250062 0x1d8436b89f50742 0xc43e9838f106a 0x1f9c3f487eb0f52)) (q (w 0x1f5c5eb8521053e 0x62c4d1429f8fc2 0x2ca2521c4bf150e 0xb5c6da4a4b89fa) (w 0x1fa452ec7d114b3 0x1f6c5218a4b150f 0x1f9c3e78bd70f52 0x1f843eb87eb053e))) (q (q (w 0x130c5434a43937a 0xa7c3e787e71486 0x2f5c3d487eb0fb6 0x1f9214fc7e10fae) (w 0x29743e74a438b9a 0x2f5c3d487eb0fb6 0x1f9c3f087d70fd2 0xff416481689497)) (q (w 0xa5c3a185a3048a 0xf5c28484cb1322 0x27d41d08329064a 0x1d8404487e50dae) (w 0x20d42ea89e10b9a 0x292c01887d3071e 0x1fac3ed85210fd2 0x1f843eb8bd70f52))))) (q (q (q (q (w 0xb2614f87e30fce 0x132454a843313c1 0x1f843eb82c9053e 0x10ce1a98d4e87fb) (w 0xe824fac4fd0591 0x27d431b83251406 0xb243f387db07fa 0x1ea401887d3071e)) (q (w 0x1f843eb87eb17ae 0xff614f87e31486 0xa7c3f0ca430fc5 0x28ec242820e9407) (w 0x27d41fe82c9053e 0x173467b420f9406 0xb262e98794853f 0x218c0b78d270f61))) (q (q (w 0xdf443c416f9a32 0x226452743fd8f72 0x1aec34386c31a1e 0xcbc43d48998d12) (w 0x369442449f58f2e 0x292e2718e509407 0xf844ec4a5d808a 0x17342e887bf0112)) (q (w 0x1ebc01887b293b3 0x22f2543c335067e 0x2a1c3c14a8d9ad2 0x31d421c8aae950f) (w 0xf5c51b8e4a8873 0x2b260428832956f 0x25c2567c3f301c9 0xf8428184f9082e)))) (q (q (q (w 0x4ec3fd4ad58922 0x2cac1b94ae18262 0x916122840a95f3 0xf84205c4190e69) (w 0x196c1b74b07945e 0x60428f4b098e1e 0x1f9c56c88d8962b 0x146ff871895b3)) (q (w 0x10cc0e943e587ca 0x244c48e44338992 0x1c6164913972e 0x2c842dc8af69643) (w 0x2bde05982191afe 0x1e02595c4fd1779 0xac3234b2f811e 0x1f8c6ca88c68c8f))) (q (q (w 0xf8c5288b8c966b 0x28b60058a2d177a 0x32f42a6832504f5 0x2e3444088d3140e) (w 0xc40058bbd09c6 0x28b423d845f1656 0xdc06d845a84f7 0x2ef40a583e31416)) (q (w 0x2cac05982190526 0x9ec48780db84f6 0x86c3df427b87ca 0xf962e885cd0112) (w 0x28b632185df0a95 0x1ee20fdc1fb14ed 0x17342e787bf160e 0x4e459047b78f6e))))))))) (q (q (q (q (q (q (q (q (w 0x124409d87b694ef 0x17343d687b90f7e 0x369c595c5d10b9e 0x1ef450683fb09c6) (w 0x13fc5954b3d8f8a 0x1edc5db828e9657 0xf944ec8af70b6a 0x176c13a85d10f5a)) (q (w 0x17343df85cf0f72 0x343c713862c87cb 0x1cfc39b86bf0e8e 0x1ebc3d882d70c06) (w 0x9d4543855707ca 0x173c3dc87c51656 0x2cf42e687bf0bb6 0x2dea1f2c7c50c16))) (q (q (w 0x5a2f3c5e10bce 0x254a3d6c1470282 0x26245cb47b7814a 0x18846778c149313) (w 0x10c621883d68c43 0x167e2cf8aed0c71 0x1c0a4ecc1411585 0x30142184a878ba2)) (q (w 0xe4c009443187c2 0x38ec3b743918722 0xe4e0db81b310ca 0x51c0d481af102d) (w 0xe601c808c95db 0x1382034c4ef00d1 0x22c0be408d834e 0x359257bc1a3033e)))) (q (q (q (w 0x104c1254b2b97b6 0x1a441b9851d0d42 0x1b3430b86c11326 0xe3c19f8aa9194e) (w 0x1f2c5a04b3d82ee 0x23d44ea859311b2 0x1a4c59e85d31202 0x23a447388151196)) (q (w 0x221c1c78191114a 0x1e8c13b886f1206 0x2147314b3d9c62 0x24445abc19f0342) (w 0xe8c2e786cd1176 0x2a43794b79910e 0x175447a4b7b815e 0x2eb619a8900973b))) (q (q (w 0x48c50b833515ad 0xf420f847495af 0x31c06486e100c2 0x9f460d81f1143e) (w 0xdb41c2820d0412 0x34dc18982d5059e 0x1434480833515ae 0x1aec33388fb11ea)) (q (w 0x1a2c45d85d10baa 0x48c04786870d12 0x1f0c50d8d270bae 0x6f40e487a30fce) (w 0x239c4518815039e 0xc442a88a511d2 0x21bc3be85451196 0x2bc2030c1d11072))))) (q (q (q (q (w 0x48c1f080c79c1e 0x22ec01888550f46 0x74646c85d511ea 0xf8456a811b018d) (w 0x23d40e888a511d2 0x1f9c2e885d511f6 0x2364465886f1072 0x2bb2030c8bb00c2)) (q (w 0x12f44ec40c78162 0x25c4055802f0de6 0x31c5fd85b314d2 0x175447d88f507c2) (w 0x23a445d80610ba2 0x175c0188839114a 0xe743a540619072 0x27a45098a2e83a3))) (q (q (w 0x15243f384e30413 0x23d4488870b1a4a 0xe942ea86cd0daa 0xcbc4658839114a) (w 0x83603088870f46 0x240c57185bd0dd5 0x23ec244820d052e 0x221c41c832f0ba2)) (q (w 0x1e8c4658e0f00c2 0x2742106c83906b6 0x83443742d589c6 0x574071810c841b) (w 0x8c41fb861502b6 0x1a4316866f1552 0x24045e88047067e 0xa5c14c8aaf1206)))) (q (q (q (w 0x232c41c88e7102a 0x19ec36b856d0bb6 0x249c38387590e1e 0x18444385490e12) (w 0x182431e8902808f 0x24045968cc70b7a 0x11c1d28325067e 0x1c3c38386d70eb2)) (q (w 0x383c03088870a92 0x20e42448b9d1196 0x25a2023c8391c5a 0x3684581863701f6) (w 0x309c1198b9c80d3 0x12242cf8069068e 0x13bc4808e3311f6 0x1e8c41c804709c6))) (q (q (w 0x20e41ad820d10aa 0x36845d882c6808f 0x2abc1198069998e 0x221c192833f1202) (w 0x20e42ea88f500c2 0x8cc50a806881f7 0x1c7c4df4069955e 0x2404316862f096e)) (q (w 0x249c385854900d2 0x3ec1b486d10daa 0x117c237847105aa 0x221c3d188e71146) (w 0x23ec023877d00c2 0x20e42ea88f51c66 0xcfc27786da841b 0xdb629388ca8533)))))) (q (q (q (q (q (w 0x11d648183858a96 0xc9466384c51b41 0x11d438786d706d2 0xa644808069146e) (w 0x23a42ea88f5041a 0x221c3d18839114a 0x23ec023877d00c2 0x186a106c8bb1c66)) (q (w 0x19c43a0810d096a 0x38c31686e50dc6 0x56c0ae89010972 0x11c416a80690a92) (w 0x239c451845f08de 0x19dc493803b03de 0xda436a870b0da2 0x1df445d85d511ea))) (q (q (w 0x23ec717820d0676 0x20e43d180471c66 0x1c2c23a8061110e 0x83419d83690daa) (w 0x20e4023877d1c5e 0x11e3d18061110e 0x20e403080691739 0x17544e888f480d3)) (q (w 0x121441c84e301c7 0x26fa0aec04711b2 0xe3c39087c319c6 0x205429086430ea6) (w 0x20e445288e911ce 0x23a42298061110e 0x240c2de86cf0eb2 0x18bc11384850ffe)))) (q (q (q (w 0x221c1b486d1124e 0x24040ae883900c2 0x1d0c163804711b2 0x18bc3ff85890b8a) (w 0x249c034890102ba 0x1df441c83690da2 0x23642428061110e 0x1e8c24280fb008e)) (q (w 0x20e4716804711b2 0x20e2034c83906b6 0x2364249855101c6 0x114a071c069008e) (w 0x38bc45d80e315fa 0x2364034849311d2 0x11e41c8e2d008e 0x232c4818d9510dd))) (q (q (w 0x1a603088871072 0x20e414e81cd0ef9 0x38e0238061110e 0x1f9c0478d7510dd) (w 0x38c0308887036e 0x7343be81c30f86 0x1242071c0471072 0x5fc00e40fb8276)) (q (w 0x32c5e8838d01d2 0xda41d181a30342 0x1b5c34786690eb2 0x149c2a5870f0e0e) (w 0x11a00ec08f053a 0x11e03487e70366 0x221c0aec37f10dd 0xe12106c06103df))))) (q (q (q (q (w 0x8341d186d50e16 0x22ec244877d053a 0x20e42e885d711f6 0x18444380e311b2) (w 0x22ea16ac90308be 0x175c27188f50412 0x22944658e510baa 0xb5403487e711b2)) (q (w 0x8341d186d50e16 0x20e4030888701c6 0x20e4023877d053a 0x11e4818061110e) (w 0x2c1a030c4ef0bb1 0x11c45284e301f6 0xa4c6b78bee80d3 0x3ee1d1888681c7))) (q (q (w 0x1f9a104c2bb11f5 0x68c3f3420d9ab2 0xb344d9811b18e2 0x1b3448886c106de) (w 0xc9404282470742 0x341c149828f193a 0x11c2ad88a50436 0x307c4cc8db885ab)) (q (w 0x236429a854a86b7 0x111c048877d039a 0x34c473187a31176 0x19643858ac11b72) (w 0x86c1b988550d8e 0x11c1488293048e 0x8921c2c16d0712 0x122404180a10086)))) (q (q (q (w 0x94414980c11242 0x10e0238291049a 0x75a1c7cbc90449 0x329411c8a310e86) (w 0xc2c6988043071e 0x173447d829311d2 0xe1447a85d31176 0x1b1c32c8ac10236)) (q (w 0x11c148824706e6 0x21bc481838902da 0x2532021c7e70f86 0x1bcc61383a105c6) (w 0xc410c8213110e 0x2b0408d804310aa 0x94412686590d9a 0x91c1b986c70d82))) (q (q (w 0xe2402382910526 0x240c3e187e702da 0x1a4c6a1404390de 0x1b3422c89931196) (w 0x221c0eb83a3090a 0x173447d82b90576 0x11c47a85d31176 0x1f0c3f382970712)) (q (w 0x389447d42139206 0x398c45d8b790df2 0xe8c36689111582 0x5b41c480470736) (w 0x1a4c1844239852e 0x398c5608687070b 0xeac47d85cf1176 0x221c15c8cdb075a))))))) (q (q (q (q (q (q (w 0x23a402182130472 0x1f9c0b68903008e 0x309a021c86f0f86 0xaac1d683ab070a) (w 0xa5c1d188870562 0x240c3e18389008e 0x32c01d87a28427 0x177c2f081cf040a)) (q (w 0x190c46c825900a6 0x239c3498e15032e 0x1f0c481804704ee 0x170435287288473) (w 0x14c03b83858496 0xe3e0cb864304b2 0x1df411c83ab8d26 0x1d6433f8277014e))) (q (q (w 0x2444382868b0cce 0x5b434386c306e6 0xb3c0238db90712 0x2141ad803110aa) (w 0x1ca211cc9030f86 0x10bc03c85c10cc6 0x190c1c7825900a6 0x22ec2e78693032e)) (q (w 0x1d6433f82770472 0x5b434386c306e6 0x2146dc89030712 0x1e602387c30fce) (w 0x92c060804d0171 0x9dc45d85cf0552 0xeaa11cc255008e 0x8e4053877d054e)))) (q (q (q (w 0x8bc34886a10d52 0xe8c1d0825505d6 0xa3c0168079110e 0x1b341b982470426) (w 0x244433f86c30eb2 0x2146dc835b0d0e 0x20543f3816d0086 0xe24023827711ce)) (q (w 0xb6481886f0f86 0x1b3c33f8759071d 0x91c14882970746 0x2a0446c404384ee) (w 0x190c06285bd0a96 0x1a043858757032e 0x11dc36386c1052e 0x11c1c4804306e6))) (q (q (w 0x16c4375404391f6 0x1c8c15d848908b2 0x232a03cc047016a 0x1df402180c582ee) (w 0x21bc3e1869300f2 0x11c01680b51206 0x2eb4189404391f6 0x1c3c2de86bf18ea)) (q (w 0x1e6481854b16fa 0x1e2109c24f08b5 0x23a4109845f1cc2 0xa4c103803110aa) (w 0x298203cc0470572 0x17cc1b9894902d6 0x2df438785bd0cb6 0x116a109c3890a96))))) (q (q (q (q (w 0x1e4109845f1d02 0x23643d182470d26 0x6f40da82910526 0x10c44380310572) (w 0x2d43e1890310de 0x10e47d802d008e 0x1e614b82b901f5 0xe8c2a58ce1110d)) (q (w 0x264c36b870501f7 0x1d5428e85df0dfe 0x103c465869302ee 0x11c05a838908b2) (w 0x84e48187c3052e 0x96402980770829 0x273c0cb83730a3a 0x3ea029c67f0d86))) (q (q (w 0x232a07dc6cf0e0e 0x110c13b80fb00a6 0x1df43498047018a 0xa5c109845f01ba) (w 0x37648187c30712 0x1df415380c517a5 0x84e0de81bb110e 0x1b0c3ab8b3101f5)) (q (w 0x3141b985e70d82 0x91c10988d90a6a 0x2d402180dd0522 0x21bc3e18389008e) (w 0x221a021c02d1206 0x2cb40dc89011796 0x2c9a06ec45f099e 0x13bc443862f0572)))) (q (q (q (w 0x84e02383351796 0x331c58982bb17b9 0x249c109890118ea 0x16f406e854b0e12) (w 0x11c32086430c12 0x3763e188d90a6a 0x13bc15d8aaf1201 0x152c610845f099e)) (q (w 0x215406e875f0e16 0x38c2e988f50436 0x14d445d804711f6 0x84e3d187c311b2) (w 0x2aa20e8c33103a1 0x240436081d10daa 0xa4447a824713aa 0xa942e987050e16))) (q (q (w 0x26742a582970546 0x6cc443877d099e 0x173c47d8213036a 0x11c47388d90a6a) (w 0x74645d87c30712 0x2d0c2c784f107f1 0x32c066844b00ee 0x228c59e82a50076)) (q (w 0x1b4c33385cf008e 0x221c3d1833f1552 0x2c2c066403b9206 0x16fc01c817502e2) (w 0xec151848100ea 0x1b043ac86670c86 0x1b3436786d30c2a 0x205419f8aa9046a)))))) (q (q (q (q (q (w 0x21bc1c488e71146 0xee44387a31206 0x23ec32086090939 0x174c2e7875911ea) (w 0x2cf203ac8e901f6 0x221c02382a3054a 0xec03a890080ef 0x6f40dd877d00ee)) (q (w 0x21bc1c4802d036e 0x1f0c02188bb1206 0x314240403b8d26 0x2cb448086151686) (w 0x1a4c24c86410b7a 0xec22f846708c6 0x23d447d86c10eb2 0x174c2e786cd0d9e))) (q (q (w 0x221c3be80770746 0x228c0db81bd0376 0xe2401680431176 0xee3e1890310de) (w 0x6d442a80dd0f45 0x22ec2e788fb0062 0xcc44b1874c80eb 0x9dc473861714b6)) (q (w 0xe8437382a3008e 0x190403a8887133a 0x23d436b865b0eb2 0x152c2e9870f0e0e) (w 0x23ec3be84cf01c2 0x14d42e780a316f6 0x22ec01d88d903a2 0x1f0c1c4802d0086)))) (q (q (q (w 0xb6481886f008e 0xa8c32d80010e99 0x23642a489a50e1e 0x1e8c0df81c30efa) (w 0xcfc19e83310c4e 0xee023827711ce 0x5e40be812905bd 0x96c3558af712f2)) (q (w 0x26ec3be87e70902 0x10a40df81ab1686 0x152c3d183ef0bbe 0x228c40a8bcb0a92) (w 0x1b34360891111ce 0x10e5cb86d50e16 0x21ba03acd251195 0x1ab435040779c6a))) (q (q (w 0x16412580eb05be 0xdc424081a1033e 0x1f9c03a807706e6 0x23640e181b10f46) (w 0x1b3448886c10086 0x185430b803b172e 0x240c437804704ee 0x3ac611403b805a)) (q (w 0xdcc1b884810496 0x38412886f28087 0x1bd414b86450522 0x10c36086cd0746) (w 0x68404280870116 0x46c2f18b210cb2 0x9dc47388a3102a 0x240c321804710de))))) (q (q (q (q (w 0xe8c152800080eb 0x1b341b884810742 0x67c34389110d86 0x21bc023827700ea) (w 0x215448186430c82 0x123c24e88d88003 0x174c2e788f511f6 0x203ac8bb11d2)) (q (w 0x2c5a066c86f1c6a 0x36c0a481a9030e 0x3343f38075016a 0x1824016804710aa) (w 0x1904321803b1202 0x173447d403b9206 0x18ea066c8f500eb 0x72446c86c909de))) (q (q (w 0xd5c1aa89010f46 0x1f0c01889c910aa 0xddc1bf8389110e 0x1b0c493870506e6) (w 0x23a434386891222 0x72401640db808e 0x2d40d087e681bb 0x288207dc047010a)) (q (w 0xa8c0108087023a 0x1df40d0819f17b6 0x70c0e387e70f46 0x228c40a802d0362) (w 0x10e4480417991ce 0x341c42a8e5f0662 0xe84117817882fb 0x1b1c36086590d9a)))) (q (q (q (w 0x221c5e9837f06e6 0xc940be417981ba 0x1b3447d88f50742 0xdcc36085cf0ba6) (w 0x11c5e9837f052e 0x1f9c37c877c82fb 0x196401681af038a 0x5f444383730d8e)) (q (w 0xd3446541d19176 0x6bc0e087e70f46 0x714267803110aa 0x221c0e883890f86) (w 0x5e446c88bb02fa 0x2d5c0d787e682fb 0x152c387868f03a3 0x62211cc36d0427))) (q (q (w 0x8e43e183890a6a 0x23ec23985cd11ea 0x236402382b9184a 0x6261cd817d02f2) (w 0x1b0438587571459 0x1df211cc3730d8e 0x1f0c1098473038a 0x5e446c82390712)) (q (w 0x5e446c836d02fa 0x70470c83668427 0x36c0ff81f9161e 0xc4023817d01f6) (w 0x8e610988fb0312 0x7041348c7506cd 0x93e01881ff161e 0x85412780db03a1)))))))) (q (q (q (q (q (q (w 0x5f411c82930522 0x84c47d8189008e 0x7e414d417d805a 0x84e018804703a3) (w 0x7043f38a170f45 0xb410980db035e 0x5f40c4803110aa 0x36e0be88f500ea)) (q (w 0x5f647d836d0bcd 0x107c0c4c25f16b9 0x149c5e8854b0c86 0x232c1d0822f158a) (w 0x1b343ab817d0bb6 0x1b1c36086fd0e16 0x221c5e9837f06e6 0x20540bc88d901b6))) (q (q (w 0x1e603c804681b7 0x240206dc0db1205 0x1a43d14179867e 0xd3c71b406989de) (w 0x309415c8c0e82fb 0x21ba109c047110e 0xbe44d9421581b6 0x93e1bf89028473)) (q (w 0x21ba12cce211c25 0x24bc3be4269972e 0x11c23484731176 0x32a422d429b88be) (w 0x822167c2930553 0x110c02384cf08d2 0x9bc2f68a0e8413 0x2a3c53881190b76)))) (q (q (q (w 0x84c4f383a28233 0x264c36b87050a96 0x232c72985290dfe 0x2d414a8119081e) (w 0x84e0c88297008e 0x221c4ce85351205 0x8242e788fb0572 0xa5c02382131176)) (q (w 0x2e6c48c8ac48427 0x6bc443426f9206 0x46420788cb04de 0xa5c02380b5052a) (w 0x36c12382130f86 0x240c5e288ca84df 0x173c47d82b9110e 0x11c13788bb0412))) (q (q (w 0xf46a5426f852e 0x324065854b00a2 0x1b54333870b0072 0x1e8c4818b9b0da6) (w 0x1f0c15c81ab110e 0x173c109877d11f6 0x21414480d30412 0x5044e381a91176)) (q (w 0x239c451881501c2 0x9bc0b58297008e 0x84c3e1405190de 0x6a471581ab04a2) (w 0x9bc0b5805116f6 0x1bca064c04710de 0x26b41038a57189e 0x21543e181af110e))))) (q (q (q (q (w 0x3243d18149018a 0x1445bd81a90236 0xa5c437826f02d6 0x319c70b4051808e) (w 0x11c02889b904a2 0x91c0b580da818b 0x32602389b910de 0x11c06480c5138d)) (q (w 0xb3c2fc40c580a2 0x152c0d684ce8193 0x240c062870f06da 0x9a448140e18dae) (w 0x6bc443832f01c2 0x90c61340e18f46 0x26cc1bf82f905aa 0x32741268c711206))) (q (q (w 0x86c6838887051e 0x14402388a50062 0x14645d85d311ea 0x14442a80e10059) (w 0xb2028c86f018a 0x852028c0510356 0x2140ce8291048e 0x31602887e7008e)) (q (w 0x1443f380770341 0x31448e88ca81c3 0x1443f380e110de 0xa4412380da818b) (w 0x351c48140e1808e 0x60407080a70efa 0x23ec02887e7008e 0x244438288cb10de)))) (q (q (q (w 0x2e7c48040e1818a 0x394429380690a96 0x1c1407089031196 0x21ba034c0c51222) (w 0x232c2938afb0302 0x1f9c03488bb1206 0x1d64000406980a2 0x29c07d877d0d0e)) (q (w 0x36c1bf82470522 0x232c43785270302 0x1f9c1858031110e 0x240c2e988bb00a2) (w 0x6023806911ea 0x91c465818101b5 0x1443f380470522 0xd7455c854a818b))) (q (q (w 0x36c48882470e0a 0x232c293818112c2 0x1f9c43780c5010a 0x173447d890300a2) (w 0x4023806911ea 0x240c5cd886e8003 0x11c14b82b9110e 0x244436680698002)) (q (w 0x31602887e70342 0xae4028854503ad 0x38600080470576 0x3ac25986270c31) (w 0xdc4321863f061a 0x20540ae886f0086 0xae444382771146 0x1d6436080870116)))))) (q (q (q (q (w 0x1b34488819f0d9e 0x11c15d877d00d2 0x1443f380c50002 0x93c1b840439206) (w 0x92c350864d01d6 0x9dc451881501b6 0x24440cf86c1008e 0x5a207dc0510fce)) (q (w 0x1fb401480e10226 0x1ad416f856d0616 0x3ac00186530d5e 0x91c1bd829506e2) (w 0x205443780db01f6 0xba42ed82771146 0x21415782b5184e 0x31404880870116))) (q (q (w 0x1b0427182bb0efa 0x1b34488819f0236 0xae44438043074a 0x1f9c0008297008e) (w 0x1bdc26e400380a2 0x13bc12c8901083a 0x228c40a80030f46 0x21c04588e911ce)) (q (w 0x138c15d877d018a 0x1b34488819f0236 0xae44438043074a 0x1f9c0008297008e) (w 0xd1c480400380a2 0x1f9c09184ef10aa 0x14c42a5402980a2 0x13ac2728e590ca6)))) (q (q (w 0x21544808d53024e 0xa43d1817d06b2 0x1c2c0cf80031206 0xe9436686d51222) (w 0x239c45188150086 0x309c15c8887052e 0x21c04582af056a 0x11c15d877d018a)) (w 0x602887e70002 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1085430188869361690),(4,8412526041763293757582),(7,72846193220876314833387662),(9,1026919682631073939),(11,1116972981198831736),(14,170157800778035604002412226907182364614673),(19,1121523315909451977),(22,1278066),(23,8523368653385798639754),(24,1581239),(28,82209907568657337927475207),(29,114852159135405481247817745),(31,14564114486),(32,1035928528602734689),(34,12766119758996068589594),(35,1425522),(36,128103306305670),(39,2535548817783202240660741470543901),(40,10671243361),(41,69287875487300939246086667978653515793),(48,4464621025926280839193),(50,586846450401634976841080094856),(51,544750442628967482334200848523),(52,175938034614369),(58,16107061351),(59,7650664475),(60,1441284383788908604),(61,157240632008726),(62,113812742217867),(63,7674777888649368551563),(68,1425454),(70,115462009774223),(73,517286689366230118061172669833153459150879),(76,8855364983772758269967),(77,1582191371073917348503010435743750),(80,114363102011527),(94,596756015529632172603612577935),(95,1026919683100868776),(99,113812406788231),(100,72845455409661261185933454),(102,16108011634),(103,72542633514826559015665803),(104,3394610782210705539086),(106,819738701105192983),(110,15101075570),(111,1080927140004159539),(113,72846045561347634380341390),(114,16617236399593237087901235419493253126),(119,282270278373146871828672757766),(120,2028471242300489109506482273075206),(122,9187514500330670375112),(124,309521584070576447957808668701),(131,932352336927637648),(132,126034796605192810220724249),(138,126454038126616),(139,4462655056206179551408873255616652),(140,62569364446896191171780767),(151,571990867219176207610987880582),(153,788217356300263559),(154,614076899472173896322188918918),(170,2332724719933924086383570313297926),(172,113261912318006),(176,113648177637742084650664052),(177,2398346976348290105366),(183,86871887831067),(185,1121528814205788361),(188,1116955384113209369),(196,33853944681719847845167138),(197,8412728724089973891266),(232,1035927981665935533),(242,873790146729820294),(243,873792345753075846),(244,873796743799586950),(245,124804368777350),(247,105561505808445),(248,14905419600110310195234),(249,5030631862747612108302154076405898),(250,873793445264703622),(251,873797843311214726),(253,1080969475833340048),(258,30225064158939170161885194),(262,10552249241580452626449),(263,1013431425616298014),(264,10847144907794660253719),(271,1121528813870055600),(272,8523413684433464967302),(273,132506722246861),(274,1035927981128999046),(280,277330306866150144393750085666),(281,1121528813870252205),(282,4612208486566060326968),(283,72544035629520591403606171),(284,8523229028602338467990),(285,109962371203209),(286,1116976274834145337),(289,1040455771153162409),(290,128102769434758),(297,95669055742090),(299,2332719768173730046861926101008415),(302,3166841946426044148030950735741819418986127386),(306,1026919682966642856),(307,72542633438249967422144542),(308,1441220607886237752),(309,1121528813870096557),(310,16108011567),(312,113260301500443),(313,136905372786883),(314,1117024664487215311),(317,136903090692231),(332,36573585072016539659739153),(333,891775405966237777),(335,1035907086716248113),(336,1080969473349263407),(340,8597119600882812772494),(342,96218878451854),(345,824254950418817166),(352,15436726396),(353,157240632008718),(356,113259899052056),(366,13651613000388079149138),(368,11289920815357093109778),(370,12416606359),(371,12081062034),(374,9150620989089882620001),(376,13652184952592550117426),(377,123708346933398),(378,9150296712868308394014),(379,932332544376094855),(381,927828394523099279),(382,932341339932188702),(383,309519770017737200168606097422),(384,136904768463029),(387,9150449851754554531870),(388,8458230325794783856397525666996250),(395,16711803081),(397,1116998272918437945),(398,9150666030035837517881),(404,1117025214175879373),(416,11806479223652350386231),(417,131956832206944),(420,1414224295265525810),(421,86871888060443),(427,75264044855604722401665196),(429,4611951758295274070030),(430,8597218666330316988586),(432,136905372278937),(434,1116998273120780440),(436,1441187618644942865),(438,68727127941213),(448,1035941176275222675),(450,33853944681716548974764042),(455,517276387849255355810583884236451918069777),(456,8412584596254762442899),(457,12987223984351090434106),(458,12886450332),(459,113256207982670),(460,136905573703833),(467,106398237948579650978144282),(468,127008761110697),(480,8412692695292820635790),(481,14794739153262386675778),(484,309521584070576447957808717883),(487,1121528813467541680),(489,1121528264047124633),(490,614085967080020912123780710544),(498,9150287690829002579996),(500,1035941177416278150),(502,4612095886679368613917),(509,37783396492999085485949016),(510,7600923335263932358715),(511,69519950035413760782483590),(512,896308694488260742),(513,8855446081008154804368),(514,75264524651106718908276895),(515,16711983320),(517,113812742463627),(518,1080964526017429616),(520,75264229494205337832972438),(525,10469515325),(528,1020125462122142018523431108673),(533,37782510941179011878084630),(536,69823288434587174737920102),(537,5050877131127955068161976721178768),(540,1121528813870227632),(542,118759269515411),(543,87421308977176),(544,8892357563211104788655),(551,30226244894692669982834698),(553,9150670553429560754383),(560,1585320401255915597),(562,1010265462141132823407404638274),(566,1080987069696835665),(571,2398342468351354445850),(574,616563963442849775532719087750),(575,96768768565387),(576,1414190210337841178),(582,1085491219147350155),(583,616566985867709923647262564412),(584,127008090218646),(586,96768768483467),(587,118761350357193),(588,4612172457769041354800),(589,1008923428546789520),(590,9187577559523090268385),(594,1080990366487117992),(596,14228807826),(599,7084369466306188484638),(600,7018003428641322255550518705471498),(602,4612122915974116999197),(609,75264524642111067210186946),(611,131956831944768),(633,297135835857880420980431011864),(637,8523368653386403037318),(641,1026940025743884441),(643,4611951758295274070038),(644,8412728726838417309849),(645,9187505488733100589209),(646,75264524642111067478679746),(647,896312544523829383),(649,9187564043226448634072),(664,123315045737123898500644930),(669,8412728729038312980637),(671,1080990368299081867),(672,1585329197751664657),(675,12987070831177367224400),(679,36574286124867379909812249),(684,1010270902270517682980363075634),(685,1884387),(686,132505043869835),(687,9187559539076260069576),(693,37783211917454912755327005),(699,9150666050926625734753),(700,136355548954671),(702,1085489020795371696),(703,16443408564),(712,13282160193960348811304),(714,103916131229862),(716,864744461010952256),(718,111834013960417611940257874),(719,1121528812863619241),(720,13893132430),(721,1117020816129196200),(722,37783396492987538466078749),(726,9150670557827942711496),(736,1639371844329504812),(739,1085468127255675049),(740,75264524556531677361733805),(741,131957301805228),(748,4464621025927824416824),(753,129361814882671981649944602),(754,1117025214175502509),(755,4612194978517769224241),(756,136354878570616),(762,4612208486566060318776),(767,1035941174060400774),(768,1080990364205138054),(777,37782510941183410327478320),(782,1035946675645563080),(784,75264524642111064458494120),(785,80273610948675),(786,1080990368567386267),(794,11584848044704661848090),(802,14351864145614343323654),(803,114363102060679),(804,14499438098204019736582),(805,6715330993791345016878),(807,14315123789751604543522),(808,14942159955973048975366),(809,15089733908562725388294),(810,15089887040847405711394),(811,101167352111273),(812,3514655),(813,3547451),(814,3121439),(815,126455515430942),(816,14499591230488700059682),(818,116010826260627),(819,3481873),(820,3547409),(822,29319808829436374502596625),(828,3514649),(829,3547417),(831,3416349),(832,3514653),(833,3547421),(834,157786428899408),(838,136905573728409),(839,3547423),(840,14647165183078376472610),(841,10469916765),(842,14499591248083033849922),(843,1783487031935615022),(844,1765472633426133038),(845,936862535235526815),(846,10884029392041627942946),(851,2271877479334687806636249575604240),(853,3186995),(856,1121528812326477993),(857,9187406391946964574286),(859,3383607),(861,3449143),(863,3547447),(864,3383611),(865,3416379),(868,13872496542762679066649),(869,711649014735487006),(875,3547457),(876,30831298194872739230449698),(878,1121523862846480534),(879,14647165200672710262850),(881,14942313105852063088706),(882,15052993570294320398402),(884,3579082731499056414794),(885,1085497266461343889),(886,3383631),(887,1121528812326723753),(888,1035908187906162790),(891,75264524628593670587252920),(892,1288072926217846801),(894,3514715),(897,1080944184179867760),(901,3514721),(902,30225064172451068555624458),(904,1288142746279993366),(905,11584825526706189361181),(906,132506990485703),(908,13892763783),(909,1425511),(913,1085463728873414798),(914,132505111470256),(915,1819515829424324652),(917,11585118278274758623261),(918,3039579),(919,1441187618846343197),(920,37783396492986989851140125),(921,132505983885488),(922,932356186829086859),(923,3383667),(924,3416435),(925,3449203),(929,1085495068646301872),(930,2454431560583041301546289728946210),(934,6368924221690545833409223779008552),(938,4612172457219889520669),(940,3416445),(941,127007485771859),(945,9150409317152643817502),(947,702640713217318928),(949,1040446976536535187),(963,684627416971264024),(968,8855328947281171587153),(981,127008089825415),(982,1116980128896860280),(987,8523422696578978332817),(997,75264524646614667106132162),(998,1171591),(1008,131956831666206),(1014,8486322025257252274310),(1015,932325396946477102),(1017,819735405792378934),(1019,80273610948666),(1021,864771402066083904),(1022,130872714015405558066536474),(1023,72846488431799447537066040),(1025,927821796849270862),(1027,80273610948698),(1029,1008886590141939808),(1031,14497210569),(1033,238046347968526),(1035,10470252679),(1037,7637740263871517638790),(1039,98967590600828),(1040,819754099772031030),(1041,8855473095458623422634),(1044,72846488431799447537066009),(1045,100615447625752),(1046,1080978273671422126),(1047,37783396492985339442855992),(1048,118761216139399),(1049,2066283061724846432270),(1050,14020088512500852293692),(1051,4464634536726975152184),(1053,72846193301955953278075019),(1054,8412728721340858810515),(1100,710635919714376543991970873366),(1155,2211030263823540322784191168659484),(1156,126453434687504),(1157,1026942225639678146),(1158,113813011112078),(1159,16108011694),(1160,3383583),(1161,37782289463144991978414102),(1162,131948911779867),(1163,9150621011629736509529),(1165,9150666047626010296409),(1166,1288079525166702614),(1167,113808983597131),(1168,113813212225681),(1169,13960339651),(1170,157784281120816),(1171,3449209),(1172,3088705),(1173,72846488431799449416114232),(1174,1008859099196284955),(1176,114363102478351),(1177,3579078226249758760989),(1178,4464634536726706651192),(1179,126450682552347),(1180,1589800907112128526),(1181,127007485771922),(1182,3088695),(1183,2892091),(1184,8855473062466563088465),(1185,8855148803293056737310),(1186,824241204979908742),(1187,1121515068766748853),(1188,1049465169229701254),(1189,8486326530506415587462),(1191,74962256293719262832951494),(1192,1049465171511754958),(1193,1040456872140914830),(1194,123155772055610),(1195,8412670175645416308881),(1196,1080949679992873053),(1197,8855301932278463569979),(1198,101167351095319),(1199,1026932878515314823),(1200,1288079525166702606),(1202,100615985512590),(1203,11437526296992653131814),(1205,132506722082992),(1206,1080959577744744497),(1207,7084373966058666639424),(1208,72846193301955953345216706),(1209,15436726330),(1210,1288059732078305294),(1211,2629947),(1213,1085497268139466959),(1214,1040427732599685255),(1215,1044962122311065775),(1216,136904768422041),(1217,2398346971950243561486),(1218,37783396492990289057349692),(1219,209463475404880),(1220,1589839392301080632),(1221,176478126571600),(1222,19647110851797799667941390),(1223,37783211944481458322112560),(1224,37783396492986988710199325),(1225,3383643),(1226,1085494515534741673),(1227,11621863147636018077725),(1229,1116998273120706712),(1230,29319845686888028321480733),(1231,80273610948732),(1232,716158662817660986),(1233,127007553347786),(1234,3579082729848245289008),(1235,8264857495984155508782),(1236,4464634531777360658488),(1237,37783174906860530037088278),(1239,1292563332980850710),(1240,2547999),(1241,1040432131183337622),(1242,9150593972441799458873),(1243,788217356300238987),(1244,932341891634380959),(1245,14315123807345938333762),(1246,131955221053470),(1248,113262583488576),(1249,131955221332032),(1250,1597590),(1251,932341340804694166),(1252,1085473625686343855),(1253,18136064262251954405949466),(1254,716155913233113112),(1255,3416411),(1256,127008090226895),(1257,1085494517078286505),(1258,616566985867709923647262564411),(1259,136905573990457),(1261,62871780463815627174445190),(1262,1040432130981970062),(1263,71335109796399563205386286),(1264,126457662914590),(1265,85766269542459),(1266,1035913683047817277),(1268,114363102126219),(1269,113262583087151),(1270,113262583988288),(1271,15503745190),(1272,8892344067255226908718),(1273,2398328957551734079502),(1274,864774697379110967),(1275,1085495067303862445),(1276,4612208489316584456252),(1277,118761551487123),(1278,14295441555),(1279,116010759012502),(1280,1121528813870244045),(1281,100059182260251),(1282,1035914786183626779),(1283,16711983288),(1284,132505715417264),(1285,72543814295617704243101838),(1286,15033663581),(1288,1080987070167130256),(1290,7084382987553988771984),(1292,32946106614362808659296262),(1294,571983612963129057768741756954),(1297,13872496542212319518776),(1298,309521584070553912365539541018),(1299,1116979576859156510),(1300,13651153631026661179442),(1301,1116976274834137143),(1303,8523368653385798598790),(1304,1085473625417785500),(1305,74961665804228828026634297),(1306,819690870202114073),(1307,8892357580805304344770),(1308,14020088509751603503133),(1309,1035949424827285704),(1310,8264857500385557954656),(1311,136904701386921),(1312,11806461178466844139537),(1313,131951999377438),(1314,96216797241383),(1315,96218407903247),(1316,13651108582383788974135),(1317,1585386374235431003),(1318,96218677321870),(1319,11585073225236054728730),(1320,114363102503110),(1321,136353267228750),(1322,1085491220020134095),(1323,96218408804491),(1324,37783396492986988307603485),(1325,1441218405574451217),(1326,871614365274890604351371042842),(1327,1116998272919207993),(1328,932336942758183047),(1329,8412728722990328021142),(1330,123708951306390),(1331,8412728721340859244694),(1332,127007486197902),(1333,7084252354570109820987),(1334,554655172496268449266531500182),(1335,1026942225169875094),(1336,936862535503962271),(1337,194068164837424),(1338,14496882823),(1339,100617059246215),(1340,36574286124867380446683161),(1341,1026944424662892738),(1342,23576857725373137717116934),(1343,1414215499172503594),(1345,9187505493132019597506),(1346,85763987578907),(1347,1080944184179867695),(1348,11585253399457786454071),(1349,9187577558973267247304),(1350,136355549659256),(1351,932356186829086879),(1352,1085491219147604166),(1353,1855551773201891388),(1354,8892357587952331268290),(1355,136904768684244),(1356,100617260679225),(1357,157786428899416),(1358,3579078226246335963158),(1359,13825441839),(1360,1292583126337929242),(1361,37781330205426611837419534),(1362,136904298872982),(1363,2066283061724846407694),(1364,1441220604597829661),(1365,1026944424662917323),(1366,126454440779806),(1367,1121528813870252208),(1368,819690870403457078),(1369,3394610777814538117142),(1370,132505110650929),(1371,616566985757421332853243265200),(1373,711647914283884559),(1374,3579064711049407315982),(1375,3579064710499651502097),(1376,1288061931101593622),(1377,127007687565462),(1378,12765709902292852490266),(1379,1040450275138724034),(1380,5276021036899989970969),(1381,3579082731499056414746),(1382,1562812850090295378),(1383,136128400686889749762659555718424179056646),(1384,936862535235395729),(1385,16711950531),(1387,4464359791307088150553),(1388,67705675583005267402637334),(1389,1085494518957400233),(1390,1585333595798102089),(1391,207262304403512),(1392,864775251229229120),(1393,4612172457769041354808),(1394,193528073035868),(1395,37783211994024354570264664),(1396,136903694680181),(1397,132505111232683),(1398,106113543553159),(1399,14497235079),(1400,512567021671301089449495224342),(1401,1693455172837998696),(1402,13909362977973501091862),(1403,963203791195364248658964037649),(1404,37783211921946417352228890),(1405,3579082731498452017178),(1407,123709823778905),(1408,14094090329),(1410,7489814993673575350352),(1411,8523368653385798901894),(1412,1589803657770450986),(1414,5050916748232006472816148891484312),(1415,869295894897729693),(1416,114857140314784724117061689),(1417,1121530463808970968),(1418,12765556771658043711519),(1420,1711502556964552764),(1421,12765561280205473407007),(1422,1035896640617848925),(1423,2398346977998698528794),(1424,100617059221639),(1425,594278926414552331282430550159),(1426,12765709898993713274909),(1427,132506990280809),(1428,127008090243279),(1429,3568255355679117545971117879083974054243409926),(1430,1121528814205984976),(1431,648586519216644111),(1433,114856844986735559669588028),(1434,69519064361974502640803887),(1435,13872496542763148582935),(1436,127008090218519),(1437,940939013525403965817992208413),(1439,35063091961364546388115530),(1440,75264192533107112520720444),(1441,33853944717761840547381292),(1442,63140865388219903148654454255768895554),(1443,118761148637319),(1444,72846193360509895662207170),(1445,8523422696578978332811),(1446,1121522214183026840),(1447,118761349963929),(1448,1666456664415027250),(1449,7084346957107501006992),(1450,1441218405574606873),(1452,14497251526),(1453,74961887327300491655520345),(1454,33853944681719847509622818),(1455,132506655146185),(1456,873796744135131270),(1457,58639654561377445085495434),(1458,238054401105946),(1459,1040450272990978183),(1460,3579082725447916797974),(1461,7637780809464249835658),(1462,101167351947411),(1463,14564352146),(1464,1666456664482406482),(1465,72543186845076880935141488),(1466,15503917257),(1467,1666466566462398514),(1471,7708172398804647232075067671666717),(1472,8560329705972183711912),(1473,100616455241874),(1474,127005875232903),(1475,136904701452438),(1476,113810125045895),(1477,833266547921461338),(1478,1121521666105114818),(1479,127008090022023),(1480,136905372664009),(1481,1121496924475826326),(1482,1044962120431968425),(1483,1441220604597854264),(1484,15435513903),(1485,1441220604597854256),(1488,16443408573),(1489,1121528813870399686),(1490,136904298832075),(1491,127558852821199),(1492,118761551290515),(1493,127007485812883),(1495,1121523865061171369),(1497,136905372475561),(1498,75264192533143952200892568),(1500,1040432681274695833),(1501,116009685147786),(1502,118761148833927),(1503,113261911916591),(1504,1116992773347090489),(1505,74960116147105199498666038),(1506,37782510941179012280967216),(1507,14020088505352482938909),(1508,1026934524561440903),(1510,123615100291544634567647238),(1511,1441220608355999797),(1512,14020966716625669070901),(1514,122407096840658888262115334),(1515,8412728729037172129949),(1516,68917073725758914401157277),(1517,1441187618846318617),(1519,13651153631026661310546),(1520,1026934526239301767),(1521,72544072581565431730536590),(1522,1035943376841785487),(1523,1035943376841785478),(1524,1040432681274695830),(1525,7158124910807975280774),(1526,113812541137055),(1528,10552249241581258235918),(1529,1441187618846277661),(1530,309512818472836928721450778650),(1532,127008761307302),(1533,8523413689381267292294),(1534,8486326528305781686406),(1537,11437499272096421175334),(1538,15369625702),(1539,1026940026213752974),(1540,127558852665510),(1541,1950091627960090650),(1542,85770228949019),(1544,74961665912330613857386646),(1545,1040432681274695839),(1546,1121528813870399654),(1549,16616688715103144019930474951534026758),(1550,927828395126538267),(1551,11585118260681968443421),(1552,1585335794821431325),(1555,98967590600818),(1556,37783396492999085485940824),(1561,864790096045736000),(1562,7084337941660231131200),(1563,7158151948349799022735),(1564,115461137359001),(1565,101716571013289),(1566,96218878623886),(1568,10469777501),(1569,16107143247),(1570,9150287705671201398812),(1571,1116976276981891161),(1573,103916131229846),(1576,2535600817008393658009086796701713),(1577,824246152782233734),(1578,100617260753031),(1579,16107814970),(1580,510083890325488161882828259462),(1582,9150233644883486842959),(1585,14832705692),(1586,7969939295830436675730),(1590,129757808771242),(1593,1585329197751697487),(1594,1121528814205984944),(1595,11585046203638290464813),(1596,86444690144583331139248159),(1597,72846193360509896266252482),(1598,1288112512663248927),(1600,8486475167988299972808),(1601,1117024664621359272),(1602,131957033476281),(1603,86867928915998),(1604,1080979369894264862),(1605,1121523315976298665),(1606,131951998918686),(1607,1013423729169260689),(1608,5829855740962542395422),(1609,134704671383702),(1611,9187564043223428407462),(1612,114852565094406981922807837),(1614,96768768655499),(1615,101167352152230),(1616,7121294485151041167390),(1617,3394610782212584628246),(1618,128104850071694),(1619,4612208486566060294173),(1620,128106460790951),(1621,927820696397815889),(1622,7600761199081552486428),(1623,69521204549132506755227802),(1626,111612242813070),(1630,16175112368),(1631,15369617521),(1632,101167351849095),(1635,1121530463808970936),(1636,13087727775),(1637,126457663193152),(1638,828762948898177171),(1639,85770296336442),(1640,15436726362),(1644,34758831188952601950732314),(1646,1035913683047768091),(1647,74960116241692341310070841),(1650,96768768712870),(1651,1085473625417834557),(1653,62871780364736984255660168),(1654,101167352135833),(1655,124806650757288),(1656,74962256293718160435437736),(1658,16443400372),(1660,1116978477884440669),(1662,9150404784419448447030),(1663,16108011726),(1664,101167352135827),(1666,1040432681274720431),(1667,1040432681274704047),(1668,1040437628540108969),(1669,136904768422068),(1670,1085473625686343726),(1671,11437499272096421175318),(1672,1121521114201645228),(1673,810742502202212376),(1674,1026919682631098536),(1675,927840490828922958),(1678,1292596872448065586),(1679,1769667),(1680,1035908187906162735),(1681,96768767647783),(1682,10551947470167238500377),(1683,711654509138894875),(1684,72846193360507696974266524),(1685,1035926881885814886),(1687,126458871267424),(1689,1441187618913443865),(1690,94911671369464737698267180),(1692,123159127523375),(1693,13282160193960348950568),(1694,2398328957001978265617),(1695,1040432681274515591),(1696,123617129618052973334986786),(1697,12766061180315008196639),(1698,96768768458891),(1699,12987070839973862924305),(1700,932341891634380939),(1702,932345739992227975),(1705,117570471175457090184601610),(1706,175933739245628),(1708,1288072926217814033),(1709,12765583798204147130397),(1710,11843327642267988451354),(1711,114363102503054),(1712,136901480038553),(1713,11437526291494759424041),(1715,14020088509750865256508),(1716,136355548954703),(1717,455617246170867498827846647839),(1718,309514329630174494103362068497),(1719,1085463728604979342),(1720,1035907084434268175),(1721,136347495702621),(1722,2398342468350616248334),(1723,96768164479022),(1724,11807033199947460124720),(1725,1441187618577784849),(1726,70427898814747242390536340),(1728,15436726319),(1729,12987624833859011608673),(1730,127008761045127),(1731,16107814959),(1732,7158165463545855164550),(1733,79171347521552),(1734,8265136755452319170704),(1736,1080949679992610877),(1737,1080949679992332315),(1738,4612095881731566329887),(1739,927827290380263451),(1741,1022417732472496279),(1742,131953609793590),(1743,13824901167),(1744,1121528813870317752),(1745,15571148995),(1748,127006680727726),(1749,14462490561363849658374),(1751,1080962878159519856),(1752,1945623766286172220),(1753,126456722620463),(1754,37783396492986988307562525),(1755,131954280882240),(1756,1288061931101593614),(1757,136904768495769),(1758,71335109796399563205386415),(1759,16108011578),(1760,3579078221848289452046),(1761,15436054641),(1762,157240766988302),(1764,16108011644),(1765,8523422706478744092829),(1766,16107815086),(1767,1080944184179867727),(1769,131956429406304),(1771,9150512885652569923662),(1772,1116976276981882938),(1773,16107815036),(1774,1116976278793887833),(1775,1116978477548707933),(1776,96768432914478),(1777,7084265865370938335296),(1778,16107815002),(1779,136355549855864),(1783,869298643206905946),(1784,131956428505135),(1786,1121515068766822581),(1787,15436054575),(1788,8321753115),(1789,1288108661419532310),(1790,9150593986187239162008),(1791,124806851911818),(1792,132504104607790),(1794,1035926881885814831),(1795,8412710711890084954310),(1796,1035913684591624253),(1797,136905574064312),(1798,8486322025807343861928),(1800,1121528813870317779),(1801,123314123386405014953541657),(1802,1585329197751697425),(1804,1121528813869990061),(1805,37782289463144991978414094),(1806,936862535235281035),(1807,101167352160403),(1809,100617193644201),(1812,1040456872139874319),(1820,12765709902292852555850),(1824,7084373966059203543104),(1825,1040455772025577647),(1826,864778549764112448),(1828,1044962122311065646),(1830,3357676757270472679438),(1831,1292566082363932698),(1832,1585335794821455960),(1833,12765583798203610259485),(1834,1040445325121503367),(1835,932341340804694163),(1842,93469629595694),(1843,2398324453952106733582),(1844,2398324455051618361358),(1846,16443400338),(1847,11806997176648268120112),(1848,136903359135890),(1849,123155906273310),(1850,127007485706379),(1851,132506520658095),(1852,1288116365316554766),(1854,13960241230),(1855,136904701403248)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2400130 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1a2001ce511195 0x240c001870f0dae 0x38a456c40018002 0x1f9c2a288e9157a) (w 0x23d42e788bb00a2 0xe00088fb0b9a 0x22ec00183e10535 0x23ec2e688f50b9e)) (q (w 0x117c4e840038002 0x173c45d800309c6 0x447d85cd11ea 0x1f9c1b68b688053) (w 0x2ce4014890300a2 0x22ec47a800309c6 0x447d85cf0b9a 0x14403b87e68003))) (q (q (w 0x381c2aa40018002 0x16ec19887ff09c6 0x21542f785eb1202 0x390c2c08ba3050e) (w 0x221c4748b5f0b0e 0x11c00088d90572 0x1f9c0d8802c8007 0x236426f811b1ab2)) (q (w 0x20a448040298002 0x29ec27e87a30916 0x244401484e309fe 0x21bc45d8b9b0d9a) (w 0x16cc2d38a911206 0x446c88a511d2 0xae444382970006 0xe02382bb0efa)))) (q (q (q (w 0xcfc42a8bb90f45 0xa619280470662 0xa448084fd1b41 0xa600088d9064a) (w 0x13f424e83051b41 0x46c0a4820c8087 0x11da028c0471366 0x1f0c6938693071e)) (q (w 0x1441b281c3036e 0x23642ed827705f2 0x1b3448880470002 0xe9436787590cfe) (w 0x221c1bf88cb0052 0x24470d40519206 0x1a4c0bb830880d3 0x232c48187c3072a))) (q (q (w 0x1a43f381b110de 0x232c437804300a2 0xa41d286cf1206 0x1df400183e11176) (w 0xabc15d8887184e 0x11c47482b9056a 0xe14b800111b2 0x2942028c2411729)) (q (w 0x2c1c53d807788f2 0x7ec02882651caa 0x23a42e788bb07c2 0x446c8047114a) (w 0x71c0e4800311f6 0xe016800111b2 0x23a453d85530e49 0x446c8003114a))))) (q (q (q (q (w 0xa403487e6818b 0xb446588870362 0x22ec481886f01ba 0x1554249877d14aa) (w 0xa600088d9018a 0x15f45ba8bd70059 0x236445288e90052 0x22ea014c0030002)) (q (w 0x23ec45285cf160e 0x11c0018b670052 0xf840c58a508007 0x29ec27a85cf1176) (w 0x23a401488fb0006 0xe00088d9114a 0x96c02f84230709 0x1b344c984990a3a))) (q (q (w 0x37446c40299736 0x16e46de40c58002 0x121402385af0bee 0x446c85d31176) (w 0xc47a85cd11f6 0x376154829481b7 0x37404280b517e1 0x1e446586cd1222)) (q (w 0xc2c02385f70be2 0x23642e988bb090a 0x23d42e688fb0002 0x17ac1ae40dd8006) (w 0x1a4c0e187a281c3 0x21405a87e71cce 0x3842fc82970932 0x22ec24280470616)))) (q (q (q (w 0x23ec00088d90ba6 0x16f400188f50b9a 0x240c1bf80db01ba 0x31643780c5110e) (w 0xa5422d80350fd9 0xc2c02380db018a 0x23642e988bb090a 0x23d42e688fb0002)) (q (w 0x13f446c40c58006 0xc06640db8002 0x174c22988ba819b 0x236447480cd01b6) (w 0x33600188f50002 0xc474832914f5 0x2294066800111b2 0x1d400088d909fa))) (q (q (w 0x7ba066c00311ea 0x240c06288550062 0x1e8c55b817881b7 0x229447481c30a72) (w 0x1ccc481888704d2 0x215401880db00f2 0x174c45d8a55018a 0x2364066800311ea)) (q (w 0x1df2016c02d0002 0x16f42fb82bb0076 0xb436787590c86 0x121452a852101b6) (w 0x236402385d31176 0x221c00188f50002 0x240c06288550062 0xc47a8075019a)))))) (q (q (q (q (q (w 0x19c6e581d88003 0x21dc1a285950606 0x30d4682821b1102 0x36da001c09d0062) (w 0x1ecc0018c33055e 0x1b0c4e787591676 0x21ec0c081a50d0e 0x2b443c80011116)) (q (w 0x216c61a87fb0fa6 0x2146828c3b0236 0x26cc4ee821b051e 0xe4d981430062) (w 0x21dc001825116c5 0xe62a80310436 0xb9c1728c850879 0xb60ff82af193e))) (q (q (w 0x33c03585eb0b75 0xb405f82e303ee 0x220443b897f1b0a 0x388c001821b0062) (w 0x182c68e402d93ba 0x325c444888b0346 0x1f4c08d8b61019e 0xbe461b8b831982)) (q (w 0x220443b80bf05c6 0x400182cd0436 0x270201dc0850062 0x221417281031586) (w 0x7fc1578c9f05ce 0x277401685570076 0x388c01880030436 0xb8c7208b82805b)))) (q (q (q (w 0x388c016825104ca 0xc10d80311102 0x2fc2da8242805b 0x341c14782f9049a) (w 0x86c4408003005a 0x25ba001c031104a 0x131a016c0310296 0xee2ed85d10006)) (q (w 0x1e54023c5cf0f41 0x1d6194845280cf 0x1e7c03a85cd0f41 0x1e540c584171346) (w 0x1e743c98a7b09fa 0x38043c7407589ea 0x1e345cd80798bae 0x182c31487510dae))) (q (q (w 0x1e9427180010f4e 0x88c2c4807509fa 0x29ec2e185f7052e 0x1e743c984f5152a) (w 0x355203ac075008e 0x16f437f85f70dae 0x14bc3aa81770a3a 0x297c2fa409d86fe)) (q (w 0x29643c181c90f1e 0x1d452a85210f2e 0x1e7c164878b0f4a 0x3163c687a70002) (w 0x314066c60b0001 0x20ea062c7a50f4e 0xa5c3a140db879a 0x195c1d1880f0b46))))) (q (q (q (q (w 0x1d8419280890dae 0x182c41a82350baa 0x1e943cf80750002 0x314018878f06fe) (w 0xb24290878d0f4e 0x295416440c58f3e 0x3163cf8075018a 0x35643c781bd0f09)) (q (w 0x37636b868f1552 0x1e22070c2c90f3d 0x2cec3c640fb8baa 0x1b3c36089930eb2) (w 0x27c2089caa90d9a 0x37d41128d130baa 0xc94089878f0062 0x20c43cf84c90c6e))) (q (q (w 0x1d4242859f14aa 0xae453881d28227 0x2e9422c80d301f6 0x408983d71a52) (w 0x2e445eb87970f06 0x3140708a55090a 0x1d43c9879d0f3e 0x121456340c58f4e)) (q (w 0x136425f8b5881a7 0x264403c40fb8aaa 0x44e2fc8079852e 0x1e320aec5d70f11) (w 0x341c0bcc78b14b2 0x224493862b064a 0x16f431e85d70eba 0x44c2c480790bee)))) (q (q (q (w 0x428987a50c16 0xf7c5eb87830f2e 0x1e742aa852101f6 0x31406987950f4e) (w 0x5e207dc79300ea 0x297a089c7a70062 0x1e3c65383251a0e 0x1e4297860b0226)) (q (w 0x34c3ca87a50002 0x1e9c3c98075018a 0x314069879502ba 0x341203cc79300ea) (w 0x297c5518113859a 0x1e340c08069064a 0x1e1404885d70112 0x1e0c0e481b10f1e))) (q (q (w 0x314069879500f2 0x124c3b2879300ea 0x1e3203cc7a701f6 0x14bc06e8db10712) (w 0x1e14034878c81bb 0x1e0c0e481b10f1e 0x314069879501ba 0x3ec24987650f26)) (q (w 0x2a9408d80750f4e 0x2c4c70883250c12 0x1d406280791b42 0x2c1c3ca40698f2e) (w 0x17442e7879f0112 0x1403cc7930b9a 0x31603487a100ea 0x6a403489cd0f41))))))) (q (q (q (q (q (q (w 0x45206ec0c5087e 0x137408087870f56 0x3740628075087e 0x1e1c3d5823681f7) (w 0x22426f84dd0202 0x1d4062843f01f6 0x95a062c06901ba 0x1e2c2ab879705ae)) (q (w 0x2bbc5c78d85093e 0x173c03c879f0112 0x1e8403a85cd0ba2 0x4062878500d2) (w 0x1d61928d0680d3 0x2e5a034c0690f19 0x319206ec37f1622 0x348c1b740fb8952))) (q (q (w 0x1afc32d81159806 0x6140f3415d85ae 0x149c5fa4179830e 0x148c29289ba82fb) (w 0x7be034879883af 0x8263b68091108d 0x8362a087670a91 0x2a92109c12300d1)) (q (w 0x121422c4215893e 0xeec548888e8447 0x22640cf42378772 0x90e27e861c8483) (w 0x1baa125c3bd078a 0x2964444424f858a 0x22bc6ca886084b3 0xdc2134c5d7117e)))) (q (q (q (w 0x1d32137c18106fe 0xa1e11782d7064e 0xbfa144c2af19c9 0x1a146ac429b86fe) (w 0xe5c41b42a988d6 0x32443f442c594a6 0xb3e4ad886c8593 0x358409e85051925)) (q (w 0x254a16ac3530d1a 0xae410f42df816a 0xb966ee88dc843f 0x1fca173c3310b49) (w 0x3342a742e998a6 0x336444887d0f1e 0x160c01e815516a1 0xa5c14580cb0072))) (q (q (w 0x3342c98b8d12d6 0x11343d981ab0f1e 0x264c39b87591676 0x2214334865b0dda) (w 0x173c38787050e0e 0x21fc43e854908d6 0xb7c43c88770ff2 0x1dc46f180851102)) (q (w 0x13841ec81a90146 0x416b84dd09c6 0x9643d9403990b6 0x401c81b109fa) (w 0xe642d888b09ba 0x2e8a01ec9970e55 0x155c4448b1309a2 0x18143038a290c12))))) (q (q (q (q (w 0x1c142e78737110a 0x6c443e846b0a96 0x416b803d0f66 0x378c3b88039093e) (w 0x216c44581a90146 0xe644082df10f2 0x1c2c5528e5110f9 0x296427186c71112)) (q (w 0x1ecc16b84dd0e56 0xe40c280010202 0x391442d888b10f6 0x59406c804a8073) (w 0xdc2c2840900a2 0x8741f387ab0526 0x391401c87fb186a 0x221458c8cc6806f))) (q (q (w 0x22242e783250eae 0x1cac52c89cb0d82 0x21ec3d98de30712 0x2d2c0b5818710f2) (w 0x216c16b8881136e 0x1ecc395887a8073 0x21e2025c85b1116 0x152c271846b160e)) (q (w 0x21f443d8de31ca2 0x12c0d681b10ee2 0x1b0c002888b10ee 0xc5435e86b90e16) (w 0x222c16b80390236 0xdc52b820710b6 0x9443f640378002 0x332a01cc0050152)))) (q (q (q (w 0xdc3f6888117c2 0x12c05a8cca8097 0x2b9443e404b806e 0x1b1c1118a710e16) (w 0xe241f68373081e 0x5e2028c87b016a 0x131c02887b317c2 0x271c43d816b1bc6)) (q (w 0x391402582471996 0x222c43b88810072 0x26da025c03710b6 0x6dc0624051830e) (w 0xc6c247886c818b 0x1b5c1d183a1054e 0x218429a83930e1e 0x33643288730ede))) (q (q (w 0x127c6ad88c3050d 0x36628284dd0002 0x36447582870001 0x196c4c983a10662) (w 0x36638787050dae 0x152414b87fd0e1d 0x14143c64155934a 0x138c25a832f0636)) (q (w 0x127c5a7878c82cb 0x5e625a8acb065e 0x4dc0d982df0199 0x109425840cd90d2) (w 0x14740cb8c7300aa 0x1b544c9867f0e16 0x329c43686cd0d9e 0xcbc276848f0742)))))) (q (q (q (q (q (w 0x5e4066878d1bb2 0x21cc3d8886302ca 0x2834025841b10ca 0x206c03889b88097) (w 0x1b2202ac0b514d2 0xa5c6a240cd8c16 0xc4c35b86cd074a 0x46c0548a57040e)) (q (w 0x10c0074165936e 0x173c4c8886d10e2 0x21cc431804b0f62 0x1adc601886910c2) (w 0xa5c1d082070d9a 0x106c5348295149a 0x61c037806d08fe 0x2a4008816502d6))) (q (q (w 0x1adc68740438616 0x106c6aa41658d9a 0x295a0bcc18708fe 0xcbc023421d8af6) (w 0xcbc3ca89b7026e 0x26dc09b839b0086 0x368403c87a0808f 0xc2c09b84d514be)) (q (w 0x35740bc4079864a 0x3140b5841b0096 0xcbc03c81a900a2 0x2a400280430b02) (w 0xe8a025c30b0736 0x1b0c366836f0e1a 0x11a03cc6b90d6e 0x81c14a8bf900da)))) (q (q (q (w 0x1e9c1bf8079062a 0x2a402582d70b26 0x1e1c3c6879b009a 0xcbc193832d14be) (w 0x50408d8d8504ee 0x11e0a4839b026e 0x10c3fb89ab133d 0x50408d8d85008e)) (q (w 0x320430e40438736 0x12e49f854a808f 0x339a03cc1110331 0x26bc0d240c5864a) (w 0x5e60e782128223 0x37f212cc9ff09b9 0x241c31f428b8796 0x214a175c60b106a))) (q (q (w 0x367442343038ba2 0x210452f8b968613 0x264c6a1890c861b 0xc3470d86cd010a) (w 0x21240d887cf107e 0x213c2908bd710b2 0xca652f8841108a 0xd1659c8a03033d)) (q (w 0x35e442886cd1222 0x214c3e782a70b9a 0x72452a88410362 0xd3601f81c70eda) (w 0xca61a681c90651 0xd3642885cd10a5 0x12621aaca5502b1 0x5cc41f82970b7a))))) (q (q (q (q (w 0x174c4238329079e 0x21641aa852117ae 0x213c0e481c31082 0xd34428803f108a) (w 0x70c013832882e7 0xfc422884f17b2 0x2e5c42c402782e6 0x2162194cda1064a)) (q (w 0xc364208329061a 0x1b3448889611091 0xfc0e4883f061a 0x1f3c0e3820902e6) (w 0x173c42981c30362 0x12140134209908e 0xd143e740278412 0x8240b9803f0362))) (q (q (w 0x2ac441f41739222 0x72442082a70746 0x5cc36681c70eda 0x18fa013c02710a6) (w 0x1cba0b9c6cf0eb2 0x5dc46642099aba 0xcc456f862a861b 0xc3618687c48653)) (q (w 0x8461888211061d 0x28f21a2c13b1015 0x13f454543558282 0xd9627f8b4e86b3) (w 0x174c4284367893e 0xe161928b9686db 0x221c7c2bb0871 0x182c6284393994a)))) (q (q (q (w 0x2184432876f0f1a 0xe5643888730f62 0x25f208ac2d70229 0xc1431043ab815e) (w 0xad41578da11626 0xf2e6b988da856b 0x222a1e7c3310741 0x3721efc41b14d6)) (q (w 0xdfc47843e78eae 0x23944bd88b487db 0x15a42b385cd0ba6 0x80c0fe8d2b07f3) (w 0x124c16344098402 0x8040fe85f1197a 0x22d2163c5690ace 0x17444724415974e))) (q (q (w 0x10244bf8089058e 0x337a163c5670aca 0x7f41018325140e 0x144420344098402) (w 0x160c4704407969a 0xfe62b3856507f2 0x4212c6b71805 0x21a41f683cf0d9a)) (q (w 0x101c47683f9040e 0x30cc163884f0812 0xb1e100820303fa 0x23121f6c41511c1) (w 0x32f422f8297178a 0x30cc2b485670be2 0x7f440f82c711a6 0xb1e43482030402)))))))) (q (q (q (q (q (q (q (w 0x15dc1fcc14b1641 0x17346028cbe880f 0x1c62163c2c711ca 0x2e0470244098296) (w 0x7f42b282030112 0xb1c01885670402 0x80673b82c683fb 0x23942e685cf07d9)) (q (w 0x159c2b281fd0402 0x80627f821283fb 0x197a101c3251ce1 0x1f92163c0fd05fa) (w 0x1fa404485d11c22 0x117c3b4882b0532 0x1f4c365806b1346 0xb1c01584d30112))) (q (q (w 0xb1e01880fd05fa 0xfb617e825113b9 0x7f406d820f18f5 0x62c56387e31486) (w 0x134c5de86cb077a 0x22206dc1fd01fa 0x1f943f085d107da 0x1b2c06d84bf14aa)) (q (w 0x36e07e84d3177a 0x27c0c5ce751515 0x1fa417a806087db 0xfb4163818a80c3) (w 0x20ac3e987e500c2 0x130409e80310fba 0x2ef436580db079a 0x762030c4d301fa)))) (q (q (q (w 0x36e09e803101b6 0x135c06d84891c39 0x3f42698bbd0d96 0x1064365406180c2) (w 0x62e07e84d3177a 0x36c04f895708ad 0x135c36580610316 0x3f41de84d3177a)) (q (w 0x28bc690406183fa 0xef422e809f0fde 0x36e2698bbd01fa 0x7620c5c4d316b1) (w 0x382c47e42c78062 0x22144f98325067e 0x174416380691522 0x22409e80310236))) (q (q (w 0x1304042806101b6 0x7620c5c7350316 0x2240c582a11522 0x36c09e80310e6a) (w 0xc9414b89f28317 0x1fec05b8d89051e 0x62c163cbbb03ce 0x3f41de811b010a)) (q (w 0x36c2698bbd0062 0x2a8206dc45d00c2 0x1dbc6fd818b8302 0x106437843cd8eea) (w 0xef427d83ed8baa 0x3f42698bbd01b6 0x62e0c5891c882b 0x1054044841917d5))))) (q (q (q (q (w 0x134c5de80db077a 0x1ac163441581fa 0xef408d8415010a 0x2ef4030803101fa) (w 0x1fba030c0db09a6 0x1744206406b87da 0x116c5f584890112 0x3f42698bbd077a)) (q (w 0x3f41de8a2f00d6 0x18406d84d3177a 0x2a2c1768df080d7 0x120c73a80890982) (w 0xa5424389570912 0x134c5de83bd08b6 0x1bc030809f0632 0x1c40fe80db00d6))) (q (q (w 0x36a030c0db00d6 0x2ef40308d890832 0x18607e83bd09a6 0x1ae460818b10c9) (w 0x216a030c4d700c1 0x231a038c3df0836 0x152a04fc8c90b9a 0x2c1206dc7771b16)) (q (w 0xcc323845d08be 0xb1e29380338056 0x76418cc2b91969 0xf7e07e814d0056) (w 0x1f743ed8c870065 0xfb616388728067 0x80c68744159c9a 0x10544248863188e)))) (q (q (q (w 0x23c35d87050a9a 0x1ac1e686891222 0x20c422f811b1bf6 0xac22e840f09a6) (w 0x1840a6803309ae 0xf7c044849f01fa 0xac418845d1422 0x2d6407e8061029a)) (q (w 0x80e26984d70002 0x152c2cc8a411ae5 0x7f419286f7136a 0x21f42cc854a879b) (w 0x212c00e885887bf 0xf3442687f11086 0x1c141ef829d13e6 0x68c22f89110d9a))) (q (q (w 0x7613b808f13b6 0x704506816f0a35 0x273c38280db003a 0x276c343891108be) (w 0x7624f82771bf6 0x267c3fb852715e1 0x74044840b1016 0x233200ecb5907a2)) (q (w 0x231c589822105ba 0x68c34385d50e72 0x102c22e8089010a 0x7440388cf0832) (w 0x180200ece6d093e 0x284456384550832 0x765ac83bd003a 0x2c4c1108a2716e1)))))) (q (q (q (q (q (w 0x175438287e30e6e 0x22422f8a110a96 0x1b2c20c840b08aa 0x127c00e87dd190e) (w 0x80c09d8e6d16b2 0x407e80610236 0x1fda00ec4d309ae 0x201c4cf85271946)) (q (w 0x46c09d86cb1016 0x2322047c0fd093e 0x46c6df85cd0316 0x23e416388d481b7) (w 0x28424480db118e 0xac22e840f003a 0x23c0a6803309ae 0x36e24f80fd00c2))) (q (q (w 0x1ac08d818b07d9 0x1744732406b8236 0x2fe42db806b1192 0x2eec24f803301b6) (w 0x103c00e80a10912 0x23c0a6802b08ba 0x1f426b80fd00c2 0x1fda00ec4d7003a)) (q (w 0x1154403840f1c9a 0x1b2c04284d7093e 0x208a019c0fd0056 0xcc242847908a2) (w 0xac01781e703ea 0x7426980fd077a 0x11742dc8294805f 0x1ae69e88848067)))) (q (q (q (w 0xcc48785b317f1 0xbc22d845d090a 0xbe00e84d71776 0x17443bd831d00d5) (w 0x2242438485191a 0x73c26b811b00fe 0x1840178005029a 0x39c200ec01d01fa)) (q (w 0x140a6801d02be 0x102c07e8061005e 0x52400ec4d7005e 0xce38d86f0805f) (w 0x134c20c8a2f1036 0x7407e83bd028e 0x1174015822080c3 0x2ac0f5402f805e))) (q (q (w 0x3f4017845d0056 0x7403084d7151e 0x22407e8d208057 0x7403084d7151e) (w 0x2ac22e402b8056 0xbe00e806109ae 0x7401781470055 0x135427c83c0803b)) (q (w 0x7424b402b83fa 0x1860fe8bd8805f 0xc400281c10299 0x1ae0fe83d6800b) (w 0x298a03ec1fd0a05 0x7f4533408f83fa 0x3f60fe895e81b7 0x253a0afc1fd14f5))))) (q (q (q (q (w 0x7f454a418b83fa 0x80e0fe83c083eb 0x1422163c1fd1505 0x7f400942dd83fa) (w 0xef60fe85128027 0x242a1e0c1fd1719 0x7f428543cd83fa 0xf7e0fe87ca87af)) (q (w 0x2f221f6c1fd17c1 0x7f44a9441583fa 0x2fe0fe80be887b 0x31ea21fc1fd180d) (w 0x7f451b444b83fa 0x115e0fe8a6e88ab 0x2d2a231c1fd1a29 0x7f44b8446783fa))) (q (q (w 0x11d60fe883c88d3 0x2aaa229c1fd08a5 0x7f429d447783fa 0x120e0fe8bd688ff) (w 0x1272007c1fd001d 0x7f423e448783fa 0x260fe800888fb 0x1bda1abc1fd06ad)) (q (w 0x7f4132449783fa 0x12760fe895684cb 0x143205ec1fd0179 0x7f422044a983fa) (w 0x12d60fe84c28883 0xe4225bc1fd0c41 0x7f43db439183fa 0xb7e0fe82de8973)))) (q (q (q (w 0xe4a261c1fd1691 0x7f415a439383fa 0x55c567815a83fb 0xedc5ef42b5884e) (w 0x10d403e4427876a 0x10d656389a30bee 0x76594801d0921 0x15616f814100a9)) (q (w 0x72262c4e30039 0x134650084cf8782 0xd5a269cb9710b9 0x87e15c821f1c32) (w 0x13561da83b71491 0x135e1da83b31629 0x135439e86fd1122 0x225226cc85d0002))) (q (q (w 0x14643da85270362 0x1bf445588910e56 0x135439f873d0cb6 0x41da83b305ae) (w 0x135642e84d90faa 0x13661da83b31c71 0x7227dc5d51135 0x2cc20a450389fa)) (q (w 0x1de03b815e8a13 0x1ed20afc5cf1119 0x147c3ea81770362 0x135e1da83b309ae) (w 0x372285c3e11119 0x39343ea450d9496 0x144e1be87128a23 0x1b5c45389d709a5))))))) (q (q (q (q (q (q (w 0x1bfc27186090c16 0x149c26c86e9167e 0xed41db83b31156 0x225401888750002) (w 0x134e44884d51086 0x136608d80850879 0xf3600e83cd1345 0x37fc317832517d1)) (q (w 0x3024271840b0b12 0x86c5fc83e1003a 0xe9452381a28a33 0x80a29cc6d70d1e) (w 0x80e1f0801d09ea 0x274423bc4771345 0x175c44f888d090a 0x13ec41384d30ba2))) (q (q (w 0x135c26944f5904e 0x109c39e86fd09af 0x217445588910002 0x173c2854427914e) (w 0x13d426a88431c86 0xecc05a851089f7 0xece04284f5076a 0x13ec2da89dd02be)) (q (w 0x57e27a84d51086 0x164c64b8d111a15 0x57c44f8c150512 0x86c42e84271122) (w 0x57e27a84d51086 0x10641a38d010c45 0x1ac41d98459001e 0x1734166889f090a)))) (q (q (q (w 0x135c37d873b0c0e 0xec42e9888d04f6 0x13d426983b5076e 0x217426a8843084e) (w 0x2244000815f1136 0xf7420b806a82bf 0x5fc0d043b18772 0xd446854095812a)) (q (w 0x1be43bc43b38b36 0x24940d043b5916e 0x51c0a0899e876f 0xf760588414828f) (w 0x268c3e68489016d 0x1224050442794d2 0x22c456188d48143 0x116646b85cf0b9a))) (q (q (w 0x134e29e84bf08ad 0xa443cb83251591 0x135612681c1161e 0xd5c1d78a3f1bdd) (w 0xd2c2e688c709aa 0xb5c12089150302 0x1356727819e8697 0x1352133c94304cd)) (q (w 0x28d43c644d78302 0x1c3c36b8613074a 0x149c57344f59ca2 0x142e5398e1489f7) (w 0x3400381ad18b1 0x2b2a288c13f030a 0x14ee43e887b0a4e 0xc4c29ec11b0879))))) (q (q (q (q (w 0x9fc1d286cd0d6e 0x29ca142c085050a 0x117c24e854d0542 0x1f427c8a5111ae) (w 0x12441f084e309fe 0xe6c08d81230f42 0xa144c688531142 0x9b41cd831d10a6)) (q (w 0x1f8c02787be850b 0x235447c88df101a 0x126c54b449d82be 0x14d407c454f955e) (w 0x2b14222854681f3 0x15466668c9e8a8f 0x154e18889b1033d 0x36440d0865d0c85))) (q (q (w 0x2d722b2c8ff0fca 0x15940cb8bd1085e 0x1d6433f8d911022 0x23fc554822f0d0e) (w 0x24443668e6f0f82 0x97c1cd87e50342 0x24443668e6f0aca 0x8be3f2839b0342)) (q (w 0x16c13186510e4d 0x190c07680210846 0x67c592851d032e 0x24444c9867f0eb2) (w 0x57c29786cd0d9e 0x15964d9808881db 0x26aa2b3c2771295 0x58a2b4c32f0246)))) (q (q (q (w 0x361c2b2457b864a 0x2e4c2bb457d99fe 0x59439745819366 0x152c06c899c82cb) (w 0x1f0446b846d12b2 0x21b40d5895b036e 0x221413b89c70366 0x366429812d036a)) (q (w 0x124448745839b9a 0x6ac4ac4585825a 0xda436a870b0a92 0x13fc28288d7063a) (w 0x6cc3bd858509c6 0x221406c80890b06 0xb3c4d240d9836a 0x160e4ac888509c6))) (q (q (w 0x160c24883d30aed 0x271c4b688d7000e 0x6cc09681b5110a 0xf4e06c81b70356) (w 0xb3c0bb82cd1815 0x152c43685810e1e 0x25641e9846d0176 0x6cc0d488d70f82)) (q (w 0x6d406c81b70356 0x4b4464800d000e 0x2ec08083648177 0x23fc07c88fc81b3) (w 0x426e84e30a0a 0x1f044368101025a 0x36446b80bb030a 0x394c222854a8177)))))) (q (q (q (q (q (w 0x293c36386fd0e16 0x357c05a882c81b3 0x4b60a0847508f2 0x23fa1b2cc4b00f1) (w 0xda436a870b1ca2 0x124433284e3064a 0x1dec044890f1586 0x221446480a5016a)) (q (w 0xc40a0812d11ae 0x76c49083c086d3 0x614487857709ba 0xda40d4843d0202) (w 0x54003812d11ae 0x4b601881410176 0x104c28b820506e9 0x11342ce82a50546))) (q (q (w 0x1bb439b8bdb074a 0x1c3c38286d70cb6 0x238c46b846d0a9a 0x21b445c8031110a) (w 0x23fa1b4c77b0112 0x6c447e87c11b6a 0xf644bf8369154a 0x321404280a309c6)) (q (w 0x259426e84e1064a 0x3fc081886d17d2 0x33fc2be8089059a 0x1e84464812d1b0e) (w 0x40e0a080010176 0xb3c19781770411 0x6f40d888850f82 0x1e84464812d90da)))) (q (q (q (w 0x40c42980010176 0x3641c488fe8413 0x23243e0895902ee 0x262c5cb40d990da) (w 0xcbc47f83698a4e 0x6bc0d6888508da 0x21b410488d701b2 0x2ec3d088c91172)) (q (w 0x82608188530002 0x6140d689c712d9 0x50439783a50f82 0x40c429832f0412) (w 0x2d421e9c0bb0f42 0x243c5618bfb093e 0x6141678a4e87b3 0x1cdc1ec89c702d6))) (q (q (w 0x22141e986cd0d82 0xb5c1048141000e 0x82608188530002 0x1b1c3858a4b09b9) (w 0x23fc01e872b093e 0x8240d787c112b2 0x232416b812d11ae 0x50400080bb0f42)) (q (w 0x2ee436810310a6 0x11d4081c4791abd 0x71c3bd86f91172 0x214006840d122a) (w 0x21b405d87e512c2 0x10342f186591192 0x24540188885001a 0xdfc43680bb0fca))))) (q (q (q (q (w 0x23fc018888510da 0x82616b8552825b 0xcbc1e9c86d122a 0x84c3d081c9110a) (w 0x409688530386 0x21b2096c0bb0fca 0x1f0446488ff1676 0x1a1c3ac89cf0d86)) (q (w 0x1f940968d93033e 0x85447e43d98176 0x14bc16b8a59007a 0x46c46488ff10da) (w 0x8561ec812d0f82 0x11e420b8931045d 0x22143f28d9308ea 0x23fc29780bb0062))) (q (q (w 0x3420687c11192 0xf66096821510a6 0x2874192866517cd 0x2640768089172e) (w 0x364c4088007045e 0x22146c880bb0fca 0x232447f852f0062 0xf64006840d0f82)) (q (w 0x854429812d10da 0x2660618196800f 0x194a061c15f0ca1 0x57c36f412d82be) (w 0x8be0af83c2842b 0x26ea1e1c15f0dc5 0x57c37243d982be 0x104e0af8694881b)))) (q (q (q (w 0x1922222c15f0c89 0x57c5ea444d82be 0x12460af8bcc88f3 0x1d1228bc15f1835) (w 0x57c5a1457d82be 0x14c60af85308b03 0x354a027c15f009d 0x57c5a2458382be)) (q (w 0x3be0af80ee8b0b 0x3922c7c15f1c25 0x57c27940e582be 0x26e0af809a89e7) (w 0x119212ec15f04b9 0x57c595446582be 0x16660af8af68b2b 0xbaa0ebc15f03ad))) (q (q (w 0x57c15a42eb82be 0xad648881a082bf 0xea2cdc0ad0e05 0x644542403b8062) (w 0x5be0cd816e8b3b 0x156a002c00d0009 0xc409a421d843a 0xc471182ca826b)) (q (w 0x156e2bb83428597 0xf622bbc5350469 0x288c16c859f888a 0x86c64b42d98622) (w 0x32ac539854c8b4b 0x153a2dfc0c10b63 0x1e5a2a7c59303fa 0x30722e2c7a704de))))))))) (q (q (q (q (q (q (q (q (w 0x222f1ca050ba6 0xc861498321047e 0x332c4b985e3163d 0x52e0a584148bd7) (w 0x1f9408f81ab0f41 0xde43278583088a 0x2044471886d059e 0x1741b842cf8736)) (q (w 0x35741d1405d86de 0xcbc09183d2882b 0xf4e29e83d28bdb 0x23fa2fac0590409) (w 0x1856436860586fe 0x1ac02684a70e05 0x142404d892109ba 0x46c0938505062e))) (q (q (w 0x19640d0819f0042 0x228430a8a4f0d8e 0x110c48a886d1022 0x30413b85ed0f42) (w 0x1361cd830b063a 0x127c0be8aa508b1 0x1124096851f0ab2 0x8416b85d3012a)) (q (w 0x67c093811b0342 0x26c02688b88137 0x204412a82a30ef6 0x1b1439d86fd1192) (w 0xe6c185831d079e 0x1b0436683a1064e 0x19640d0827f0112 0x21b420a8a4f0d8e)))) (q (q (q (w 0x21c2c1404d922a 0xc9c026864f0d4e 0x67c1d0827f065a 0x1b0432c86cd0342) (w 0x238c52784150d8e 0x13648a886d1022 0x190a04dc86d0c0a 0x3920bec3870902)) (q (w 0x15341f9801b0a4a 0x1c2c0ad81570a92 0x154c02b86bd0cf2 0x15e09188330622) (w 0x153400d817f02bd 0x56c0cf89750a92 0x48c33c86590e16 0x14942fe8aca8037))) (q (q (w 0x111411782e102fe 0x434335866f0d56 0xfdc00f80e70976 0x7e177815b02ae) (w 0x14941f882d901dd 0x15242a6817f0046 0x2444387819f12ea 0xbbc00f86750cf6)) (q (w 0x1af4364862f0626 0x48c02b801b0e9e 0xcd43ca401b89de 0x1114327401f917a) (w 0x28c05a87728047 0xf141dc818a80af 0x39e6e7880281cb 0x12da077c0ab1ce9))))) (q (q (q (q (w 0x43658983610c3e 0x138c18a893d0c51 0x182c4e28d1f0236 0x39c13988a9133e) (w 0x1624103828d14d2 0xb5c1108da30b0e 0xeec1dc81eb0616 0x135a0abc1e70fee)) (q (w 0x33244a286cb0236 0x1fec403899f06fe 0x91c0ab88450062 0x55e00087f703ce) (w 0x1a144b040338066 0x39f422f88930a4e 0x1fdc405845d010a 0xee4300899f1522))) (q (q (w 0x2fb436581570776 0xce01981e7111e 0x55e0ab86f10ba6 0x214a0adccc90fad) (w 0x540ab40df81be 0x57e5b18c5502af 0x180a0c5cbe90111 0xf0458941e78ae2)) (q (w 0x2bec43c42218872 0x154a117c37f0302 0x174c58e427f8246 0xe5a146c3970582) (w 0xb666f285271886 0xdd211cc23917d1 0x2b5a170c967148a 0xa3457d42ef85ae)))) (q (q (q (w 0xf3a188c5d3118e 0x75a1b0ca4f12ee 0x1c2c04a8add0b06 0x149c40e88ef0cb2) (w 0x1284275859e83af 0x15242a5841f00b6 0x1c2c0d08b1b1ab6 0xe6e29486590dfa)) (q (w 0xa3c1928207061d 0xdd41bb8247075e 0xb5c35e86c7149e 0x376453c878c875f) (w 0x160c0d143f190e2 0x11842a583d9088e 0x18aa1ecc6590e16 0x1b543a783a50462))) (q (q (w 0x60442d43d987b2 0x11346d543f390f6 0x258448e809707ef 0x4c41a24095812a) (w 0xb5c2938a24812f 0xddc3c687a70302 0x11163e68aec868b 0x1f0222cca5907c9)) (q (w 0x2d721f2c7c707ca 0x1b64301446184b6 0xac00e44bb9ac6 0x1cb4514402b887a) (w 0x2dbc27044d78a36 0x8fc132455989be 0x29922b8c293052a 0x33b44da402f805e)))))) (q (q (q (q (q (w 0x29c0444587864a 0xe6630f83988b3f 0x13822f6c2bb0111 0x18aa21fc4df087e) (w 0x2ebc11244e19a82 0x18160188a751292 0x20ba30ac2af0111 0x2624728461786fe)) (q (w 0x22413489ec8c33 0x186e4ca84b684d3 0x36ba157c2af03a1 0x187668b84b70b9e) (w 0x188601882ab03a1 0x2302311c6b10111 0xe741434627925a 0xe761d48cf0850f))) (q (q (w 0x1624317893d1805 0x5660ac88508753 0x1fa418385d90fc9 0x9c3d7463b8fa6) (w 0x19161bf873106c2 0x2fa2157c2af1b7d 0x1a7410845718ae2 0x193650e80888c93)) (q (w 0x15c610d82390ae1 0x966271813d04b1 0x293a03ac29700e9 0x222442b890506fe) (w 0x194e0e182128ca3 0x1ec32ec11b1439 0x71c3ba465f82de 0xbe456d80be8cc7)))) (q (q (q (w 0x341c147815f0b6a 0x86c14482bb092a 0x15c417d8b8285f3 0x1dbc154811b0cd3) (w 0xbe410d84430336 0xaa643288730a4e 0x19be08d89ff1601 0xf2e46d83cb15f5)) (q (w 0x1e046c182590cd9 0x44a336c44311ba 0x1b0c489826f064a 0x57a089c91d0d0e) (w 0xa3c1238375059a 0x44c33682bb092a 0x1a1c48886c30e0a 0x60410d8003123a))) (q (q (w 0x57e2eb80890552 0x89c1db80c10d4d 0xc9417d881d11de 0xdec1bc80bf010a) (w 0x15c45f48b8306fe 0x46c50e89b30472 0x176c0cd828902be 0x60410d80030886)) (q (w 0x2fe2eb80890552 0x5fc27584e507b1 0x2bec41b838b071a 0x21cc3058527046a) (w 0x216c438883f0636 0x15b443288670fea 0x8a432440c18bb6 0x1b5435e83a51806))))) (q (q (q (q (w 0x154c1bd837903ae 0x216416b833106c2 0x2bec293881d11de 0xd820afc1810bae) (w 0x237442581d786fe 0x2bea0afc18102be 0x21f4445828f8a4e 0x3040c083cb02be)) (q (w 0x27ca05fc56d017e 0x1dbc1fa80910462 0x1d4417c862b0c5a 0x86c2ed856d0a72) (w 0xe341c5860b0fea 0x2e0c17c82fa8183 0x57e10d811b0ae2 0x1b343b789111ab1))) (q (q (w 0x57c06083a105f2 0x21c4221819b047a 0x264403a8ca68183 0x3040e187b1199e) (w 0x1d643888730c16 0x6041bf865d0225 0x70c03883708183 0xcfc68287a7059a)) (q (w 0xbe405c4113864a 0x2e610d8293193a 0xedc34386c30225 0xa5c15d8abb12c2) (w 0xfe406089050172 0x66c00180750302 0x2fc2eb80890886 0x18b438e8d3a80eb)))) (q (q (q (w 0xa9449386610c56 0x27cc34482d10546 0x1dbc0488d591cd2 0x70c3c68213038e) (w 0x2e63fa88670bb6 0x1ec4089cccf05cd 0xc6c439860b0172 0x15b442d8871107e)) (q (w 0x147205cc075017e 0x70c4b08cf90892 0x1b1c3d286590dfa 0x215c48286510ad2) (w 0x2520afc1811112 0x326425187610d1e 0x1fc442c87af0c8a 0x60419f8331004e))) (q (q (w 0x1ebc0768e1a812b 0xd841d087f110b2 0x154a118c18100e2 0x8c401382d70ca6) (w 0x57c0c085db012a 0x1e3c0e187b2812b 0x210444582ef14b2 0x2e40c0815f012a)) (q (w 0x1d600080bf00ea 0x256425828f10b1 0x1e5c623833f105d 0x21414a40b9919a) (w 0xa5c08d82511306 0x341c5f4855103d2 0x224c5c58a771a0a 0x64432f40bf8436))))))) (q (q (q (q (q (q (w 0x13a4488875905d6 0x26a436686cf09e2 0x1e5c05c833f172e 0x233c305837f017e) (w 0x218c461821b0512 0x14c417540bf919a 0x12cc3ac859d0922 0x1b3c094836107ea)) (q (w 0xdfc19489a9046a 0x233c30583411356 0x201405f88490662 0x446688631186) (w 0x175c044807510f6 0x57e26c891c80eb 0x34e242847701a5 0xd0445f4231846e))) (q (q (w 0x21e443088bd108e 0x96612c8dd68553 0xdfc0608361108d 0x9c445e88bf04d2) (w 0xaee0cd887910c2 0xcf403e841d16b9 0x98441b838b047a 0x219427d852713f2)) (q (w 0x176c00e80d309c6 0x182c43887f510be 0xaec42d887310e2 0x30404442d180ea) (w 0x222448282e79b2a 0x12245978abc85f3 0x8e440f43cb88be 0x102c06082891bfe)))) (q (q (q (w 0xf8410d8e4313a6 0x267c24f876a8183 0x103c04287cd1c9a 0xf2c4d1845b00fe) (w 0x66c06080891b2a 0x7427183e10302 0x1fc17388dc80ff 0x15740168ac280ff)) (q (w 0x35b429d8771093e 0x1fc001887d1116 0x8c400e84e30302 0xb603a82bb05a2) (w 0x1b1c32c815f12c1 0x294203fc1810ca2 0x30627c807d08aa 0x1e3a0afc8ad0f4e))) (q (q (w 0x57c0eb88770182 0x741f0803f05de 0xb4168818100fe 0x1522016c0750576) (w 0x7945fc40c18e16 0x248c24481068577 0xb4617388be820f 0x2942016c02d0001)) (q (w 0xac03e84f9017a 0xf8406988c10172 0x18a205cc893003a 0xa5c2c48b9b1252) (w 0x2f630585f70be2 0x249c5cd8ab50c51 0x18fc3b0875d0dae 0x182c1bf80bd0b7a))))) (q (q (q (q (w 0xdfc0cd80b8817b 0x446780bf10c6 0xb443d8075115e 0x138c10383a88173) (w 0x2fe00e8bf9174e 0x233c1bf84c5105d 0xcc44318075115e 0x21ec46680b91092)) (q (w 0x2772016c001005a 0x22fa03ac5711b36 0x2e645e884703ae 0x310a1d4c02d18ad) (w 0xb41d482d105ce 0x214c0eb88fe85a3 0xb41688c570302 0x2e40168d690b9e))) (q (q (w 0xb41688c570302 0x4ba05cc02d1bca 0x1764192823d1a7e 0x21942e88089098a) (w 0xb46438886d10be 0xea668381fb193d 0xe7405385b713b9 0x4bc11e43cb991e)) (q (w 0x14621ecc85f064a 0xf641d286d1124e 0xfe41e5876f054e 0x21b416885d10112) (w 0xb4605c802d10e2 0x1d21ecc0851579 0x31f42b84075814e 0xedc36680851222)))) (q (q (q (w 0x23fa20ec181074a 0x13142ec444985ce 0xa9c248c77708ef 0xc941d444d9883a) (w 0xe7403a821b09b2 0xbe422485d10112 0xea616880b9005a 0x17621d8c4ab0761)) (q (w 0x154419289f30cde 0x21405980ad100e 0xa4c12682ca89b3 0x1dd415384d913ba) (w 0xe7403a821b1192 0x232446085d10112 0x2e401683a9119a 0xcfc09787a680eb))) (q (q (w 0x1e04153841d064a 0xf2c4f783f905f2 0xb9c2e880890436 0x2e403a82d10892) (w 0x2bcc68242cb805a 0x180c31f82cd0bba 0x1b4439b8759124e 0x182c5cd86cd0d9e)) (q (w 0x1dd446782a706fe 0x2241ce83cb0aae 0xb2c46688c90ba2 0x2e401682d100ea) (w 0x1a5c152869080eb 0x29c042877b076e 0x2241e9837b06f2 0xa1447e831d06c2)))))) (q (q (q (q (q (w 0x21b440888e3122a 0x110c016856d10a6 0x2192142c0750172 0x1314438831b0bb2) (w 0x1d4142807f0597 0xfc00e42d18172 0x247218ec33105f3 0x1b3404289110a7a)) (q (w 0x124415383a5076e 0xc761658181063a 0x8221cec02b1781 0x7421e803f0236) (w 0xb4418e80a7073a 0x174404482cb0302 0x82603a80b9050a 0x2304424833108ed))) (q (q (w 0xb410488cd1192 0x154a104c0750172 0x1fc43842858426 0x741f0807680ff) (w 0x2e4104885f00ef 0xcc442280768597 0xb5c142407f80fe 0x1fc00e803f09fe)) (q (w 0x1d405c82cb0302 0x224c03b40758412 0x1d605c820900ea 0x7401584e307b1) (w 0x1f422f8a508057 0x741f0802b8056 0xec42082ef0f1e 0x216c1f9887710fa)))) (q (q (q (w 0x21dc4e080771382 0xb403a8889110a 0x15c4044402d8002 0x1f6059859a80eb) (w 0x1e5203fc21b0cd1 0xcfc2a88d8914ee 0x7fc06740b9864a 0xc9405c8c9f0cae)) (q (w 0x22e410d82590bb2 0x117c1ec40b9917a 0x8267218088819f 0x7401f8331017d) (w 0x86c2a88d88817f 0xa16590808884b3 0x1472165c3f90081 0xb46431816f12aa))) (q (q (w 0x259c1ba820b0be9 0x10218ec6b70d82 0x1024020414b8296 0x1adc36082e0873b) (w 0xea6153850a85c3 0x18fa1e5c4070111 0xdb415441898312 0x1d8419886d70596)) (q (w 0x36040448835046a 0xb041bf85e90c16 0x34bc146836d92e6 0x63a1ecc02d07a7) (w 0xa44176806d16da 0x2e6c19282971a9a 0x24c137406d972e 0x1b3c36089930eb2))))) (q (q (q (q (w 0x12c2049c37f0d9a 0x359c02d83ef083e 0x1d5c58d8e510a96 0x1b1c36086fd0e16) (w 0x214049806d0ca2 0x23346b9818105fe 0xdfc221802d0336 0x17540448871120a)) (q (w 0x18aa02dc02d11ee 0x152c3848927164e 0x176c31e85850b7a 0x149c41b84eb09ca) (w 0x15f423786a680db 0x249c2a5862b0b1a 0x1b43af875d0e16 0x13942ea85db052e))) (q (q (w 0x152a036c527106e 0x1b543ac870b0b0a 0x13ac03683a50d9e 0x20dc1c5838d09ca) (w 0x149c165831b046a 0x182c3fa88670bb6 0x218c43585d50112 0x16c016887300db)) (q (w 0x8a42fa418f87b2 0x196c4b089670c6a 0xde416b868f0d7e 0xe9a114c36106f6) (w 0xbb611486ff0e1e 0xedc1d2831d0d99 0x2841ff431d8662 0x89c1528781014e)))) (q (q (q (w 0x18bc27583c303e2 0x1d4429285230afa 0xc7414b822905da 0x154c1bc837b0236) (w 0x216416b833106c2 0x20742ea80890596 0x233c47c8df911de 0x63c1ec805b005a)) (q (w 0x2f3c19e82048143 0x8d4426805904aa 0x263c0eb8af90126 0x182c0c0852705fe) (w 0x15cc212422786fe 0xcc41a083290d9a 0xdfc30588c71092 0x89e6ca82268453))) (q (q (w 0xb4050839d0452 0x16e0c783d900b6 0xa4347829718f1 0x20d457c8761048e) (w 0xa6044837f0c16 0x9bc36087570311 0x20242c382cd1ad6 0xcf419c832506fe)) (q (w 0x182c46d833f0f32 0x75c42580290a5a 0x23542ea88c10c4e 0x219446d88dd005a) (w 0x1602050c5db00b6 0x18fc31584810b16 0x1b443608759124e 0x2845cb86cd0d9e)))))))) (q (q (q (q (q (q (w 0x189c014852d0a56 0x236c30585db1182 0x175443288dd06fe 0x16e016805b11aa) (w 0x2860168407121d 0x379c0508227013d 0xb46df8dc9005a 0xb402d834300b6)) (q (w 0x30c04381a080b7 0x1664090811d0b2a 0x2860f8864f0d4e 0x343a08ec0590e19) (w 0x105c06d41218426 0x21408d80db8446 0x233c6e2891d0313 0x63e439819b1222))) (q (q (w 0x1084271802f00c1 0x22b42ed81c3031e 0xb740b4418f890a 0x100408d81f7021e) (w 0x2b0440f84170832 0x24442e3822308b6 0x35d43668247010a 0x5b424283a3163e)) (q (w 0x43e45681cd07f2 0x5a4102811b09a9 0x6540cb810500e6 0x21c102410582da) (w 0x24443608e7906e6 0x295429081050cfa 0x17dc12285c305ba 0x43c14b82a30e86)))) (q (q (q (w 0xcf43d381cd0f02 0x66c1928339067e 0x5b424288ad11de 0x2241fc88730f8e) (w 0x19cc0a7812a820b 0x164226872303a6 0x21401082db048e 0x1b0473c851306e6)) (q (w 0xe840b186cd1222 0x5b41b08859020a 0x17940c780710f8e 0x207416085d50112) (w 0xb40cd887311f2 0xb46e4805b120a 0x2b044ae8c1e820b 0x192087c9110d82))) (q (q (w 0x17dc0e98049014e 0x1b345cd82970e86 0x12140cd87c5021e 0xdfc6b5404987f2) (w 0x17f402f851e80cb 0x1d341b9863f040a 0x43e36189cf0eb2 0x43c36786870141)) (q (w 0x71c2de877f0546 0x60403282970bee 0xcdc19d8049119a 0x206447585db064a) (w 0x15a442b848506fe 0x2dfa024c0890f4a 0x1d6436689930d82 0x62448940a18d9e))))) (q (q (q (q (w 0x41402488cd1c36 0x175402d85e910e2 0x36e2024c02d11ee 0x1d8434786830132) (w 0xb7452a85210c86 0xa5c2fb85bd0b86 0x1dfc0b680a117e6 0x1240e181cd0f8a)) (q (w 0x21c42f4837f090a 0x16c082802d1152 0x2660b983a08093 0x1d6431e852108a5) (w 0x1d22087c6cf0143 0x1d0c2c4862b0142 0x16f408783a5052e 0x1214305823d1256))) (q (q (w 0x170c09e808e8143 0x15ac14b849f0bee 0x182c18d88631322 0x43e0e187b1090a) (w 0x24ac095c5bd0131 0x2840e18071021e 0x16c0168973090a 0x28608280490c16)) (q (w 0x29540c085210051 0x121405e84e30f2e 0x1e7c2e985d50f2a 0xbaa014c5db067e) (w 0x16040c884810302 0x18ac24983f503a6 0x1b043ac89270aaa 0x14842598561085a)))) (q (q (q (w 0x138c36686cf0da2 0x185c5cb82350132 0x176c2a2819b0052 0x2f2014c37f0c16) (w 0x77c230410f95fe 0x148408784850bd6 0x1d6431f8641085a 0x182c2ed8b9b0d9e)) (q (w 0x53e19e833906fe 0x16412a88b30409 0x178c0d083731ae2 0x168a0b1c19b1b02) (w 0x318c08d84cb1afa 0x1d84347807b0a86 0x138c2de85c30c7e 0x2f42fb810f0bf2))) (q (q (w 0xa5c192837f0c16 0x1a3c32d8162817b 0x7840f1860282c7 0x1904216825f16ba) (w 0x58c39f87610c7e 0x53c05e84850926 0xdfc30585db0336 0x16c08280a10052)) (q (w 0x12419e8339005a 0xb4c2be83b4817b 0x18ac249848103c2 0x249c08785e306e2) (w 0x10b452a89110d82 0x12cc36686d10a42 0x2e5c11a809909c6 0xa40e180bd0c2e)))))) (q (w 0x12430580a106fe 0x41402d802d0336 0x1940e6829e8053 0x1c2e6809f0f3e) (w 0xd341fc853f0c02 0x379c1928331067e 0x3c90f19fe 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,114),(1,127005874454574),(2,869281600038428811),(3,41210936217157693221751983676296994847),(4,810744151738220686),(7,8892204440823505682574),(9,98967590600851),(11,1116972981198831736),(13,164713282907300581937537245383196120678425),(14,15503917263),(15,9150512885651294593079),(17,247603725516224686323537100806),(19,123707273224246),(20,9150670533630968209439),(21,4685773946989802672463816899682330),(22,136354945564703),(23,123709555335369),(24,1581239),(25,770195809891303502),(27,8523260549400206245943),(28,1035927981598695563),(29,12281847872),(30,37782326473739374294351901),(31,14564114486),(32,1035928528602734689),(33,571996608915730494711707213879),(34,12766119758996068589594),(35,1035946675779780808),(37,173179591688272),(38,72539792432453600099622943),(39,309515236545769524621889232925),(40,788217356501565579),(41,69287875487300939246086667978653515793),(42,8523328103945447137414),(43,788217355561451536),(45,9150593972437302911007),(46,1414163272303001611),(48,8302007725051442905245),(51,131955221004312),(52,15100739608),(53,116561924391106),(54,41210956499557323235437636020962074682),(56,12886179901),(58,1040432129304018990),(59,127008694198466),(60,66497856869814173953056908),(61,157240632008726),(62,8855369496720516964464),(63,69823066965558152855208080),(68,1425454),(70,115462009774223),(71,1013425378772484246),(73,6510963002542203947807878729392159),(74,67706560923133064484479002),(75,1008890439305085024),(76,4612208495362153349176),(77,8854955130914746064927),(78,596749967690269139898234003485),(79,16108011610),(92,337599989511191211611562794677960989851713),(93,131952066846832),(95,571996610096425681727873622075),(96,235851754471512),(97,1823976541990764550),(98,1085473624812920889),(99,113812406788231),(100,72845455409661261185933454),(102,113643639274792353150722073),(103,7711383090889526337562),(104,3394610782210705539086),(105,1085494518890488002),(106,819738701105192983),(108,72541305079004284171444279),(109,1085491219147178126),(110,940931153109909574209830920251),(111,1080963973845483571),(112,126457662865432),(113,72846045561347634380341390),(114,1117024664487215299),(115,1080977170065604742),(118,53337808909396279935152094368141361167),(119,127007485845643),(120,2028471242300489109506482273075206),(122,9187514500330670375112),(124,37783396492990288788676637),(125,7969948303029691416722),(126,112163474841735),(129,123708951339150),(130,9150449819865831710751),(131,1085481322737418398),(132,126034796605192810220724249),(134,75264524642104469603319961),(135,4888617853996325480650741540986939),(136,16624574865262352122691598),(137,386275075653531618463116091421),(138,6369444191570174390306302847287351),(139,4462655056206179551408873255616652),(140,62569364446896191171780767),(142,30225064172451068555624463),(144,767590832042617238132737105951),(149,8744319704667785756728),(150,1841990940500246534),(151,571990867219176207610987880582),(153,788217356300263559),(154,74960558977053760920043654),(163,87421308977276),(165,8486434619644103827553),(170,3549773284930045095105665733976090),(171,107213860454534),(172,126457663111222),(173,13087727646),(174,1072109273214080734491128037431),(175,8892308038459885322264),(176,113648177637742084650664052),(178,34759015656393339046174742),(183,10469236763),(188,1013416022721683479),(190,114859537981668596111482906),(197,1040432681274490926),(232,1035927981665935533),(235,37783396492972694656442394),(242,873790146729820294),(243,111829918476949987696984103),(244,873796743799586950),(245,124804368777350),(247,10201333784),(248,14905419600110310195234),(249,5030631862747612108302154076405898),(250,1085491219483205826),(253,1080969475833340048),(254,9187564043225642967215),(256,1013429216861216791),(257,127008694198414),(258,30225064158939170161885194),(260,1040455772025577518),(262,12987210468605815431256),(263,1013431425616298014),(264,767611684168065468537604784168),(265,1013393482733314071),(266,1787984033285242952),(270,1049463519492432011),(271,1121528813870129327),(272,9187577559523089989808),(273,1085491219147604110),(274,1035927981128999046),(279,4178651785109840639047353982476319),(280,1085494518890487886),(281,1121528813870252205),(282,4612208486566060326968),(283,132506252238926),(284,1040432131384664214),(285,109962371203209),(288,477898052143236709364611104790),(289,9187514500330804592840),(293,1121522766153629891),(295,1085497266461483153),(297,95669055742090),(299,2332719768173730046861926101008415),(300,69822624248208382640603270),(302,386577386038335467288713041540026365878298),(306,98967926169768),(307,8855301933380122976286),(308,113262583988255),(309,1121528813870096557),(310,16108011567),(311,94905288935630121780789279),(312,113260301500443),(313,136905372786883),(314,1117024664487215311),(317,136903090692231),(319,2066283061724846440473),(322,100615381377070),(323,6368961371981203983421693099384878),(324,132502896615590),(325,1117015867454496920),(326,126457662414941),(327,4612122917624323760154),(332,36573585072016539659739153),(333,309519770017737202917385166862),(336,1080969473349263407),(340,11807033213144284971086),(342,96218878451854),(343,1035927981598810170),(345,824254950418817166),(346,227051231723534),(349,69823804943417936849223814),(352,15436726396),(353,157240632008718),(354,74961001419654264299044920),(355,1121520016837673154),(356,9150296712870456139806),(357,1035928531354198113),(359,39879111664373728429390281215785910278),(360,12766155791090414207007),(362,16711606425),(364,131955220553821),(367,1040445325121413270),(368,8377068488243220769338017951662106),(370,1117015863091757145),(371,69822218154075798098108447),(372,716152614362857526),(375,36574249060222102396944409),(376,13652184952592550117426),(377,123708346933398),(378,9150296712868308394014),(379,932332544376094855),(380,127007486033974),(381,927828394523099279),(382,932341339932188702),(383,309519770017737200168606097422),(384,136904768463029),(385,131953609588783),(387,9150449851754554531870),(388,131955221250102),(390,1116978477548396571),(392,8486430068761247866906),(395,16711803081),(396,1085479123579953294),(397,1116998272918437945),(400,55314997863460324112515214),(404,4464634540573453680695),(416,11806479223652350386231),(417,131956832206944),(418,3833751785436357697108280883798040),(420,1414224295265525810),(421,338961118208069118380643366106148582449174),(422,131956831862838),(426,1008893737839968352),(427,9187347845152077373612),(428,9187577558973267321032),(429,4611951758295274070030),(430,8597218666330316988586),(432,36574249087246450819522586),(434,544748932320243194737175191692),(435,123705729687635),(436,37782510941179012280967224),(438,614087780321099770252730531905),(448,1035941176275222675),(450,1441253593973268539),(455,9187564043224904753297),(456,869298643206906003),(457,1049437680969285774),(458,5030592241108649894432788919566391),(459,113256207982670),(460,136903493329049),(461,39187862002565851698234421603996778570503388545030),(468,4169401060404111015953),(469,1040427732599824519),(471,1059735010793124028277760385050),(472,1040445327000789077),(473,1121523313090658473),(478,1121528813870358744),(480,136903761952962),(484,309521584070576447957808717883),(485,9150666050926625431598),(486,1040453023850643650),(487,1441218405574606903),(489,74961887327300494340022337),(490,614085967080020912123780710544),(491,1121515617918664857),(494,113810125013127),(495,9187564043776003088578),(498,1117024659453141020),(499,1020159315624173911803374870587),(500,1035941177416278150),(502,113811198828679),(504,74959009148776305798889527),(505,105557411487771),(507,16321753051493542756696070),(508,12282355847),(509,37783396492999085485949016),(510,7600923335263932358715),(513,8855446081008154804368),(514,75264524651106718908276895),(516,13893034119),(517,113812742463627),(518,1837523629186318408),(520,75264229494205337832972438),(521,1769969634775760968),(522,34759015660898587941142554),(525,10469515325),(531,72846303959899646807228554),(533,37782510941179011878084630),(536,69823288434587174737920102),(537,5050877131127955068161976721178768),(538,72846303964405996555993241),(540,1121528813870227632),(542,127007485771918),(543,113812742258830),(544,1085466478256726191),(546,12953313415),(549,8892344074404938547394),(551,30226244894692669982834698),(553,1117025213840326863),(554,1085484072456282306),(555,121510129402006),(556,5030423856781267796783771928715319),(561,98967590625448),(562,123323420671525002857349199),(563,1040445324047597707),(564,8892285520462017511618),(566,1080987069696835665),(570,1013423729303273619),(571,69823103579789034422542392),(572,14942272545964605792262),(574,75264155599128906498711686),(575,1013431426757443741),(576,1414190210337841178),(577,1013431425616593053),(579,1121530463808970977),(582,1085491219147350155),(583,616566985867709923647262564412),(586,96768768483467),(587,9187564034978970435768),(588,4612172457769041354800),(589,1008923428546789520),(590,69521499480840709301821490),(594,1080990366487117992),(596,9187564043226247192770),(599,7084369466306188484638),(602,9187564043225978699970),(603,9187564043223227007144),(604,1040445324047597713),(605,33800682143498843958449921802457903283449052364834),(609,8892344074404334502082),(610,15503843417),(611,131956831944768),(615,1121523314701467842),(616,1121528813870244034),(617,123160135041174),(619,309521584070553929409513275418),(624,8296436495377361965758123587502114),(633,36271464338120168576712728),(634,450656118093146693596848070704),(637,4612208495364301086808),(641,136904701649103),(643,4611951758295274070038),(644,113811198754951),(646,63145470000320874737957369572219166779),(647,896312544523829383),(648,7600882812768327278739),(651,2028369718219765427300904573444102),(671,1080990368299081867),(672,1585329197751664657),(675,871614364352427296577523671066),(679,616566985868155845438965407888),(681,2066283061724846440470),(684,13288784018),(685,9150666050929377599622),(687,9187559539076260069576),(690,1040432131183132718),(691,8486326530504804843567),(692,37783174906860529969782809),(699,37783211944467164335374365),(700,136355548954671),(701,6825588074235742601238),(702,299613227610234533879222730786),(703,16443408564),(704,4132561611054912176172),(705,14351814606019314769930),(706,7707625169460437396075983185518664),(711,15052993577442018426905),(712,13282160193960348811304),(719,113809185431598),(720,13893132430),(722,9187564043223428407471),(726,9150670557827942711496),(728,510074822090312227735426498608),(735,510068776465049429567603081233),(736,1639371844329504812),(738,94906284942713212645924888),(739,1085468127255675049),(740,75264524556531677361733805),(741,131957301805228),(748,4464621025927824416824),(755,4612194978517769224241),(756,136354878570616),(758,132503030603822),(767,1035941174060400774),(768,1080990364205138054),(770,1121522765549543591),(777,37782510941183410327478320),(778,132503030833198),(779,37783396492985339442847800),(780,37782510941183410327478328),(781,75264524642084675843883178),(782,9187518993483057954984),(784,126456790638765),(785,1121528812326428718),(786,1080990368567386267),(787,123151745015835),(797,614090802119094960405026111518),(803,114363102060679),(804,421967084667289578646179748031015021772834),(805,6715330993791345016878),(806,571983612040409045366091399194),(808,777501305156404365060546715674),(810,15089887040847405711394),(811,101167352111273),(812,3514655),(813,3547451),(817,123705594953744),(818,116010826260627),(819,3481873),(832,3514653),(838,136905573728409),(839,3547423),(844,1765472633426133038),(845,936862535235526815),(846,10884029392041627942946),(857,9187406391946964574286),(859,3383607),(861,3449143),(863,3547447),(864,3383611),(865,3416379),(868,13872496542762679066649),(869,711649014735487006),(875,3547457),(878,1121523862846480534),(887,1121528812326723753),(894,3514715),(897,1080944184179867760),(901,3514721),(904,1288142746279993366),(906,132506990485703),(908,13892763783),(909,1425511),(917,11585118278274758623261),(919,1441187618846343197),(920,37783396492986989851140125),(923,3383667),(924,3416435),(929,1085495068646301872),(938,4612172457219889520669),(940,3416445),(941,127007485771859),(945,9150409317152643817502),(968,8855328947281171587153),(982,1116980128896860280),(1008,131956831666206),(1014,8486322025257252274310),(1019,80273610948666),(1021,864771402066083904),(1025,927821796849270862),(1027,80273610948698),(1029,1008886590141939808),(1033,238046347968526),(1035,10470252679),(1037,7637740263871517638790),(1040,819754099772031030),(1048,118761216139399),(1050,14020088512500852293692),(1051,4464634536726975152184),(1100,710635919714376543991970873366),(1156,126453434687504),(1159,16108011694),(1160,3383583),(1162,131948911779867),(1163,9150621011629736509529),(1165,9150666047626010296409),(1166,1288079525166702614),(1167,113808983597131),(1168,113813212225681),(1169,13960339651),(1171,3449209),(1177,3579078226249758760989),(1178,4464634536726706651192),(1179,126450682552347),(1180,1589800907112128526),(1181,127007485771922),(1183,2892091),(1184,8855473062466563088465),(1187,1121515068766748853),(1192,1049465171511754958),(1194,123155772055610),(1197,8855301932278463569979),(1200,1288079525166702606),(1202,100615985512590),(1203,11437526296992653131814),(1209,15436726330),(1210,1288059732078305294),(1211,2629947),(1216,136904768422041),(1218,37783396492990289057349692),(1219,209463475404880),(1223,37783211944481458322112560),(1224,37783396492986988710199325),(1225,3383643),(1229,1116998273120706712),(1230,29319845686888028321480733),(1231,80273610948732),(1232,716158662817660986),(1233,127007553347786),(1234,3579082729848245289008),(1235,8264857495984155508782),(1237,37783174906860530037088278),(1243,788217356300238987),(1244,932341891634380959),(1246,131955221053470),(1249,131955221332032),(1250,1597590),(1251,932341340804694166),(1252,1085473625686343855),(1255,3416411),(1258,616566985867709923647262564411),(1262,1040432130981970062),(1263,71335109796399563205386286),(1264,126457662914590),(1265,85766269542459),(1266,1035913683047817277),(1268,114363102126219),(1269,113262583087151),(1271,15503745190),(1274,864774697379110967),(1275,1085495067303862445),(1276,4612208489316584456252),(1277,118761551487123),(1278,14295441555),(1279,116010759012502),(1281,100059182260251),(1284,132505715417264),(1285,72543814295617704243101838),(1286,15033663581),(1290,7084382987553988771984),(1292,32946106614362808659296262),(1298,309521584070553912365539541018),(1299,1116979576859156510),(1300,13651153631026661179442),(1301,1116976274834137143),(1304,1085473625417785500),(1305,74961665804228828026634297),(1308,14020088509751603503133),(1309,1035949424827285704),(1311,136904701386921),(1312,11806461178466844139537),(1319,11585073225236054728730),(1320,114363102503110),(1321,136353267228750),(1322,1085491220020134095),(1323,96218408804491),(1324,37783396492986988307603485),(1325,1441218405574451217),(1326,871614365274890604351371042842),(1327,1116998272919207993),(1328,932336942758183047),(1332,127007486197902),(1334,554655172496268449266531500182),(1336,936862535503962271),(1342,23576857725373137717116934),(1343,1414215499172503594),(1347,1080944184179867695),(1348,11585253399457786454071),(1350,136355549659256),(1353,1855551773201891388),(1355,136904768684244),(1356,100617260679225),(1357,157786428899416),(1358,3579078226246335963158),(1359,13825441839),(1362,136904298872982),(1363,2066283061724846407694),(1366,126454440779806),(1367,1121528813870252208),(1369,3394610777814538117142),(1374,3579064711049407315982),(1375,3579064710499651502097),(1377,127007687565462),(1378,12765709902292852490266),(1381,3579082731499056414746),(1382,1562812850090295378),(1384,936862535235395729),(1385,16711950531),(1387,4464359791307088150553),(1389,1085494518957400233),(1392,864775251229229120),(1393,4612172457769041354808),(1396,136903694680181),(1397,132505111232683),(1399,14497235079),(1402,13909362977973501091862),(1404,37783211921946417352228890),(1405,3579082731498452017178),(1411,8523368653385798901894),(1412,1589803657770450986),(1414,5050916748232006472816148891484312),(1417,1121530463808970968),(1421,12765561280205473407007),(1425,594278926414552331282430550159),(1430,1121528814205984976),(1433,114856844986735559669588028),(1434,69519064361974502640803887),(1435,13872496542763148582935),(1437,940939013525403965817992208413),(1440,75264192533107112520720444),(1443,118761148637319),(1447,118761349963929),(1449,7084346957107501006992),(1450,1441218405574606873),(1453,74961887327300491655520345),(1458,238054401105946),(1460,3579082725447916797974),(1461,7637780809464249835658),(1465,72543186845076880935141488),(1466,15503917257),(1467,1666466566462398514),(1471,7708172398804647232075067671666717),(1472,8560329705972183711912),(1473,100616455241874),(1474,127005875232903),(1475,136904701452438),(1476,113810125045895),(1480,136905372664009),(1483,1441220604597854264),(1484,15435513903),(1485,1441220604597854256),(1488,16443408573),(1492,118761551290515),(1493,127007485812883),(1497,136905372475561),(1498,75264192533143952200892568),(1503,113261911916591),(1505,74960116147105199498666038),(1506,37782510941179012280967216),(1507,14020088505352482938909),(1512,14020966716625669070901),(1517,1441187618846318617),(1521,72544072581565431730536590),(1522,1035943376841785487),(1523,1035943376841785478),(1525,7158124910807975280774),(1526,113812541137055),(1532,127008761307302),(1533,8523413689381267292294),(1534,8486326528305781686406),(1537,11437499272096421175334),(1540,127558852665510),(1542,85770228949019),(1544,74961665912330613857386646),(1545,1040432681274695839),(1552,1585335794821431325),(1556,37783396492999085485940824),(1563,7158151948349799022735),(1564,115461137359001),(1566,96218878623886),(1568,10469777501),(1570,9150287705671201398812),(1571,1116976276981891161),(1577,824246152782233734),(1579,16107814970),(1582,9150233644883486842959),(1585,14832705692),(1590,129757808771242),(1594,1121528814205984944),(1595,11585046203638290464813),(1601,1117024664621359272),(1603,86867928915998),(1604,1080979369894264862),(1605,1121523315976298665),(1606,131951998918686),(1612,114852565094406981922807837),(1616,7121294485151041167390),(1617,3394610782212584628246),(1619,4612208486566060294173),(1620,128106460790951),(1621,927820696397815889),(1622,7600761199081552486428),(1623,69521204549132506755227802),(1635,1121530463808970936),(1636,13087727775),(1637,126457663193152),(1639,85770296336442),(1640,15436726362),(1644,34758831188952601950732314),(1646,1035913683047768091),(1653,62871780364736984255660168),(1655,124806650757288),(1658,16443400372),(1662,9150404784419448447030),(1663,16108011726),(1668,1040437628540108969),(1670,1085473625686343726),(1671,11437499272096421175318),(1679,1769667),(1682,10551947470167238500377),(1687,126458871267424),(1689,1441187618913443865),(1690,94911671369464737698267180),(1692,123159127523375),(1696,123617129618052973334986786),(1699,12987070839973862924305),(1700,932341891634380939),(1702,932345739992227975),(1715,14020088509750865256508),(1719,1085463728604979342),(1721,136347495702621),(1723,96768164479022),(1725,1441187618577784849),(1728,15436726319),(1729,12987624833859011608673),(1730,127008761045127),(1731,16107814959),(1734,8265136755452319170704),(1738,4612095881731566329887),(1739,927827290380263451),(1743,13824901167),(1744,1121528813870317752),(1748,127006680727726),(1753,126456722620463),(1754,37783396492986988307562525),(1757,136904768495769),(1759,16108011578),(1760,3579078221848289452046),(1761,15436054641),(1764,16108011644),(1769,131956429406304),(1771,9150512885652569923662),(1772,1116976276981882938),(1773,16107815036),(1774,1116976278793887833),(1775,1116978477548707933),(1776,96768432914478),(1778,16107815002),(1779,136355549855864),(1783,869298643206905946),(1786,1121515068766822581),(1787,15436054575),(1788,8321753115),(1792,132504104607790),(1796,1035913684591624253),(1798,8486322025807343861928),(1800,1121528813870317779),(1804,1121528813869990061),(1805,37782289463144991978414094),(1807,101167352160403),(1828,1044962122311065646),(1832,1585335794821455960),(1833,12765583798203610259485),(1835,932341340804694163),(1842,93469629595694),(1848,136903359135890),(1849,123155906273310),(1855,136904701403248)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2400130 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c040c0816d0a6d 0xfd42c082150902 0x1b04493862b0bba 0x1b343688561085a) (w 0x2e5c11a80990966 0x36fc1bf80070c2e 0x4140148de70c16 0x1e016805b0a8a)) (q (w 0x1c1f940299116 0x4a402c8a188093 0x6841ba8ac50c7a 0x196c37e8757033e) (w 0x1cfc39e87370d1e 0xccc10240598a4e 0x2b14315805b80be 0x1b0c4e7892706ea))) (q (q (w 0x1fb2032c6870d12 0x196c1f18375048e 0x18f4271876109b6 0x1612050c52709f6) (w 0x2f62a5854907de 0x300c1ba805b1589 0x1c1435f865b1326 0x28941c383830e1e)) (q (w 0x160202dc52705ae 0x1524214810587de 0x214050805b0a96 0x1940cf81a10236) (w 0x16430185750ade 0xe1c24f84a30942 0xb5c51284d70706 0x1fe429382cb1082)))) (q (q (q (w 0x332c305885b10fe 0x175404485cd0ba6 0xa4024887b1106 0x12601680071112) (w 0x114c241847f005d 0x273c3ac8b3b0f66 0xbe42d88770d86 0x16e24f845708a5)) (q (w 0x105c02d8acd0a3d 0x46c0428223081e 0xbc343819f0342 0xfcc44480290c16) (w 0x131c665804910fa 0x1602017c007005a 0x18f458d817d0846 0x1e3c29083eb09d2))) (q (q (w 0x138c0e18a5500c2 0x249c59d86290f66 0x1a2436189cf0eb2 0x121430588770d0e) (w 0x249c59b878e80cb 0x147c3d986fb0386 0x103c20b805b0e62 0x68408d80850446)) (q (w 0xbc2b78065033e 0x2224014860b10b6 0x21f41f988830b9a 0xb42638ccb0092) (w 0x91c57c4029800e 0x1c014887a805f 0xa62848088800f 0x18fa024cd4d0111))))) (q (q (q (q (w 0xad202dc5630ac2 0x1ec41d086cd01da 0x19643987f500e2 0x24444e7870514b9) (w 0x2050c5270d0e 0x2cc0a54007800e 0x17344f240ed8082 0x174c3dc414b92b6)) (q (w 0x58e2ea8b34829f 0x149c215891f1565 0x153c50a8da082d3 0x2abc59685c30782) (w 0x2afa0b6c2730466 0x237445f87811bf2 0x6261a38e1e82e7 0x2615682b30011))) (q (q (w 0x63e25a85010779 0x8841e08cf509b9 0x14045c841918872 0x77e1a88656832b) (w 0x1824095c12b18e9 0x2c4c0fe837f064a 0x78601f88591b42 0x78e31c849712a1)) (q (w 0x271468f85050299 0x1a3200ac00b002a 0x72403d414d8c12 0x2ddc26e41f782f2) (w 0x1e541af85050d1a 0x218416b811b0246 0x7ae0f582ba842b 0x21406a89610f19)))) (q (q (q (w 0x48c00e843d0a0a 0x13dc21842218236 0x89e2d0856d003a 0x18fa114c70b0a81) (w 0x1b0c3ac838718ee 0x68c55386871a82 0x1c5c39c82f0847b 0xb5c0d1823d0d0e)) (q (w 0xbbc01587a0847b 0xf8400e891511fa 0x1cf2015c275077e 0x95c30387750452) (w 0x10f456180a7093e 0x22400e84e30886 0x4ec0f542298ba2 0x29c201413b8262))) (q (q (w 0x91600e8a691346 0x180c467860b1199 0x1ae432c8739123a 0x302410383150d7a) (w 0x9142db8d091906 0x8a408d813b0516 0xac2e880890816 0xfc1df855705ae)) (q (w 0xc400e83e104ea 0x30a4439402b8a8a 0x21c443184c510da 0x283454d402b8056) (w 0x2114c54500f6 0x16a4127402b8056 0x345fd80b708d2 0x2b0c49d8719097a)))))) (q (q (q (q (q (w 0xf8400e8031087a 0xcd457a86c8801b 0x23343cb88cf0c16 0x149c19a815e816f) (w 0x60455985531ae6 0x109c09d840f016e 0x3408d8229000a 0x138c1f0819b020e)) (q (w 0xc400e803f05ae 0x10d428a424f8056 0x2b0c4e284bd08aa 0x2da12ac01d1412) (w 0x8a412081c10302 0x93c15c82550236 0xfc271802b0a8a 0x4ea127c031003a))) (q (q (w 0x149c11483f1000a 0x34439811b0c16 0xfc271802b0336 0x21c442f8031003a) (w 0x6a09dc24f10c6 0x1ec40e0878d066a 0xae412a811b153a 0x1fd443888630276)) (q (w 0x138c01f824f10ce 0xac2a28031003a 0x1afc25d401b8002 0x164195870f070e) (w 0x22fc1628549130a 0x2004459839714a6 0xae16b88af117a 0x1aec1ba82810629)))) (q (q (q (w 0x1c4434386890d86 0x66c2eb827110c2 0x9c42b6802a8277 0xb5c09d81270336) (w 0x2242eb884710c2 0xdd2015c01b0062 0x34436382298506 0x7043dc85290736)) (q (w 0xac27184dd093e 0x4ec08d81270252 0x9c416b82ef0f2a 0x200442388bd115e) (w 0x2242eb88b310c2 0xae00d819b0062 0x211c4248a030129 0x22fa04ac5450062))) (q (q (w 0xb6457d88b907f6 0x6c6f28181151a 0x200c002845881a3 0x127c26e8aef0262) (w 0x22e445f8dd709ae 0x138c16c8afb117a 0x66c0c082d701a2 0x315c00d8de5012a)) (q (w 0x35405b40d18036 0x1e542a387a6849f 0xebc09186fd0e16 0xc412781810482) (w 0x283406083ae849f 0x151412781c102de 0x60414740c18572 0x15146eb8c4705ca))))) (q (q (q (q (w 0x152c22388ae849f 0x1bf438581a1008a 0x9041d7811b0cb2 0x93c0e0816f141a) (w 0x2542a280c109c6 0xac06882b90036 0x3060e0816e8057 0x149c3058afb07e2)) (q (w 0x21c4431886110e6 0x400d80950056 0x235c45080768037 0xae04485d10036) (w 0x25a04ac03105f1 0x29643cc87bd000a 0x189c46d88dd05de 0x41c00680771182))) (q (q (w 0x6c01580950336 0x3603b8864800b 0x66c0158107000a 0x2b0a002c0010036) (w 0xbbc24f8799012e 0x230431388db04ae 0x102c1df855700ee 0x110c16b83e104ea)) (q (w 0x6c04a800504ee 0x3642f800c8057 0x2302015c01b0056 0x7ba04bc89300ee) (w 0x46c091825505e6 0xf8404b81810482 0xac15c801b012a 0x1600d800d000a)))) (q (q (q (w 0x2006c3bf01c9 0x141c6ed4005800a 0xb5c0e483e502f2 0x6c6e980310612) (w 0xae0028c57000a 0x70446e8a590f79 0x189c46d82ef0f32 0x6c018884b1182)) (q (w 0x1d845b284dc812f 0x21643988c99093e 0x212450180270f5e 0x25c018803f10ae) (w 0x1eec048866281a3 0x5e43058507047a 0x230c45788cd119e 0x24616b856d100a))) (q (q (w 0x902072c1790275 0x39404482b902f2 0x34416b80910302 0x2460158005012e) (w 0x17cc394858909c1 0x108c2de82610b82 0x249c28e863d0c82 0x1a1c34489cf0eb2)) (q (w 0x7240b78ccf00f6 0xae4439860b02f2 0x20fc43285d70112 0x1fd4438886310c2) (w 0xac2ed809110ce 0x4002801b0062 0x138c0678a50800b 0xf842678317044e))))))) (q (q (q (q (q (q (w 0x39fc46b8915003a 0x204a00dc0890ba2 0x15340c0870f01aa 0x1e4009402b957a) (w 0x22643de82ab0722 0x1e644b0835b0246 0xac460862711ba 0x2cc22f81eb1756)) (q (w 0x294421d8437010a 0x89c27185050816 0xf8400a84cf062e 0x66c04a82d7003a) (w 0x14018801b147e 0x394449c878c8037 0x89c2718505010a 0x2194439801d062e))) (q (q (w 0xc400d8863107e 0x6e0028503000a 0x1e5402c835f0299 0x6040938123042a) (w 0x11b202cc80105ae 0x1641a58b69056e 0x374c16c8afb117e 0x22401883090336)) (q (w 0x1666f281811b0e 0x73c14a82fb01f5 0x187412382071bea 0xadc1558375062a) (w 0x1a2444c86c30d76 0x13f40fb81790d0e 0x66c0c082d700b2 0x28fc01883091bca)))) (q (q (q (w 0x1400d8d870112 0x134200dc01b18ae 0x1400d805984e6 0x48c6dd87948123) (w 0x218442382d70276 0x22204ac0310bae 0x24404a8097843e 0x4002801b0b26)) (q (w 0x6e297803c800b 0x196436182290349 0x1fb2048c6bd0d72 0x27a04ac45d0a1e) (w 0x2422059c0050302 0x48c0b48b6908e6 0x12740e085270f3e 0x33e0cd85cd11f2))) (q (q (w 0xd3409181c10f41 0x19542c740d18062 0x15243d0822b0706 0x4c417f811102fa) (w 0x107c36187590e0a 0x2444050808500fa 0x154c5b48ab30d0e 0x1f04068819f02d2)) (q (w 0x238c47f8527009e 0xd0c67f80cf1022 0x27c018834d05ae 0x243c00080050166) (w 0x30406a407d800a 0x122405380c88167 0x2ce01880b2814f 0x2ecc1ab8def1391))))) (q (q (q (q (w 0x5bc0e080b70572 0x60400280b30c42 0x32b2059c00100fa 0x7040e5854b009e) (w 0x20043ca83970582 0x352027c3111166 0x28346b981c1068a 0x138c30281230062)) (q (w 0x32422f854d0a96 0x300c19289c9009e 0x81c1ba86c50d76 0x2141488293048e) (w 0x48c32c870b0342 0xc416b8241075e 0x2cc002807d0572 0xc4501404f8002))) (q (q (w 0x140ac40b3809e 0x13045d040b78062 0xd5c31b84dd1392 0x306018803f0572) (w 0x21c07584ef07ed 0x68426b8acb0042 0x46c26e80a1093e 0x31441b40218a4e)) (q (w 0x8442c40a1930a 0x30442b803f0fe2 0xdd2010c0310236 0x1d6402f85850bfa) (w 0x1a1c250844f0d86 0x328c559847108de 0x84293842b033e 0x110c053876d10b2)))) (q (q (q (w 0xae42ed8849016e 0x13c426862100fa 0x400280310166 0x2242ea89368043) (w 0x1e7c0e0849c809f 0x48c16b819b0baa 0x17e00280210112 0xc54361828106e9)) (q (w 0x17c0cf80910d0e 0x8404482d7009e 0x2142027c001000a 0x13c044805f8baa) (w 0x8601880050042 0x42c0c9404f8c4e 0x28cc195851706ee 0x300c33588db0666))) (q (q (w 0x13e435d85830c0a 0x115436280870956 0x29c06483750eee 0x34bc3de8247040e) (w 0x2140e082910526 0x4a409181a10f32 0x9043408659024e 0x225c00282b9075e)) (q (w 0x212c16b880911a2 0x13c03e80210062 0x1401088d50e36 0x146df40218002) (w 0x28e203ec021009f 0x182c05e40918c16 0xfbc25684f310e6 0x370428d8549083e)))))) (q (q (q (q (q (w 0x218c0b7895505a2 0x24444e787590e0a 0x219443382c30d0e 0x7043d885db0002) (w 0xc441f81230f1a 0x21ca059c02100fa 0x147453e84230122 0x1c1438389930eb2)) (q (w 0x21c443189550a96 0x117c22a84f90c0a 0x67404380c90526 0x7043d880b3010a) (w 0x4a409181270f1a 0x219441f87f510be 0x29c3b785d30002 0x175404489730572))) (q (q (w 0xc403e800510d6 0xd5c43840878042 0x18f41bb860b1392 0x117c2fb85bd0c86) (w 0x218c43985270a96 0x1a1c48887590e0a 0x1f415c800110ca 0x21ac2ea8089055e)) (q (w 0x24601880050042 0xcd443883c10c09 0x152c38786bf0626 0x704439878d0a4e) (w 0x11ec103886300f6 0x214064829308be 0xae404380910346 0x217c2ea89730112)))) (q (q (q (w 0xc441f800510d6 0x8603e802110ca 0x14018834d02f2 0x1f60e7802080f7) (w 0x5ba043cad71bcd 0x157a048c0210392 0xd6427e84a50c3e 0x90404382b1062e)) (q (w 0xb5c01080690122 0x14310807b00fa 0x14018834d009e 0x33fc0008005121e) (w 0x2bac1ae404f800a 0x121401882b90e86 0x21ac03dc71b00d3 0x1f6002804f0042))) (q (q (w 0x1d0c67e802f06b9 0xae431080c10712 0x14842ea808910b2 0x72426188510f5e) (w 0xc408d82130122 0x8dc0e7807d000a 0xbe010804f0886 0xddc19282811a19)) (q (w 0x293c0908375062a 0x2cec42c408785ae 0x212401881c90f5e 0x273c3ac86bb010e) (w 0x67c34386890d86 0xc401081cf005e 0xbe027807d0122 0x31b415e848d04a5))))) (q (q (q (q (w 0x170c20b80690bee 0x842428005005e 0x25ca017c001009e 0x902034c02f000a) (w 0x334404481810572 0x8400281791b02 0x14018806902b2 0x16000804f005e)) (q (w 0x1dbc4398d4710d9 0x351c3f5402190c6 0xbe3ed87690fca 0x2f1c21782630209) (w 0x1d5c0cb85490a96 0x1b0425086810e16 0x3374395803d0d8e 0x149c43587bf1c12))) (q (q (w 0x5ac022404f918e 0x375c00f82c4808b 0x2c8c2d0401f917a 0x1a61e383c51246) (w 0x11641fd81c10591 0x3dc644407d8fd2 0xf345d5819901e6 0x105c528843b05fa)) (q (w 0x741f084cf1416 0x174404481c51942 0x21e3f285cd0fc6 0x1c2c0178921099d) (w 0x21c3d4872b0d8e 0x1fac643807d147e 0x17442e680890fc6 0x1f743f282d70fb6)))) (q (q (q (w 0xfea017c0050fa2 0x21b443988710a6a 0x7448b407d9bb2 0x2cec47c408789c6) (w 0x264c387865b013e 0x24638387590e0a 0x8340488be30039 0x2d42e683e5010e)) (q (w 0xf9403e85d10112 0x23fc52c88c88167 0xf9403e80b311fa 0x2ce18b822680fb) (w 0x2442a540b79b7e 0x2cc62089410f7e 0x173404480b5016e 0x13b422740918ba2))) (q (q (w 0x30845e3842f00e6 0x1c2c3ab81971ca6 0x1b1c36086810dfa 0xf40bb872b0942) (w 0x1f0447f88c90712 0x238c06f87a10ef6 0x310403e809110da 0x6e40da84430062)) (q (w 0x2ca01ec02f035e 0x236c1a185d1134e 0x1ef446088dd14b2 0x6bc01e886511ae) (w 0x1f5a017c443005e 0xbe002802f00d2 0x26f201eca710111 0x22fa034c02f000a)))))))) (q (q (q (q (q (q (q (w 0x362039c7b90e56 0x1c3c32d80730b9e 0xb5c6208de50a96 0x6e423681af18ae) (w 0xbc6e9802f00d2 0x39cc050402f8002 0x1fac3f48a270592 0x27245d98ca080d3)) (q (w 0xae40e0806906ae 0x17540448621005e 0x1f6a034c0050fc6 0x1f63f587a914b2) (w 0x1c2c3ab8b330a95 0x91c1b786c70d82 0x1fa41af8a311c1a 0x75429a838900fa))) (q (q (w 0x1f4416b80690f52 0x22415c80a70fd6 0x1f8c2ea802f13c2 0x1a60008031000a) (w 0xb2419a8e73106d 0x1e143f387e9144e 0x175c02c87d88123 0x244050c21f0112)) (q (w 0x14034802f0382 0x1f9c03e87e88123 0x28400287d10122 0x1a6017800500d2) (w 0x3241b7845f0095 0xae44dc80b5048e 0x175429a83890112 0x245c6ee8c4505ae)))) (q (q (q (w 0x6d401780311bb2 0x182c1f8404b835e 0x21cc3d888710a6a 0x18bc2b98c0280fb) (w 0x1e9c47c8905066a 0x1c24493870f0d7e 0xcc0b58e568123 0xae401c89b9075e)) (q (w 0x24402785d50112 0xb5c2ed80310e16 0xce063844300fa 0x12c0198c410a91) (w 0x1a40da81af005e 0x12e0a787be8067 0xb042f48b5b01f2 0x6bc0da807d0066))) (q (q (w 0x1e5a019c00100d2 0x38a048c7831676 0x2de04480a1816a 0x23e443582d7009d) (w 0x89405080890baa 0x176c0188bb3088a 0x1a40d781b5005e 0x138c49940c18066)) (q (w 0x174c26f849f0f72 0x38c02781a717ca 0x25cc668808905ae 0xfa41128d810582) (w 0xc40ca8bb3088a 0x6bc0da802f0bb6 0x4060803300d2 0x15615c80548067))))) (q (q (q (q (w 0x181c534849f0119 0x1545fd85570b66 0x31042a487050e6e 0xc41f08087088a) (w 0x42b681af036a 0x40da807d05ae 0xbc03481af0066 0x156017803300b2)) (q (w 0x303418680cd0121 0x249c04482b9075e 0x175c32d89930eb2 0x1c1438387090e16) (w 0xe546c1801f0e1e 0x1540d781b9036a 0x7e034802f0002 0x22fc43083890c81))) (q (q (w 0x175c30487590f72 0xeb42a58cc70e0e 0x169c5968c7508be 0x28fc0448b811882) (w 0x15400f8593043e 0xc403481af0066 0xae44dc401f805e 0x15652c88c08067)) (q (w 0x446e87bd10ca 0x205c530406991b6 0x2841ab8a31044a 0x175404482b90c42) (w 0x23540da803100d2 0x1a600287dd035e 0x182c60181e70c55 0x1a4697407d85ae)))) (q (q (q (w 0x219402a88da80d3 0x16445840558002 0x15410f80890bae 0x6bc3de806911ba) (w 0x14017801f0fba 0x21c45bf8904803f 0x1ea452c8000805f 0x1f4400f87db0392)) (q (w 0x6f400287e90fd6 0x1ec3f14055803e 0x6f400289e1000a 0x1ee128808880d3) (w 0x222043c24d0111 0x2bc044408d8432 0x28610d80888123 0x222054c0a90111))) (q (q (w 0x2b404440a38146 0x2be05a8088815b 0x22205ac9f70111 0x248404440c194ae) (w 0x31e3f68088818b 0x222066c27717f9 0x2fac04440cf87da 0x3565f6808881a3)) (q (w 0x22206fcc3d0111 0x271c04440e385fa 0x3ae5b5808881cb 0x222079c69b0111) (w 0x33ac04440f7986e 0x3ee4ee808881f3 0x222083cc130111 0x14fc044410b8b8e)))))) (q (q (q (q (q (w 0x4864db80888223 0x222093c4950111 0x322c044412994da 0x4ee6c280888263) (w 0x2220a6c27716a5 0x9dc1c0400f801e 0x5e62028088829f 0x2220becd490111)) (q (w 0x4bc04441338266 0x64e2208088825f 0x2220cbcd6f0111 0x464044419d960e) (w 0x5760ae80888233 0x222064c0c90111 0xe4c04441a18512 0x69e18c8088834b))) (q (q (w 0x22208ac1150111 0x7f4044415582aa 0x71616f80888383 0x222021c0430111) (w 0x102c04441c9871e 0x73e10e80888397 0x22201bc0370111 0xeac04440398072)) (q (w 0x79e40d808883ab 0x222028c0510111 0x9dc28841d183a2 0x7de2a7808883df) (w 0x2220fec5a50111 0x9dc134420d8642 0x85611c80888427 0x22210cc3f90111)))) (q (q (q (w 0x15c044421b8c36 0x87613b8da880af 0x222053c0a70111 0x24044407f80fe) (w 0x77e0ef80888013 0x222019c0330111 0x914044421f84b2 0x25604a8088844f)) (q (w 0x22205cc0b90111 0x78404440ed81da 0x226170808883c3 0x2e005801102ad) (w 0x11742d78ca90be5 0x2dc0198e01034e 0x21441a685d50c96 0x110c0da81af0062))) (q (q (w 0x143e7803f003a 0x2008c01f0062 0x196c4c987591676 0x152c38787050e0e) (w 0x2164008884708d6 0x212c41f88490a52 0x6e43b681af0f5e 0xc400f80050f9e)) (q (w 0x173403b87e28023 0x4400287e5137a 0x7c0de8010803f 0x175c0de87d8803f) (w 0x15403480970952 0x7e0088005003e 0x1400f81bd0fad 0x6f43e7401f8022))))) (q (q (q (q (w 0xc400f8011000a 0x1400387e0800b 0xdfc73982348023 0x1f4400fca270fd6) (w 0x1c18583070fa6 0x131a018c001000a 0x5ac5c44033800a 0x246c2a6405586c2)) (q (w 0xd40d581ad0f22 0x1c141d282971aee 0x82c16740698d9a 0x2244b38d0f0306) (w 0x52c1bd80690d6e 0x2ec300801900aa 0xb5c19880050b9a 0x6613680af0686))) (q (q (w 0x6ac0b5814b06c1 0x176448b813701ca 0x27c01c801911e6 0x146df826d0686) (w 0x6619880310616 0x15608d816b01c9 0x36ca034c0051995 0x640194097800a)) (q (w 0x666f38cff0002 0x1e3c52f84ef106d 0x182c52c87b30356 0x21ec00085270616) (w 0x216c445887d0062 0x11bc2be40b7800a 0x1e04306854d0c5e 0x6ac0d681611bba)))) (q (q (q (w 0xdec1bc87050e8e 0x5ac1b0808900e2 0xc2c002814701ca 0xb5c40e80af0662) (w 0x1541b0408990e6 0xcc43e389e302ca 0x404488f880ab 0xc2c0188039016e)) (q (w 0x4002806c8113 0x6604480b70032 0x182c03e8d67118d 0x1cdc3ac89270002) (w 0x1b3436786d10d6e 0x64036c34106fe 0x6605b83310112 0x646fb806d1731))) (q (q (w 0xb0400cc0b70662 0x203401280f080db 0x174514853309d6 0x185c4d5807d1806) (w 0x1416b836d03ae 0x1cdc36086b70662 0x16c36889270d9a 0xdfc1a086cf0eb2)) (q (w 0x11ac0d687788113 0x1b404480008297 0x6605b801912e6 0x31c072824714fd) (w 0xe44d380cf06aa 0x1b0469785d50ba6 0x23741a0837f0d9a 0x2dc00c886511aa))))))) (q (q (q (q (q (q (w 0x194200cc0310616 0x1b04072800102d6 0xdfc1d086cd0bd2 0xe43d68889120a) (w 0x1c2c12e854a80db 0x194420a86c70d02 0x6ac0b587c51bbe 0x206400085e901ca)) (q (w 0x1eb4482837f11d6 0x236c0368a2b0072 0x2224185803110e2 0x552044c0050032) (w 0x3940d5816b1bbe 0x28ac04485e9015e 0x21c41bf87ad00da 0x222446d8039120a))) (q (q (w 0x1418580310032 0x6600c88f70baa 0x249c018c07d0001 0x1b3436886b70e6e) (w 0x1f8c3e887eb0682 0x1400383070fa6 0x96c102406d8616 0x3374297805280fb)) (q (w 0x14e47c87790f7e 0x14c2e6803111fd 0x1cdc493809f0376 0x1b3436786d10d6e) (w 0x110c0d8841b079e 0x36fc2638cff0662 0x16b2029c00504da 0x1ecc3aa85bd0e2a)))) (q (q (q (w 0x3cc0d8887b081e 0x332c24280af0446 0x226002885b1116 0x106c66788350001) (w 0xe9436787590362 0x121405780c9052e 0xcc4185887312e6 0x424116807c816f)) (q (w 0x1741b780990652 0xcc416b860b1806 0x16c36686c10d6e 0x41e786cf0eb2) (w 0x154000405b8f3e 0x16c3df40558582 0x1cdc35b83310062 0xf3c36889270d9a))) (q (q (w 0x6c420d81b700aa 0x1b40298089016e 0x33740eb40318032 0x142ea888310d6) (w 0x175447c81b10002 0xc603680190062 0x2743e240539bce 0xf40d8840f119a)) (q (w 0x241444485e9090a 0x1c3f488710032 0x17540298031000a 0x105200cc03111ee) (w 0x24dc29380318bce 0x131c1bf85cd013e 0x1f8404d8dc3000a 0x36fc0028343098e))))) (q (q (q (q (w 0x12642ef8bc480a7 0x23e41bf85270bce 0x2a2407240558b9a 0x26ac366811b0d82) (w 0x4ca02dc37f172e 0xcbc3d081ab031a 0x23fc05d860100b6 0x131c67f809f00aa)) (q (w 0x36fc02980390686 0x14e136830b000a 0x1b0c2e6826f11f1 0xb5c0cf86870136) (w 0x157a02ac09f0302 0xc5c55283590982 0x1f8402a811b0402 0x36fc019801900a6))) (q (q (w 0xf4423a403399fe 0xc5c0f3855f0282 0x14c00c84fd168e 0x33fc18580330072) (w 0x3f2019c00104da 0x27f43fb805387c6 0xe34045802280ab 0x34cc6bd897517a2)) (q (w 0x5ec36b868f0eb2 0x2da4387870702fe 0x8e09185270a96 0x1064056807b0129) (w 0x1224011876e80db 0x216c43387f508be 0x167c0cb4023800a 0x188c418822503b2)))) (q (q (q (w 0x1ac02a878d0046 0x219442f830b0782 0x218c3e88873000a 0x105c4ef85f68047) (w 0x8a02ac5c308f6 0x154185819500da 0x64019886b0baa 0x27f4029899e8047)) (q (w 0x226197827e80fb 0x1fac03e8df90f4e 0xa203ec0051116 0xf9a014c7fb15c2) (w 0x1e5c36085270d9a 0x2562b487990b8a 0x26e2c086c118ed 0x202c1bf808505fd))) (q (q (w 0xa406886cb100e 0x2f2014c9fd00a6 0x1d64382832515d2 0x48c34389110aa6) (w 0xfcc3c785271a4a 0x1443f887d10f6 0x26a029c2d7012a 0x2b8c36684ed0852)) (q (w 0xcbc1d083690c32 0x321c3ed878506fe 0xa402987d30fba 0xf0403584ab00fa) (w 0x176c0028015032a 0xcc02a802305ae 0x56185806d0032 0x1432029c61503a1)))))) (q (q (q (q (q (w 0x1b0438586cd0eae 0x2cd447c407d8d8e 0x5404ac5d51106 0x1aa00ac0050046) (w 0x6541e081e71752 0x154011c0d5019e 0x64019830b0072 0x18440824015802a)) (q (w 0x263c4d284990852 0xdbc13c8249178a 0xb5c1bf852700fa 0x220c46a88f9118e) (w 0x1400a85d510d6 0x400c80330bb6 0xe62f680a6802b 0x1442d806510c5))) (q (q (w 0x46c552406582de 0xc9403282d70aa6 0x5bc26484bf0c6e 0x2e44107806100d6) (w 0x1541638a550bb6 0x542428443046e 0xbda032c0190066 0x19204ec647102e)) (q (w 0x154185806d0046 0x8e00080330032 0x1962ea81631105 0x8c00280951731) (w 0xcbc13e8cd8812b 0x220c66e879f082a 0x1c45cc81b70baa 0x8c00280950362)))) (q (q (q (w 0x9ba00ac001002a 0x334414682c100fa 0xb5c0348d2f13c2 0x8e00a801912e6) (w 0x39c204ac01512e5 0x2d3c0ca8047094e 0x4b2023c6b30a0a 0x10a403e840d00ba)) (q (w 0xfbc273811f024a 0x18644d5836915c6 0x20040238795065e 0x11e1bf82d71166) (w 0x1e7c197814b06d1 0x11c2e9804f0356 0x332c668828d0582 0x1404a82d71a5e))) (q (q (w 0x14c00a85db0032 0x418580230066 0x8c00a8d808047 0x1400a8cca8047) (w 0x1adc3608114808f 0x18cc1d085ef0d9a 0x122c24b84c1064a 0x28ec07a82430896)) (q (w 0xdfc12584fd032a 0x6402389730582 0x360401180150066 0x1f7200ac001002a) (w 0x50406840198c76 0x6405780cf038a 0x741f084e30396 0x54016830b001a))))) (q (q (q (q (w 0xb44de4019800a 0xce00280150047 0x374c6eb85cf1235 0x8441bd869c808f) (w 0x1b5c35f8a5b16aa 0x1c3c408877b0f42 0x15342ec85630c1e 0x297c0238a8d126a)) (q (w 0xc2c0d6846d0356 0x13e6e982d70ada 0x25619883691bb5 0x11c2ec80d91171) (w 0xcc404a846d0366 0x374c6f2804f151a 0x6462b80331386 0x8a00cc015000a))) (q (q (w 0x540068077000a 0x2a3452c8dda8047 0x315c0d883e51bca 0x34011c0770046) (w 0xe7a006c019002a 0x91c14b836f12ee 0x5f200cce651aee 0x1bc03d80c10232)) (q (w 0x11e30b87ea8067 0xc2c3f484af098a 0x5401687d30fa2 0x12bc00f404f800a) (w 0x7e3e9830b0fd2 0x12cc278842d0135 0x185c04c82350d9a 0x1fac513834106fe)))) (q (q (q (w 0x1fa42ed81c30f0a 0x7b469a406f85ae 0x30c34f86a30422 0x1b044b38025012b) (w 0x1b340ba81710d6e 0xdf4397816506c2 0x1fa42b6806f0f52 0x1f4c00f82d70f92)) (q (w 0xc2c3f484af0fa2 0x340028015005a 0x1be2938862803f 0x26e43281ab07e2) (w 0x26c03885770f61 0x216c18d88730c16 0x14185886510e2 0x1401b80148137))) (q (q (w 0x1afc32440a7803e 0x16fc38782a3054a 0x1e04477881d1b06 0x72c0a340b79bba) (w 0x24d205ec1c507c2 0x2f465580b70c1e 0x2de198856d1bba 0x16c36a870b1b05)) (q (w 0xcc416b80b70682 0x3c451440b78356 0x1b0439b842d00ba 0x26411a84f1024a) (w 0x75c30b89ab0d9a 0x23741a0860b06fe 0x2dc3cc880911a2 0xcc416b81ad0356))))))))) (q (q (q (q (q (q (q (q (w 0x940748094816f 0x300c687805d03ba 0xd8436686b70d82 0x2dc0388095879e) (w 0x1400a856d0662 0x29c00f809b05ae 0x32c0a887a4816f 0x21423581ab08ca)) (q (w 0x3a400c877f025a 0x81c01282970bda 0x300c08a805d0ca2 0x1adc36086670e16) (w 0x22f436686d30daa 0xc2c02d8b971356 0xdfc475881905ae 0x6ac5154025920a))) (q (q (w 0x17b462e4025804a 0x1b0438581150a96 0x22f436686d50d6e 0xa1a02dc05b172e) (w 0x1764ce854b127e 0xf407983b10825 0x11ac23888bd0d32 0x1dfc02e845f08de)) (q (w 0x377c02d8a2b0366 0x943e2837d120a 0x29c05b88eb11b6 0x1400a856d0136) (w 0x3600f800d0bb6 0x9600681b1003d 0x943d8811310e5 0x96002887110b6)))) (q (q (q (w 0x1c401b83310129 0x6c416b80150ada 0x1400f800d004a 0x264c3ac802e807b) (w 0xe8436686cf0d82 0x22240d887c506fa 0x7c0068025007a 0xd9c00d402f800a)) (q (w 0x24140178a2b119a 0x6c401e88890f8a 0x7c002802505ae 0xa5c1cf400d801a) (w 0x21b200dc6d702ba 0x96006801f8ba2 0x1400685d11109 0x117c05581f2805f))) (q (q (w 0xf84385854d1416 0x361c36a84c5003a 0x2ec00282a1074a 0x46c25c403d91ae) (w 0x6b43e081651b0e 0x540168c8d007a 0x942e88331000a 0x342bc800d005e)) (q (w 0x940118014804b 0x1afc39b84ba8047 0xe0c1c3870f0e0a 0x21ec30589f91ca2) (w 0x21fc3fc856d1116 0x21f44f584c505ae 0x54444885b001a 0x1dc4f54025800a))))) (q (q (q (q (w 0x340028015004a 0x182c0378836804b 0x219443084c510e6 0xbe00288710636) (w 0x54016804f0fb1 0xa044b3402d800a 0xdfc35b86c106de 0x1415488bf0d9a)) (q (w 0x1d6a01ec5d70616 0x1cdc4f48607028e 0x290414c86cd08be 0x1e042448ad0809f) (w 0x185c46e815f009e 0xf8405f84e30aae 0xcc416b830b003a 0xb416b8015007a))) (q (q (w 0x2c22016c00d0bae 0x23343098e5104f2 0x175c45e801d09c6 0xb446d890506fe) (w 0x54185802f05ae 0x342eb80250046 0x5403b88608047 0xb6011800d0bae)) (q (w 0xb416b80770079 0x8c012800d002a 0x9403b88bc804b 0x3400a85d70046) (w 0x54185800d043a 0x746e9400d8002 0x1e6400680150a0a 0x1443e86270112)))) (q (q (q (w 0x89a011c86505ae 0x16ea012c4cf0776 0x2e1df83bb0016 0xb600a80250019) (w 0x8bc02681810061 0x376c4e189bd05b2 0x315c0028de51ba6 0x73c0218120805f)) (q (w 0x2d040358ba901ce 0x91c0ea83c116ea 0x1f4527836f02d6 0x376c4e182d906fe) (w 0xb5c0178de51ba6 0x54006800518ae 0x2e01685cb0016 0x2da40d1808b08f1))) (q (q (w 0x6ac0f887d10442 0x1e341d18071071a 0xcbc19686d70d1e 0xea4153870f064e) (w 0x1dbc293802108e6 0x21b4432887310c6 0x143fa886710b6 0x8600680150616)) (q (w 0xb600282670fb9 0x1414042845f0055 0x2cc4d1802309c6 0x3400a830b003a) (w 0x8420b8023805a 0x2ca005c00b018a 0x54006800b015e 0x1b3435b830e8017)))))) (q (q (q (q (q (w 0xcbc00c83a1040e 0x660d980a300ce 0x179c32d88e3050d 0x152c1b48bc50e1e) (w 0xb641bf801908da 0xdc6f28dd31bb6 0x1462b802f05ae 0x2e0058019802a)) (q (w 0x23fc4648d950fc9 0x1400f85d1110a 0x2cc0588b728057 0x5401585d10176) (w 0xb66c3802b801a 0x164006400b8016 0x662017c0150016 0x7dc55784cd01ae))) (q (q (w 0xf0403581c11626 0xc60ca8273031e 0xa5c271850509e9 0xc41e88439152e) (w 0x123c03883770b26 0x5ac018c0050a4e 0x5418587d115f6 0x1442d800b001a)) (q (w 0x2194293802f10c2 0x75201ec86310e6 0xc44d0813b0b6a 0x2194293848f00e2) (w 0xf4002885b10e6 0x34005830b10c6 0xa3a018c02f002a 0x222c43d887907e6)))) (q (q (q (w 0xf600287d310fa 0x10e2c9810d152d 0x138c1eb81c902e5 0x37e404487a70086) (w 0x5400582730fd6 0xbc01e803105ae 0x1414021404f801a 0x10e3ed85690f2e)) (q (w 0x260202dc52713a9 0x1b043cc86cd070a 0x16c3ee826f0ad2 0x164c01e804f0086) (w 0xbc00680150016 0x51a01ec03105ae 0x38440fb84dd024e 0xa5c2d840438382))) (q (q (w 0x1e9c21c81c9065e 0x10c27185050782 0xf401b88dd04e6 0x54006800b005e) (w 0x6c3874043800a 0x138c282854d13ea 0x6b40b681f708be 0xdfc4ea805b141a)) (q (w 0x6cc28281f6809f 0xc0421d807880bb 0x86c0b683c101ee 0x91c2f681c11cca) (w 0x45410387bd02d6 0xc3c59d8a4f06de 0x1d8436686b70d82 0xcbc00d83a10dfe))))) (q (q (q (q (w 0x9cc0c7805d0f32 0x23041bf82d70b26 0xf401b8043009e 0x2c00a80050062) (w 0x137200dc02f001a 0xc628281371c22 0xde0178a9f0035 0x175c458839713a9)) (q (w 0xbc01b89eb1b3e 0x2c0068015000a 0x314012400b8036 0x6e00680150042) (w 0x2bc2cf84510045 0xf84059802514a2 0xac00d800d002a 0x6e00a800d00b2))) (q (q (w 0x6600d802d0031 0x15fc663850506c5 0x386415f849b152e 0x6c00c85930466) (w 0x54006830b000a 0x2e00581f903fe 0x6600a800d0a06 0x6e00c80051385)) (q (w 0x1dca010c01918ad 0x19c20a82a7039a 0x1342b481810b9e 0x37946ed89bd06fe) (w 0x6c00c800b0042 0x14bc2f08a928047 0x1cc3dc84150d82 0xdfc16b85cf1b2e)))) (q (q (q (w 0x1d5c27e80dc804b 0x14bc39586c10d9a 0x376c0d880250f82 0x6c01082d71bca) (w 0x64006800b0046 0x18742d381308037 0xc140e08e1918ea 0x2c1ef84871b42)) (q (w 0x6400d859304e6 0x1f62010c015001a 0x6401085d70426 0x169c63a4019800a) (w 0x6dc5da8b0d047e 0xf7c6d08a970032 0x1400d82730b26 0x3400580150616))) (q (q (w 0x1c513400b8002 0x141400e400d800a 0x660578202802b 0xd3200dc6150b91) (w 0x7ec10640218016 0x79c046804901be 0x2bc00281ad030a 0x205c2ad402381ca)) (q (w 0x840a480e50046 0x1400387e10222 0x8e0288022804b 0xbd40c58139025d) (w 0x1f7423b802b864a 0x1f943f487d70fa6 0x14003800b0f9e 0x2c17c402d804a))))))) (q (q (q (q (q (q (w 0xde0a48074805f 0x9401680af005e 0x21c1718462804b 0xc9408d8de1063e) (w 0x2e6c5cb8169052e 0x149c17f8093010a 0x372404f860106fe 0x143f08dbf098e)) (q (w 0x9408881df04f6 0x76a016c3430042 0x3ac1a983470012 0x840a480230222) (w 0x94002802d015e 0x8e01780098002 0x1ec1328347043d 0x27bc0ef80fb1aee))) (q (q (w 0x50c208402d8142 0x6745fc81eb1812 0x2b405089ef04f6 0x24011827b005a) (w 0x27ec2af4009804a 0x44430084fd062e 0x2401082190022 0x1894081808e8023)) (q (w 0x5240728009015e 0x386a008c0110042 0x140c00340219532 0x1400480110f9e) (w 0x4400480190016 0x27bc03b80088033 0x2600880190142 0x2e5a008c0af006d)))) (q (q (q (w 0x24c0aa878b02a6 0x1ac0b485270052 0xdfc0ca88491406 0x243e7800710b2) (w 0x14420883f108a 0x2402a800b1096 0xbfc424401980da 0x21641bf8019010a)) (q (w 0x14420883f0f9e 0x66000800b1096 0x14c41083990a85 0x12140e985550c46) (w 0xe402a8845058e 0x2400287cf000e 0x660058019004e 0x2f0c4c9804501c9))) (q (q (w 0x215c41a89850eae 0x210441f837f007e 0x8e293800b000a 0x8c5a081790349) (w 0xfc05780090a4e 0x14420883f06fe 0x16e406340238016 0x12140138223013a)) (q (w 0x212402980231096 0x64057800110b2 0x6601780090016 0x1400387e901da) (w 0xbd40e18c628047 0x43c290820f046a 0x12143f5800d06fe 0x1f4c3e880230fba))))) (q (q (q (q (w 0x2400280070fd2 0xf044a3806a8047 0x3e0078347032a 0x2442f81df00aa) (w 0x27ec03540258032 0x1fdc013c1950782 0x9ec42f8025015a 0x64004802300aa)) (q (w 0x1542d0800e804b 0x267c0108806801f 0x38c3fd81e903ca 0x2b4042827b004e) (w 0x1f5c14d88928043 0x82014c877115a 0x8600c8009000a 0x21402a80050052))) (q (q (w 0x6401181df001e 0x8201bc0250012 0x1540128037112e 0x6401181df001e) (w 0x10cc03540218012 0xb1c5c88a5500c2 0x167c0108485046e 0x8c02a81df001e)) (q (w 0x640048443000a 0x17b424480f88043 0x8ec4cd81db0106 0x3fc4fe81850646) (w 0x1ac07280eb03ce 0x2bc0a4843f07b6 0x394019840901aa 0x30e460840238292)))) (q (q (q (w 0x3ac1ed810107a2 0x102421f82e90046 0x2bc004800b000a 0x840a480e50066) (w 0x240a480db0032 0x8e01080af0032 0x2bc01181df001d 0x400c80090042)) (q (w 0x148452a8e72801f 0xdfc30b823509c6 0x1f44006802b0fd6 0x2844f780030fd2) (w 0x3c0048005000e 0x3c00c80110032 0x12dc30a8e188023 0x2400881fd03be))) (q (q (w 0x260008019001e 0x3fc066400f84da 0x460a489650ace 0x2200cc14507b9) (w 0x860028007155a 0x8e004800b00bd 0x1e7a012c0970011 0x14840db8235067e)) (q (w 0x23e41bf860b021e 0x10446a84850002 0x242ea886b11ee 0x940108023001e) (w 0x6601080230032 0x1f9c3f58c870791 0x1f443e987dd098a 0x1400380190fd2)))))) (q (q (q (q (q (w 0x1f943eb80d28043 0x1c00480190ba2 0x62010c021000a 0x7c0044025805e) (w 0x2ec0778702803f 0x8400c80090ba2 0x940108019170a 0xdac04083648057)) (q (w 0x59c26981db1336 0x40422a821714a2 0x12e449d89ff0cca 0x271456184bd08ce) (w 0x141f0801d0292 0xac01280210032 0x110c118802a8043 0xc0a00cc0190042))) (q (q (w 0x17a010c0090016 0x2c004803f003a 0x960148896803b 0x133c20b847d03b1) (w 0x540598085004a 0x6400e827b000a 0x56000801f001e 0x5400785030031)) (q (w 0x765cc8008802b 0x740328df70011 0x6402c8009000a 0x3bc5434015802a) (w 0x54010800904f6 0x2ea00ec00f0032 0x54004801d0ba2 0x216402d8848803b)))) (q (q (q (w 0x1442080190046 0x2c425800b107e 0x534636401f803a 0x170c23d86ef0bee) (w 0x3340528027082e 0x1640a48cc90022 0x5413d8009000a 0x7c00e80098032)) (q (w 0x3c00480228023 0x2600c80110a06 0x3e004800b0611 0x2400280031995) (w 0xb9c6f24011801e 0x2467f8c57137a 0x2400780111bb6 0x560048d870023))) (q (q (w 0x14442803b1081 0x173c05c40198016 0x33240508b830176 0x2400283cb0292) (w 0x7600c8015001e 0xb6402b83250751 0x33fc2e7802d020e 0x6400a80090432)) (q (w 0x17fa00cc01d001e 0x8640a48b830142 0x6405d801d8012 0x246e98015001e) (w 0x33fa00ac0091b0e 0x2a40f440198012 0x52403a85650122 0x860a28284803f))))) (q (q (q (q (w 0x15642ff80351705 0x8e0048149029e 0xff46cb813f0c99 0x86406081b11006) (w 0x240028c570b9e 0xc0508011002a 0x7a012c019001e 0x4400780250176)) (q (w 0x3e0048d870032 0x46004800b177d 0x2114002800702b5 0x3c569800b001e) (w 0x144f5400f802a 0x244f040158012 0x7e00280070033 0x1f443f480470001))) (q (q (w 0x1400387d305ea 0x6fc0e387dd0592 0x1fa012c005000e 0x2c3e78009027a) (w 0x1400380250053 0x2e5c3f54025803e 0xae00287d30fa2 0x160438e81ed0b21)) (q (w 0x26429684f10826 0x20d430b852b0c56 0x1fac00687db06fe 0x1f7c3e887e90bb6) (w 0x14003856d0fa6 0x249c3f3802d801e 0xac36786d10eb2 0x1f4c01282f50f0a)))) (q (q (q (w 0x175c0028007003e 0x2400280070fb2 0xc9409e818a804b 0x1fac0068535194e) (w 0x1ea400f87d30002 0x1400387cf004a 0x734014400d8016 0x1c00f800d0fba)) (q (w 0xb4000400d800a 0x1b3c3688759124e 0x3417a87850e5e 0x1ea43e987d1003e) (w 0x175c0028007004a 0x2400280070fb2 0x240058158800f 0x7e00382d5001b))) (q (q (w 0x472012c00900d1 0x2e6c1b988b30676 0x1f457d8bdb172e 0xa3417f81810126) (w 0x4160837f19a2 0x944b980e11a5e 0x7e00f80070012 0x6040f1811b0af5)) (q (w 0xfa4668848b09be 0xb045c8837f01ea 0x13f44b9800d0432 0x7c003800f0012) (w 0x640048d81004a 0x77c0d08cee8033 0x7e72481fd0142 0x3c2c9800b107e)))))))) (q (q (q (q (w 0x140018840804b 0x7c0f040038016 0x164c00580250006 0x14109801f801e) (w 0x9600c80070012 0x1c00c85d7003d 0x1e00480250fb2 0x2400283d31995)) (q (w 0x14a40bb81548033 0x1e2c3d784ef06fa 0x20fc42588571092 0x6cc0d681970142) (w 0x1c007800b0146 0x261c6b340258006 0x216467e837f0a4e 0x211c3b6884908d6))) (q (q (w 0x24005883f1096 0x16ac1ea85fa8053 0x42c2cb834f15b6 0x15944ff80130326) (w 0x87c09a813f042a 0x3c00481a10182 0xa40508007170a 0x6600c8003004a)) (q (w 0xff457c8279131d 0x22fc4578d97072e 0x542eb886114a6 0x6b400c8009000a) (w 0x640048d39000e 0xdfc14e898e802b 0x294c45f88af0ee6 0x144f585d710c2)))) (q (q (w 0x34e400a80190012 0x1a00ac0090032 0x332a00cc0150376 0xe00480050006) (w 0x9600a81b1000d 0x329c24f8b4f14bd 0x216467e852f0e62 0x20fc01f88490f5e)) (w 0xa6001800b000a 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,114),(1,524334),(2,193),(3,158),(4,207),(5,55),(6,1884342),(7,240),(8,1490991),(9,98967590600851),(10,136354475819123),(11,1116972981198831736),(12,136352462151795),(13,75264524556531677361709102),(14,100615985446958),(15,16711999534),(16,100615985356846),(17,126456119418927),(18,136352462250099),(19,9187564028380759646355),(20,74960116147107949888561198),(24,1121528813869850777),(31,14564114486),(37,126457662898204),(56,12886179901),(80,127005875298350),(90,1085495067303845934),(96,91270136553518),(102,8486326515111373619247),(133,1085468126920122414),(139,4462655056206179551408873255616652),(148,554655171905959127009297874990),(149,5050916748230161388527877007835192),(154,74960558977053760920043654),(196,136901480063123),(200,75264524642092372760854678),(202,16712081609),(208,132502762340398),(239,136901479964718),(247,7600882804521855770671),(250,1085491219483205826),(260,1040455772025577518),(266,1040432131384459310),(268,12282028078),(271,69822624248208380157542446),(281,1121528813870252205),(309,1121528813870096557),(352,15436726396),(362,16711606425),(420,1414224295265525810),(473,1121523313090658473),(589,1008923428546789520),(603,9187564043223227007144),(690,1040432131183132718),(756,136354878570616),(806,571983612040409045366091399194),(818,116010826260627),(864,3383611),(878,1121523862846480534),(945,9150409317152643817502),(1209,15436726330),(1224,37783396492986988710199325),(1269,113262583087151),(1277,118761551487123),(1362,136904298872982),(1417,1121530463808970968),(1473,100616455241874),(1474,127005875232903),(1475,136904701452438),(1498,75264192533143952200892568),(1523,1035943376841785478),(1577,824246152782233734),(1619,4612208486566060294173),(1623,69521204549132506755227802),(1640,15436726362),(1728,15436726319),(1734,8265136755452319170704),(1744,1121528813870317752),(1754,37783396492986988307562525),(1800,1121528813870317779)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2400130 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (w 0x36d465382cd0ec5 0x12c160860b0a5e 0xae004897319a2 0x182c2978325194d) (w 0x1ec40608873043e 0x1c5c2800310c6 0xd24085402d8142 0x1b3400982cd0d82)) (q (w 0x4fc1d082150aca 0x1c410f8135064a 0x2e1400281a10182 0xc015802d0142) (w 0x9400380290336 0x4fc00b4029801e 0x864050864d0182 0x17a4466837d02ee))) (q (q (w 0xa43e2887110ae 0x240058003004a 0x6c43dc4003800e 0x1dcc14e88bf1322) (w 0x27ac2eb88bd115e 0x1400a80190006 0x2d2001c0070012 0x32bc33280130c62)) (q (w 0x2f9c0c48185004e 0x77c0a4801d032a 0x7c00680210012 0x560038003001e) (w 0xc400740118022 0x126c6c68116802f 0x18c25b823304d6 0x2e1c10b81a90dba)))) (q (q (q (w 0x3345c181870b26 0x3c0d6814918a6 0x6c40d5800903de 0x5400380110006) (w 0x645c280228033 0x4600380150022 0xb54006c01f0019 0x40409440158006)) (q (w 0x140a4801d17ce 0x4400680210012 0x5600a80070006 0x27ec00981f50035) (w 0x3c00e84fd0312 0xc003800d03be 0x3604001801f002a 0x4ac42c400d8012))) (q (q (w 0x182400b8bb5047e 0xdf46d08b13064a 0x210441f803f0f5e 0x3c2c9800b000a) (w 0x1600281da8027 0x5655284fd1c21 0x6441d982bf096d 0x3c2c981490dba)) (q (w 0xc008800d0026 0x540024017800e 0x4c0a482d5002e 0x440078003000e) (w 0x2272000c001001a 0xee41df82090ba6 0x24447800b108a 0x2444785d70002))))) (w 0x2 0x0 0x0 0x0))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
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
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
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
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1980 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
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
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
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
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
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
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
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
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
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
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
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
  intro h55 h80 h95 h107 h111 h117 h123 h128
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u43 := (R u107 Z2170 107)
  have u53 := (R u117 Z2700 117)
  have u119 := (R u55 Z2806 55)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u55 Z3234 55) 63)
  have u61 := (R u63 (R u55 Z3238 55) 63)
  have u59 := (R u63 (R u55 Z3241 55) 63)
  have u47 := (R u63 (R u55 Z3244 55) 63)
  have u31 := (R u63 (R u55 Z3245 55) 63)
  have u125 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u119 119) u123 123) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have u126 := (R u127 (R u125 (R u117 Z3152 117) 125) 127)
  have u121 := (R u127 (R u125 (R u117 Z3161 117) 125) 127)
  have u109 := (R u127 (R u125 (R u117 Z3164 117) 125) 127)
  have u93 := (R u127 (R u125 (R u117 Z3165 117) 125) 127)
  have good : Claims4 f s2400130 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),Z3993,(R u1 Z12 1),(R u1 Z12 1)⟩,(R u82 Z912 82),(R u98 Z1829 98),(R (R Z2933 u59 59) u61 61)⟩,⟨⟨(R Z296 u66 66),Z4072,(R Z296 u66 66),(R Z296 u66 66)⟩,(R u55 Z1142 55),Z2043,Z3456⟩,⟨⟨(R u65 Z450 65),(R Z4165 u121 121),(R u65 Z450 65),(R u65 Z450 65)⟩,(R u82 Z1325 82),(R u107 Z2257 107),Z3745⟩,⟨Z634,Z1506,(R (R Z2641 u119 119) u123 123),(R Z3917 u126 126)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4017,(R u1 Z99 1),(R u1 Z99 1)⟩,Z964,(R u34 Z1910 34),(R (R Z3013 u121 121) u126 126)⟩,⟨⟨Z333,Z4096,Z333,Z333⟩,Z1192,Z2070,Z3521⟩,⟨Z517,(R (R Z1392 u95 95) u123 123),Z2329,Z3800⟩,⟨(R (R (R Z748 u16 16) u31 31) u47 47),(R (R (R Z1629 u16 16) u31 31) u64 64),Z2696,Z3936⟩⟩,⟨⟨⟨(R Z164 u2 2),Z4035,(R Z164 u2 2),(R Z164 u2 2)⟩,(R u82 Z1009 82),Z1955,(R (R Z3200 u61 61) u64 64)⟩,⟨⟨Z353,(R Z4124 u109 109),Z353,Z353⟩,Z1225,(R u98 Z2151 98),Z3589⟩,⟨(R u107 Z551 107),Z1414,(R (R Z2379 u109 109) u126 126),Z3848⟩,⟨(R u80 Z815 80),(R u34 Z1719 34),(R Z2776 u53 53),Z3957⟩⟩,⟨⟨⟨Z218,(R Z4053 u93 93),Z218,Z218⟩,(R u18 Z1094 18),Z2013,Z3363⟩,⟨⟨Z406,Z4142,Z406,Z406⟩,Z1260,(R (R (R u107 Z2222 107) u111 111) u123 123),Z3637⟩,⟨(R u80 Z598 80),Z1440,(R u34 (R u18 Z2560 18) 34),Z3879⟩,⟨(R u18 (R u1 Z838 1) 18),(R u107 Z1789 107),(R u55 Z2863 55),Z3974⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3999,(R u65 Z26 65),(R u65 Z26 65)⟩,Z922,(R u98 Z1839 98),Z2965⟩,⟨⟨Z304,Z4077,Z304,Z304⟩,Z1158,Z2047,Z3463⟩,⟨Z471,Z1337,Z2262,Z3760⟩,⟨(R (R Z667 u93 93) u109 109),Z1510,Z2647,Z3922⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4021,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u18 Z971 18),(R u34 Z1917 34),(R (R Z3092 u59 59) u64 64)⟩,⟨⟨Z340,Z4100,Z340,Z340⟩,Z1205,(R (R Z2115 u109 109) u121 121),Z3547⟩,⟨Z529,Z1397,Z2333,Z3817⟩,⟨(R (R Z776 u95 95) u111 111),(R u80 Z1644 80),(R u117 Z2732 117),Z3940⟩⟩,⟨⟨⟨(R Z191 u66 66),(R Z4040 u109 109),(R Z191 u66 66),(R Z191 u66 66)⟩,Z1025,(R u55 Z1974 55),Z3319⟩,⟨⟨(R Z377 u16 16),(R Z4129 u109 109),(R Z377 u16 16),(R Z377 u16 16)⟩,Z1231,(R u98 Z2160 98),Z3596⟩,⟨(R u107 Z557 107),Z1425,(R (R (R Z2458 u16 16) u47 47) u64 64),Z3859⟩,⟨(R u80 Z819 80),(R u98 Z1732 98),Z2795,Z3961⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z4058 u93 93),(R u65 Z232 65),(R u65 Z232 65)⟩,(R u82 Z1109 82),Z2019,Z3399⟩,⟨⟨(R u1 Z417 1),(R Z4148 u121 121),(R u1 Z417 1),(R u1 Z417 1)⟩,Z1288,Z2239,Z3661⟩,⟨Z615,Z1445,(R u98 (R u82 Z2586 82) 98),Z3897⟩,⟨(R u82 (R u65 Z864 65) 82),Z1795,Z2897,Z3979⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4009,(R u65 Z30 65),(R u65 Z30 65)⟩,Z940,Z1854,Z2971⟩,⟨⟨Z309,(R Z4083 u109 109),Z309,Z309⟩,(R (R Z1179 u95 95) u119 119),Z2056,Z3488⟩,⟨Z491,(R (R Z1364 u31 31) u59 59),Z2268,Z3765⟩,⟨Z671,Z1538,Z2670,Z3926⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4026,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u18 Z983 18),(R u98 Z1932 98),Z3117⟩,⟨⟨Z344,Z4105,Z344,Z344⟩,Z1213,(R u34 Z2125 34),Z3560⟩,⟨(R u107 Z542 107),Z1401,Z2341,Z3823⟩,⟨(R u80 Z807 80),Z1659,(R u117 Z2736 117),(R Z3945 u93 93)⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4044,(R u1 Z199 1),(R u1 Z199 1)⟩,(R u117 Z1065 117),Z1988,Z3325⟩,⟨⟨Z386,Z4133,Z386,Z386⟩,Z1239,(R u107 Z2198 107),Z3616⟩,⟨Z574,Z1429,(R u80 Z2474 80),Z3864⟩,⟨(R u80 Z823 80),(R u98 Z1739 98),(R u63 (R u55 Z2815 55) 63),(R Z3965 u93 93)⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z4063 u93 93),(R u65 Z239 65),(R u65 Z239 65)⟩,(R u82 Z1120 82),Z2029,Z3420⟩,⟨⟨(R u1 Z424 1),(R Z4152 u126 126),(R u1 Z424 1),(R u1 Z424 1)⟩,(R u18 Z1299 18),Z2243,Z3694⟩,⟨Z624,(R (R Z1470 u31 31) u61 61),Z2598,Z3903⟩,⟨(R u18 (R Z900 u2 2) 18),(R u34 Z1811 34),(R (R Z2906 u119 119) u128 128),Z3983⟩⟩⟩,⟨⟨⟨⟨Z88,Z4013,Z88,Z88⟩,Z960,(R u117 Z1894 117),Z2989⟩,⟨⟨Z320,Z4090,Z320,Z320⟩,Z1184,Z2061,Z3495⟩,⟨(R Z510 u66 66),Z1375,(R (R Z2297 u47 47) u61 61),Z3784⟩,⟨Z722,(R (R Z1551 u93 93) u126 126),Z2681,Z3931⟩⟩,⟨⟨⟨Z146,(R Z4031 u121 121),Z146,Z146⟩,(R u82 Z998 82),(R u98 Z1943 98),(R (R Z3122 u123 123) u128 128)⟩,⟨⟨Z348,Z4110,Z348,Z348⟩,Z1217,(R u34 Z2135 34),Z3574⟩,⟨Z546,Z1407,Z2368,Z3835⟩,⟨(R u80 Z811 80),(R u98 (R u65 Z1689 65) 98),(R u125 (R u117 Z2746 117) 125),Z3949⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z4049 u126 126),(R u1 Z206 1),(R u1 Z206 1)⟩,(R u18 Z1082 18),(R (R Z2008 u111 111) u119 119),Z3337⟩,⟨⟨(R u80 Z396 80),(R Z4138 u121 121),(R u80 Z396 80),(R u80 Z396 80)⟩,Z1251,(R (R (R u107 Z2217 107) u111 111) u123 123),Z3620⟩,⟨Z589,Z1436,(R Z2511 u53 53),Z3874⟩,⟨(R u80 Z828 80),Z1746,(R u55 (R Z2829 u53 53) 55),Z3969⟩⟩,⟨⟨⟨(R Z270 u2 2),Z4067,(R Z270 u2 2),(R Z270 u2 2)⟩,(R u55 Z1133 55),Z2039,Z3437⟩,⟨⟨(R u65 Z443 65),(R Z4157 u126 126),(R u65 Z443 65),(R u65 Z443 65)⟩,(R u82 Z1316 82),(R u107 Z2253 107),Z3735⟩,⟨Z630,Z1501,Z2623,Z3912⟩,⟨(R u82 Z906 82),Z1824,(R (R Z2910 u119 119) u128 128),Z3987⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3994,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u82 Z914 82),(R u98 Z1836 98),(R (R Z2934 u59 59) u61 61)⟩,⟨⟨(R Z298 u66 66),Z4073,(R Z298 u66 66),(R Z298 u66 66)⟩,(R u55 Z1145 55),Z2044,Z3458⟩,⟨⟨(R u65 Z452 65),(R (R Z4166 u121 121) u126 126),(R u65 Z452 65),(R u65 Z452 65)⟩,(R u82 Z1328 82),(R u107 Z2258 107),Z3756⟩,⟨Z638,Z1507,(R (R Z2642 u119 119) u123 123),Z3918⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4018 u93 93),(R u1 Z100 1),(R u1 Z100 1)⟩,Z966,(R u34 Z1911 34),(R (R Z3016 u121 121) u126 126)⟩,⟨⟨Z334,(R Z4097 u121 121),Z334,Z334⟩,Z1196,Z2083,Z3524⟩,⟨Z518,(R (R Z1393 u95 95) u123 123),Z2330,Z3810⟩,⟨(R (R (R Z749 u16 16) u31 31) u47 47),(R (R (R Z1630 u16 16) u31 31) u64 64),Z2697,(R Z3937 u121 121)⟩⟩,⟨⟨⟨Z184,Z4036,Z184,Z184⟩,(R u82 Z1011 82),Z1958,(R (R Z3201 u61 61) u64 64)⟩,⟨⟨Z356,(R Z4125 u109 109),Z356,Z356⟩,Z1226,(R u98 Z2154 98),Z3591⟩,⟨(R u107 Z554 107),Z1421,(R (R Z2380 u109 109) u126 126),Z3849⟩,⟨(R u80 Z816 80),(R u34 (R Z1729 u2 2) 34),(R u117 Z2782 117),(R Z3958 u121 121)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z4055 u93 93) u109 109),(R u65 Z221 65),(R u65 Z221 65)⟩,(R u18 Z1095 18),Z2015,Z3380⟩,⟨⟨(R u1 Z408 1),Z4145,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1264,Z2223,Z3639⟩,⟨(R u80 Z608 80),Z1441,(R u34 (R u18 Z2561 18) 34),Z3881⟩,⟨(R u18 (R u1 Z840 1) 18),(R u107 Z1790 107),(R u55 Z2865 55),Z3975⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4000,(R u65 Z27 65),(R u65 Z27 65)⟩,Z926,(R u98 Z1841 98),Z2966⟩,⟨⟨Z305,(R Z4078 u126 126),Z305,Z305⟩,Z1161,Z2051,Z3464⟩,⟨(R Z483 u2 2),Z1341,Z2265,Z3762⟩,⟨(R (R Z668 u93 93) u109 109),Z1513,Z2655,Z3923⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4022,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u18 Z972 18),(R u34 Z1918 34),(R (R Z3093 u59 59) u64 64)⟩,⟨⟨Z341,(R Z4101 u126 126),Z341,Z341⟩,Z1210,Z2117,Z3553⟩,⟨(R Z536 u43 43),Z1398,Z2335,Z3818⟩,⟨(R u80 Z804 80),(R u80 Z1646 80),(R u117 Z2733 117),Z3942⟩⟩,⟨⟨⟨(R Z193 u66 66),Z4041,(R Z193 u66 66),(R Z193 u66 66)⟩,(R Z1046 u53 53),(R u55 Z1977 55),Z3320⟩,⟨⟨(R Z378 u16 16),(R (R Z4130 u109 109) u121 121),(R Z378 u16 16),(R Z378 u16 16)⟩,Z1234,(R u98 Z2161 98),Z3613⟩,⟨(R u107 Z558 107),Z1426,(R (R (R Z2459 u16 16) u47 47) u64 64),Z3860⟩,⟨(R u80 Z820 80),(R u98 Z1735 98),(R Z2805 u126 126),Z3962⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z4059 u93 93),(R u65 Z233 65),(R u65 Z233 65)⟩,(R u82 Z1113 82),Z2020,Z3412⟩,⟨⟨(R u1 Z420 1),Z4149,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u18 Z1290 18),Z2240,Z3670⟩,⟨Z618,Z1446,(R u98 (R u82 Z2587 82) 98),Z3900⟩,⟨(R u82 (R u65 Z866 65) 82),Z1799,Z2898,(R Z3980 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4010,(R u65 Z31 65),(R u65 Z31 65)⟩,Z948,Z1867,Z2972⟩,⟨⟨Z310,(R Z4084 u109 109),Z310,Z310⟩,(R (R Z1180 u95 95) u119 119),Z2057,Z3489⟩,⟨Z497,(R (R Z1366 u31 31) u59 59),Z2269,Z3767⟩,⟨(R Z692 u16 16),Z1540,Z2678,Z3927⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4027,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u18 Z984 18),(R u98 Z1936 98),(R (R Z3118 u123 123) u128 128)⟩,⟨⟨Z345,Z4106,Z345,Z345⟩,Z1214,(R u34 Z2128 34),Z3561⟩,⟨Z543,Z1403,Z2343,Z3825⟩,⟨(R u80 Z808 80),(R u34 (R u1 Z1666 1) 34),(R u125 (R u117 Z2743 117) 125),Z3946⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4046,(R u1 Z200 1),(R u1 Z200 1)⟩,(R Z1070 u93 93),Z1991,Z3327⟩,⟨⟨(R u80 Z387 80),Z4134,(R u80 Z387 80),(R u80 Z387 80)⟩,Z1242,(R u107 Z2200 107),Z3617⟩,⟨Z575,Z1430,(R u80 Z2479 80),Z3866⟩,⟨(R u80 Z824 80),(R u98 Z1740 98),(R u63 (R u55 Z2823 55) 63),Z3966⟩⟩,⟨⟨⟨Z249,(R (R Z4064 u93 93) u126 126),Z249,Z249⟩,(R u82 Z1121 82),Z2031,Z3424⟩,⟨⟨(R u65 Z434 65),Z4154,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u18 Z1302 18),(R Z2247 u43 43),Z3704⟩,⟨Z625,(R (R Z1471 u31 31) u61 61),(R u55 Z2601 55),Z3906⟩,⟨(R u82 Z901 82),(R u34 Z1812 34),(R (R Z2907 u119 119) u128 128),Z3984⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z4014,(R u1 Z89 1),(R u1 Z89 1)⟩,Z961,(R Z1900 u109 109),Z2990⟩,⟨⟨Z323,Z4091,Z323,Z323⟩,Z1187,Z2062,Z3496⟩,⟨Z512,Z1381,(R (R Z2299 u47 47) u61 61),Z3793⟩,⟨Z724,Z1606,Z2682,Z3932⟩⟩,⟨⟨⟨Z158,Z4032,Z158,Z158⟩,(R u82 Z999 82),(R u98 Z1944 98),Z3196⟩,⟨⟨Z349,(R Z4111 u121 121),Z349,Z349⟩,Z1218,(R u34 Z2137 34),Z3575⟩,⟨(R u107 Z547 107),Z1411,Z2370,Z3837⟩,⟨(R u80 Z812 80),(R u98 (R u65 Z1692 65) 98),(R (R u117 Z2749 117) u119 119),(R Z3951 u109 109)⟩⟩,⟨⟨⟨(R u1 Z207 1),(R Z4050 u93 93),(R u1 Z207 1),(R u1 Z207 1)⟩,(R u18 Z1083 18),(R (R Z2009 u111 111) u119 119),Z3339⟩,⟨⟨Z398,Z4139,Z398,Z398⟩,Z1254,(R (R u107 Z2218 107) u111 111),Z3632⟩,⟨(R Z590 u16 16),Z1437,(R Z2538 u121 121),Z3875⟩,⟨(R u80 Z829 80),(R u107 Z1777 107),Z2859,(R Z3971 u109 109)⟩⟩,⟨⟨⟨Z276,(R Z4069 u109 109),Z276,Z276⟩,Z1135,Z2040,Z3439⟩,⟨⟨(R u65 Z446 65),(R Z4162 u121 121),(R u65 Z446 65),(R u65 Z446 65)⟩,(R u82 Z1319 82),(R u107 Z2254 107),Z3737⟩,⟨Z631,Z1502,Z2624,Z3914⟩,⟨(R u82 Z907 82),(R u98 Z1826 98),(R Z2911 u128 128),Z3988⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),(R Z3997 u109 109),(R u65 Z24 65),(R u65 Z24 65)⟩,(R u82 (R Z916 u66 66) 82),(R u98 Z1837 98),(R (R Z2935 u59 59) u61 61)⟩,⟨⟨Z300,Z4075,Z300,Z300⟩,(R u55 Z1148 55),Z2045,Z3460⟩,⟨⟨Z459,(R Z4167 u126 126),Z459,Z459⟩,(R u82 Z1329 82),(R u107 Z2259 107),Z3758⟩,⟨Z645,Z1508,(R (R Z2645 u119 119) u123 123),Z3919⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4019,(R u1 Z102 1),(R u1 Z102 1)⟩,Z967,(R u34 Z1912 34),Z3071⟩,⟨⟨Z335,(R Z4098 u121 121),Z335,Z335⟩,Z1199,(R Z2088 u43 43),Z3525⟩,⟨Z520,Z1394,Z2331,Z3813⟩,⟨(R (R Z750 u31 31) u47 47),(R (R (R Z1631 u16 16) u31 31) u64 64),Z2699,Z3938⟩⟩,⟨⟨⟨(R Z188 u66 66),Z4037,(R Z188 u66 66),(R Z188 u66 66)⟩,(R u82 Z1012 82),(R u55 Z1961 55),Z3317⟩,⟨⟨Z369,(R Z4126 u109 109),Z369,Z369⟩,Z1228,(R u98 Z2157 98),Z3593⟩,⟨Z555,Z1423,Z2435,Z3854⟩,⟨(R u80 Z817 80),(R u98 Z1730 98),(R u117 Z2783 117),Z3959⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z4056 u93 93),(R u65 Z227 65),(R u65 Z227 65)⟩,(R u82 Z1103 82),Z2016,Z3385⟩,⟨⟨(R u1 Z411 1),Z4146,(R u1 Z411 1),(R u1 Z411 1)⟩,(R Z1282 u93 93),Z2235,Z3641⟩,⟨(R u80 Z609 80),Z1443,(R u98 (R u82 Z2577 82) 98),Z3895⟩,⟨(R u82 (R u65 Z859 65) 82),Z1791,(R u55 Z2866 55),Z3977⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4005,(R u65 Z28 65),(R u65 Z28 65)⟩,Z934,Z1850,Z2968⟩,⟨⟨Z307,Z4079,Z307,Z307⟩,Z1167,Z2053,Z3465⟩,⟨(R Z484 u2 2),Z1344,Z2266,Z3763⟩,⟨(R (R Z669 u93 93) u109 109),Z1515,Z2656,(R Z3924 u93 93)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4024 u109 109),(R u65 Z126 65),(R u65 Z126 65)⟩,(R u18 Z974 18),(R u34 Z1922 34),(R (R Z3094 u59 59) u64 64)⟩,⟨⟨Z342,(R Z4102 u126 126),Z342,Z342⟩,Z1211,(R u34 Z2119 34),Z3557⟩,⟨Z539,Z1399,Z2337,Z3820⟩,⟨(R u80 Z805 80),(R u80 Z1649 80),(R u125 (R u117 Z2734 117) 125),Z3943⟩⟩,⟨⟨⟨Z194,Z4042,Z194,Z194⟩,(R u117 Z1053 117),(R Z1980 u47 47),Z3321⟩,⟨⟨(R Z379 u16 16),(R Z4131 u109 109),(R Z379 u16 16),(R Z379 u16 16)⟩,Z1235,(R u98 Z2163 98),Z3614⟩,⟨Z559,Z1427,(R (R (R Z2460 u16 16) u47 47) u64 64),Z3861⟩,⟨(R u80 Z821 80),(R u98 Z1736 98),(R u63 (R u55 Z2811 55) 63),Z3963⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z4061 u93 93),(R u65 Z237 65),(R u65 Z237 65)⟩,(R u82 Z1114 82),Z2021,Z3415⟩,⟨⟨(R u1 Z421 1),Z4150,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u18 Z1293 18),Z2241,Z3680⟩,⟨Z621,Z1452,Z2594,Z3901⟩,⟨(R u18 Z890 18),(R u34 Z1803 34),Z2901,Z3981⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4011 u121 121),(R u65 Z32 65),(R u65 Z32 65)⟩,Z950,(R Z1875 u53 53),Z2977⟩,⟨⟨Z315,Z4085,Z315,Z315⟩,(R (R Z1181 u95 95) u119 119),Z2059,Z3491⟩,⟨Z501,(R (R Z1367 u31 31) u59 59),Z2275,Z3773⟩,⟨(R Z694 u16 16),(R (R Z1549 u93 93) u126 126),Z2679,Z3928⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4028,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u18 Z985 18),(R u98 Z1937 98),(R (R Z3119 u123 123) u128 128)⟩,⟨⟨Z346,Z4107,Z346,Z346⟩,Z1215,(R u34 Z2132 34),Z3564⟩,⟨Z544,Z1404,Z2345,Z3830⟩,⟨(R u80 Z809 80),(R u34 (R u1 Z1668 1) 34),(R u125 (R u117 Z2744 117) 125),Z3947⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z4047 u121 121),(R u1 Z201 1),(R u1 Z201 1)⟩,(R u18 Z1077 18),(R (R Z2005 u111 111) u119 119),Z3328⟩,⟨⟨(R u80 Z388 80),Z4135,(R u80 Z388 80),(R u80 Z388 80)⟩,Z1247,(R u107 Z2205 107),Z3618⟩,⟨(R Z587 u16 16),Z1432,(R (R Z2482 u111 111) u128 128),Z3868⟩,⟨(R u80 Z825 80),(R u98 Z1742 98),(R u63 (R u55 Z2824 55) 63),Z3967⟩⟩,⟨⟨⟨Z261,Z4065,Z261,Z261⟩,Z1126,Z2032,Z3432⟩,⟨⟨(R u65 Z440 65),(R Z4155 u121 121),(R u65 Z440 65),(R u65 Z440 65)⟩,(R u18 Z1303 18),(R u107 Z2250 107),Z3726⟩,⟨Z626,(R (R Z1473 u31 31) u61 61),(R u55 Z2607 55),(R Z3908 u109 109)⟩,⟨(R u82 Z902 82),(R u34 Z1813 34),(R Z2908 u119 119),(R Z3985 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),(R Z4015 u126 126),(R u1 Z90 1),(R u1 Z90 1)⟩,Z962,Z1905,Z2991⟩,⟨⟨Z329,Z4092,Z329,Z329⟩,Z1190,Z2063,Z3498⟩,⟨Z513,(R (R Z1389 u95 95) u123 123),(R (R Z2300 u47 47) u61 61),Z3794⟩,⟨Z735,Z1617,Z2690,Z3933⟩⟩,⟨⟨⟨Z159,(R Z4033 u126 126),Z159,Z159⟩,(R u82 Z1000 82),(R u98 Z1948 98),(R (R Z3198 u61 61) u64 64)⟩,⟨⟨Z350,Z4112,Z350,Z350⟩,Z1223,(R u98 Z2145 98),Z3578⟩,⟨(R u107 Z548 107),Z1412,(R (R Z2376 u109 109) u126 126),Z3840⟩,⟨(R u80 Z813 80),(R u98 (R u65 Z1694 65) 98),Z2753,Z3952⟩⟩,⟨⟨⟨(R u1 Z211 1),(R Z4051 u93 93),(R u1 Z211 1),(R u1 Z211 1)⟩,(R u18 Z1088 18),(R (R Z2010 u111 111) u119 119),Z3341⟩,⟨⟨(R u80 Z399 80),(R Z4140 u126 126),(R u80 Z399 80),(R u80 Z399 80)⟩,Z1256,(R (R (R u107 Z2219 107) u111 111) u123 123),Z3633⟩,⟨(R Z591 u16 16),Z1438,(R u34 (R u18 Z2551 18) 34),Z3876⟩,⟨(R u18 (R u1 Z833 1) 18),Z1778,(R u55 Z2860 55),Z3972⟩⟩,⟨⟨⟨Z277,Z4070,Z277,Z277⟩,(R u55 Z1136 55),Z2041,Z3451⟩,⟨⟨(R u65 Z447 65),Z4163,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u82 Z1322 82),(R u107 Z2255 107),Z3739⟩,⟨Z632,Z1503,Z2630,(R Z3915 u121 121)⟩,⟨(R u82 Z909 82),(R u98 Z1827 98),Z2922,Z3991⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),(R Z3998 u109 109),(R u65 Z25 65),(R u65 Z25 65)⟩,Z917,(R u98 Z1838 98),(R (R Z2938 u59 59) u61 61)⟩,⟨⟨Z302,(R Z4076 u121 121),Z302,Z302⟩,Z1156,Z2046,Z3462⟩,⟨Z460,(R u82 Z1332 82),Z2261,Z3759⟩,⟨Z646,Z1509,(R (R Z2646 u119 119) u123 123),Z3921⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4020,(R u65 Z115 65),(R u65 Z115 65)⟩,Z970,(R u34 Z1916 34),Z3087⟩,⟨⟨Z336,Z4099,Z336,Z336⟩,Z1202,(R u107 Z2094 107),Z3546⟩,⟨Z524,Z1395,Z2332,Z3816⟩,⟨(R u80 Z755 80),Z1643,(R u125 (R u117 Z2731 117) 125),(R Z3939 u126 126)⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4038,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1023,(R u55 Z1968 55),Z3318⟩,⟨⟨(R Z374 u16 16),(R Z4127 u109 109),(R Z374 u16 16),(R Z374 u16 16)⟩,Z1229,(R u98 Z2158 98),Z3595⟩,⟨(R u107 Z556 107),Z1424,(R (R Z2456 u47 47) u64 64),Z3858⟩,⟨(R u80 Z818 80),(R u98 Z1731 98),(R u117 Z2789 117),(R Z3960 u126 126)⟩⟩,⟨⟨⟨(R u65 Z231 65),(R Z4057 u93 93),(R u65 Z231 65),(R u65 Z231 65)⟩,(R u82 Z1107 82),Z2018,Z3395⟩,⟨⟨(R u1 Z414 1),(R Z4147 u121 121),(R u1 Z414 1),(R u1 Z414 1)⟩,(R (R Z1286 u93 93) u121 121),Z2236,Z3656⟩,⟨(R u80 Z610 80),Z1444,(R u98 (R u82 Z2583 82) 98),Z3896⟩,⟨(R u82 (R u65 Z862 65) 82),(R u107 Z1792 107),(R u55 Z2869 55),(R Z3978 u121 121)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4006,(R u65 Z29 65),(R u65 Z29 65)⟩,Z937,Z1852,Z2969⟩,⟨⟨Z308,Z4080,Z308,Z308⟩,(R (R Z1177 u95 95) u119 119),Z2054,Z3467⟩,⟨Z488,(R (R Z1363 u31 31) u59 59),Z2267,Z3764⟩,⟨(R (R Z670 u93 93) u109 109),Z1516,Z2667,Z3925⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4025,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u18 Z981 18),(R u34 Z1924 34),(R (R Z3096 u59 59) u64 64)⟩,⟨⟨Z343,(R Z4104 u109 109),Z343,Z343⟩,Z1212,(R u34 Z2122 34),Z3559⟩,⟨Z541,Z1400,Z2339,Z3821⟩,⟨(R u80 Z806 80),(R (R Z1654 u95 95) u128 128),(R u125 (R u117 Z2735 117) 125),Z3944⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4043,(R u1 Z195 1),(R u1 Z195 1)⟩,(R u117 Z1059 117),Z1985,Z3323⟩,⟨⟨(R u80 Z384 80),(R (R Z4132 u109 109) u126 126),(R u80 Z384 80),(R u80 Z384 80)⟩,Z1236,Z2166,Z3615⟩,⟨Z565,Z1428,(R (R Z2461 u16 16) u64 64),Z3863⟩,⟨(R u80 Z822 80),(R u98 Z1737 98),(R u63 (R u55 Z2814 55) 63),Z3964⟩⟩,⟨⟨⟨(R u65 Z238 65),(R (R Z4062 u93 93) u121 121),(R u65 Z238 65),(R u65 Z238 65)⟩,(R u82 Z1115 82),Z2026,Z3417⟩,⟨⟨(R u1 Z423 1),(R Z4151 u126 126),(R u1 Z423 1),(R u1 Z423 1)⟩,(R u18 Z1297 18),Z2242,Z3691⟩,⟨Z622,(R (R Z1469 u31 31) u61 61),(R u55 Z2595 55),(R Z3902 u93 93)⟩,⟨(R u18 Z891 18),(R u34 Z1810 34),Z2904,Z3982⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),(R Z4012 u121 121),(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,Z952,(R u117 Z1881 117),Z2978⟩,⟨⟨Z318,Z4086,Z318,Z318⟩,Z1182,Z2060,Z3493⟩,⟨(R Z509 u66 66),Z1370,Z2294,Z3774⟩,⟨(R Z695 u16 16),(R (R Z1550 u93 93) u126 126),Z2680,(R Z3930 u109 109)⟩⟩,⟨⟨⟨Z139,Z4030,Z139,Z139⟩,(R u82 Z997 82),(R u98 Z1942 98),(R (R Z3120 u123 123) u128 128)⟩,⟨⟨Z347,Z4108,Z347,Z347⟩,Z1216,(R u34 Z2134 34),Z3572⟩,⟨(R u107 Z545 107),Z1406,Z2351,Z3833⟩,⟨(R u80 Z810 80),(R u34 (R u1 Z1669 1) 34),(R u117 Z2745 117),Z3948⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4048,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u18 Z1081 18),(R Z2007 u119 119),Z3333⟩,⟨⟨(R u80 Z394 80),Z4137,(R u80 Z394 80),(R u80 Z394 80)⟩,Z1248,(R u107 Z2211 107),Z3619⟩,⟨(R Z588 u16 16),Z1433,Z2488,Z3873⟩,⟨(R u80 Z827 80),(R u98 (R Z1745 u66 66) 98),(R u63 (R u55 Z2826 55) 63),Z3968⟩⟩,⟨⟨⟨Z262,Z4066,Z262,Z262⟩,Z1129,Z2034,Z3434⟩,⟨⟨(R u65 Z441 65),Z4156,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1311,(R u107 Z2252 107),Z3733⟩,⟨Z628,Z1500,(R Z2618 u59 59),Z3909⟩,⟨(R u82 Z903 82),(R u34 Z1815 34),(R (R Z2909 u119 119) u128 128),(R Z3986 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),(R Z4016 u126 126),(R u1 Z91 1),(R u1 Z91 1)⟩,Z963,(R u34 Z1906 34),Z3007⟩,⟨⟨Z330,Z4095,Z330,Z330⟩,Z1191,Z2064,Z3505⟩,⟨Z515,(R (R Z1390 u95 95) u123 123),(R (R Z2302 u47 47) u61 61),Z3799⟩,⟨(R (R (R Z747 u16 16) u31 31) u47 47),(R (R Z1628 u31 31) u64 64),Z2691,Z3934⟩⟩,⟨⟨⟨Z161,(R Z4034 u93 93),Z161,Z161⟩,(R u82 Z1007 82),(R u98 Z1950 98),(R (R Z3199 u61 61) u64 64)⟩,⟨⟨Z351,(R Z4113 u126 126),Z351,Z351⟩,Z1224,(R u98 Z2148 98),Z3579⟩,⟨Z550,Z1413,(R (R Z2378 u109 109) u126 126),Z3841⟩,⟨(R u80 Z814 80),(R u98 (R u65 Z1695 65) 98),Z2773,Z3955⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z4052 u93 93),(R u1 Z213 1),(R u1 Z213 1)⟩,(R u18 Z1089 18),Z2011,Z3352⟩,⟨⟨Z402,Z4141,Z402,Z402⟩,Z1259,(R (R (R u107 Z2221 107) u111 111) u123 123),Z3635⟩,⟨(R u80 Z597 80),Z1439,(R u34 (R u18 Z2557 18) 34),Z3878⟩,⟨(R u18 (R u1 Z836 1) 18),(R u107 Z1780 107),(R u55 Z2862 55),Z3973⟩⟩,⟨⟨⟨Z281,Z4071,Z281,Z281⟩,(R u55 Z1139 55),Z2042,Z3452⟩,⟨⟨(R u65 Z449 65),(R Z4164 u126 126),(R u65 Z449 65),(R u65 Z449 65)⟩,(R u82 Z1323 82),(R u107 Z2256 107),Z3741⟩,⟨Z633,Z1504,Z2636,Z3916⟩,⟨(R u82 Z910 82),(R u98 Z1828 98),Z2932,Z3992⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
